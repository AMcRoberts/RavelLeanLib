import Foundations.Substitutions.WilsonTick.RavelWilsonSpectralLimit

/-! # Energy counts and ultraviolet windows from the native trace envelope -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology CompactlySupported
open scoped NNReal ENNReal
noncomputable section

def TraceControlled (ρ : Measure ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ traceRadius → zoomWeight t * energyRead ρ t ≤ 1

variable {ρ : Measure ℝ}

theorem trace_count_bound [IsFiniteMeasureOnCompacts ρ] (cut : HasEnergyCutoffs ρ)
    (cap : TraceControlled ρ) {R : ℝ} (hr : 0 < R) (hi : 8 / R ≤ traceRadius) :
    ρ.real (Icc 0 R) ≤ Real.exp 8 * R^8 / (8^8 * Real.log (R/8)^2) := by
  let t := 8/R
  have ht : 0 < t := by unfold t; positivity
  have hw := zoomWeight_pos ht (hi.trans_lt radius_lt)
  have hlow (E : ℝ) (h : E ∈ Icc 0 R) : Real.exp (-8) ≤ Real.exp (-t*E) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul,neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_left h.2 ht.le).trans_eq (div_mul_cancel₀ _ hr.ne')
  have hint := energyRead_integrable cut ht
  have b : ρ.real (Icc 0 R) * Real.exp (-8) ≤ energyRead ρ t :=
    (setIntegral_ge_of_const_le measurableSet_Icc isCompact_Icc.measure_lt_top.ne hlow
      hint.integrableOn).trans (setIntegral_le_integral hint
        (Eventually.of_forall fun _ => (Real.exp_pos _).le))
  have a := (mul_le_mul_of_nonneg_left b hw.le).trans (cap t ht hi)
  apply le_trans _ (le_of_eq (show 1 / (zoomWeight t * Real.exp (-8)) =
      Real.exp 8 * R^8 / (8^8 * Real.log (R/8)^2) from by
        rw [zoomWeight,show t⁻¹ = R/8 by unfold t; rw [inv_div],Real.exp_neg]
        unfold t
        simp only [one_div,mul_inv,inv_inv,← inv_pow,inv_div]
        ring))
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- For any energy measure supported on the nonnegative axis, only a band of
energies is needed up to explicit errors from two other positive times. -/
theorem trace_band (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    [IsFiniteMeasureOnCompacts ρ] {t a B : ℝ} (ht : 0 < t) (ha : 1 ≤ a) (_hb : 1 ≤ B) :
    energyRead ρ t ≤ ρ.real (Icc (a*t)⁻¹ (B/t)) + Real.exp 1 * energyRead ρ (a*t) +
      Real.exp (-B/2) * energyRead ρ (t/2) := by
  let S := Icc (a*t)⁻¹ (B/t)
  let f := fun s E : ℝ => Real.exp (-s*E)
  have ap : 0 < a := by linarith
  have hs : MeasurableSet S := measurableSet_Icc
  have si : Integrable (S.indicator (fun _ => (1:ℝ))) ρ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have ai : Integrable (fun E => Real.exp 1 * f (a*t) E) ρ :=
    (energyRead_integrable cut (mul_pos ap ht)).const_mul _
  have bi : Integrable (fun E => Real.exp (-B/2) * f (t/2) E) ρ :=
    (energyRead_integrable cut (half_pos ht)).const_mul _
  have ae : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  have step : ∀ᵐ E ∂ρ, f t E ≤ S.indicator (fun _ => (1:ℝ)) E +
      Real.exp 1 * f (a*t) E + Real.exp (-B/2) * f (t/2) E := by
    filter_upwards [ae] with E he
    unfold f
    have n : 0 ≤ t*E := mul_nonneg ht.le he
    have pos : 0 ≤ S.indicator (fun _ => (1:ℝ)) E := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases h : E ∈ S
    · rw [Set.indicator_of_mem h]
      exact (Real.exp_le_one_iff.mpr (by linarith : -t*E ≤ 0)).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    have outside : E < (a*t)⁻¹ ∨ B/t < E := by
      unfold S at h
      simp only [mem_Icc,not_and_or,not_le] at h
      exact h
    rcases outside with low|high
    · have r := mul_lt_mul_of_pos_left low (mul_pos ap ht)
      rw [mul_inv_cancel₀ (by positivity)] at r
      rw [← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by linarith : -t*E ≤ 1 + -(a*t)*E)).trans
        ((le_add_of_nonneg_left pos).trans (le_add_of_nonneg_right (by positivity)))
    · rw [← Real.exp_add (-B/2)]
      exact (Real.exp_le_exp.mpr (by linarith [(div_lt_iff₀ ht).mp high] :
        -t*E ≤ -B/2 + -(t/2)*E)).trans (le_add_of_nonneg_left (add_nonneg pos (by positivity)))
  have e := integral_mono_ae (energyRead_integrable cut ht) ((si.add ai).add bi) step
  simp only [Pi.add_apply] at e
  have si' : Integrable (fun x => S.indicator (fun _ => (1:ℝ)) x + Real.exp 1 * f (a*t) x) ρ := si.add ai
  rw [integral_add si' bi,integral_add si ai,integral_const_mul,integral_const_mul,
    integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at e
  exact e

/-- The low and high energy losses are independent of the mesh. -/
theorem scaled_band [IsFiniteMeasureOnCompacts ρ] (hn : ρ (Iio 0) = 0)
    (cut : HasEnergyCutoffs ρ) (cap : TraceControlled ρ) {t a B : ℝ}
    (ht : 0 < t) (ha : 1 ≤ a) (hb : 1 ≤ B)
    (fit : a*t ≤ traceRadius) (early : a^2*t ≤ 1) :
    zoomWeight t * energyRead ρ t ≤
      zoomWeight t * ρ.real (Icc (a*t)⁻¹ (B/t)) +
        Real.exp 1 * (4 / a^8) + 256 * Real.exp (-B/2) := by
  have ap : 0 < a := by linarith
  have atp := mul_pos ap ht
  have tr : t ≤ traceRadius := (le_mul_of_one_le_left ht.le ha).trans fit
  have small : t < 1 := tr.trans_lt radius_lt
  have wt := zoomWeight_pos ht small
  have l0 := Real.log_pos (one_lt_inv_iff₀.mpr ⟨ht,small⟩)
  have l1 := Real.log_le_log (pow_pos ap 2)
    ((le_div_iff₀ ht).mpr early : a^2 ≤ 1/t)
  rw [Real.log_pow,one_div] at l1
  norm_num at l1
  have lf : Real.log t⁻¹ ≤ 2 * Real.log (a*t)⁻¹ := by
    rw [Real.log_inv (a*t),Real.log_mul ap.ne' ht.ne']
    rw [Real.log_inv t]
    linarith
  have ls : Real.log t⁻¹ ≤ Real.log (t/2)⁻¹ :=
    Real.log_le_log (inv_pos.mpr ht) (inv_anti₀ (half_pos ht) (half_le_self ht.le))
  have low : zoomWeight t * energyRead ρ (a*t) ≤ 4 / a^8 := by
    have r : a^8 * zoomWeight t ≤ 4 * zoomWeight (a*t) := by
      unfold zoomWeight
      rw [mul_pow,← mul_assoc _ (t^8),mul_left_comm (4:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [pow_le_pow_left₀ l0.le lf 2]
    rw [le_div_iff₀ (by positivity),mul_comm _ (a^8),← mul_assoc]
    have np : 0 ≤ energyRead ρ (a*t) := integral_nonneg fun _ => Real.exp_nonneg _
    exact (mul_le_mul_of_nonneg_right r np).trans (by
      rw [mul_assoc]; linarith [cap _ atp fit])
  have high : zoomWeight t * energyRead ρ (t/2) ≤ 256 := by
    have r : zoomWeight t ≤ 256 * zoomWeight (t/2) := by
      unfold zoomWeight
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0.le ls 2)
        (pow_nonneg ht.le 8)).trans_eq
      ring
    have np : 0 ≤ energyRead ρ (t/2) := integral_nonneg fun _ => Real.exp_nonneg _
    exact (mul_le_mul_of_nonneg_right r np).trans (by
      rw [mul_assoc]; linarith [cap _ (half_pos ht) ((half_le_self ht.le).trans tr)])
  apply (mul_le_mul_of_nonneg_left (trace_band hn cut ht ha hb) wt.le).trans
  linarith [mul_le_mul_of_nonneg_left low (Real.exp_pos 1).le,
    mul_le_mul_of_nonneg_right high (Real.exp_pos (-B/2)).le]

open CompactlySupported in
theorem wilson_spectral_growth {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hp : Tendsto p atTop atTop)
    (hg : g.IsSimple) (hs : 0 < slope) :
    let Z := traceNormalization g slope
    let law := fun i => spectralLaw g hs.le Z (N i) (p i)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Measure ℝ,
      IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧ HasEnergyCutoffs ρ ∧ TraceControlled ρ ∧
      (∀ R : ℝ, 0 < R → 8 / R ≤ traceRadius →
        ρ.real (Icc 0 R) ≤ Real.exp 8 * R^8 / (8^8 * Real.log (R/8)^2)) ∧
      (∀ f : C_c(ℝ, ℝ), Tendsto (fun i => ∫ E, f E ∂traceEnergyMeasure (law (φ i)))
        atTop (𝓝 (∫ E, f E ∂ρ))) ∧
      (∀ t : ℝ, 0 < t → ∀ n : ℕ → ℕ,
        Tendsto (fun i => wilsonTime (N (φ i)) (n i)) atTop (𝓝 t) →
        Tendsto (fun i => Z (N (φ i))^2 * ravelTwoPoint g slope (N (φ i)) (p (φ i)) (n i))
          atTop (𝓝 (energyRead ρ t))) := by
  intro Z law
  obtain ⟨φ,hφ,ρ,hc,hn,hcut,hv,hl⟩ := wilson_spectral_limit hN hp hg hs
  have cap : TraceControlled ρ := by
    intro t ht fit
    have nt := hN.comp hφ.tendsto_atTop
    have lim := hl t ht (fun i => 2*oddScale t (N (φ i))+1) (by
      simpa only [wilsonTime,Function.comp_def,div_eq_mul_inv] using
        (oddScale_tendsto ht.le).comp nt)
    apply le_of_tendsto (lim.const_mul _)
    filter_upwards [nt.eventually (envelope_exact hg hs),nt.eventually
      (oddScale_eventually ht (p := 0) (by simpa using fit.trans_lt radius_lt))] with i e lo
    exact e.1 _ t ht fit lo.1
  exact ⟨φ,hφ,ρ,hc,hn,hcut,cap,fun _ hr hi => trace_count_bound hcut cap hr hi,hv,hl⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.scaled_band
#print axioms Foundations.Substitutions.WilsonTick.wilson_spectral_growth
