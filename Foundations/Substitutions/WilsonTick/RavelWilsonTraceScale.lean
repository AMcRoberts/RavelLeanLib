import Foundations.Substitutions.WilsonTick.RavelNormalizationBound

/-! # Uniform two-sided spectral mass at a moving Wilson cutoff -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set
open scoped NNReal ENNReal
noncomputable section

theorem finite_energy_read (μ : FiniteMeasure TraceEnergyCoordinate) :
    let ρ := traceEnergyMeasure μ
    IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧ HasEnergyCutoffs ρ ∧
      ∀ t : ℝ, 0 < t → energyRead ρ t = cooled μ t := by
  obtain ⟨hc,hn,h⟩ := finite_trace_read μ
  have cut : HasEnergyCutoffs (traceEnergyMeasure μ) := by
    intro t ht
    rw [h t ht]
    exact measure_lt_top _ _
  refine ⟨hc,hn,cut,fun t ht => ?_⟩
  rw [energyRead_eq cut ht,h t ht,cooled_eq μ ht.le,
    ← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass]

theorem finite_energy_window (μ : FiniteMeasure TraceEnergyCoordinate) {D A : ℝ}
    (hd : 0 < D) (ha : 0 < A) :
    let m := (traceEnergyMeasure μ).real (Icc 0 (A*D))
    cooled μ (4*D⁻¹) ≤ m + Real.exp (-A)*cooled μ (3*D⁻¹) ∧
      m ≤ Real.exp (3*A) * cooled μ (3*D⁻¹) := by
  let ρ := traceEnergyMeasure μ
  let I := Icc 0 (A*D)
  let s := 3 * D⁻¹
  let t := 4 * D⁻¹
  let f (u E : ℝ) := Real.exp (-u*E)
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨hc,hn,cut,h⟩ := finite_energy_read μ
  have hI : MeasurableSet I := measurableSet_Icc
  have hi : ρ I ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have a := energyRead_integrable cut hs
  have b := energyRead_integrable cut ht
  have eq : 0 ≤ A*D := by positivity
  have p : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  dsimp only
  rw [← h s hs,← h t ht]
  constructor
  · have ci : Integrable (I.indicator (fun _ => (1:ℝ))) ρ :=
      (integrable_indicator_iff hI).mpr (integrableOn_const hi)
    have step : ∀ᵐ E ∂ρ, f t E ≤ I.indicator (fun _ => (1:ℝ)) E + Real.exp (-A)*f s E := by
      filter_upwards [p] with E he
      by_cases mem : E ∈ I
      · rw [Set.indicator_of_mem mem]
        exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
          he)).trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      have high : A*D < E := lt_of_not_ge fun e => mem ⟨he,e⟩
      rw [Set.indicator_of_notMem mem,zero_add]
      unfold f s t
      rw [← Real.exp_add,Real.exp_le_exp]
      field_simp
      linarith
    have e := integral_mono_ae b (ci.add (a.const_mul _)) step
    simp only [Pi.add_apply] at e
    rw [integral_add ci (a.const_mul _),integral_const_mul,integral_indicator hI,
      setIntegral_const,smul_eq_mul,mul_one] at e
    exact e
  · have low (E) (he : E ∈ I) : Real.exp (-(3*A)) ≤ f s E := by
      unfold f s
      rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff]
      apply (mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ 3*D⁻¹)).trans_eq
      field_simp
    have e : ρ.real I * Real.exp (-(3*A)) ≤ energyRead ρ s :=
      (setIntegral_ge_of_const_le hI hi low a.integrableOn).trans
        (setIntegral_le_integral a (Eventually.of_forall fun _ => (Real.exp_pos _).le))
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm] at e
    exact e

variable {g : GaugeGroup} {slope : ℝ}

def wilsonCount (g : GaugeGroup) (hs : 0 ≤ slope) (Z : ℕ → ℝ) (N p : ℕ) (R : ℝ) :=
  (traceEnergyMeasure (spectralLaw g hs Z N p)).real (Icc 0 R)

theorem moving_cutoff (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ A > 0, ∃ b > 0, ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∀ p (Z : ℕ → ℝ),
      let D := (N:ℝ)+2
      let M := (slope * Real.log D)^2 * wilsonCount g hs.le Z N p (A*D)
      b * Z N^2 ≤ M ∧ M ≤ B * Z N^2 := by
  obtain ⟨c,hc,_,_,low⟩ := uniform_signal hg hs
  obtain ⟨K,hk,up⟩ := uniform_raw_bound g hs
  let A := Real.log (16*K/c+1)
  have ap : 0 < A := Real.log_pos (by linarith [show 0 < 16*K/c by positivity])
  have tail : Real.exp (-A) * (4*K) ≤ c/4 := by
    rw [Real.exp_neg,show Real.exp A = 16*K/c+1 from Real.exp_log (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    field_simp
    linarith
  refine ⟨A,ap,c/4,by positivity,Real.exp (3*A)*(4*K),by positivity,?_⟩
  filter_upwards [low,up,eventually_ge_atTop (3:ℕ)] with N l u hn
  intro p Z D M
  let μ := spectralLaw g hs.le Z N p
  let β := slope * Real.log D
  let X := cooled μ (3*D⁻¹)
  let Y := cooled μ (4*D⁻¹)
  have dp : 0 < D := by unfold D; positivity
  have fit : 8 ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    nlinarith
  have x : X ≤ Z N^2 * ravelTwoPoint g slope N p 3 :=
    (spectralLaw_bounds hs.le Z (by omega : 1 ≤ N) (p := p) (n := 3) (by decide) (by omega)).1
  have y : Z N^2 * ravelTwoPoint g slope N p 4 ≤ 2*Y := by
    have e := (spectralLaw_bounds (g := g) hs.le Z (by omega : 1 ≤ N)
      (p := p) (n := 4) (by decide) fit).2
    apply e.trans
    apply mul_le_mul_of_nonneg_right _ (cooled_nonneg _ _)
    have a : wilsonTime N 4 ≤ 1 := by
      rw [wilsonTime,← div_eq_mul_inv,div_le_one (by positivity)]
      exact_mod_cast (show 4 ≤ N+2 by omega)
    linarith [(div_le_one (by positivity : 0 < (p:ℝ)+1)).mpr
      (show wilsonTime N 4 ≤ (p:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) p])]
  have xu : β^2*X ≤ 4*K*Z N^2 := by
    have b : (β/2)^2 * ravelTwoPoint g slope N p 3 ≤ K := u p 3
    linarith [mul_le_mul_of_nonneg_left x (sq_nonneg β),mul_le_mul_of_nonneg_right b (sq_nonneg (Z N))]
  have yl : c*Z N^2 ≤ 2*(β^2*Y) := by
    have b : c ≤ β^2*ravelTwoPoint g slope N p 4 := by
      simpa only [Nat.sub_self,pow_zero,mul_one] using ((l p).2 4 le_rfl (by omega)).1
    linarith [mul_le_mul_of_nonneg_left y (sq_nonneg β),mul_le_mul_of_nonneg_right b (sq_nonneg (Z N))]
  obtain ⟨a,b⟩ := finite_energy_window μ dp ap
  let m := wilsonCount g hs.le Z N p (A*D)
  change Y ≤ m + Real.exp (-A)*X at a
  change m ≤ Real.exp (3*A)*X at b
  change c/4 * Z N^2 ≤ β^2*m ∧ β^2*m ≤ Real.exp (3*A)*(4*K)*Z N^2
  constructor
  · linarith [mul_le_mul_of_nonneg_left a (sq_nonneg β),
      mul_le_mul_of_nonneg_left xu (Real.exp_pos (-A)).le,
      mul_le_mul_of_nonneg_right tail (sq_nonneg (Z N))]
  · linarith [mul_le_mul_of_nonneg_left b (sq_nonneg β),
      mul_le_mul_of_nonneg_left xu (Real.exp_pos (3*A)).le]

def engineeringTrace (N : ℕ) := ((N:ℝ)+2)^4

/-- At a fixed multiple of the inverse mesh, the native spectral count has
the critical growth order. This is simultaneous in all physical periods. -/
theorem engineering_count (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ A > 0, ∃ b > 0, ∃ B > 0, ∀ᶠ N : ℕ in atTop, ∀ p,
      let D := (N:ℝ)+2
      let Q := wilsonCount g hs.le engineeringTrace N p (A*D) * Real.log D ^ 2 / D^8
      b ≤ Q ∧ Q ≤ B := by
  obtain ⟨A,hA,b,hb,B,hB,h⟩ := moving_cutoff hg hs
  refine ⟨A,hA,b/slope^2,by positivity,B/slope^2,by positivity,?_⟩
  filter_upwards [h] with N hn
  intro p D Q
  have eq : engineeringTrace N ^ 2 = D^8 := by
    unfold engineeringTrace D
    rw [← pow_mul]
  have dp : 0 < D := by unfold D; positivity
  let mass := wilsonCount g hs.le engineeringTrace N p (A*D)
  obtain ⟨lo,hi⟩ := hn p engineeringTrace
  rw [eq] at lo hi
  change b*D^8 ≤ (slope * Real.log D)^2 * mass at lo
  change (slope * Real.log D)^2 * mass ≤ B*D^8 at hi
  change b/slope^2 ≤ mass * Real.log D ^ 2 / D^8 ∧ mass * Real.log D ^ 2 / D^8 ≤ B/slope^2
  rw [div_le_div_iff₀ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> linarith

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.engineering_count
