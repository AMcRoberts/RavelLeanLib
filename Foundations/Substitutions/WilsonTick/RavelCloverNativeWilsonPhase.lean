import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonLate
import Foundations.Substitutions.WilsonTick.RavelCloverNativeTimeAction

/-! # Real-time readings at Pisot first-entry records

Real translations preserve norms. The imaginary part of a two-time
matrix element sees the energy of that same vector. A single finite
time comparison at each late record supplies both nonvanishing and
the required raw Wilson gain. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance RealTime
open scoped InnerProductSpace Classical
noncomputable section
variable {ρ : Measure ℝ} {s v u : ℝ}

def phaseRead (ρ : Measure ℝ) (s v : ℝ) :=
  (timeLaplace ρ ((s:ℂ) - (v:ℂ)*Complex.I)).im

theorem phase_bound (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (sp : 0 < s) (vp : 0 < v) : phaseRead ρ s v ≤ v * first ρ s := by
  let f := fun E : ℝ => Complex.exp (-((s:ℂ) - (v:ℂ)*Complex.I) * (E:ℂ))
  have hf : Integrable f ρ := by
    apply (energyRead_integrable cut sp).mono'
      (show Continuous f by unfold f; fun_prop).aestronglyMeasurable
    filter_upwards with E
    simp [f,Complex.norm_exp]
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  change RCLike.im (∫ E, f E ∂ρ) ≤ _
  rw [← integral_im hf,first,← integral_const_mul]
  apply integral_mono_ae hf.im ((first_integrable cut hn sp).const_mul v)
  filter_upwards [pos] with E ep
  change (f E).im ≤ v * (E * Real.exp (-s*E))
  simp only [f,Complex.exp_im,Complex.re_mul_ofReal,Complex.im_mul_ofReal,
    Complex.neg_re,Complex.neg_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,
    neg_zero,sub_zero,zero_sub,neg_neg]
  rw [← mul_assoc v E,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (Real.sin_le (mul_nonneg vp.le ep)) (Real.exp_pos _).le

/-- The comparison has sharp constant one. The integral is on the
same recovered energy law for every time displacement. -/
theorem phase_limit (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (sp : 0 < s) :
    Tendsto (fun v => phaseRead ρ s v / v) (𝓝[>] (0:ℝ)) (𝓝 (first ρ s)) := by
  let w := fun E : ℝ => E * Real.exp (-s*E)
  let g := fun v E : ℝ => Real.sinc (v*E) * w E
  have iw : Integrable w ρ := first_integrable cut hn sp
  have lim : Tendsto (fun v => ∫ E, g v E ∂ρ) (𝓝[>] (0:ℝ)) (𝓝 (first ρ s)) := by
    unfold first
    apply tendsto_integral_filter_of_dominated_convergence (fun E => ‖w E‖) _ _ iw.norm
    · refine Eventually.of_forall fun E => ?_
      have c : Continuous (fun v => g v E) :=
        (Real.continuous_sinc.comp (continuous_id.mul continuous_const)).mul continuous_const
      simpa [g,w,Real.sinc_zero] using (c.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · refine Eventually.of_forall fun v => ?_
      exact ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        iw.aestronglyMeasurable)
    · exact Eventually.of_forall fun v => Eventually.of_forall fun E => by
        rw [show g v E = Real.sinc (v*E)*w E from rfl,norm_mul,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sinc_le_one _)
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have vp : 0 < v := hv
  let f := fun E : ℝ => Complex.exp (-((s:ℂ) - (v:ℂ)*Complex.I) * (E:ℂ))
  have hf : Integrable f ρ := by
    apply (energyRead_integrable cut sp).mono'
      (show Continuous f by unfold f; fun_prop).aestronglyMeasurable
    filter_upwards with E
    simp [f,Complex.norm_exp]
  change _ = RCLike.im (∫ E, f E ∂ρ) / v
  rw [← integral_im hf,← integral_div]
  apply integral_congr_ae
  filter_upwards with E
  change g v E = (f E).im / v
  simp only [g,w,f,Complex.exp_im,Complex.re_mul_ofReal,Complex.im_mul_ofReal,
    Complex.neg_re,Complex.neg_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,
    neg_zero,sub_zero,zero_sub,neg_neg]
  by_cases e : E = 0
  · simp [e]
  rw [Real.sinc_of_ne_zero (mul_ne_zero vp.ne' e)]
  field_simp

theorem phase_iff (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (sp : 0 < s) :
    (∃ v > 0, v * u * energyRead ρ s < phaseRead ρ s v) ↔
      u * energyRead ρ s < first ρ s := by
  constructor
  · rintro ⟨v,vp,high⟩
    rw [mul_assoc] at high
    exact lt_of_mul_lt_mul_left (high.trans_le (phase_bound cut hn sp vp)) vp.le
  · intro h
    obtain ⟨v,vp,high⟩ := (Eventually.and (eventually_mem_nhdsWithin)
      ((phase_limit cut hn sp).eventually (lt_mem_nhds h))).exists
    refine ⟨v,vp,?_⟩
    rw [mul_assoc,mul_comm v]
    exact (lt_div_iff₀ (show 0 < v from vp)).mp high

/-- Strict phase comparison supplies the missing positive read and growth. -/
theorem phase_growth (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (sp : 0 < s) (vp : 0 < v)
    (high : v * u * energyRead ρ s < phaseRead ρ s v) :
    ρ ≠ 0 ∧ ∀ t, 0 < t → t < s →
      Real.exp (u*(s-t)) * energyRead ρ s < energyRead ρ t := by
  have cmp := high.trans_le (phase_bound cut hn sp vp)
  have nz : ρ ≠ 0 := by
    intro z
    simp [z,energyRead,first] at cmp
  have p := read_pos cut nz sp
  have above : u < mean ρ s := by
    rw [mean,lt_div_iff₀ p]
    rw [mul_assoc] at cmp
    exact lt_of_mul_lt_mul_left cmp vp.le
  refine ⟨nz,fun t tp lt => ?_⟩
  apply (Real.log_lt_log_iff (mul_pos (Real.exp_pos _) p) (read_pos cut nz tp)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' p.ne',Real.log_exp,← lt_sub_iff_add_lt,mul_comm u]
  exact (mul_lt_mul_of_pos_left above (sub_pos.mpr lt)).trans_le (tangent cut hn nz sp tp)

variable {P : Target} {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ}

open CrossTime Repoint in
theorem placed_phase {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
    {C : Record (allWords D A) W S row base rows}
    (B : Action D A C) (Q : Translation B) (a : Γ) (sp : 0 < s) (v : ℝ) :
    let x := includeAt B a (traceState B.E.cut (half_pos sp))
    ‖x‖^2 = energyRead S.spectrum s ∧
      (⟪x,Q.op 0 v x⟫_ℂ).im = phaseRead S.spectrum s v := by
  dsimp only
  rw [Q.placed,add_zero,(includeAt B a).norm_map,traceState_norm,
    (includeAt B a).inner_map_map,RealTime.matrix,add_halves]
  exact ⟨rfl,rfl⟩

namespace Forest
variable (F : Forest P) (b : Fin F.roots) (clock : Clock)

theorem records_cofinal (i M : ℕ) : ∃ l ≥ M, F.fresh b clock i l := by
  obtain ⟨d,small⟩ := F.depleted b clock (i+M)
  rw [Nat.add_assoc] at small
  have le : F.rankAt b clock i (M+d) ≤ d := Nat.find_min' _ (Or.inr small)
  obtain ⟨l,_,new,ge⟩ := F.record_owner b clock (M+d) (le.trans (Nat.le_add_left _ _))
  exact ⟨l,by omega,new⟩

def phaseStep (ρ : Measure ℝ) (i k : ℕ) :=
  let n := i+(k-1)
  let j := i+(k-F.rankAt b clock i k)+1
  ∃ v > 0, v * threshold j * energyRead ρ (radius n) < phaseRead ρ (radius n) v

theorem real_time_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (initial : traceRadius ≤ F.released b clock 0)
    (phase : ∀ᶠ k in atTop, F.fresh b clock i k → F.phaseStep b clock S.spectrum i k) :
    Starts g slope m o i ∧
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  obtain ⟨cut,hn,_,_,law,_⟩ := S.pair.spectral
  obtain ⟨M,late⟩ := eventually_atTop.1 phase
  obtain ⟨l,lm,new⟩ := F.records_cofinal b clock i M
  obtain ⟨v,vp,high⟩ := late l lm new
  have nz := (phase_growth cut hn (radius_positive _) vp high).1
  apply F.late_transfer b clock hg hs C fit initial nz
  filter_upwards [phase] with k test fresh
  obtain ⟨w,wp,yes⟩ := test fresh
  let n := i+(k-1)
  let j := i+(k-F.rankAt b clock i k)+1
  have lt : radius (n+1) < radius n := sub_pos.mp (tick_pos n)
  have step := (phase_growth cut hn (radius_positive n) wp yes).2 _ (radius_positive _) lt
  rw [← law _ (radius_positive n),← law _ (radius_positive (n+1))] at step
  have sm := (radius_anti (Nat.le_add_right i (k-1))).trans_lt (fit.trans_lt radius_lt)
  have left := UV.fixed S.pair.axial (radius_positive n) sm
  have right := UV.fixed S.pair.axial (radius_positive (n+1))
    ((radius_anti (Nat.le_succ n)).trans_lt sm)
  filter_upwards [(left.const_mul (Real.exp (threshold j * tick n))).eventually_lt right step,
    (hm.tendsto_atTop.comp nested_mesh).eventually (UV.regular_grid hg hs)] with a gain reg
  simp only [UV.sample,atTime,read] at gain
  rw [mul_left_comm] at gain
  exact le_of_mul_le_mul_left gain.le (pow_pos (reg (o a.1)).1 2)

end Forest
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
