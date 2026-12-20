import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandEscape

/-! # Detecting variation by continuous phase changes on the same support -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


open scoped ComplexConjugate

def phase (a : ℝ) (z : ℂ) := conj z / ((‖z‖+a : ℝ) : ℂ)

theorem phase_le {a : ℝ} (ap : 0 < a) (z : ℂ) : ‖phase a z‖ ≤ 1 := by
  rw [phase,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_one (by positivity)]
  linarith

theorem phase_lim (z : ℂ) :
    Tendsto (fun a : ℝ => phase a z * z) (𝓝[>] 0) (𝓝 (‖z‖ : ℂ)) := by
  by_cases h : z = 0
  · simp [h]
  have hz := norm_ne_zero_iff.mpr h
  have c : ContinuousAt (fun a : ℝ => phase a z * z) 0 :=
    (continuousAt_const.div (Complex.continuous_ofReal.comp
      (continuous_const.add continuous_id)).continuousAt (by simpa using hz)).mul continuousAt_const
  have e : phase 0 z * z = (‖z‖ : ℂ) := by
    rw [phase,add_zero,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hz)).mpr (sq _)
  exact e ▸ c.continuousWithinAt

theorem continuous_phase_bound {F : Points d → ℂ} (hf : Integrable F volume) {B : ℝ}
    (test : ∀ u : Points d → ℂ, Continuous u → (∀ x, ‖u x‖ ≤ 1) →
      ‖∫ x, u x * F x‖ ≤ B) :
    (∫ x, ‖F x‖) ≤ B := by
  apply le_of_forall_pos_le_add
  intro ε ep
  obtain ⟨g,approx,ig⟩ := hf.exists_boundedContinuous_integral_sub_le (half_pos ep)
  let a : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have ap (n) : 0 < a n := by unfold a; positivity
  have lim : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop,Eventually.of_forall ap⟩
  let u (n : ℕ) (x : Points d) := phase (a n) (g x)
  have cont (n) : Continuous (u n) :=
    (continuous_star.comp g.continuous).div
      (Complex.continuous_ofReal.comp (g.continuous.norm.add continuous_const))
      (fun x => Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) (ap n))))
  have small (n x) : ‖u n x‖ ≤ 1 := phase_le (ap n) _
  have le (n x) (z : ℂ) : ‖u n x * z‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (small n x)
  have mul (n) {f : Points d → ℂ} (h : Integrable f volume) :
      Integrable (fun x => u n x * f x) volume :=
    h.norm.mono' ((cont n).aestronglyMeasurable.mul h.aestronglyMeasurable)
      (Eventually.of_forall fun x => le n x _)
  have l : Tendsto (fun n => ∫ x, u n x * g x) atTop (𝓝 (∫ x, (‖g x‖ : ℂ))) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun n => (mul n ig).aestronglyMeasurable) ig.norm
      (fun n => Eventually.of_forall fun x => le n x _)
      (Eventually.of_forall fun x => (phase_lim (g x)).comp lim)
  have upper : ‖∫ x, (‖g x‖ : ℂ)‖ ≤ B + ε/2 := by
    apply le_of_tendsto l.norm
    filter_upwards with n
    have err : ‖(∫ x, u n x * F x) - ∫ x, u n x * g x‖ ≤ ε/2 := by
      rw [← integral_sub (mul n hf) (mul n ig)]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono
        ((mul n hf).sub (mul n ig)).norm (hf.sub ig).norm
        (fun x => by simpa only [Pi.sub_apply,mul_sub] using le n x (F x - g x))).trans approx)
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (test _ (cont n) (small n)) err)
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg
    (integral_nonneg fun _ => norm_nonneg _)] at upper
  have e := integral_mono hf.norm (ig.norm.add (hf.sub ig).norm)
    (fun x => norm_le_norm_add_norm_sub' (F x) (g x))
  simp only [Pi.add_apply] at e
  rw [integral_add ig.norm (hf.sub ig).norm] at e
  simp only [Pi.sub_apply] at e
  linarith

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
