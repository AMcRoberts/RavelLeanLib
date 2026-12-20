import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPassage

/-! # Logarithmic price for all Wilson mismatch on one released scale -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

namespace Recut
variable {d : ℝ} {k n : ℕ} {X Y : ℝ → ℝ}

def clock (d : ℝ) := Real.log (16*d)⁻¹

theorem exit_price {C : ℝ} (hd : 0 < d) (fit : 16*d ≤ traceRadius)
    (x : Integrable (sheet X) future) (y : Integrable (sheet Y) future)
    (cap : ∀ u ∈ Ioc d (16*d), zoomWeight u * |X u-Y u| ≤ C)
    (P : Ladder) (n : ℕ) (lo : P.width (n+1) = d) (hi : P.width n = 2*d) :
    clock d ^2 * P.shell (mismatch X Y) n ≤ C/336 := by
  have cp : 0 < clock d := Real.log_pos (one_lt_inv_iff₀.mpr
    ⟨by positivity,fit.trans_lt radius_lt⟩)
  let f := fun u => exitKernel d u * unmatched X Y u
  have z := unmatched_integrable x y
  have a := (placed_integral z le_rfl (show 0 ≤ 2*d by positivity)).1
  have b := (placed_integral z le_rfl hd.le).1
  have intg : IntegrableOn f (Ioc d (16*d)) := by
    have e : IntegrableOn f (Ioi (0:ℝ)) volume := by
      apply (a.sub b).congr
      filter_upwards with u
      simp only [Pi.sub_apply,f,exitKernel,sub_mul]
    exact e.mono_set (fun _ hu => hd.trans hu.1)
  have bound (u : ℝ) (hu : u ∈ Ioc d (16*d)) :
      clock d ^2 * f u ≤ C/(5040*d) := by
    have up := hd.trans hu.1
    have pe := (exit_bounds hd u).2.1
    rw [stencil,sub_zero,max_eq_left up.le] at pe
    have h : 5040*exitKernel d u ≤ u^7 := by
      linarith only [pe,mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr up.le)) (pow_nonneg up.le 7)]
    have l : clock d ≤ Real.log u⁻¹ :=
      Real.log_le_log (by positivity) (inv_anti₀ up hu.2)
    have pr : (5040*exitKernel d u)*d ≤ u^8 := by
      rw [show u^8=u^7*u by ring]
      exact mul_le_mul h hu.1.le hd.le (by positivity)
    have w := mul_le_mul pr (pow_le_pow_left₀ cp.le l 2) (sq_nonneg _) (by positivity)
    have e := (mul_le_mul_of_nonneg_right w (abs_nonneg (X u-Y u))).trans (cap u hu)
    rw [le_div_iff₀ (by positivity)]
    unfold f unmatched clock
    try unfold clock at e
    linarith only [e]
  apply (mul_le_mul_of_nonneg_left (exit_error x y hd P n lo hi) (sq_nonneg _)).trans
  change clock d ^2 * (∫ u in Ioc d (16*d), f u) ≤ _
  rw [← integral_const_mul]
  apply (setIntegral_mono_on (intg.const_mul _) (integrableOn_const measure_Ioc_lt_top.ne)
    measurableSet_Ioc bound).trans
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith)]
  exact le_of_eq (by field_simp; ring)

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.exit_price
