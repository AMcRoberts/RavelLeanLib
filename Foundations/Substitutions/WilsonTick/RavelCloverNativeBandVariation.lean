import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandDual

/-! # Quantitative comparison of two amplitude levels with all continuous phase changes -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}

def rotate (t : WilsonFamily.SeparatedTest d) (u : Points d → ℂ) (c : Continuous u) : Probe d where
  toFun x := u x * t x
  continuous_toFun := c.mul t.continuous
  hasCompactSupport' := t.hasCompactSupport.mul_left

theorem rotate_sum (g : GaugeGroup) (slope : ℝ) (t : WilsonFamily.SeparatedTest d)
    (u : Points d → ℂ) (c : Continuous u) (A : Kernel g slope d) (N p : ℕ) :
    kernelSmear A N p (rotate t u c) =
      ∑ x : Sites g slope N p d, u (locate (family g slope) N p x) *
        (Recut.testWeights g slope t N p x * A N p x) := by
  unfold kernelSmear
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  let y := locate (family g slope) N p x
  let a := ((family g slope).mesh N : ℂ)^(4*d)
  change a * (u y * t y * A N p x) = u y * (a * t y * A N p x)
  ring

theorem rotate_cost (g : GaugeGroup) (slope : ℝ) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (u : Points d → ℂ) (c : Continuous u)
    (hu : ∀ x, ‖u x‖ ≤ 1) {f : ℝ → ℝ} (nn : ∀ x, 0 ≤ x → 0 ≤ f x)
    {M : ℝ} (mp : 0 ≤ M) {K L : ℕ}
    (high : ∀ x ≥ (K:ℝ), M ≤ f x) (high' : ∀ x ≥ (L:ℝ), M ≤ f x) (N p : ℕ) :
    M * ‖kernelSmear (retained g slope v K) N p (rotate t u c) -
      kernelSmear (retained g slope v L) N p (rotate t u c)‖ ≤
        instrument g slope v t f N p := by
  classical
  rw [rotate_sum,rotate_sum,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) mp).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have u0 := hu (locate (family g slope) N p x)
  have ok := nn (height g slope N p x) (by unfold height; positivity)
  have pay (le : M ≤ f (height g slope N p x)) (z : ℂ) :
      M * ‖u (locate (family g slope) N p x) * z‖ ≤ f (height g slope N p x) * ‖z‖ := by
    rw [norm_mul]
    exact mul_le_mul le (mul_le_of_le_one_left (norm_nonneg _) u0) (by positivity) ok
  by_cases a : below g slope N p K x <;> by_cases b : below g slope N p L x
  · simp only [retained,if_pos a,if_pos b,sub_self,norm_zero,mul_zero]; positivity
  · simp only [retained,if_pos a,if_neg b,mul_zero,sub_zero]
    exact pay (high' _ (above_cut b).le) _
  · simp only [retained,if_neg a,if_pos b,mul_zero,zero_sub,norm_neg]
    exact pay (high _ (above_cut a).le) _
  · simp only [retained,if_neg a,if_neg b,sub_self,norm_zero,mul_zero]; positivity

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
