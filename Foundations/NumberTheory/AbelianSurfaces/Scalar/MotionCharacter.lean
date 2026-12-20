/- Ravel Project, various models
Single-place dilation in the infinite adele ring. The other completions
are fixed, including the entire finite component. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RealMotion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti NumberField Matrix InfinitePlace.Completion
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F}
    (hv : v.IsReal)

private theorem comm_kill {G : Type} [Group G] (η : G →* ℂ) (g x y : G)
    (law : g * x = y * x * g) : η y = 1 := by
  have nz (u : G) : η u ≠ 0 := ((Group.isUnit u).map η).ne_zero
  have e := congrArg η law
  simp only [map_mul] at e
  rw [mul_comm (η g)] at e
  exact mul_right_cancel₀ (nz x) ((mul_right_cancel₀ (nz g) e.symm).trans (one_mul _).symm)

private theorem two_kill {G : Type} [Group G] (η : G →* ℂ)
    (T : ℝ → G) (U : ℝ → ℝ → G)
    (mul : ∀ x y z w, U x y * U z w = U (x+z) (y+w))
    (exchange : ∀ s x y, T s * U x y = U (Real.exp s ^ 2 * x) (Real.exp s * y) * T s)
    (a b : ℝ) : η (U a b) = 1 := by
  apply comm_kill η (T (Real.log 2)) (U (a/3) b)
  rw [exchange,mul,Real.exp_log (by norm_num : (0:ℝ)<2),
    show (2:ℝ)^2*(a/3) = a+a/3 by ring,show 2*b = b+b by ring]

theorem motion_add (r : Parabolic) (x y z w : InfiniteAdeleRing F) :
    (motion r x y).val * (motion r z w).val = (motion r (x+z) (y+w)).val :=
  Prod.ext (upper_add x y z w) (one_mul _)

/-- The character vanishes additively on both horizontal directions. -/
theorem horizontal_character (r : Parabolic) (η : Global F →* ℂ) (a b : ℝ) :
    η (motion r (localized hv a) (localized hv b)).val = 1 := by
  have plus (x y : ℝ) : localized hv x + localized hv y = localized hv (x+y) := by
    classical
    funext w
    change localized hv x w + localized hv y w = localized hv (x+y) w
    by_cases e : w = v
    · subst w; simp [localized]
    · simp [localized,e]
  refine two_kill η (expand hv) (fun x y => (motion r (localized hv x) (localized hv y)).val)
    ?_ (scaled_shift hv r) a b
  intro x y z w
  rw [motion_add,plus,plus]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
