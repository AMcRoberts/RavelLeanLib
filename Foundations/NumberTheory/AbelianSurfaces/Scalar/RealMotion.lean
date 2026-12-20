/- Ravel Project, various models
Single-place dilation in the infinite adele ring. The other completions
are fixed, including the entire finite component. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.QuotientDifferential
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti NumberField Matrix InfinitePlace.Completion
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F}
    (hv : v.IsReal)

def insertReal : ℝ ≃+* v.Completion :=
  (RingEquiv.ofBijective (extensionEmbeddingOfIsReal hv)
    (bijective_extensionEmbeddingOfIsReal hv)).symm

omit [NumberField F] in
theorem read_real (s : ℝ) : extensionEmbedding v (insertReal hv s) = (s:ℂ) := by
  rw [← extensionEmbeddingOfIsReal_apply hv]
  exact congrArg Complex.ofReal ((insertReal hv).symm_apply_apply s)

open scoped Classical in
def localized (s : ℝ) : InfiniteAdeleRing F :=
  fun w => if e : w = v then e.symm ▸ insertReal hv s else 0

open scoped Classical in
def factor (s : ℝ) : InfiniteAdeleRing F :=
  fun w => if e : w = v then e.symm ▸ insertReal hv (Real.exp s) else 1

omit [NumberField F] in
theorem factor_add (s t : ℝ) : factor hv s * factor hv t = factor hv (s+t) := by
  classical
  funext w
  change factor hv s w * factor hv t w = factor hv (s+t) w
  by_cases e : w = v
  · subst w; simp [factor,Real.exp_add]
  · simp [factor,e]

omit [NumberField F] in
theorem factor_zero : factor hv 0 = 1 := by
  classical
  funext w
  change factor hv 0 w = 1
  by_cases e : w = v
  · subst w; simp [factor]
  · simp [factor,e]

def realUnit (s : ℝ) : (InfiniteAdeleRing F)ˣ :=
  ⟨factor hv s,factor hv (-s),by rw [factor_add,add_neg_cancel,factor_zero],
    by rw [factor_add,neg_add_cancel,factor_zero]⟩

def expand (s : ℝ) : Global F := clock (realUnit hv s)
theorem expand_add (s t : ℝ) : expand hv s * expand hv t = expand hv (s+t) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change torusMatrix (realUnit hv s) * torusMatrix (realUnit hv t) = torusMatrix _
      rw [torus_mul,show realUnit hv s * realUnit hv t = realUnit hv (s+t) from
        Units.ext (factor_add hv s t)]
    · exact one_mul _
  · exact one_mul _

theorem expand_zero : expand hv 0 = 1 := by
  have e := expand_add hv 0 0
  rw [zero_add] at e
  exact mul_left_cancel (e.trans (mul_one _).symm)

theorem expand_neg (s : ℝ) : expand hv (-s) = (expand hv s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [expand_add,neg_add_cancel,expand_zero])

omit [NumberField F] in
theorem read_factor (s : ℝ) : infiniteRead v (factor hv s) = (Real.exp s : ℂ) := by
  change extensionEmbedding v (factor hv s v) = _
  simp [factor,read_real]

omit [NumberField F] in
theorem read_localized (s : ℝ) : infiniteRead v (localized hv s) = (s:ℂ) := by
  change extensionEmbedding v (localized hv s v) = _
  simp [localized,read_real]

theorem scaled_shift (r : Parabolic) (s a b : ℝ) :
    expand hv s * (motion r (localized hv a) (localized hv b)).val =
      (motion r (localized hv (Real.exp s ^ 2 * a))
        (localized hv (Real.exp s * b))).val * expand hv s := by
  have h (n : ℕ) (x : ℝ) : factor hv s ^ n * localized hv x =
      localized hv (Real.exp s ^ n * x) := by
    classical
    funext w
    change factor hv s w ^ n * localized hv x w = localized hv (Real.exp s ^ n * x) w
    by_cases e : w = v
    · subst w; simp [factor,localized]
    · simp [factor,localized,e]
  have h1 := h 1 b
  rw [pow_one,pow_one] at h1
  unfold expand
  rw [clock_exchange,show (realUnit hv s).val = factor hv s from rfl,h,h1]

def turn (R : Type) [CommRing R] : GSp R :=
  ⟨(⟨Matrix.J (Fin 2) R,-Matrix.J (Fin 2) R,
    by rw [Matrix.mul_neg,J_squared,neg_neg],by rw [Matrix.neg_mul,J_squared,neg_neg]⟩,1),by
    change (Matrix.J (Fin 2) R)ᵀ * Matrix.J (Fin 2) R * Matrix.J (Fin 2) R = (1:R) • _
    rw [J_transpose,Matrix.neg_mul,J_squared,neg_neg,one_mul,one_smul]⟩

theorem flip_real (s : ℝ) :
    ((turn (InfiniteAdeleRing F),1) : Global F) * expand hv s =
    expand hv (-s) * (turn (InfiniteAdeleRing F),1) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change Matrix.J (Fin 2) _ * torusMatrix (realUnit hv s) =
        torusMatrix (realUnit hv (-s)) * Matrix.J (Fin 2) _
      simp [Matrix.J,torusMatrix,realUnit,fromBlocks_multiply]
    · rfl
  · rfl

theorem dilation_character (η : Global F →* ℂ) (s : ℝ) :
    η (expand hv s) = 1 := by
  have h (z : ℝ) : η (expand hv z) = η (expand hv (-z)) := by
    let J : Global F := (turn (InfiniteAdeleRing F),1)
    have e := congrArg η (flip_real hv z)
    rw [map_mul,map_mul,mul_comm] at e
    exact mul_right_cancel₀ ((Group.isUnit J).map η).ne_zero e
  calc
    _ = η (expand hv (s/2)) * η (expand hv (s/2)) := by rw [← map_mul,expand_add,add_halves]
    _ = 1 := by
      conv_lhs => lhs; rw [h (s/2)]
      rw [← map_mul,expand_add,neg_add_cancel,expand_zero,map_one]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
