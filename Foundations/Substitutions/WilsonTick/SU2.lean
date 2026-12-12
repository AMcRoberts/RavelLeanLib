import Mathlib

/-! SU(2) as unit quaternions: the algebraic identification.

`φ q = [[a + b i, c + d i], [-c + d i, a - b i]]` for `q = a + b i + c j + d k`.

* `φ_mul`, `φ_add`, `φ_star`: `φ` is a multiplicative, additive, star-preserving map.
* `φ_trace`: `Re tr (φ q) = 2 re q`.
* `φ_norm_sq`: `‖φ q‖² = 2 ‖q‖²` (Frobenius), so `‖φ u - φ u'‖ = √2 ‖u - u'‖`.
* `φ_staple`: `Re tr (φ u · φ s) / 2 = ⟪u, star s⟫`. So the one-link Wilson weight
  `exp (β Re tr (U S) / 2)` is `exp (κ ⟪u, c⟫)` with `κ = β ‖s‖`, `c = star s / ‖s‖`, which is the
  form used in `Radial`.
-/

namespace Foundations.Substitutions.WilsonTick.SU2

open Quaternion
open scoped Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

/-- The quaternion-to-matrix map. -/
def φ (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

theorem φ_mul (p q : ℍ[ℝ]) : φ (p * q) = φ p * φ q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [φ, Matrix.mul_apply, Fin.sum_univ_two] <;> apply Complex.ext <;> simp <;> ring

theorem φ_add (p q : ℍ[ℝ]) : φ (p + q) = φ p + φ q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [φ] <;> apply Complex.ext <;> simp <;> ring

theorem φ_star (q : ℍ[ℝ]) : φ (star q) = star (φ q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [φ, Matrix.star_apply] <;> apply Complex.ext <;> simp

theorem φ_trace (q : ℍ[ℝ]) : (φ q).trace.re = 2 * q.re := by
  simp [φ, Matrix.trace, Fin.sum_univ_two]; ring

theorem φ_norm_sq (q : ℍ[ℝ]) : ‖φ q‖ ^ 2 = 2 * ‖q‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [φ, Complex.sq_norm, Complex.normSq_mk]
  ring

theorem φ_dist (u u' : ℍ[ℝ]) : ‖φ u - φ u'‖ = Real.sqrt 2 * ‖u - u'‖ := by
  have h : φ u - φ u' = φ (u - u') := by
    rw [sub_eq_add_neg, sub_eq_add_neg, φ_add]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [φ] <;> apply Complex.ext <;> simp
  rw [h, ← Real.sqrt_sq (norm_nonneg (φ (u - u'))), φ_norm_sq, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg _)]

/-- The staple pairing: `Re tr (φ u · φ s) / 2 = ⟪u, star s⟫`. -/
theorem φ_staple (u s : ℍ[ℝ]) : (φ u * φ s).trace.re / 2 = inner ℝ u (star s) := by
  rw [← φ_mul, φ_trace, inner_def, star_star]; ring


/-! ### Nonlinear remainder of an ordered product

For factors `1 + x` in a normed ring with `‖1‖ = 1` (e.g. quaternions), the product is
`1 + ∑ x + R` with `‖R‖ ≤ ∏ (1 + ‖x‖) - 1 - ∑ ‖x‖`, which is second order in the `x`'s
(`prod_remainder`). On a face this separates the linear coboundary `∑ ± x` from the nonabelian
remainder. -/

section Remainder

variable {R : Type*} [NormedRing R] [NormOneClass R]

lemma prod_dev (l : List R) :
    ‖(l.map (1 + ·)).prod - 1‖ ≤ (l.map fun x => 1 + ‖x‖).prod - 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have e : (1 + a) * (l.map (1 + ·)).prod - 1 =
        ((l.map (1 + ·)).prod - 1) + a * (l.map (1 + ·)).prod := by noncomm_ring
    rw [e]
    have hP : ‖(l.map (1 + ·)).prod‖ ≤ (l.map fun x => 1 + ‖x‖).prod := by
      have := norm_sub_norm_le ((l.map (1 + ·)).prod) 1
      rw [norm_one] at this; linarith
    calc ‖((l.map (1 + ·)).prod - 1) + a * (l.map (1 + ·)).prod‖
        ≤ ‖(l.map (1 + ·)).prod - 1‖ + ‖a‖ * ‖(l.map (1 + ·)).prod‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
      _ ≤ ((l.map fun x => 1 + ‖x‖).prod - 1) + ‖a‖ * (l.map fun x => 1 + ‖x‖).prod := by
          gcongr
      _ = (1 + ‖a‖) * (l.map fun x => 1 + ‖x‖).prod - 1 := by ring

/-- **Nonlinear remainder**: `‖∏ (1 + x) - 1 - ∑ x‖ ≤ ∏ (1 + ‖x‖) - 1 - ∑ ‖x‖`. -/
theorem prod_remainder (l : List R) :
    ‖(l.map (1 + ·)).prod - 1 - l.sum‖ ≤ (l.map fun x => 1 + ‖x‖).prod - 1 - (l.map (‖·‖)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have e : (1 + a) * (l.map (1 + ·)).prod - 1 - (a + l.sum) =
        ((l.map (1 + ·)).prod - 1 - l.sum) + a * ((l.map (1 + ·)).prod - 1) := by noncomm_ring
    rw [e]
    have hd := prod_dev l
    calc ‖((l.map (1 + ·)).prod - 1 - l.sum) + a * ((l.map (1 + ·)).prod - 1)‖
        ≤ ‖(l.map (1 + ·)).prod - 1 - l.sum‖ + ‖a‖ * ‖(l.map (1 + ·)).prod - 1‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
      _ ≤ ((l.map fun x => 1 + ‖x‖).prod - 1 - (l.map (‖·‖)).sum) +
            ‖a‖ * ((l.map fun x => 1 + ‖x‖).prod - 1) := by gcongr
      _ = (1 + ‖a‖) * (l.map fun x => 1 + ‖x‖).prod - 1 - (‖a‖ + (l.map (‖·‖)).sum) := by ring

end Remainder
end

end Foundations.Substitutions.WilsonTick.SU2
