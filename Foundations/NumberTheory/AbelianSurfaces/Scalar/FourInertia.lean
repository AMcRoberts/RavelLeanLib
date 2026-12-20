/- Ravel Project, various models
Four conjugated inertia directions near the identity. A multiplier-one
word is read through its trace and its determinant at one; the first
surviving coefficient is the Gram determinant of the summed direction. -/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.FourInertia
open Matrix Polynomial

variable {K : Type*} [CommRing K]

/-- The reciprocal trace pair evaluated at one. For the multiplier-one
quartic `x⁴ - a x³ + b x² - a x + 1` the value at one is `2 - 2a + b`. -/
theorem discriminant_at_one (a b : K) :
    (a - 4) ^ 2 - 4 * (2 - 2 * a + b) = a ^ 2 - 4 * b + 8 := by
  ring

/-- `det (1 - W)` is the characteristic polynomial at one. -/
theorem det_one_sub {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n K) :
    (1 - W).det = W.charpoly.eval 1 := by
  rw [eval_charpoly, scalar_apply, diagonal_one]

/-- The trace-at-one form of a word `1 + ε M` in dimension four. -/
theorem word_expansion (ε : K) (M : Matrix (Fin 4) (Fin 4) K) :
    ((1 + ε • M).trace - 4) ^ 2 - 4 * (1 - (1 + ε • M)).det
      = ε ^ 2 * (M.trace ^ 2 - 4 * ε ^ 2 * M.det) := by
  rw [sub_add_cancel_left, ← neg_smul, det_smul, trace_add, trace_smul, trace_one]
  simp only [Fintype.card_fin, smul_eq_mul]
  ring

/-- The summed direction `V diag(r) Vᵀ J` has determinant `(∏ r) det(Vᵀ J V)`;
the latter is the squared Pfaffian of the Gram matrix of the four vectors. -/
theorem det_direction {n : Type*} [Fintype n] [DecidableEq n]
    (V J : Matrix n n K) (r : n → K) :
    (V * diagonal r * Vᵀ * J).det = (∏ i, r i) * (Vᵀ * J * V).det := by
  simp only [det_mul, det_transpose, det_diagonal]
  ring

end Foundations.NumberTheory.AbelianSurfaces.Scalar.FourInertia
