import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The aim of a second factor: it points into the zero-length directions

Let `ℓ` be a left eigenvector of `M` for `β` (the tile lengths: `ℓ M = β ℓ`), and let `q` be
any polynomial with `q(β) ≠ 0` (a characteristic-polynomial factor other than the Perron
factor).  Then every vector killed by `q(M)` has zero length: `ℓ · v = 0`.

So the invariant directions of any additional factor of the characteristic polynomial lie
inside the kernel of the length functional of the Perron factor.  Motion along them changes
which tiles are present without moving any position visible to the Perron geometry.  This is
how `M` aims a second factor against the first.  For an invertible Pisot matrix there is no
such factor, and `Λ` is injective (`lam_injective_of_invertiblePisot`).
-/

open Polynomial Matrix

namespace PisotSpec

variable {n : ℕ}

theorem vecMul_aeval_of_left_eigen (M : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (β : ℝ)
    (hℓ : ℓ ᵥ* M = β • ℓ) (q : ℝ[X]) : ℓ ᵥ* aeval M q = q.eval β • ℓ := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp [map_add, Matrix.vecMul_add, hp, hr, add_smul]
  | monomial k c =>
    have hpow : ∀ k : ℕ, ℓ ᵥ* M ^ k = β ^ k • ℓ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hℓ, smul_smul, pow_succ]
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.vecMul_smul, hpow, smul_smul, mul_comm]

/-- **The aim lemma.**  Directions of a non-Perron factor have zero length. -/
theorem aim_zero_length (M : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (β : ℝ)
    (hℓ : ℓ ᵥ* M = β • ℓ) (q : ℝ[X]) (hq : q.eval β ≠ 0) (v : Fin n → ℝ)
    (hv : aeval M q *ᵥ v = 0) : ℓ ⬝ᵥ v = 0 := by
  have h := congrArg (fun w => w ⬝ᵥ v) (vecMul_aeval_of_left_eigen M ℓ β hℓ q)
  simp only [← Matrix.dotProduct_mulVec, hv, dotProduct_zero, smul_dotProduct, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left hq

end PisotSpec
