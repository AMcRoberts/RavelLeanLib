import Foundations.Substitutions.ComponentActions.IrreducibleOperator
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! An irreducible ORIGINAL matrix is observable from any one coordinate.
In particular every original letter reaches every other original letter
for an incidence matrix. No primitivity or auxiliary graph is an input. -/
namespace Foundations.Substitutions.ComponentActions

variable {A : Type*} [Fintype A] [DecidableEq A]

def coordinateOrbit (M : Matrix A A ℚ) (a : A) : (A → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun x k := (M^k).mulVec x a
  map_add' x y := by funext k; exact congrFun (Matrix.mulVec_add _ x y) a
  map_smul' c x := by funext k; exact congrFun (Matrix.mulVec_smul _ c x) a

def sequenceShift : Module.End ℚ (ℕ → ℚ) where
  toFun x k := x (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinateOrbit_injective (M : Matrix A A ℚ) (a : A)
    (irreducible : Irreducible M.charpoly) : Function.Injective (coordinateOrbit M a) := by
  apply intertwiner_injective_of_irreducible_charpoly M.mulVecLin sequenceShift
    (coordinateOrbit M a)
  · intro zero
    have contradiction := congrArg (fun f : (A → ℚ) →ₗ[ℚ] (ℕ → ℚ) => f (Pi.single a 1) 0) zero
    simpa [coordinateOrbit] using contradiction
  · intro x
    funext k
    change (M^k).mulVec (M.mulVec x) a=(M^(k+1)).mulVec x a
    rw [Matrix.mulVec_mulVec,← pow_succ]
  · simpa only [Matrix.charpoly_mulVecLin] using irreducible

/-- Pure rational operator statement. Nonnegativity is not required. -/
theorem exists_nonzero_power_entry (M : Matrix A A ℚ)
    (irreducible : Irreducible M.charpoly) (a b : A) : ∃ k : ℕ, (M^k) a b≠0 := by
  by_contra missing
  push Not at missing
  have observed : coordinateOrbit M a (Pi.single b 1)=coordinateOrbit M a 0 := by
    funext k
    simpa [coordinateOrbit,Matrix.mulVec_single_one] using missing k
  have zero := coordinateOrbit_injective M a irreducible observed
  have impossible := congrFun zero b
  simpa using impossible

end Foundations.Substitutions.ComponentActions
