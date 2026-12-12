import Foundations.Substitutions.ComponentActions.IrreducibleOperator
import Foundations.Substitutions.ComponentActions.PointedHistory
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Rational component exclusion for the actual source-history coordinates.
Ordered histories remain distinct data even when their Parikh vectors agree. -/
namespace Foundations.Substitutions.ComponentActions
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.Substitutions.ComponentActions.PointedHistory

variable {A : Type*} [Fintype A] [DecidableEq A]

def sourceOperator (I : Input A) : Module.End ℚ (Coord A) where
  toFun := act I
  map_add' := act_add I
  map_smul' := act_smul I

def sourceMatrix (I : Input A) : Matrix A A ℚ :=
  (incidenceMatrix I.substitution).map (fun n : ℕ => (n : ℚ))

theorem sourceOperator_eq_matrix (I : Input A) :
    sourceOperator I = (sourceMatrix I).mulVecLin := by
  ext v a
  simp [sourceOperator, sourceMatrix, act, incidence, incidenceMatrix,
    Matrix.mulVec, dotProduct]

theorem sourceOperator_charpoly (I : Input A) :
    (sourceOperator I).charpoly = (sourceMatrix I).charpoly := by
  rw [sourceOperator_eq_matrix, Matrix.charpoly_mulVecLin]

def sourceObservation (I : Input A) {n : ℕ}
    (weights : A → QCoordinateState n) : Coord A →ₗ[ℚ] QCoordinateState n where
  toFun := coordinateMap I weights
  map_add' := coordinateMap_add I weights
  map_smul' := coordinateMap_smul I weights

theorem sourceObservation_nonzero_of_letter (I : Input A) {n : ℕ}
    (weights : A → QCoordinateState n) (a : A) (present : weights a ≠ 0) :
    sourceObservation I weights ≠ 0 := by
  intro zero
  apply present
  have h := LinearMap.congr_fun zero (basis a)
  change coordinateMap I weights (basis a) = 0 at h
  rw [coordinateMap_basis] at h
  exact h

def fieldOperator (R : ExactPowerBasisRing) : Module.End ℚ (QCoordinateState R.rank) where
  toFun := rationalBetaMul R
  map_add' := rationalBetaMul_add R
  map_smul' := rationalBetaMul_smul R

/-- Arbitrary actual words, not a canonical substitution family. -/
theorem sourceObservation_injective (I : Input A) (R : ExactPowerBasisRing)
    (weights : A → QCoordinateState R.rank)
    (nonzero : sourceObservation I weights ≠ 0)
    (compatible : LetterIntertwines I R weights)
    (irreducible : Irreducible (sourceOperator I).charpoly) :
    Function.Injective (coordinateMap I weights) :=
  intertwiner_injective_of_irreducible_charpoly (sourceOperator I) (fieldOperator R)
    (sourceObservation I weights) nonzero
    (coordinateMap_act I R weights compatible) irreducible

/-- Equal exact observations cannot hide a nonzero rational difference when
the characteristic polynomial of the full source operator is irreducible. -/
theorem equal_observations_equal_source_vectors (I : Input A)
    (R : ExactPowerBasisRing) (weights : A → QCoordinateState R.rank)
    (nonzero : sourceObservation I weights ≠ 0)
    (compatible : LetterIntertwines I R weights)
    (irreducible : Irreducible (sourceOperator I).charpoly)
    (x y : Coord A) (same : coordinateMap I weights x = coordinateMap I weights y) :
    x = y := sourceObservation_injective I R weights nonzero compatible irreducible same

/-- Apply component exclusion to the chronological prefixes of actual legal
histories. This concludes equality of full rational prefix counts, not merger
of ordered histories or a spectral multiplicity conclusion. -/
theorem actual_history_prefix_counts_equal (I : Input A)
    (R : ExactPowerBasisRing) (weights : A → QCoordinateState R.rank)
    (nonzero : sourceObservation I weights ≠ 0)
    (compatible : LetterIntertwines I R weights)
    (irreducible : Irreducible (sourceOperator I).charpoly)
    {s t u v : MarkedWord A} {es fs : List (Edge I)}
    (left : LegalHistory I s es t) (right : LegalHistory I u fs v)
    (same : coordinateMap I weights
        (value I es.reverse + iterate I es.length s.prefix) =
      coordinateMap I weights (value I fs.reverse + iterate I fs.length u.prefix)) :
    t.prefix = v.prefix := by
  rw [left.prefix_formula I, right.prefix_formula I]
  exact equal_observations_equal_source_vectors I R weights nonzero compatible
    irreducible _ _ same

theorem invisible_nonzero_difference_excludes_irreducibility (I : Input A)
    (R : ExactPowerBasisRing) (weights : A → QCoordinateState R.rank)
    (nonzero : sourceObservation I weights ≠ 0)
    (compatible : LetterIntertwines I R weights)
    (x y : Coord A) (distinct : x ≠ y)
    (same : coordinateMap I weights x = coordinateMap I weights y) :
    ¬ Irreducible (sourceOperator I).charpoly := by
  intro irreducible
  exact distinct (equal_observations_equal_source_vectors I R weights nonzero
    compatible irreducible x y same)

#print axioms sourceObservation_injective
#print axioms actual_history_prefix_counts_equal
#print axioms invisible_nonzero_difference_excludes_irreducibility
end Foundations.Substitutions.ComponentActions
