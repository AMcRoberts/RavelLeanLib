import Implementation.Substitutions.SourcePhysicalRealization
import Implementation.Substitutions.SourceNeighborStored
import Implementation.Substitutions.WorkedExamples_LawAcceptance

/-! # The exact multiplicity method and its physical interpretation

The target is stated in exact form.  The method takes a source and a budget and either produces a
checked neighbor certificate `NeighborData` or fails; `valid` is the executable check
`neighborCheck`; soundness is `searchedAccepted_check_at`.  A valid certificate *is* the witness:
the soundness theorem `pmult_eq_one_of_neighborCheck` turns it into multiplicity one, and the
physical realization of this development turns that into the physical spectral component.  No
abstract multiplicity hypothesis appears; coverage of the method over a law is the project's own
exact-method notion (finite completion of the executable search). -/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

/-- The budgeted neighbor search, with its checked certificate as output. -/
def neighborMethod : ExactMethod ParrySourceParam (fun p => NeighborData p) (ℕ × ℕ) where
  execute p b := (searchedAccepted p b.1 b.2).map (·.1)
  valid p D := neighborCheck p D = true
  sound := by
    intro p b D h
    obtain ⟨⟨D', flag⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact searchedAccepted_check_at p D' flag b.1 b.2 hs

/-- The same search, over the pairs `(relation, source)` consumed by the physical stage. -/
def neighborPhysicalMethod : ExactMethod (Σ _rel : List ℤ, ParrySourceParam)
    (fun input => NeighborData input.2) ℕ where
  execute input b := neighborMethod.execute input.2 (b, b)
  valid input D := neighborCheck input.2 D = true
  sound := by
    intro input b D h
    exact neighborMethod.sound input.2 (b, b) D h

/-- **A valid certificate is a physical spectral component**, with the certificate as the
witness: soundness gives multiplicity one, the realization gives the component. -/
noncomputable def physicalComponentOfNeighborCheck (p : ParrySourceParam) (D : NeighborData p)
    (h : neighborCheck p D = true) : PhysicalSpectrumComponent p :=
  physicalComponentOfMultiplicityOne p (pmult_eq_one_of_neighborCheck p D h)

/-- The exact-method record, with every field supplied except the finite-completion evidence
`physicalCoverage` (the totality of the search over the admitted rows). -/
noncomputable def coveredExactPhysicalOfNeighbor (provided : Law)
    (sourceCoverage : ParrySourceParam.Covers provided)
    (physicalCoverage : neighborPhysicalMethod.Covers
      (fun input => provided input.1 ∧ checkedSourceMethod.valid input.1 input.2)) :
    CoveredExactPhysicalMethodologies provided where
  Artifact := fun p => NeighborData p
  physicalMethod := neighborPhysicalMethod
  interpret := fun input D h => physicalComponentOfNeighborCheck input.2 D h
  sourceCoverage := sourceCoverage
  physicalCoverage := physicalCoverage

#print axioms physicalComponentOfNeighborCheck
#print axioms coveredExactPhysicalOfNeighbor

end Implementation.Substitutions.SourceCoordinates
