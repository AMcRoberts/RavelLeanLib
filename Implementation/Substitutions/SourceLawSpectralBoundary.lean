import Implementation.Substitutions.SourceAdelicEigenfunction
import Implementation.Substitutions.SourceWindowGeneratorSpectralInput

/-! # Law-level spectral boundary wiring

The lower layers already prove their own totality.  This file only composes those guarantees.
A supplied law is covered when its admitted relations reach `ParrySourceParam.SourceLaw`; once a
source exists, the row eigenfunction, adelic realization, and window-generator spectral input are
total functions with no further semantic gate.

No converse classification of the supplied law is asserted here.
-/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable

/-- Everything the spectral boundary needs for one relation.  The source is part of the witness,
so all downstream artifacts are guaranteed to refer to the same admitted row. -/
structure LawSpectralBoundaryData (rel : List ℤ) where
  source : ParrySourceParam
  source_relation : source.rel = rel
  adelic : AdelicRowEigenfunctionData source
  window : WindowGeneratorSpectralInput source

/-- Semantic row-level constructor. Once producers have materialized a checked source, the
spectral-boundary certificate does not consult the user law again.  Its adelic and real-flow
fields are semantic objects; exact evaluator-facing reports remain in the computational row API. -/
noncomputable def lawSpectralBoundaryDataOfSource (p : ParrySourceParam) :
    LawSpectralBoundaryData p.rel :=
  ⟨p, rfl, adelicRowEigenfunctionData p, windowGeneratorSpectralInput p⟩

/-- Semantic row-level fallback. If producers can prove that the exact checked source artifacts
exist but a bounded run did not materialize them, the same boundary conclusion still follows at
Prop level. No law hypothesis is used at this stage. -/
theorem lawSpectralBoundaryData_exists_of_sourceLaw
    (rel : List ℤ) (hsource : ParrySourceParam.SourceLaw rel) :
    Nonempty (LawSpectralBoundaryData rel) := by
  obtain ⟨p, hp⟩ := (ParrySourceParam.stage_exists_iff_sourceLaw rel).2 hsource
  subst rel
  exact ⟨lawSpectralBoundaryDataOfSource p⟩

/-- Once the method's internally sourced law covers a supplied law, every relation admitted by the
supplied law reaches the spectral boundary.  Nothing below the source constructor adds another
semantic admission condition.  This remains Prop-level: the witness is introduced only inside the
existence proof, with no `Classical.choose` extractor. -/
theorem lawSpectralBoundaryData_exists_of_coveredLaw
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    Nonempty (LawSpectralBoundaryData rel) := by
  exact lawSpectralBoundaryData_exists_of_sourceLaw rel (hcover rel hrel)

/-- Exact semantic coverage statement at the spectral Boundary: the supplied law reaches this
Boundary for every admitted relation iff the method's already-proved source coverage reaches every
relation of that law.  This is wiring, not a second proof of the law. -/
theorem lawSpectralBoundary_covers_iff (provided : Law) :
    (∀ rel, provided rel → Nonempty (LawSpectralBoundaryData rel)) ↔
      ParrySourceParam.Covers provided := by
  constructor
  · intro h rel hrel
    obtain ⟨D⟩ := h rel hrel
    rw [← D.source_relation]
    exact D.source.sourceLaw
  · intro hcover rel hrel
    exact lawSpectralBoundaryData_exists_of_coveredLaw provided hcover rel hrel

/-- Existing upstream internal-method totality supplies exactly the two artifacts consumed by
`ParrySourceParam`: beta inversion and an accepted greedy certificate.  This is a one-way coverage
theorem only; no equivalence between laws is asserted. -/
theorem internalLaw_sourceCoverage :
    ParrySourceParam.Covers GreedyMethod.InternalLaw := by
  intro rel hlaw
  have hok := GreedyMethod.betaInversion_available rel hlaw
  cases hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | error obstruction =>
      rw [hinv] at hok
      cases hok
  | ok inv =>
      obtain ⟨C, hC⟩ := GreedyMethod.has_greedyBoundCertificate rel hlaw
      exact ⟨inv, hinv, C, hC⟩

/-- Therefore every relation admitted by the internal-method law reaches the spectral Boundary.
Any bounded execution failure upstream is only a budget statement: the mathematical Boundary data
exists for the relation. -/
theorem internalLaw_spectralBoundary
    (rel : List ℤ) (hlaw : GreedyMethod.InternalLaw rel) :
    Nonempty (LawSpectralBoundaryData rel) :=
  (lawSpectralBoundary_covers_iff GreedyMethod.InternalLaw).2
    internalLaw_sourceCoverage rel hlaw

end Implementation.Substitutions.SourceCoordinates

namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable

/-- Convert compatibility with the private method law into the checked source coverage consumed by
all downstream spectral modules.  This is the only semantic bridge needed from an incoming law. -/
theorem sourceCoverage_of_internalCoverage
    (provided : Law) (hcover : Law.Covers provided GreedyMethod.InternalLaw) :
    ParrySourceParam.Covers provided := by
  intro rel hrel
  exact internalLaw_sourceCoverage rel (hcover rel hrel)

end Implementation.Substitutions.SourceCoordinates
