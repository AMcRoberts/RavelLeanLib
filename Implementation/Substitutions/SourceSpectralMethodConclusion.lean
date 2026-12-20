import Implementation.Substitutions.SourceWindowGeneratorSpectralInput
import Foundations.Substitutions.Laws.SourceCoverage

/-! # Honest spectral coverage for a user-provided law

The spectral method owns exactly one admission predicate: `ParrySourceParam.SourceLaw`.
It is defined from the checked artifacts consumed by the source constructor itself.

A user-provided `Law` is *covered* when every relation admitted by that law is admitted by
`SourceLaw`.  No named benchmark law is built into this interface, and no converse inclusion is
claimed.  Thus the conclusion records exactly what is known about the totality of the method.

Because an arbitrary `Law` is a proposition-valued predicate, coverage is theorem-level data in
general, not a computable Boolean decision.  Positive coverage is witnessed by an implication;
negative coverage can be witnessed by one admitted relation outside `SourceLaw`.
-/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral

/-- Honest spectral coverage of a user-provided law by the method's internally sourced law. -/
def ProvidedLawSpectralCoverage (provided : Law) : Prop :=
  ParrySourceParam.Covers provided

/-- Coverage means exactly one-way inclusion of the provided law in the method's source law. -/
theorem providedLawSpectralCoverage_iff_sourceLaw (provided : Law) :
    ProvidedLawSpectralCoverage provided ↔
      ∀ rel, provided rel → ParrySourceParam.SourceLaw rel :=
  Iff.rfl

/-- The factory-facing formulation of the same coverage statement.  This is an exact iff:
a provided law is covered precisely when every relation it admits has factory-formable spectral
input. -/
theorem providedLawSpectralCoverage_iff_factoryFormable (provided : Law) :
    ProvidedLawSpectralCoverage provided ↔
      ∀ rel, provided rel → Nonempty (CoveredWindowGeneratorSpectralInput rel) :=
  (coveredWindowGeneratorSpectralInput_covers_iff provided).symm

/-- Totality of the spectral component on the method's own admission predicate.  This is the
component-level totality statement: no additional spectral hypothesis is required once
`SourceLaw rel` is known. -/
theorem sourceLaw_windowGeneratorSpectralInput_total (rel : List ℤ)
    (hsource : ParrySourceParam.SourceLaw rel) :
    Nonempty (CoveredWindowGeneratorSpectralInput rel) := by
  obtain ⟨p, hp⟩ := (ParrySourceParam.stage_exists_iff_sourceLaw rel).2 hsource
  exact ⟨⟨p, hp, windowGeneratorSpectralInput p⟩⟩

/-- Under an honest coverage proof for the supplied law, every row admitted by that law receives
the complete factory-facing eigenfunction package. -/
theorem windowGeneratorSpectralInput_of_coveredLaw
    (provided : Law) (hcoverage : ProvidedLawSpectralCoverage provided)
    (rel : List ℤ) (hrel : provided rel) :
    Nonempty (CoveredWindowGeneratorSpectralInput rel) :=
  sourceLaw_windowGeneratorSpectralInput_total rel (hcoverage rel hrel)

/-- A single counterexample to inclusion is an honest proof that the supplied law is not fully
covered by the method. -/
theorem not_providedLawSpectralCoverage_of_counterexample
    (provided : Law) (rel : List ℤ) (hrel : provided rel)
    (houtside : ¬ ParrySourceParam.SourceLaw rel) :
    ¬ ProvidedLawSpectralCoverage provided := by
  intro hcoverage
  exact houtside (hcoverage rel hrel)

/-- The row-level eigenfunction package and the window-generator package report the same law
coverage. -/
theorem providedLawSpectralCoverage_iff_rowEigenfunctions (provided : Law) :
    ProvidedLawSpectralCoverage provided ↔
      ∀ rel, provided rel → Nonempty (CoveredRowEigenfunctionData rel) :=
  (coveredRowEigenfunctionData_covers_iff provided).symm

/-- The irreducible-Pisot law is covered by the checked source and row-artifact producer. -/
theorem internalLaw_providedLawSpectralCoverage :
    ProvidedLawSpectralCoverage GreedyMethod.InternalLaw :=
  ParrySourceParam.internalLaw_sourceCoverage

/-- The permissive law is a proved negative control, using the admitted zero relation. -/
theorem permissive_not_providedLawSpectralCoverage :
    ¬ ProvidedLawSpectralCoverage Law.permissive :=
  ParrySourceParam.not_sourceCoverage_permissive

end Implementation.Substitutions.SourceCoordinates
