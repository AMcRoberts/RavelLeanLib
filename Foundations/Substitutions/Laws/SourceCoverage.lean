import Foundations.Substitutions.ParrySourceParam

/-! Law coverage of the checked source producer, with a concrete negative control.
These theorems concern the source stage. Downstream coverage must additionally
be discharged by its own producers on the same source.
-/
namespace Foundations.Substitutions.ParrySourceParam

open Foundations.FiniteAdelicCarrier.Executable

/-- Producer output and the internal irreducible-Pisot law coincide at the source boundary. -/
theorem sourceLaw_iff_internalLaw (rel : List ℤ) :
    SourceLaw rel ↔ GreedyMethod.InternalLaw rel := by
  constructor
  · intro hsource
    obtain ⟨p, hp⟩ := (stage_exists_iff_sourceLaw rel).2 hsource
    rw [← hp]
    exact p.law
  · intro hlaw
    have hok := GreedyMethod.betaInversion_available rel hlaw
    cases hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
    | error obstruction =>
      rw [hinv] at hok
      cases hok
    | ok inv =>
      obtain ⟨certificate, checked⟩ := GreedyMethod.has_greedyBoundCertificate rel hlaw
      exact ⟨inv, hinv, certificate, checked⟩

/-- A supplied law covers the source producer exactly when it implies the producer's law. -/
theorem sourceCoverage_iff_internalCoverage (provided : Law) :
    Covers provided ↔ Law.Covers provided GreedyMethod.InternalLaw := by
  constructor
  · intro h rel hrel
    exact (sourceLaw_iff_internalLaw rel).1 (h rel hrel)
  · intro h rel hrel
    exact (sourceLaw_iff_internalLaw rel).2 (h rel hrel)

theorem internalLaw_sourceCoverage : Covers GreedyMethod.InternalLaw :=
  fun rel hlaw => (sourceLaw_iff_internalLaw rel).2 hlaw

/-- Zero cannot supply the required beta inverse, independent of any search budget. -/
theorem not_sourceLaw_zero : ¬ SourceLaw [0] := by
  intro hsource
  obtain ⟨p, hp⟩ := (stage_exists_iff_sourceLaw [0]).2 hsource
  have hzero := p.rel0_ne
  rw [hp] at hzero
  exact hzero rfl

/-- The permissive law admits zero, giving a proved source-coverage failure. -/
theorem not_sourceCoverage_permissive : ¬ Covers Law.permissive := by
  intro hcover
  exact not_sourceLaw_zero (hcover [0] trivial)

#print axioms internalLaw_sourceCoverage
#print axioms not_sourceCoverage_permissive
end Foundations.Substitutions.ParrySourceParam
