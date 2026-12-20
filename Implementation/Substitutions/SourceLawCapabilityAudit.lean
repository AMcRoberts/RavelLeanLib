import Implementation.Substitutions.SourceLawSpectralBoundary
import Foundations.Substitutions.GreedyCertificateSearch

/-!
# Law-to-Boundary capability audit

This file adds no new spectral mathematics.  It exposes the totality statements already
proved by the row, adelic, and window-generator layers in the form consumed by the law-level
Boundary.

The intended reading is: once the upstream method has produced a `ParrySourceParam` for a
relation admitted by the supplied law, every downstream spectral argument required by this
Boundary is available for that *same* source.  A bounded executable search may still fail to
materialize the upstream source at a particular budget; that execution fact does not weaken
these mathematical totality statements.
-/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral

/-- Audit of the downstream spectral obligations for one already-constructed source.
No choice, existence witness, or additional semantic hypothesis is required below this point. -/
theorem downstream_spectral_arguments_total (p : ParrySourceParam) :
    Nonempty (RowEigenfunctionData p) ∧
      Nonempty (AdelicRowEigenfunctionData p) ∧
        Nonempty (WindowGeneratorSpectralInput p) := by
  exact ⟨⟨rowEigenfunctionData p⟩,
    ⟨adelicRowEigenfunctionData p⟩,
    ⟨windowGeneratorSpectralInput p⟩⟩

/-- Bubble the upstream coverage guarantee through every spectral argument needed by the
Boundary.  This is the compositional law-level statement: the downstream layer does not inspect
or re-prove the supplied law; it consumes only the source-coverage theorem exported upstream. -/
theorem coveredLaw_downstream_spectral_arguments
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ p : ParrySourceParam, p.rel = rel ∧
      Nonempty (RowEigenfunctionData p) ∧
      Nonempty (AdelicRowEigenfunctionData p) ∧
      Nonempty (WindowGeneratorSpectralInput p) := by
  have hsource : ParrySourceParam.SourceLaw rel := hcover rel hrel
  obtain ⟨p, hp⟩ := (ParrySourceParam.stage_exists_iff_sourceLaw rel).2 hsource
  rcases downstream_spectral_arguments_total p with ⟨hrow, hadelic, hwindow⟩
  exact ⟨p, hp, hrow, hadelic, hwindow⟩

/-- The same audit stated at the actual spectral Boundary.  Coverage of the supplied law is
sufficient to construct the complete Boundary payload for every admitted relation. -/
theorem coveredLaw_spectralBoundary_total
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    Nonempty (LawSpectralBoundaryData rel) :=
  lawSpectralBoundaryData_exists_of_coveredLaw provided hcover rel hrel

/-- Existing upstream totality for the internal-method law therefore bubbles all the way to the
spectral Boundary.  This theorem adds no new admission test and no converse classification. -/
theorem internalLaw_downstream_spectral_arguments
    (rel : List ℤ) (hlaw : GreedyMethod.InternalLaw rel) :
    ∃ p : ParrySourceParam, p.rel = rel ∧
      Nonempty (RowEigenfunctionData p) ∧
      Nonempty (AdelicRowEigenfunctionData p) ∧
      Nonempty (WindowGeneratorSpectralInput p) :=
  coveredLaw_downstream_spectral_arguments GreedyMethod.InternalLaw
    internalLaw_sourceCoverage rel hlaw

end Implementation.Substitutions.SourceCoordinates

namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable


/-- A stage-0 executable failure refutes the exact producer sufficiency predicate consumed by
the row pipeline.  It does not classify the user's law and does not assert spectral failure. -/
theorem classifyRelation_lawFails_not_sourceLaw
    (rel : List ℤ) (levels : ℕ)
    (o : BetaInverseObstruction ⟨rel.length, rel.map Neg.neg⟩)
    (h : classifyRelation rel levels = .lawFails o) :
    ¬ ParrySourceParam.SourceLaw rel := by
  rintro ⟨inv, hinv, C, hc⟩
  unfold classifyRelation at h
  rw [hinv] at h
  cases hs : searchCertificateFuel rel inv levels with
  | none => simp [classifyRelationFromInverse, hs] at h
  | some D => simp [classifyRelationFromInverse, hs] at h

/-- Producer sufficiency is enough for eventual executable certification of this row.  The user
law is deliberately absent: by the row stage it has already done its job. -/
theorem sourceLaw_eventually_certified
    (rel : List ℤ) (hsource : ParrySourceParam.SourceLaw rel) :
    ∃ N, ∀ M, N ≤ M → ∃ (C : GreedyBoundCertificate rel) (hc : C.check = true),
      classifyRelation rel M = .certified C hc := by
  obtain ⟨inv, hinv, C, hc⟩ := hsource
  let p := ParrySourceParam.ofCertified rel inv hinv C hc
  exact classifyRelation_certified_of_law rel p.law

/-- Row-level eventual materialization from producer sufficiency alone. The user law has already
been checked before this theorem is entered. If a bounded run exhausts its budget, `hsource` still
provides the semantic fallback used by the boundary theorem above. -/
theorem sourceLaw_eventually_spectralBoundary
    (rel : List ℤ) (hsource : ParrySourceParam.SourceLaw rel) :
    ∃ N, ∀ M, N ≤ M →
      ∃ (inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩)
        (hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ = .ok inv)
        (C : GreedyBoundCertificate rel) (hc : C.check = true),
          classifyRelation rel M = .certified C hc ∧
          let p := ParrySourceParam.ofCertified rel inv hinv C hc
          Nonempty (RowEigenfunctionData p) ∧
          Nonempty (AdelicRowEigenfunctionData p) ∧
          Nonempty (WindowGeneratorSpectralInput p) ∧
          Nonempty (LawSpectralBoundaryData rel) := by
  obtain ⟨inv, hinv, C0, hc0⟩ := hsource
  let p0 := ParrySourceParam.ofCertified rel inv hinv C0 hc0
  obtain ⟨N, hN⟩ := sourceLaw_eventually_certified rel p0.sourceLaw
  refine ⟨N, fun M hM => ?_⟩
  obtain ⟨C, hc, hclass⟩ := hN M hM
  let p := ParrySourceParam.ofCertified rel inv hinv C hc
  have hrow : Nonempty (RowEigenfunctionData p) := ⟨rowEigenfunctionData p⟩
  have hadelic : Nonempty (AdelicRowEigenfunctionData p) := ⟨adelicRowEigenfunctionData p⟩
  have hwindow : Nonempty (WindowGeneratorSpectralInput p) := ⟨windowGeneratorSpectralInput p⟩
  have hboundary : Nonempty (LawSpectralBoundaryData rel) :=
    lawSpectralBoundaryData_exists_of_sourceLaw rel p.sourceLaw
  exact ⟨inv, hinv, C, hc, hclass, hrow, hadelic, hwindow, hboundary⟩

/-- Executable/eventual coverage for an arbitrary incoming law.  The downstream method does not
inspect or classify that law; it consumes only the compatibility proof saying that admitted rows
satisfy the method's private requirements. -/
theorem coveredLaw_eventually_spectralBoundary
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ N, ∀ M, N ≤ M →
      ∃ (inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩)
        (hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ = .ok inv)
        (C : GreedyBoundCertificate rel) (hc : C.check = true),
          classifyRelation rel M = .certified C hc ∧
          let p := ParrySourceParam.ofCertified rel inv hinv C hc
          Nonempty (RowEigenfunctionData p) ∧
          Nonempty (AdelicRowEigenfunctionData p) ∧
          Nonempty (WindowGeneratorSpectralInput p) ∧
          Nonempty (LawSpectralBoundaryData rel) :=
  sourceLaw_eventually_spectralBoundary rel (hcover rel hrel)

end Implementation.Substitutions.SourceCoordinates
