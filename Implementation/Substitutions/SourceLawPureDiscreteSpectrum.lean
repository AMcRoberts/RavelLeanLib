import Implementation.Substitutions.SourceLawCapabilityAudit
import Implementation.Substitutions.ParryFinalConclusion
import Implementation.Substitutions.SourceCoordinateArtifacts
import Foundations.Spectral.CompanionSolenoidSpectrum

/-!
# Law-level pure discrete spectrum

The row-level spectral endpoint is the row's canonical Haar `L²` translation profile on its
companion solenoid.  Haar invariance, Fourier-character completeness, and the eigenfunction
calculation are proved in `Foundations.Spectral.CompanionSolenoidSpectrum`; this file only wires
those results to the checked-source/law pipeline.

The user-supplied law is consulted only at the law boundary through `ParrySourceParam.Covers`.
Once a concrete source exists, the row conclusion depends only on that source.  If bounded
classification exhausts its budget, `SourceLaw` supplies the semantic fallback and the same row
spectral conclusion follows without rerunning the user law.
-/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable

/-- The canonical Haar/Fourier spectral profile attached to a materialized row. -/
noncomputable abbrev rowSpectralProfile (p : ParrySourceParam) :=
  CompanionSolenoid.profile (companion p) (direction p)

/-- Row-level spectral conclusion from materialized producer output.  No user law and no external
configuration/conjugacy provider appears here: the row already carries the companion, direction,
Haar measure, Fourier characters, and their completeness theorem. -/
theorem source_pureDiscrete (p : ParrySourceParam) :
    Nonempty (LawSpectralBoundaryData p.rel) ∧
      PureDiscreteSpectra (rowSpectralProfile p) := by
  exact ⟨⟨lawSpectralBoundaryDataOfSource p⟩,
    CompanionSolenoid.pureDiscrete (companion p) (direction p)⟩

/-- Semantic row-level fallback used when bounded computation exhausts its budget.  Producer
sufficiency (`SourceLaw`) is enough to recover a semantic source and hence the same terminal
Haar/Fourier pure-discrete conclusion; the user law is not consulted again. -/
theorem sourceLaw_pureDiscrete
    (rel : List ℤ) (hsource : ParrySourceParam.SourceLaw rel) :
    ∃ p : ParrySourceParam, p.rel = rel ∧
      Nonempty (LawSpectralBoundaryData rel) ∧
      PureDiscreteSpectra (rowSpectralProfile p) := by
  obtain ⟨p, hp⟩ := (ParrySourceParam.stage_exists_iff_sourceLaw rel).2 hsource
  subst rel
  rcases source_pureDiscrete p with ⟨hb, hs⟩
  exact ⟨p, rfl, hb, hs⟩

/-- Pure-discrete row spectrum under an arbitrary supplied law.  Coverage is checked once at the
law boundary; below it the theorem consumes only the resulting checked-source sufficiency. -/
theorem coveredLaw_pureDiscrete
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ p : ParrySourceParam, p.rel = rel ∧
      Nonempty (LawSpectralBoundaryData rel) ∧
      PureDiscreteSpectra (rowSpectralProfile p) := by
  exact sourceLaw_pureDiscrete rel (hcover rel hrel)

/-- Bounded execution eventually materializes the exact row certificate and reaches the same
terminal pure-discrete spectrum.  This is the computational branch; `sourceLaw_pureDiscrete` is
its semantic budget-exhaustion fallback. -/
theorem coveredLaw_eventually_pureDiscrete
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ N, ∀ M, N ≤ M →
      ∃ (inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩)
        (hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ = .ok inv)
        (C : GreedyBoundCertificate rel) (hc : C.check = true),
          classifyRelation rel M = .certified C hc ∧
          let p := ParrySourceParam.ofCertified rel inv hinv C hc
          Nonempty (LawSpectralBoundaryData rel) ∧
          PureDiscreteSpectra (rowSpectralProfile p) := by
  obtain ⟨N, hN⟩ := coveredLaw_eventually_spectralBoundary provided hcover rel hrel
  refine ⟨N, fun M hM => ?_⟩
  obtain ⟨inv, hinv, C, hc, hclass, _, _, _, hboundary⟩ := hN M hM
  let p := ParrySourceParam.ofCertified rel inv hinv C hc
  have hpure : PureDiscreteSpectra (rowSpectralProfile p) :=
    CompanionSolenoid.pureDiscrete (companion p) (direction p)
  exact ⟨inv, hinv, C, hc, hclass, hboundary, hpure⟩

/-- **Terminal spectral conclusion of an admitted row.**  The same concrete source that produces
`parryConclusionWitness` also fixes the canonical Haar translation profile; the existing Fourier
character theorem proves that profile has pure discrete spectrum. -/
theorem source_pureDiscreteSpectra (p : ParrySourceParam) :
    PureDiscreteSpectra (rowSpectralProfile p) :=
  (source_pureDiscrete p).2

/-- The geometric final conclusion and terminal pure-discrete spectrum are available from the same
row source, with no external configuration/conjugacy argument. -/
theorem source_finalConclusion_with_pureDiscrete (p : ParrySourceParam) :
    Foundations.Substitutions.Semantics.LawConclusion
        parrySchema () () p (Implementation.Substitutions.parryCarrier p) ∧
      PureDiscreteSpectra (rowSpectralProfile p) :=
  ⟨Implementation.Substitutions.parry_lawConclusion p, source_pureDiscreteSpectra p⟩

end Implementation.Substitutions.SourceCoordinates
