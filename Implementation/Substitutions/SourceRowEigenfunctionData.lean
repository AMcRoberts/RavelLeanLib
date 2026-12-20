import Implementation.Substitutions.SourceSolenoidCoordinates
import Foundations.Spectral.PadicProductFormula

/-! # Factory-ready eigenfunction data for one Parry row

This module packages exactly the substitution-side spectral datum needed by a downstream
window/seed factory.  Conjugacy is deliberately external: it is assumed handled elsewhere.

The payload is intentionally narrower than `ParryCoordinateArtifacts`: no neighbor graph,
window geometry, tile atlas, or seed-phase machinery is required merely to supply the row
character and its flow eigenvalue.  This keeps the spectral component independent of those
later geometric consumers.
-/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable

/-- Per-row spectral payload: every requested finite-level character, its exact real-flow
frequency, and the proof that the character is an eigenfunction at that frequency.  The
rational p-adic product formula records compatibility with the adelic diagonal convention. -/
structure RowEigenfunctionData (p : ParrySourceParam) where
  character : FrequencyRequest → PhaseSpace p → ℂ
  eigenvalue : FrequencyRequest → ℝ
  character_eq : ∀ r, character r = SourceCoordinates.character p r
  eigenvalue_eq : ∀ r, eigenvalue r =
    CompanionSolenoid.frequency (companion p) (direction p) r.level (coefficients p r)
  isEigenfunction : ∀ r,
    IsFlowEigenfunction (flow p) (eigenvalue r) (character r)
  rational_padic_product : ∀ (d : ℕ), d ≠ 0 → ∀ q : ℚ, q.den ∣ d →
    ∏ prime ∈ d.primeFactors, PadicCharacter.psi prime q =
      Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))

/-- Canonical row spectral payload.  No row-specific spectral witness is requested from the
caller once the `ParrySourceParam` is available. -/
noncomputable def rowEigenfunctionData (p : ParrySourceParam) : RowEigenfunctionData p where
  character := SourceCoordinates.character p
  eigenvalue := fun r =>
    CompanionSolenoid.frequency (companion p) (direction p) r.level (coefficients p r)
  character_eq := fun _ => rfl
  eigenvalue_eq := fun _ => rfl
  isEigenfunction := character_eigenfunction p
  rational_padic_product := PadicCharacter.prod_psi

/-- A row package whose source relation is definitionally tracked. -/
structure CoveredRowEigenfunctionData (rel : List ℤ) where
  source : ParrySourceParam
  source_relation : source.rel = rel
  spectral : RowEigenfunctionData source

/-- Every admitted source row has the factory-ready spectral package. -/
noncomputable def coveredRowEigenfunctionData (p : ParrySourceParam) :
    CoveredRowEigenfunctionData p.rel :=
  ⟨p, rfl, rowEigenfunctionData p⟩

/-- Coverage of an arbitrary user-provided law is measured only against the method's
internally sourced law.  No named benchmark law is built into this statement. -/
theorem coveredRowEigenfunctionData_of_providedLaw
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    Nonempty (CoveredRowEigenfunctionData rel) := by
  have hsource : ParrySourceParam.SourceLaw rel := hcover rel hrel
  obtain ⟨p, hp⟩ := (ParrySourceParam.stage_exists_iff_sourceLaw rel).2 hsource
  exact ⟨⟨p, hp, rowEigenfunctionData p⟩⟩

/-- Honest coverage characterization for a supplied law: the row-eigenfunction method covers
that law exactly when the method's intrinsic source law covers it. -/
theorem coveredRowEigenfunctionData_covers_iff (provided : Law) :
    (∀ rel, provided rel → Nonempty (CoveredRowEigenfunctionData rel)) ↔
      ParrySourceParam.Covers provided := by
  constructor
  · intro h rel hrel
    obtain ⟨D⟩ := h rel hrel
    rw [← D.source_relation]
    exact D.source.sourceLaw
  · intro hcover rel hrel
    exact coveredRowEigenfunctionData_of_providedLaw provided hcover rel hrel

end Implementation.Substitutions.SourceCoordinates
