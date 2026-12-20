import Implementation.Substitutions.SourceRowEigenfunctionData

/-! # Window-generator spectral input for a Parry row

This is the factory boundary for the spectral component.  The downstream generator does not
receive a pre-selected seed.  It receives substitution-bound data carrying the *type* of seeds,
a map from those seeds to the row phase space, and the complete requested character/eigenvalue
family on that seed type.

For the canonical Parry construction the seed type is the companion solenoid itself.  Any later
finite/executable seed code can be supplied by a separate map into this type without changing the
spectral theorem.  Conjugacy is intentionally external.
-/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable

/-- Spectral component of the substitution data consumed by a window/seed factory.

`Seed` is deliberately data: the factory can form its seed type from this record instead of
having a seed type fixed globally.  `phase` interprets a seed in the canonical row phase space.
The eigenfunction theorem is stated on the factory's seed type via that interpretation. -/
structure WindowGeneratorSpectralInput (p : ParrySourceParam) where
  Seed : Type
  phase : Seed → PhaseSpace p
  character : FrequencyRequest → Seed → ℂ
  eigenvalue : FrequencyRequest → ℝ
  character_eq : ∀ r s, character r s = SourceCoordinates.character p r (phase s)
  eigenvalue_eq : ∀ r, eigenvalue r =
    CompanionSolenoid.frequency (companion p) (direction p) r.level (coefficients p r)
  isEigenfunction : ∀ r t s,
    character r s = SourceCoordinates.character p r (phase s) ∧
    SourceCoordinates.character p r ((flow p).act t (phase s)) =
      circleCharacter (eigenvalue r) t * character r s
  rational_padic_product : ∀ (d : ℕ), d ≠ 0 → ∀ q : ℚ, q.den ∣ d →
    ∏ prime ∈ d.primeFactors, PadicCharacter.psi prime q =
      Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))

/-- Canonical factory input for one admitted Parry row.  The factory seed type is exactly the
row's companion-solenoid phase space; no seed is chosen here. -/
noncomputable def windowGeneratorSpectralInput (p : ParrySourceParam) :
    WindowGeneratorSpectralInput p where
  Seed := PhaseSpace p
  phase := id
  character := SourceCoordinates.character p
  eigenvalue := fun r =>
    CompanionSolenoid.frequency (companion p) (direction p) r.level (coefficients p r)
  character_eq := by intro r s; rfl
  eigenvalue_eq := by intro r; rfl
  isEigenfunction := by
    intro r t s
    refine ⟨rfl, ?_⟩
    exact character_eigenfunction p r t s
  rational_padic_product := PadicCharacter.prod_psi

@[simp] theorem windowGeneratorSpectralInput_seed_type (p : ParrySourceParam) :
    (windowGeneratorSpectralInput p).Seed = PhaseSpace p := rfl

@[simp] theorem windowGeneratorSpectralInput_phase (p : ParrySourceParam)
    (s : (windowGeneratorSpectralInput p).Seed) :
    (windowGeneratorSpectralInput p).phase s = s := rfl

/-- Relation-indexed wrapper for coverage statements at the factory boundary. -/
structure CoveredWindowGeneratorSpectralInput (rel : List ℤ) where
  source : ParrySourceParam
  source_relation : source.rel = rel
  input : WindowGeneratorSpectralInput source

noncomputable def coveredWindowGeneratorSpectralInput (p : ParrySourceParam) :
    CoveredWindowGeneratorSpectralInput p.rel :=
  ⟨p, rfl, windowGeneratorSpectralInput p⟩

/-- Factory-boundary coverage for an arbitrary user-provided law.  The only coverage premise
is that the method's internally sourced law covers the supplied law. -/
theorem coveredWindowGeneratorSpectralInput_of_providedLaw
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    Nonempty (CoveredWindowGeneratorSpectralInput rel) := by
  have hsource : ParrySourceParam.SourceLaw rel := hcover rel hrel
  obtain ⟨p, hp⟩ := (ParrySourceParam.stage_exists_iff_sourceLaw rel).2 hsource
  exact ⟨⟨p, hp, windowGeneratorSpectralInput p⟩⟩

/-- The honest coverage conclusion for a supplied law.  Factory-formable spectral input covers
`provided` exactly when the method's own source law covers `provided`. -/
theorem coveredWindowGeneratorSpectralInput_covers_iff (provided : Law) :
    (∀ rel, provided rel → Nonempty (CoveredWindowGeneratorSpectralInput rel)) ↔
      ParrySourceParam.Covers provided := by
  constructor
  · intro h rel hrel
    obtain ⟨D⟩ := h rel hrel
    rw [← D.source_relation]
    exact D.source.sourceLaw
  · intro hcover rel hrel
    exact coveredWindowGeneratorSpectralInput_of_providedLaw provided hcover rel hrel

/-- A+ component-level totality on the admitted source type: once a `ParrySourceParam` has been
constructed, spectral factory input is a total function with no additional choices or premises. -/
theorem windowGeneratorSpectralInput_total :
    ∀ p : ParrySourceParam, Nonempty (WindowGeneratorSpectralInput p) := by
  intro p
  exact ⟨windowGeneratorSpectralInput p⟩

end Implementation.Substitutions.SourceCoordinates
