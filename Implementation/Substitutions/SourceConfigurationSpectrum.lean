import Implementation.Substitutions.SourceCoordinateArtifacts
import Foundations.Spectral.CompanionSolenoidSpectrum

/-! # The spectrum of a Parry row, stated once for every row

The spectral conclusion for a Parry row is a statement about a *configuration system*: a space of
physical configurations carrying its real translation flow and an invariant probability measure.
`SourceConfigurationConjugacy p Config` is the proof content that identifies such a system, up to
a null set, with the row's companion solenoid (`PhaseSpace p`, Haar measure, translation flow):

* a measure-preserving equivariant `factor` onto the solenoid,
* a measure-preserving `inv` in the other direction,
* `inv ∘ factor = id` almost everywhere (boundary fibres of the factor are null),
* the physical translation flow preserves the measure.

Everything below is stated for an arbitrary such conjugacy: the Koopman action is the physical
translation, it has pure discrete spectrum, the pulled-back characters are eigenfunctions and
span a dense subspace.  Nothing here depends on the alphabet size or on the degree of the
relation.  A row's conjugacy is an *input*; where it comes from (the integer-base construction,
or the degree-one cut-and-project construction from an accepted neighbor certificate) is a
separate matter, and no conjugacy is assumed for a row that does not have one.

**Scope of the target group (corrected).**  `PhaseSpace p` is the companion solenoid
`lim← (ℝⁿ/ℤⁿ, A) ≅ (ℝⁿ × ℤ_A)/ℤⁿ`, where `ℤ_A = lim← ℤⁿ/Aᵏℤⁿ` is the `A`-adic completion.  Since `A`
is invertible on the unit parts at each prime, `ℤ_A` sees only the β-primary parts, exactly the
local factors `Prim_p` of the model space `PT p`.  So unit parts cause no mismatch.  What decides
whether the model quotient `(PT p × ℝ)/g(Q)` *equals* the companion solenoid is the return lattice
`M` (with `Q = ⋃ₖ A⁻ᵏ M`): if `M = ℤⁿ` they are isomorphic; otherwise they are isogenous (related by a
finite-index lattice) and the source must be built on `M`, or composed with multiplication by an
integer `N` with `Nℤⁿ ⊆ M`.  (An earlier version of this note wrongly blamed unit parts.)
-/
namespace Implementation.Substitutions.SourceCoordinates
open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Substitutions.Geometry MeasureTheory
open Foundations.FiniteAdelicCarrier.Executable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A real-flow identification of a configuration system with the companion solenoid of `p`,
exact up to a null set. -/
structure SourceConfigurationConjugacy (p : ParrySourceParam) (Config : Type)
    [MeasurableSpace Config] where
  realFlow : RealFlow Config
  μ : Measure Config
  [probability : IsProbabilityMeasure μ]
  factor : Config → PhaseSpace p
  inv : PhaseSpace p → Config
  factor_mp : MeasurePreserving factor μ (CompanionSolenoid.haar (companion p))
  inv_mp : MeasurePreserving inv (CompanionSolenoid.haar (companion p)) μ
  left_inv : (inv ∘ factor) =ᵐ[μ] id
  factor_translation : ∀ (t : ℝ) (C : Config),
    factor (realFlow.act t C) = (flow p).act t (factor C)
  translation_mp : ∀ t : ℝ, MeasurePreserving (realFlow.act t) μ μ

namespace SourceConfigurationConjugacy
variable {p : ParrySourceParam} {Config : Type} [MeasurableSpace Config]
  (J : SourceConfigurationConjugacy p Config)

instance : IsProbabilityMeasure J.μ := J.probability

/-- The unitary identification of the solenoid's Haar `L²` with the configuration `L²`. -/
noncomputable def coordinates :
    Lp ℂ 2 (CompanionSolenoid.haar (companion p)) ≃ₗᵢ[ℂ] Lp ℂ 2 J.μ :=
  measureUnitaryPullbackAE J.μ _ J.factor J.inv J.factor_mp J.inv_mp J.left_inv

/-- The Koopman profile of the configuration system: the solenoid profile transported by
`coordinates`. -/
noncomputable def koopman : SpectralProfile (Multiplicative ℝ) (Lp ℂ 2 J.μ) :=
  (CompanionSolenoid.profile (companion p) (direction p)).unitaryTransport J.coordinates

/-- The transported profile is the actual physical translation action on the configurations,
not a diagonal representation chosen to have discrete spectrum. -/
theorem koopman_is_translation (t : Multiplicative ℝ) (u : Lp ℂ 2 J.μ) :
    J.koopman.action t u =
      Lp.compMeasurePreserving (J.realFlow.act t.toAdd) (J.translation_mp t.toAdd) u := by
  let U := J.coordinates
  obtain ⟨v, rfl⟩ := U.surjective u
  change U ((CompanionSolenoid.profile (companion p) (direction p)).action t (U.symm (U v))) = _
  rw [U.symm_apply_apply]
  exact (lpPullback_translation J.μ (CompanionSolenoid.haar (companion p))
    J.realFlow (flow p) J.factor J.factor_mp t.toAdd (J.translation_mp t.toAdd)
    (CompanionSolenoid.shift_measurePreserving (companion p) (direction p) t.toAdd)
    (J.factor_translation t.toAdd) v).symm

/-- **Pure discrete spectrum of the configuration flow.** -/
theorem pureDiscreteSpectra : PureDiscreteSpectra J.koopman :=
  pureDiscreteSpectra_unitaryTransport _ _
    (CompanionSolenoid.pureDiscrete (companion p) (direction p))

/-- The character vectors of the row's solenoid, carried to the configuration `L²`. -/
noncomputable def characterL2 (r : ℕ × (Fin p.rel.length → ℤ)) : Lp ℂ 2 J.μ :=
  J.coordinates (CompanionSolenoid.characterL2 (companion p)
    (CompanionSolenoid.haar (companion p)) r)

theorem characterL2_eigenfunction (r : ℕ × (Fin p.rel.length → ℤ)) :
    J.koopman.IsEigenfunction (J.characterL2 r) :=
  SpectralProfile.eigenfunction_unitaryTransport _ _
    (CompanionSolenoid.characterL2_eigenfunction (companion p) (direction p) r)

/-- The configuration characters span a dense subspace of the configuration `L²`. -/
theorem characters_complete :
    (Submodule.span ℂ (Set.range J.characterL2)).topologicalClosure = ⊤ := by
  let U := J.coordinates
  have hd : DenseRange U.toContinuousLinearEquiv.toContinuousLinearMap := U.surjective.denseRange
  have h := hd.topologicalClosure_map_submodule
    (CompanionSolenoid.span_charactersL2_dense (companion p) (CompanionSolenoid.haar (companion p)))
  rw [Submodule.map_span] at h
  change (Submodule.span ℂ (U '' Set.range (CompanionSolenoid.characterL2 (companion p)
    (CompanionSolenoid.haar (companion p))))).topologicalClosure = ⊤ at h
  have hs : U '' Set.range (CompanionSolenoid.characterL2 (companion p)
      (CompanionSolenoid.haar (companion p))) = Set.range J.characterL2 := by
    ext v
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨_, ⟨r, rfl⟩, rfl⟩
  rwa [hs] at h

end SourceConfigurationConjugacy

end Implementation.Substitutions.SourceCoordinates
