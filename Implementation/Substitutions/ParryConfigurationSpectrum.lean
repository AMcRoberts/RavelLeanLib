import Implementation.Substitutions.ParryCoordinateArtifacts
import Foundations.Spectral.CompanionSolenoidSpectrum

/-! # The spectrum of a Parry row, stated once for every row

The spectral conclusion for a Parry row is a statement about a *configuration system*: a space of
physical configurations carrying its real translation flow and an invariant probability measure.
`ParryConfigurationConjugacy p Config` is the proof content that identifies such a system, up to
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

**Scope of the target group.**  `PhaseSpace p` is the full companion solenoid, i.e. the dual of the
whole `ℤ[β,1/β]`-module `M∞`.  The model space of the tiling (`PT p`, the real stable part and the
*β-primary* local quotients `Prim_p = ℚ_p^n / unitPart`) is only the quotient of this solenoid by the
unit-part factors, so its characters are the sub-module of those that annihilate the unit parts.
For unit rows and for rows whose unit parts vanish at every prime (all integer-base rows) the two
groups coincide and this interface is exactly right; for a non-unit row with a nonzero unit part the
correct target is the quotient `(PT p × ℝ) / g(Q)`, and the target field of this structure has to
be generalized to that group before a conjugacy can exist for such a row. -/
namespace Implementation.Substitutions.ParryCoordinates
open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Substitutions.Geometry MeasureTheory
open Foundations.FiniteAdelicCarrier.Executable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A real-flow identification of a configuration system with the companion solenoid of `p`,
exact up to a null set. -/
structure ParryConfigurationConjugacy (p : ParrySourceParam) (Config : Type)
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

namespace ParryConfigurationConjugacy
variable {p : ParrySourceParam} {Config : Type} [MeasurableSpace Config]
  (J : ParryConfigurationConjugacy p Config)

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

end ParryConfigurationConjugacy

end Implementation.Substitutions.ParryCoordinates
