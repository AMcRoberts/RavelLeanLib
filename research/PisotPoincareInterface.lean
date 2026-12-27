import Foundations.Substitutions.YangMills.PisotCovariance
import research.PisotSpacetimeInterface
namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open scoped InnerProductSpace
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC]

/-- The public spacetime action accepts any label representation supplied
on these same coordinates. The state and test actions are fixed. -/
def spacetimeAction (hp : 0 < massGap C) (labels : YangMills.FieldLabels)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier) :
    YangMills.PoincareAction (hilbert C) labels where
  Symmetry := Motion
  onStates := action C hp
  onLabels := rep
  onTests := testMove
  pureTranslation := slide
  identity := action_one C hp
  composition := action_mul C hp
  unitary := action_unit C hp
  stronglyContinuous := action_cont C hp
  coordinates := Spectral.coordinates
  identityCoordinates := ⟨rfl,rfl⟩
  productCoordinates _ _ := ⟨rfl,rfl⟩
  translationCoordinates _ := ⟨rfl,rfl⟩
  pullback := test_formula
  translationZero := rfl
  translationAdd := slide_add

theorem spacetime_compatible (hp : 0 < massGap C) (labels : YangMills.FieldLabels)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier) (t : YangMills.Spacetime) :
    let U := spacetimeAction C hp labels rep
    U.onStates (U.pureTranslation t) = (translations C).operator t :=
  slide_action C hp t

variable {labels : YangMills.FieldLabels}
    (hp : 0 < massGap C)
    (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)

/-- Install the native operators once. The field domain, adjoint on labels
and label action are inputs, with no field axioms used for the spectrum. -/
def withFields : YangMills.WightmanTheory (hilbert C) labels where
  fields := fields
  adjointLabel := adj
  translations := translations C
  energyMomentum := momentumMeasure C
  poincare := spacetimeAction C hp labels rep
  translationCompatibility := spacetime_compatible C hp labels rep

theorem w0 (same : fields.vacuum.val = (vacuum C hp : (hilbert C).carrier)) :
    (withFields C hp fields adj rep).W0 where
  spectralRepresentation := representation (law C)
  positiveEnergy := positive_energy C
  uniqueVacuum x fixed := by
    change ∃ c : ℂ, c • fields.vacuum.val = x
    rw [same]
    exact vacuum_unique C hp x fixed

theorem invariantVacuum (same : fields.vacuum.val = (vacuum C hp : (hilbert C).carrier))
    (a : Motion) :
    (withFields C hp fields adj rep).poincare.onStates a
      (withFields C hp fields adj rep).fields.vacuum.val =
      (withFields C hp fields adj rep).fields.vacuum.val := by
  change (action C hp a) fields.vacuum.val = fields.vacuum.val
  rw [same]
  exact action_vacuum C hp a

theorem field_gap :
    let T := withFields C hp fields adj rep
    ∃ Δ : ℝ, Δ = massGap C ∧ 0 < Δ ∧ ∀ state : (hilbert C).carrier,
      inner ℂ T.fields.vacuum.1 state = 0 →
      T.energyMomentum.projection {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
        p ≠ 0 ∧ YangMills.minkowskiSquare p < Δ^2} state = 0 := by
  intro T
  exact ⟨massGap C,rfl,hp,fun state _ =>
    DFunLike.congr_fun (zero_projection C _ hp.le le_rfl) state⟩

end
end NativePisotInterface

#print axioms NativePisotInterface.spacetimeAction
#print axioms NativePisotInterface.spacetime_compatible
#print axioms NativePisotInterface.w0
#print axioms NativePisotInterface.invariantVacuum
#print axioms NativePisotInterface.field_gap
