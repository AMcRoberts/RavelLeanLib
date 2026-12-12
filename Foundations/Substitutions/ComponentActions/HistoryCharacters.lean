import Foundations.Substitutions.ComponentActions.PointedHistory
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Characters of history coordinates descend through actual physical
identifications exactly when they annihilate the corresponding differences.
Evaluation uses an explicit representative; uniqueness of histories is not required.
This algebraic result does not assert physical realization coverage or L²
completeness. It can be applied on measure-full domains to handle boundaries. -/
namespace Foundations.Substitutions.ComponentActions.HistoryCharacters

variable {X Y G M : Type*} [AddCommGroup G] [CommGroup M]

/-- Differences are taken only between histories realizing the same object. -/
def physicalHistoryDifferences (realize : X → Y) (phase : X → G) : Set G :=
  {d | ∃ x z, realize x = realize z ∧ d = phase x - phase z}

def physicalHistoryDifferenceGroup (realize : X → Y) (phase : X → G) : AddSubgroup G :=
  AddSubgroup.closure (physicalHistoryDifferences realize phase)

theorem character_difference_eq_one_iff (χ : AddChar G M) (a b : G) :
    χ (a-b) = 1 ↔ χ a = χ b := by
  rw [χ.map_sub_eq_div, div_eq_one]

/-- Exact test for whether a character ignores the physically invisible
history distinctions. This does not require the histories to coincide. -/
theorem constant_on_physical_fibres_iff (realize : X → Y) (phase : X → G)
    (χ : AddChar G M) :
    (∀ x z, realize x = realize z → χ (phase x) = χ (phase z)) ↔
      ∀ d ∈ physicalHistoryDifferences realize phase, χ d = 1 := by
  constructor
  · intro constant d present
    obtain ⟨x,z,same,rfl⟩ := present
    exact (character_difference_eq_one_iff χ _ _).mpr (constant x z same)
  · intro invisible x z same
    exact (character_difference_eq_one_iff χ _ _).mp
      (invisible _ ⟨x,z,same,rfl⟩)

/-- Generator annihilation automatically includes every integer combination
of actual invisible history differences. -/
theorem difference_group_in_character_kernel_iff
    (realize : X → Y) (phase : X → G) (χ : AddChar G M) :
    physicalHistoryDifferenceGroup realize phase ≤ χ.toAddMonoidHom.ker ↔
      ∀ d ∈ physicalHistoryDifferences realize phase, χ d = 1 := by
  rw [physicalHistoryDifferenceGroup, AddSubgroup.closure_le]
  simp only [Set.subset_def]
  rfl

/-- A finite or otherwise explicit generating family suffices once its
coverage of the actual history differences has been proved. -/
theorem fibre_constancy_of_generators (realize : X → Y) (phase : X → G)
    (χ : AddChar G M) (generators : Set G)
    (coverage : physicalHistoryDifferences realize phase ⊆ AddSubgroup.closure generators)
    (annihilates : ∀ d ∈ generators, χ d = 1) :
    ∀ x z, realize x = realize z → χ (phase x) = χ (phase z) := by
  have kernel : AddSubgroup.closure generators ≤ χ.toAddMonoidHom.ker := by
    rw [AddSubgroup.closure_le]
    intro d present
    change χ d = 1
    exact annihilates d present
  apply (constant_on_physical_fibres_iff realize phase χ).mpr
  intro d present
  have h := kernel (coverage present)
  change χ d = 1 at h
  exact h

/-- Executable evaluation from an explicitly supplied realization history. -/
def descendedCharacter (phase : X → G) (representative : Y → X) (χ : AddChar G M) : Y → M :=
  fun y => χ (phase (representative y))

theorem descendedCharacter_realize (realize : X → Y) (phase : X → G)
    (representative : Y → X) (section_realizes : ∀ y, realize (representative y) = y)
    (χ : AddChar G M)
    (constant : ∀ x z, realize x = realize z → χ (phase x) = χ (phase z))
    (x : X) : descendedCharacter phase representative χ (realize x) = χ (phase x) :=
  constant _ _ (section_realizes (realize x))

theorem evaluation_independent_of_history_choice (realize : X → Y) (phase : X → G)
    (s t : Y → X) (hs : ∀ y, realize (s y) = y) (ht : ∀ y, realize (t y) = y)
    (χ : AddChar G M)
    (constant : ∀ x z, realize x = realize z → χ (phase x) = χ (phase z)) :
    descendedCharacter phase s χ = descendedCharacter phase t χ := by
  funext y
  exact constant _ _ ((hs y).trans (ht y).symm)

/-- Translation covariance of the descended character follows from the
actual realization and phase transport, without an inverse realization. -/
theorem descendedCharacter_translation {Time : Type*} [AddCommGroup Time]
    (realize : X → Y) (phase : X → G) (representative : Y → X)
    (section_realizes : ∀ y, realize (representative y) = y)
    (sourceAction : Time → X → X) (physicalAction : Time → Y → Y)
    (frequency : Time →+ G)
    (equivariant : ∀ t x, realize (sourceAction t x) = physicalAction t (realize x))
    (phase_transport : ∀ t x, phase (sourceAction t x) = frequency t + phase x)
    (χ : AddChar G M)
    (constant : ∀ x z, realize x = realize z → χ (phase x) = χ (phase z))
    (t : Time) (y : Y) :
    descendedCharacter phase representative χ (physicalAction t y) =
      (χ.compAddMonoidHom frequency) t * descendedCharacter phase representative χ y := by
  have physical : realize (sourceAction t (representative y)) = physicalAction t y := by
    rw [equivariant, section_realizes]
  rw [← physical, descendedCharacter_realize realize phase representative section_realizes χ constant]
  rw [phase_transport, χ.map_add_eq_mul]
  rfl

theorem descendedCharacter_measurable [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace G] [MeasurableSpace M]
    (phase : X → G) (representative : Y → X) (χ : AddChar G M)
    (hphase : Measurable phase) (hsection : Measurable representative) (hχ : Measurable χ) :
    Measurable (descendedCharacter phase representative χ) :=
  hχ.comp (hphase.comp hsection)

open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.Substitutions.ComponentActions.PointedHistory

/-- Character evaluation retains the chronological order and initial
contact term of every actual legal history. -/
theorem legal_history_character_formula {A : Type*} [Fintype A] [DecidableEq A]
    (I : Input A) (χ : AddChar (Coord A) M)
    {s t : MarkedWord A} {es : List (Edge I)} (history : LegalHistory I s es t) :
    χ t.prefix = χ (value I es.reverse) * χ (iterate I es.length s.prefix) := by
  rw [history.prefix_formula I, χ.map_add_eq_mul]

#print axioms constant_on_physical_fibres_iff
#print axioms fibre_constancy_of_generators
#print axioms descendedCharacter_translation
#print axioms legal_history_character_formula
end Foundations.Substitutions.ComponentActions.HistoryCharacters
