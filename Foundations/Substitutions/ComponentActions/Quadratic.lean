-- Directly maintained Lean proof of the quadratic component-action example.
import Foundations.Substitutions.ParryWeightTransport
import Foundations.Substitutions.ComponentActions.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace Foundations.Substitutions.ComponentActions.Quadratic
open Foundations.WordSubstitution Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ParryReturn
def fieldRing : ExactPowerBasisRing := ⟨2, [-9, -12]⟩
def weight : Fin 6 → ZVector := ![[-3,1],[-3,1],[-3,1],[6,0],[6,0],[6,0]]
def original : Substitution (Fin 6) := ![[0, 4, 1, 3, 2, 0, 2, 5, 0, 4, 1, 3, 2, 5, 0], [1, 3, 2, 5, 0, 2, 0, 4, 1, 3, 2, 5, 0, 4, 1], [2, 5, 0, 4, 1, 1, 1, 3, 2, 5, 0, 4, 1, 3, 2], [3, 2, 0, 2, 5, 0, 2, 5, 0], [4, 1, 1, 1, 3, 2, 0, 4, 1], [5, 0, 2, 0, 4, 1, 1, 3, 2]]
def edited : Substitution (Fin 6) := ![[0, 4, 1, 3, 0, 2, 2, 5, 0, 4, 1, 3, 2, 5, 0], [1, 3, 2, 5, 0, 2, 0, 4, 1, 3, 2, 5, 0, 4, 1], [2, 5, 0, 4, 1, 1, 1, 3, 2, 5, 0, 4, 1, 3, 2], [3, 2, 0, 2, 5, 0, 2, 5, 0], [4, 1, 1, 1, 3, 2, 0, 4, 1], [5, 0, 2, 0, 4, 1, 1, 3, 2]]
def synchronized : Substitution (Fin 6) := ![[0, 4, 1, 3, 0, 2, 2, 5, 0, 4, 1, 3, 2, 5, 0], [1, 3, 2, 5, 2, 0, 0, 4, 1, 3, 2, 5, 0, 4, 1], [2, 5, 0, 4, 1, 1, 1, 3, 2, 5, 0, 4, 1, 3, 2], [3, 2, 0, 2, 5, 0, 2, 5, 0], [4, 1, 1, 1, 3, 2, 0, 4, 1], [5, 0, 2, 0, 4, 1, 1, 3, 2]]
theorem exact_original_transport : ExactWeightTransportValid fieldRing original weight := by
  unfold ExactWeightTransportValid
  decide
theorem exact_edited_transport : ExactWeightTransportValid fieldRing edited weight := by
  unfold ExactWeightTransportValid
  decide
theorem incidence_unchanged : incidenceMatrix original = incidenceMatrix edited := by decide
theorem synchronized_incidence_unchanged : incidenceMatrix original = incidenceMatrix synchronized := by decide
theorem every_reduced_prefix_unchanged : ∀ a : Fin 6, ∀ i : Fin 16,
  wordPowerBasisVector 2 weight ((original a).take i.val) =
  wordPowerBasisVector 2 weight ((edited a).take i.val) := by decide
theorem erased_colour_difference : weight (0 : Fin 6) = weight (2 : Fin 6) := rfl
theorem distinct_labels : (0 : Fin 6) ≠ 2 := by decide
def resetStep (a : Fin 6) : Fin 6 := (edited a).getD 4 0
theorem reset_A_fibre : ∀ c : Fin 3, resetStep (resetStep ⟨c.val, by omega⟩) = 0 := by decide
theorem reset_B_fibre : ∀ c : Fin 3,
  resetStep (resetStep ((edited ⟨3+c.val, by omega⟩).getD 2 0)) = 0 := by decide
def occurrenceMap : Fin 24 → Fin 3 → Fin 3 := ![![0, 1, 2], ![1, 0, 2], ![1, 2, 0], ![0, 2, 1], ![2, 0, 1], ![0, 2, 1], ![2, 0, 1], ![2, 1, 0], ![0, 1, 2], ![1, 0, 2], ![1, 2, 0], ![0, 2, 1], ![2, 0, 1], ![2, 1, 0], ![0, 1, 2], ![0, 1, 2], ![2, 1, 0], ![0, 1, 2], ![2, 1, 0], ![2, 0, 1], ![0, 2, 1], ![2, 0, 1], ![2, 1, 0], ![0, 1, 2]]
def occurrenceInverse : Fin 24 → Fin 3 → Fin 3 := ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1], ![0, 2, 1], ![1, 2, 0], ![0, 2, 1], ![1, 2, 0], ![2, 1, 0], ![0, 1, 2], ![1, 0, 2], ![2, 0, 1], ![0, 2, 1], ![1, 2, 0], ![2, 1, 0], ![0, 1, 2], ![0, 1, 2], ![2, 1, 0], ![0, 1, 2], ![2, 1, 0], ![1, 2, 0], ![0, 2, 1], ![1, 2, 0], ![2, 1, 0], ![0, 1, 2]]
def occurrenceGroup (i : Fin 24) : ℕ := if i.val < 15 then 0 else 1
def occurrencePosition (i : Fin 24) : ℕ := if i.val < 15 then i.val else i.val-15
theorem actions_are_actual_occurrences : ∀ i : Fin 24, ∀ c : Fin 3,
  (((original ⟨3 * occurrenceGroup i + c.val, by
    unfold occurrenceGroup; split <;> omega⟩).getD (occurrencePosition i) 0).val % 3) =
    (occurrenceMap i c).val := by decide
theorem inverse_left : ∀ i : Fin 24, ∀ c : Fin 3, occurrenceInverse i (occurrenceMap i c) = c := by decide
theorem inverse_right : ∀ i : Fin 24, ∀ c : Fin 3, occurrenceMap i (occurrenceInverse i c) = c := by decide
def occurrencePerm (i : Fin 24) : Equiv.Perm (Fin 3) where
  toFun := occurrenceMap i
  invFun := occurrenceInverse i
  left_inv := inverse_left i
  right_inv := inverse_right i
def colourPath (w : List (Fin 24)) : Equiv.Perm (Fin 3) := (w.reverse.map occurrencePerm).prod
theorem all_paths_preserve_distinctions (w : List (Fin 24)) : Function.Injective (colourPath w) :=
  (colourPath w).injective
theorem no_original_colour_merger (w : List (Fin 24)) : colourPath w 0 ≠ colourPath w 2 := by
  intro h
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  exact h02 ((colourPath w).injective h)
#eval List.ofFn fun c : Fin 3 => resetStep (resetStep ⟨c.val, by omega⟩)
#print axioms no_original_colour_merger
#print axioms every_reduced_prefix_unchanged
end Foundations.Substitutions.ComponentActions.Quadratic
