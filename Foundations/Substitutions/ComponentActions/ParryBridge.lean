-- Directly maintained Lean bridge from component actions to source words.
import Foundations.Substitutions.ParryWeightTransport
import Foundations.Substitutions.ComponentActions.Model
set_option maxRecDepth 4096
namespace Foundations.Substitutions.ComponentActions
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ParryReturn
def sourceRing : ExactPowerBasisRing := ⟨1, [-9]⟩
def sourceWeight : Fin 3 → ZVector := fun _ => [1]
def rotationSource : Substitution (Fin 3) := ![[0, 0, 0, 1, 2, 0, 1, 2, 2], [1, 1, 1, 2, 0, 2, 2, 0, 0], [2, 2, 2, 0, 1, 1, 0, 1, 1]]
def resetSource : Substitution (Fin 3) := ![[0, 0, 0, 1, 0, 2, 1, 2, 2], [1, 1, 1, 2, 0, 2, 2, 0, 0], [2, 2, 2, 0, 1, 1, 0, 1, 1]]
theorem rotation_source_transport : ExactWeightTransportValid sourceRing rotationSource sourceWeight := by
  unfold ExactWeightTransportValid
  decide
theorem reset_source_transport : ExactWeightTransportValid sourceRing resetSource sourceWeight := by
  unfold ExactWeightTransportValid
  decide
theorem source_incidence_unchanged : incidenceMatrix rotationSource = incidenceMatrix resetSource := by decide
theorem all_reduced_prefixes_agree : ∀ a : Fin 3, ∀ i : Fin 10,
  wordPowerBasisVector 1 sourceWeight ((rotationSource a).take i.val) =
  wordPowerBasisVector 1 sourceWeight ((resetSource a).take i.val) := by decide
theorem source_weights_erase_colours : sourceWeight (0 : Fin 3) = sourceWeight (2 : Fin 3) := rfl
theorem source_labels_distinct : (0 : Fin 3) ≠ 2 := by decide
theorem reset_colour_after_two : ∀ a : Fin 3,
  (resetSource ((resetSource a).getD 4 0)).getD 4 0 = 0 := by decide
def rotationStep (i : Fin 9) (a : Fin 3) : Fin 3 := (rotationSource a).getD i.val 0
def rotationInverse : Fin 9 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![2, 0, 1], ![1, 2, 0], ![0, 2, 1], ![2, 0, 1], ![1, 2, 0], ![1, 2, 0]]
theorem inverse_left : ∀ i : Fin 9, ∀ a : Fin 3, rotationInverse i (rotationStep i a) = a := by decide
theorem inverse_right : ∀ i : Fin 9, ∀ a : Fin 3, rotationStep i (rotationInverse i a) = a := by decide
def rotationDigit (i : Fin 9) : Equiv.Perm (Fin 3) where
  toFun := rotationStep i
  invFun := rotationInverse i
  left_inv := inverse_left i
  right_inv := inverse_right i
def rotationPath (w : List (Fin 9)) : Equiv.Perm (Fin 3) := (w.reverse.map rotationDigit).prod
theorem every_rotation_path_injective (w : List (Fin 9)) : Function.Injective (rotationPath w) :=
  (rotationPath w).injective
theorem distinct_colours_survive (w : List (Fin 9)) : rotationPath w 0 ≠ rotationPath w 2 := by
  intro h
  exact source_labels_distinct ((rotationPath w).injective h)
#eval List.ofFn rotationSource
#eval List.ofFn resetSource
#print axioms source_incidence_unchanged
#print axioms distinct_colours_survive
end Foundations.Substitutions.ComponentActions
