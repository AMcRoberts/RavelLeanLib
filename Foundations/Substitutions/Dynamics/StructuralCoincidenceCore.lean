import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics.BalancedPairEnumeration
import Foundations.RauzySubstitutionCombinatorics

namespace Foundations.Substitutions.Dynamics.StructuralCoincidenceCore

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.BalancedEnumeration
open Foundations.RauzySubstitutionCombinatorics

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace BalancedGraph

/-- Finite exact-successor certificate with a well-founded rank to coincidence. -/
structure Certificate (σ : Substitution A) (seed : State (A := A)) where
  states : Finset (State (A := A))
  seed_mem : seed ∈ states
  next : State (A := A) → List (State (A := A))
  next_exact : ∀ p ∈ states, next p = children σ p
  closed : ∀ p ∈ states, ∀ q ∈ next p, q ∈ states
  rank : State (A := A) → ℕ
  terminal : ∀ p ∈ states, rank p = 0 → IsCoincidence p
  descend : ∀ p ∈ states, 0 < rank p →
    ∃ q ∈ next p, rank q < rank p

end BalancedGraph

omit [Fintype A] in
/-- A common first letter gives a depth-one strong-coincidence witness. -/
theorem strongCoincidence_of_common_head
    {σ : Substitution A} {c : A}
    (hhead : ∀ a : A, ∃ s : List A, σ a = c :: s) :
    strongCoincidence σ := by
  intro left right
  rcases hhead left with ⟨sleft, hleft⟩
  rcases hhead right with ⟨sright, hright⟩
  refine ⟨1, c, [], [], sleft, sright, ?_, ?_, Or.inl ?_⟩
  · simp [substituteIterate, substituteWord, hleft]
  · simp [substituteIterate, substituteWord, hright]
  · rfl

omit [Fintype A] in
/-- A common last letter gives a depth-one strong-coincidence witness. -/
theorem strongCoincidence_of_common_last
    {σ : Substitution A} {c : A}
    (hlast : ∀ a : A, ∃ p : List A, σ a = p ++ [c]) :
    strongCoincidence σ := by
  intro left right
  rcases hlast left with ⟨pleft, hleft⟩
  rcases hlast right with ⟨pright, hright⟩
  refine ⟨1, c, pleft, pright, [], [], ?_, ?_, Or.inr ?_⟩
  · simp [substituteIterate, substituteWord, hleft]
  · simp [substituteIterate, substituteWord, hright]
  · rfl

end Foundations.Substitutions.Dynamics.StructuralCoincidenceCore
