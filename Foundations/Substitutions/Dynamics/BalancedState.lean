import Mathlib
import Foundations.WordSubstitution

/-! The exact finite state and terminal coincidence predicate for balanced-pair
substitution dynamics. -/

namespace Foundations.Substitutions.Dynamics.BalancedEnumeration

variable {A : Type*} [Fintype A] [DecidableEq A]

abbrev State := List A × List A

def IsCoincidence (p : State (A := A)) : Prop :=
  ∃ a : A, p = ([a], [a])

end Foundations.Substitutions.Dynamics.BalancedEnumeration
