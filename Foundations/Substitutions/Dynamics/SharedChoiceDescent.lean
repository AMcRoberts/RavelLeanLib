import Foundations.FiniteDescent

/-! Inductive replay of a shared-constructor SET-game certificate.
One action changes the ENTIRE frontier. None records that this move produced
a coincidence. The finite rank checks are data, not a claim that every
irreducible substitution possesses such ranks. -/
namespace Foundations.Substitutions.Dynamics.SharedChoiceDescent

variable {S A : Type*}

structure Certificate (S A : Type*) where
  step : S → A → Option S
  rank : S → ℕ
  positive : ∀ s, 0 < rank s
  decreases : ∀ s a t, step s a = some t → rank t < rank s

def Certificate.toFiniteEscape (C : Certificate S A) : Foundations.FiniteEscape.Certificate (Option S) where
  next v := match v with
    | none => ∅
    | some s => {t | ∃ a, C.step s a = t}
  terminal v := v = none
  rank v := match v with
    | none => 0
    | some s => C.rank s
  rank_zero_terminal := by
    intro v hz
    cases v with
    | none => rfl
    | some s => exact False.elim ((C.positive s).ne' hz)
  decreases := by
    intro v w member nonterminal
    cases v with
    | none => exact False.elim (nonterminal rfl)
    | some s =>
      obtain ⟨a,ha⟩ := member
      cases w with
      | none => exact C.positive s
      | some t => exact C.decreases s a t ha

/-- This reuses the established finite-descent induction. No sequence of
globally shared constructor choices can avoid a halting move past the rank.
It does not say every individual overlap branch has reached coincidence. -/
theorem Certificate.no_avoiding_run_past_rank (C : Certificate S A) (s : S) :
    ¬ C.toFiniteEscape.AvoidsTerminalFor (C.rank s+1) (some s) :=
  C.toFiniteEscape.no_avoiding_run_past_rank (some s)

end Foundations.Substitutions.Dynamics.SharedChoiceDescent
