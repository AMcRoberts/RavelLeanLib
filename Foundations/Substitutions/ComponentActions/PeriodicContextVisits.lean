import Foundations.Substitutions.ComponentActions.CofinalHistoryFromVisits

/-! Proven inversion of a three-phase context schedule. These formulae apply
to every actual history with the stated schedule, independently of its law,
alphabet, matrix, word order, and expanded context lengths. -/
namespace Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
variable {A : Type*} {σ : Substitution A}

theorem History.contextVisits_three_phase (H : History σ)
    (side : PrefixSuffixStep A → List A) (offset : Fin 3)
    (schedule : ∀ n, (side (H.occurrence n)).isEmpty = decide (n%3 ≠ offset.val)) (n : ℕ) :
    H.contextVisits side n = (n+2-offset.val)/3 := by
  induction n with
  | zero => fin_cases offset <;> rfl
  | succ n ih =>
    rw [History.contextVisits,ih,schedule]
    have bound := offset.isLt
    by_cases active : n%3 = offset.val
    · simp [active]
      omega
    · simp [active]
      omega

def threePhaseDepth (left right : Fin 3) (radius : ℕ) : ℕ :=
  if radius = 0 then 0 else 3*(radius-1)+max left.val right.val+1

theorem History.threePhaseDepth_reaches (H : History σ) (left right : Fin 3)
    (leftSchedule : ∀ n, (H.occurrence n).pre.isEmpty = decide (n%3 ≠ left.val))
    (rightSchedule : ∀ n, (H.occurrence n).suffix.isEmpty = decide (n%3 ≠ right.val)) (radius : ℕ) :
    radius ≤ H.contextVisits PrefixSuffixStep.pre (threePhaseDepth left right radius) ∧
      radius ≤ H.contextVisits PrefixSuffixStep.suffix (threePhaseDepth left right radius) := by
  rw [H.contextVisits_three_phase _ left leftSchedule,H.contextVisits_three_phase _ right rightSchedule]
  have hl := left.isLt
  have hr := right.isLt
  unfold threePhaseDepth
  split <;> omega

/-- This is the exact minimum returned by the original visit-counter search,
not merely a guessed or sufficient search bound. -/
theorem History.threePhaseDepth_eq_search (H : History σ) (left right : Fin 3)
    (leftSchedule : ∀ n, (H.occurrence n).pre.isEmpty = decide (n%3 ≠ left.val))
    (rightSchedule : ∀ n, (H.occurrence n).suffix.isEmpty = decide (n%3 ≠ right.val))
    (radius : ℕ)
    (covered : ∃ n, radius ≤ H.contextVisits PrefixSuffixStep.pre n ∧
      radius ≤ H.contextVisits PrefixSuffixStep.suffix n) :
    Nat.find covered = threePhaseDepth left right radius := by
  apply (Nat.find_eq_iff covered).2
  refine ⟨H.threePhaseDepth_reaches left right leftSchedule rightSchedule radius,?_⟩
  intro n before reached
  rw [H.contextVisits_three_phase _ left leftSchedule,H.contextVisits_three_phase _ right rightSchedule] at reached
  have hl := left.isLt
  have hr := right.isLt
  unfold threePhaseDepth at before
  split at before <;> omega

/-- Search-free cofinal construction for the proved schedule. -/
def History.cofinalOfThreePhase (H : History σ) (nonerasing : ∀ a, σ a ≠ [])
    (left right : Fin 3)
    (leftSchedule : ∀ n, (H.occurrence n).pre.isEmpty = decide (n%3 ≠ left.val))
    (rightSchedule : ∀ n, (H.occurrence n).suffix.isEmpty = decide (n%3 ≠ right.val)) : CofinalHistory σ where
  toHistory := H
  depthForRadius := threePhaseDepth left right
  fills radius := by
    have reached := H.threePhaseDepth_reaches left right leftSchedule rightSchedule radius
    exact ⟨reached.1.trans (H.leftVisits_le_length nonerasing _),
      reached.2.trans (H.rightVisits_le_length nonerasing _)⟩

#print axioms History.threePhaseDepth_eq_search
end Foundations.Substitutions.ComponentActions.NestedSourceHistory
