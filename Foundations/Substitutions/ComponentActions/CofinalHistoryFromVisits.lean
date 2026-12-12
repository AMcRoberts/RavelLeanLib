import Foundations.Substitutions.ComponentActions.NestedSourceHistory

/-! Constructive cofinal seeds from recurrent left and right context visits.
The two sides need not grow at the same level. Every requested radius is
handled by terminating finite search, with no fixed diagnostic budget. -/
namespace Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ComponentActions.PointedHistory
variable {A : Type*} {σ : Substitution A}

def History.contextVisits (H : History σ) (side : PrefixSuffixStep A → List A) : ℕ → ℕ
  | 0 => 0
  | n+1 => H.contextVisits side n + if (side (H.occurrence n)).isEmpty then 0 else 1

theorem History.contextVisits_monotone (H : History σ) (side : PrefixSuffixStep A → List A) :
    Monotone (H.contextVisits side) := by
  intro n m ordered
  induction m, ordered using Nat.le_induction with
  | base => rfl
  | succ m _ ih =>
    dsimp only [History.contextVisits]
    omega

theorem History.contextVisits_succ_of_nonempty (H : History σ)
    (side : PrefixSuffixStep A → List A) (n : ℕ) (present : side (H.occurrence n) ≠ []) :
    H.contextVisits side (n+1) = H.contextVisits side n+1 := by
  have not_empty : (side (H.occurrence n)).isEmpty = false := by
    cases h : side (H.occurrence n) with
    | nil => exact False.elim (present h)
    | cons a w => rfl
  simp only [History.contextVisits,not_empty,Bool.false_eq_true,↓reduceIte]

theorem History.contextVisits_unbounded (H : History σ)
    (side : PrefixSuffixStep A → List A)
    (recurrent : ∀ n, ∃ m, n ≤ m ∧ side (H.occurrence m) ≠ []) :
    ∀ radius, ∃ depth, radius ≤ H.contextVisits side depth := by
  intro radius
  induction radius with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ radius ih =>
    obtain ⟨n,bound⟩ := ih
    obtain ⟨m,later,present⟩ := recurrent n
    refine ⟨m+1,?_⟩
    rw [H.contextVisits_succ_of_nonempty side m present]
    have grows := H.contextVisits_monotone side later
    omega

theorem History.leftVisits_le_length (H : History σ) (nonerasing : ∀ a, σ a ≠ []) (n : ℕ) :
    H.contextVisits PrefixSuffixStep.pre n ≤ (H.level n).pre.length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases present : (H.occurrence n).pre = []
    · simp only [History.contextVisits,present,List.isEmpty_nil,↓reduceIte,Nat.add_zero]
      simp only [History.level,extend,List.length_append]
      omega
    · rw [H.contextVisits_succ_of_nonempty _ n present]
      have grows := List.length_pos_of_ne_nil (expandWord_nonempty σ nonerasing _ present n)
      simp only [History.level,extend,List.length_append]
      omega

theorem History.rightVisits_le_length (H : History σ) (nonerasing : ∀ a, σ a ≠ []) (n : ℕ) :
    H.contextVisits PrefixSuffixStep.suffix n ≤ (H.level n).post.length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases present : (H.occurrence n).suffix = []
    · simp only [History.contextVisits,present,List.isEmpty_nil,↓reduceIte,Nat.add_zero]
      simp only [History.level,extend,List.length_append]
      omega
    · rw [H.contextVisits_succ_of_nonempty _ n present]
      have grows := List.length_pos_of_ne_nil (expandWord_nonempty σ nonerasing _ present n)
      simp only [History.level,extend,List.length_append]
      omega

/-- Search only the small visit counters; do not build expanded words while
searching. The proof guarantees termination for every radius. -/
def History.cofinalOfVisits (H : History σ) (nonerasing : ∀ a, σ a ≠ [])
    (visits : ∀ radius, ∃ depth,
      radius ≤ H.contextVisits PrefixSuffixStep.pre depth ∧
      radius ≤ H.contextVisits PrefixSuffixStep.suffix depth) : CofinalHistory σ where
  toHistory := H
  depthForRadius radius := Nat.find (visits radius)
  fills radius := by
    have found := Nat.find_spec (visits radius)
    exact ⟨found.1.trans (H.leftVisits_le_length nonerasing _),
      found.2.trans (H.rightVisits_le_length nonerasing _)⟩

/-- Recurrent contexts can occur on different schedules, with arbitrarily
long gaps. This constructor imposes no bound on the gap or search depth. -/
def History.cofinalOfRecurrentContexts (H : History σ) (nonerasing : ∀ a, σ a ≠ [])
    (left : ∀ n, ∃ m, n ≤ m ∧ (H.occurrence m).pre ≠ [])
    (right : ∀ n, ∃ m, n ≤ m ∧ (H.occurrence m).suffix ≠ []) : CofinalHistory σ :=
  H.cofinalOfVisits nonerasing (by
    intro radius
    obtain ⟨l,hl⟩ := H.contextVisits_unbounded PrefixSuffixStep.pre left radius
    obtain ⟨r,hr⟩ := H.contextVisits_unbounded PrefixSuffixStep.suffix right radius
    exact ⟨max l r,hl.trans (H.contextVisits_monotone _ (Nat.le_max_left _ _)),
      hr.trans (H.contextVisits_monotone _ (Nat.le_max_right _ _))⟩)

#print axioms History.cofinalOfRecurrentContexts
end Foundations.Substitutions.ComponentActions.NestedSourceHistory
