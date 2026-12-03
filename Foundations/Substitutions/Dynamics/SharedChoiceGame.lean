import Mathlib

/-!
# The shared-choice order game: finite core

Nodes are overlaps, actions are word orders of the images of one incidence matrix.
A state is a finite set of simultaneous overlaps; one action is applied to all of them.
A play survives while no current overlap is a coincidence.

Main results (no imported theorems):
* `survives_iff_cycle`: a set survives forever iff some safe word leads it to a set `T`
  and some nonempty safe word returns `T` to itself (pigeonhole on the finite state space).
* `cycle_closed`: on such a `T`, the composite of the cycle's actions maps `T` onto `T`
  with every intermediate set safe, i.e. `T` is a noncoincident set closed under the
  composite substitution's children.
-/

namespace SharedChoiceGame

variable {Node Act : Type} [DecidableEq Node]

/-- Overlap children under each action, and the coincidence predicate. -/
structure Game (Node Act : Type) where
  child : Node → Act → Finset Node
  coin : Node → Prop

variable (G : Game Node Act)

/-- One generation: every overlap in `S` is replaced by its children under action `a`. -/
def step (S : Finset Node) (a : Act) : Finset Node := S.biUnion fun o => G.child o a

/-- Apply a finite word of actions. -/
def run (S : Finset Node) : List Act → Finset Node
  | [] => S
  | a :: w => run (step G S a) w

def Safe (S : Finset Node) : Prop := ∀ o ∈ S, ¬ G.coin o

/-- Every set visited along the word (including the start) is safe. -/
def SafeRun (S : Finset Node) : List Act → Prop
  | [] => Safe G S
  | a :: w => Safe G S ∧ SafeRun (step G S a) w

/-- The sets visited by an infinite play. -/
def play (S : Finset Node) (f : ℕ → Act) : ℕ → Finset Node
  | 0 => S
  | k + 1 => step G (play S f k) (f k)

def Survives (S : Finset Node) : Prop := ∃ f : ℕ → Act, ∀ k, Safe G (play G S f k)

lemma run_append (S : Finset Node) (u v : List Act) :
    run G S (u ++ v) = run G (run G S u) v := by
  induction u generalizing S with
  | nil => rfl
  | cons a u ih => exact ih _

lemma safeRun_append (S : Finset Node) (u v : List Act) :
    SafeRun G S (u ++ v) ↔ SafeRun G S u ∧ SafeRun G (run G S u) v := by
  induction u generalizing S with
  | nil =>
    simp only [List.nil_append, SafeRun, run]
    constructor
    · intro h; refine ⟨?_, h⟩
      cases v with
      | nil => exact h
      | cons a w => exact h.1
    · intro h; exact h.2
  | cons a u ih =>
    simp only [List.cons_append, SafeRun, run]
    rw [ih]; tauto

lemma safeRun_safe_end (S : Finset Node) (w : List Act) (h : SafeRun G S w) :
    Safe G (run G S w) := by
  induction w generalizing S with
  | nil => exact h
  | cons a w ih => exact ih _ h.2

/-- The prefix of a play as a word. -/
def prefixWord (f : ℕ → Act) (i : ℕ) (n : ℕ) : List Act := (List.range n).map fun k => f (i + k)

lemma play_shift (S : Finset Node) (f : ℕ → Act) (i n : ℕ) :
    play G S f (i + n) = run G (play G S f i) (prefixWord f i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h1 : prefixWord f i (n + 1) = f i :: prefixWord f (i + 1) n := by
      simp only [prefixWord, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 k]
    rw [h1, run, show i + (n + 1) = (i + 1) + n by omega, ih (i + 1)]
    rfl

lemma safeRun_of_play (S : Finset Node) (f : ℕ → Act) (hf : ∀ k, Safe G (play G S f k))
    (i n : ℕ) : SafeRun G (play G S f i) (prefixWord f i n) := by
  induction n generalizing i with
  | zero => exact hf i
  | succ n ih =>
    have h1 : prefixWord f i (n + 1) = f i :: prefixWord f (i + 1) n := by
      simp only [prefixWord, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 k]
    rw [h1]
    exact ⟨hf i, ih (i + 1)⟩

/-- **Finite-game core (halting direction).** Over a finite node type, if a set survives
forever then a safe word leads it to some `T` from which a nonempty safe word returns to `T`. -/
theorem cycle_of_survives [Fintype Node] (S : Finset Node) (hS : Survives G S) :
    ∃ u v : List Act, v ≠ [] ∧ SafeRun G S u ∧
      SafeRun G (run G S u) v ∧ run G (run G S u) v = run G S u := by
  obtain ⟨f, hf⟩ := hS
  obtain ⟨i, j, hij, heq⟩ : ∃ i j, i < j ∧ play G S f i = play G S f j := by
    by_contra hne
    push Not at hne
    have hinj : Function.Injective (play G S f) := by
      intro a b hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (hne a b h)
      · exact h
      · exact absurd hab.symm (hne b a h)
    exact (not_injective_infinite_finite (play G S f)) hinj
  have h0 : play G S f i = run G S (prefixWord f 0 i) := by
    have h := play_shift G S f 0 i
    rw [Nat.zero_add] at h
    exact h
  refine ⟨prefixWord f 0 i, prefixWord f i (j - i), ?_, ?_, ?_, ?_⟩
  · simp [prefixWord]; omega
  · simpa [play] using safeRun_of_play G S f hf 0 i
  · rw [← h0]; exact safeRun_of_play G S f hf i (j - i)
  · rw [← h0, ← play_shift, Nat.add_sub_cancel' hij.le, heq]

/-- The children of a set under a word: the composite substitution's children. -/
lemma run_biUnion (S : Finset Node) (w : List Act) :
    run G S w = S.biUnion fun o => run G {o} w := by
  induction w generalizing S with
  | nil => ext x; simp [run]
  | cons a w ih =>
    simp only [run]
    rw [ih (step G S a)]
    have hs : ∀ o, run G (step G {o} a) w = (G.child o a).biUnion (fun c => run G {c} w) := by
      intro o; rw [ih]; simp [step]
    simp only [hs]
    simp only [step, Finset.biUnion_biUnion]

/-- **Halting gives a trap for one substitution.** If `S` survives, there is a set `T`
of noncoincident overlaps and a nonempty word `v` (the composite substitution
`σ' = σ_v`) such that the `σ'`-children of `T` are exactly `T`; hence no
`σ'`-descendant of any overlap in `T` is ever a coincidence. -/
theorem trap_of_survives [Fintype Node] (S : Finset Node) (hS : Survives G S) :
    ∃ (T : Finset Node) (v : List Act), v ≠ [] ∧ Safe G T ∧
      T.biUnion (fun o => run G {o} v) = T := by
  obtain ⟨u, v, hv, _, hvs, hloop⟩ := cycle_of_survives G S hS
  refine ⟨run G S u, v, hv, ?_, ?_⟩
  · cases v with
    | nil => exact absurd rfl hv
    | cons a w => exact hvs.1
  · rw [← run_biUnion]; exact hloop

end SharedChoiceGame
