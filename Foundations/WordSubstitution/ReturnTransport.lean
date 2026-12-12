import Foundations.Substitutions.UniformSourceLanguage

/-!
# Finite separation of noncommuting word transports by actual returns

The same checked source word used by the integral return-lattice producer
separates arbitrary multiplicative letter transports, not only additive
charges. No commutativity, finite order, spectral classification or source
family is assumed. This is not an assertion that NC supplies a transport.
-/
namespace Foundations.WordSubstitution.ReturnTransport

open Foundations.Substitutions.Dynamics.SubstitutionRecurrence

variable {A G : Type*} [DecidableEq A] [LeftCancelMonoid G]

def wordValue (g : A → G) (w : List A) : G := (w.map g).prod

omit [DecidableEq A] in
@[simp] theorem wordValue_nil (g : A → G) : wordValue g [] = 1 := rfl

omit [DecidableEq A] in
theorem wordValue_append (g : A → G) (u v : List A) :
    wordValue g (u ++ v) = wordValue g u * wordValue g v := by
  simp [wordValue]

theorem prefix_step (g : A → G) (w : List A) (i : ℕ) (hi : i < w.length) :
    wordValue g (w.take (i+1)) = wordValue g (w.take i) * g w[i] := by
  rw [List.take_succ_eq_append_getElem hi, wordValue_append]
  simp [wordValue]

/-- Only literal cuts of ONE finite source word are tested. -/
def ReturnBlind (g : A → G) (w : List A) : Prop :=
  ∀ i j : Fin w.length, w[i] = w[j] →
    wordValue g (w.take i.val) = wordValue g (w.take j.val)

/-- Shared predecessors force equality of endpoint states. The order of
the possibly noncommuting operators is fixed by actual word composition. -/
theorem heights_eq_of_steps (g height : A → G) (w : List A)
    (connected : ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b)
    (step : ∀ a b, Adjacent w a b → height b = height a * g a) :
    ∀ a b, height a = height b := by
  have shared (a b : A) (hab : SharedLeftNeighbour w a b) : height a = height b := by
    obtain ⟨c,ha,hb⟩ := hab
    exact (step c a ha).trans (step c b hb).symm
  intro a b
  have h := connected a b
  induction h with
  | rel x y hxy => exact shared x y hxy
  | refl x => rfl
  | symm x y hxy ih => exact ih.symm
  | trans x y z hxy hyz ih1 ih2 => exact ih1.trans ih2

/-- The connected shared-predecessor certificate rules out ALL
return-blind multiplicative transports, including noncommuting ones. -/
theorem letters_eq_one_of_returnBlind (g : A → G) (w : List A)
    (right : ∀ a, ∃ b, Adjacent w a b)
    (connected : ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b)
    (blind : ReturnBlind g w) : ∀ a, g a = 1 := by
  have occurs (a : A) : a ∈ w := by
    obtain ⟨b,i,hi,ha,hb⟩ := right a
    exact ha ▸ List.getElem_mem (by omega : i < w.length)
  let height : A → G := fun a => wordValue g (w.take (w.idxOf a))
  have at_cut (i : ℕ) (hi : i < w.length) :
      wordValue g (w.take i) = height w[i] := by
    exact blind ⟨i,hi⟩ ⟨w.idxOf w[i],List.idxOf_lt_length_iff.mpr (occurs w[i])⟩
      (List.getElem_idxOf _).symm
  have edge (a b : A) (hab : Adjacent w a b) : height b = height a * g a := by
    obtain ⟨i,hi,ha,hb⟩ := hab
    have hs := prefix_step g w i (by omega)
    rw [at_cut (i+1) hi,at_cut i (by omega),ha,hb] at hs
    exact hs
  have same := heights_eq_of_steps g height w connected edge
  intro a
  obtain ⟨b,hab⟩ := right a
  have hs := edge a b hab
  rw [same b a] at hs
  exact mul_left_cancel (show height a * g a = height a * 1 by simpa using hs.symm)

theorem returnBlind_iff_letters_eq_one (g : A → G) (w : List A)
    (right : ∀ a, ∃ b, Adjacent w a b)
    (connected : ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b) :
    ReturnBlind g w ↔ ∀ a, g a = 1 := by
  refine ⟨letters_eq_one_of_returnBlind g w right connected,?_⟩
  intro trivial i j same
  have hg : g = fun _ => 1 := funext trivial
  rw [hg]
  simp [wordValue]

/-- A nontrivial transport is detected by two actual same-label cuts in
the checked word. This is a finite witness, not an arbitrary offset. -/
theorem actual_return_detects_nontrivial (g : A → G) (w : List A)
    (right : ∀ a, ∃ b, Adjacent w a b)
    (connected : ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b)
    (nontrivial : ∃ a, g a ≠ 1) :
    ∃ i j : Fin w.length, w[i] = w[j] ∧
      wordValue g (w.take i.val) ≠ wordValue g (w.take j.val) := by
  classical
  by_contra none
  have blind : ReturnBlind g w := by
    intro i j same
    by_contra different
    exact none ⟨i,j,same,different⟩
  obtain ⟨a,ha⟩ := nontrivial
  exact ha (letters_eq_one_of_returnBlind g w right connected blind a)

section Search
variable [DecidableEq G]

def allCuts (w : List A) : List (Fin w.length × Fin w.length) :=
  (List.finRange w.length).flatMap fun i => (List.finRange w.length).map fun j => (i,j)

@[simp] theorem mem_allCuts (w : List A) (ij : Fin w.length × Fin w.length) :
    ij ∈ allCuts w := by
  rcases ij with ⟨i,j⟩
  simp [allCuts]

/-- Computable finite search. There is no choice-based return witness. -/
def findDetectingReturn (g : A → G) (w : List A) : Option (Fin w.length × Fin w.length) :=
  (allCuts w).find? fun ij => decide (w[ij.1] = w[ij.2] ∧
    wordValue g (w.take ij.1.val) ≠ wordValue g (w.take ij.2.val))

theorem findDetectingReturn_sound (g : A → G) (w : List A)
    (ij : Fin w.length × Fin w.length) (found : findDetectingReturn g w = some ij) :
    w[ij.1] = w[ij.2] ∧
      wordValue g (w.take ij.1.val) ≠ wordValue g (w.take ij.2.val) := by
  have h := List.find?_some (p := fun ab : Fin w.length × Fin w.length =>
    decide (w[ab.1] = w[ab.2] ∧
      wordValue g (w.take ab.1.val) ≠ wordValue g (w.take ab.2.val))) found
  exact of_decide_eq_true h

theorem findDetectingReturn_none_iff (g : A → G) (w : List A) :
    findDetectingReturn g w = none ↔ ReturnBlind g w := by
  simp only [findDetectingReturn,List.find?_eq_none,mem_allCuts,true_implies,
    decide_eq_true_eq,not_and_or,not_not,ReturnBlind]
  constructor
  · intro h i j same
    exact (h (i,j)).resolve_left (not_not.mpr same)
  · intro h ij
    by_cases same : w[ij.1] = w[ij.2]
    · exact Or.inr (h ij.1 ij.2 same)
    · exact Or.inl same

theorem findDetectingReturn_none_iff_trivial (g : A → G) (w : List A)
    (right : ∀ a, ∃ b, Adjacent w a b)
    (connected : ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b) :
    findDetectingReturn g w = none ↔ ∀ a, g a = 1 := by
  rw [findDetectingReturn_none_iff,returnBlind_iff_letters_eq_one g w right connected]

end Search

end Foundations.WordSubstitution.ReturnTransport
