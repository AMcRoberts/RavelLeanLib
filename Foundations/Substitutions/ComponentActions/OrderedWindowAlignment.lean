import Foundations.Substitutions.ComponentActions.PointedHistory

/-! Actual ordered word cuts with positive physical lengths. A common
expanded word and a common half-open physical window identify the complete
pointed word. No incidence form, word-order restriction, or search bound
occurs in the argument. -/
namespace Foundations.Substitutions.ComponentActions
open Foundations.Substitutions.ComponentActions.PointedHistory

variable {A : Type*}

def wordMass (weight : A → ℝ) (w : List A) : ℝ := (w.map weight).sum

@[simp] theorem wordMass_nil (weight : A → ℝ) : wordMass weight [] = 0 := rfl

@[simp] theorem wordMass_cons (weight : A → ℝ) (a : A) (w : List A) :
    wordMass weight (a :: w) = weight a + wordMass weight w := by
  simp [wordMass]

theorem wordMass_nonneg (weight : A → ℝ) (positive : ∀ a, 0 < weight a)
    (w : List A) : 0 ≤ wordMass weight w := by
  induction w with
  | nil => simp
  | cons a w ih =>
      rw [wordMass_cons]
      exact add_nonneg (positive a).le ih

def prefixMass (weight : A → ℝ) (w : List A) (i : ℕ) : ℝ :=
  wordMass weight (w.take i)

@[simp] theorem prefixMass_zero (weight : A → ℝ) (w : List A) :
    prefixMass weight w 0 = 0 := rfl

@[simp] theorem prefixMass_cons_succ (weight : A → ℝ) (a : A) (w : List A) (i : ℕ) :
    prefixMass weight (a :: w) (i+1) = weight a + prefixMass weight w i := by
  simp [prefixMass]

/-- A physical point selects at most one actual occurrence in a word. The
upper bound is strict, so a shared endpoint selects the following letter. -/
theorem physical_window_cut_unique (weight : A → ℝ)
    (positive : ∀ a, 0 < weight a) (w : List A) (i j : ℕ)
    (hi : i < w.length) (hj : j < w.length) (x : ℝ)
    (left : prefixMass weight w i ≤ x ∧
      x < prefixMass weight w i + weight (w[i]'hi))
    (right : prefixMass weight w j ≤ x ∧
      x < prefixMass weight w j + weight (w[j]'hj)) : i = j := by
  induction w generalizing i j x with
  | nil => simp at hi
  | cons a w ih =>
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              have nonneg := wordMass_nonneg weight positive (w.take j)
              simp only [prefixMass_zero, prefixMass_cons_succ,
                List.getElem_cons_zero, zero_add] at left right
              change 0 ≤ prefixMass weight w j at nonneg
              linarith [left.2, right.1]
      | succ i =>
          cases j with
          | zero =>
              have nonneg := wordMass_nonneg weight positive (w.take i)
              simp only [prefixMass_zero, prefixMass_cons_succ,
                List.getElem_cons_zero, zero_add] at left right
              change 0 ≤ prefixMass weight w i at nonneg
              linarith [right.2, left.1]
          | succ j =>
              have hi' : i < w.length := by simpa using hi
              have hj' : j < w.length := by simpa using hj
              simp only [prefixMass_cons_succ, List.getElem_cons_succ] at left right
              have equal := ih i j hi' hj' (x-weight a)
                ⟨by linarith [left.1], by linarith [left.2]⟩
                ⟨by linarith [right.1], by linarith [right.2]⟩
              exact congrArg Nat.succ equal

/-- Alignment retains order: a common expanded word and common physical
window force equality of prefix, selected letter, and suffix. -/
theorem pointed_word_eq_of_common_word_and_window (weight : A → ℝ)
    (positive : ∀ a, 0 < weight a) (s t : MarkedWord A)
    (full : s.full = t.full) (x : ℝ)
    (left : wordMass weight s.pre ≤ x ∧ x < wordMass weight s.pre + weight s.label)
    (right : wordMass weight t.pre ≤ x ∧ x < wordMass weight t.pre + weight t.label) :
    s = t := by
  have hs : s.pre.length < s.full.length := by simp [MarkedWord.full]
  have ht : t.pre.length < s.full.length := by rw [full]; simp [MarkedWord.full]
  have left' : prefixMass weight s.full s.pre.length ≤ x ∧
      x < prefixMass weight s.full s.pre.length + weight (s.full[s.pre.length]'hs) := by
    simpa [prefixMass, MarkedWord.full] using left
  have right' : prefixMass weight s.full t.pre.length ≤ x ∧
      x < prefixMass weight s.full t.pre.length + weight (s.full[t.pre.length]'ht) := by
    simp only [full]
    simpa [prefixMass, MarkedWord.full] using right
  have lengths := physical_window_cut_unique weight positive s.full
    s.pre.length t.pre.length hs ht x left' right'
  have prefixes : s.pre = t.pre := by
    have h := congrArg (fun i => s.full.take i) lengths
    have hs' : s.full.take s.pre.length = s.pre := by simp [MarkedWord.full]
    have ht' : s.full.take t.pre.length = t.pre := by rw [full]; simp [MarkedWord.full]
    exact hs'.symm.trans (h.trans ht')
  have tails : s.label :: s.post = t.label :: t.post := by
    have h := full
    change s.pre ++ s.label :: s.post = t.pre ++ t.label :: t.post at h
    rw [prefixes] at h
    exact List.append_cancel_left h
  cases s with
  | mk sp sl ss =>
    cases t with
    | mk tp tl ts =>
      dsimp at prefixes tails
      cases prefixes
      obtain ⟨labels,suffixes⟩ := List.cons.inj tails
      cases labels
      cases suffixes
      rfl

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.ProperReturnProcess

/-- Apply window alignment to the actual expanded words supplied by legal
source histories. Ordered prefixes and suffixes are retained in the result. -/
theorem legal_histories_align_in_common_window [Fintype A] [DecidableEq A]
    (I : Input A) (weight : A → ℝ) (positive : ∀ a, 0 < weight a)
    {s t u v : MarkedWord A} {es fs : List (Edge I)}
    (left : LegalHistory I s es t) (right : LegalHistory I u fs v)
    (same_parent_word : s.full = u.full) (same_depth : es.length = fs.length)
    (x : ℝ)
    (left_window : wordMass weight t.pre ≤ x ∧
      x < wordMass weight t.pre + weight t.label)
    (right_window : wordMass weight v.pre ≤ x ∧
      x < wordMass weight v.pre + weight v.label) : t = v := by
  apply pointed_word_eq_of_common_word_and_window weight positive t v _ x
    left_window right_window
  rw [left.full_word I, right.full_word I, same_parent_word, same_depth]

/-- The alignment resets the complete chronological contact, including the
transported initial displacement. No backward-fold ordering is substituted
for the actual history. -/
theorem chronological_contact_zero_of_window_alignment [Fintype A] [DecidableEq A]
    (I : Input A) (weight : A → ℝ) (positive : ∀ a, 0 < weight a)
    {s t u v : MarkedWord A} {es fs : List (Edge I)}
    (left : LegalHistory I s es t) (right : LegalHistory I u fs v)
    (same_parent_word : s.full = u.full) (same_depth : es.length = fs.length)
    (x : ℝ)
    (left_window : wordMass weight t.pre ≤ x ∧
      x < wordMass weight t.pre + weight t.label)
    (right_window : wordMass weight v.pre ≤ x ∧
      x < wordMass weight v.pre + weight v.label) :
    displacement I es.reverse fs.reverse +
      iterate I es.length (s.prefix-u.prefix) = 0 := by
  have aligned := legal_histories_align_in_common_window I weight positive
    left right same_parent_word same_depth x left_window right_window
  have contact := left.paired_prefix_formula I right same_depth
  exact contact.symm.trans (by rw [aligned]; exact sub_self _)

#print axioms physical_window_cut_unique
#print axioms pointed_word_eq_of_common_word_and_window
#print axioms legal_histories_align_in_common_window
#print axioms chronological_contact_zero_of_window_alignment
end Foundations.Substitutions.ComponentActions
