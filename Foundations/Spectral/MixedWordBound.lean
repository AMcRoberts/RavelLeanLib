import Mathlib

/-! The mixed difference of an ordered product, with no commutativity assumption. -/

namespace Foundations.Spectral.MixedWordBound

variable {R : Type*} [NormedRing R] [NormOneClass R]

structure Entry (R : Type*) where
  left : R
  right : R
  side : Bool

def pick (e : Entry R) (s : Bool → Bool) : R := if s e.side then e.right else e.left

def word (s : Bool → Bool) : List (Entry R) → R
  | [] => 1
  | e :: es => pick e s * word s es

noncomputable def budget (q : Bool) : List (Entry R) → ℝ
  | [] => 0
  | e :: es => (if e.side = q then ‖e.left - e.right‖ else 0) + budget q es

omit [NormOneClass R] in
lemma budget_nonneg (q : Bool) (es : List (Entry R)) : 0 ≤ budget q es := by
  induction es with
  | nil => simp [budget]
  | cons e es ih =>
      unfold budget
      split <;> positivity

omit [NormOneClass R] in
lemma budget_total (es : List (Entry R)) :
    budget false es + budget true es = (es.map fun e => ‖e.left - e.right‖).sum := by
  induction es with
  | nil => simp [budget]
  | cons e es ih =>
      cases hs : e.side <;> simp only [budget, hs, List.map_cons, List.sum_cons, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, zero_add] <;> linarith only [ih]

omit [NormOneClass R] in
private lemma pick_norm (e : Entry R) (s : Bool → Bool)
    (hl : ‖e.left‖ ≤ 1) (hr : ‖e.right‖ ≤ 1) : ‖pick e s‖ ≤ 1 := by
  unfold pick
  split <;> assumption

lemma word_norm (s : Bool → Bool) (es : List (Entry R))
    (h : ∀ e ∈ es, ‖e.left‖ ≤ 1 ∧ ‖e.right‖ ≤ 1) : ‖word s es‖ ≤ 1 := by
  induction es with
  | nil => simp [word]
  | cons e es ih =>
      have he := h e (List.mem_cons_self ..)
      have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      exact (norm_mul_le _ _).trans (mul_le_one₀ (pick_norm e s he.1 he.2) (norm_nonneg _) ht)

lemma single_bound (p : Bool) (s t : Bool → Bool) (es : List (Entry R))
    (agree : ∀ b, b ≠ p → s b = t b)
    (h : ∀ e ∈ es, ‖e.left‖ ≤ 1 ∧ ‖e.right‖ ≤ 1) :
    ‖word s es - word t es‖ ≤ budget p es := by
  induction es with
  | nil => simp [word, budget]
  | cons e es ih =>
      have he := h e (List.mem_cons_self ..)
      have ht (d) (hd : d ∈ es) := h d (List.mem_cons_of_mem _ hd)
      simp only [word, budget]
      by_cases hp : e.side = p
      · have hd : ‖pick e s - pick e t‖ ≤ ‖e.left - e.right‖ := by
          unfold pick
          split <;> split <;> simp [norm_sub_rev]
        have e' : pick e s * word s es - pick e t * word t es =
            (pick e s - pick e t) * word s es + pick e t * (word s es - word t es) := by
          noncomm_ring
        rw [if_pos hp, e']
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_mul_le _ _).trans
            ((mul_le_of_le_one_right (norm_nonneg _) (word_norm s es ht)).trans hd)
        · exact (norm_mul_le _ _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) (pick_norm e t he.1 he.2)).trans (ih ht))
      · have hpick : pick e s = pick e t := by simp [pick, agree _ hp]
        rw [if_neg hp, zero_add, hpick, ← mul_sub]
        exact (norm_mul_le _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (pick_norm e t he.1 he.2)).trans (ih ht))

def bits (a b : Bool) : Bool → Bool := fun p => if p then a else b

def mixed (es : List (Entry R)) : R :=
  word (bits false false) es - word (bits false true) es -
    word (bits true false) es + word (bits true true) es

/-- A crossed pair of ordered products pays only for disagreements on
opposite sides of the cut. -/
theorem mixed_bound (es : List (Entry R)) (h : ∀ e ∈ es, ‖e.left‖ ≤ 1 ∧ ‖e.right‖ ≤ 1) :
    ‖mixed es‖ ≤ budget true es * budget false es := by
  induction es with
  | nil => simp [mixed, word, budget]
  | cons e es ih =>
      have he := h e (List.mem_cons_self ..)
      have ht (d) (hd : d ∈ es) := h d (List.mem_cons_of_mem _ hd)
      cases hs : e.side
      · have heq : mixed (e :: es) = e.left * mixed es +
            (e.left - e.right) * (word (bits false true) es - word (bits true true) es) := by
          unfold mixed
          simp [word, pick, bits, hs]
          noncomm_ring
        have hs' := single_bound true (bits false true) (bits true true) es
          (by intro b hb; cases b <;> simp_all [bits]) ht
        rw [heq]
        simp only [budget, hs, Bool.false_eq_true, ↓reduceIte, zero_add]
        calc
          _ ≤ ‖e.left * mixed es‖ +
              ‖(e.left - e.right) * (word (bits false true) es - word (bits true true) es)‖ :=
            norm_add_le _ _
          _ ≤ budget true es * budget false es + ‖e.left - e.right‖ * budget true es :=
            add_le_add
              ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) he.1).trans (ih ht)))
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hs' (norm_nonneg _)))
          _ = _ := by ring
      · have heq : mixed (e :: es) = e.left * mixed es +
            (e.left - e.right) * (word (bits true false) es - word (bits true true) es) := by
          unfold mixed
          simp [word, pick, bits, hs]
          noncomm_ring
        have hs' := single_bound false (bits true false) (bits true true) es
          (by intro b hb; cases b <;> simp_all [bits]) ht
        rw [heq]
        simp only [budget, hs, Bool.true_eq_false, ↓reduceIte, zero_add]
        calc
          _ ≤ ‖e.left * mixed es‖ +
              ‖(e.left - e.right) * (word (bits true false) es - word (bits true true) es)‖ :=
            norm_add_le _ _
          _ ≤ budget true es * budget false es + ‖e.left - e.right‖ * budget false es :=
            add_le_add
              ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) he.1).trans (ih ht)))
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hs' (norm_nonneg _)))
          _ = _ := by ring

end Foundations.Spectral.MixedWordBound
