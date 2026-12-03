import Mathlib
import Foundations.Dynamics.RecurrenceWordArithmetic

/-!
# Finite substitution and incidence arithmetic

Generic finite-alphabet substitution, Parikh, incidence, prefix, and weighted
intertwining lemmas.  The layer is independent of the source argument and of any specific
substitution instance.
-/

namespace Foundations

/-! ## 6. Concrete substitutions and their incidence data -/

section SubstitutionData

variable {α : Type*}

/-- A finite-word substitution on an alphabet. -/
abbrev Substitution (α : Type*) := α → List α

/-- Extend a letter substitution multiplicatively to finite words. -/
def substituteWord (σ : Substitution α) (w : List α) : List α :=
  w.flatMap σ

@[simp] theorem substituteWord_nil (σ : Substitution α) :
    substituteWord σ [] = [] := by
  rfl

@[simp] theorem substituteWord_singleton (σ : Substitution α) (a : α) :
    substituteWord σ [a] = σ a := by
  simp [substituteWord]

/-- Substitution of concatenated words is concatenation of their substitutions. -/
theorem substituteWord_append (σ : Substitution α) (u v : List α) :
    substituteWord σ (u ++ v) = substituteWord σ u ++ substituteWord σ v := by
  simp [substituteWord]

/-- The incidence matrix uses the convention: row = counted letter,
column = substituted letter. -/
def incidenceMatrix [DecidableEq α] [Fintype α] (σ : Substitution α) : Matrix α α ℕ :=
  fun a b => (σ b).count a

@[simp] theorem incidenceMatrix_apply [DecidableEq α] [Fintype α]
    (σ : Substitution α) (a b : α) :
    incidenceMatrix σ a b = (σ b).count a := by
  rfl

/-- A column of the incidence matrix is exactly the Parikh vector of the
corresponding substituted letter. -/
theorem incidence_column_eq_parikh [DecidableEq α] [Fintype α]
    (σ : Substitution α) (b : α) :
    (fun a => incidenceMatrix σ a b) = parikh (σ b) := by
  funext a
  rfl

/-- The weighted mass of a substituted letter is the positive functional
applied to its incidence column. -/
theorem weightedParikh_substitution_letter [DecidableEq α] [Fintype α]
    (σ : Substitution α) (weight : α → ℝ) (b : α) :
    weightedParikh weight (σ b) =
      ∑ a, (incidenceMatrix σ a b : ℝ) * weight a := by
  rfl

/-- Exact count formula for substitution of an arbitrary finite word.
This is the list-sum form of the incidence/Parikh intertwining. -/
theorem parikh_substituteWord_listSum [DecidableEq α] [Fintype α]
    (σ : Substitution α) (w : List α) (a : α) :
    parikh (substituteWord σ w) a =
      (w.map (fun b => incidenceMatrix σ a b)).sum := by
  simp [parikh, substituteWord, incidenceMatrix, Function.comp_def, List.count_flatMap]

/-- Iterated substitution on one letter. -/
def substituteIterate (σ : Substitution α) : ℕ → α → List α
  | 0, a => [a]
  | n + 1, a => substituteWord σ (substituteIterate σ n a)

@[simp] theorem substituteIterate_zero (σ : Substitution α) (a : α) :
    substituteIterate σ 0 a = [a] := by
  rfl

@[simp] theorem substituteIterate_succ (σ : Substitution α) (n : ℕ) (a : α) :
    substituteIterate σ (n + 1) a =
      substituteWord σ (substituteIterate σ n a) := by
  rfl

/-- Substitution preserves the prefix relation on finite words. -/
theorem substituteWord_prefix
    (σ : Substitution α) {u v : List α} (huv : u <+: v) :
    substituteWord σ u <+: substituteWord σ v := by
  rcases huv with ⟨t, rfl⟩
  refine ⟨substituteWord σ t, ?_⟩
  exact (substituteWord_append σ u t).symm

/-- If every substituted letter is nonempty, then substitution preserves
nonemptiness of finite words. -/
theorem substituteWord_ne_nil_of_ne_nil
    (σ : Substitution α) (hσ : ∀ a, σ a ≠ [])
    {w : List α} (hw : w ≠ []) : substituteWord σ w ≠ [] := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a t =>
      simp [substituteWord, hσ a]

/-- Under positive letter weights and non-erasing substitution, every
nonempty substituted word has strictly positive weighted Parikh mass. -/
theorem weightedParikh_substitute_pos
    [DecidableEq α] [Fintype α]
    (σ : Substitution α) (weight : α → ℝ)
    (hweight : ∀ a, 0 < weight a)
    (hσ : ∀ a, σ a ≠ []) {w : List α} (hw : w ≠ []) :
    0 < weightedParikh weight (substituteWord σ w) := by
  apply weightedParikh_pos_of_nonempty weight (substituteWord σ w) hweight
  exact substituteWord_ne_nil_of_ne_nil σ hσ hw

/-- A non-erasing substitution has nonempty iterates of every letter. -/
theorem substituteIterate_ne_nil
    (σ : Substitution α) (hσ : ∀ a, σ a ≠ []) :
    ∀ n a, substituteIterate σ n a ≠ [] := by
  intro n
  induction n with
  | zero =>
      intro a
      simp
  | succ n ih =>
      intro a
      rw [substituteIterate_succ]
      exact substituteWord_ne_nil_of_ne_nil σ hσ (ih a)

/-- Substitution can be iterated on arbitrary finite words. -/
def substituteWordIterate (σ : Substitution α) : ℕ → List α → List α
  | 0, w => w
  | n + 1, w => substituteWord σ (substituteWordIterate σ n w)

@[simp] theorem substituteWordIterate_zero
    (σ : Substitution α) (w : List α) :
    substituteWordIterate σ 0 w = w := by
  rfl

@[simp] theorem substituteWordIterate_succ
    (σ : Substitution α) (n : ℕ) (w : List α) :
    substituteWordIterate σ (n + 1) w =
      substituteWord σ (substituteWordIterate σ n w) := by
  rfl

/-- Every iterate preserves finite-word prefixes. -/
theorem substituteWordIterate_prefix
    (σ : Substitution α) {u v : List α} (huv : u <+: v) :
    ∀ n, substituteWordIterate σ n u <+: substituteWordIterate σ n v := by
  intro n
  induction n with
  | zero =>
      simpa using huv
  | succ n ih =>
      rw [substituteWordIterate_succ, substituteWordIterate_succ]
      exact substituteWord_prefix σ ih

/-- Under a non-erasing substitution, every iterate of a nonempty word is nonempty. -/
theorem substituteWordIterate_ne_nil
    (σ : Substitution α) (hσ : ∀ a, σ a ≠ []) {w : List α} (hw : w ≠ []) :
    ∀ n, substituteWordIterate σ n w ≠ [] := by
  intro n
  induction n with
  | zero =>
      simpa using hw
  | succ n ih =>
      rw [substituteWordIterate_succ]
      exact substituteWord_ne_nil_of_ne_nil σ hσ ih

/-- The Parikh vector of a cons is a coordinate basis vector plus the tail Parikh vector. -/
theorem parikh_cons_eq_single_add [DecidableEq α]
    (a : α) (w : List α) :
    parikh (a :: w) = Pi.single a 1 + parikh w := by
  funext b
  by_cases h : a = b
  · subst b
    simp [parikh, Nat.add_comm]
  · simp [parikh, h]

/-- Matrix/Parikh intertwining: the incidence matrix sends the Parikh vector of a
word to the Parikh vector of its substituted word. -/
theorem incidenceMatrix_mulVec_parikh [DecidableEq α] [Fintype α]
    (σ : Substitution α) (w : List α) :
    (incidenceMatrix σ).mulVec (parikh w) = parikh (substituteWord σ w) := by
  induction w with
  | nil =>
      ext a
      simp [Matrix.mulVec, dotProduct, parikh, substituteWord]
  | cons b w ih =>
      rw [parikh_cons_eq_single_add, Matrix.mulVec_add, Matrix.mulVec_single_one, ih]
      ext a
      simp [substituteWord, parikh, incidenceMatrix]

/-- The arbitrary-word iterate agrees with the one-letter iterate on singletons. -/
theorem substituteWordIterate_singleton
    (σ : Substitution α) (n : ℕ) (a : α) :
    substituteWordIterate σ n [a] = substituteIterate σ n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [substituteWordIterate_succ, substituteIterate_succ, ih]

/-- Iterated matrix/Parikh intertwining for every finite word. -/
theorem incidenceMatrix_pow_mulVec_parikh [DecidableEq α] [Fintype α]
    (σ : Substitution α) (n : ℕ) (w : List α) :
    ((incidenceMatrix σ) ^ n).mulVec (parikh w) =
      parikh (substituteWordIterate σ n w) := by
  induction n with
  | zero =>
      simp [substituteWordIterate]
  | succ n ih =>
      rw [pow_succ']
      rw [← Matrix.mulVec_mulVec]
      rw [ih, substituteWordIterate_succ]
      exact incidenceMatrix_mulVec_parikh σ (substituteWordIterate σ n w)

/-- In particular, the `n`th power of the incidence matrix applied to the Parikh
vector of a letter is the Parikh vector of its `n`th substituted word. -/
theorem incidenceMatrix_pow_mulVec_letter [DecidableEq α] [Fintype α]
    (σ : Substitution α) (n : ℕ) (a : α) :
    ((incidenceMatrix σ) ^ n).mulVec (parikh [a]) =
      parikh (substituteIterate σ n a) := by
  rw [incidenceMatrix_pow_mulVec_parikh, substituteWordIterate_singleton]

/-- The weighted Parikh mass of a singleton is its letter weight. -/
@[simp] theorem weightedParikh_singleton [DecidableEq α] [Fintype α]
    (weight : α → ℝ) (a : α) :
    weightedParikh weight [a] = weight a := by
  unfold weightedParikh
  rw [Finset.sum_eq_single a]
  · simp [parikh]
  · intro b _ hba
    have hab : a ≠ b := Ne.symm hba
    simp [parikh, hab]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

/-- A left eigenfunctional on substitution letters scales the weighted Parikh
mass of every finite substituted word by the same scalar. -/
theorem weightedParikh_substitute_eq_scale [DecidableEq α] [Fintype α]
    (σ : Substitution α) (weight : α → ℝ) (β : ℝ)
    (hscale : ∀ a, weightedParikh weight (σ a) = β * weight a) :
    ∀ w : List α,
      weightedParikh weight (substituteWord σ w) = β * weightedParikh weight w := by
  intro w
  induction w with
  | nil =>
      simp [substituteWord]
  | cons a w ih =>
      rw [show substituteWord σ (a :: w) = σ a ++ substituteWord σ w by rfl]
      rw [weightedParikh_append, hscale a, ih]
      rw [show weightedParikh weight (a :: w) =
          weightedParikh weight [a] + weightedParikh weight w by
            simpa only [show a :: w = [a] ++ w by rfl] using
              weightedParikh_append weight [a] w]
      simp only [weightedParikh_singleton]
      ring

/-- Iterating a substitution with a scaling eigenfunctional multiplies weighted
Parikh mass by the corresponding power. -/
theorem weightedParikh_substituteWordIterate_eq_pow [DecidableEq α] [Fintype α]
    (σ : Substitution α) (weight : α → ℝ) (β : ℝ)
    (hscale : ∀ a, weightedParikh weight (σ a) = β * weight a) :
    ∀ (n : ℕ) (w : List α),
      weightedParikh weight (substituteWordIterate σ n w) =
        β ^ n * weightedParikh weight w := by
  intro n w
  induction n with
  | zero =>
      simp [substituteWordIterate]
  | succ n ih =>
      rw [substituteWordIterate_succ]
      rw [weightedParikh_substitute_eq_scale σ weight β hscale]
      rw [ih]
      rw [pow_succ]
      ring

/-- The same scaling law for the iterated image of a single letter. -/
theorem weightedParikh_substituteIterate_eq_pow [DecidableEq α] [Fintype α]
    (σ : Substitution α) (weight : α → ℝ) (β : ℝ)
    (hscale : ∀ a, weightedParikh weight (σ a) = β * weight a)
    (n : ℕ) (a : α) :
    weightedParikh weight (substituteIterate σ n a) =
      β ^ n * weight a := by
  rw [← substituteWordIterate_singleton]
  rw [weightedParikh_substituteWordIterate_eq_pow σ weight β hscale n [a]]
  simp

/-- Iterated substitution distributes over word concatenation. -/
theorem substituteWordIterate_append
    (σ : Substitution α) (n : ℕ) (u v : List α) :
    substituteWordIterate σ n (u ++ v) =
      substituteWordIterate σ n u ++ substituteWordIterate σ n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [substituteWordIterate_succ, substituteWordIterate_succ,
        substituteWordIterate_succ, ih]
      exact substituteWord_append σ _ _

/-- For a non-erasing substitution, a proper prefix remains proper after every
number of substitution iterates. -/
theorem substituteWordIterate_properPrefix
    (σ : Substitution α) (hσ : ∀ a, σ a ≠ [])
    {u v : List α} (huv : u <+: v) (hne : u ≠ v) (n : ℕ) :
    substituteWordIterate σ n u <+: substituteWordIterate σ n v ∧
      substituteWordIterate σ n u ≠ substituteWordIterate σ n v := by
  rcases huv with ⟨t, rfl⟩
  have ht : t ≠ [] := by
    intro ht
    subst t
    simp at hne
  have hiter_t : substituteWordIterate σ n t ≠ [] :=
    substituteWordIterate_ne_nil σ hσ ht n
  rw [substituteWordIterate_append]
  constructor
  · refine ⟨substituteWordIterate σ n t, rfl⟩
  · intro heq
    have hlen := congrArg List.length heq
    have hpos : 0 < (substituteWordIterate σ n t).length :=
      List.length_pos_of_ne_nil hiter_t
    simp only [List.length_append] at hlen
    omega

/-- Consequently a proper prefix has strictly smaller positive Perron mass after
every non-erasing substitution iterate. -/
theorem weightedParikh_iterate_lt_of_properPrefix [DecidableEq α] [Fintype α]
    (σ : Substitution α) (hσ : ∀ a, σ a ≠ [])
    (weight : α → ℝ) (hweight : ∀ a, 0 < weight a)
    {u v : List α} (huv : u <+: v) (hne : u ≠ v) (n : ℕ) :
    weightedParikh weight (substituteWordIterate σ n u) <
      weightedParikh weight (substituteWordIterate σ n v) := by
  rcases substituteWordIterate_properPrefix σ hσ huv hne n with ⟨hp, hne'⟩
  exact weightedParikh_lt_of_prefix weight _ _ hweight hp hne'

end SubstitutionData

end Foundations
