import Mathlib
import Mathlib.Data.Finset.Lattice.Fold
import Foundations.WordSubstitution

namespace Foundations
namespace WordCombinatorics

open Foundations.WordSubstitution (Substitution incidenceMatrix)
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

/-! ### Words, morphism iterates, lengths -/

/-- `σⁿ` applied to a word (`σ` extended by concatenation). -/
def sIterWord (σ : Substitution A) (n : ℕ) (w : List A) : List A :=
  (fun v => v.flatMap σ)^[n] w

/-- `|σⁿ| = maxₐ |σⁿ(a)|`. -/
def sMax (σ : Substitution A) (n : ℕ) : ℕ :=
  Finset.univ.sup (fun a => (sIterWord σ n [a]).length)

/-- `⟨σⁿ⟩ = minₐ |σⁿ(a)|`. -/
def sMin (σ : Substitution A) (n : ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a => (sIterWord σ n [a]).length)

def NonErasing (σ : Substitution A) : Prop := ∀ a, σ a ≠ []

/-! ### Bi-infinite words, factors, complexity, recurrence -/

/-- Length-`n` factors of `x : ℤ → A`. -/
def factorSetZ (x : ℤ → A) (n : ℕ) : Set (List A) :=
  {w | w.length = n ∧ ∃ i : ℤ, ∀ t : ℕ, t < n →
    ∃ h : t < w.length, x (i + t) = w.get ⟨t, h⟩}

/-- Complexity `p_x(n)`. -/
noncomputable def px (x : ℤ → A) (n : ℕ) : ℕ := Nat.card (factorSetZ x n)

/-- `w` is a `k`-th power. -/
def IsKPower (k : ℕ) (w : List A) : Prop :=
  ∃ u : List A, u ≠ [] ∧ w = (List.replicate k u).flatten

/-- `x` is `k`-power-free: no factor is a `k`-th power. -/
def PowerFree (x : ℤ → A) (k : ℕ) : Prop :=
  ∀ n, ∀ w ∈ factorSetZ x n, ¬ IsKPower k w

def Recurrent (x : ℤ → A) : Prop :=
  ∀ n, ∀ w ∈ factorSetZ x n, ∀ N : ℤ, ∃ i : ℤ, N < i ∧
    ∀ t : ℕ, ∀ h : t < w.length, x (i + t) = w.get ⟨t, h⟩

/-- `r` is a return word to `u` in `x`: `r ++ u` is a factor, `u` is a prefix,
and `u` occurs in `r ++ u` exactly at positions `0` and `r.length`. -/
def ReturnWord (x : ℤ → A) (u r : List A) : Prop :=
  (∃ n, (r ++ u) ∈ factorSetZ x n) ∧ u <+: (r ++ u) ∧
  (∀ s : ℕ, s < r.length + u.length →
    ((r ++ u).drop s).take u.length = u → s = 0 ∨ s = r.length)

/-- `x` is linearly recurrent for the constant `K`. -/
def LinearlyRecurrent (x : ℤ → A) (K : ℕ) : Prop :=
  Recurrent x ∧ ∀ n, ∀ u ∈ factorSetZ x n, ∀ r, ReturnWord x u r →
    r.length ≤ K * u.length

def Aperiodic (x : ℤ → A) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ i : ℤ, x (i + p) ≠ x i

/-! ### σ-decomposition and recognizability (Definition 1) -/

def WindowEqZ (x : ℤ → A) (p q : ℤ) (L : ℕ) : Prop :=
  ∀ t : ℤ, -(L : ℤ) ≤ t → t ≤ (L : ℤ) → x (p + t) = x (q + t)

def BlockDecomp (σ : Substitution A) (x : ℤ → A) (c : ℤ → ℤ) : Prop :=
  StrictMono c ∧
  (∀ k : ℤ, c (k + 1) - c k = ((σ (x k)).length : ℤ)) ∧
  (∀ (k t : ℤ), 0 ≤ t → t < c (k + 1) - c k →
    (σ (x k))[t.toNat]? = some (x (c k + t)))

def AdmissibleFixedPoint (σ : Substitution A) (x : ℤ → A) : Prop :=
  ∃ c : ℤ → ℤ, BlockDecomp σ x c ∧ c 0 = 0

/-- `σⁿ` as a morphism `A → List A`. -/
def sPow (σ : Substitution A) (n : ℕ) : Substitution A := fun a => sIterWord σ n [a]

/-- Definition 1: `σ` is recognizable on `x` with constant `L`. -/
def RecognizableOnWith (σ : Substitution A) (x : ℤ → A) (L : ℕ) : Prop :=
  0 < L ∧ ∀ c : ℤ → ℤ, BlockDecomp σ x c →
    ∀ i m : ℤ, WindowEqZ x m (c i) L → ∃ j : ℤ, m = c j ∧ x i = x j

def RecognizableOn (σ : Substitution A) (x : ℤ → A) : Prop :=
  ∃ L, RecognizableOnWith σ x L

/-- The constant of recognizability: the least `L` that works. -/
def IsConstantOfRecognizability (σ : Substitution A) (x : ℤ → A) (L : ℕ) : Prop :=
  RecognizableOnWith σ x L ∧ ∀ L', RecognizableOnWith σ x L' → L ≤ L'

/-- Primitivity of the (real) incidence matrix. -/
def MatPrimitive (M : Matrix A A ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (M ^ k) i j

def incReal (σ : Substitution A) : Matrix A A ℝ :=
  (incidenceMatrix σ).map (fun n : ℕ => (n : ℝ))

lemma sIterWord_succ (σ : Substitution A) (n : ℕ) (w : List A) :
    sIterWord σ (n + 1) w = (sIterWord σ n w).flatMap σ := by
  have hcomm : ∀ k (v : List A),
      (fun z => z.flatMap σ)^[k] (v.flatMap σ) =
        ((fun z => z.flatMap σ)^[k] v).flatMap σ := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      simp only [Function.iterate_succ_apply]
      rw [ih]
  exact hcomm n w

lemma sIterWord_singleton_length_pos (σ : Substitution A) (n : ℕ)
    (hne : NonErasing σ) (a : A) : 0 < (sIterWord σ n [a]).length := by
  induction n with
  | zero => simp [sIterWord]
  | succ n ih =>
    rw [sIterWord_succ]
    have hlist : sIterWord σ n [a] ≠ [] := List.ne_nil_of_length_pos ih
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hlist
    have hσ : σ b ≠ [] := hne b
    have hflat : (sIterWord σ n [a]).flatMap σ ≠ [] := by
      induction htail : sIterWord σ n [a] with
      | nil => exact (hlist htail).elim
      | cons b' l =>
        cases hs : σ b' with
        | nil => exact ((hne b') hs).elim
        | cons z zs => simp [hs]
    exact List.length_pos_iff.mpr hflat

lemma sMax_pos (σ : Substitution A) (n : ℕ) (hne : NonErasing σ) (hn : 0 < n) :
    0 < sMax σ n := by
  classical
  let a : A := Classical.arbitrary A
  have ha := sIterWord_singleton_length_pos σ n hne a
  exact (Finset.lt_sup_iff.mpr ⟨a, Finset.mem_univ a, ha⟩)

lemma sMin_pos (σ : Substitution A) (n : ℕ) (hne : NonErasing σ) (hn : 0 < n) :
    0 < sMin σ n := by
  classical
  simp [sMin, sIterWord_singleton_length_pos σ n hne]

lemma nonempty_image_of_admissible (σ : Substitution A) (x : ℤ → A)
    (hadm : AdmissibleFixedPoint σ x) : ∃ a, σ a ≠ [] := by
  obtain ⟨c, hc, _⟩ := hadm
  let k : ℤ := 0
  have hpos : 0 < c (k + 1) - c k := sub_pos.mpr (hc.1 (by omega))
  have heq := hc.2.1 k
  have hlen : 0 < (σ (x k)).length := by
    have hz : (0 : ℤ) < (σ (x k)).length := by simpa [heq] using hpos
    exact_mod_cast hz
  exact ⟨x k, List.ne_nil_of_length_pos hlen⟩



end WordCombinatorics
end Foundations
