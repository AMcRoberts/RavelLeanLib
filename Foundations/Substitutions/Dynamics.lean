import Mathlib
import Foundations.WordSubstitution

/-!
# `Foundations.Substitutions.Dynamics`

Paper-free dynamics of a finite-alphabet substitution acting on one-sided
infinite words: stream prefixes, prolongable fixed points, the abelianised
(incidence-matrix) action on prefix vectors, prefix–suffix edges, and one
greedy step of desubstitution.

Nothing here references a paper.  The definitions follow the standard
substitution-dynamics literature (Canterini–Siegel, *Automate des
préfixes-suffixes*, JTNB 13 (2001); Dumont–Thomas numeration): a prefix–suffix
edge `a → b` labelled `(p, a, s)` exists iff `σ b = p ++ a :: s`, and the
length-`n` prefix of a prolongable fixed point decomposes greedily through such
edges.
-/

namespace Foundations.Substitutions.Dynamics

open Foundations.WordSubstitution

variable {A : Type*}

/-! ## Stream prefixes -/

/-- The first `k` letters of a one-sided infinite word, as a `List`. -/
def streamPrefix (w : ℕ → A) (k : ℕ) : List A :=
  List.ofFn (fun i : Fin k => w i)

@[simp] theorem streamPrefix_zero (w : ℕ → A) : streamPrefix w 0 = [] := by
  simp [streamPrefix]

@[simp] theorem length_streamPrefix (w : ℕ → A) (k : ℕ) :
    (streamPrefix w k).length = k := by
  simp [streamPrefix]

theorem streamPrefix_succ (w : ℕ → A) (k : ℕ) :
    streamPrefix w (k + 1) = streamPrefix w k ++ [w k] := by
  rw [streamPrefix, List.ofFn_succ_last, streamPrefix]
  simp

theorem getElem_streamPrefix (w : ℕ → A) (k i : ℕ) (h : i < k) :
    (streamPrefix w k)[i]'(by simpa using h) = w i := by
  simp [streamPrefix]

/-- `L` is an initial segment of the stream `w`. -/
def IsStreamPrefix (L : List A) (w : ℕ → A) : Prop :=
  ∀ i (h : i < L.length), L[i] = w i

theorem isStreamPrefix_streamPrefix (w : ℕ → A) (k : ℕ) :
    IsStreamPrefix (streamPrefix w k) w := by
  intro i h
  rw [length_streamPrefix] at h
  simpa using getElem_streamPrefix w k i h

theorem IsStreamPrefix.take {L : List A} {w : ℕ → A} (h : IsStreamPrefix L w)
    (m : ℕ) : IsStreamPrefix (L.take m) w := by
  intro i hi
  rw [List.length_take] at hi
  have hiL : i < L.length := lt_of_lt_of_le hi (min_le_right m L.length)
  have := h i hiL
  simpa [List.getElem_take] using this

/-- Two stream prefixes of the same stream agree up to the shorter length; hence
the shorter is a `List`-prefix of the longer. -/
theorem isPrefix_of_isStreamPrefix_of_length_le {L₁ L₂ : List A} {w : ℕ → A}
    (h₁ : IsStreamPrefix L₁ w) (h₂ : IsStreamPrefix L₂ w)
    (hlen : L₁.length ≤ L₂.length) : L₁ <+: L₂ := by
  have hE : L₁ = L₂.take L₁.length := by
    refine List.ext_getElem (by simp [List.length_take, min_eq_left hlen]) ?_
    intro i hiL1 h2
    have hiL2 : i < L₂.length := lt_of_lt_of_le hiL1 hlen
    rw [h₁ i hiL1]
    simp only [List.getElem_take]
    rw [h₂ i hiL2]
  rw [hE]
  exact List.take_prefix _ _

/-! ## Prolongable fixed points -/

/-- `w` is a **fixed point** of `σ`: applying `σ` to any prefix of `w` again
yields a prefix of `w`.  For a growing (prolongable) seed this pins `w` as the
unique fixed point `w = σ(w₀)σ(w₁)⋯`. -/
def IsFixedPoint (σ : Substitution A) (w : ℕ → A) : Prop :=
  ∀ k, IsStreamPrefix (substituteWord σ (streamPrefix w k)) w

/-- Length of the `σ`-image of the length-`k` prefix (`= |σ(w₀)| + ⋯ + |σ(w_{k-1})|`). -/
def blockLen [DecidableEq A] (σ : Substitution A) (w : ℕ → A) (k : ℕ) : ℕ :=
  (substituteWord σ (streamPrefix w k)).length

theorem blockLen_zero [DecidableEq A] (σ : Substitution A) (w : ℕ → A) :
    blockLen σ w 0 = 0 := by simp [blockLen]

theorem blockLen_succ [DecidableEq A] (σ : Substitution A) (w : ℕ → A) (k : ℕ) :
    blockLen σ w (k + 1) = blockLen σ w k + (σ (w k)).length := by
  simp [blockLen, streamPrefix_succ, substituteWord]

theorem blockLen_mono [DecidableEq A] {σ : Substitution A} {w : ℕ → A}
    (hne : ∀ a, σ a ≠ ([] : List A)) : StrictMono (blockLen σ w) := by
  refine strictMono_nat_of_lt_succ (fun j => ?_)
  rw [blockLen_succ]
  have : 0 < (σ (w j)).length := List.length_pos_iff.2 (hne (w j))
  omega

theorem le_blockLen [DecidableEq A] {σ : Substitution A} {w : ℕ → A}
    (hne : ∀ a, σ a ≠ ([] : List A)) (j : ℕ) : j ≤ blockLen σ w j := by
  induction j with
  | zero => simp [blockLen_zero]
  | succ j ih =>
      rw [blockLen_succ]
      have : 0 < (σ (w j)).length := List.length_pos_iff.2 (hne (w j))
      omega

theorem take_streamPrefix (w : ℕ → A) {k N : ℕ} (h : k ≤ N) :
    (streamPrefix w N).take k = streamPrefix w k := by
  refine List.ext_getElem (by simp [min_eq_left h]) (fun i hi hi' => ?_)
  have hik : i < k := by simpa using hi'
  rw [List.getElem_take, getElem_streamPrefix w N i (lt_of_lt_of_le hik h),
    getElem_streamPrefix w k i hik]

/-- Along a fixed point, the `σ`-image of the length-`k` prefix *is* the
length-`blockLen k` prefix. -/
theorem IsFixedPoint.substituteWord_streamPrefix_eq
    [DecidableEq A] {σ : Substitution A} {w : ℕ → A} (h : IsFixedPoint σ w)
    (k : ℕ) :
    substituteWord σ (streamPrefix w k) = streamPrefix w (blockLen σ w k) := by
  have h1 := h k
  have h2 := isStreamPrefix_streamPrefix w (blockLen σ w k)
  have hpre : substituteWord σ (streamPrefix w k) <+:
      streamPrefix w (blockLen σ w k) :=
    isPrefix_of_isStreamPrefix_of_length_le h1 h2 (by simp [blockLen])
  exact (List.IsPrefix.eq_of_length hpre (by simp [blockLen]))

/-! ## Abelianised (incidence-matrix) action -/

/-- Prefix (Parikh) vector of the length-`k` prefix of `w`, valued in `ℤ`. -/
def prefixVector [DecidableEq A] [Fintype A] (w : ℕ → A) (k : ℕ) : A → ℤ :=
  fun a => (parikh (streamPrefix w k) a : ℤ)

@[simp] theorem prefixVector_zero [DecidableEq A] [Fintype A] (w : ℕ → A) :
    prefixVector w 0 = 0 := by
  funext a; simp [prefixVector]

/-- The Parikh vector of a substituted word is the incidence matrix applied to
the Parikh vector of the word. -/
theorem parikh_substituteWord_eq_mulVec [DecidableEq A] [Fintype A]
    (σ : Substitution A) (v : List A) :
    parikh (substituteWord σ v) = (incidenceMatrix σ).mulVec (parikh v) := by
  funext a
  rw [parikh_substituteWord_fintypeSum]
  simp [Matrix.mulVec, dotProduct]

/-- Integer form: the prefix vector of the `σ`-image of a prefix is the integer
incidence matrix applied to that prefix vector. -/
theorem prefixVector_substituteWord [DecidableEq A] [Fintype A]
    (σ : Substitution A) (v : List A) :
    (fun a => (parikh (substituteWord σ v) a : ℤ))
      = ((incidenceMatrix σ).map (fun n : ℕ => (n : ℤ))).mulVec
          (fun a => (parikh v a : ℤ)) := by
  funext a
  rw [parikh_substituteWord_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Nat.cast_sum, Nat.cast_mul]

/-! ## Prefix–suffix edges and one greedy step of desubstitution -/

/-- A prefix–suffix triple `(p, i, s)` **valid** for `σ`: some letter `j` has
`σ j = p ++ i :: s`.  (Canterini–Siegel edge `i → j` labelled `(p, i, s)`.) -/
def ValidPrefixSuffix (σ : Substitution A) (p : List A) (i : A) (s : List A) : Prop :=
  ∃ j, σ j = p ++ i :: s

/-- One greedy step of **desubstitution** of position `k` along a fixed point:
position `k` sits at offset `r` inside `σ (w j)` for the block index `j`, and
the length-`k` prefix splits as `σ`(length-`j` prefix) followed by the
length-`r` prefix of `σ (w j)`. -/
structure DesubStep [DecidableEq A] (σ : Substitution A) (w : ℕ → A) (k : ℕ) where
  j : ℕ
  r : ℕ
  r_lt : r < (σ (w j)).length
  block_le : blockLen σ w j ≤ k
  offset : k = blockLen σ w j + r
  letter_eq : w k = (σ (w j))[r]
  prefix_eq : streamPrefix w k
    = substituteWord σ (streamPrefix w j) ++ (σ (w j)).take r
  j_le : j ≤ k

/-- **Existence of the greedy desubstitution step.**  Along a prolongable fixed
point every position `k` has a `DesubStep`. -/
theorem exists_desubStep [DecidableEq A] {σ : Substitution A} {w : ℕ → A}
    (hfix : IsFixedPoint σ w) (hne : ∀ a, σ a ≠ ([] : List A)) (k : ℕ) :
    Nonempty (DesubStep σ w k) := by
  classical
  -- the block index: least `j` with `k < blockLen σ w (j+1)`
  have hex : ∃ j, k < blockLen σ w (j + 1) := by
    refine ⟨k, ?_⟩
    have := le_blockLen (σ := σ) (w := w) hne (k + 1)
    omega
  set j := Nat.find hex with hjdef
  have hj_spec : k < blockLen σ w (j + 1) := Nat.find_spec hex
  have hj_le : blockLen σ w j ≤ k := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · simp [hj0, blockLen_zero]
    · have := Nat.find_min hex (m := j - 1) (by omega)
      have hjm : j - 1 + 1 = j := by omega
      rw [hjm] at this
      omega
  -- the offset
  have hblk : blockLen σ w (j + 1) = blockLen σ w j + (σ (w j)).length :=
    blockLen_succ σ w j
  set r := k - blockLen σ w j with hrdef
  have hr_lt : r < (σ (w j)).length := by omega
  have hoff : k = blockLen σ w j + r := by omega
  -- the big prefix identity  `streamPrefix w (blockLen (j+1)) = σ(prefix j) ++ σ(w j)`
  have hBIG : streamPrefix w (blockLen σ w (j + 1))
      = substituteWord σ (streamPrefix w j) ++ σ (w j) := by
    have := (hfix.substituteWord_streamPrefix_eq (j + 1)).symm
    rw [streamPrefix_succ, substituteWord_append, substituteWord_singleton] at this
    rw [← this, blockLen]
  have hlen1 : (substituteWord σ (streamPrefix w j)).length = blockLen σ w j := rfl
  have hk_lt : k < blockLen σ w (j + 1) := hj_spec
  -- the prefix identity, proved first
  have hprefix : streamPrefix w k
      = substituteWord σ (streamPrefix w j) ++ (σ (w j)).take r := by
    have h2 : streamPrefix w k
        = (streamPrefix w (blockLen σ w (j + 1))).take k :=
      (take_streamPrefix w (le_of_lt hk_lt)).symm
    rw [h2, hBIG, hoff, ← hlen1, List.take_length_add_append]
  -- the letter identity, from `hprefix` extended by one letter
  have hletter : w k = (σ (w j))[r] := by
    have hk1 : k + 1 ≤ blockLen σ w (j + 1) := hk_lt
    have hp1 : streamPrefix w (k + 1)
        = substituteWord σ (streamPrefix w j) ++ (σ (w j)).take (r + 1) := by
      have h2 : streamPrefix w (k + 1)
          = (streamPrefix w (blockLen σ w (j + 1))).take (k + 1) :=
        (take_streamPrefix w hk1).symm
      have hoff1 : k + 1 = (substituteWord σ (streamPrefix w j)).length + (r + 1) := by
        rw [hlen1]; omega
      rw [h2, hBIG, hoff1, List.take_length_add_append]
    rw [streamPrefix_succ, hprefix] at hp1
    have hp1' : substituteWord σ (streamPrefix w j) ++ ((σ (w j)).take r ++ [w k])
        = substituteWord σ (streamPrefix w j) ++ (σ (w j)).take (r + 1) := by
      rw [← List.append_assoc]; exact hp1
    have hcancel : (σ (w j)).take r ++ [w k] = (σ (w j)).take (r + 1) :=
      List.append_cancel_left hp1'
    have htk : (σ (w j)).take (r + 1)
        = (σ (w j)).take r ++ [(σ (w j))[r]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr_lt]; rfl
    rw [htk] at hcancel
    have hfin := List.append_cancel_left hcancel
    simpa using hfin
  exact ⟨{
    j := j
    r := r
    r_lt := hr_lt
    block_le := hj_le
    offset := hoff
    letter_eq := hletter
    prefix_eq := hprefix
    j_le := le_trans (le_blockLen (σ := σ) (w := w) hne j) hj_le }⟩

/-- The block index of a `DesubStep` is forced: it is the unique `j₀` with
`blockLen j₀ ≤ k < blockLen (j₀+1)`. -/
theorem DesubStep.j_eq [DecidableEq A] {σ : Substitution A} {w : ℕ → A}
    (hne : ∀ a, σ a ≠ ([] : List A)) {k : ℕ} (d : DesubStep σ w k)
    {j₀ : ℕ} (h1 : blockLen σ w j₀ ≤ k) (h2 : k < blockLen σ w (j₀ + 1)) :
    d.j = j₀ := by
  have hmono := blockLen_mono (σ := σ) (w := w) hne
  have hd1 : blockLen σ w d.j ≤ k := d.block_le
  have hd2 : k < blockLen σ w (d.j + 1) := by
    have ho := d.offset
    have hr := d.r_lt
    have hs := blockLen_succ σ w d.j
    omega
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have := hmono.monotone (show d.j + 1 ≤ j₀ by omega)
    omega
  · have := hmono.monotone (show j₀ + 1 ≤ d.j by omega)
    omega

/-- The offset of a `DesubStep` at `k` is `k - blockLen (d.j)`. -/
theorem DesubStep.r_eq [DecidableEq A] {σ : Substitution A} {w : ℕ → A}
    {k : ℕ} (d : DesubStep σ w k) : d.r = k - blockLen σ w d.j := by
  have := d.offset; omega

/-- One-level abelianised recursion: the prefix vector at `k` is the integer
incidence matrix applied to the prefix vector at the block index `j`, plus the
Parikh vector of a proper prefix of `σ (w j)`. -/
theorem DesubStep.prefixVector_eq [DecidableEq A] [Fintype A]
    {σ : Substitution A} {w : ℕ → A} {k : ℕ} (d : DesubStep σ w k) :
    prefixVector w k
      = ((incidenceMatrix σ).map (fun n : ℕ => (n : ℤ))).mulVec (prefixVector w d.j)
        + fun a => (parikh ((σ (w d.j)).take d.r) a : ℤ) := by
  funext a
  have hp : streamPrefix w k
      = substituteWord σ (streamPrefix w d.j) ++ (σ (w d.j)).take d.r := d.prefix_eq
  have hstep := prefixVector_substituteWord σ (streamPrefix w d.j)
  have hstepa := congrFun hstep a
  simp only [prefixVector, hp, parikh_append, Nat.cast_add, Pi.add_apply]
  rw [show (parikh (substituteWord σ (streamPrefix w d.j)) a : ℤ)
        = ((incidenceMatrix σ).map (fun n : ℕ => (n : ℤ))).mulVec
            (fun b => (parikh (streamPrefix w d.j) b : ℤ)) a from hstepa]
  rfl

end Foundations.Substitutions.Dynamics
