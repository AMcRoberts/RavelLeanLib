import Foundations.Substitutions.Dynamics.TrapReadable
import Foundations.Substitutions.Dynamics.WordSystemBoundary

/-!
# The trap substitution and its boundary register

The children of an overlap `o = (x, y, u)` are the overlapping subtile pairs of `σ(x)` (at `0`)
and `σ(y)` (at `β u`).  Listed left to right they form a word: the *trap substitution* `τ`.  It
is produced by a sweep: from the current pair `(j, k)`, step past whichever subtile ends first
(both, if they end together).

* `sweep_chain`: consecutive pieces are adjacent (`Adj`): they share a cut, of first-sheet type,
  second-sheet type, or common.
* `adj_step`: adjacency passes from `o₁, o₂` to the last piece of `τ o₁` and the first of `τ o₂`.
* `rightDesc o₁ = leftDesc o₂` for adjacent pieces (the cut described from both sides), while an
  overlap's two ends have different descriptions unless it is coincident.

`trap_boundary_register`: every child-closed set of non-coincident overlaps carries a nonzero
boundary vector of its trap substitution in the eigenvalue-`0` / root-of-unity part of the trap
transfer matrix.  The boundary register of a trap is a nilpotent–cyclotomic mode of `τ`.
-/

open Classical

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

section Sweep

variable (β : ℝ) (ℓ : Fin n → ℝ)

/-- The child of the subtile pair `(j, k)`. -/
noncomputable def pairChild (o : Overlap n) (j k : ℕ) : Overlap n :=
  ((σ.img o.1).getD j o.1, (σ.img o.2.1).getD k o.2.1,
    β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j)

noncomputable def endX (o : Overlap n) (j : ℕ) : ℝ := pos ℓ (σ.img o.1) (j + 1)

noncomputable def endY (o : Overlap n) (k : ℕ) : ℝ := β * o.2.2 + pos ℓ (σ.img o.2.1) (k + 1)

noncomputable def nxt (o : Overlap n) (j k : ℕ) : ℕ × ℕ :=
  if σ.endX ℓ o j < σ.endY β ℓ o k then (j + 1, k)
  else if σ.endY β ℓ o k < σ.endX ℓ o j then (j, k + 1) else (j + 1, k + 1)

def InRange (o : Overlap n) (p : ℕ × ℕ) : Prop :=
  p.1 < (σ.img o.1).length ∧ p.2 < (σ.img o.2.1).length

/-- The left-to-right sweep of overlapping subtile pairs. -/
noncomputable def sweep (o : Overlap n) : ℕ → ℕ → ℕ → List (Overlap n)
  | 0, _, _ => []
  | f + 1, j, k =>
    if σ.InRange o (j, k) then
      σ.pairChild β ℓ o j k :: sweep o f (σ.nxt β ℓ o j k).1 (σ.nxt β ℓ o j k).2
    else []

/-- Sweep invariant: the pair is in range and its subtiles overlap. -/
def SInv (o : Overlap n) (j k : ℕ) : Prop :=
  σ.InRange o (j, k) ∧ pos ℓ (σ.img o.1) j < σ.endY β ℓ o k ∧
    β * o.2.2 + pos ℓ (σ.img o.2.1) k < σ.endX ℓ o j

/-- Adjacency of two overlaps across one cut. -/
def Adj (o₁ o₂ : Overlap n) : Prop :=
  IsOverlap ℓ o₁ ∧
    ((o₂.2.1 = o₁.2.1 ∧ o₂.2.2 = o₁.2.2 - ℓ o₁.1 ∧ ℓ o₁.1 < o₁.2.2 + ℓ o₁.2.1) ∨
     (o₂.1 = o₁.1 ∧ o₂.2.2 = o₁.2.2 + ℓ o₁.2.1 ∧ o₁.2.2 + ℓ o₁.2.1 < ℓ o₁.1) ∨
     (ℓ o₁.1 = o₁.2.2 + ℓ o₁.2.1 ∧ o₂.2.2 = 0))

variable {σ β ℓ}

theorem pairChild_fst {o : Overlap n} {j k : ℕ} (hj : j < (σ.img o.1).length) :
    (σ.pairChild β ℓ o j k).1 = (σ.img o.1)[j] := by
  simp [pairChild, List.getElem?_eq_getElem hj]

theorem pairChild_snd {o : Overlap n} {j k : ℕ} (hk : k < (σ.img o.2.1).length) :
    (σ.pairChild β ℓ o j k).2.1 = (σ.img o.2.1)[k] := by
  simp [pairChild, List.getElem?_eq_getElem hk]

theorem pairChild_off (o : Overlap n) (j k : ℕ) :
    (σ.pairChild β ℓ o j k).2.2 =
      β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j := rfl

theorem endX_eq {o : Overlap n} {j : ℕ} (hj : j < (σ.img o.1).length) :
    σ.endX ℓ o j = pos ℓ (σ.img o.1) j + ℓ (σ.img o.1)[j] := pos_succ ℓ _ j hj

theorem endY_eq {o : Overlap n} {k : ℕ} (hk : k < (σ.img o.2.1).length) :
    σ.endY β ℓ o k = β * o.2.2 + pos ℓ (σ.img o.2.1) k + ℓ (σ.img o.2.1)[k] := by
  unfold endY; rw [pos_succ ℓ _ k hk]; ring

theorem pairChild_isOverlap {o : Overlap n} {j k : ℕ} (h : σ.SInv β ℓ o j k) :
    IsOverlap ℓ (σ.pairChild β ℓ o j k) := by
  obtain ⟨⟨hj, hk⟩, h1, h2⟩ := h
  rw [endX_eq hj] at h2
  rw [endY_eq hk] at h1
  refine ⟨?_, ?_⟩
  · rw [pairChild_off, pairChild_fst hj]; linarith
  · rw [pairChild_off, pairChild_snd hk]; linarith

theorem sweep_out {o : Overlap n} {j k : ℕ} (h : ¬ σ.InRange o (j, k)) (f : ℕ) :
    σ.sweep β ℓ o f j k = [] := by
  cases f with
  | zero => rfl
  | succ f => simp [sweep, h]

theorem sweep_cons {o : Overlap n} {j k : ℕ} (h : σ.InRange o (j, k)) (f : ℕ) :
    σ.sweep β ℓ o (f + 1) j k =
      σ.pairChild β ℓ o j k :: σ.sweep β ℓ o f (σ.nxt β ℓ o j k).1 (σ.nxt β ℓ o j k).2 := by
  simp [sweep, h]

theorem sweep_out' {o : Overlap n} {p : ℕ × ℕ} (h : ¬ σ.InRange o p) (f : ℕ) :
    σ.sweep β ℓ o f p.1 p.2 = [] := by
  obtain ⟨a, b⟩ := p; exact sweep_out h f

theorem sweep_cons' {o : Overlap n} {p : ℕ × ℕ} (h : σ.InRange o p) (f : ℕ) :
    σ.sweep β ℓ o (f + 1) p.1 p.2 =
      σ.pairChild β ℓ o p.1 p.2 :: σ.sweep β ℓ o f (σ.nxt β ℓ o p.1 p.2).1 (σ.nxt β ℓ o p.1 p.2).2 := by
  obtain ⟨a, b⟩ := p; exact sweep_cons h f

variable (hpos : ∀ a, 0 < ℓ a)
include hpos

theorem sInv_nxt {o : Overlap n} {j k : ℕ} (h : σ.SInv β ℓ o j k)
    (hR : σ.InRange o (σ.nxt β ℓ o j k)) :
    σ.SInv β ℓ o (σ.nxt β ℓ o j k).1 (σ.nxt β ℓ o j k).2 := by
  obtain ⟨⟨hj, hk⟩, h1, h2⟩ := h
  refine ⟨hR, ?_⟩
  unfold nxt at hR ⊢
  split_ifs at hR ⊢ with c1 c2
  · obtain ⟨hj1, -⟩ := hR
    have hm := pos_strictMono ℓ hpos (σ.img o.1) (show j + 1 < j + 2 by omega) (by omega)
    refine ⟨c1, ?_⟩
    show _ < pos ℓ (σ.img o.1) (j + 1 + 1)
    unfold endX at h2; linarith
  · obtain ⟨-, hk1⟩ := hR
    have hm := pos_strictMono ℓ hpos (σ.img o.2.1) (show k + 1 < k + 2 by omega) (by omega)
    refine ⟨?_, ?_⟩
    · show _ < β * o.2.2 + pos ℓ (σ.img o.2.1) (k + 1 + 1)
      unfold endY at h1; linarith
    · unfold endY at c2; exact c2
  · obtain ⟨hj1, hk1⟩ := hR
    have heq : σ.endX ℓ o j = σ.endY β ℓ o k := by
      rcases lt_trichotomy (σ.endX ℓ o j) (σ.endY β ℓ o k) with h | h | h
      · exact absurd h c1
      · exact h
      · exact absurd h c2
    have hmX := pos_strictMono ℓ hpos (σ.img o.1) (show j + 1 < j + 2 by omega) (by omega)
    have hmY := pos_strictMono ℓ hpos (σ.img o.2.1) (show k + 1 < k + 2 by omega) (by omega)
    unfold endX endY at heq
    refine ⟨?_, ?_⟩
    · show _ < β * o.2.2 + pos ℓ (σ.img o.2.1) (k + 1 + 1)
      linarith
    · show _ < pos ℓ (σ.img o.1) (j + 1 + 1)
      linarith

theorem adj_nxt {o : Overlap n} {j k : ℕ} (h : σ.SInv β ℓ o j k)
    (hR : σ.InRange o (σ.nxt β ℓ o j k)) :
    Adj ℓ (σ.pairChild β ℓ o j k)
      (σ.pairChild β ℓ o (σ.nxt β ℓ o j k).1 (σ.nxt β ℓ o j k).2) := by
  have hov := pairChild_isOverlap h
  obtain ⟨⟨hj, hk⟩, -, -⟩ := h
  refine ⟨hov, ?_⟩
  have eX := endX_eq (ℓ := ℓ) (σ := σ) hj
  have eY := endY_eq (β := β) (ℓ := ℓ) (σ := σ) hk
  unfold nxt at hR ⊢
  split_ifs at hR ⊢ with c1 c2
  · left
    refine ⟨rfl, ?_, ?_⟩
    · simp only [pairChild_off, pairChild_fst hj]
      have := pos_succ ℓ (σ.img o.1) j hj
      linarith
    · rw [pairChild_fst hj, pairChild_snd hk, pairChild_off]; linarith
  · right; left
    refine ⟨rfl, ?_, ?_⟩
    · simp only [pairChild_off, pairChild_snd hk]
      have := pos_succ ℓ (σ.img o.2.1) k hk
      linarith
    · rw [pairChild_fst hj, pairChild_snd hk, pairChild_off]; linarith
  · right; right
    have heq : σ.endX ℓ o j = σ.endY β ℓ o k := by
      rcases lt_trichotomy (σ.endX ℓ o j) (σ.endY β ℓ o k) with h | h | h
      · exact absurd h c1
      · exact h
      · exact absurd h c2
    refine ⟨?_, ?_⟩
    · rw [pairChild_fst hj, pairChild_snd hk, pairChild_off]; linarith
    · simp only [pairChild_off]
      unfold endX endY at heq
      linarith

theorem sweep_mem {o : Overlap n} : ∀ (f j k : ℕ), σ.SInv β ℓ o j k → ∀ c ∈ σ.sweep β ℓ o f j k,
    ∃ j' k', σ.SInv β ℓ o j' k' ∧ c = σ.pairChild β ℓ o j' k'
  | 0, _, _, _, c, hc => by simp [sweep] at hc
  | f + 1, j, k, h, c, hc => by
    rw [sweep_cons h.1] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨j, k, h, rfl⟩
    · by_cases hR : σ.InRange o (σ.nxt β ℓ o j k)
      · exact sweep_mem f _ _ (sInv_nxt hpos h hR) c hc
      · rw [sweep_out' hR] at hc; simp at hc

theorem sweep_head {o : Overlap n} {j k : ℕ} (h : σ.SInv β ℓ o j k) (f : ℕ) :
    (σ.sweep β ℓ o (f + 1) j k).head? = some (σ.pairChild β ℓ o j k) := by
  rw [sweep_cons h.1]; rfl

theorem sweep_chain {o : Overlap n} : ∀ (f j k : ℕ), σ.SInv β ℓ o j k →
    Foundations.Substitutions.Dynamics.WordSystemBoundary.WordSystem.ChainAdj (Adj ℓ) (σ.sweep β ℓ o f j k)
  | 0, _, _, _ => trivial
  | f + 1, j, k, h => by
    rw [sweep_cons h.1]
    by_cases hR : σ.InRange o (σ.nxt β ℓ o j k)
    · cases f with
      | zero => simp [sweep, Foundations.Substitutions.Dynamics.WordSystemBoundary.WordSystem.ChainAdj]
      | succ f =>
        rw [sweep_cons' hR]
        refine ⟨adj_nxt hpos h hR, ?_⟩
        rw [← sweep_cons' hR]
        exact sweep_chain (f + 1) _ _ (sInv_nxt hpos h hR)
    · rw [sweep_out' hR]; trivial

theorem sweep_last {o : Overlap n} : ∀ (f j k : ℕ), σ.SInv β ℓ o j k →
    ((σ.img o.1).length - j) + ((σ.img o.2.1).length - k) ≤ f →
    ∃ j' k', σ.SInv β ℓ o j' k' ∧ ¬ σ.InRange o (σ.nxt β ℓ o j' k') ∧
      (σ.sweep β ℓ o f j k).getLast? = some (σ.pairChild β ℓ o j' k')
  | 0, j, k, h, hf => by
    obtain ⟨⟨hj, hk⟩, -⟩ := h; omega
  | f + 1, j, k, h, hf => by
    rw [sweep_cons h.1]
    by_cases hR : σ.InRange o (σ.nxt β ℓ o j k)
    · have hI := sInv_nxt hpos h hR
      have hf' : ((σ.img o.1).length - (σ.nxt β ℓ o j k).1) +
          ((σ.img o.2.1).length - (σ.nxt β ℓ o j k).2) ≤ f := by
        obtain ⟨⟨hj, hk⟩, -⟩ := h
        unfold nxt at hR ⊢
        split_ifs at hR ⊢ <;> simp only at hR ⊢ <;> omega
      obtain ⟨j', k', hI', hT, hL⟩ := sweep_last f _ _ hI hf'
      refine ⟨j', k', hI', hT, ?_⟩
      cases hs : σ.sweep β ℓ o f (σ.nxt β ℓ o j k).1 (σ.nxt β ℓ o j k).2 with
      | nil => rw [hs] at hL; simp at hL
      | cons a l => rw [hs] at hL; rw [List.getLast?_cons_cons]; exact hL
    · refine ⟨j, k, h, hR, ?_⟩
      rw [sweep_out' hR]; rfl

end Sweep

section Start

variable {σ} {β : ℝ} {ℓ : Fin n → ℝ}

/-! ## Start of the sweep -/

/-- The subtile of `w` containing `t` (from the right). -/
noncomputable def idx (ℓ : Fin n → ℝ) (w : List (Fin n)) (t : ℝ) : ℕ :=
  if h : ∃ j, pos ℓ w j ≤ t ∧ t < pos ℓ w (j + 1) then Nat.find h else 0

theorem idx_spec (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n)) {t : ℝ} (h0 : 0 ≤ t)
    (ht : t < len ℓ w) :
    pos ℓ w (idx ℓ w t) ≤ t ∧ t < pos ℓ w (idx ℓ w t + 1) ∧ idx ℓ w t < w.length := by
  have hex : ∃ j, pos ℓ w j ≤ t ∧ t < pos ℓ w (j + 1) := by
    obtain ⟨k, -, -, h1, h2⟩ := exists_tile_of_mem ℓ hpos w (k₁ := 0) (k₂ := w.length)
      (t := t) (by rw [pos_zero]; exact h0) (by rw [pos_length]; exact ht)
    exact ⟨k, h1, h2⟩
  have hs : pos ℓ w (idx ℓ w t) ≤ t ∧ t < pos ℓ w (idx ℓ w t + 1) := by
    unfold idx; rw [dif_pos hex]; exact Nat.find_spec hex
  refine ⟨hs.1, hs.2, ?_⟩
  by_contra hlt
  have := pos_mono ℓ hpos w (show w.length ≤ idx ℓ w t by omega)
  rw [pos_length] at this
  linarith [hs.1]

theorem idx_unique (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n)) {t : ℝ} (h0 : 0 ≤ t)
    (ht : t < len ℓ w) {j : ℕ} (h1 : pos ℓ w j ≤ t) (h2 : t < pos ℓ w (j + 1)) :
    idx ℓ w t = j := by
  obtain ⟨a1, a2, -⟩ := idx_spec hpos w h0 ht
  rcases lt_trichotomy (idx ℓ w t) j with h | h | h
  · have := pos_mono ℓ hpos w (show idx ℓ w t + 1 ≤ j by omega); linarith
  · exact h
  · have := pos_mono ℓ hpos w (show j + 1 ≤ idx ℓ w t by omega); linarith

variable (σ β ℓ) in
noncomputable def startJ (o : Overlap n) : ℕ :=
  if 0 ≤ β * o.2.2 then idx ℓ (σ.img o.1) (β * o.2.2) else 0

variable (σ β ℓ) in
noncomputable def startK (o : Overlap n) : ℕ :=
  if 0 ≤ β * o.2.2 then 0 else idx ℓ (σ.img o.2.1) (-(β * o.2.2))

variable (σ β ℓ) in
/-- **The trap substitution**: the children of `o`, left to right. -/
noncomputable def trapSub (o : Overlap n) : List (Overlap n) :=
  σ.sweep β ℓ o ((σ.img o.1).length + (σ.img o.2.1).length) (σ.startJ β ℓ o) (σ.startK β ℓ o)

theorem len_img_pos (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) (a : Fin n) :
    0 < (σ.img a).length := by
  by_contra h0
  have hz : (σ.img a).length = 0 := by omega
  rw [List.length_eq_zero_iff] at hz
  have h := σ.len_img hℓ a
  rw [hz] at h
  simp [len] at h
  rcases h with h | h
  · linarith
  · linarith [hℓ.1 a]

theorem start_inv (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o : Overlap n} (hov : IsOverlap ℓ o) :
    σ.SInv β ℓ o (σ.startJ β ℓ o) (σ.startK β ℓ o) := by
  have hpos := hℓ.1
  have hX := σ.len_img hℓ o.1
  have hY := σ.len_img hℓ o.2.1
  have hX0 := len_img_pos hℓ hβ o.1
  have hY0 := len_img_pos hℓ hβ o.2.1
  obtain ⟨hu1, hu2⟩ := hov
  have b1 : β * o.2.2 < β * ℓ o.1 := mul_lt_mul_of_pos_left hu1 hβ
  have b2 : β * (-ℓ o.2.1) < β * o.2.2 := mul_lt_mul_of_pos_left hu2 hβ
  unfold startJ startK
  by_cases h0 : 0 ≤ β * o.2.2
  · rw [if_pos h0, if_pos h0]
    obtain ⟨s1, s2, s3⟩ := idx_spec hpos (σ.img o.1) h0 (by rw [hX]; exact b1)
    have e1 := pos_succ ℓ (σ.img o.2.1) 0 hY0
    rw [pos_zero] at e1
    have := hpos (σ.img o.2.1)[0]
    refine ⟨⟨s3, hY0⟩, ?_, ?_⟩
    · unfold endY; rw [e1]; linarith
    · unfold endX; rw [pos_zero]; linarith
  · rw [if_neg h0, if_neg h0]
    push Not at h0
    obtain ⟨s1, s2, s3⟩ := idx_spec hpos (σ.img o.2.1) (t := -(β * o.2.2)) (by linarith)
      (by rw [hY]; linarith)
    have e1 := pos_succ ℓ (σ.img o.1) 0 hX0
    rw [pos_zero] at e1
    have := hpos (σ.img o.1)[0]
    refine ⟨⟨hX0, s3⟩, ?_, ?_⟩
    · unfold endY; rw [pos_zero]; linarith
    · unfold endX; rw [e1]; linarith

theorem trapSub_head (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o : Overlap n} (hov : IsOverlap ℓ o) :
    (σ.trapSub β ℓ o).head? = some (σ.pairChild β ℓ o (σ.startJ β ℓ o) (σ.startK β ℓ o)) := by
  have hX0 := len_img_pos hℓ hβ o.1
  unfold trapSub
  obtain ⟨f, hf⟩ : ∃ f, (σ.img o.1).length + (σ.img o.2.1).length = f + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hf]
  exact sweep_head hℓ.1 (start_inv hℓ hβ hov) f

theorem trapSub_last (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o : Overlap n} (hov : IsOverlap ℓ o) :
    ∃ j' k', σ.SInv β ℓ o j' k' ∧ ¬ σ.InRange o (σ.nxt β ℓ o j' k') ∧
      (σ.trapSub β ℓ o).getLast? = some (σ.pairChild β ℓ o j' k') :=
  sweep_last hℓ.1 _ _ _ (start_inv hℓ hβ hov) (by omega)

theorem trapSub_mem (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o : Overlap n} (hov : IsOverlap ℓ o)
    {c : Overlap n} (hc : c ∈ σ.trapSub β ℓ o) : σ.IsChild β ℓ o c := by
  obtain ⟨j, k, hI, rfl⟩ := sweep_mem hℓ.1 _ _ _ (start_inv hℓ hβ hov) c hc
  have hov' := pairChild_isOverlap hI
  obtain ⟨⟨hj, hk⟩, -⟩ := hI
  refine ⟨j, k, hj, hk, ?_, hov'⟩
  ext <;> simp [pairChild, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk]

theorem trapSub_chain (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o : Overlap n}
    (hov : IsOverlap ℓ o) :
    Foundations.Substitutions.Dynamics.WordSystemBoundary.WordSystem.ChainAdj (Adj ℓ)
      (σ.trapSub β ℓ o) :=
  sweep_chain hℓ.1 _ _ _ (start_inv hℓ hβ hov)

/-! ## Adjacency passes to the last and first children -/

theorem adj_right_isOverlap {o₁ o₂ : Overlap n} (h : Adj ℓ o₁ o₂) (hpos : ∀ a, 0 < ℓ a) :
    IsOverlap ℓ o₂ := by
  obtain ⟨⟨h1, h2⟩, hT | hS | hC⟩ := h
  · obtain ⟨hy, hu, hc⟩ := hT
    refine ⟨?_, ?_⟩
    · rw [hu]; linarith [hpos o₂.1, hpos o₁.1]
    · rw [hu, hy]; linarith
  · obtain ⟨hx, hu, hc⟩ := hS
    refine ⟨?_, ?_⟩
    · rw [hu, hx]; linarith
    · rw [hu]; linarith [hpos o₂.2.1, hpos o₁.2.1]
  · obtain ⟨-, hu⟩ := hC
    refine ⟨?_, ?_⟩ <;> rw [hu] <;> linarith [hpos o₂.1, hpos o₂.2.1]

set_option maxHeartbeats 1000000 in
theorem adj_step (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o₁ o₂ : Overlap n} (h : Adj ℓ o₁ o₂) :
    ∃ c₁ c₂, (σ.trapSub β ℓ o₁).getLast? = some c₁ ∧ (σ.trapSub β ℓ o₂).head? = some c₂ ∧
      Adj ℓ c₁ c₂ := by
  have hpos := hℓ.1
  have hov₁ := h.1
  have hov₂ := adj_right_isOverlap h hpos
  obtain ⟨j', k', hI, hT, hL⟩ := trapSub_last hℓ hβ hov₁
  refine ⟨_, _, hL, trapSub_head hℓ hβ hov₂, ?_⟩
  have hX1 := σ.len_img hℓ o₁.1
  have hY1 := σ.len_img hℓ o₁.2.1
  have hov := pairChild_isOverlap hI
  obtain ⟨⟨hj, hk⟩, i1, i2⟩ := hI
  have eX := endX_eq (σ := σ) (ℓ := ℓ) hj
  have eY := endY_eq (σ := σ) (β := β) (ℓ := ℓ) hk
  have pXle := pos_le_len ℓ hpos (σ.img o₁.1) (j' + 1)
  have pYle := pos_le_len ℓ hpos (σ.img o₁.2.1) (k' + 1)
  obtain ⟨⟨u1, u2⟩, hcase⟩ := h
  have bu1 : β * o₁.2.2 < β * ℓ o₁.1 := mul_lt_mul_of_pos_left u1 hβ
  have bu2 : β * (-ℓ o₁.2.1) < β * o₁.2.2 := mul_lt_mul_of_pos_left u2 hβ
  -- terminal facts
  have term : (σ.endX ℓ o₁ j' < σ.endY β ℓ o₁ k' → j' + 1 = (σ.img o₁.1).length) ∧
      (σ.endY β ℓ o₁ k' < σ.endX ℓ o₁ j' → k' + 1 = (σ.img o₁.2.1).length) ∧
      (σ.endX ℓ o₁ j' = σ.endY β ℓ o₁ k' →
        j' + 1 = (σ.img o₁.1).length ∨ k' + 1 = (σ.img o₁.2.1).length) := by
    unfold nxt InRange at hT
    refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
    · rw [if_pos c] at hT; simp only at hT; omega
    · rw [if_neg (not_lt.2 c.le), if_pos c] at hT; simp only at hT; omega
    · rw [if_neg (by rw [c]; exact lt_irrefl _), if_neg (by rw [c]; exact lt_irrefl _)] at hT
      simp only at hT; omega
  have lenEnd : ∀ m, m = (σ.img o₁.1).length → pos ℓ (σ.img o₁.1) m = β * ℓ o₁.1 := by
    intro m hm; rw [hm, pos_length, hX1]
  have lenEndY : ∀ m, m = (σ.img o₁.2.1).length → pos ℓ (σ.img o₁.2.1) m = β * ℓ o₁.2.1 := by
    intro m hm; rw [hm, pos_length, hY1]
  simp only [endX, endY] at term eX eY i1 i2
  refine ⟨hov, ?_⟩
  rcases hcase with ⟨hy, hu, hc⟩ | ⟨hx, hu, hc⟩ | ⟨hc, hu⟩
  · -- first-sheet cut: x₁ ends strictly inside y
    have bc : β * ℓ o₁.1 < β * o₁.2.2 + β * ℓ o₁.2.1 := by
      have := mul_lt_mul_of_pos_left hc hβ; linarith [mul_add β o₁.2.2 (ℓ o₁.2.1)]
    have hb : β * o₂.2.2 = β * o₁.2.2 - β * ℓ o₁.1 := by rw [hu]; ring
    have hle : pos ℓ (σ.img o₁.1) (j' + 1) ≤ β * o₁.2.2 + pos ℓ (σ.img o₁.2.1) (k' + 1) := by
      by_contra hlt; push Not at hlt
      have := lenEndY _ (term.2.1 hlt); linarith
    have hj1 : j' + 1 = (σ.img o₁.1).length := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact term.1 hlt
      · rcases term.2.2 heq with h1 | h1
        · exact h1
        · have := lenEndY _ h1; linarith
    have hE := lenEnd _ hj1
    have hY2 : σ.img o₂.2.1 = σ.img o₁.2.1 := by rw [hy]
    have hneg : ¬ 0 ≤ β * o₂.2.2 := by
      push Not; linarith
    have hP0 : 0 ≤ -(β * o₂.2.2) := by linarith [not_le.1 hneg]
    have hPlt : -(β * o₂.2.2) < len ℓ (σ.img o₂.2.1) := by
      rw [σ.len_img hℓ, hy]; linarith
    unfold startJ startK
    rw [if_neg hneg, if_neg hneg]
    rcases lt_or_eq_of_le hle with hlt | heq
    · -- interior: the same y-subtile continues
      have hk0 : idx ℓ (σ.img o₂.2.1) (-(β * o₂.2.2)) = k' := by
        rw [hY2] at hPlt ⊢
        refine idx_unique hpos _ hP0 hPlt ?_ ?_ <;> linarith
      rw [hk0]
      left
      refine ⟨?_, ?_, ?_⟩
      · rw [pairChild_snd hk, pairChild_snd (by rw [hY2]; exact hk)]
        simp [hY2]
      · rw [pairChild_off, pairChild_off, pos_zero, pairChild_fst hj, hY2, hb]
        have := pos_succ ℓ (σ.img o₁.1) j' hj
        linarith
      · rw [pairChild_fst hj, pairChild_snd hk, pairChild_off]; linarith
    · -- boundary: the cut is common
      have hk1 : k' + 1 < (σ.img o₁.2.1).length := by
        by_contra hge
        have := pos_mono ℓ hpos (σ.img o₁.2.1) (show (σ.img o₁.2.1).length ≤ k' + 1 by omega)
        rw [pos_length, hY1] at this; linarith
      have hk0 : idx ℓ (σ.img o₂.2.1) (-(β * o₂.2.2)) = k' + 1 := by
        rw [hY2] at hPlt ⊢
        have hm := pos_strictMono ℓ hpos (σ.img o₁.2.1) (show k' + 1 < k' + 2 by omega)
          (by omega)
        refine idx_unique hpos _ hP0 hPlt ?_ ?_ <;> linarith
      rw [hk0]
      right; right
      refine ⟨?_, ?_⟩
      · rw [pairChild_fst hj, pairChild_snd hk, pairChild_off]; linarith
      · rw [pairChild_off, pos_zero, hY2, hb]; linarith
  · -- second-sheet cut: y₁ ends strictly inside x
    have bc : β * o₁.2.2 + β * ℓ o₁.2.1 < β * ℓ o₁.1 := by
      have := mul_lt_mul_of_pos_left hc hβ; linarith [mul_add β o₁.2.2 (ℓ o₁.2.1)]
    have hb : β * o₂.2.2 = β * o₁.2.2 + β * ℓ o₁.2.1 := by rw [hu]; ring
    have hle : β * o₁.2.2 + pos ℓ (σ.img o₁.2.1) (k' + 1) ≤ pos ℓ (σ.img o₁.1) (j' + 1) := by
      by_contra hlt; push Not at hlt
      have := lenEnd _ (term.1 hlt); linarith
    have hk1 : k' + 1 = (σ.img o₁.2.1).length := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact term.2.1 hlt
      · rcases term.2.2 heq.symm with h1 | h1
        · have := lenEnd _ h1; linarith
        · exact h1
    have hE := lenEndY _ hk1
    have hX2 : σ.img o₂.1 = σ.img o₁.1 := by rw [hx]
    have hnn : 0 ≤ β * o₂.2.2 := by linarith
    have hQlt : β * o₂.2.2 < len ℓ (σ.img o₂.1) := by
      rw [σ.len_img hℓ, hx]; linarith
    unfold startJ startK
    rw [if_pos hnn, if_pos hnn]
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hj0 : idx ℓ (σ.img o₂.1) (β * o₂.2.2) = j' := by
        rw [hX2] at hQlt ⊢
        refine idx_unique hpos _ hnn hQlt ?_ ?_ <;> linarith
      rw [hj0]
      right; left
      refine ⟨?_, ?_, ?_⟩
      · rw [pairChild_fst hj, pairChild_fst (by rw [hX2]; exact hj)]
        simp [hX2]
      · rw [pairChild_off, pairChild_off, pos_zero, pairChild_snd hk, hX2, hb]
        have := pos_succ ℓ (σ.img o₁.2.1) k' hk
        linarith
      · rw [pairChild_fst hj, pairChild_snd hk, pairChild_off]; linarith
    · have hj1 : j' + 1 < (σ.img o₁.1).length := by
        by_contra hge
        have := pos_mono ℓ hpos (σ.img o₁.1) (show (σ.img o₁.1).length ≤ j' + 1 by omega)
        rw [pos_length, hX1] at this; linarith
      have hj0 : idx ℓ (σ.img o₂.1) (β * o₂.2.2) = j' + 1 := by
        rw [hX2] at hQlt ⊢
        have hm := pos_strictMono ℓ hpos (σ.img o₁.1) (show j' + 1 < j' + 2 by omega)
          (by omega)
        refine idx_unique hpos _ hnn hQlt ?_ ?_ <;> linarith
      rw [hj0]
      right; right
      refine ⟨?_, ?_⟩
      · rw [pairChild_fst hj, pairChild_snd hk, pairChild_off]; linarith
      · rw [pairChild_off, pos_zero, hX2, hb]; linarith
  · -- common cut
    have hbc : β * ℓ o₁.1 = β * o₁.2.2 + β * ℓ o₁.2.1 := by rw [hc]; ring
    have hEq : pos ℓ (σ.img o₁.1) (j' + 1) = β * o₁.2.2 + pos ℓ (σ.img o₁.2.1) (k' + 1) := by
      rcases lt_trichotomy (pos ℓ (σ.img o₁.1) (j' + 1))
          (β * o₁.2.2 + pos ℓ (σ.img o₁.2.1) (k' + 1)) with hlt | heq | hgt
      · have := lenEnd _ (term.1 hlt); linarith
      · exact heq
      · have := lenEndY _ (term.2.1 hgt); linarith
    have hnn : 0 ≤ β * o₂.2.2 := by rw [hu]; simp
    have hX0 := len_img_pos hℓ hβ o₂.1
    have hj0 : idx ℓ (σ.img o₂.1) (β * o₂.2.2) = 0 := by
      have e1 := pos_succ ℓ (σ.img o₂.1) 0 hX0
      rw [pos_zero] at e1
      refine idx_unique hpos _ hnn ?_ ?_ ?_
      · rw [σ.len_img hℓ, hu]; simp only [mul_zero]; exact mul_pos hβ (hpos o₂.1)
      · rw [pos_zero, hu]; simp
      · rw [e1, hu]; simp [hpos]
    unfold startJ startK
    rw [if_pos hnn, if_pos hnn, hj0]
    right; right
    refine ⟨?_, ?_⟩
    · rw [pairChild_fst hj, pairChild_snd hk, pairChild_off]; linarith
    · rw [pairChild_off, pos_zero, pos_zero, hu]; simp

/-! ## Cut descriptions -/

/-- How a cut point looks: a first-sheet cut inside a second-sheet tile `y` at an offset, a
second-sheet cut inside a first-sheet tile `x` at an offset, or a common cut. -/
inductive CutDesc (n : ℕ)
  | tcut (y : Fin n) (a : ℝ)
  | scut (x : Fin n) (a : ℝ)
  | common

noncomputable def leftDesc (o : Overlap n) : CutDesc n :=
  if 0 < o.2.2 then .scut o.1 o.2.2 else if o.2.2 < 0 then .tcut o.2.1 (-o.2.2) else .common

variable (ℓ) in
noncomputable def rightDesc (o : Overlap n) : CutDesc n :=
  if ℓ o.1 < o.2.2 + ℓ o.2.1 then .tcut o.2.1 (ℓ o.1 - o.2.2)
  else if o.2.2 + ℓ o.2.1 < ℓ o.1 then .scut o.1 (o.2.2 + ℓ o.2.1) else .common

theorem adj_desc {o₁ o₂ : Overlap n} (h : Adj ℓ o₁ o₂) : rightDesc ℓ o₁ = leftDesc o₂ := by
  obtain ⟨⟨u1, u2⟩, hT | hS | hC⟩ := h
  · obtain ⟨hy, hu, hc⟩ := hT
    unfold rightDesc leftDesc
    rw [if_pos hc, if_neg (by rw [hu]; linarith), if_pos (by rw [hu]; linarith), hy, hu]
    congr 1; ring
  · obtain ⟨hx, hu, hc⟩ := hS
    unfold rightDesc leftDesc
    rw [if_neg (by linarith), if_pos hc, if_pos (by rw [hu]; linarith), hx, hu]
  · obtain ⟨hc, hu⟩ := hC
    unfold rightDesc leftDesc
    rw [if_neg (by linarith), if_neg (by linarith), hu]
    simp

theorem desc_ne (hpos : ∀ a, 0 < ℓ a) (hinj : Function.Injective ℓ) {o : Overlap n}
    (hnc : ¬ coincident o) : leftDesc o ≠ rightDesc ℓ o := by
  unfold leftDesc rightDesc
  have hx := hpos o.1
  have hy := hpos o.2.1
  split_ifs <;> intro h <;>
    simp only [CutDesc.tcut.injEq, CutDesc.scut.injEq, reduceCtorEq] at h
  all_goals first
    | (obtain ⟨-, h2⟩ := h; linarith)
    | exact hnc ⟨hinj (by linarith), by linarith⟩

/-! ## The trap word system and its boundary register -/

open Foundations.Substitutions.Dynamics.WordSystemBoundary

theorem chainAdj_val {α : Type*} {P : α → Prop} (R : α → α → Prop) :
    ∀ l : List {a // P a}, WordSystem.ChainAdj R (l.map Subtype.val) →
      WordSystem.ChainAdj (fun a b => R a.1 b.1) l
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: l, h => ⟨h.1, chainAdj_val R (y :: l) h.2⟩

/-! ## Length conservation: the trap carries the Perron mode -/

section Length

variable (σ) (β) (ℓ) in
/-- Overlap length of an overlap. -/
noncomputable def ovLen (o : Overlap n) : ℝ := min (ℓ o.1) (o.2.2 + ℓ o.2.1) - max 0 o.2.2

variable (σ) (β) (ℓ) in
noncomputable def leftP (o : Overlap n) (j k : ℕ) : ℝ :=
  max (pos ℓ (σ.img o.1) j) (β * o.2.2 + pos ℓ (σ.img o.2.1) k)

variable (σ) (β) (ℓ) in
noncomputable def rightP (o : Overlap n) (j k : ℕ) : ℝ := min (σ.endX ℓ o j) (σ.endY β ℓ o k)

theorem ovLen_pairChild {o : Overlap n} {j k : ℕ} (hj : j < (σ.img o.1).length)
    (hk : k < (σ.img o.2.1).length) :
    ovLen ℓ (σ.pairChild β ℓ o j k) = σ.rightP β ℓ o j k - σ.leftP β ℓ o j k := by
  unfold ovLen rightP leftP
  rw [endX_eq hj, endY_eq hk, pairChild_fst hj, pairChild_snd hk, pairChild_off]
  have h1 : min (ℓ (σ.img o.1)[j])
      (β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j + ℓ (σ.img o.2.1)[k]) =
      min (pos ℓ (σ.img o.1) j + ℓ (σ.img o.1)[j])
        (β * o.2.2 + pos ℓ (σ.img o.2.1) k + ℓ (σ.img o.2.1)[k]) - pos ℓ (σ.img o.1) j := by
    rw [← min_sub_sub_right]; congr 1 <;> ring
  have h2 : max 0 (β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j) =
      max (pos ℓ (σ.img o.1) j) (β * o.2.2 + pos ℓ (σ.img o.2.1) k) - pos ℓ (σ.img o.1) j := by
    rw [← max_sub_sub_right]; congr 1 <;> ring
  rw [h1, h2]; ring

theorem rightP_eq_leftP_nxt {o : Overlap n} {j k : ℕ} (h : σ.SInv β ℓ o j k) :
    σ.rightP β ℓ o j k = σ.leftP β ℓ o (σ.nxt β ℓ o j k).1 (σ.nxt β ℓ o j k).2 := by
  obtain ⟨-, i1, i2⟩ := h
  unfold rightP leftP nxt
  split_ifs with c1 c2
  · simp only
    rw [min_eq_left c1.le]
    show σ.endX ℓ o j = max (pos ℓ (σ.img o.1) (j + 1)) _
    unfold endX at i2 ⊢; rw [max_eq_left i2.le]
  · simp only
    rw [min_eq_right c2.le]
    show σ.endY β ℓ o k = max _ (β * o.2.2 + pos ℓ (σ.img o.2.1) (k + 1))
    unfold endY at i1 ⊢; rw [max_eq_right i1.le]
  · have heq : σ.endX ℓ o j = σ.endY β ℓ o k := by
      rcases lt_trichotomy (σ.endX ℓ o j) (σ.endY β ℓ o k) with h | h | h
      · exact absurd h c1
      · exact h
      · exact absurd h c2
    simp only
    rw [heq, min_self]
    simp only [endX, endY] at heq ⊢
    rw [heq, max_self]

theorem rightP_terminal (hpos : ∀ a, 0 < ℓ a) {o : Overlap n} {j k : ℕ} (h : σ.SInv β ℓ o j k)
    (hT : ¬ σ.InRange o (σ.nxt β ℓ o j k)) :
    σ.rightP β ℓ o j k = min (len ℓ (σ.img o.1)) (β * o.2.2 + len ℓ (σ.img o.2.1)) := by
  obtain ⟨⟨hj, hk⟩, -, -⟩ := h
  have pX := pos_mono ℓ hpos (σ.img o.1) (show k * 0 + (j + 1) ≤ (σ.img o.1).length by omega)
  have pY := pos_mono ℓ hpos (σ.img o.2.1) (show j * 0 + (k + 1) ≤ (σ.img o.2.1).length by omega)
  simp only [mul_zero, zero_add, pos_length] at pX pY
  unfold rightP
  unfold nxt InRange at hT
  split_ifs at hT with c1 c2
  · simp only at hT
    have : j + 1 = (σ.img o.1).length := by omega
    have e : σ.endX ℓ o j = len ℓ (σ.img o.1) := by unfold endX; rw [this, pos_length]
    have eY : σ.endY β ℓ o k ≤ β * o.2.2 + len ℓ (σ.img o.2.1) := by unfold endY; linarith
    rw [min_eq_left c1.le, e, min_eq_left (by linarith)]
  · simp only at hT
    have : k + 1 = (σ.img o.2.1).length := by omega
    have e : σ.endY β ℓ o k = β * o.2.2 + len ℓ (σ.img o.2.1) := by
      unfold endY; rw [this, pos_length]
    have eX : σ.endX ℓ o j ≤ len ℓ (σ.img o.1) := by unfold endX; linarith
    rw [min_eq_right c2.le, e, min_eq_right (by linarith)]
  · have heq : σ.endX ℓ o j = σ.endY β ℓ o k := by
      rcases lt_trichotomy (σ.endX ℓ o j) (σ.endY β ℓ o k) with h | h | h
      · exact absurd h c1
      · exact h
      · exact absurd h c2
    rw [heq, min_self]
    simp only at hT
    rcases (show j + 1 = (σ.img o.1).length ∨ k + 1 = (σ.img o.2.1).length by omega) with h1 | h1
    · have e : σ.endX ℓ o j = len ℓ (σ.img o.1) := by unfold endX; rw [h1, pos_length]
      have eY : σ.endY β ℓ o k ≤ β * o.2.2 + len ℓ (σ.img o.2.1) := by unfold endY; linarith
      rw [← heq, e, min_eq_left (by linarith)]
    · have e : σ.endY β ℓ o k = β * o.2.2 + len ℓ (σ.img o.2.1) := by
        unfold endY; rw [h1, pos_length]
      have eX : σ.endX ℓ o j ≤ len ℓ (σ.img o.1) := by unfold endX; linarith
      rw [e, min_eq_right (by linarith)]

theorem sweep_len_sum (hpos : ∀ a, 0 < ℓ a) {o : Overlap n} : ∀ (f j k : ℕ),
    σ.SInv β ℓ o j k → ((σ.img o.1).length - j) + ((σ.img o.2.1).length - k) ≤ f →
    ((σ.sweep β ℓ o f j k).map (ovLen ℓ)).sum =
      min (len ℓ (σ.img o.1)) (β * o.2.2 + len ℓ (σ.img o.2.1)) - σ.leftP β ℓ o j k
  | 0, j, k, h, hf => by obtain ⟨⟨hj, hk⟩, -⟩ := h; omega
  | f + 1, j, k, h, hf => by
    rw [sweep_cons h.1, List.map_cons, List.sum_cons, ovLen_pairChild h.1.1 h.1.2]
    by_cases hR : σ.InRange o (σ.nxt β ℓ o j k)
    · have hI := sInv_nxt hpos h hR
      have hf' : ((σ.img o.1).length - (σ.nxt β ℓ o j k).1) +
          ((σ.img o.2.1).length - (σ.nxt β ℓ o j k).2) ≤ f := by
        obtain ⟨⟨hj, hk⟩, -⟩ := h
        unfold nxt at hR ⊢
        split_ifs at hR ⊢ <;> simp only at hR ⊢ <;> omega
      rw [sweep_len_sum hpos f _ _ hI hf', ← rightP_eq_leftP_nxt h]
      ring
    · rw [sweep_out' hR, rightP_terminal hpos h hR]
      simp

theorem leftP_start (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o : Overlap n} (hov : IsOverlap ℓ o) :
    σ.leftP β ℓ o (σ.startJ β ℓ o) (σ.startK β ℓ o) = max 0 (β * o.2.2) := by
  have hpos := hℓ.1
  unfold leftP startJ startK
  by_cases h0 : 0 ≤ β * o.2.2
  · rw [if_pos h0, if_pos h0, pos_zero, add_zero, max_eq_right h0]
    have hlt : β * o.2.2 < len ℓ (σ.img o.1) := by
      rw [σ.len_img hℓ]; exact mul_lt_mul_of_pos_left hov.1 hβ
    obtain ⟨s1, -, -⟩ := idx_spec hpos (σ.img o.1) h0 hlt
    exact max_eq_right s1
  · rw [if_neg h0, if_neg h0, pos_zero]
    push Not at h0
    rw [max_eq_left h0.le]
    have hlt : -(β * o.2.2) < len ℓ (σ.img o.2.1) := by
      rw [σ.len_img hℓ]; have := mul_lt_mul_of_pos_left hov.2 hβ; linarith
    obtain ⟨s1, -, -⟩ := idx_spec hpos (σ.img o.2.1) (by linarith) hlt
    exact max_eq_left (by linarith)

/-- **Length conservation.**  The children of an overlap have total overlap length `β` times
its overlap length. -/
theorem trapSub_len (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o : Overlap n} (hov : IsOverlap ℓ o) :
    ((σ.trapSub β ℓ o).map (ovLen ℓ)).sum = β * ovLen ℓ o := by
  unfold trapSub
  rw [sweep_len_sum hℓ.1 _ _ _ (start_inv hℓ hβ hov) (by omega), leftP_start hℓ hβ hov,
    σ.len_img hℓ, σ.len_img hℓ]
  unfold ovLen
  rw [mul_sub, mul_min_of_nonneg _ _ hβ.le, mul_max_of_nonneg _ _ hβ.le, mul_zero, mul_add]

theorem ovLen_pos {o : Overlap n} (hpos : ∀ a, 0 < ℓ a) (hov : IsOverlap ℓ o) :
    0 < ovLen ℓ o := by
  unfold ovLen
  obtain ⟨h1, h2⟩ := hov
  have := hpos o.1
  have := hpos o.2.1
  rcases le_total 0 o.2.2 with h | h
  · rw [max_eq_right h]; apply sub_pos.2; apply lt_min h1; linarith
  · rw [max_eq_left h, sub_zero]; apply lt_min (hpos _); linarith

end Length

section TrapWord

open Matrix

variable (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) (T : Finset (Overlap n))
  (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
  (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
include hℓ hβ hTo hT

theorem trapSub_mem_T (s : T) : ∀ c ∈ σ.trapSub β ℓ s.1, c ∈ T := fun c hc =>
  hT s.1 s.2 c (trapSub_mem hℓ hβ (hTo s.1 s.2).1 hc)

/-- The image of a trap state under the trap substitution, as a word of trap states. -/
noncomputable def trapImg (s : T) : List T :=
  (σ.trapSub β ℓ s.1).pmap (fun c hc => (⟨c, hc⟩ : T)) (trapSub_mem_T hℓ hβ T hTo hT s)

theorem trapImg_val (s : T) : (trapImg hℓ hβ T hTo hT s).map Subtype.val = σ.trapSub β ℓ s.1 := by
  unfold trapImg
  rw [List.map_pmap]
  simp

/-- **The trap substitution as a finite word system on the trap.** -/
noncomputable def trapWord : WordSystem T where
  img := trapImg hℓ hβ T hTo hT
  ne := fun s h => by
    have h1 := trapImg_val hℓ hβ T hTo hT s
    rw [h] at h1
    have h2 := trapSub_head (σ := σ) hℓ hβ (hTo s.1 s.2).1
    rw [← h1] at h2
    simp at h2

theorem trapWord_firstL {s : T} {c : Overlap n} (h : (σ.trapSub β ℓ s.1).head? = some c) :
    ((trapWord hℓ hβ T hTo hT).firstL s).1 = c := by
  have hv := trapImg_val hℓ hβ T hTo hT s
  have : ((trapImg hℓ hβ T hTo hT s).head?).map Subtype.val = some c := by
    rw [← List.head?_map, hv, h]
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 this
  simp [WordSystem.firstL, trapWord, List.headD_eq_head?, ht]

theorem trapWord_lastL {s : T} {c : Overlap n} (h : (σ.trapSub β ℓ s.1).getLast? = some c) :
    ((trapWord hℓ hβ T hTo hT).lastL s).1 = c := by
  have hv := trapImg_val hℓ hβ T hTo hT s
  have : ((trapImg hℓ hβ T hTo hT s).getLast?).map Subtype.val = some c := by
    rw [← List.getLast?_map, hv, h]
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 this
  simp [WordSystem.lastL, trapWord, List.getLastD_eq_getLast?, ht]

/-- **Every trap carries a boundary register in its nilpotent–cyclotomic part.**  For a
child-closed set of non-coincident overlaps (distinct letters having distinct lengths), the
trap transfer matrix of the trap substitution has a nonzero boundary vector `w` with
`w Aⁱ Aᵖ = w Aⁱ`, `p > 0`.  The register that keeps the two sheets apart is a mode of the trap
transfer with eigenvalue `0` or a root of unity. -/
theorem trap_boundary_register (hinj : Function.Injective ℓ) (hne : T.Nonempty) :
    ∃ P N : T → ℂ, WordSystem.bdry P N ≠ 0 ∧
      ∃ i p, 0 < p ∧ WordSystem.bdry P N ᵥ* (trapWord hℓ hβ T hTo hT).mat ^ i ᵥ*
        (trapWord hℓ hβ T hTo hT).mat ^ p =
          WordSystem.bdry P N ᵥ* (trapWord hℓ hβ T hTo hT).mat ^ i := by
  classical
  set W := trapWord hℓ hβ T hTo hT
  have himg : ∀ s, WordSystem.ChainAdj (fun a b : T => Adj ℓ a.1 b.1) (W.img s) := by
    intro s
    apply chainAdj_val
    show WordSystem.ChainAdj (Adj ℓ) ((trapImg hℓ hβ T hTo hT s).map Subtype.val)
    rw [trapImg_val]
    exact trapSub_chain hℓ hβ (hTo s.1 s.2).1
  have hstep : ∀ a b : T, Adj ℓ a.1 b.1 → Adj ℓ (W.lastL a).1 (W.firstL b).1 := by
    intro a b h
    obtain ⟨c₁, c₂, h1, h2, hc⟩ := adj_step hℓ hβ h
    rw [trapWord_lastL hℓ hβ T hTo hT h1, trapWord_firstL hℓ hβ T hTo hT h2]
    exact hc
  obtain ⟨o₀, ho₀⟩ := hne
  exact W.exists_nonzero_bdry_adj (fun a b : T => Adj ℓ a.1 b.1) himg hstep
    (fun s : T => leftDesc s.1) (fun s : T => rightDesc ℓ s.1)
    (fun a b h => adj_desc h) (a₀ := ⟨o₀, ho₀⟩)
    (desc_ne hℓ.1 hinj (hTo o₀ ho₀).2)

/-- Integer trap transfer matrix: `A a b = #a in τ(b)`. -/
noncomputable def trapMatZ : Matrix T T ℤ :=
  fun a b => (@List.count T instBEqOfDecidableEq a ((trapWord hℓ hβ T hTo hT).img b) : ℤ)

theorem trapWord_mat_eq :
    (trapWord hℓ hβ T hTo hT).mat = (trapMatZ hℓ hβ T hTo hT).map (Int.castRingHom ℂ) := by
  ext a b
  simp only [WordSystem.mat, trapMatZ, Matrix.map_apply, eq_intCast, Int.cast_natCast]

omit hℓ hβ hTo hT in
theorem list_sum_ofReal {α : Type*} (l : List α) (g : α → ℝ) :
    (l.map (fun c => ((g c : ℝ) : ℂ))).sum = (((l.map g).sum : ℝ) : ℂ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- **The overlap-length vector is a left `β`-eigenvector of the trap transfer.** -/
theorem trap_len_eigen :
    (fun s : T => ((ovLen ℓ s.1 : ℝ) : ℂ)) ᵥ* (trapWord hℓ hβ T hTo hT).mat =
      (β : ℂ) • (fun s : T => ((ovLen ℓ s.1 : ℝ) : ℂ)) := by
  funext s
  simp only [vecMul, dotProduct, WordSystem.mat, Pi.smul_apply, smul_eq_mul]
  have h := WordSystem.sum_count_mul (fun t : T => ((ovLen ℓ t.1 : ℝ) : ℂ))
    ((trapWord hℓ hβ T hTo hT).img s)
  rw [Finset.sum_congr rfl (fun i _ => mul_comm _ _), h]
  have hm : ((trapWord hℓ hβ T hTo hT).img s).map (fun t : T => ((ovLen ℓ t.1 : ℝ) : ℂ)) =
      (((trapWord hℓ hβ T hTo hT).img s).map Subtype.val).map
        (fun c => ((ovLen ℓ c : ℝ) : ℂ)) := by
    rw [List.map_map]; rfl
  rw [hm]
  show ((((trapImg hℓ hβ T hTo hT s).map Subtype.val).map _).sum) = _
  rw [trapImg_val, list_sum_ofReal, trapSub_len hℓ hβ (hTo s.1 s.2).1]
  push_cast; ring

/-- **The trap transfer carries the Perron root.** -/
theorem trap_aeval_beta (hne : T.Nonempty) :
    Polynomial.aeval β (trapMatZ hℓ hβ T hTo hT).charpoly = 0 := by
  classical
  set v : T → ℂ := fun s => ((ovLen ℓ s.1 : ℝ) : ℂ)
  have hv : v ≠ 0 := by
    obtain ⟨o, ho⟩ := hne
    intro h0
    have := congrFun h0 ⟨o, ho⟩
    simp only [v, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact (ovLen_pos hℓ.1 (hTo o ho).1).ne' this
  have hdet : (Matrix.scalar T (β : ℂ) - (trapWord hℓ hβ T hTo hT).mat).det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, hv, ?_⟩
    rw [Matrix.vecMul_sub, trap_len_eigen, Matrix.scalar_apply]
    funext a; simp [Matrix.vecMul_diagonal, mul_comm, v]
  rw [← Matrix.eval_charpoly, trapWord_mat_eq, Matrix.charpoly_map, Polynomial.eval_map] at hdet
  have h2 : (Polynomial.aeval (β : ℂ)) (trapMatZ hℓ hβ T hTo hT).charpoly = 0 := by
    rw [Polynomial.aeval_def, algebraMap_int_eq]; exact hdet
  rw [show ((β : ℂ)) = algebraMap ℝ ℂ β from rfl, Polynomial.aeval_algebraMap_apply] at h2
  exact (algebraMap ℝ ℂ).injective (by rw [h2, map_zero])

end TrapWord

open Polynomial in
/-- **A real trap carries a full copy of the Perron factor.**  For an invertible Pisot
substitution, the characteristic polynomial of `M` divides that of the trap transfer: the trap
duplicates the Perron information already carried by the coincident overlaps. -/
theorem trap_carries_perron_factor (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hne : T.Nonempty) :
    σ.mat.charpoly.map (Int.castRingHom ℚ) ∣
      (trapMatZ hℓ (by linarith [hP.2.1]) T hTo hT).charpoly.map (Int.castRingHom ℚ) := by
  have hβ : 0 < β := by linarith [hP.2.1]
  have hc0 : σ.mat.charpoly.coeff 0 ≠ 0 := by
    intro h0; apply hσ.1; rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hirr : Irreducible (σ.mat.charpoly.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP.1.isPrimitive).1
      (irreducible_of_pisot hP hc0)
  have hroot : (σ.mat.charpoly.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) :=
    (rootMultiplicity_pos (hP.1.map _).ne_zero).1 (by rw [hP.2.2.1]; norm_num)
  have hrootR : aeval β σ.mat.charpoly = 0 := by
    have h2 : aeval (β : ℂ) σ.mat.charpoly = 0 := by
      rw [aeval_def, algebraMap_int_eq]; rw [IsRoot, eval_map] at hroot; exact hroot
    rw [show ((β : ℂ)) = algebraMap ℝ ℂ β from rfl, aeval_algebraMap_apply] at h2
    exact (algebraMap ℝ ℂ).injective (by rw [h2, map_zero])
  have hmin : σ.mat.charpoly.map (Int.castRingHom ℚ) = minpoly ℚ β := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (hP.1.map _)
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
    exact hrootR
  rw [hmin]
  apply minpoly.dvd
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  exact trap_aeval_beta hℓ hβ T hTo hT hne

open Matrix in
/-- Distinct letters of an invertible Pisot substitution have distinct lengths. -/
theorem length_injective_of_invertiblePisot (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) : Function.Injective ℓ := by
  classical
  intro a b hab
  by_contra hne
  have h0 := σ.lam_injective_of_invertiblePisot hσ hP hℓ
    (fun c => (if c = a then 1 else 0) - (if c = b then 1 else 0)) (by
      simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub, mul_ite,
        mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hab]; ring)
  have := congrFun h0 a
  simp [hne] at this

open Matrix in
/-- **Real traps of invertible Pisot substitutions carry a nilpotent–cyclotomic register.** -/
theorem invertiblePisot_trap_register (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hne : T.Nonempty) :
    ∃ P N : T → ℂ, WordSystem.bdry P N ≠ 0 ∧
      ∃ i p, 0 < p ∧ WordSystem.bdry P N ᵥ*
          (trapWord hℓ (by linarith [hP.2.1]) T hTo hT).mat ^ i ᵥ*
          (trapWord hℓ (by linarith [hP.2.1]) T hTo hT).mat ^ p =
        WordSystem.bdry P N ᵥ* (trapWord hℓ (by linarith [hP.2.1]) T hTo hT).mat ^ i :=
  trap_boundary_register hℓ _ T hTo hT (length_injective_of_invertiblePisot hσ hP hℓ) hne

/-! ## The nilpotent case: a vanishing register aligns the sheets -/

/-- First-child descent preserves the sign of the offset (cut orientation persists). -/
theorem firstChild_off_nonneg (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o : Overlap n}
    (hov : IsOverlap ℓ o) (h : 0 ≤ o.2.2) :
    0 ≤ (σ.pairChild β ℓ o (σ.startJ β ℓ o) (σ.startK β ℓ o)).2.2 := by
  have hpos := hℓ.1
  have hnn : 0 ≤ β * o.2.2 := mul_nonneg hβ.le h
  have hlt : β * o.2.2 < len ℓ (σ.img o.1) := by
    rw [σ.len_img hℓ]; exact mul_lt_mul_of_pos_left hov.1 hβ
  obtain ⟨s1, -, -⟩ := idx_spec hpos (σ.img o.1) hnn hlt
  unfold startJ startK
  rw [if_pos hnn, if_pos hnn, pairChild_off, pos_zero]
  linarith

theorem firstChild_off_nonpos (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) {o : Overlap n}
    (hov : IsOverlap ℓ o) (h : o.2.2 ≤ 0) :
    (σ.pairChild β ℓ o (σ.startJ β ℓ o) (σ.startK β ℓ o)).2.2 ≤ 0 := by
  have hpos := hℓ.1
  unfold startJ startK
  by_cases hnn : 0 ≤ β * o.2.2
  · rw [if_pos hnn, if_pos hnn, pairChild_off, pos_zero]
    have := pos_nonneg ℓ hpos (σ.img o.1) (idx ℓ (σ.img o.1) (β * o.2.2))
    have : β * o.2.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le h
    linarith
  · rw [if_neg hnn, if_neg hnn, pairChild_off, pos_zero]
    push Not at hnn
    have hlt : -(β * o.2.2) < len ℓ (σ.img o.2.1) := by
      rw [σ.len_img hℓ]; have := mul_lt_mul_of_pos_left hov.2 hβ; linarith
    obtain ⟨s1, -, -⟩ := idx_spec hpos (σ.img o.2.1) (by linarith) hlt
    linarith

section NilpotentCase

open Foundations.Substitutions.Dynamics.WordSystemBoundary Matrix

variable (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β) (T : Finset (Overlap n))
  (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
  (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
include hℓ hβ hTo hT

theorem trapWord_first_off_nonneg (s : T) (h : 0 ≤ s.1.2.2) :
    0 ≤ ((trapWord hℓ hβ T hTo hT).firstL s).1.2.2 := by
  rw [trapWord_firstL hℓ hβ T hTo hT (trapSub_head hℓ hβ (hTo s.1 s.2).1)]
  exact firstChild_off_nonneg hℓ hβ (hTo s.1 s.2).1 h

theorem trapWord_first_off_nonpos (s : T) (h : s.1.2.2 ≤ 0) :
    ((trapWord hℓ hβ T hTo hT).firstL s).1.2.2 ≤ 0 := by
  rw [trapWord_firstL hℓ hβ T hTo hT (trapSub_head hℓ hβ (hTo s.1 s.2).1)]
  exact firstChild_off_nonpos hℓ hβ (hTo s.1 s.2).1 h

theorem trapWord_iter_off_nonneg (i : ℕ) : ∀ s : T, 0 ≤ s.1.2.2 →
    0 ≤ ((trapWord hℓ hβ T hTo hT).firstL^[i] s).1.2.2 := by
  induction i with
  | zero => intro s h; exact h
  | succ i ih =>
    intro s h
    rw [Function.iterate_succ_apply']
    exact trapWord_first_off_nonneg hℓ hβ T hTo hT _ (ih s h)

theorem trapWord_iter_off_nonpos (i : ℕ) : ∀ s : T, s.1.2.2 ≤ 0 →
    ((trapWord hℓ hβ T hTo hT).firstL^[i] s).1.2.2 ≤ 0 := by
  induction i with
  | zero => intro s h; exact h
  | succ i ih =>
    intro s h
    rw [Function.iterate_succ_apply']
    exact trapWord_first_off_nonpos hℓ hβ T hTo hT _ (ih s h)

/-- **A vanishing register aligns the sheets.**  If every indicator boundary vector of the trap
substitution is killed by `Aⁱ` (the register is nilpotent), then wherever a trap state whose left
cut is not a first-sheet cut (`u ≥ 0`) is adjacent to one whose left cut is not a second-sheet cut
(`u ≤ 0`), their depth-`i` first descendants start at a common cut (`u = 0`): the two sheets are
aligned there `i` levels down. -/
theorem nilpotent_register_aligns (i : ℕ)
    (hnil : ∀ t : CutDesc n,
      WordSystem.bdry (fun a : T => if leftDesc a.1 = t then (1 : ℂ) else 0)
        (fun a : T => if rightDesc ℓ a.1 = t then (1 : ℂ) else 0) ᵥ*
          (trapWord hℓ hβ T hTo hT).mat ^ i = 0)
    {a b : T} (hab : Adj ℓ a.1 b.1) (ha : 0 ≤ a.1.2.2) (hb : b.1.2.2 ≤ 0) :
    ((trapWord hℓ hβ T hTo hT).firstL^[i] a).1.2.2 = 0 ∧
      ((trapWord hℓ hβ T hTo hT).firstL^[i] b).1.2.2 = 0 := by
  classical
  set W := trapWord hℓ hβ T hTo hT
  have himg : ∀ s, WordSystem.ChainAdj (fun a b : T => Adj ℓ a.1 b.1) (W.img s) := by
    intro s
    apply chainAdj_val
    show WordSystem.ChainAdj (Adj ℓ) ((trapImg hℓ hβ T hTo hT s).map Subtype.val)
    rw [trapImg_val]
    exact trapSub_chain hℓ hβ (hTo s.1 s.2).1
  have hstep : ∀ a b : T, Adj ℓ a.1 b.1 → Adj ℓ (W.lastL a).1 (W.firstL b).1 := by
    intro a b h
    obtain ⟨c₁, c₂, h1, h2, hc⟩ := adj_step hℓ hβ h
    rw [trapWord_lastL hℓ hβ T hTo hT h1, trapWord_firstL hℓ hβ T hTo hT h2]
    exact hc
  have heq := W.depth_desc_adj (fun a b : T => Adj ℓ a.1 b.1) himg hstep
    (fun s : T => leftDesc s.1) (fun s : T => rightDesc ℓ s.1) (fun a b h => adj_desc h) i
    hnil hab
  have h1 := trapWord_iter_off_nonneg hℓ hβ T hTo hT i a ha
  have h2 := trapWord_iter_off_nonpos hℓ hβ T hTo hT i b hb
  try simp only at heq
  set u₁ := (W.firstL^[i] a).1.2.2
  set u₂ := (W.firstL^[i] b).1.2.2
  unfold leftDesc at heq
  by_cases p1 : 0 < u₁
  · rw [if_pos p1] at heq
    by_cases p2 : 0 < u₂
    · exact absurd p2 (by linarith)
    · rw [if_neg p2] at heq
      split_ifs at heq
  · have hu1 : u₁ = 0 := by linarith
    refine ⟨hu1, ?_⟩
    rw [if_neg p1, if_neg (by linarith)] at heq
    by_contra hu2
    have p2 : u₂ < 0 := lt_of_le_of_ne h2 hu2
    rw [if_neg (by linarith), if_pos p2] at heq
    cases heq

end NilpotentCase

end Start

end Subst

end PisotSpec
