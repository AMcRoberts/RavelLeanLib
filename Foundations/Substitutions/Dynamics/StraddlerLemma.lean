import Foundations.Substitutions.Dynamics.BoundaryConnectivity

/-!
# The straddler lemma: a cut-free second sheet cannot be read off the tiles

Two tilings of the line by the tiles of an invertible Pisot substitution: the first sheet has
letters `t i` with cuts `c i` (tile `i` is `[c i, c (i+1))`), the second has letters `s j` with
cuts `d j`.  They share no cut (cut-free).

*Boundary readability*: the second-sheet tile covering the start of a first-sheet tile, and
its offset there, depend only on that tile's letter (`Lf`); the second-sheet tile covering the
end of a first-sheet tile, and its offset, depend only on that letter (`Rf`).  This is the
boundary consequence of "the other sheet over a tile is a function of the tile's letter".

`no_readable_cutfree_sheet`: if the first sheet realises every legal two-letter word and every
letter, this is impossible (`n ≥ 2`).

Proof.  Cut-free, the tile straddling a cut is seen from both sides, so `Rf a = Lf b` on every
legal `ab`; boundary connectivity (`legal_boundary_eq`, `legal_boundary_const`) makes the
straddler `(y, a)` the same at every cut.  The second-sheet word between consecutive straddlers
then has length `ℓ (t i)` and begins with `y`; `Λ`-injectivity forces its letter count to be
`e_{t i}`, so `t i = y` for every `i`.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

theorem cut_sum {ℓ : Fin n → ℝ} {s : ℤ → Fin n} {d : ℤ → ℝ}
    (hd : ∀ j, d (j + 1) = d j + ℓ (s j)) (j : ℤ) (m : ℕ) :
    d (j + m) - d j = ∑ r ∈ Finset.range m, ℓ (s (j + r)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, ← add_assoc, hd]
    ring

/-- A block of tiles whose total length is one tile length `ℓ x` starts with `x`. -/
theorem block_head_eq (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (s : ℤ → Fin n) (j : ℤ)
    {m : ℕ} (hm : 0 < m) (x : Fin n)
    (hsum : ∑ r ∈ Finset.range m, ℓ (s (j + r)) = ℓ x) : s (j + 0) = x := by
  classical
  set cnt : Fin n → ℕ := fun a => ((Finset.range m).filter (fun r : ℕ => s (j + (r : ℤ)) = a)).card
  have hcnt : ∑ a, ℓ a * (cnt a : ℝ) = ∑ r ∈ Finset.range m, ℓ (s (j + r)) := by
    rw [← Finset.sum_fiberwise (Finset.range m) (fun r => s (j + r))
      (fun r => ℓ (s (j + (r : ℤ))))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.1 hr).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hδ := σ.lam_injective_of_invertiblePisot hσ hP hℓ
    (fun a => (cnt a : ℤ) - if a = x then 1 else 0) (by
      simp only [Int.cast_sub, Int.cast_natCast, mul_sub, Finset.sum_sub_distrib, hcnt, hsum]
      simp)
  have h0 : 0 < cnt (s (j + 0)) :=
    Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, by simp⟩⟩
  have := congrFun hδ (s (j + 0))
  by_contra hne
  simp only [hne, if_false, sub_zero, Pi.zero_apply, Nat.cast_eq_zero] at this
  omega

/-- **Straddler lemma.**  A cut-free second sheet over an invertible Pisot tiling is never
boundary-readable. -/
theorem no_readable_cutfree_sheet (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (hn : 1 < n)
    (t s : ℤ → Fin n) (c d : ℤ → ℝ)
    (hc : ∀ i, c (i + 1) = c i + ℓ (t i)) (hd : ∀ j, d (j + 1) = d j + ℓ (s j))
    (hcover : ∀ x : ℝ, ∃ j, d j ≤ x ∧ x < d (j + 1))
    (hcut : ∀ i j, c i ≠ d j)
    (hall : ∀ a, ∃ i, t i = a)
    (hleg : ∀ a b, σ.Legal2 a b → ∃ i, t i = a ∧ t (i + 1) = b)
    (Lf Rf : Fin n → Fin n × ℝ)
    (hL : ∀ i j, d j ≤ c i → c i < d (j + 1) → (s j, c i - d j) = Lf (t i))
    (hR : ∀ i j, d j < c i → c i ≤ d (j + 1) → (s j, c i - d j) = Rf (t (i - 1))) :
    False := by
  -- the straddler at each cut, seen from both sides
  have hS : ∀ i, ∃ j, (s j, c i - d j) = Lf (t i) ∧ (s j, c i - d j) = Rf (t (i - 1)) := by
    intro i
    obtain ⟨j, h1, h2⟩ := hcover (c i)
    have h1' : d j < c i := lt_of_le_of_ne h1 (hcut i j).symm
    exact ⟨j, hL i j h1 h2, hR i j h1' h2.le⟩
  have hRL : ∀ a b, σ.Legal2 a b → Rf a = Lf b := by
    intro a b hab
    obtain ⟨i, ha, hb⟩ := hleg a b hab
    obtain ⟨j, hj1, hj2⟩ := hS (i + 1)
    rw [← ha, ← hb, ← hj1, hj2, add_sub_cancel_right]
  have hLR := σ.legal_boundary_eq hσ Lf Rf hRL
  have hRR := σ.legal_boundary_const hσ Lf Rf hRL
  have hLL : ∀ a b, Lf a = Lf b := fun a b => by rw [hLR, hLR, hRR a b]
  have hmono : StrictMono d :=
    strictMono_int_of_lt_succ fun j => by rw [hd]; linarith [hℓ.1 (s j)]
  -- every first-sheet letter equals the common straddler letter
  have hall_eq : ∀ i, t i = (Lf (t 0)).1 := by
    intro i
    obtain ⟨j, hj, -⟩ := hS i
    obtain ⟨j', hj', -⟩ := hS (i + 1)
    rw [hLL (t (i + 1)) (t i)] at hj'
    rw [← hj] at hj'
    simp only [Prod.mk.injEq] at hj'
    have hdiff : d j' - d j = ℓ (t i) := by rw [hc] at hj'; linarith [hj'.2]
    have hlt : j < j' := hmono.lt_iff_lt.1 (by linarith [hℓ.1 (t i)])
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j' = j + m := ⟨(j' - j).toNat, by omega⟩
    have hm0 : 0 < m := by omega
    rw [hm, cut_sum hd] at hdiff
    have := σ.block_head_eq hσ hP hℓ s j hm0 (t i) hdiff
    rw [add_zero] at this
    rw [← this, hLL (t 0) (t i), ← hj]
  obtain ⟨i0, h0⟩ := hall ⟨0, by omega⟩
  obtain ⟨i1, h1⟩ := hall ⟨1, hn⟩
  have := (hall_eq i0).trans (hall_eq i1).symm
  rw [h0, h1] at this
  simp at this

/-- Uniqueness of the second-sheet tile containing a point. -/
theorem cut_index_unique {ℓ : Fin n → ℝ} (hpos : ∀ a, 0 < ℓ a) {s : ℤ → Fin n} {d : ℤ → ℝ}
    (hd : ∀ j, d (j + 1) = d j + ℓ (s j)) {j j' : ℤ} {x : ℝ}
    (h1 : d j ≤ x) (h2 : x < d (j + 1)) (h1' : d j' ≤ x) (h2' : x < d (j' + 1)) : j = j' := by
  have hmono : StrictMono d :=
    strictMono_int_of_lt_succ fun j => by rw [hd]; linarith [hpos (s j)]
  have a1 : j < j' + 1 := hmono.lt_iff_lt.1 (lt_of_le_of_lt h1 h2')
  have a2 : j' < j + 1 := hmono.lt_iff_lt.1 (lt_of_le_of_lt h1' h2)
  omega

/-- **Readable sheets coincide.**  If the second sheet is boundary-readable over the first
(in either branch: common cuts allowed), the two sheets share a tile.  Whether a cut is common
is boundary data consistent across legal adjacencies, hence (boundary connectivity) the same at
every cut: all cuts common forces a shared tile (`Λ`-injectivity); no cut common is the
straddler lemma. -/
theorem readable_sheet_shares_tile (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (hn : 1 < n)
    (t s : ℤ → Fin n) (c d : ℤ → ℝ)
    (hc : ∀ i, c (i + 1) = c i + ℓ (t i)) (hd : ∀ j, d (j + 1) = d j + ℓ (s j))
    (hcover : ∀ x : ℝ, ∃ j, d j ≤ x ∧ x < d (j + 1))
    (hall : ∀ a, ∃ i, t i = a)
    (hleg : ∀ a b, σ.Legal2 a b → ∃ i, t i = a ∧ t (i + 1) = b)
    (Lf Rf : Fin n → Fin n × ℝ)
    (hL : ∀ i j, d j ≤ c i → c i < d (j + 1) → (s j, c i - d j) = Lf (t i))
    (hR : ∀ i j, d j < c i → c i ≤ d (j + 1) → (s j, c i - d j) = Rf (t (i - 1))) :
    ∃ i j, c i = d j ∧ c (i + 1) = d (j + 1) ∧ t i = s j := by
  have hpos := hℓ.1
  have hmono : StrictMono d :=
    strictMono_int_of_lt_succ fun j => by rw [hd]; linarith [hpos (s j)]
  -- a cut is common iff the left reading has offset 0
  have hLcut : ∀ i, (∃ j, d j = c i) ↔ (Lf (t i)).2 = 0 := by
    intro i
    obtain ⟨j, h1, h2⟩ := hcover (c i)
    have hj := hL i j h1 h2
    constructor
    · rintro ⟨j0, hj0⟩
      have : j = j0 := cut_index_unique hpos hd h1 h2 hj0.le
        (by rw [hd, hj0]; linarith [hpos (s j0)])
      subst this
      rw [← hj, hj0, sub_self]
    · intro h0
      refine ⟨j, ?_⟩
      have := congrArg Prod.snd hj
      simp only at this
      linarith
  -- a cut is common iff the right reading has full offset
  have hRcut : ∀ i, (∃ j, d j = c i) ↔ (Rf (t (i - 1))).2 = ℓ (Rf (t (i - 1))).1 := by
    intro i
    obtain ⟨j, h1, h2⟩ := hcover (c i)
    rcases lt_or_eq_of_le h1 with hlt | heq
    · have hj := hR i j hlt h2.le
      rw [← hj]
      simp only
      constructor
      · rintro ⟨j0, hj0⟩
        have : j = j0 := cut_index_unique hpos hd h1 h2 hj0.le
          (by rw [hd, hj0]; linarith [hpos (s j0)])
        subst this; linarith
      · intro h; exfalso; rw [hd] at h2; linarith
    · have hj := hR i (j - 1) (by rw [← heq]; exact hmono (by omega))
        (by rw [sub_add_cancel, heq])
      rw [← hj]
      simp only
      refine ⟨fun _ => ?_, fun _ => ⟨j, heq⟩⟩
      have := hd (j - 1)
      rw [sub_add_cancel] at this
      linarith
  have hRL : ∀ a b, σ.Legal2 a b →
      ((Rf a).2 = ℓ (Rf a).1) = ((Lf b).2 = 0) := by
    intro a b hab
    obtain ⟨i, ha, hb⟩ := hleg a b hab
    have h1 := hRcut (i + 1)
    have h2 := hLcut (i + 1)
    rw [add_sub_cancel_right, ha] at h1
    rw [hb] at h2
    exact propext (h1.symm.trans h2)
  have hLR := σ.legal_boundary_eq hσ (fun b => (Lf b).2 = 0) (fun a => (Rf a).2 = ℓ (Rf a).1) hRL
  have hRR := σ.legal_boundary_const hσ (fun b => (Lf b).2 = 0)
    (fun a => (Rf a).2 = ℓ (Rf a).1) hRL
  have hcommon : ∀ i, (∃ j, d j = c i) ↔ (Lf (t 0)).2 = 0 := by
    intro i
    rw [hLcut i]
    have e1 := hLR (t i)
    have e2 := hLR (t 0)
    have e3 := hRR (t i) (t 0)
    rw [e1, e2, e3]
  by_cases h0 : (Lf (t 0)).2 = 0
  · -- every cut common: the tile at cut 0 is shared
    obtain ⟨j, hj⟩ := (hcommon 0).2 h0
    obtain ⟨j', hj'⟩ := (hcommon 1).2 h0
    have hdiff : d j' - d j = ℓ (t 0) := by
      rw [hj, hj', show (1 : ℤ) = 0 + 1 from rfl, hc]; ring
    have hlt : j < j' := hmono.lt_iff_lt.1 (by linarith [hpos (t 0)])
    obtain ⟨m, hm⟩ : ∃ m : ℕ, j' = j + m := ⟨(j' - j).toNat, by omega⟩
    rw [hm, cut_sum hd] at hdiff
    have hs := σ.block_head_eq hσ hP hℓ s j (by omega) (t 0) hdiff
    rw [add_zero] at hs
    refine ⟨0, j, hj.symm, ?_, hs.symm⟩
    rw [hd, hj, hs, hc]
  · -- no cut common: the straddler lemma
    exfalso
    refine σ.no_readable_cutfree_sheet hσ hP hℓ hn t s c d hc hd hcover ?_ hall hleg Lf Rf hL hR
    intro i j hij
    exact h0 ((hcommon i).1 ⟨j, hij.symm⟩)

/-- Lengths of supertiles: a positive multiple of a length vector is a length vector, so every
statement above applies verbatim to the level-`m` supertile sheets (`r = βᵐ`).  Readability at
any single scale is therefore excluded. -/
theorem lengthVec_scale {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) {r : ℝ} (hr : 0 < r) :
    σ.LengthVec β (fun a => r * ℓ a) := by
  refine ⟨fun a => mul_pos hr (hℓ.1 a), fun b => ?_⟩
  rw [mul_assoc, hℓ.2 b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

end Subst

end PisotSpec
