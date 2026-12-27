import Foundations.Substitutions.Dynamics.StraddlerLemma
import Foundations.Substitutions.Dynamics.TrapReturnCharge

/-!
# Readable traps do not exist

The trap form of the straddler lemma.  A set `T` of overlaps is *boundary-readable* when the
second-sheet tile covering the start of a first-sheet tile `x`, with its offset, depends only on
`x` (`Lf`), and likewise at the end of `x` (`Rf`):

* `o = (x, y, u) ∈ T` with `u ≤ 0` (`y` covers the start of `x`): `(y, -u) = Lf x`;
* `o = (x, y, u) ∈ T` with `ℓ x ≤ u + ℓ y` (`y` covers the end of `x`): `(y, ℓ x - u) = Rf x`.

`no_readable_trap`: an invertible Pisot substitution (`n ≥ 2`) has no child-closed,
coincidence-free, boundary-readable set of overlaps containing an overlap.

Proof.  The level-`m` descendants of an overlap `o` are all overlapping tile pairs of `σᵐ(x)`
and `σᵐ(y)` placed at `βᵐ u` (`descendant`); their common region grows like `βᵐ`, so it holds
every legal two-letter word and every letter at an interior position (`window_contains_iter`,
`iter_letterComplete`).  At an interior cut the readings show that "this cut is common" is
boundary data consistent across legal adjacencies, hence (boundary connectivity) either every
cut is common or none is.  All common: a first-sheet tile spanned by second-sheet tiles of the
same total length is one tile of the same letter (`Λ`-injectivity), a coincidence in `T`.
None common: the straddler reading is consistent across legal adjacencies, hence constant, and
every interior first-sheet letter equals the straddler letter.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- Boundary readability of a set of overlaps. -/
def BoundaryReadable (ℓ : Fin n → ℝ) (T : Set (Overlap n)) (Lf Rf : Fin n → Fin n × ℝ) :
    Prop :=
  (∀ o ∈ T, o.2.2 ≤ 0 → (o.2.1, -o.2.2) = Lf o.1) ∧
  (∀ o ∈ T, ℓ o.1 ≤ o.2.2 + ℓ o.2.1 → (o.2.1, ℓ o.1 - o.2.2) = Rf o.1)

/-- A block of tiles of a word whose total length is one tile length `ℓ x` starts with `x`. -/
theorem list_block_head (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (Y : List (Fin n)) {k k' : ℕ}
    (hkk : k < k') (hk' : k' ≤ Y.length) (x : Fin n)
    (h : pos ℓ Y k' - pos ℓ Y k = ℓ x) : Y[k]'(by omega) = x := by
  classical
  have hsum : ∑ a, ℓ a * (((if a = x then 1 else 0 : ℤ)) : ℝ) = ℓ x := by simp
  have hδ := σ.lam_injective_of_invertiblePisot hσ hP hℓ
    (fun a => ((Y.take k').count a : ℤ) - (Y.take k).count a - if a = x then 1 else 0) (by
      rw [pos_eq_count, pos_eq_count] at h
      simp only [Int.cast_sub, Int.cast_natCast, mul_sub, Finset.sum_sub_distrib]
      rw [hsum]
      linarith)
  have h1 := count_take_succ Y (Y[k]'(by omega)) k (by omega)
  rw [if_pos rfl] at h1
  have h2 := count_take_mono Y (Y[k]'(by omega)) (show k + 1 ≤ k' by omega)
  have h3 := congrFun hδ (Y[k]'(by omega))
  by_contra hne
  simp only [hne, if_false, sub_zero, Pi.zero_apply] at h3
  omega

theorem desc_mem {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (o : Overlap n) (ho : o ∈ T) (m i k : ℕ) (hi : i < (σ.iter m o.1).length)
    (hk : k < (σ.iter m o.2.1).length)
    (hov : IsOverlap ℓ ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i)) :
    ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i) ∈ T :=
  (σ.descendant hℓ hβ T hT (fun _ => 0) 1 (by intros; simp) o ho m i k hi hk hov).1

/-- The second-sheet tile covering a cut point from the right, read through `Lf`. -/
theorem left_reading {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    {Lf Rf : Fin n → Fin n × ℝ} (hread : BoundaryReadable ℓ T Lf Rf)
    (o : Overlap n) (ho : o ∈ T) (m i : ℕ) (hi : i < (σ.iter m o.1).length)
    (hA : β ^ m * o.2.2 < pos ℓ (σ.iter m o.1) i)
    (hB : pos ℓ (σ.iter m o.1) i < β ^ m * o.2.2 + len ℓ (σ.iter m o.2.1)) :
    ∃ k, ∃ hk : k < (σ.iter m o.2.1).length,
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k ≤ pos ℓ (σ.iter m o.1) i ∧
      pos ℓ (σ.iter m o.1) i < β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) (k + 1) ∧
      ((σ.iter m o.2.1)[k], pos ℓ (σ.iter m o.1) i - β ^ m * o.2.2 - pos ℓ (σ.iter m o.2.1) k)
        = Lf (σ.iter m o.1)[i] := by
  set X := σ.iter m o.1 with hX
  set Y := σ.iter m o.2.1 with hY
  set v := β ^ m * o.2.2 with hv
  obtain ⟨k, -, hk, h1, h2⟩ := exists_tile_of_mem ℓ hℓ.1 Y (k₁ := 0) (k₂ := Y.length)
    (t := pos ℓ X i - v) (by rw [pos_zero]; linarith) (by rw [pos_length]; linarith)
  have hs := pos_succ ℓ Y k hk
  have hov : IsOverlap ℓ (X[i], Y[k], v + pos ℓ Y k - pos ℓ X i) := by
    constructor
    · simp only; linarith [hℓ.1 X[i]]
    · simp only; linarith
  have hmem : (X[i], Y[k], v + pos ℓ Y k - pos ℓ X i) ∈ T :=
    σ.desc_mem hℓ hβ T hT o ho m i k hi hk hov
  have := hread.1 _ hmem (by simp only; linarith)
  refine ⟨k, hk, by linarith, by linarith, ?_⟩
  rw [← this]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- The second-sheet tile covering a cut point from the left, read through `Rf`. -/
theorem right_reading {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    {Lf Rf : Fin n → Fin n × ℝ} (hread : BoundaryReadable ℓ T Lf Rf)
    (o : Overlap n) (ho : o ∈ T) (m i : ℕ) (hi : i + 1 < (σ.iter m o.1).length)
    (hA : β ^ m * o.2.2 < pos ℓ (σ.iter m o.1) (i + 1))
    (hB : pos ℓ (σ.iter m o.1) (i + 1) < β ^ m * o.2.2 + len ℓ (σ.iter m o.2.1)) :
    ∃ k, ∃ hk : k < (σ.iter m o.2.1).length,
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k < pos ℓ (σ.iter m o.1) (i + 1) ∧
      pos ℓ (σ.iter m o.1) (i + 1) ≤ β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) (k + 1) ∧
      ((σ.iter m o.2.1)[k],
        pos ℓ (σ.iter m o.1) (i + 1) - β ^ m * o.2.2 - pos ℓ (σ.iter m o.2.1) k)
        = Rf (σ.iter m o.1)[i] := by
  set X := σ.iter m o.1 with hX
  set Y := σ.iter m o.2.1 with hY
  set v := β ^ m * o.2.2 with hv
  obtain ⟨k₀, -, hk₀, h1, h2⟩ := exists_tile_of_mem ℓ hℓ.1 Y (k₁ := 0) (k₂ := Y.length)
    (t := pos ℓ X (i + 1) - v) (by rw [pos_zero]; linarith) (by rw [pos_length]; linarith)
  -- the covering tile from the left
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k, ∃ hk : k < Y.length,
      v + pos ℓ Y k < pos ℓ X (i + 1) ∧ pos ℓ X (i + 1) ≤ v + pos ℓ Y (k + 1) := by
    rcases lt_or_eq_of_le h1 with hlt | heq
    · exact ⟨k₀, hk₀, by linarith, by linarith⟩
    · have hk0 : k₀ ≠ 0 := by
        intro h0; rw [h0, pos_zero] at heq; linarith
      refine ⟨k₀ - 1, by omega, ?_, ?_⟩
      · have := pos_strictMono ℓ hℓ.1 Y (show k₀ - 1 < k₀ by omega) hk₀.le
        linarith
      · rw [show k₀ - 1 + 1 = k₀ by omega]; linarith
  have hsX := pos_succ ℓ X i (by omega)
  have hsY := pos_succ ℓ Y k hk
  have hov : IsOverlap ℓ (X[i], Y[k], v + pos ℓ Y k - pos ℓ X i) := by
    constructor
    · simp only; linarith
    · simp only; linarith [hℓ.1 X[i]]
  have hmem : (X[i], Y[k], v + pos ℓ Y k - pos ℓ X i) ∈ T :=
    σ.desc_mem hℓ hβ T hT o ho m i k (by omega) hk hov
  have := hread.2 _ hmem (by simp only; linarith)
  refine ⟨k, hk, hk1, hk2, ?_⟩
  rw [← this]
  simp only [Prod.mk.injEq, true_and]
  linarith

/-- **Readings at an interior cut.**  "The cut is common" reads the same from both sides; and at
a non-common cut the two readings see the same straddling tile. -/
theorem cut_readings {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    {Lf Rf : Fin n → Fin n × ℝ} (hread : BoundaryReadable ℓ T Lf Rf)
    (o : Overlap n) (ho : o ∈ T) (m i : ℕ) (hi : i + 1 < (σ.iter m o.1).length)
    (hA : β ^ m * o.2.2 < pos ℓ (σ.iter m o.1) (i + 1))
    (hB : pos ℓ (σ.iter m o.1) (i + 1) < β ^ m * o.2.2 + len ℓ (σ.iter m o.2.1)) :
    (((Rf (σ.iter m o.1)[i]).2 = ℓ (Rf (σ.iter m o.1)[i]).1) ↔
        ((Lf (σ.iter m o.1)[i + 1]).2 = 0)) ∧
      ((Lf (σ.iter m o.1)[i + 1]).2 ≠ 0 → Rf (σ.iter m o.1)[i] = Lf (σ.iter m o.1)[i + 1]) := by
  obtain ⟨k, hk, hL1, hL2, hL⟩ := σ.left_reading hℓ hβ T hT hread o ho m (i + 1) hi hA hB
  obtain ⟨k', hk', hR1, hR2, hR⟩ := σ.right_reading hℓ hβ T hT hread o ho m i hi hA hB
  set X := σ.iter m o.1
  set Y := σ.iter m o.2.1
  set v := β ^ m * o.2.2
  have hpos := hℓ.1
  have hsY := pos_succ ℓ Y k' hk'
  rw [← hL, ← hR]
  simp only
  constructor
  · constructor
    · intro h
      -- the cut is `pos Y (k' + 1)`; it must be `pos Y k`
      have hc : pos ℓ X (i + 1) - v = pos ℓ Y (k' + 1) := by linarith
      have hkk : k' + 1 = k := by
        rcases lt_trichotomy (k' + 1) k with h3 | h3 | h3
        · have := pos_strictMono ℓ hpos Y h3 hk.le; linarith
        · exact h3
        · have := pos_mono ℓ hpos Y (show k + 1 ≤ k' + 1 by omega); linarith
      subst hkk; linarith
    · intro h
      have hc : pos ℓ X (i + 1) - v = pos ℓ Y k := by linarith
      have hkk : k' + 1 ≤ k := by
        by_contra h3
        have := pos_mono ℓ hpos Y (show k ≤ k' by omega); linarith
      have := pos_mono ℓ hpos Y hkk
      linarith
  · intro hne
    have hlt : v + pos ℓ Y k < pos ℓ X (i + 1) := by
      rcases lt_or_eq_of_le hL1 with h3 | h3
      · exact h3
      · exact absurd (by linarith) hne
    have hkk : k' = k := by
      rcases lt_trichotomy k' k with h3 | h3 | h3
      · have := pos_mono ℓ hpos Y (show k' + 1 ≤ k by omega); linarith
      · exact h3
      · have := pos_mono ℓ hpos Y (show k + 1 ≤ k' by omega); linarith
    subst hkk
    rfl

/-- **Deep windows.**  The common region of the level-`m` descendant configuration of an
overlap eventually holds a window of any length, at any depth `m ≥ m₀`. -/
theorem exists_deep_window {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 1 < β)
    (o : Overlap n) (hov : IsOverlap ℓ o) (W : ℝ) (m₀ : ℕ) :
    ∃ m, m₀ ≤ m ∧ ∃ P : ℝ, 0 ≤ P ∧ β ^ m * o.2.2 < P ∧
      P + W < len ℓ (σ.iter m o.1) ∧ P + W < β ^ m * o.2.2 + len ℓ (σ.iter m o.2.1) := by
  obtain ⟨hx, hy⟩ := hov
  have hpx := hℓ.1 o.1
  have hpy := hℓ.1 o.2.1
  set g := min (min (ℓ o.1) (o.2.2 + ℓ o.2.1)) (min (ℓ o.1 - o.2.2) (ℓ o.2.1))
  have hg : 0 < g := lt_min (lt_min hpx (by linarith)) (lt_min (by linarith) hpy)
  obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt ((|W| + 1) / g) hβ
  refine ⟨max m₀ m₁, le_max_left _ _, ?_⟩
  set B := β ^ max m₀ m₁
  have hB1 : β ^ m₁ ≤ B := pow_le_pow_right₀ hβ.le (le_max_right _ _)
  have hBg : |W| + 1 < B * g := by
    rw [div_lt_iff₀ hg] at hm₁; exact hm₁.trans_le (mul_le_mul_of_nonneg_right hB1 hg.le)
  have hW := le_abs_self W
  have hBpos : 0 < B := by positivity
  have g1 : B * g ≤ B * ℓ o.1 :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hBpos.le
  have g2 : B * g ≤ B * (o.2.2 + ℓ o.2.1) :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hBpos.le
  have g3 : B * g ≤ B * (ℓ o.1 - o.2.2) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hBpos.le
  have g4 : B * g ≤ B * ℓ o.2.1 :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hBpos.le
  rw [σ.len_iter hℓ, σ.len_iter hℓ]
  refine ⟨max 0 (B * o.2.2) + 1, by positivity, by linarith [le_max_right 0 (B * o.2.2)], ?_⟩
  rcases max_choice 0 (B * o.2.2) with h | h <;> rw [h]
  · exact ⟨by linear_combination g1 + hBg + hW, by linear_combination g2 + hBg + hW⟩
  · exact ⟨by linear_combination g3 + hBg + hW, by linear_combination g4 + hBg + hW⟩

/-- **Legal adjacencies occur at interior cuts** of deep descendant configurations. -/
theorem realize_legal {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 1 < β)
    {p : ℕ} (hprim : ∀ a b, a ∈ σ.iter p b)
    (o : Overlap n) (hov : IsOverlap ℓ o) {a b : Fin n} (hab : σ.Legal2 a b) :
    ∃ m i, ∃ hi : i + 1 < (σ.iter m o.1).length,
      (σ.iter m o.1)[i] = a ∧ (σ.iter m o.1)[i + 1] = b ∧
      β ^ m * o.2.2 < pos ℓ (σ.iter m o.1) (i + 1) ∧
      pos ℓ (σ.iter m o.1) (i + 1) < β ^ m * o.2.2 + len ℓ (σ.iter m o.2.1) := by
  obtain ⟨q, e, s₁, s₂, hs⟩ := hab
  have hβ0 : 0 < β := by linarith
  set w := σ.iter q e
  have hw : w = s₁ ++ a :: b :: s₂ := by rw [← hs]; simp
  have hlen : s₁.length + 1 < w.length := by rw [hw]; simp
  have hwa : w[s₁.length]'(by omega) = a := by
    rw [List.getElem_of_eq hw]; simp
  have hwb : w[s₁.length + 1]'hlen = b := by
    rw [List.getElem_of_eq hw]; simp
  obtain ⟨m, hm, P, hP0, hPv, hPX, hPY⟩ :=
    σ.exists_deep_window hℓ hβ o hov (2 * β ^ (p + q) * ∑ c, ℓ c) (p + q)
  obtain ⟨B, hB1, hB2, hocc⟩ := σ.window_contains_iter hℓ hβ0 hprim q e hm o.1 P hP0 hPX.le
  obtain ⟨t₁, ht₁, hX1, hp1⟩ := hocc s₁.length (lt_trans (Nat.lt_succ_self _) hlen)
  obtain ⟨t₂, ht₂, hX2, hp2⟩ := hocc (s₁.length + 1) hlen
  have hsw := pos_succ ℓ w s₁.length (by omega)
  have hsucc : t₂ = t₁ + 1 := by
    refine index_succ_of_pos hℓ.1 _ ht₁ ht₂ ?_
    rw [hp1, hp2, hX1, hsw, hwa]; ring
  subst hsucc
  have hpw1 := pos_nonneg ℓ hℓ.1 w (s₁.length + 1)
  have hpw2 := pos_le_len ℓ hℓ.1 w (s₁.length + 1)
  refine ⟨m, t₁, ht₂, by rw [hX1, hwa], by rw [hX2, hwb], ?_, ?_⟩
  · rw [hp2]; linarith
  · rw [hp2]; linarith

/-- **No readable traps.** -/
theorem no_readable_trap (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (hn : 1 < n)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hnc : ∀ o ∈ T, ¬ coincident o) (o : Overlap n) (ho : o ∈ T) (hov : IsOverlap ℓ o)
    (Lf Rf : Fin n → Fin n × ℝ) (hread : BoundaryReadable ℓ T Lf Rf) : False := by
  have hβ1 : 1 < β := hP.2.1
  have hβ : 0 < β := by linarith
  have hpos := hℓ.1
  obtain ⟨p, hprim⟩ := σ.iter_mem_of_isPrimitive (σ.invertiblePisot_isPrimitive hσ)
  -- "the cut is common" is consistent across legal adjacencies
  have hC : ∀ a b, σ.Legal2 a b → ((Rf a).2 = ℓ (Rf a).1) = ((Lf b).2 = 0) := by
    intro a b hab
    obtain ⟨m, i, hi, ha, hb, hA, hB⟩ := σ.realize_legal hℓ hβ1 hprim o hov hab
    have := (σ.cut_readings hℓ hβ T hT hread o ho m i hi hA hB).1
    rw [ha, hb] at this
    exact propext this
  have hCeq := σ.legal_boundary_eq hσ _ _ hC
  have hCconst := σ.legal_boundary_const hσ _ _ hC
  have hcom : ∀ a b, ((Lf a).2 = 0) ↔ ((Lf b).2 = 0) := fun a b => by
    rw [hCeq a, hCeq b, hCconst a b]
  -- a deep window holding every letter
  obtain ⟨m, hm, P, hP0, hPv, hPX, hPY⟩ :=
    σ.exists_deep_window hℓ hβ1 o hov (2 * β ^ p * ∑ c, ℓ c) p
  have hLC := σ.iter_letterComplete hℓ hβ hprim hm o.1
  set X := σ.iter m o.1 with hXdef
  set Y := σ.iter m o.2.1 with hYdef
  set v := β ^ m * o.2.2 with hvdef
  -- the two left readings around a window tile
  have htile : ∀ i (hi : i < X.length), P ≤ pos ℓ X i →
      pos ℓ X (i + 1) ≤ P + 2 * β ^ p * ∑ c, ℓ c →
      ∃ (hi1 : i + 1 < X.length) (k k' : ℕ) (hk : k < Y.length) (hk' : k' < Y.length),
        (Y[k], pos ℓ X i - v - pos ℓ Y k) = Lf X[i] ∧
        (Y[k'], pos ℓ X (i + 1) - v - pos ℓ Y k') = Lf X[i + 1] := by
    intro i hi h1 h2
    have hi1 : i + 1 < X.length := by
      by_contra h3
      have := pos_mono ℓ hpos X (show X.length ≤ i + 1 by omega)
      rw [pos_length] at this; linarith
    have hsX := pos_succ ℓ X i hi
    obtain ⟨k, hk, hk1, hk2, hkL⟩ :=
      σ.left_reading hℓ hβ T hT hread o ho m i hi (by linarith) (by linarith [hpos X[i]])
    obtain ⟨k', hk', hk1', hk2', hkL'⟩ :=
      σ.left_reading hℓ hβ T hT hread o ho m (i + 1) hi1 (by linarith [hpos X[i]]) (by linarith)
    exact ⟨hi1, k, k', hk, hk', hkL, hkL'⟩
  obtain ⟨i₀, hi₀, hX₀, h₀1, h₀2⟩ := hLC P hP0 (by linarith) ⟨0, by omega⟩
  by_cases hc0 : (Lf X[i₀]).2 = 0
  · -- every cut common: a coincidence in `T`
    obtain ⟨hi1, k, k', hk, hk', hkL, hkL'⟩ := htile i₀ hi₀ h₀1 h₀2
    have hc1 : (Lf X[i₀ + 1]).2 = 0 := (hcom _ _).1 hc0
    have e1 := congrArg Prod.snd hkL
    have e2 := congrArg Prod.snd hkL'
    simp only at e1 e2
    have hsX := pos_succ ℓ X i₀ hi₀
    have hkk : k < k' := by
      by_contra h3
      have := pos_mono ℓ hpos Y (show k' ≤ k by omega)
      linarith [hpos X[i₀]]
    have hY := σ.list_block_head hσ hP hℓ Y hkk hk'.le X[i₀] (by linarith)
    have hov' : IsOverlap ℓ (X[i₀], Y[k], v + pos ℓ Y k - pos ℓ X i₀) := by
      constructor
      · simp only; linarith [hpos X[i₀]]
      · simp only; linarith [hpos Y[k]]
    refine hnc _ (σ.desc_mem hℓ hβ T hT o ho m i₀ k hi₀ hk hov') ⟨hY.symm, ?_⟩
    simp only; linarith
  · -- no cut common: the straddler reading is constant
    have hRL : ∀ a b, σ.Legal2 a b → Rf a = Lf b := by
      intro a b hab
      obtain ⟨m', i, hi, ha, hb, hA, hB⟩ := σ.realize_legal hℓ hβ1 hprim o hov hab
      have hne : (Lf (σ.iter m' o.1)[i + 1]).2 ≠ 0 := by
        rw [hb]; exact fun h => hc0 ((hcom _ _).1 h)
      have := (σ.cut_readings hℓ hβ T hT hread o ho m' i hi hA hB).2 hne
      rwa [ha, hb] at this
    have hLR := σ.legal_boundary_eq hσ Lf Rf hRL
    have hRR := σ.legal_boundary_const hσ Lf Rf hRL
    have hLL : ∀ a b, Lf a = Lf b := fun a b => by rw [hLR, hLR, hRR a b]
    have hletter : ∀ i (hi : i < X.length), P ≤ pos ℓ X i →
        pos ℓ X (i + 1) ≤ P + 2 * β ^ p * ∑ c, ℓ c → X[i] = (Lf X[i₀]).1 := by
      intro i hi h1 h2
      obtain ⟨hi1, k, k', hk, hk', hkL, hkL'⟩ := htile i hi h1 h2
      rw [hLL X[i + 1] X[i]] at hkL'
      rw [← hkL] at hkL'
      simp only [Prod.mk.injEq] at hkL'
      have hsX := pos_succ ℓ X i hi
      have hkk : k < k' := by
        by_contra h3
        have := pos_mono ℓ hpos Y (show k' ≤ k by omega)
        linarith [hpos X[i], hkL'.2]
      have hY := σ.list_block_head hσ hP hℓ Y hkk hk'.le X[i] (by linarith [hkL'.2])
      rw [← hY, hLL X[i₀] X[i], ← hkL]
    obtain ⟨i₁, hi₁, hX₁, h₁1, h₁2⟩ := hLC P hP0 (by linarith) ⟨1, hn⟩
    have := (hletter i₀ hi₀ h₀1 h₀2).trans (hletter i₁ hi₁ h₁1 h₁2).symm
    rw [hX₀, hX₁] at this
    simp at this

/-- **Real traps are not readable.**  The trap-form conjecture holds for every real trap whose
boundary data is readable; what remains is a trap whose second-sheet boundary data is not a
function of the first-sheet letter. -/
theorem realTrap_not_readable (hσ : σ.InvertiblePisot) (hn : 1 < n) {β : ℝ} {ℓ : Fin n → ℝ}
    (hP : IsPisotPoly σ.mat.charpoly β) (hℓ : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (hreal : ∃ o ∈ T, σ.RealOverlap β ℓ o) (hTo : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o)
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (Lf Rf : Fin n → Fin n × ℝ) :
    ¬ BoundaryReadable ℓ (T : Set (Overlap n)) Lf Rf := by
  intro hread
  obtain ⟨o, ho, -⟩ := hreal
  exact σ.no_readable_trap hσ hP hℓ hn (T : Set (Overlap n)) (fun o ho c hc => hT o ho c hc)
    (fun o ho => (hTo o ho).2) o ho (hTo o ho).1 Lf Rf hread

end Subst

end PisotSpec
