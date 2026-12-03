import Mathlib

/-!
# Tile alignments of a pair of words: splitting at balanced cuts

A word `w` over an alphabet with nonnegative real tile lengths `W` is a row of tiles
`tilesFrom W x w = [(x, a₀), (x + W a₀, a₁), …]`.  For two words, an *alignment* of class
`(d, b, b')` is a pair of tiles with letters `b, b'`, start difference `d`, and overlapping
interiors.  `cnt` counts them.

The one fact about balanced cuts used by the neighbor/face intertwining is proved here: if
`u = u₁ ++ u₂` and `v = v₁ ++ v₂` with `wsum u₁ = wsum v₁`, then no tile of `u₁` overlaps a tile of
`v₂` and none of `u₂` overlaps one of `v₁` (they meet only at the cut point), so

  `cnt (u₁ ++ u₂) (v₁ ++ v₂) = cnt u₁ v₁ + cnt u₂ v₂`.
-/

namespace Foundations.Substitutions.Dynamics.TileAlignment

open Classical

variable {A : Type*}

/-- Total tile length of a word. -/
noncomputable def wsum (W : A → ℝ) (w : List A) : ℝ := (w.map W).sum

/-- The tiles of `w` laid out from the point `x`. -/
noncomputable def tilesFrom (W : A → ℝ) : ℝ → List A → List (ℝ × A)
  | _, [] => []
  | x, a :: w => (x, a) :: tilesFrom W (x + W a) w

/-- Interior overlap of two tiles. -/
def ov (W : A → ℝ) (s t : ℝ × A) : Prop := t.1 < s.1 + W s.2 ∧ s.1 < t.1 + W t.2

/-- Number of tile pairs of class `(d, b, b')` with overlapping interiors. -/
noncomputable def cnt (W : A → ℝ) (tu tv : List (ℝ × A)) (d : ℝ) (b b' : A) : ℕ :=
  (tu.map fun s => (tv.map fun t =>
    if ov W s t ∧ s.1 - t.1 = d ∧ s.2 = b ∧ t.2 = b' then 1 else 0).sum).sum

/-- The indicator inside `cnt`, named so that rewriting is instance-stable. -/
noncomputable def ind (W : A → ℝ) (s t : ℝ × A) (d : ℝ) (b b' : A) : ℕ :=
  if ov W s t ∧ s.1 - t.1 = d ∧ s.2 = b ∧ t.2 = b' then 1 else 0

theorem cnt_eq_ind (W : A → ℝ) (Tu Tv : List (ℝ × A)) (d : ℝ) (b b' : A) :
    cnt W Tu Tv d b b' = (Tu.map fun s => (Tv.map fun t => ind W s t d b b').sum).sum := rfl

theorem wsum_append (W : A → ℝ) (w₁ w₂ : List A) : wsum W (w₁ ++ w₂) = wsum W w₁ + wsum W w₂ := by
  simp [wsum]

theorem tilesFrom_append (W : A → ℝ) (x : ℝ) (w₁ w₂ : List A) :
    tilesFrom W x (w₁ ++ w₂) = tilesFrom W x w₁ ++ tilesFrom W (x + wsum W w₁) w₂ := by
  induction w₁ generalizing x with
  | nil => simp [tilesFrom, wsum]
  | cons a w ih =>
    simp only [List.cons_append, tilesFrom, ih]
    have : x + W a + wsum W w = x + wsum W (a :: w) := by simp [wsum]; ring
    rw [this]

theorem tilesFrom_shift (W : A → ℝ) (c : ℝ) (w : List A) :
    ∀ x, tilesFrom W (c + x) w = (tilesFrom W x w).map (fun t => (c + t.1, t.2)) := by
  induction w with
  | nil => intro x; simp [tilesFrom]
  | cons a w ih =>
    intro x
    simp only [tilesFrom, List.map_cons]
    rw [show c + x + W a = c + (x + W a) by ring, ih]

/-! ### counting -/

theorem cnt_append_left (W : A → ℝ) (t₁ t₂ tv : List (ℝ × A)) (d : ℝ) (b b' : A) :
    cnt W (t₁ ++ t₂) tv d b b' = cnt W t₁ tv d b b' + cnt W t₂ tv d b b' := by
  simp [cnt, List.map_append, List.sum_append]

theorem cnt_append_right (W : A → ℝ) (tu t₁ t₂ : List (ℝ × A)) (d : ℝ) (b b' : A) :
    cnt W tu (t₁ ++ t₂) d b b' = cnt W tu t₁ d b b' + cnt W tu t₂ d b b' := by
  unfold cnt
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro s _
  simp [List.map_append, List.sum_append]

/-- Counting is invariant under moving both rows by the same amount. -/
theorem cnt_shift (W : A → ℝ) (c : ℝ) (tu tv : List (ℝ × A)) (d : ℝ) (b b' : A) :
    cnt W (tu.map fun t => (c + t.1, t.2)) (tv.map fun t => (c + t.1, t.2)) d b b' =
      cnt W tu tv d b b' := by
  unfold cnt
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply]
  congr 1
  apply List.map_congr_left
  intro t _
  have h1 : ov W (c + s.1, s.2) (c + t.1, t.2) ↔ ov W s t := by
    simp only [ov]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h2 : (c + s.1) - (c + t.1) = s.1 - t.1 := by ring
  simp [Function.comp, h1, h2]

/-! ### tiles stay inside their row -/

theorem tilesFrom_bounds (W : A → ℝ) (hW : ∀ a, 0 ≤ W a) (w : List A) :
    ∀ (x : ℝ), ∀ s ∈ tilesFrom W x w, x ≤ s.1 ∧ s.1 + W s.2 ≤ x + wsum W w := by
  induction w with
  | nil => intro x s hs; simp [tilesFrom] at hs
  | cons a w ih =>
    intro x s hs
    simp only [tilesFrom, List.mem_cons] at hs
    rcases hs with rfl | hs
    · refine ⟨le_refl _, ?_⟩
      have : 0 ≤ (w.map W).sum := List.sum_nonneg (fun x hx => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; exact hW b)
      simp [wsum]; linarith
    · obtain ⟨h1, h2⟩ := ih (x + W a) s hs
      refine ⟨by linarith [hW a], ?_⟩
      have : wsum W (a :: w) = W a + wsum W w := by simp [wsum]
      rw [this]; linarith

theorem cnt_zero_of_separated (W : A → ℝ) (tu tv : List (ℝ × A)) (c : ℝ)
    (hu : ∀ s ∈ tu, s.1 + W s.2 ≤ c) (hv : ∀ t ∈ tv, c ≤ t.1) (d : ℝ) (b b' : A) :
    cnt W tu tv d b b' = 0 := by
  unfold cnt
  rw [List.sum_eq_zero]
  intro n hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hn
  rw [List.sum_eq_zero]
  intro m hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
  have : ¬ ov W s t := by
    rintro ⟨h1, _⟩
    linarith [hu s hs, hv t ht]
  simp [this]

/-- **Splitting at a balanced cut.** -/
theorem cnt_split (W : A → ℝ) (hW : ∀ a, 0 ≤ W a) (u₁ u₂ v₁ v₂ : List A)
    (hcut : wsum W u₁ = wsum W v₁) (d : ℝ) (b b' : A) :
    cnt W (tilesFrom W 0 (u₁ ++ u₂)) (tilesFrom W 0 (v₁ ++ v₂)) d b b' =
      cnt W (tilesFrom W 0 u₁) (tilesFrom W 0 v₁) d b b' +
        cnt W (tilesFrom W 0 u₂) (tilesFrom W 0 v₂) d b b' := by
  set c := wsum W u₁ with hc
  have hu : tilesFrom W 0 (u₁ ++ u₂) = tilesFrom W 0 u₁ ++ tilesFrom W c u₂ := by
    rw [tilesFrom_append]; simp [hc]
  have hv : tilesFrom W 0 (v₁ ++ v₂) = tilesFrom W 0 v₁ ++ tilesFrom W c v₂ := by
    rw [tilesFrom_append, ← hcut]; simp [hc]
  rw [hu, hv, cnt_append_left, cnt_append_right, cnt_append_right]
  have z1 : cnt W (tilesFrom W 0 u₁) (tilesFrom W c v₂) d b b' = 0 := by
    apply cnt_zero_of_separated W _ _ c
    · intro s hs
      have := (tilesFrom_bounds W hW u₁ 0 s hs).2
      simpa [hc] using this
    · intro t ht
      exact (tilesFrom_bounds W hW v₂ c t ht).1
  have z2 : cnt W (tilesFrom W c u₂) (tilesFrom W 0 v₁) d b b' = 0 := by
    -- tiles of `v₁` lie left of `c`, tiles of `u₂` right of `c`; overlap is symmetric in the bound
    unfold cnt
    rw [List.sum_eq_zero]
    intro n hn
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hn
    rw [List.sum_eq_zero]
    intro m hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
    have hs' := (tilesFrom_bounds W hW u₂ c s hs).1
    have ht' := (tilesFrom_bounds W hW v₁ 0 t ht).2
    have : ¬ ov W s t := by
      rintro ⟨_, h2⟩
      have : wsum W v₁ = c := hcut.symm
      linarith
    simp [this]
  have shiftU : tilesFrom W c u₂ = (tilesFrom W 0 u₂).map (fun t => (c + t.1, t.2)) := by
    simpa using tilesFrom_shift W c u₂ 0
  have shiftV : tilesFrom W c v₂ = (tilesFrom W 0 v₂).map (fun t => (c + t.1, t.2)) := by
    simpa using tilesFrom_shift W c v₂ 0
  rw [z1, z2, shiftU, shiftV, cnt_shift]
  ring

end Foundations.Substitutions.Dynamics.TileAlignment

#print axioms Foundations.Substitutions.Dynamics.TileAlignment.cnt_split
