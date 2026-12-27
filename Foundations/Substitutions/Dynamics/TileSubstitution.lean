import Foundations.Substitutions.Dynamics.TileAlignment

/-!
# Alignments of substituted words are alignments of parents with a pair of child tiles

Let `σ` expand tile lengths by `lam > 0` (`wsum (σ a) = lam * W a`).  A tile of `σ u` is a child
`(lam * p + q, b)` of a tile `(p, a)` of `u`, where `(q, b)` ranges over the tiles of `σ a`, and every
child lies inside the scaled parent.  Hence two overlapping children have overlapping parents, and

  `cnt (σ u) (σ v) κ = Σ_{(s,t) overlapping parents} cnt (children s) (children t) κ`.

This is the counting form of the neighbor-graph step (edge pair `(e,e')` ↔ pair of child tiles).
-/

namespace Foundations.Substitutions.Dynamics.TileAlignment

open Classical

variable {A : Type*}

/-- Children of a parent tile, in the coordinates of the substituted row. -/
noncomputable def children (W : A → ℝ) (σ : A → List A) (lam : ℝ) (s : ℝ × A) : List (ℝ × A) :=
  (tilesFrom W 0 (σ s.2)).map fun q => (lam * s.1 + q.1, q.2)

theorem tilesFrom_flatMap (W : A → ℝ) (σ : A → List A) (lam : ℝ)
    (hexp : ∀ a, wsum W (σ a) = lam * W a) (u : List A) :
    ∀ x, tilesFrom W (lam * x) (u.flatMap σ) =
      (tilesFrom W x u).flatMap (children W σ lam) := by
  induction u with
  | nil => intro x; simp [tilesFrom]
  | cons a w ih =>
    intro x
    simp only [List.flatMap_cons, tilesFrom, List.cons_append, children]
    rw [tilesFrom_append, hexp a, show lam * x + lam * W a = lam * (x + W a) by ring, ih]
    congr 1
    have := tilesFrom_shift W (lam * x) (σ a) 0
    simpa using this

theorem cnt_flatMap_left (W : A → ℝ) (f : ℝ × A → List (ℝ × A)) (T S : List (ℝ × A))
    (d : ℝ) (b b' : A) :
    cnt W (T.flatMap f) S d b b' = (T.map fun s => cnt W (f s) S d b b').sum := by
  induction T with
  | nil => simp [cnt]
  | cons s T ih => simp [List.flatMap_cons, cnt_append_left, ih]

theorem cnt_flatMap_right (W : A → ℝ) (g : ℝ × A → List (ℝ × A)) (T S : List (ℝ × A))
    (d : ℝ) (b b' : A) :
    cnt W T (S.flatMap g) d b b' = (S.map fun t => cnt W T (g t) d b b').sum := by
  induction S with
  | nil =>
    simp only [List.flatMap_nil, List.map_nil, List.sum_nil]
    unfold cnt
    simp
  | cons t S ih => simp [List.flatMap_cons, cnt_append_right, ih]

/-- Children lie inside the scaled parent. -/
theorem children_bounds (W : A → ℝ) (hW : ∀ a, 0 ≤ W a) (σ : A → List A) (lam : ℝ)
    (hexp : ∀ a, wsum W (σ a) = lam * W a) (s : ℝ × A) :
    ∀ c ∈ children W σ lam s, lam * s.1 ≤ c.1 ∧ c.1 + W c.2 ≤ lam * s.1 + lam * W s.2 := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
  obtain ⟨h1, h2⟩ := tilesFrom_bounds W hW (σ s.2) 0 q hq
  rw [hexp s.2] at h2
  constructor <;> simp <;> linarith

/-- If the parents do not overlap, no pair of children overlaps. -/
theorem cnt_children_zero (W : A → ℝ) (hW : ∀ a, 0 ≤ W a) (σ : A → List A) (lam : ℝ)
    (hlam : 0 < lam) (hexp : ∀ a, wsum W (σ a) = lam * W a) (s t : ℝ × A) (hn : ¬ ov W s t)
    (d : ℝ) (b b' : A) :
    cnt W (children W σ lam s) (children W σ lam t) d b b' = 0 := by
  unfold cnt
  rw [List.sum_eq_zero]
  intro n hn'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn'
  rw [List.sum_eq_zero]
  intro m hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have : ¬ ov W c e := by
    rintro ⟨h1, h2⟩
    obtain ⟨c1, c2⟩ := children_bounds W hW σ lam hexp s c hc
    obtain ⟨e1, e2⟩ := children_bounds W hW σ lam hexp t e he
    apply hn
    constructor
    · -- t.1 < s.1 + W s.2
      have : lam * t.1 < lam * (s.1 + W s.2) := by linear_combination e1 + h1 + c2
      exact lt_of_mul_lt_mul_left this hlam.le
    · have : lam * s.1 < lam * (t.1 + W t.2) := by linear_combination c1 + h2 + e2
      exact lt_of_mul_lt_mul_left this hlam.le
  simp [this]

/-- **Child–parent counting.** -/
theorem cnt_substituted (W : A → ℝ) (hW : ∀ a, 0 ≤ W a) (σ : A → List A) (lam : ℝ)
    (hlam : 0 < lam) (hexp : ∀ a, wsum W (σ a) = lam * W a) (u v : List A)
    (d : ℝ) (b b' : A) :
    cnt W (tilesFrom W 0 (u.flatMap σ)) (tilesFrom W 0 (v.flatMap σ)) d b b' =
      ((tilesFrom W 0 u).map fun s => ((tilesFrom W 0 v).map fun t =>
        if ov W s t then cnt W (children W σ lam s) (children W σ lam t) d b b' else 0).sum).sum := by
  have e1 := tilesFrom_flatMap W σ lam hexp u 0
  have e2 := tilesFrom_flatMap W σ lam hexp v 0
  simp only [mul_zero] at e1 e2
  rw [e1, e2, cnt_flatMap_left]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [cnt_flatMap_right]
  congr 1
  apply List.map_congr_left
  intro t _
  by_cases h : ov W s t
  · simp [h]
  · simp [h, cnt_children_zero W hW σ lam hlam hexp s t h]

end Foundations.Substitutions.Dynamics.TileAlignment

#print axioms Foundations.Substitutions.Dynamics.TileAlignment.cnt_substituted
