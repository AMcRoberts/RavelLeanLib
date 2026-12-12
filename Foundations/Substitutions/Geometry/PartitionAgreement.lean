import Foundations.Substitutions.Geometry.IntervalTilingEnumeration

/-! # Two exact tilings that agree on a window have the same indexed tiles near the origin

If two labelled interval partitions have the same tiles meeting the window `[-L, L]`, and the
indexed walks from a common origin tile stay inside the window for indices `|i| ≤ n + 1`, then
their walks agree for `|i| ≤ n`.  Forward steps use that the successor is determined by its left
endpoint, backward steps that the predecessor is determined by its right endpoint. -/
namespace Foundations.Substitutions.Geometry
namespace LabelledIntervalPartition

variable {Label : Type*} [Finite Label] {length : Label → ℝ}

/-- Tiles meeting the window `[-L, L]`. -/
def InWindow (length : Label → ℝ) (L : ℝ) (r : ℝ × Label) : Prop :=
  r.1 ≤ L ∧ -L ≤ r.1 + length r.2

theorem tileAt_zero (P : LabelledIntervalPartition Label length) (o : P.Tile) :
    P.tileAt o 0 = o := by
  unfold tileAt; simp

theorem tileAt_agree (P P' : LabelledIntervalPartition Label length) (L : ℝ)
    (hwin : ∀ r : ℝ × Label, InWindow length L r → (r ∈ P.tiles ↔ r ∈ P'.tiles))
    (o : P.Tile) (o' : P'.Tile) (ho : o.val = o'.val) (n : ℕ)
    (hb : ∀ i : ℤ, |i| ≤ (n : ℤ) + 1 → -L ≤ P.endpointAt o i ∧ P.endpointAt o i ≤ L) :
    ∀ i : ℤ, |i| ≤ (n : ℤ) → (P.tileAt o i).val = (P'.tileAt o' i).val := by
  have hin : ∀ i : ℤ, |i| ≤ (n : ℤ) + 1 → InWindow length L (P.tileAt o i).val := by
    intro i hi
    obtain ⟨h1, h2⟩ := hb i hi
    refine ⟨h2, ?_⟩
    have := P.length_pos (P.tileAt o i).val.2
    change -L ≤ P.endpointAt o i + length (P.labelAt o i)
    unfold labelAt
    linarith
  -- forward
  have fwd : ∀ k : ℕ, (k : ℤ) ≤ n → (P.tileAt o k).val = (P'.tileAt o' k).val := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, tileAt_zero]; exact ho
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hkP : (P.tileAt o (k : ℤ)).val ∈ P'.tiles := by
        rw [← hwin _ (hin k (by rw [abs_of_nonneg (by positivity)]; omega))]
        exact (P.tileAt o k).property
      have hnext : (P.tileAt o ((k : ℤ) + 1)).val ∈ P'.tiles := by
        rw [← hwin _ (hin ((k : ℤ) + 1) (by rw [abs_of_nonneg (by positivity)]; omega))]
        exact (P.tileAt o _).property
      have hP' : P'.tileAt o' ((k : ℤ) + 1) = P'.nextTile (P'.tileAt o' k) := P'.tileAt_step o' k
      have hP : P.tileAt o ((k : ℤ) + 1) = P.nextTile (P.tileAt o k) := P.tileAt_step o k
      have hleftP : (P.tileAt o ((k : ℤ) + 1)).val.1 =
          (P.tileAt o k).val.1 + length (P.tileAt o k).val.2 := by
        rw [hP]; exact P.nextTile_left _
      have hleftP' : (P'.tileAt o' ((k : ℤ) + 1)).val.1 =
          (P'.tileAt o' k).val.1 + length (P'.tileAt o' k).val.2 := by
        rw [hP']; exact P'.nextTile_left _
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      have heq : (⟨(P.tileAt o ((k : ℤ) + 1)).val, hnext⟩ : P'.Tile) =
          P'.tileAt o' ((k : ℤ) + 1) := by
        apply P'.tile_eq_of_left_eq
        change (P.tileAt o ((k : ℤ) + 1)).val.1 = _
        rw [hleftP, hleftP', ih']
      exact congrArg Subtype.val heq
  -- backward
  have bwd : ∀ k : ℕ, (k : ℤ) ≤ n → (P.tileAt o (-(k : ℤ))).val = (P'.tileAt o' (-(k : ℤ))).val := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, neg_zero, tileAt_zero]; exact ho
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hcast : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
      rw [hcast]
      have hi : |(-(k : ℤ) - 1)| ≤ (n : ℤ) + 1 := by
        rw [abs_le]; constructor <;> omega
      have hmem : (P.tileAt o (-(k : ℤ) - 1)).val ∈ P'.tiles := by
        rw [← hwin _ (hin _ hi)]
        exact (P.tileAt o _).property
      have hstepP : P.tileAt o (-(k : ℤ) - 1 + 1) = P.nextTile (P.tileAt o (-(k : ℤ) - 1)) :=
        P.tileAt_step o _
      have hstepP' : P'.tileAt o' (-(k : ℤ) - 1 + 1) = P'.nextTile (P'.tileAt o' (-(k : ℤ) - 1)) :=
        P'.tileAt_step o' _
      have e1 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [e1] at hstepP hstepP'
      have hL := P.nextTile_left (P.tileAt o (-(k : ℤ) - 1))
      have hL' := P'.nextTile_left (P'.tileAt o' (-(k : ℤ) - 1))
      rw [← hstepP] at hL
      rw [← hstepP'] at hL'
      have heq : (⟨(P.tileAt o (-(k : ℤ) - 1)).val, hmem⟩ : P'.Tile) =
          P'.tileAt o' (-(k : ℤ) - 1) := by
        apply P'.tile_eq_of_right_eq
        change (P.tileAt o (-(k : ℤ) - 1)).val.1 + length (P.tileAt o (-(k : ℤ) - 1)).val.2 = _
        rw [← hL, ← hL', ih']
      exact congrArg Subtype.val heq
  intro i hi
  rcases Int.eq_nat_or_neg i with ⟨k, rfl | rfl⟩
  · exact fwd k (by rwa [abs_of_nonneg (by positivity)] at hi)
  · exact bwd k (by rwa [abs_neg, abs_of_nonneg (by positivity)] at hi)

end LabelledIntervalPartition
end Foundations.Substitutions.Geometry
