import Foundations.Substitutions.Dynamics.PisotPrimitive

/-!
# Aligned trap nodes reduce to periodic first (last) letters

`f(x)` = first letter of `σ(x)`, `g(x)` = last letter.  A left-aligned trap node `(a, b, 0)` has
the left-aligned child `(f a, f b, 0)`; non-coincidence forces `f a ≠ f b`.  Iterating, every
left-aligned trap node yields one on two distinct `f`-periodic letters.  Hence if `f` has a single
periodic point there are no left-aligned trap nodes, and then every trap region is free of
common cuts (`trap_cutFree_of_unique_periodic`), extending `proper_trap_cutFree` from constant
`f` to any `f` with one periodic point; likewise on the right with `g`.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- Nonempty images (e.g. from `det ≠ 0`). -/
def NonEmptyImages : Prop := ∀ a, σ.img a ≠ []

/-- First letter of `σ(x)`. -/
def firstLetter (hne : σ.NonEmptyImages) (x : Fin n) : Fin n := (σ.img x).head (hne x)

/-- Last letter of `σ(x)`. -/
def lastLetter (hne : σ.NonEmptyImages) (x : Fin n) : Fin n := (σ.img x).getLast (hne x)

/-- `f` has a single periodic point. -/
def UniquePeriodic (f : Fin n → Fin n) : Prop :=
  ∀ c d : Fin n, (∃ L, 0 < L ∧ f^[L] c = c) → (∃ L, 0 < L ∧ f^[L] d = d) → c = d

theorem left_aligned_child {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hne : σ.NonEmptyImages) (a b : Fin n) :
    σ.IsChild β ℓ (a, b, 0) (σ.firstLetter hne a, σ.firstLetter hne b, 0) := by
  have ha := List.length_pos_of_ne_nil (hne a)
  have hb := List.length_pos_of_ne_nil (hne b)
  refine ⟨0, 0, ha, hb, ?_, ⟨hℓ.1 _, by simp only; linarith [hℓ.1 (σ.firstLetter hne b)]⟩⟩
  simp [firstLetter, List.head_eq_getElem, pos_zero]

theorem right_aligned_child {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hne : σ.NonEmptyImages) (x y : Fin n) (u : ℝ) (hra : u + ℓ y = ℓ x) :
    σ.IsChild β ℓ (x, y, u) (σ.lastLetter hne x, σ.lastLetter hne y,
      ℓ (σ.lastLetter hne x) - ℓ (σ.lastLetter hne y)) := by
  have hlast : ∀ a, ∃ hj : (σ.img a).length - 1 < (σ.img a).length,
      (σ.img a)[(σ.img a).length - 1] = σ.lastLetter hne a ∧
      pos ℓ (σ.img a) ((σ.img a).length - 1) = β * ℓ a - ℓ (σ.lastLetter hne a) := by
    intro a
    have hpos := List.length_pos_of_ne_nil (hne a)
    have hlt : (σ.img a).length - 1 < (σ.img a).length := by omega
    have he : (σ.img a)[(σ.img a).length - 1] = σ.lastLetter hne a := by
      simp [lastLetter, List.getLast_eq_getElem]
    refine ⟨hlt, he, ?_⟩
    have hs := pos_succ ℓ (σ.img a) _ hlt
    rw [Nat.sub_add_cancel hpos, pos_length, σ.len_img hℓ, he] at hs
    linarith
  obtain ⟨hj, hje, hjp⟩ := hlast x
  obtain ⟨hk, hke, hkp⟩ := hlast y
  refine ⟨_, _, hj, hk, ?_, ⟨by simp only; linarith [hℓ.1 (σ.lastLetter hne y)],
    by simp only; linarith [hℓ.1 (σ.lastLetter hne x)]⟩⟩
  rw [hje, hke, hkp, hjp]
  congr 2
  have : β * u = β * ℓ x - β * ℓ y := by rw [← hra]; ring
  linarith

/-- Eventually periodic: some iterate of every point is periodic. -/
theorem exists_periodic_iterate (f : Fin n → Fin n) (x : Fin n) :
    ∃ m, ∃ L, 0 < L ∧ f^[L] (f^[m] x) = f^[m] x := by
  obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (t := Set.univ)
    (f := fun k : ℕ => f^[k] x) (fun _ => Set.mem_univ _) Set.finite_univ
  refine ⟨i, j - i, by omega, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  exact he.symm

theorem periodic_iterate_periodic (f : Fin n → Fin n) {y : Fin n} {L : ℕ}
    (hy : f^[L] y = y) (r : ℕ) : f^[L] (f^[r] y) = f^[r] y := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hy]

/-- **Left-aligned trap nodes reduce to periodic first letters.** -/
theorem aligned_periodic {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hne : σ.NonEmptyImages) (T : Set (Overlap n))
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hNC : ∀ o ∈ T, ¬ coincident o)
    (a b : Fin n) (hab : (a, b, (0 : ℝ)) ∈ T) :
    ∃ c d, c ≠ d ∧ (∃ L, 0 < L ∧ (σ.firstLetter hne)^[L] c = c) ∧
      (∃ L, 0 < L ∧ (σ.firstLetter hne)^[L] d = d) ∧ (c, d, (0 : ℝ)) ∈ T := by
  set f := σ.firstLetter hne
  have hiter : ∀ m, (f^[m] a, f^[m] b, (0 : ℝ)) ∈ T := by
    intro m
    induction m with
    | zero => simpa using hab
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hT _ ih _ (σ.left_aligned_child hℓ hne _ _)
  obtain ⟨ma, La, hLa, hpa⟩ := exists_periodic_iterate f a
  obtain ⟨mb, Lb, hLb, hpb⟩ := exists_periodic_iterate f b
  refine ⟨f^[ma + mb] a, f^[ma + mb] b, ?_, ⟨La, hLa, ?_⟩, ⟨Lb, hLb, ?_⟩, hiter _⟩
  · intro h
    exact hNC _ (hiter (ma + mb)) ⟨h, rfl⟩
  · rw [add_comm, Function.iterate_add_apply]; exact periodic_iterate_periodic f hpa mb
  · rw [Function.iterate_add_apply]; exact periodic_iterate_periodic f hpb ma

/-- **Right-aligned trap nodes reduce to periodic last letters.** -/
theorem right_aligned_periodic {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hne : σ.NonEmptyImages) (T : Set (Overlap n))
    (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) (hNC : ∀ o ∈ T, ¬ coincident o)
    (o : Overlap n) (ho : o ∈ T) (hra : o.2.2 + ℓ o.2.1 = ℓ o.1) :
    ∃ c d, c ≠ d ∧ (∃ L, 0 < L ∧ (σ.lastLetter hne)^[L] c = c) ∧
      (∃ L, 0 < L ∧ (σ.lastLetter hne)^[L] d = d) ∧ (c, d, ℓ c - ℓ d) ∈ T := by
  set g := σ.lastLetter hne
  have hiter : ∀ m, (g^[m] o.1, g^[m] o.2.1, ℓ (g^[m] o.1) - ℓ (g^[m] o.2.1)) ∈ T ∨
      (m = 0 ∧ True) := by
    intro m
    induction m with
    | zero => exact Or.inr ⟨rfl, trivial⟩
    | succ m ih =>
      left
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases ih with ih | ⟨rfl, -⟩
      · exact hT _ ih _ (σ.right_aligned_child hℓ hne _ _ _ (by ring))
      · exact hT _ ho _ (σ.right_aligned_child hℓ hne o.1 o.2.1 o.2.2 hra)
  have hmem : ∀ m, (g^[m + 1] o.1, g^[m + 1] o.2.1,
      ℓ (g^[m + 1] o.1) - ℓ (g^[m + 1] o.2.1)) ∈ T := by
    intro m
    rcases hiter (m + 1) with h | ⟨h, -⟩
    · exact h
    · omega
  obtain ⟨ma, La, hLa, hpa⟩ := exists_periodic_iterate g o.1
  obtain ⟨mb, Lb, hLb, hpb⟩ := exists_periodic_iterate g o.2.1
  refine ⟨g^[ma + mb + 1] o.1, g^[ma + mb + 1] o.2.1, ?_, ⟨La, hLa, ?_⟩, ⟨Lb, hLb, ?_⟩,
    hmem _⟩
  · intro h
    exact hNC _ (hmem (ma + mb)) ⟨h, by rw [h]; ring⟩
  · rw [show ma + mb + 1 = (mb + 1) + ma by omega, Function.iterate_add_apply]
    exact periodic_iterate_periodic g hpa _
  · rw [show ma + mb + 1 = (ma + 1) + mb by omega, Function.iterate_add_apply]
    exact periodic_iterate_periodic g hpb _

/-- **A unique periodic first letter makes every trap region cut-free.** -/
theorem trap_cutFree_of_unique_periodic {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hβ : 0 < β) (hne : σ.NonEmptyImages)
    (hf : UniquePeriodic (σ.firstLetter hne))
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hNC : ∀ o ∈ T, ¬ coincident o) (o : Overlap n) (ho : o ∈ T) (m i k : ℕ)
    (hi : i + 1 < (σ.iter m o.1).length) (hk : k + 1 < (σ.iter m o.2.1).length) :
    pos ℓ (σ.iter m o.1) (i + 1) ≠ β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) (k + 1) := by
  intro hcut
  have hal := σ.aligned_node_of_common_cut hℓ hβ T hT o ho m (i + 1) (k + 1) hi hk hcut
  obtain ⟨c, d, hcd, hc, hd, -⟩ := σ.aligned_periodic hℓ hne T hT hNC _ _ hal
  exact hcd (hf c d hc hd)

/-- No left-aligned nodes at all when the first-letter map has a single periodic point. -/
theorem no_aligned_of_unique_periodic {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hne : σ.NonEmptyImages) (hf : UniquePeriodic (σ.firstLetter hne))
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hNC : ∀ o ∈ T, ¬ coincident o) (a b : Fin n) : (a, b, (0 : ℝ)) ∉ T := by
  intro hab
  obtain ⟨c, d, hcd, hc, hd, -⟩ := σ.aligned_periodic hℓ hne T hT hNC a b hab
  exact hcd (hf c d hc hd)

/-- **A unique periodic last letter also makes every trap region cut-free**: an interior common
cut gives a right-aligned node, hence two distinct `g`-periodic letters. -/
theorem trap_cutFree_of_unique_periodic_last {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ)
    (hβ : 0 < β) (hne : σ.NonEmptyImages)
    (hg : UniquePeriodic (σ.lastLetter hne))
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (hNC : ∀ o ∈ T, ¬ coincident o) (o : Overlap n) (ho : o ∈ T) (m i k : ℕ)
    (hi : i + 1 < (σ.iter m o.1).length) (hk : k + 1 < (σ.iter m o.2.1).length) :
    pos ℓ (σ.iter m o.1) (i + 1) ≠ β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) (k + 1) := by
  intro hcut
  obtain ⟨u', hu', hra⟩ := σ.right_aligned_node_of_common_cut hℓ hβ T hT o ho m i k
    (by omega) (by omega) hcut
  obtain ⟨c, d, hcd, hc, hd, -⟩ := σ.right_aligned_periodic hℓ hne T hT hNC _ hu' hra
  exact hcd (hg c d hc hd)

end Subst

end PisotSpec
