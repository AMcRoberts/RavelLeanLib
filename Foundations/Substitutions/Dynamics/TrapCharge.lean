import Foundations.Substitutions.Dynamics.PisotCarrier

/-!
# Charges on traps, and why irreducible substitutions cannot carry them

A *letter charge* on a set `T` of overlaps is a function `h` on letters and `ζ ≠ 0` with
`h(c.x) - h(c.y) = ζ (h(o.x) - h(o.y))` for every child `c ∈ T` of `o ∈ T`.

Main result (`letter_charge_vanishes`): if `Λ` is injective on `ℤⁿ` (irreducible case) and
`σ` is primitive, every letter charge on a child-closed overlap set vanishes.

Word geometry first: positions of tiles in substituted words.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ}

/-- Total length of a word. -/
noncomputable def len (ℓ : Fin n → ℝ) (w : List (Fin n)) : ℝ := (w.map ℓ).sum

theorem pos_zero (ℓ : Fin n → ℝ) (w : List (Fin n)) : pos ℓ w 0 = 0 := by simp [pos]

theorem pos_length (ℓ : Fin n → ℝ) (w : List (Fin n)) : pos ℓ w w.length = len ℓ w := by
  simp [pos, len]

theorem pos_succ (ℓ : Fin n → ℝ) (w : List (Fin n)) (i : ℕ) (hi : i < w.length) :
    pos ℓ w (i + 1) = pos ℓ w i + ℓ w[i] := by
  unfold pos
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hi]
  simp

theorem pos_append_le (ℓ : Fin n → ℝ) (u v : List (Fin n)) (t : ℕ) (ht : t ≤ u.length) :
    pos ℓ (u ++ v) t = pos ℓ u t := by
  simp [pos, List.take_append_of_le_length ht]

theorem pos_append_ge (ℓ : Fin n → ℝ) (u v : List (Fin n)) (t : ℕ) (ht : u.length ≤ t) :
    pos ℓ (u ++ v) t = len ℓ u + pos ℓ v (t - u.length) := by
  simp [pos, len, List.take_append, List.take_of_length_le ht]

theorem pos_mono (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n)) {i j : ℕ}
    (hij : i ≤ j) : pos ℓ w i ≤ pos ℓ w j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    by_cases hj : j < w.length
    · rw [pos_succ ℓ w j hj]; linarith [hpos w[j]]
    · have : pos ℓ w (j + 1) = pos ℓ w j := by
        simp [pos, List.take_of_length_le (by omega : w.length ≤ j + 1),
          List.take_of_length_le (by omega : w.length ≤ j)]
      rw [this]; exact ih

theorem pos_strictMono (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ w.length) : pos ℓ w i < pos ℓ w j := by
  have h1 := pos_succ ℓ w i (by omega)
  have h2 := pos_mono ℓ hpos w (Nat.succ_le_of_lt hij)
  linarith [hpos w[i]]

theorem pos_le_len (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n)) (i : ℕ) :
    pos ℓ w i ≤ len ℓ w := by
  by_cases hi : i ≤ w.length
  · rw [← pos_length]; exact pos_mono ℓ hpos w hi
  · simp [pos, len, List.take_of_length_le (by omega : w.length ≤ i)]

theorem pos_nonneg (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n)) (i : ℕ) :
    0 ≤ pos ℓ w i := by
  rw [← pos_zero ℓ w]; exact pos_mono ℓ hpos w (Nat.zero_le _)

/-- Point location: a point between two cuts lies in a tile between them. -/
theorem exists_tile_of_mem (ℓ : Fin n → ℝ) (hpos : ∀ a, 0 < ℓ a) (w : List (Fin n))
    {k₁ k₂ : ℕ} {t : ℝ} (h1 : pos ℓ w k₁ ≤ t) (h2 : t < pos ℓ w k₂) :
    ∃ k, k₁ ≤ k ∧ k < k₂ ∧ pos ℓ w k ≤ t ∧ t < pos ℓ w (k + 1) := by
  classical
  have hk12 : k₁ < k₂ := by
    by_contra hc
    exact absurd (lt_of_le_of_lt h1 h2) (not_lt.2 (pos_mono ℓ hpos w (not_lt.1 hc)))
  have hex : ∃ m, t < pos ℓ w (k₁ + m + 1) := by
    refine ⟨k₂ - k₁ - 1, ?_⟩
    rw [show k₁ + (k₂ - k₁ - 1) + 1 = k₂ by omega]; exact h2
  let m := Nat.find hex
  have hm : t < pos ℓ w (k₁ + m + 1) := Nat.find_spec hex
  have hmin : ∀ m' < m, ¬ t < pos ℓ w (k₁ + m' + 1) := fun m' h => Nat.find_min hex h
  have hk : k₁ + m < k₂ := by
    by_contra hc
    have : k₂ - k₁ - 1 < m := by omega
    exact hmin _ this (by rw [show k₁ + (k₂ - k₁ - 1) + 1 = k₂ by omega]; exact h2)
  refine ⟨k₁ + m, by omega, hk, ?_, hm⟩
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · simpa [h0] using h1
  · have := hmin (m - 1) (by omega)
    rw [show k₁ + (m - 1) + 1 = k₁ + m by omega] at this
    exact not_lt.1 this

/-! ## Substituted words -/

/-- If each `f b` has total length `λ ℓ_b`, the flattened word has total length `λ · len`. -/
theorem len_flatMap (ℓ : Fin n → ℝ) (f : Fin n → List (Fin n)) (lam : ℝ)
    (hf : ∀ b, len ℓ (f b) = lam * ℓ b) (w : List (Fin n)) :
    len ℓ (w.flatMap f) = lam * len ℓ w := by
  induction w with
  | nil => simp [len]
  | cons a w ih =>
    simp only [List.flatMap_cons]
    have : len ℓ (f a ++ w.flatMap f) = len ℓ (f a) + len ℓ (w.flatMap f) := by
      simp [len]
    rw [this, ih, hf]; simp [len]; ring

/-- Every tile of `w.flatMap f` is the `j`-th tile of the block of some tile `i` of `w`. -/
theorem flatMap_tile (ℓ : Fin n → ℝ) (f : Fin n → List (Fin n)) (lam : ℝ)
    (hf : ∀ b, len ℓ (f b) = lam * ℓ b) (w : List (Fin n)) (t : ℕ)
    (ht : t < (w.flatMap f).length) :
    ∃ i j, ∃ hi : i < w.length, ∃ hj : j < (f w[i]).length,
      (w.flatMap f)[t] = (f w[i])[j] ∧
        pos ℓ (w.flatMap f) t = lam * pos ℓ w i + pos ℓ (f w[i]) j := by
  induction w generalizing t with
  | nil => simp at ht
  | cons a w ih =>
    simp only [List.flatMap_cons] at ht ⊢
    by_cases hta : t < (f a).length
    · refine ⟨0, t, by simp, by simpa using hta, ?_, ?_⟩
      · simp [List.getElem_append_left hta]
      · rw [pos_append_le ℓ _ _ t hta.le]; simp [pos_zero]
    · have ht' : t - (f a).length < (w.flatMap f).length := by
        simp only [List.length_append] at ht; omega
      obtain ⟨i, j, hi, hj, he, hp⟩ := ih (t - (f a).length) ht'
      refine ⟨i + 1, j, by simpa using hi, by simpa using hj, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]; simpa using he
      · rw [pos_append_ge ℓ _ _ t (by omega), hp, hf]
        have : pos ℓ (a :: w) (i + 1) = ℓ a + pos ℓ w i := by simp [pos]
        rw [this]; simp; ring

/-- Conversely every `j`-th tile of the block of tile `i` occurs in `w.flatMap f`. -/
theorem flatMap_tile_mk (ℓ : Fin n → ℝ) (f : Fin n → List (Fin n)) (lam : ℝ)
    (hf : ∀ b, len ℓ (f b) = lam * ℓ b) (w : List (Fin n)) (i j : ℕ) (hi : i < w.length)
    (hj : j < (f w[i]).length) :
    ∃ t, ∃ ht : t < (w.flatMap f).length,
      (w.flatMap f)[t] = (f w[i])[j] ∧
        pos ℓ (w.flatMap f) t = lam * pos ℓ w i + pos ℓ (f w[i]) j := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a w ih =>
    simp only [List.flatMap_cons]
    rcases i with _ | i
    · refine ⟨j, by simp only [List.length_append]; simp at hj; omega, ?_, ?_⟩
      · simp at hj ⊢; rw [List.getElem_append_left hj]
      · simp at hj; rw [pos_append_le ℓ _ _ j hj.le]; simp [pos_zero]
    · obtain ⟨t, ht, he, hp⟩ := ih i (by simpa using hi) (by simpa using hj)
      refine ⟨(f a).length + t, by simp only [List.length_append]; omega, ?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]; simpa using he
      · rw [pos_append_ge ℓ _ _ _ (by omega), Nat.add_sub_cancel_left, hp, hf]
        have : pos ℓ (a :: w) (i + 1) = ℓ a + pos ℓ w i := by simp [pos]
        simp only [List.getElem_cons_succ]; rw [this]; ring

/-- Length is the `ℓ`-weighted letter count. -/
theorem len_eq_count (ℓ : Fin n → ℝ) (w : List (Fin n)) :
    len ℓ w = ∑ a, ℓ a * (w.count a : ℝ) := by
  induction w with
  | nil => simp [len]
  | cons b w ih =>
    have : len ℓ (b :: w) = ℓ b + len ℓ w := by simp [len]
    rw [this, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring

theorem pos_eq_count (ℓ : Fin n → ℝ) (w : List (Fin n)) (i : ℕ) :
    pos ℓ w i = ∑ a, ℓ a * ((w.take i).count a : ℝ) := by
  rw [← len_eq_count]; rfl

variable (σ : Subst n)

theorem len_img {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (b : Fin n) :
    len ℓ (σ.img b) = β * ℓ b := by
  rw [len_eq_count, mul_comm, hℓ.2 b]
  simp [mat]

theorem iter_succ (k : ℕ) (a : Fin n) : σ.iter (k + 1) a = (σ.iter k a).flatMap σ.img := rfl

theorem len_iter {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (k : ℕ) (a : Fin n) :
    len ℓ (σ.iter k a) = β ^ k * ℓ a := by
  induction k with
  | zero => simp [iter, len]
  | succ k ih => rw [iter_succ, len_flatMap ℓ σ.img β (σ.len_img hℓ), ih]; ring

theorem iter_add (k p : ℕ) (a : Fin n) :
    σ.iter (k + p) a = (σ.iter k a).flatMap (σ.iter p) := by
  induction p with
  | zero => simp [iter]
  | succ p ih =>
    rw [← add_assoc, iter_succ, ih, List.flatMap_assoc]
    rfl

theorem img_tile_bounds {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (a : Fin n) (j : ℕ)
    (hj : j < (σ.img a).length) :
    0 ≤ pos ℓ (σ.img a) j ∧ pos ℓ (σ.img a) j + ℓ (σ.img a)[j] ≤ β * ℓ a := by
  refine ⟨pos_nonneg ℓ hℓ.1 _ _, ?_⟩
  rw [← pos_succ ℓ _ j hj, ← σ.len_img hℓ]
  exact pos_le_len ℓ hℓ.1 _ _

/-! ## Descendants of an overlap in a child-closed set -/

/-- **Descendants.**  In a child-closed set `T` carrying a cocycle `Q` with
`Q c = ζ Q o` along children, every positively overlapping tile pair of `σᵐ(x)` (at `0`) and
`σᵐ(y)` (at `βᵐ u`) is in `T` and carries `Q = ζᵐ Q(x,y,u)`. -/
theorem descendant {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (Q : Overlap n → ℂ) (ζ : ℂ) (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → Q c = ζ * Q o)
    (o : Overlap n) (ho : o ∈ T) (m : ℕ) (i k : ℕ) (hi : i < (σ.iter m o.1).length)
    (hk : k < (σ.iter m o.2.1).length)
    (hov : IsOverlap ℓ ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i)) :
    ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i) ∈ T ∧
    Q ((σ.iter m o.1)[i], (σ.iter m o.2.1)[k],
      β ^ m * o.2.2 + pos ℓ (σ.iter m o.2.1) k - pos ℓ (σ.iter m o.1) i) = ζ ^ m * Q o := by
  induction m generalizing i k with
  | zero =>
    have hi0 : i = 0 := by simpa [iter] using hi
    have hk0 : k = 0 := by simpa [iter] using hk
    subst hi0; subst hk0
    simp only [iter, pow_zero, one_mul, pos_zero, add_zero, sub_zero, List.getElem_cons_zero]
    exact ⟨ho, by simp⟩
  | succ m ih =>
    obtain ⟨i₀, j, hi₀, hj, hxe, hxp⟩ := flatMap_tile ℓ σ.img β (σ.len_img hℓ) _ i hi
    obtain ⟨k₀, j₂, hk₀, hj₂, hye, hyp⟩ := flatMap_tile ℓ σ.img β (σ.len_img hℓ) _ k hk
    set X := σ.iter m o.1
    set Y := σ.iter m o.2.1
    set U := β ^ m * o.2.2 + pos ℓ Y k₀ - pos ℓ X i₀ with hU
    have hc : (σ.iter (m + 1) o.1)[i] = (σ.img X[i₀])[j] := hxe
    have hd : (σ.iter (m + 1) o.2.1)[k] = (σ.img Y[k₀])[j₂] := hye
    have hu : β ^ (m + 1) * o.2.2 + pos ℓ (σ.iter (m + 1) o.2.1) k - pos ℓ (σ.iter (m + 1) o.1) i
        = β * U + pos ℓ (σ.img Y[k₀]) j₂ - pos ℓ (σ.img X[i₀]) j := by
      rw [show pos ℓ (σ.iter (m + 1) o.2.1) k = β * pos ℓ Y k₀ + pos ℓ (σ.img Y[k₀]) j₂ from hyp,
        show pos ℓ (σ.iter (m + 1) o.1) i = β * pos ℓ X i₀ + pos ℓ (σ.img X[i₀]) j from hxp, hU]
      ring
    rw [hc, hd, hu] at hov ⊢
    obtain ⟨hx0, hx1⟩ := σ.img_tile_bounds hℓ X[i₀] j hj
    obtain ⟨hy0, hy1⟩ := σ.img_tile_bounds hℓ Y[k₀] j₂ hj₂
    have hpar : IsOverlap ℓ (X[i₀], Y[k₀], U) := by
      obtain ⟨h1, h2⟩ := hov
      constructor
      · have : β * U < β * ℓ X[i₀] := by simp only at h1; linarith
        exact lt_of_mul_lt_mul_left this hβ.le
      · have : β * (-ℓ Y[k₀]) < β * U := by simp only at h2; linarith
        simpa using lt_of_mul_lt_mul_left this hβ.le
    obtain ⟨hmem, hQv⟩ := ih i₀ k₀ hi₀ hk₀ hpar
    have hchild : σ.IsChild β ℓ (X[i₀], Y[k₀], U)
        ((σ.img X[i₀])[j], (σ.img Y[k₀])[j₂], β * U + pos ℓ (σ.img Y[k₀]) j₂ -
          pos ℓ (σ.img X[i₀]) j) :=
      ⟨j, j₂, hj, hj₂, rfl, hov⟩
    refine ⟨hT _ hmem _ hchild, ?_⟩
    rw [hQ _ hmem _ hchild, hQv, pow_succ]
    ring

/-! ## Letter counts in prefixes -/

theorem count_take_succ (l : List (Fin n)) (a : Fin n) (i : ℕ) (hi : i < l.length) :
    (l.take (i + 1)).count a = (l.take i).count a + if a = l[i] then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.count_append]
  by_cases hh : a = l[i]
  · subst hh; simp
  · rw [if_neg hh, List.count_singleton]
    simp [Ne.symm hh]

theorem count_take_mono (l : List (Fin n)) (a : Fin n) {i j : ℕ} (hij : i ≤ j) :
    (l.take i).count a ≤ (l.take j).count a := by
  have : l.take i = (l.take j).take i := by rw [List.take_take, min_eq_left hij]
  rw [this]
  exact List.Sublist.count_le a (List.take_sublist _ _)

theorem exists_of_count_take_lt (l : List (Fin n)) (a : Fin n) {k₁ k₂ : ℕ}
    (h : (l.take k₁).count a < (l.take k₂).count a) :
    ∃ k, k₁ ≤ k ∧ k < k₂ ∧ ∃ hk : k < l.length, l[k] = a := by
  induction k₂ with
  | zero => simp at h
  | succ k₂ ih =>
    by_cases hk : k₂ < l.length
    · rw [count_take_succ l a k₂ hk] at h
      by_cases hla : a = l[k₂]
      · by_cases hle : k₁ ≤ k₂
        · exact ⟨k₂, hle, by omega, hk, hla.symm⟩
        · have hm := count_take_mono l a (show k₂ + 1 ≤ k₁ by omega)
          rw [count_take_succ l a k₂ hk, if_pos hla] at hm
          rw [if_pos hla] at h
          omega
      · simp only [hla, if_false, add_zero] at h
        obtain ⟨k, h1, h2, h3, h4⟩ := ih h
        exact ⟨k, h1, by omega, h3, h4⟩
    · rw [List.take_of_length_le (by omega : l.length ≤ k₂ + 1)] at h
      rw [List.take_of_length_le (by omega : l.length ≤ k₂)] at ih
      obtain ⟨k, h1, h2, h3, h4⟩ := ih h
      exact ⟨k, h1, by omega, h3, h4⟩

/-! ## The word-level charge lemma -/

section WordCharge

variable (ℓ : Fin n → ℝ) (X Y : List (Fin n)) (v : ℝ) (h : Fin n → ℂ) (c : ℂ)

/-- The charge hypothesis on a pair of words: every positively overlapping tile pair has the
same letter-charge difference `c`. -/
def PairCharge : Prop :=
  ∀ i k (hi : i < X.length) (hk : k < Y.length),
    IsOverlap ℓ (X[i], Y[k], v + pos ℓ Y k - pos ℓ X i) → h X[i] - h Y[k] = c

variable {ℓ X Y v h c}

/-- A cut of `X` that is interior to a tile of `Y` does not change the charge of `X`. -/
theorem charge_step (hc : PairCharge ℓ X Y v h c) {i k : ℕ} (hi : i + 1 < X.length)
    (hk : k < Y.length) (h1 : v + pos ℓ Y k < pos ℓ X (i + 1))
    (h2 : pos ℓ X (i + 1) < v + pos ℓ Y (k + 1)) (hpos : ∀ a, 0 < ℓ a) :
    h X[i] = h X[i + 1] := by
  have hs := pos_succ ℓ X i (by omega)
  have hsY := pos_succ ℓ Y k hk
  have e1 := hc i k (by omega) hk ⟨by simp only; linarith, by simp only; linarith [hpos X[i]]⟩
  have e2 := hc (i + 1) k hi hk ⟨by simp only; linarith [hpos X[i + 1]], by simp only; linarith⟩
  linear_combination e1 - e2

/-- **Two common cuts kill the charge** when `Λ` is injective on `ℤⁿ`: between consecutive
common cuts the charge of each word is constant, and the two words have the same Parikh
vector, hence share a letter. -/
theorem charge_zero_of_common_cuts (hpos : ∀ a, 0 < ℓ a)
    (hinj : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0)
    (hc : PairCharge ℓ X Y v h c) {i₁ i₂ k₁ k₂ : ℕ} (hi : i₁ < i₂) (hi₂ : i₂ ≤ X.length)
    (hk₂ : k₂ ≤ Y.length)
    (e₁ : pos ℓ X i₁ = v + pos ℓ Y k₁) (e₂ : pos ℓ X i₂ = v + pos ℓ Y k₂) : c = 0 := by
  classical
  -- the first common cut after `i₁`
  have hex : ∃ d, i₁ + 1 + d ≤ i₂ ∧ ∃ k, k ≤ Y.length ∧ pos ℓ X (i₁ + 1 + d) = v + pos ℓ Y k :=
    ⟨i₂ - i₁ - 1, by omega, k₂, hk₂, by rw [show i₁ + 1 + (i₂ - i₁ - 1) = i₂ by omega]; exact e₂⟩
  set d := Nat.find hex with hd
  obtain ⟨hdle, k₃, hk₃, e₃⟩ := Nat.find_spec hex
  have hmin : ∀ d' < d, ¬ (i₁ + 1 + d' ≤ i₂ ∧
      ∃ k, k ≤ Y.length ∧ pos ℓ X (i₁ + 1 + d') = v + pos ℓ Y k) :=
    fun d' h' => Nat.find_min hex h'
  set i₃ := i₁ + 1 + d with hi₃
  have hi₃X : i₃ ≤ X.length := le_trans hdle hi₂
  -- constancy of the `X`-charge on `[i₁, i₃)`
  have hconst : ∀ i (_ : i₁ ≤ i) (_ : i < i₃), h (X[i]'(by omega)) = h (X[i₁]'(by omega)) := by
    intro i hi1 hi3
    induction i, hi1 using Nat.le_induction with
    | base => rfl
    | succ i hi1 ih =>
      rw [← ih (by omega)]
      symm
      have hlt1 : pos ℓ X i₁ < pos ℓ X (i + 1) := pos_strictMono ℓ hpos X (by omega) (by omega)
      have hlt2 : pos ℓ X (i + 1) < pos ℓ X i₃ := pos_strictMono ℓ hpos X (by omega) hi₃X
      have hk13 : pos ℓ Y k₁ ≤ pos ℓ X (i + 1) - v := by linarith
      have hk33 : pos ℓ X (i + 1) - v < pos ℓ Y k₃ := by linarith
      obtain ⟨k, -, hkk, hkl, hkr⟩ := exists_tile_of_mem ℓ hpos Y hk13 hk33
      have hkY : k < Y.length := by
        by_contra hc'
        have := pos_mono ℓ hpos Y (show Y.length ≤ k by omega)
        have := pos_mono ℓ hpos Y hk₃
        have := pos_le_len ℓ hpos Y k₃
        rw [pos_length] at *
        linarith [pos_le_len ℓ hpos Y (k + 1)]
      have hstrict : pos ℓ Y k < pos ℓ X (i + 1) - v := by
        rcases lt_or_eq_of_le hkl with hl | he
        · exact hl
        · exfalso
          exact hmin (i - i₁) (by omega) ⟨by omega, k, hkY.le, by
            rw [show i₁ + 1 + (i - i₁) = i + 1 by omega]; linarith⟩
      exact charge_step hc (by omega) hkY (by linarith) (by linarith) hpos
  -- equal Parikh vectors between the two common cuts
  let δ : Fin n → ℤ := fun a =>
    ((X.take i₃).count a : ℤ) - (X.take i₁).count a - ((Y.take k₃).count a - (Y.take k₁).count a)
  have hδ : δ = 0 := by
    apply hinj
    have := congrArg₂ (· - ·) e₃ e₁
    simp only [pos_eq_count] at this
    simp only [δ, Int.cast_sub, Int.cast_natCast, mul_sub, Finset.sum_sub_distrib]
    linarith
  -- the first letter of `X` after the cut occurs in `Y` between the cuts
  set a := (X[i₁]'(by omega)) with ha
  have hcountX : (X.take i₁).count a < (X.take i₃).count a := by
    have h1 := count_take_succ X a i₁ (by omega)
    rw [if_pos rfl] at h1
    have h2 := count_take_mono X a (show i₁ + 1 ≤ i₃ by omega)
    omega
  have hcountY : (Y.take k₁).count a < (Y.take k₃).count a := by
    have := congrFun hδ a
    simp only [δ, Pi.zero_apply] at this
    omega
  obtain ⟨k, hk1, hk3, hkY, hYk⟩ := exists_of_count_take_lt Y a hcountY
  -- the `Y`-tile `k` overlaps some `X`-tile between the cuts
  have hp1 : pos ℓ Y k₁ ≤ pos ℓ Y k := pos_mono ℓ hpos Y hk1
  have hp3 : pos ℓ Y k < pos ℓ Y k₃ := pos_strictMono ℓ hpos Y hk3 hk₃
  obtain ⟨i, hii1, hii3, hil, hir⟩ := exists_tile_of_mem ℓ hpos X
    (show pos ℓ X i₁ ≤ v + pos ℓ Y k by linarith) (show v + pos ℓ Y k < pos ℓ X i₃ by linarith)
  have hiX : i < X.length := by omega
  have hsX := pos_succ ℓ X i hiX
  have hov := hc i k hiX hkY ⟨by simp only; linarith, by simp only; linarith [hpos Y[k]]⟩
  rw [hconst i hii1 hii3, hYk, sub_self] at hov
  exact hov.symm

end WordCharge

/-- Every window of length `W` inside `X` contains a whole tile of every letter. -/
def LetterComplete (ℓ : Fin n → ℝ) (X : List (Fin n)) (W : ℝ) : Prop :=
  ∀ P, 0 ≤ P → P + W ≤ len ℓ X → ∀ a, ∃ i, ∃ hi : i < X.length,
    X[i] = a ∧ P ≤ pos ℓ X i ∧ pos ℓ X (i + 1) ≤ P + W

/-- A common cut of `X` (at `0`) and `Y` (at `v`). -/
def CommonCut (ℓ : Fin n → ℝ) (X Y : List (Fin n)) (v t : ℝ) : Prop :=
  ∃ i k, i ≤ X.length ∧ k ≤ Y.length ∧ pos ℓ X i = t ∧ v + pos ℓ Y k = t

section WordCharge2

variable {ℓ : Fin n → ℝ} {X Y : List (Fin n)} {v : ℝ} {h : Fin n → ℂ} {c : ℂ}

/-- In a window free of common cuts, the `X`-charge is constant along consecutive tiles. -/
theorem charge_const_window (hpos : ∀ a, 0 < ℓ a) (hc : PairCharge ℓ X Y v h c) {P W : ℝ}
    (hvP : v ≤ P) (hWY : P + W ≤ v + len ℓ Y)
    (hfree : ∀ t, CommonCut ℓ X Y v t → ¬ (P < t ∧ t < P + W))
    {i i' : ℕ} (hii : i ≤ i') (hi' : i' < X.length) (hP : P ≤ pos ℓ X i)
    (hW : pos ℓ X (i' + 1) ≤ P + W) :
    h (X[i]'(by omega)) = h X[i'] := by
  induction i', hii using Nat.le_induction with
  | base => rfl
  | succ t hit ih =>
    rw [ih (by omega) (le_trans (pos_mono ℓ hpos X (by omega)) hW)]
    have hq1 : P < pos ℓ X (t + 1) := lt_of_le_of_lt hP (pos_strictMono ℓ hpos X (by omega) (by omega))
    have hq2 : pos ℓ X (t + 1) < P + W :=
      lt_of_lt_of_le (pos_strictMono ℓ hpos X (by omega) (by omega)) hW
    have hY0 : pos ℓ Y 0 ≤ pos ℓ X (t + 1) - v := by rw [pos_zero]; linarith
    have hYL : pos ℓ X (t + 1) - v < pos ℓ Y Y.length := by rw [pos_length]; linarith
    obtain ⟨k, -, hk, hkl, hkr⟩ := exists_tile_of_mem ℓ hpos Y hY0 hYL
    have hstrict : pos ℓ Y k < pos ℓ X (t + 1) - v := by
      rcases lt_or_eq_of_le hkl with hl | he
      · exact hl
      · exact absurd ⟨hq1, hq2⟩ (hfree _ ⟨t + 1, k, by omega, hk.le, rfl, by linarith⟩)
    exact charge_step hc (by omega) hk (by linarith) (by linarith) hpos

/-- **A long common-cut-free window kills the charge**: the `X`-charge is constant on a window
containing every letter, so `h` is constant, and some tile pair overlaps. -/
theorem charge_zero_of_free_window (hpos : ∀ a, 0 < ℓ a) (hc : PairCharge ℓ X Y v h c)
    {P W : ℝ} (hW0 : 0 < W) (h0P : 0 ≤ P) (hvP : v ≤ P) (hWX : P + W ≤ len ℓ X)
    (hWY : P + W ≤ v + len ℓ Y) (hfree : ∀ t, CommonCut ℓ X Y v t → ¬ (P < t ∧ t < P + W))
    (hcomp : LetterComplete ℓ X W) (a₀ : Fin n) : c = 0 := by
  have hconst : ∀ a b, h a = h b := by
    intro a b
    obtain ⟨i, hi, hXi, hPi, hWi⟩ := hcomp P h0P hWX a
    obtain ⟨i', hi', hXi', hPi', hWi'⟩ := hcomp P h0P hWX b
    rcases le_total i i' with hle | hle
    · rw [← hXi, ← hXi']; exact charge_const_window hpos hc hvP hWY hfree hle hi' hPi hWi'
    · rw [← hXi, ← hXi']; exact (charge_const_window hpos hc hvP hWY hfree hle hi hPi' hWi).symm
  obtain ⟨i, hi, -, hPi, hWi⟩ := hcomp P h0P hWX a₀
  have hs := pos_succ ℓ X i hi
  have hY0 : pos ℓ Y 0 ≤ pos ℓ X i - v := by rw [pos_zero]; linarith
  have hYL : pos ℓ X i - v < pos ℓ Y Y.length := by rw [pos_length]; linarith [hpos X[i]]
  obtain ⟨k, -, hk, hkl, hkr⟩ := exists_tile_of_mem ℓ hpos Y hY0 hYL
  have hov := hc i k hi hk ⟨by simp only; linarith [hpos X[i]], by simp only; linarith [pos_succ ℓ Y k hk]⟩
  rw [hconst X[i] Y[k], sub_self] at hov
  exact hov.symm

/-- **Long overlap regions kill the charge** (irreducible case): either two common cuts, or a
common-cut-free window of length `W`. -/
theorem charge_zero_of_long_region (hpos : ∀ a, 0 < ℓ a)
    (hinj : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0)
    (hc : PairCharge ℓ X Y v h c) {P W : ℝ} (hW0 : 0 < W) (h0P : 0 ≤ P) (hvP : v ≤ P)
    (hWX : P + 2 * W ≤ len ℓ X) (hWY : P + 2 * W ≤ v + len ℓ Y)
    (hcomp : LetterComplete ℓ X W) (a₀ : Fin n) : c = 0 := by
  by_contra hc0
  -- at most one common cut point
  have huniq : ∀ t t', CommonCut ℓ X Y v t → CommonCut ℓ X Y v t' → t = t' := by
    rintro t t' ⟨i, k, hi, hk, hit, hkt⟩ ⟨i', k', hi', hk', hit', hkt'⟩
    by_contra hne
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exact hc0 (charge_zero_of_common_cuts (k₁ := k) (k₂ := k') hpos hinj hc hlt hi' hk'
        (by linarith) (by linarith))
    · subst heq; exact hne (hit.symm.trans hit')
    · exact hc0 (charge_zero_of_common_cuts (k₁ := k') (k₂ := k) hpos hinj hc hgt hi hk
        (by linarith) (by linarith))
  by_cases hfirst : ∃ t, CommonCut ℓ X Y v t ∧ P < t ∧ t < P + W
  · obtain ⟨t₀, ht₀, -, ht₀W⟩ := hfirst
    refine hc0 (charge_zero_of_free_window (P := P + W) hpos hc hW0 (by linarith) (by linarith)
      (by linarith) (by linarith) (fun t ht hin => ?_) hcomp a₀)
    rw [huniq t t₀ ht ht₀] at hin
    linarith [hin.1]
  · push_neg at hfirst
    refine hc0 (charge_zero_of_free_window hpos hc hW0 h0P hvP (by linarith) (by linarith)
      (fun t ht hin => ?_) hcomp a₀)
    exact absurd (hfirst t ht hin.1) (not_le.2 hin.2)

end WordCharge2

/-! ## Primitivity gives letter-complete windows -/

/-- For a primitive substitution (`a ∈ σᵖ(b)` for all `a b`), every window of length
`2 βᵖ Σℓ` in `σᵐ(x)`, `m ≥ p`, contains a tile of every letter. -/
theorem iter_letterComplete {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    {p : ℕ} (hprim : ∀ a b, a ∈ σ.iter p b) {m : ℕ} (hm : p ≤ m) (x : Fin n) :
    LetterComplete ℓ (σ.iter m x) (2 * β ^ p * ∑ a, ℓ a) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + p := ⟨m - p, by omega⟩
  rw [iter_add]
  set Z := σ.iter q x
  have hf : ∀ b, len ℓ (σ.iter p b) = β ^ p * ℓ b := σ.len_iter hℓ p
  have hβp : 0 < β ^ p := pow_pos hβ p
  set S := ∑ a, ℓ a
  have hS : ∀ b, ℓ b ≤ S := fun b =>
    Finset.single_le_sum (fun a _ => (hℓ.1 a).le) (Finset.mem_univ b)
  intro P h0 hPW a
  rw [len_flatMap ℓ _ _ hf] at hPW
  set t := P + β ^ p * S
  have hSpos : 0 ≤ S := Finset.sum_nonneg (fun a _ => (hℓ.1 a).le)
  have ht0 : pos ℓ Z 0 ≤ t / β ^ p := by
    rw [pos_zero]; exact div_nonneg (by positivity) hβp.le
  have htL : t / β ^ p < pos ℓ Z Z.length := by
    rw [pos_length, div_lt_iff₀ hβp]
    have : 0 < β ^ p * S := by
      have := Finset.sum_pos (fun a _ => hℓ.1 a) (Finset.univ_nonempty_iff.2 ⟨x⟩)
      positivity
    linarith
  obtain ⟨i, -, hi, hil, hir⟩ := exists_tile_of_mem ℓ hℓ.1 Z ht0 htL
  rw [pos_succ ℓ Z i hi] at hir
  have hil' : β ^ p * pos ℓ Z i ≤ t := by rwa [le_div_iff₀ hβp, mul_comm] at hil
  have hir' : t < β ^ p * pos ℓ Z i + β ^ p * ℓ Z[i] := by
    rw [div_lt_iff₀ hβp] at hir; linarith
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1 (hprim a Z[i])
  obtain ⟨t', ht', he, hp⟩ := flatMap_tile_mk ℓ (σ.iter p) (β ^ p) hf Z i j hi hj
  refine ⟨t', ht', by rw [he, hja], ?_, ?_⟩
  · rw [hp]
    have h1 := pos_nonneg ℓ hℓ.1 (σ.iter p Z[i]) j
    have h2 := hS Z[i]
    linear_combination hir' + mul_le_mul_of_nonneg_left h2 hβp.le + h1 - (rfl : t = P + β ^ p * S)
  · rw [pos_succ ℓ _ t' ht', hp, he]
    have h1 := pos_succ ℓ (σ.iter p Z[i]) j hj
    have h2 := pos_le_len ℓ hℓ.1 (σ.iter p Z[i]) (j + 1)
    rw [hf] at h2
    have h3 := mul_le_mul_of_nonneg_left (hS Z[i]) hβp.le
    linarith

/-! ## Main theorem -/

/-- **Irreducible traps carry no letter charge.**  Let `ℓ` be the length vector of a primitive
substitution with `Λ` injective on `ℤⁿ` (the irreducible case).  If a child-closed set `T`
carries `h : letters → ℂ` and `ζ ≠ 0` with `h(c.x) - h(c.y) = ζ (h(o.x) - h(o.y))` along every
child, then `h(o.x) = h(o.y)` at every overlap of `T`. -/
theorem letter_charge_vanishes {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 1 < β)
    (hinj : ∀ δ : Fin n → ℤ, ∑ a, ℓ a * (δ a : ℝ) = 0 → δ = 0)
    (hprim : ∃ p, ∀ a b, a ∈ σ.iter p b)
    (T : Set (Overlap n)) (hT : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    (h : Fin n → ℂ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hQ : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → h c.1 - h c.2.1 = ζ * (h o.1 - h o.2.1))
    (o : Overlap n) (ho : o ∈ T) (hov : IsOverlap ℓ o) : h o.1 = h o.2.1 := by
  obtain ⟨p, hp⟩ := hprim
  obtain ⟨x, y, u⟩ := o
  obtain ⟨hux, huy⟩ := hov
  simp only at hux huy
  by_contra hne
  have hc : h x - h y ≠ 0 := sub_ne_zero.2 hne
  have hβ0 : 0 < β := by linarith
  set S := ∑ a, ℓ a
  have hSpos : 0 < S := Finset.sum_pos (fun a _ => hℓ.1 a) (Finset.univ_nonempty_iff.2 ⟨x⟩)
  set W := 2 * β ^ p * S with hWdef
  have hW0 : 0 < W := by positivity
  -- the overlap length
  set L := min (ℓ x) (u + ℓ y) - max 0 u with hL
  have hL0 : 0 < L := by
    rw [hL, sub_pos, lt_min_iff]
    exact ⟨max_lt (hℓ.1 x) hux, max_lt (by linarith) (by linarith [hℓ.1 y])⟩
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt (2 * W / L) hβ
  set m := m₀ + p
  have hβm : 2 * W ≤ β ^ m * L := by
    have h1 : β ^ m₀ ≤ β ^ m := pow_le_pow_right₀ hβ.le (by omega)
    have h2 : 2 * W < β ^ m₀ * L := by rwa [div_lt_iff₀ hL0] at hm₀
    exact h2.le.trans (mul_le_mul_of_nonneg_right h1 hL0.le)
  have hβm0 : 0 < β ^ m := pow_pos hβ0 m
  -- the charge on level-`m` tile pairs
  have hpair : PairCharge ℓ (σ.iter m x) (σ.iter m y) (β ^ m * u) h (ζ ^ m * (h x - h y)) := by
    intro i k hi hk hovik
    exact (σ.descendant hℓ hβ0 T hT (fun o => h o.1 - h o.2.1) ζ hQ (x, y, u) ho m i k hi hk
      hovik).2
  have hzero := charge_zero_of_long_region (P := β ^ m * max 0 u) (W := W) hℓ.1 hinj hpair hW0
    (by positivity) (mul_le_mul_of_nonneg_left (le_max_right 0 u) hβm0.le)
    (by
      rw [σ.len_iter hℓ]
      have : L ≤ ℓ x - max 0 u := by rw [hL]; linarith [min_le_left (ℓ x) (u + ℓ y)]
      linear_combination mul_le_mul_of_nonneg_left this hβm0.le + hβm)
    (by
      rw [σ.len_iter hℓ]
      have : L ≤ u + ℓ y - max 0 u := by rw [hL]; linarith [min_le_right (ℓ x) (u + ℓ y)]
      linear_combination mul_le_mul_of_nonneg_left this hβm0.le + hβm)
    (σ.iter_letterComplete hℓ hβ0 hp (by omega) x) x
  exact hc ((mul_eq_zero.1 hzero).resolve_left (pow_ne_zero m hζ))

end Subst

end PisotSpec
