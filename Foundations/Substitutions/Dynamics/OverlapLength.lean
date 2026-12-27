import Foundations.Substitutions.Dynamics.PisotTrapSpec

/-!
# Overlap length is a β-eigenvector of the child count

`ovl a b c d` is the length of `[a, b) ∩ [c, d)`. It is additive under cutting
either interval, so cutting both sides into the subtiles of `σ(x)` and
`σ(y)` sums the children's overlap lengths to `β` times the parent's.
-/

namespace PisotSpec

/-- Length of `[a, b) ∩ [c, d)`. -/
noncomputable def ovl (a b c d : ℝ) : ℝ := max 0 (min b d - max a c)

theorem ovl_nonneg (a b c d : ℝ) : 0 ≤ ovl a b c d := le_max_left _ _

theorem ovl_comm (a b c d : ℝ) : ovl a b c d = ovl c d a b := by
  simp only [ovl, min_comm b d, max_comm a c]

theorem ovl_translate (a b c d t : ℝ) : ovl (a + t) (b + t) (c + t) (d + t) = ovl a b c d := by
  simp only [ovl, min_add_add_right, max_add_add_right, add_sub_add_right_eq_sub]

/-- Cutting the first interval at `m` splits its overlap. -/
theorem ovl_split {a m b : ℝ} (c d : ℝ) (h₁ : a ≤ m) (h₂ : m ≤ b) :
    ovl a b c d = ovl a m c d + ovl m b c d := by
  simp only [ovl, max_def, min_def]
  split_ifs <;> linarith

/-- Telescoping over a monotone cut sequence. -/
theorem ovl_telescope (p : ℕ → ℝ) (hp : ∀ j, p j ≤ p (j + 1)) (c d : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ovl (p j) (p (j + 1)) c d = ovl (p 0) (p N) c d := by
  induction N with
  | zero => simp [ovl]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hmono : p 0 ≤ p N := monotone_nat_of_le_succ hp (Nat.zero_le N)
    exact (ovl_split c d hmono (hp N)).symm

end PisotSpec

namespace PisotSpec

open Subst

theorem ovl_scale (a b c d : ℝ) {s : ℝ} (hs : 0 < s) :
    ovl (s * a) (s * b) (s * c) (s * d) = s * ovl a b c d := by
  simp only [ovl]
  rw [← mul_min_of_nonneg _ _ hs.le, ← mul_max_of_nonneg _ _ hs.le, ← mul_sub,
    mul_max_of_nonneg _ _ hs.le, mul_zero]

/-- `pos` grows by the tile length. -/
theorem pos_succ {n : ℕ} (ℓ : Fin n → ℝ) (w : List (Fin n)) (j : ℕ) (hj : j < w.length) :
    pos ℓ w (j + 1) = pos ℓ w j + ℓ w[j] := by
  simp only [pos, List.take_add_one, List.map_append, List.sum_append]
  rw [List.getElem?_eq_getElem hj]
  simp

theorem pos_le_succ {n : ℕ} (ℓ : Fin n → ℝ) (hℓ : ∀ a, 0 ≤ ℓ a) (w : List (Fin n)) (j : ℕ) :
    pos ℓ w j ≤ pos ℓ w (j + 1) := by
  by_cases hj : j < w.length
  · rw [pos_succ ℓ w j hj]; linarith [hℓ w[j]]
  · simp only [pos]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

theorem pos_zero {n : ℕ} (ℓ : Fin n → ℝ) (w : List (Fin n)) : pos ℓ w 0 = 0 := by simp [pos]

theorem pos_length {n : ℕ} (ℓ : Fin n → ℝ) (w : List (Fin n)) :
    pos ℓ w w.length = (w.map ℓ).sum := by simp [pos]

theorem sum_count_mul {n : ℕ} (ℓ : Fin n → ℝ) (w : List (Fin n)) :
    ∑ a, ℓ a * (w.count a : ℝ) = (w.map ℓ).sum := by
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib,
      ih]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ hab; simp [beq_iff_eq, Ne.symm hab]
    · simp

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- Under natural lengths, the image of `b` has total length `β ℓ_b`. -/
theorem img_length {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (b : Fin n) :
    ((σ.img b).map ℓ).sum = β * ℓ b := by
  rw [← PisotSpec.sum_count_mul, mul_comm, hℓ.2 b]
  simp [mat]

/-- Length of an overlap. -/
noncomputable def olen (ℓ : Fin n → ℝ) (o : Overlap n) : ℝ := ovl 0 (ℓ o.1) o.2.2 (o.2.2 + ℓ o.2.1)

/-- The `(j, k)` child candidate of `o`. -/
noncomputable def childAt (β : ℝ) (ℓ : Fin n → ℝ) (o : Overlap n) (j k : ℕ) : Overlap n :=
  ((σ.img o.1).getD j o.1, (σ.img o.2.1).getD k o.2.1,
    β * o.2.2 + pos ℓ (σ.img o.2.1) k - pos ℓ (σ.img o.1) j)

theorem olen_childAt (β : ℝ) (ℓ : Fin n → ℝ) (o : Overlap n) (j k : ℕ)
    (hj : j < (σ.img o.1).length) (hk : k < (σ.img o.2.1).length) :
    olen ℓ (σ.childAt β ℓ o j k) =
      ovl (pos ℓ (σ.img o.1) j) (pos ℓ (σ.img o.1) (j + 1))
        (β * o.2.2 + pos ℓ (σ.img o.2.1) k) (β * o.2.2 + pos ℓ (σ.img o.2.1) (k + 1)) := by
  rw [pos_succ ℓ _ j hj, pos_succ ℓ _ k hk]
  simp only [olen, childAt, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
  rw [← ovl_translate _ _ _ _ (pos ℓ (σ.img o.1) j)]
  congr 1 <;> ring

/-- **Overlap length is a β-eigenvector.** Summed over all child candidates,
the children's overlap lengths are `β` times the parent's. -/
theorem sum_olen_childAt {β : ℝ} {ℓ : Fin n → ℝ} (hℓ : σ.LengthVec β ℓ) (hβ : 0 < β)
    (o : Overlap n) :
    ∑ j ∈ Finset.range (σ.img o.1).length, ∑ k ∈ Finset.range (σ.img o.2.1).length,
      olen ℓ (σ.childAt β ℓ o j k) = β * olen ℓ o := by
  have hℓ0 : ∀ a, 0 ≤ ℓ a := fun a => (hℓ.1 a).le
  have inner : ∀ j ∈ Finset.range (σ.img o.1).length,
      ∑ k ∈ Finset.range (σ.img o.2.1).length, olen ℓ (σ.childAt β ℓ o j k) =
        ovl (pos ℓ (σ.img o.1) j) (pos ℓ (σ.img o.1) (j + 1)) (β * o.2.2)
          (β * o.2.2 + β * ℓ o.2.1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.sum_congr rfl fun k hk =>
      (σ.olen_childAt β ℓ o j k hj (Finset.mem_range.1 hk)).trans (ovl_comm _ _ _ _)]
    rw [ovl_telescope (fun k => β * o.2.2 + pos ℓ (σ.img o.2.1) k)
      (fun k => by simpa using pos_le_succ ℓ hℓ0 (σ.img o.2.1) k), ovl_comm]
    simp only [PisotSpec.pos_zero, add_zero, PisotSpec.pos_length, σ.img_length hℓ]
  rw [Finset.sum_congr rfl inner, ovl_telescope (fun j => pos ℓ (σ.img o.1) j) (pos_le_succ ℓ hℓ0 _)]
  rw [PisotSpec.pos_zero, PisotSpec.pos_length, σ.img_length hℓ, olen]
  rw [← ovl_scale _ _ _ _ hβ]
  congr 1 <;> ring

end Subst

end PisotSpec
