import Foundations.Substitutions.Dynamics.UnmatchedDecay

/-! The normalized child rows behind the signed-length comparison. -/

namespace PisotSpec.DescendantTransport

open ResetBranching UnmatchedDecay

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

noncomputable def descendantWeight (sigma : Subst n) (ell : Fin n → ℝ)
    (beta : ℝ) (k : ℕ) (P A : Tile n) : ℝ :=
  open Classical in
  if A ∈ desc sigma k P then ell A.1 / (beta ^ k * ell P.1) else 0

theorem descendantWeight_nonneg (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (k : ℕ) (P A : Tile n) : 0 ≤ descendantWeight sigma ell beta k P A := by
  classical
  unfold descendantWeight
  split_ifs
  · exact div_nonneg (lengths.1 A.1).le (mul_pos (pow_pos hb _) (lengths.1 P.1)).le
  · exact le_rfl

/-- The child law is normalized by exactly the Perron inflation of
the parent length. -/
theorem descendantWeight_total (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (k : ℕ) (P : Tile n) :
    (∑ A ∈ desc sigma k P, descendantWeight sigma ell beta k P A) = 1 := by
  classical
  have e (A : Tile n) (h : A ∈ desc sigma k P) :
      descendantWeight sigma ell beta k P A = ell A.1 / (beta ^ k * ell P.1) := by
    simp [descendantWeight, h]
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, desc_len lengths]
  exact div_self (mul_pos (pow_pos hb _) (lengths.1 P.1)).ne'

/-- A geometric common descendant gives a fixed amount of common
normalized child mass. This is the chip used by the Pisot decay step. -/
theorem descendantWeight_common (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (lower : ∀ i, lo ≤ ell i) (upper : ∀ i, ell i ≤ hi)
    (k : ℕ) (P Q A : Tile n) (hp : Below sigma k P A) (hq : Below sigma k Q A) :
    lo / (beta ^ k * hi) ≤ min (descendantWeight sigma ell beta k P A)
      (descendantWeight sigma ell beta k Q A) := by
  classical
  have compare (R : Tile n) (h : Below sigma k R A) :
      lo / (beta ^ k * hi) ≤ descendantWeight sigma ell beta k R A := by
    unfold descendantWeight
    rw [if_pos ((mem_desc k R A).mpr h)]
    have hpow := pow_pos hb k
    have hr := mul_pos hpow (lengths.1 R.1)
    calc
      _ ≤ lo / (beta ^ k * ell R.1) :=
        div_le_div_of_nonneg_left hlo hr (mul_le_mul_of_nonneg_left (upper _) hpow.le)
      _ ≤ _ := div_le_div_of_nonneg_right (lower _) hr.le
  exact le_min (compare _ hp) (compare _ hq)

/-- The overlap bound for the complete two child rows follows from the
one common descendant, with the other child occurrences kept. -/
theorem descendant_rows_match (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (lower : ∀ i, lo ≤ ell i) (upper : ∀ i, ell i ≤ hi)
    (k : ℕ) (P Q A : Tile n) (hp : Below sigma k P A) (hq : Below sigma k Q A) :
    lo / (beta ^ k * hi) ≤
      open Classical in ∑ B ∈ desc sigma k P ∪ desc sigma k Q,
        min (descendantWeight sigma ell beta k P B) (descendantWeight sigma ell beta k Q B) := by
  classical
  refine (descendantWeight_common lengths hb hlo lower upper k P Q A hp hq).trans ?_
  apply Finset.single_le_sum
    (f := fun B => min (descendantWeight sigma ell beta k P B) (descendantWeight sigma ell beta k Q B))
  · intro B _
    exact le_min (descendantWeight_nonneg lengths hb k P B)
      (descendantWeight_nonneg lengths hb k Q B)
  · exact Finset.mem_union_left _ ((mem_desc k P A).mpr hp)

end PisotSpec.DescendantTransport
