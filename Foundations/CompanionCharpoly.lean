import Mathlib

/-!
# The companion matrix of an integer relation is its own characteristic
polynomial

This is the ring-theory fact underlying the Barge–Kwapisz coupling law: a
Dumont–Thomas substitution's incidence matrix is (up to reindexing) the
companion matrix of the relation `rel` presenting its power-basis ring
`ℤ[β] ≅ ℤ[X]/(X^n - Σ rel(j) X^j)`, so the substitution's own incidence
characteristic polynomial is not independent data — it *is* the ring's
defining relation, with the leading monic coefficient dropped.  This file
proves that identity once, generically, so it can discharge
`ParametricSubstitutionSchema.basisCoupling` for any schema whose incidence
matrix is built from the companion construction, instead of leaving the
coupling as an assumed hypothesis. -/

namespace Foundations.CompanionCharpoly

open Polynomial Matrix BigOperators

/- Ravel Project, various models
The determinant proof also applies to the local spin polynomial over
an arbitrary coefficient ring. The integral ladder results below retain
their original integer specialization. -/
namespace RingModel
variable {R : Type} [CommRing R]

/-- Companion matrix of `X^n - Σ rel(j) X^j`: row 0 holds the coefficients
(`M 0 j = rel(n-1-j)`), and the subdiagonal is all 1's (`M (j+1) j = 1`). -/
def companion {n : ℕ} (rel : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i.val = 0 then rel ⟨n - 1 - j.1, by omega⟩
    else if i.val = j.val + 1 then 1 else 0

/-- `xI - companion rel`, as a polynomial matrix over the coefficient ring. Equal
to `Matrix.charmatrix (companion rel)` by `rfl`; kept as its own definition so
the induction below stays independent of the exact unfolding Mathlib chooses
for `charmatrix`. -/
noncomputable def companionCharMatrix {n : ℕ} (rel : Fin n → R) :
    Matrix (Fin n) (Fin n) (Polynomial R) :=
  Matrix.of fun i j => (if i = j then X else 0) - C (companion rel i j)

theorem companionCharMatrix_eq_charmatrix {n : ℕ} (rel : Fin n → R) :
    companionCharMatrix rel = Matrix.charmatrix (companion rel) := by
  funext i j
  simp [companionCharMatrix, Matrix.charmatrix_apply, Matrix.diagonal_apply]

theorem companion_last_col {n : ℕ} (rel : Fin (n + 1) → R) (i : Fin (n + 1)) :
    companion rel i (Fin.last n) = if i.val = 0 then rel 0 else 0 := by
  unfold companion
  simp only [Matrix.of_apply, Fin.val_last]
  by_cases h : i.val = 0
  · simp only [h, if_true]
    have hz : n + 1 - 1 - n = 0 := by omega
    simp
  · simp only [h, if_false]
    have hne : i.val ≠ n + 1 := by omega
    simp [hne]

theorem companionCharMatrix_last_col {n : ℕ} (rel : Fin (n + 1) → R) (i : Fin (n + 1))
    (hn : 0 < n) :
    companionCharMatrix rel i (Fin.last n) =
      if i.val = 0 then -C (rel 0) else if i = Fin.last n then X else 0 := by
  simp only [companionCharMatrix, Matrix.of_apply, companion_last_col]
  by_cases h0 : i.val = 0
  · have hne : i ≠ Fin.last n := by
      intro hc
      rw [hc] at h0
      simp only [Fin.val_last] at h0
      omega
    simp [h0, hne]
  · by_cases hl : i = Fin.last n
    · subst hl
      have : n ≠ 0 := hn.ne'
      simp [this]
    · simp [h0, hl]

/-- The defining identity: the companion matrix of `rel` has its own
characteristic polynomial equal to `X^n - Σ rel(j) X^j`, i.e. `rel` re-emerges
exactly (up to the dropped leading monic coefficient). Proved by induction on
`n` via Laplace expansion along the last column. -/
theorem companionCharMatrix_det {n : ℕ} (rel : Fin n → R) :
    (companionCharMatrix rel).det = X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) := by
  induction n with
  | zero => simp [companionCharMatrix, Matrix.det_fin_zero]
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0
        rw [Matrix.det_fin_one]
        simp only [companionCharMatrix, companion, Matrix.of_apply]
        simp
      · rw [Matrix.det_succ_column _ (Fin.last n)]
        set A := companionCharMatrix rel with hA
        have hne01 : (0 : Fin (n + 1)) ≠ Fin.last n := by
          intro h
          have := Fin.ext_iff.mp h
          simp only [Fin.val_zero, Fin.val_last] at this
          omega
        have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
            i ∉ ({0, Fin.last n} : Finset (Fin (n + 1))) →
            (-1 : Polynomial R) ^ ((i : ℕ) + (Fin.last n : ℕ)) * A i (Fin.last n) *
              (A.submatrix i.succAbove (Fin.last n).succAbove).det = 0 := by
          intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          push Not at hi
          rw [hA, companionCharMatrix_last_col rel i hnpos]
          have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
          simp [h0, hi.2]
        rw [← Finset.sum_subset (Finset.subset_univ ({0, Fin.last n} :
          Finset (Fin (n + 1)))) hzero, Finset.sum_pair hne01]
        have hrow0 : A 0 (Fin.last n) = -C (rel 0) := by
          rw [hA, companionCharMatrix_last_col rel 0 hnpos]
          simp
        have hrowlast : A (Fin.last n) (Fin.last n) = X := by
          rw [hA, companionCharMatrix_last_col rel (Fin.last n) hnpos]
          simp [Fin.val_last, hnpos.ne']
        have hminorLast : A.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
            companionCharMatrix (rel ∘ Fin.succ) := by
          funext i j
          have hcomp : companion rel i.castSucc j.castSucc =
              companion (rel ∘ Fin.succ) i j := by
            simp only [companion, Matrix.of_apply, Fin.val_castSucc]
            have hkey : (⟨n + 1 - 1 - j.val, by omega⟩ : Fin (n + 1)) =
                Fin.succ (⟨n - 1 - j.val, by omega⟩ : Fin n) := by
              apply Fin.ext
              simp only [Fin.val_succ]
              omega
            split_ifs with h0 h1
            · rw [hkey]; rfl
            · rfl
            · rfl
          have heqiff : (i.castSucc = j.castSucc) ↔ (i = j) :=
            ⟨fun h => Fin.castSucc_injective n h, fun h => by rw [h]⟩
          simp only [Matrix.submatrix_apply, Fin.succAbove_last_apply, hA,
            companionCharMatrix, Matrix.of_apply, heqiff, hcomp]
        have hminorZero : A.submatrix (0 : Fin (n + 1)).succAbove
            (Fin.last n).succAbove =
            Matrix.of (fun i j : Fin n =>
              (if i = j then (-1 : Polynomial R) else 0) +
                (if (j : ℕ) = i.val + 1 then X else 0)) := by
          funext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero_apply,
            Fin.succAbove_last_apply, hA, companionCharMatrix, Matrix.of_apply,
            companion, Fin.val_succ, Fin.val_castSucc]
          by_cases hij : i.succ = j.castSucc
          · have hval : j.val = i.val + 1 := by
              have := Fin.ext_iff.mp hij
              simp only [Fin.val_succ, Fin.val_castSucc] at this
              omega
            have hne : i ≠ j := by
              intro h; rw [h] at hval; omega
            simp [hij, hval, hne]
          · by_cases heq : i = j
            · subst heq
              have hnesucc : i.succ ≠ i.castSucc := by
                intro h
                have := Fin.ext_iff.mp h
                simp only [Fin.val_succ, Fin.val_castSucc] at this
                omega
              simp [hnesucc]
            · have hval : (j : ℕ) ≠ i.val + 1 := by
                intro h
                apply hij
                exact Fin.ext (by simp [Fin.val_succ, h])
              have hvalne : (i : ℕ) ≠ j := fun h => heq (Fin.ext h)
              simp [hij, hval, hvalne, heq]
        have hdetZero :
            (A.submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove).det =
              (-1 : Polynomial R) ^ n := by
          rw [hminorZero]
          rw [Matrix.det_of_isUpperTriangular]
          · simp
          · intro i j hlt
            simp only [id] at hlt
            simp only [Matrix.of_apply]
            have h1 : i ≠ j := by intro h; rw [h] at hlt; omega
            have h2 : (j : ℕ) ≠ i.val + 1 := by omega
            simp [h1, h2]
        rw [hminorLast, hrow0, hrowlast, hdetZero, ih (rel ∘ Fin.succ)]
        have hval0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
        have hvallast : ((Fin.last n : Fin (n + 1)) : ℕ) = n := Fin.val_last n
        rw [hval0, hvallast, zero_add]
        have hsq : (-1 : Polynomial R) ^ n * (-1 : Polynomial R) ^ n = 1 := by
          rw [← mul_pow]; norm_num
        have hterm1 : (-1 : Polynomial R) ^ n * -C (rel 0) * (-1 : Polynomial R) ^ n =
            -C (rel 0) := by
          calc (-1 : Polynomial R) ^ n * -C (rel 0) * (-1 : Polynomial R) ^ n
              = ((-1 : Polynomial R) ^ n * (-1 : Polynomial R) ^ n) * -C (rel 0) := by ring
            _ = -C (rel 0) := by rw [hsq]; ring
        have hterm2 : (-1 : Polynomial R) ^ (n + n) * X *
            (X ^ n - ∑ j : Fin n, C ((rel ∘ Fin.succ) j) * X ^ (j : ℕ)) =
            X * (X ^ n - ∑ j : Fin n, C ((rel ∘ Fin.succ) j) * X ^ (j : ℕ)) := by
          have : (-1 : Polynomial R) ^ (n + n) = 1 := by rw [pow_add, hsq]
          rw [this]; ring
        rw [hterm1, hterm2]
        have hsplit : ∑ j : Fin (n + 1), C (rel j) * X ^ (j : ℕ) =
            C (rel 0) + ∑ j : Fin n, C (rel j.succ) * X ^ (j.succ : ℕ) := by
          rw [Fin.sum_univ_succ]
          simp
        rw [hsplit]
        have hshift : (∑ j : Fin n, C ((rel ∘ Fin.succ) j) * X ^ (j : ℕ)) =
            ∑ j : Fin n, C (rel j.succ) * X ^ (j : ℕ) := by
          apply Finset.sum_congr rfl
          intro j _
          simp [Function.comp_apply]
        rw [hshift]
        have hpow : (∑ j : Fin n, C (rel j.succ) * X ^ (j.succ : ℕ)) =
            X * ∑ j : Fin n, C (rel j.succ) * X ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Fin.val_succ]
          ring
        rw [hpow]
        ring

/-- Same identity phrased through Mathlib's own `Matrix.charpoly`, so it can
be used directly against any incidence matrix recognized as a `companion`. -/
theorem companion_charpoly {n : ℕ} (rel : Fin n → R) :
    (companion rel).charpoly = X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) := by
  rw [Matrix.charpoly, ← companionCharMatrix_eq_charmatrix]
  exact companionCharMatrix_det rel

end RingModel

/-- Companion matrix of `X^n - Σ rel(j) X^j`: row 0 holds the coefficients
(`M 0 j = rel(n-1-j)`), and the subdiagonal is all 1's (`M (j+1) j = 1`). -/
def companion {n : ℕ} (rel : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i.val = 0 then rel ⟨n - 1 - j.1, by omega⟩
    else if i.val = j.val + 1 then 1 else 0

/-- `xI - companion rel`, as an integer-coefficient polynomial matrix. Equal
to `Matrix.charmatrix (companion rel)` by `rfl`; kept as its own definition so
the induction below stays independent of the exact unfolding Mathlib chooses
for `charmatrix`. -/
noncomputable def companionCharMatrix {n : ℕ} (rel : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  Matrix.of fun i j => (if i = j then X else 0) - C (companion rel i j)

theorem companionCharMatrix_eq_charmatrix {n : ℕ} (rel : Fin n → ℤ) :
    companionCharMatrix rel = Matrix.charmatrix (companion rel) :=
  RingModel.companionCharMatrix_eq_charmatrix rel

theorem companion_last_col {n : ℕ} (rel : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    companion rel i (Fin.last n) = if i.val = 0 then rel 0 else 0 :=
  RingModel.companion_last_col rel i

theorem companionCharMatrix_last_col {n : ℕ} (rel : Fin (n + 1) → ℤ) (i : Fin (n + 1))
    (hn : 0 < n) :
    companionCharMatrix rel i (Fin.last n) =
      if i.val = 0 then -C (rel 0) else if i = Fin.last n then X else 0 :=
  RingModel.companionCharMatrix_last_col rel i hn

/-- The defining identity: the companion matrix of `rel` has its own
characteristic polynomial equal to `X^n - Σ rel(j) X^j`, i.e. `rel` re-emerges
exactly (up to the dropped leading monic coefficient). Proved by induction on
`n` via Laplace expansion along the last column. -/
theorem companionCharMatrix_det {n : ℕ} (rel : Fin n → ℤ) :
    (companionCharMatrix rel).det = X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) := by
  exact RingModel.companionCharMatrix_det rel

/-- Same identity phrased through Mathlib's own `Matrix.charpoly`, so it can
be used directly against any incidence matrix recognized as a `companion`. -/
theorem companion_charpoly {n : ℕ} (rel : Fin n → ℤ) :
    (companion rel).charpoly = X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) :=
  RingModel.companion_charpoly rel

/-! ## The right Perron eigenvector polynomial has a closed form

`companionCharMatrix rel` (i.e. `xI - companion rel`) sends the reversed
monomial ladder `(X^{n-1}, ..., X, 1)` to `charpoly(rel) • e₀` exactly -- a
one-line row computation, no cofactor search. Combined with the standard
adjugate cancellation `adjugate(M) * M = det(M) • 1`, this makes the right
Perron eigenvector's adjugate column a closed form rather than a
determinant-search output. -/

theorem companionCharMatrix_mulVec_reversedMonomials {n : ℕ} (rel : Fin n → ℤ) :
    (companionCharMatrix rel).mulVec (fun i : Fin n => X ^ (n - 1 - i.1)) =
      fun i : Fin n =>
        if i.1 = 0 then X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) else 0 := by
  funext i
  show ∑ j : Fin n, companionCharMatrix rel i j * X ^ (n - 1 - j.1) = _
  by_cases hi0 : i.1 = 0
  · rw [if_pos hi0]
    have hterm : ∀ j : Fin n, companionCharMatrix rel i j * X ^ (n - 1 - j.1) =
        (if i = j then X else (0 : Polynomial ℤ)) * X ^ (n - 1 - j.1) -
          C (rel ⟨n - 1 - j.1, by omega⟩) * X ^ (n - 1 - j.1) := by
      intro j
      simp only [companionCharMatrix, Matrix.of_apply, companion, hi0, if_true, sub_mul]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have hfirst : (∑ j : Fin n, (if i = j then X else (0 : Polynomial ℤ)) * X ^ (n - 1 - j.1)) =
        X * X ^ (n - 1 - i.1) := by
      simp
    rw [hfirst]
    have hreindex : (∑ j : Fin n, C (rel ⟨n - 1 - j.1, by omega⟩) * X ^ (n - 1 - j.1)) =
        ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) :=
      Finset.sum_bij' (fun a _ => (⟨n - 1 - a.1, by omega⟩ : Fin n))
        (fun a _ => (⟨n - 1 - a.1, by omega⟩ : Fin n))
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun a _ => by apply Fin.ext; show n - 1 - (n - 1 - a.1) = a.1; omega)
        (fun a _ => by apply Fin.ext; show n - 1 - (n - 1 - a.1) = a.1; omega)
        (fun _ _ => rfl)
    rw [hreindex]
    have hpow : (X : Polynomial ℤ) * X ^ (n - 1 - i.1) = X ^ n := by
      have hn : 0 < n := by have := i.2; omega
      rw [hi0, Nat.sub_zero, mul_comm]
      rw [show (X : Polynomial ℤ) ^ (n - 1) * X = X ^ (n - 1 + 1) from (pow_succ X (n - 1)).symm]
      congr 1
      omega
    rw [hpow]
  · rw [if_neg hi0]
    have hterm : ∀ j : Fin n, companionCharMatrix rel i j * X ^ (n - 1 - j.1) =
        (if i = j then X else (0 : Polynomial ℤ)) * X ^ (n - 1 - j.1) -
          (if i.val = j.1 + 1 then (1 : Polynomial ℤ) else 0) * X ^ (n - 1 - j.1) := by
      intro j
      simp only [companionCharMatrix, Matrix.of_apply, companion, hi0, if_false, sub_mul,
        apply_ite C, map_one, map_zero]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    have hfirst : (∑ j : Fin n, (if i = j then X else (0 : Polynomial ℤ)) * X ^ (n - 1 - j.1)) =
        X * X ^ (n - 1 - i.1) := by simp
    have hsecond : (∑ j : Fin n,
        (if i.val = j.1 + 1 then (1 : Polynomial ℤ) else 0) * X ^ (n - 1 - j.1)) =
        X ^ (n - 1 - (i.1 - 1)) := by
      rw [Finset.sum_eq_single (⟨i.1 - 1, by omega⟩ : Fin n)]
      · have heq : i.val = (⟨i.1 - 1, by omega⟩ : Fin n).1 + 1 := by
          show i.val = i.1 - 1 + 1; omega
        rw [if_pos heq]
        ring
      · intro b _ hb
        have hne : i.val ≠ b.1 + 1 := by
          intro h
          apply hb
          apply Fin.ext
          show b.1 = i.1 - 1
          omega
        rw [if_neg hne]
        ring
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfirst, hsecond]
    have hexp : n - 1 - i.1 + 1 = n - 1 - (i.1 - 1) := by omega
    rw [← hexp]
    ring

/-- The closed form itself: the reversed monomial ladder is *the* column-0
adjugate of `xI - companion rel`, obtained by cancelling `charpoly` out of
`adjugate M *ᵥ (M *ᵥ v) = det M • v` -- no cofactor expansion, no
determinant search, just the single `mulVec` identity above plus the
standard adjugate/determinant cancellation. -/
theorem companionCharMatrix_adjugate_mulVec_zero {n : ℕ} (rel : Fin n → ℤ) (hn : 0 < n) :
    (Matrix.adjugate (companionCharMatrix rel)).mulVec
        (Pi.single (⟨0, hn⟩ : Fin n) (1 : Polynomial ℤ)) =
      fun i : Fin n => X ^ (n - 1 - i.1) := by
  have hM : (companionCharMatrix rel).mulVec (fun i : Fin n => X ^ (n - 1 - i.1)) =
      (X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ)) •
        Pi.single (⟨0, hn⟩ : Fin n) (1 : Polynomial ℤ) := by
    rw [companionCharMatrix_mulVec_reversedMonomials]
    funext k
    by_cases hk : k.1 = 0
    · rw [if_pos hk]
      have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
      rw [hk0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [if_neg hk]
      have hkne : k ≠ ⟨0, hn⟩ := fun h => hk (by rw [h])
      rw [Pi.smul_apply, Pi.single_eq_of_ne hkne, smul_zero]
  have hkey : (Matrix.adjugate (companionCharMatrix rel)).mulVec
      ((companionCharMatrix rel).mulVec (fun i : Fin n => X ^ (n - 1 - i.1))) =
      (companionCharMatrix rel).det • (fun i : Fin n => X ^ (n - 1 - i.1)) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hM, companionCharMatrix_det, Matrix.mulVec_smul] at hkey
  have hne : (X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) : Polynomial ℤ) ≠ 0 := by
    rw [← companion_charpoly]
    exact (Matrix.charpoly_monic _).ne_zero
  funext k
  have hk := congrFun hkey k
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  exact mul_left_cancel₀ hne hk

/-! ## The left Perron eigenvector polynomial: a genuinely different closed form

Unlike the right column, the left column (adjugate of the *transpose*) is not
a monomial ladder. It's a Horner recursion through `rel`'s coefficients --
the classical "different"/dual-basis ladder. -/

/-- `companionLeftLadder n rel i`: the recursion `c₀ = 1`, `c_{i+1} = X c_i -
rel(n-1-i)`. This is the left Perron eigenvector's closed form, exposed as
data rather than as a determinant search. -/
noncomputable def companionLeftLadder (n : ℕ) (rel : Fin n → ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | i + 1 =>
      X * companionLeftLadder n rel i -
        C (if h : n - 1 - i < n then rel ⟨n - 1 - i, h⟩ else 0)

theorem companionLeftLadder_succ (n : ℕ) (rel : Fin n → ℤ) (i : ℕ) (h : i < n) :
    companionLeftLadder n rel (i + 1) =
      X * companionLeftLadder n rel i - C (rel ⟨n - 1 - i, by omega⟩) := by
  show X * companionLeftLadder n rel i -
      C (if h' : n - 1 - i < n then rel ⟨n - 1 - i, h'⟩ else 0) = _
  rw [dif_pos (by omega : n - 1 - i < n)]

/-- The single relation-lookup used by `companionLeftLadder_closed`'s closed
sum: `rel(n-1-k)` guarded so the statement type-checks for every `n`, `k`. -/
noncomputable def companionLeftCoeff (n : ℕ) (rel : Fin n → ℤ) (k : ℕ) : Polynomial ℤ :=
  C (if h : n - 1 - k < n then rel ⟨n - 1 - k, h⟩ else 0)

/-- Unwinding the recursion: `c_i = X^i - Σ_{k<i} rel(n-1-k) X^{i-1-k}`. -/
theorem companionLeftLadder_closed (n : ℕ) (rel : Fin n → ℤ) :
    ∀ i : ℕ, i < n → companionLeftLadder n rel i =
      X ^ i - ∑ k ∈ Finset.range i, companionLeftCoeff n rel k * X ^ (i - 1 - k) := by
  intro i
  induction i with
  | zero => intro _; simp [companionLeftLadder]
  | succ i ih =>
      intro hi
      have hi' : i < n := by omega
      show X * companionLeftLadder n rel i - companionLeftCoeff n rel i = _
      rw [ih hi', Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      rw [mul_sub, Finset.mul_sum]
      have hshift : (∑ k ∈ Finset.range i, X * (companionLeftCoeff n rel k *
          X ^ (i - 1 - k))) =
          ∑ k ∈ Finset.range i, companionLeftCoeff n rel k * X ^ (i - k) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_range] at hk
        rw [show i - k = (i - 1 - k) + 1 by omega]
        ring
      rw [hshift]
      have hzero : i - i = 0 := by omega
      rw [hzero, pow_zero, mul_one]
      ring

theorem companionCharMatrix_transpose_mulVec_ladder {n : ℕ} (rel : Fin n → ℤ) :
    (companionCharMatrix rel).transpose.mulVec
        (fun k : Fin n => companionLeftLadder n rel k.1) =
      fun i : Fin n =>
        if i.1 = n - 1 then X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) else 0 := by
  funext i
  show ∑ j : Fin n, (companionCharMatrix rel).transpose i j *
      companionLeftLadder n rel j.1 = _
  simp only [Matrix.transpose_apply]
  have hterm : ∀ j : Fin n, companionCharMatrix rel j i * companionLeftLadder n rel j.1 =
      (if j = i then X else (0 : Polynomial ℤ)) * companionLeftLadder n rel j.1 -
        (if j.1 = 0 then C (rel ⟨n - 1 - i.1, by omega⟩)
          else if j.1 = i.1 + 1 then (1 : Polynomial ℤ) else 0) *
          companionLeftLadder n rel j.1 := by
    intro j
    simp only [companionCharMatrix, Matrix.of_apply, companion, sub_mul]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, if_true]
    · simp only [hj0, if_false, apply_ite C, map_one, map_zero]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hfirst : (∑ j : Fin n, (if j = i then X else (0 : Polynomial ℤ)) *
      companionLeftLadder n rel j.1) = X * companionLeftLadder n rel i.1 := by
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro b _ hb; rw [if_neg hb]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfirst]
  have hn : 0 < n := by have := i.2; omega
  have hsplit : ∀ j : Fin n,
      (if j.1 = 0 then C (rel ⟨n - 1 - i.1, by omega⟩)
        else if j.1 = i.1 + 1 then (1 : Polynomial ℤ) else 0) * companionLeftLadder n rel j.1 =
      (if j.1 = 0 then C (rel ⟨n - 1 - i.1, by omega⟩) * companionLeftLadder n rel j.1 else 0) +
        (if j.1 = i.1 + 1 then companionLeftLadder n rel j.1 else 0) := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hjne : j.1 ≠ i.1 + 1 := by omega
      rw [if_pos hj0, if_pos hj0, if_neg hjne]; ring
    · by_cases hjs : j.1 = i.1 + 1
      · rw [if_neg hj0, if_neg hj0, if_pos hjs, if_pos hjs]; ring
      · rw [if_neg hj0, if_neg hj0, if_neg hjs, if_neg hjs]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have ha : (∑ j : Fin n,
      (if j.1 = 0 then C (rel ⟨n - 1 - i.1, by omega⟩) * companionLeftLadder n rel j.1
        else (0 : Polynomial ℤ))) = C (rel ⟨n - 1 - i.1, by omega⟩) := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · rw [if_pos rfl]; simp [companionLeftLadder]
    · intro b _ hb
      have h1 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
      rw [if_neg h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hb : (∑ j : Fin n,
      (if j.1 = i.1 + 1 then companionLeftLadder n rel j.1 else (0 : Polynomial ℤ))) =
      if i.1 + 1 < n then companionLeftLadder n rel (i.1 + 1) else 0 := by
    by_cases hedge : i.1 + 1 < n
    · rw [if_pos hedge]
      rw [Finset.sum_eq_single (⟨i.1 + 1, hedge⟩ : Fin n)]
      · rw [if_pos rfl]
      · intro b _ hb
        have h1 : b.1 ≠ i.1 + 1 := fun h => hb (Fin.ext h)
        rw [if_neg h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hedge]
      apply Finset.sum_eq_zero
      intro j _
      have : j.1 ≠ i.1 + 1 := by omega
      rw [if_neg this]
  rw [ha, hb]
  by_cases hedge : i.1 + 1 < n
  · rw [if_pos hedge]
    have hine : i.1 ≠ n - 1 := by omega
    rw [if_neg hine]
    show X * companionLeftLadder n rel i.1 -
        (C (rel ⟨n - 1 - i.1, by omega⟩) + companionLeftLadder n rel (i.1 + 1)) = 0
    rw [companionLeftLadder_succ n rel i.1 i.2]
    ring
  · rw [if_neg hedge]
    have hieq : i.1 = n - 1 := by omega
    rw [if_pos hieq]
    simp only [add_zero]
    show X * companionLeftLadder n rel i.1 - C (rel ⟨n - 1 - i.1, by omega⟩) =
        X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ)
    rw [companionLeftLadder_closed n rel i.1 i.2]
    rw [mul_sub, Finset.mul_sum]
    have hshift : (∑ k ∈ Finset.range i.1,
        X * (companionLeftCoeff n rel k * X ^ (i.1 - 1 - k))) =
        ∑ k ∈ Finset.range i.1, companionLeftCoeff n rel k * X ^ (i.1 - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      rw [show i.1 - k = (i.1 - 1 - k) + 1 by omega]
      ring
    rw [hshift]
    have hcoeff : ∀ k, k < i.1 → companionLeftCoeff n rel k = C (rel ⟨n - 1 - k, by omega⟩) := by
      intro k hk
      show C (if h : n - 1 - k < n then rel ⟨n - 1 - k, h⟩ else 0) = _
      rw [dif_pos (by omega : n - 1 - k < n)]
    have hreindex : (∑ k ∈ Finset.range i.1,
        companionLeftCoeff n rel k * X ^ (i.1 - k)) =
        ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), C (rel j) * X ^ (j : ℕ) := by
      refine Finset.sum_bij' (fun k _ => (⟨n - 1 - k, by omega⟩ : Fin n))
        (fun j _ => n - 1 - j.1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h
        have := Fin.ext_iff.mp h
        simp only [Fin.val_zero] at this
        omega
      · intro j hj
        rw [Finset.mem_erase] at hj
        simp only [Finset.mem_range]
        have hj0 : j.1 ≠ 0 := fun h => hj.1 (Fin.ext h)
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        show n - 1 - (n - 1 - k) = k
        omega
      · intro j hj
        rw [Finset.mem_erase] at hj
        have hj0 : j.1 ≠ 0 := fun h => hj.1 (Fin.ext h)
        apply Fin.ext
        show n - 1 - (n - 1 - j.1) = j.1
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        rw [hcoeff k hk]
        show C (rel ⟨n - 1 - k, by omega⟩) * X ^ (i.1 - k) =
          C (rel ⟨n - 1 - k, by omega⟩) * X ^ (n - 1 - k)
        congr 2
        omega
    rw [hreindex]
    have hn0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hpeel := Finset.add_sum_erase Finset.univ
      (fun j : Fin n => C (rel j) * X ^ (j : ℕ)) hn0
    have hidx : (⟨n - 1 - i.1, by omega⟩ : Fin n) = (⟨0, by omega⟩ : Fin n) := by
      apply Fin.ext; show n - 1 - i.1 = 0; omega
    rw [hidx]
    rw [← hpeel]
    have hpow : (X : Polynomial ℤ) * X ^ i.1 = X ^ n := by
      have hstep : (X : Polynomial ℤ) * X ^ i.1 = X ^ (i.1 + 1) := by ring
      rw [hstep]
      congr 1
      omega
    rw [hpow]
    ring

/-- The left closed form itself: `companionLeftLadder` is *the* column-`(n-1)`
adjugate of `(xI - companion rel)ᵀ`, by the same cancellation as the right
column -- no cofactor expansion. -/
theorem companionCharMatrix_transpose_adjugate_mulVec_last {n : ℕ} (rel : Fin n → ℤ)
    (hn : 0 < n) :
    (Matrix.adjugate (companionCharMatrix rel).transpose).mulVec
        (Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : Polynomial ℤ)) =
      fun i : Fin n => companionLeftLadder n rel i.1 := by
  have hM : (companionCharMatrix rel).transpose.mulVec
      (fun i : Fin n => companionLeftLadder n rel i.1) =
      (X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ)) •
        Pi.single (⟨n - 1, by omega⟩ : Fin n) (1 : Polynomial ℤ) := by
    rw [companionCharMatrix_transpose_mulVec_ladder]
    funext k
    by_cases hk : k.1 = n - 1
    · rw [if_pos hk]
      have hk0 : k = ⟨n - 1, by omega⟩ := Fin.ext hk
      rw [hk0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [if_neg hk]
      have hkne : k ≠ ⟨n - 1, by omega⟩ := fun h => hk (by rw [h])
      rw [Pi.smul_apply, Pi.single_eq_of_ne hkne, smul_zero]
  have hkey : (Matrix.adjugate (companionCharMatrix rel).transpose).mulVec
      ((companionCharMatrix rel).transpose.mulVec
        (fun i : Fin n => companionLeftLadder n rel i.1)) =
      (companionCharMatrix rel).transpose.det •
        (fun i : Fin n => companionLeftLadder n rel i.1) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hM, Matrix.det_transpose, companionCharMatrix_det, Matrix.mulVec_smul] at hkey
  have hne : (X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) : Polynomial ℤ) ≠ 0 := by
    rw [← companion_charpoly]
    exact (Matrix.charpoly_monic _).ne_zero
  funext k
  have hk := congrFun hkey k
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  exact mul_left_cancel₀ hne hk

/-! ### Coefficientwise facts about the left ladder, needed to read off
`ExactWeightTransportValid` letter-by-letter. -/

@[simp] theorem companionLeftLadder_zero (n : ℕ) (rel : Fin n → ℤ) :
    companionLeftLadder n rel 0 = 1 := rfl

theorem companionLeftLadder_natDegree_le (n : ℕ) (rel : Fin n → ℤ) :
    ∀ i, i < n → (companionLeftLadder n rel i).natDegree ≤ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
      intro hi
      rw [companionLeftLadder_succ n rel i (by omega)]
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      rw [max_le_iff]
      refine ⟨le_trans Polynomial.natDegree_mul_le ?_, by simp⟩
      have hi' := ih (by omega)
      simp only [Polynomial.natDegree_X]
      omega

/-- The top coefficient of the last ladder entry `c_{n-1}` is `1`: the ladder
is monic at the wraparound index, matching the charpoly's leading term. -/
theorem companionLeftLadder_coeff_last (n : ℕ) (rel : Fin n → ℤ) (hn : 0 < n) :
    (companionLeftLadder n rel (n - 1)).coeff (n - 1) = 1 := by
  rw [companionLeftLadder_closed n rel (n - 1) (by omega), Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, if_pos rfl]
  have : (∑ k ∈ Finset.range (n - 1), companionLeftCoeff n rel k * X ^ (n - 1 - 1 - k)).coeff
      (n - 1) = 0 := by
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_range] at hk
    unfold companionLeftCoeff
    rw [dif_pos (by omega : n - 1 - k < n), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg (by omega : ¬ n - 1 = n - 1 - 1 - k), mul_zero]
  rw [this, sub_zero]

/-- The closing identity: below the top coefficient, `c_{n-1}` reads off
`-rel(k+1)` -- exactly the charpoly's coupling data, one index shifted. -/
theorem companionLeftLadder_coeff_lt (n : ℕ) (rel : Fin n → ℤ) (hn : 0 < n) (k : ℕ)
    (hk : k < n - 1) :
    (companionLeftLadder n rel (n - 1)).coeff k = - rel ⟨k + 1, by omega⟩ := by
  rw [companionLeftLadder_closed n rel (n - 1) (by omega), Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, if_neg (by omega : ¬ k = n - 1), zero_sub,
    Polynomial.finsetSum_coeff]
  have hsingle : (∑ m ∈ Finset.range (n - 1), (companionLeftCoeff n rel m * X ^ (n - 1 - 1 - m)).coeff k)
      = (companionLeftCoeff n rel (n - 2 - k) * X ^ (n - 1 - 1 - (n - 2 - k))).coeff k := by
    apply Finset.sum_eq_single
    · intro m hm hne
      simp only [Finset.mem_range] at hm
      unfold companionLeftCoeff
      rw [dif_pos (by omega : n - 1 - m < n), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_neg (by omega : ¬ k = n - 1 - 1 - m), mul_zero]
    · intro hnotmem
      exact absurd (Finset.mem_range.mpr (by omega)) hnotmem
  rw [hsingle]
  unfold companionLeftCoeff
  rw [dif_pos (by omega : n - 1 - (n - 2 - k) < n), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    if_pos (by omega : k = n - 1 - 1 - (n - 2 - k)), mul_one]
  have hidx : n - 1 - (n - 2 - k) = k + 1 := by omega
  rw [show (⟨n - 1 - (n - 2 - k), by omega⟩ : Fin n) = (⟨k + 1, by omega⟩ : Fin n) from
    Fin.ext hidx]

/-! ### The determinant of the companion matrix

The determinant of `companion rel` is exactly `± rel(0)` (the constant term of the
defining relation, up to sign), independent of whether the characteristic
polynomial is irreducible. It is a unit exactly when `|rel(0)| = 1`, which is the
dominant-contracting-unit case; nothing here assumes it is not. -/

theorem companion_det_eq {n : ℕ} (hn : 0 < n) (rel : Fin n → ℤ) :
    (companion rel).det = (-1 : ℤ) ^ (n + 1) * rel ⟨0, hn⟩ := by
  have hcp : (companion rel).charpoly =
      X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) := by
    rw [Matrix.charpoly, ← companionCharMatrix_eq_charmatrix, companionCharMatrix_det]
  have heval := Matrix.eval_charpoly (companion rel) (0 : ℤ)
  rw [hcp] at heval
  have hlhs : (X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) : Polynomial ℤ).eval 0 =
      - rel ⟨0, hn⟩ := by
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hn)]
    have hsingle : (∑ j : Fin n, rel j * (0 : ℤ) ^ (j : ℕ)) = rel ⟨0, hn⟩ := by
      rw [Fintype.sum_eq_single (⟨0, hn⟩ : Fin n) (fun j hj => by
        have hjpos : 0 < (j : ℕ) := by
          rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
          · exact absurd (Fin.ext h0) hj
          · exact h0
        rw [zero_pow (Nat.pos_iff_ne_zero.mp hjpos), mul_zero])]
      norm_num
    rw [hsingle]; ring
  rw [hlhs] at heval
  have hrhs : (Matrix.scalar (Fin n) (0 : ℤ) - companion rel).det =
      (-1 : ℤ) ^ n * (companion rel).det := by
    have hz : Matrix.scalar (Fin n) (0 : ℤ) - companion rel = -companion rel := by
      simp
    rw [hz, Matrix.det_neg, Fintype.card_fin]
  rw [hrhs] at heval
  -- heval : -rel ⟨0,hn⟩ = (-1)^n * (companion rel).det
  have hsq : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
    rw [← pow_add, show n + n = 2 * n from by ring, pow_mul]; norm_num
  have hsolve : (-1 : ℤ) ^ n * (- rel ⟨0, hn⟩) = (companion rel).det := by
    have hstep : (-1 : ℤ) ^ n * (- rel ⟨0, hn⟩) =
        (-1 : ℤ) ^ n * ((-1 : ℤ) ^ n * (companion rel).det) := by rw [heval]
    rwa [← mul_assoc, hsq, one_mul] at hstep
  rw [← hsolve, pow_succ]
  ring

theorem companion_shift_sum
    {K : Type*} [CommRing K]
    (n : ℕ) (q : Fin (n + 1) → K) (z : K) :
    (∑ i : Fin (n + 1),
      (if h : i ≠ 0 then q ⟨(Fin.pred i h).1, by omega⟩ else 0) * z ^ (i : ℕ)) =
      (∑ j : Fin n, q ⟨j.1, by omega⟩ * z ^ (j : ℕ)) * z := by
  rw [Fin.sum_univ_succ]
  simp [pow_succ]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem companion_beta_sum
    {K : Type*} [CommRing K]
    (n : ℕ) (q r : Fin (n + 1) → K) (z : K)
    (hz : z ^ (n + 1) + ∑ i : Fin (n + 1), r i * z ^ (i : ℕ) = 0) :
    (∑ i : Fin (n + 1),
      ((if h : i ≠ 0 then q ⟨(Fin.pred i h).1, by omega⟩ else 0) -
        q ⟨n, by omega⟩ * r i) * z ^ (i : ℕ)) =
      (∑ i : Fin (n + 1), q i * z ^ (i : ℕ)) * z := by
  have hsplit :
      (∑ i : Fin (n + 1),
        ((if h : i ≠ 0 then q ⟨(Fin.pred i h).1, by omega⟩ else 0) -
          q ⟨n, by omega⟩ * r i) * z ^ (i : ℕ)) =
        (∑ i : Fin (n + 1),
          (if h : i ≠ 0 then q ⟨(Fin.pred i h).1, by omega⟩ else 0) *
            z ^ (i : ℕ)) -
          q ⟨n, by omega⟩ *
            (∑ i : Fin (n + 1), r i * z ^ (i : ℕ)) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    apply congrArg₂ (· - ·) rfl
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsplit, companion_shift_sum n q z]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp
  have hz' : z ^ n * z + r 0 +
      ∑ x : Fin n, r x.succ * (z ^ (x : ℕ) * z) = 0 := by
    simpa [Fin.sum_univ_succ, pow_succ, add_assoc] using hz
  have hsum : (∑ j : Fin n, q ⟨j.1, by omega⟩ * z ^ (j : ℕ)) =
      ∑ j : Fin n, q j.castSucc * z ^ (j : ℕ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rfl
  rw [hsum]
  have hlast : q ⟨n, by omega⟩ = q (Fin.last n) := by rfl
  rw [hlast]
  linear_combination -q (Fin.last n) * hz

end Foundations.CompanionCharpoly
