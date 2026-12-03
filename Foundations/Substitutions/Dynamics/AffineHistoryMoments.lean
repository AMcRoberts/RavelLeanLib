import Mathlib

/-!
# Exact moments before merging actual affine histories

The augmentation coordinate has value one. It is bookkeeping, not an extra
ORIGINAL incidence factor. Affine transport acts by matrix congruence on the
full moment matrix. All algebraic laws hold over arbitrary commutative rings;
real positivity is used only for the variance witness extraction.
-/
namespace Foundations.Substitutions.Dynamics.AffineHistoryMoments

variable {R A I : Type*} [CommRing R] [Fintype A] [DecidableEq A]

def augment (x : A → R) : Option A → R
  | none => 1
  | some i => x i

def affineMatrix (M : Matrix A A R) (digit : A → R) : Matrix (Option A) (Option A) R
  | none, none => 1
  | none, some _ => 0
  | some i, none => digit i
  | some i, some j => M i j

def atom (weight : R) (x : A → R) : Matrix (Option A) (Option A) R :=
  weight • Matrix.vecMulVec (augment x) (augment x)

def advance (M : Matrix A A R) (digit : A → R)
    (Q : Matrix (Option A) (Option A) R) : Matrix (Option A) (Option A) R :=
  affineMatrix M digit*Q*(affineMatrix M digit).transpose

theorem affine_apply (M : Matrix A A R) (digit x : A → R) :
    (affineMatrix M digit).mulVec (augment x)=augment (M.mulVec x+digit) := by
  ext i
  cases i with
  | none => simp [Matrix.mulVec,dotProduct,Fintype.sum_option,affineMatrix,augment]
  | some i =>
    simp [Matrix.mulVec,dotProduct,Fintype.sum_option,affineMatrix,augment,add_comm]

theorem advance_atom (M : Matrix A A R) (digit x : A → R) (weight : R) :
    advance M digit (atom weight x)=atom weight (M.mulVec x+digit) := by
  simp only [advance,atom,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.vecMul_transpose,affine_apply]

theorem advance_add (M : Matrix A A R) (digit : A → R)
    (Q P : Matrix (Option A) (Option A) R) :
    advance M digit (Q+P)=advance M digit Q+advance M digit P := by
  simp only [advance,Matrix.mul_add,Matrix.add_mul]

theorem advance_smul (M : Matrix A A R) (digit : A → R)
    (Q : Matrix (Option A) (Option A) R) (p : R) :
    advance M digit (p • Q)=p • advance M digit Q := by
  simp only [advance,Matrix.mul_smul,Matrix.smul_mul]

theorem advance_sum [Fintype I] (M : Matrix A A R) (digit : A → R)
    (Q : I → Matrix (Option A) (Option A) R) :
    advance M digit (∑ i, Q i)=∑ i, advance M digit (Q i) := by
  simp only [advance,Matrix.mul_sum,Matrix.sum_mul]

def moments [Fintype I] (weight : I → R) (x : I → A → R) :
    Matrix (Option A) (Option A) R := ∑ i, atom (weight i) (x i)

/-- All histories are transported BEFORE their moments are summed.
No bounded-history sample or representative replaces this identity. -/
theorem advance_moments [Fintype I] (M : Matrix A A R) (digit : A → R)
    (weight : I → R) (x : I → A → R) :
    advance M digit (moments weight x)=moments weight (fun i => M.mulVec (x i)+digit) := by
  simp only [moments,advance_sum,advance_atom]

def covarianceNumerator (Q : Matrix (Option A) (Option A) R) : Matrix A A R :=
  fun i j => Q none none*Q (some i) (some j)-Q (some i) none*Q none (some j)

def varianceNumerator (Q : Matrix (Option A) (Option A) R) : R :=
  ∑ i, covarianceNumerator Q i i

def firstColumn (Q : Matrix (Option A) (Option A) R) : Option A → R := fun i => Q i none
def firstRow (Q : Matrix (Option A) (Option A) R) : Option A → R := fun j => Q none j

def centered (Q : Matrix (Option A) (Option A) R) : Matrix (Option A) (Option A) R :=
  Q none none • Q-Matrix.vecMulVec (firstColumn Q) (firstRow Q)

theorem mass_advance (M : Matrix A A R) (digit : A → R)
    (Q : Matrix (Option A) (Option A) R) : advance M digit Q none none=Q none none := by
  simp [advance,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,affineMatrix]

theorem column_advance (M : Matrix A A R) (digit : A → R)
    (Q : Matrix (Option A) (Option A) R) :
    firstColumn (advance M digit Q)=(affineMatrix M digit).mulVec (firstColumn Q) := by
  ext i
  cases i <;> simp [firstColumn,advance,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    Matrix.transpose_apply,Fintype.sum_option,affineMatrix]

theorem row_advance (M : Matrix A A R) (digit : A → R)
    (Q : Matrix (Option A) (Option A) R) :
    firstRow (advance M digit Q)=(affineMatrix M digit).mulVec (firstRow Q) := by
  ext i
  cases i <;> simp [firstRow,advance,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    Matrix.transpose_apply,Fintype.sum_option,affineMatrix,mul_comm]

theorem centered_advance (M : Matrix A A R) (digit : A → R)
    (Q : Matrix (Option A) (Option A) R) :
    centered (advance M digit Q)=advance M digit (centered Q) := by
  unfold centered
  rw [mass_advance,column_advance,row_advance]
  simp only [advance,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

theorem centered_none_row (Q : Matrix (Option A) (Option A) R) (i : Option A) :
    centered Q none i=0 := by
  simp [centered,firstColumn,firstRow,Matrix.vecMulVec_apply]

theorem centered_none_column (Q : Matrix (Option A) (Option A) R) (i : Option A) :
    centered Q i none=0 := by
  simp [centered,firstColumn,firstRow,Matrix.vecMulVec_apply,mul_comm]

theorem centered_some (Q : Matrix (Option A) (Option A) R) (i j : A) :
    centered Q (some i) (some j)=covarianceNumerator Q i j := rfl

/-- Every prefix digit cancels from the transported WITHIN-edge covariance.
Creation at a merge is kept separately. Original M need not be invertible. -/
theorem covariance_advance (M : Matrix A A R) (digit : A → R)
    (Q : Matrix (Option A) (Option A) R) :
    covarianceNumerator (advance M digit Q)=M*covarianceNumerator Q*M.transpose := by
  ext i j
  rw [← centered_some,centered_advance]
  simp [advance,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_option,affineMatrix,
    centered_none_row,centered_none_column,centered_some]

theorem covariance_smul (Q : Matrix (Option A) (Option A) R) (p : R) :
    covarianceNumerator (p • Q)=p^2 • covarianceNumerator Q := by
  ext i j
  simp only [covarianceNumerator,Matrix.smul_apply,smul_eq_mul]
  ring

theorem covariance_atom (weight : R) (x : A → R) :
    covarianceNumerator (atom weight x)=0 := by
  ext i j
  simp [covarianceNumerator,atom,augment,Matrix.vecMulVec_apply]
  ring

/-- The exact creation term when two previously deterministic histories
merge into the same observed state. Its direction is the ORIGINAL count
difference; no tensor factor is reclassified as an original factor. -/
theorem covariance_two_atoms (u v : R) (x y : A → R) :
    covarianceNumerator (atom u x+atom v y)=
      (u*v) • Matrix.vecMulVec (x-y) (x-y) := by
  ext i j
  simp only [covarianceNumerator,Matrix.add_apply,atom,Matrix.smul_apply,
    smul_eq_mul,Matrix.vecMulVec_apply,augment,Pi.sub_apply]
  ring

theorem covariance_reference_invariant (Q : Matrix (Option A) (Option A) R)
    (shift : A → R) : covarianceNumerator (advance 1 shift Q)=covarianceNumerator Q := by
  rw [covariance_advance]
  simp

theorem scalar_pair_identity [Fintype I] (weight value : I → R) :
    (∑ i, ∑ j, weight i*weight j*(value i-value j)^2)=
      2*((∑ i, weight i)*(∑ i, weight i*(value i)^2)-(∑ i, weight i*value i)^2) := by
  have term (i j : I) : weight i*weight j*(value i-value j)^2=
      (weight i*(value i)^2)*weight j+weight i*(weight j*(value j)^2)-
        (2*(weight i*value i))*(weight j*value j) := by ring
  have inner (i : I) :
      (∑ j, weight i*weight j*(value i-value j)^2)=
        (weight i*(value i)^2)*(∑ j, weight j)+weight i*(∑ j, weight j*(value j)^2)-
          (2*(weight i*value i))*(∑ j, weight j*value j) := by
    simp_rw [term]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  simp_rw [inner]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
  ring

def pairSpread [Fintype I] (weight : I → R) (x : I → A → R) : R :=
  ∑ a, ∑ i, ∑ j, weight i*weight j*(x i a-x j a)^2

/-- This equality lets exact moment propagation measure the full
same-state count spread without enumerating exponentially many paths. -/
theorem pairSpread_eq_moments [Fintype I] (weight : I → R) (x : I → A → R) :
    pairSpread weight x=2*varianceNumerator (moments weight x) := by
  unfold pairSpread varianceNumerator covarianceNumerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [scalar_pair_identity]
  simp only [moments,Matrix.sum_apply,atom,Matrix.smul_apply,smul_eq_mul,
    Matrix.vecMulVec_apply,augment,mul_one,one_mul,pow_two,mul_assoc]

section Positive
variable [Fintype I]

theorem pairSpread_nonneg (weight : I → ℝ) (x : I → A → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) : 0 ≤ pairSpread weight x := by
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg (nonnegative i) (nonnegative j)) (sq_nonneg _)

theorem pairSpread_zero_iff (weight : I → ℝ) (x : I → A → ℝ)
    (positive : ∀ i, 0 < weight i) :
    pairSpread weight x=0 ↔ ∀ i j, x i=x j := by
  constructor
  · intro zero i j
    ext a
    have coord := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha =>
      Finset.sum_nonneg (fun i hi => Finset.sum_nonneg (fun j hj =>
        mul_nonneg (mul_nonneg (positive i).le (positive j).le) (sq_nonneg _))))).mp zero a
      (Finset.mem_univ _)
    have left := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
      Finset.sum_nonneg (fun j hj =>
        mul_nonneg (mul_nonneg (positive i).le (positive j).le) (sq_nonneg _)))).mp coord i
      (Finset.mem_univ _)
    have right := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      mul_nonneg (mul_nonneg (positive i).le (positive j).le) (sq_nonneg _))).mp left j
      (Finset.mem_univ _)
    have hs := (mul_eq_zero.mp right).resolve_left (mul_pos (positive i) (positive j)).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro same
    unfold pairSpread
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [congrFun (same i j) a,sub_self]
    ring

end Positive

end Foundations.Substitutions.Dynamics.AffineHistoryMoments
