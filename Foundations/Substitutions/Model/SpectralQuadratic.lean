import Foundations.Substitutions.Model.NeutralSpectrum

namespace Foundations.Substitutions.Model

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The actual least eigenvalue is a quadratic lower bound, obtained by
unitary diagonalization rather than supplied as an additional hypothesis. -/
theorem leastEigenvalue_quadratic_bound (A : Matrix V V ℝ) (hermitian : A.IsHermitian)
    (f : V → ℝ) :
    leastEigenvalue A hermitian*(∑ i, (f i)^2) ≤ dotProduct f (A.mulVec f) := by
  classical
  let m := leastEigenvalue A hermitian
  let U : Matrix V V ℝ := hermitian.eigenvectorUnitary
  have diagonalPositive : (Matrix.diagonal (fun i => hermitian.eigenvalues i-m)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr
      (Finset.inf'_le _ (Finset.mem_univ i)))
  have positive := diagonalPositive.conjTranspose_mul_mul_same U.transpose
  have unitary : U*U.transpose=1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hermitian.eigenvectorUnitary.property.2
  have spectral : A=U*Matrix.diagonal hermitian.eigenvalues*U.transpose := by
    simpa [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hermitian.spectral_theorem
  have diagonal : Matrix.diagonal (fun i => hermitian.eigenvalues i-m)=
      Matrix.diagonal hermitian.eigenvalues-m • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases equal : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,equal]
  have shifted : A-m • (1 : Matrix V V ℝ)=
      U*Matrix.diagonal (fun i => hermitian.eigenvalues i-m)*U.transpose := by
    rw [diagonal,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,unitary,← spectral]
  have shiftedPositive : (A-m • (1 : Matrix V V ℝ)).PosSemidef := by
    rw [shifted]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose] using positive
  have quadratic := shiftedPositive.dotProduct_mulVec_nonneg f
  simp only [star_trivial] at quadratic
  have identity : dotProduct f ((A-m • (1 : Matrix V V ℝ)).mulVec f)=
      dotProduct f (A.mulVec f)-m*(∑ i, (f i)^2) := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub]
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [identity] at quadratic
  exact sub_nonneg.mp quadratic

theorem gram_leastEigenvalue_quadratic_bound (B : Matrix V V ℝ) (f : V → ℝ) :
    leastEigenvalue (B.transpose*B)
      (Matrix.posSemidef_conjTranspose_mul_self B |>.isHermitian)*(∑ i, (f i)^2) ≤
        ∑ i, (B.mulVec f i)^2 := by
  have bound := leastEigenvalue_quadratic_bound (B.transpose*B)
    (Matrix.posSemidef_conjTranspose_mul_self B |>.isHermitian) f
  have gram : dotProduct f ((B.transpose*B).mulVec f)=∑ i, (B.mulVec f i)^2 := by
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    simp [dotProduct,pow_two]
  rw [gram] at bound
  exact bound

end Foundations.Substitutions.Model
