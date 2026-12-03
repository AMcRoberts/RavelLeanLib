import Mathlib

/-!
# Exact neutral Hamiltonian algebra

Parameters and transport coefficients lie in the declared field K. Real
or complex Hilbert interpretation is separate. No original irreducibility
or universal coincidence assertion is an input to these finite identities.
-/
namespace Foundations.Substitutions.Model

open scoped Matrix

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K]

def survivalMatrix (beta : K) (length : V → K) (Q : Matrix V V K) : Matrix V V K :=
  fun i j => Q i j * length j / (beta * length i)

def neutralBoundary (beta : K) (length : V → K) (Q : Matrix V V K) : Matrix V V K :=
  1-survivalMatrix beta length Q

def neutralHamiltonian (beta : K) (length : V → K) (Q : Matrix V V K) : Matrix V V K :=
  (neutralBoundary beta length Q).transpose * neutralBoundary beta length Q

/-- Exact diagonal similarity, written without choosing an inverse
matrix or discarding the length normalization. -/
theorem neutral_diagonal_balance (beta : K) (nonzero : beta≠0) (length : V → K)
    (positiveLengths : ∀ i, length i≠0) (Q : Matrix V V K) :
    Matrix.diagonal (fun i => beta*length i) * neutralBoundary beta length Q =
      (Matrix.scalar V beta-Q) * Matrix.diagonal length := by
  ext i j
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,neutralBoundary,Matrix.sub_apply,
    survivalMatrix,Matrix.one_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
  by_cases same : i=j
  · subst j
    simp only [ite_true]
    field_simp [nonzero,positiveLengths i]
  · simp only [same,ite_false,zero_sub]
    field_simp [nonzero,positiveLengths i]

/-- The exact characteristic-polynomial certificate for I-P. -/
theorem survival_det_charpoly (beta : K) (nonzero : beta≠0) (length : V → K)
    (nonzeroLengths : ∀ i, length i≠0) (Q : Matrix V V K) :
    (neutralBoundary beta length Q).det=Q.charpoly.eval beta / beta^(Fintype.card V) := by
  have equality := congrArg Matrix.det (neutral_diagonal_balance beta nonzero length nonzeroLengths Q)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal] at equality
  have product : (∏ i, beta*length i)=beta^(Fintype.card V)*(∏ i, length i) := by
    rw [Finset.prod_mul_distrib]
    simp
  rw [product,← Matrix.eval_charpoly] at equality
  have lengths : (∏ i, length i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nonzeroLengths i)
  apply (eq_div_iff (pow_ne_zero _ nonzero)).mpr
  apply mul_right_cancel₀ lengths
  calc
    (neutralBoundary beta length Q).det*beta^(Fintype.card V)*(∏ i, length i)=
        beta^(Fintype.card V)*(∏ i, length i)*(neutralBoundary beta length Q).det := by ring
    _=Q.charpoly.eval beta*(∏ i, length i) := equality

/-- Exact elimination of length coordinates in the boundary determinant.
This keeps the arbitrary positive-length presentation rather than replacing
the substitution by an unweighted or specially normalized instance. -/
theorem neutral_det_unweighted (beta : K) (nonzero : beta≠0) (length : V → K)
    (nonzeroLengths : ∀ i, length i≠0) (Q : Matrix V V K) :
    (neutralBoundary beta length Q).det=(1-beta⁻¹ • Q).det := by
  have constantLengths : ∀ _ : V, (1:K)≠0 := fun _ => one_ne_zero
  have constantBoundary : neutralBoundary beta (fun _ : V => 1) Q=1-beta⁻¹ • Q := by
    ext i j
    simp [neutralBoundary,survivalMatrix,Matrix.smul_apply,div_eq_mul_inv,mul_comm]
  rw [← constantBoundary,survival_det_charpoly beta nonzero length nonzeroLengths Q,
    survival_det_charpoly beta nonzero (fun _ => 1) constantLengths Q]

/-- Determinant identity over the exact coefficient field. No numerical
eigenvalue computation is needed. -/
theorem neutral_det_certificate (beta : K) (nonzero : beta≠0) (length : V → K)
    (nonzeroLengths : ∀ i, length i≠0) (Q : Matrix V V K) :
    (neutralHamiltonian beta length Q).det=(Q.charpoly.eval beta / beta^(Fintype.card V))^2 := by
  rw [neutralHamiltonian,Matrix.det_mul,Matrix.det_transpose,survival_det_charpoly beta nonzero length nonzeroLengths Q]
  ring

theorem neutral_det_nonzero_iff (beta : K) (nonzero : beta≠0) (length : V → K)
    (nonzeroLengths : ∀ i, length i≠0) (Q : Matrix V V K) :
    (neutralHamiltonian beta length Q).det≠0 ↔ Q.charpoly.eval beta≠0 := by
  rw [neutral_det_certificate beta nonzero length nonzeroLengths Q]
  simp [nonzero]

section Real

variable (beta : ℝ) (length : V → ℝ) (Q : Matrix V V ℝ)

theorem neutral_positive_semidefinite : (neutralHamiltonian beta length Q).PosSemidef := by
  simpa only [neutralHamiltonian,Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (neutralBoundary beta length Q)

theorem neutral_positive_definite_iff_det :
    (neutralHamiltonian beta length Q).PosDef ↔ (neutralBoundary beta length Q).det≠0 := by
  constructor
  · intro positive
    have nonzero := ((Matrix.isUnit_iff_isUnit_det _).mp positive.isUnit).ne_zero
    rw [neutralHamiltonian,Matrix.det_mul,Matrix.det_transpose] at nonzero
    exact (mul_ne_zero_iff.mp nonzero).1
  · intro nonzero
    have unit : IsUnit (neutralBoundary beta length Q) := (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr nonzero)
    simpa only [neutralHamiltonian,Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (neutralBoundary beta length Q)
        (Matrix.mulVec_injective_iff_isUnit.mpr unit)

theorem neutral_gap_certificate (nonzero : beta≠0) (nonzeroLengths : ∀ i, length i≠0) :
    (neutralHamiltonian beta length Q).PosDef ↔ Q.charpoly.eval beta≠0 := by
  rw [neutral_positive_definite_iff_det,survival_det_charpoly beta nonzero length nonzeroLengths Q]
  simp [nonzero]

end Real
end Foundations.Substitutions.Model
