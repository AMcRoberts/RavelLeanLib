import Mathlib

/-! Small exact block certificates avoid expanding a large determinant.
Every matrix identity is an input to check with exact arithmetic; the
determinant consequence is proved here over any commutative field. -/
namespace Foundations.Substitutions.Model

variable {F X : Type*} [Field F] [Fintype X] [DecidableEq X] {n k : ℕ}

theorem boundary_det_from_exact_blocks (Q : Matrix X X F)
    (basis : Matrix X (Fin n ⊕ Fin k) F) (inverse : Matrix (Fin n ⊕ Fin k) X F)
    (nilpotent : Matrix (Fin n) (Fin n) F) (core : Matrix (Fin k) (Fin k) F)
    (rightInverse : basis*inverse=1)
    (blocks : inverse*Q*basis=Matrix.fromBlocks nilpotent 0 0 core) (scale : F) :
    (1-scale • Q).det=(1-scale • nilpotent).det*(1-scale • core).det := by
  have commutation := Matrix.det_one_sub_mul_comm basis (scale • (inverse*Q))
  have first : basis*(scale • (inverse*Q))=scale • Q := by
    rw [Matrix.mul_smul,← Matrix.mul_assoc,rightInverse,Matrix.one_mul]
  have second : (scale • (inverse*Q))*basis=scale • Matrix.fromBlocks nilpotent 0 0 core := by
    rw [Matrix.smul_mul,blocks]
  rw [first,second] at commutation
  have blockBoundary : (1 : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) F)-
      scale • Matrix.fromBlocks nilpotent 0 0 core=
      Matrix.fromBlocks (1-scale • nilpotent) 0 0 (1-scale • core) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks,Matrix.one_apply]
  rw [blockBoundary,Matrix.det_fromBlocks_zero₂₁] at commutation
  exact commutation

theorem strict_upper_boundary_det (N : Matrix (Fin n) (Fin n) F)
    (strict : ∀ i j, j ≤ i → N i j=0) (scale : F) : (1-scale • N).det=1 := by
  have triangular : (1-scale • N).IsUpperTriangular := by
    intro i j less
    change j < i at less
    have different : i≠j := ne_of_gt less
    simp [Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,
      different,strict i j less.le]
  rw [Matrix.det_of_isUpperTriangular triangular]
  simp [Matrix.sub_apply,Matrix.smul_apply,strict _ _ le_rfl]

end Foundations.Substitutions.Model
