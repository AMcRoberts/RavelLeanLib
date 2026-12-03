import Foundations.Substitutions.Model.ExactBlockCertificate

namespace Foundations.Substitutions.Model

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F X Y Z : Type*} [Field F]

def mapInt (A : Matrix X Y ℤ) : Matrix X Y F := A.map (Int.castRingHom F)

@[simp] theorem mapInt_mul [Fintype Y] (A : Matrix X Y ℤ) (B : Matrix Y Z ℤ) :
    mapInt (F := F) (A*B)=mapInt A*mapInt B := Matrix.map_mul

@[simp] theorem mapInt_one [Fintype X] [DecidableEq X] :
    mapInt (F := F) (1 : Matrix X X ℤ)=1 := by
  ext i j
  simp [mapInt,Matrix.one_apply]

@[simp] theorem mapInt_zsmul (c : ℤ) (A : Matrix X Y ℤ) :
    mapInt (F := F) (c • A)=(c:F) • mapInt A := by
  ext i j
  simp [mapInt,Matrix.smul_apply,smul_eq_mul]

@[simp] theorem mapInt_blocks (A : Matrix X X ℤ) (B : Matrix Y Y ℤ) :
    mapInt (F := F) (Matrix.fromBlocks A 0 0 B)=Matrix.fromBlocks (mapInt A) 0 0 (mapInt B) := by
  ext i j
  cases i <;> cases j <;> simp [mapInt,Matrix.fromBlocks]

variable [Fintype X] [DecidableEq X] {n k : ℕ}

/-- An integer certificate with one common denominator suffices. Kernel
checking uses only integer arithmetic; no rational inversion is trusted. -/
theorem boundary_det_from_scaled_integer_blocks (Q : Matrix X X ℤ)
    (basis : Matrix X (Fin n ⊕ Fin k) ℤ) (inverse : Matrix (Fin n ⊕ Fin k) X ℤ)
    (nilpotent : Matrix (Fin n) (Fin n) ℤ) (core : Matrix (Fin k) (Fin k) ℤ)
    (c : ℤ) (nonzero : (c:F)≠0)
    (rightInverse : basis*inverse=c • 1)
    (blocks : inverse*Q*basis=Matrix.fromBlocks nilpotent 0 0 core)
    (strict : ∀ i j, j ≤ i → nilpotent i j=0) (scale : F) :
    (1-scale • mapInt (F := F) Q).det=(1-(scale/(c:F)) • mapInt (F := F) core).det := by
  have mappedInverse := congrArg (mapInt (F := F)) rightInverse
  simp only [mapInt_mul,mapInt_zsmul,mapInt_one] at mappedInverse
  have mappedBlocks := congrArg (mapInt (F := F)) blocks
  simp only [mapInt_mul,mapInt_blocks] at mappedBlocks
  have rightInverseField : mapInt (F := F) basis*((c:F)⁻¹ • mapInt (F := F) inverse)=1 := by
    rw [Matrix.mul_smul,mappedInverse,smul_smul,inv_mul_cancel₀ nonzero,one_smul]
  have blocksField : ((c:F)⁻¹ • mapInt (F := F) inverse)*mapInt (F := F) Q*mapInt (F := F) basis=
      Matrix.fromBlocks ((c:F)⁻¹ • mapInt (F := F) nilpotent) 0 0 ((c:F)⁻¹ • mapInt (F := F) core) := by
    rw [Matrix.smul_mul,Matrix.smul_mul,mappedBlocks]
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks,Matrix.smul_apply]
  have equality := boundary_det_from_exact_blocks (mapInt (F := F) Q) (mapInt (F := F) basis)
    ((c:F)⁻¹ • mapInt (F := F) inverse) ((c:F)⁻¹ • mapInt (F := F) nilpotent) ((c:F)⁻¹ • mapInt (F := F) core)
    rightInverseField blocksField scale
  have nilStrict : ∀ i j, j ≤ i → ((c:F)⁻¹ • mapInt (F := F) nilpotent) i j=0 := by
    intro i j ordered
    simp [mapInt,Matrix.smul_apply,strict i j ordered]
  rw [strict_upper_boundary_det _ nilStrict,one_mul,smul_smul] at equality
  simpa only [div_eq_mul_inv] using equality

end Foundations.Substitutions.Model
