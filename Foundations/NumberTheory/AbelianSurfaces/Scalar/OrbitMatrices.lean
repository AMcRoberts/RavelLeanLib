/- Ravel Project, various models
Integral pushforward and pullback on finite Galois orbits and the
common word table for adjacent stages, prior to any scalar extension. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitTower
import Foundations.NumberTheory.AbelianSurfaces.Scalar.JointWords
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix CategoryTheory AlgebraicGeometry ArithmeticDiagram
open scoped CategoryTheory.MonObj Classical
noncomputable section

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} {I : Type} [Finite I] (x : I → Integral A p)

noncomputable instance stageFintype (n : ℕ) : Fintype (Stage A x n) :=
  Fintype.ofFinite _

def orbitMatrices (n : ℕ) : Galois →* Matrix (Stage A x n) (Stage A x n) ℤ :=
  Matrix.permMatrixHom.comp (stageAction A x n)

def projectionMatrix (n : ℕ) : Matrix (Stage A x n) (Stage A x (n+1)) ℤ :=
  Matrix.of fun i j => if down A x n j = i then 1 else 0

theorem push_square (n : ℕ) (g : Galois) :
    projectionMatrix A x n * orbitMatrices A x (n+1) g =
      orbitMatrices A x n g * projectionMatrix A x n := by
  let σ := stageAction A x n g
  let τ := stageAction A x (n+1) g
  change projectionMatrix A x n * τ.symm.toPEquiv.toMatrix =
    σ.symm.toPEquiv.toMatrix * projectionMatrix A x n
  rw [PEquiv.mul_toMatrix_toPEquiv,PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp only [Matrix.submatrix_apply,Equiv.symm_symm,id_eq,projectionMatrix,of_apply]
  have h : down A x n (τ j) = σ (down A x n j) := equivariant_down A x n g j
  simp only [h,Equiv.eq_symm_apply]

theorem pull_square (n : ℕ) (g : Galois) :
    (projectionMatrix A x n)ᵀ * orbitMatrices A x n g =
      orbitMatrices A x (n+1) g * (projectionMatrix A x n)ᵀ := by
  have h (m : ℕ) : (orbitMatrices A x m g⁻¹)ᵀ = orbitMatrices A x m g := by
    change ((stageAction A x m g⁻¹)⁻¹.permMatrix ℤ)ᵀ =
      (stageAction A x m g)⁻¹.permMatrix ℤ
    rw [transpose_permMatrix,map_inv,inv_inv]
  have e := congrArg Matrix.transpose (push_square A x n g⁻¹).symm
  rwa [transpose_mul,transpose_mul,h,h] at e

theorem fibre_sum_commutes (n : ℕ) (g : Galois) :
    ((projectionMatrix A x n)ᵀ * projectionMatrix A x n) * orbitMatrices A x (n+1) g =
      orbitMatrices A x (n+1) g * ((projectionMatrix A x n)ᵀ * projectionMatrix A x n) := by
  rw [Matrix.mul_assoc,push_square,← Matrix.mul_assoc,pull_square,Matrix.mul_assoc]

theorem push_onto (n : ℕ) : Function.Surjective (projectionMatrix A x n).mulVec := by
  intro y
  choose j hj using onto_down A x n
  refine ⟨∑ i, Pi.single (j i) (y i),?_⟩
  rw [Matrix.mulVec_sum]
  funext k
  rw [Finset.sum_apply,Finset.sum_eq_single k]
  · simp [Matrix.mulVec_single,projectionMatrix,Matrix.col_apply,hj]
  · intro i _ hi
    simp [Matrix.mulVec_single,projectionMatrix,Matrix.col_apply,hj,hi]
  · simp

theorem arithmetic_words (n : ℕ) :
    ∃ (m : ℕ) (w : Fin m → Galois) (c : Galois → Fin m → ℤ),
      ∀ g, (∑ i, c g i • orbitMatrices A x (n+1) (w i)) = orbitMatrices A x (n+1) g ∧
           (∑ i, c g i • orbitMatrices A x n (w i)) = orbitMatrices A x n g :=
  joint_words (orbitMatrices A x (n+1)) (orbitMatrices A x n)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
