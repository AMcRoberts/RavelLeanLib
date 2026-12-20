/- Ravel Project, various models
The compact weight action, constructed at one real place inside GSp4. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FramePaths
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti NumberField Matrix
noncomputable section

def realBlock (U : Plane) : Four ℝ :=
  fromBlocks (U.map Complex.re) (-(U.map Complex.im)) (U.map Complex.im) (U.map Complex.re)

theorem orthogonal_block (U : Plane) (hu : Uᴴ * U = 1) :
    (realBlock U)ᵀ * realBlock U = 1 := by
  let A := U.map Complex.re
  let B := U.map Complex.im
  have re : Aᵀ * A + Bᵀ * B = 1 := by
    ext i j
    have h := congrArg Complex.re (congrArg (fun M : Plane => M i j) hu)
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,apply_ite] at h
    simp [A,B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
    by_cases he : i = j <;> simp only [he,if_true,if_false] at h ⊢ <;> linarith
  have im : Aᵀ * B = Bᵀ * A := by
    ext i j
    have h := congrArg Complex.im (congrArg (fun M : Plane => M i j) hu)
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,apply_ite] at h
    simp [A,B,Matrix.mul_apply,Fin.sum_univ_two]
    linarith
  change (fromBlocks A (-B) B A)ᵀ * fromBlocks A (-B) B A = _
  rw [fromBlocks_transpose,fromBlocks_multiply]
  simp only [transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,im,neg_add_cancel,
    re,add_comm (Bᵀ * B),fromBlocks_one]

theorem real_block_form (U : Plane) (hu : Uᴴ * U = 1) :
    (realBlock U)ᵀ * Matrix.J (Fin 2) ℝ * realBlock U = Matrix.J (Fin 2) ℝ := by
  have comm : Matrix.J (Fin 2) ℝ * realBlock U = realBlock U * Matrix.J (Fin 2) ℝ := by
    simp [Matrix.J,realBlock,fromBlocks_multiply]
  rw [Matrix.mul_assoc,comm,← Matrix.mul_assoc,orthogonal_block U hu,one_mul]

theorem real_block_action (U : Plane) :
    (realBlock U).map Complex.ofRealHom * basisFrame = basisFrame * U := by
  rw [realBlock,fromBlocks_map,basisFrame,fromBlocks_mul_fromRows,fromRows_mul]
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,Matrix.smul_mul]
  ext i j
  cases i <;> simp [fromRows,Sum.elim] <;> apply Complex.ext <;> simp

variable {F : Type} [Field F] {v : InfinitePlace F} (hv : v.IsReal)

open scoped Classical in
def singleBlock (U : Plane) : Four (InfiniteAdeleRing F) :=
  Matrix.of fun i j w => if h : w = v then h.symm ▸ insertReal hv (realBlock U i j)
    else (1 : Four w.Completion) i j

theorem single_here (U : Plane) :
    (singleBlock hv U).map (infiniteRead v) = (realBlock U).map Complex.ofRealHom := by
  ext i j
  change InfinitePlace.Completion.extensionEmbedding v (singleBlock hv U i j v) = _
  classical
  change InfinitePlace.Completion.extensionEmbedding v (if h : v = v then h.symm ▸ insertReal hv (realBlock U i j) else (1 : Four v.Completion) i j) = _
  rw [dif_pos rfl]; exact read_real hv _

theorem single_away (U : Plane) (w : InfinitePlace F) (hw : w ≠ v) :
    (singleBlock hv U).map (infiniteRead w) = 1 := by
  ext i j
  change InfinitePlace.Completion.extensionEmbedding w (singleBlock hv U i j w) = _
  classical
  change InfinitePlace.Completion.extensionEmbedding w (if h : w = v then h.symm ▸ insertReal hv (realBlock U i j) else (1 : Four w.Completion) i j) = _
  rw [dif_neg hw]; simp [Matrix.one_apply,apply_ite]

theorem four_ext {A B : Four (InfiniteAdeleRing F)}
    (h : ∀ w, A.map (infiniteRead w) = B.map (infiniteRead w)) : A = B := by
  apply Matrix.ext; intro i j; funext w
  apply (InfinitePlace.Completion.extensionEmbedding w).injective
  exact congrArg (fun M : Four ℂ => M i j) (h w)

theorem single_orthogonal (U : Plane) (hu : Uᴴ * U = 1) :
    (singleBlock hv U)ᵀ * singleBlock hv U = 1 := by
  apply four_ext
  intro w
  rw [Matrix.map_mul,Matrix.transpose_map]
  by_cases hw : w = v
  · subst w
    rw [single_here,← Matrix.transpose_map,← Matrix.map_mul,orthogonal_block U hu]
    simp
  · rw [single_away hv U w hw]; simp

theorem single_form (U : Plane) (hu : Uᴴ * U = 1) :
    (singleBlock hv U)ᵀ * Matrix.J (Fin 2) (InfiniteAdeleRing F) * singleBlock hv U =
      Matrix.J (Fin 2) (InfiniteAdeleRing F) := by
  apply four_ext
  intro w
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,Matrix.map_J]
  by_cases hw : w = v
  · subst w
    rw [single_here,← Matrix.transpose_map,← Matrix.map_J (Fin 2) Complex.ofRealHom,
      ← Matrix.map_mul,← Matrix.map_mul,real_block_form U hu]
  · rw [single_away hv U w hw]; simp

def unitaryLift (U : Plane) (hu : Uᴴ * U = 1) : Arch F :=
  ⟨(⟨singleBlock hv U,(singleBlock hv U)ᵀ,
      mul_eq_one_comm.mp (single_orthogonal hv U hu),single_orthogonal hv U hu⟩,1),by
    change _ = (1:InfiniteAdeleRing F) • _
    rw [one_smul]
    exact single_form hv U hu⟩

theorem unitary_here (U : Plane) (hu : Uᴴ * U = 1) (a : Arch F) :
    movingFrame (a * unitaryLift hv U hu) v = movingFrame a v * U := by
  rw [movingFrame,atPlace_mul,Matrix.mul_assoc]
  change _ * ((singleBlock hv U).map (infiniteRead v) * basisFrame) = _
  rw [single_here,real_block_action,← Matrix.mul_assoc]
  rfl

theorem unitary_other (U : Plane) (hu : Uᴴ * U = 1) (a : Arch F)
    (w : InfinitePlace F) (hw : w ≠ v) :
    movingFrame (a * unitaryLift hv U hu) w = movingFrame a w := by
  rw [movingFrame,atPlace_mul]
  change _ * (singleBlock hv U).map (infiniteRead w) * basisFrame = _
  rw [single_away hv U w hw,Matrix.mul_one]
  rfl

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
