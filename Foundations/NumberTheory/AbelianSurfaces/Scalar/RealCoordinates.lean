/- Ravel Project, various models
Lift real first-coordinate elimination back into the adelic group. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RootElimination
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField InfinitePlace.Completion
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)

def readR : InfiniteAdeleRing F →+* ℝ :=
  (extensionEmbeddingOfIsReal hv).comp (Pi.evalRingHom _ v)
def coord (g : Global F) : Four ℝ :=
  (standard _ g.1).val.map (readR hv)

omit [NumberField F] in
theorem read_insert (s : ℝ) : readR hv (localized hv s) = s := by
  change extensionEmbeddingOfIsReal hv (localized hv s v) = s
  apply Complex.ofReal_injective; rw [extensionEmbeddingOfIsReal_apply]; exact read_localized hv s

theorem coord_mul (g h : Global F) :
    coord hv (g*h) = coord hv g * coord hv h := by
  simp only [coord,Prod.fst_mul,map_mul,Units.val_mul,Matrix.map_mul]

theorem coord_one : coord hv 1 = 1 := by simp [coord]

theorem coord_cont : Continuous (coord hv) := by
  have c : Continuous (readR hv) :=
    (isometry_extensionEmbeddingOfIsReal hv).continuous.comp (continuous_apply v)
  apply continuous_matrix
  intro i j
  apply c.comp
  change Continuous (fun g : Global F => g.1.val.1.val i j)
  fun_prop

theorem coord_root (x y z : ℝ) :
    coord hv (localRoot hv x y z) = rootMatrix x y z := by
  change (rootMatrix (localized hv x) (localized hv y) (localized hv z)).map (readR hv) = _
  ext i j
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp [rootMatrix,read_insert]

theorem local_zero : localRoot hv 0 0 0 = 1 := by
  apply Prod.ext
  · refine Subtype.ext (Prod.ext (Units.ext ?_) rfl)
    change rootMatrix (localized hv 0) (localized hv 0) (localized hv 0) = _
    rw [localized_zero,root_identity]; rfl
  · rfl

theorem local_inv (x y z : ℝ) :
    (localRoot hv x y z)⁻¹ = localRoot hv (-x) (-y) (-z) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [local_law,neg_add_cancel,neg_add_cancel,show -z+z- -y*x+ -x*y = 0 by ring,local_zero]

theorem coord_opposite (x y z : ℝ) :
    coord hv (reverseRoot hv x y z) = oppositeMatrix x y z := by
  let J : Global F := (turn (InfiniteAdeleRing F),1)
  have a : coord hv J = Matrix.J (Fin 2) ℝ := by
    change (Matrix.J (Fin 2) (InfiniteAdeleRing F)).map (readR hv) = _
    rw [Matrix.map_J]
  have b : coord hv J⁻¹ = -Matrix.J (Fin 2) ℝ := by
    change (-Matrix.J (Fin 2) (InfiniteAdeleRing F)).map (readR hv) = _
    rw [Matrix.map_neg,Matrix.map_J]; exact map_neg _
  change coord hv (J * localRoot hv x y z * J⁻¹) = _
  rw [coord_mul,coord_mul,a,b,coord_root]; rfl

theorem opposite_inv (x y z : ℝ) :
    (reverseRoot hv x y z)⁻¹ = reverseRoot hv (-x) (-y) (-z) := by
  unfold reverseRoot
  simp only [_root_.mul_inv_rev,inv_inv,local_inv,mul_assoc]

theorem central_of_lines (g : Global F) (a b : ℝ)
    (p : clean (coord hv g) e₁ a) (q : clean (coord hv g) f₁ b)
    (ha : a ≠ 0) (hb : b ≠ 0) (s : ℝ) :
    g * expand hv s = expand hv s * g := by
  have law : (coord hv g)ᵀ * Matrix.J (Fin 2) ℝ * coord hv g =
      readR hv (multiplier _ g.1).val • Matrix.J (Fin 2) ℝ :=
    (baseChange (readR hv) g.1).property
  have he : coord hv (g * expand hv s) = coord hv (expand hv s * g) := by
    rw [coord_mul,coord_mul]
    have e : coord hv (expand hv s) =
        fromBlocks (axisBlock (Real.exp s)) 0 0 (axisBlock (Real.exp (-s))) := by
      have d (t : ℝ) : readR hv (factor hv t) = Real.exp t := by
        change extensionEmbeddingOfIsReal hv (factor hv t v) = _
        apply Complex.ofReal_injective; rw [extensionEmbeddingOfIsReal_apply]; exact read_factor hv t
      change (fromBlocks (axisBlock (factor hv s)) (0 : Matrix (Fin 2) (Fin 2) _)
        0 (axisBlock (factor hv (-s)))).map (readR hv) = _
      ext i j
      cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
        simp [axisBlock,d]
    rw [e]; exact commutes_axis _ _ _ _ law p q ha hb _ _
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      apply four_ext
      intro w
      by_cases hw : w = v
      · subst w
        ext i j
        have h := congrArg (fun M : Four ℝ => M i j) he
        exact (extensionEmbeddingOfIsReal_apply hv _).symm.trans
          ((congrArg Complex.ofReal h).trans (extensionEmbeddingOfIsReal_apply hv _))
      · change atPlace (infiniteRead w) (g.1 * (expand hv s).1) =
          atPlace (infiniteRead w) ((expand hv s).1 * g.1)
        rw [atPlace_mul,atPlace_mul,expand_other hv w hw,Matrix.mul_one,Matrix.one_mul]
    · exact mul_comm _ _
  · change g.2*1 = 1*g.2
    rw [one_mul,mul_one]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
