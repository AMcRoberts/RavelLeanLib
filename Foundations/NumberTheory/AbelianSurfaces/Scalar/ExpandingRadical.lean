/- Ravel Project, various models
The contact group for the first symplectic coordinate. Order of
coordinates throughout is e1,e2,f1,f2. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ShearGroup
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField
noncomputable section
variable {R : Type} [CommRing R]

def rootMatrix (x y z : R) : Four R :=
  fromBlocks !![1,-y;0,1] !![z,x;x,0] 0 !![1,0;y,1]

theorem root_product (x y z a b c : R) :
    rootMatrix x y z * rootMatrix a b c = rootMatrix (x+a) (y+b) (z+c-y*a+x*b) := by
  simp only [rootMatrix,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem root_identity : rootMatrix (0:R) 0 0 = 1 := by
  rw [rootMatrix,← fromBlocks_one]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

theorem root_inverse (x y z : R) : rootMatrix x y z * rootMatrix (-x) (-y) (-z) = 1 := by
  rw [root_product,add_neg_cancel,add_neg_cancel,show z + -z - y * -x + x * -y = 0 by ring,root_identity]

theorem root_form (x y z : R) :
    (rootMatrix x y z)ᵀ * Matrix.J (Fin 2) R * rootMatrix x y z = Matrix.J (Fin 2) R := by
  simp only [rootMatrix,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,Matrix.zero_mul,
    transpose_zero,Matrix.mul_zero,add_zero,zero_add,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_one]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]; ring

def rootGroup (x y z : R) : GSp R :=
  ⟨(⟨rootMatrix x y z,rootMatrix (-x) (-y) (-z),root_inverse _ _ _,
    mul_eq_one_comm.mp (root_inverse _ _ _)⟩,1),by
      change _ = (1:R) • _
      rw [one_smul]
      exact root_form x y z⟩

theorem root_scale (t : Rˣ) (x y z : R) :
    torus t * rootGroup x y z = rootGroup (t.val*x) (t.val*y) (t.val^2*z) * torus t := by
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) rfl
  change torusMatrix t * rootMatrix x y z = rootMatrix (t.val*x) (t.val*y) (t.val^2*z) * torusMatrix t
  have h (u : R) : t.val*u*(↑t⁻¹:R) = u := by rw [mul_right_comm,Units.mul_inv,one_mul]
  have e : t.val^2*z*(↑t⁻¹:R) = t.val*z := by rw [pow_two,mul_assoc t.val t.val z,mul_assoc,h]
  simp only [torusMatrix,rootMatrix,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [axisBlock,Matrix.mul_apply,Fin.sum_univ_two,h,e]

variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)

def localRoot (x y z : ℝ) : Global F :=
  (rootGroup (localized hv x) (localized hv y) (localized hv z),1)

omit [NumberField F] in
theorem localized_mul (s t : ℝ) : localized hv (s*t) = localized hv s * localized hv t := by
  funext w
  change localized hv (s*t) w = localized hv s w * localized hv t w
  by_cases h : w = v
  · subst w; simp [localized]
  · simp [localized,h]

omit [NumberField F] in
theorem localized_neg (s : ℝ) : localized hv (-s) = -localized hv s :=
  eq_neg_of_add_eq_zero_left (by rw [← localized_add,neg_add_cancel,localized_zero])

theorem local_law (x y z a b c : ℝ) :
    localRoot hv x y z * localRoot hv a b c =
      localRoot hv (x+a) (y+b) (z+c-y*a+x*b) := by
  apply Prod.ext
  · apply Subtype.ext
    refine Prod.ext (Units.ext ?_) (one_mul _)
    change rootMatrix (localized hv x) (localized hv y) (localized hv z) *
      rootMatrix (localized hv a) (localized hv b) (localized hv c) =
        rootMatrix (localized hv (x+a)) (localized hv (y+b)) (localized hv (z+c-y*a+x*b))
    simp only [root_product,sub_eq_add_neg,localized_add,localized_neg,localized_mul]
  · exact one_mul _

theorem local_scale (n : ℕ) (hn : 1 ≤ n) (x y z : ℝ) :
    let a := expand hv (Real.log n)
    a * localRoot hv x y z * a⁻¹ = localRoot hv (n*x) (n*y) ((n:ℝ)^2*z) := by
  have scale (i : ℕ) (u : ℝ) : (realUnit hv (Real.log n)).val ^ i * localized hv u =
      localized hv ((n:ℝ)^i * u) := by
    funext w
    change factor hv (Real.log n) w ^ i * localized hv u w = localized hv ((n:ℝ)^i * u) w
    by_cases h : w = v
    · subst w; simp [factor,localized,Real.exp_log (by exact_mod_cast hn : (0:ℝ) < n)]
    · simp [factor,localized,h]
  have one (u) := scale 1 u
  simp only [pow_one] at one
  dsimp only
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Prod.ext
  · change torus (realUnit hv (Real.log n)) * rootGroup (localized hv x) (localized hv y)
      (localized hv z) = rootGroup (localized hv (n*x)) (localized hv (n*y))
      (localized hv ((n:ℝ)^2*z)) * torus (realUnit hv (Real.log n))
    rw [root_scale,scale,one,one]
  · rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
