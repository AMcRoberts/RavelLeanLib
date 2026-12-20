/- Ravel Project, various models
Express both quotient shears as additive one-parameter groups. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SectionJet
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField
noncomputable section
variable {F : Type} [Field F] {v : InfinitePlace F} (hv : v.IsReal)

theorem localized_add (x y : ℝ) : localized hv (x+y) = localized hv x + localized hv y := by
  funext w
  change localized hv (x+y) w = localized hv x w + localized hv y w
  by_cases e : w = v
  · subst w; simp [localized]
  · simp [localized,e]

theorem shear_add (x y t s : ℝ) :
    shear hv x y (t+s) = shear hv x y t * shear hv x y s := by
  unfold shear
  rw [upper_add,add_mul,add_mul,localized_add,localized_add]

theorem shear_inverse (x y t : ℝ) : (shear hv x y t)⁻¹ = shear hv (-x) (-y) t := by
  have e : shear hv x y (-t) = shear hv (-x) (-y) t := by
    simp only [shear,neg_mul,mul_neg]
  rw [← e]
  exact (eq_inv_of_mul_eq_one_left (by rw [← shear_add,neg_add_cancel,shear_zero])).symm

variable [NumberField F]

def slide (g : Global F) (x y s : ℝ) : Global F := g * (shear hv x y s,1)

theorem slide_inv (g : Global F) (x y t : ℝ) :
    (slide hv g x y t)⁻¹ = (shear hv (-x) (-y) t,1)*g⁻¹ := by
  simp only [slide,_root_.mul_inv_rev,Prod.inv_mk,shear_inverse,inv_one]

theorem slide_a (g : Global F) (r : Parabolic) (t : ℝ) :
    slide hv g 1 0 t = g * (motion r (localized hv t) 0).val := by
  rw [slide,shear,mul_one,mul_zero,localized_zero]
  rfl

theorem slide_b (g : Global F) (r : Parabolic) (t : ℝ) :
    slide hv g 0 1 t = g * (motion r 0 (localized hv t)).val := by
  rw [slide,shear,mul_one,mul_zero,localized_zero]
  rfl

theorem dilated_inv (g : Global F) (s : ℝ) :
    (dilated hv g s)⁻¹ = ((expand hv s).1,1)*g⁻¹ := by
  rw [dilated,_root_.mul_inv_rev,expand_neg,inv_inv]
  rfl

theorem dilated_shift (g : Global F) (s t : ℝ) :
    dilated hv g (t+s) = dilated hv (dilated hv g s) t := by
  rw [dilated,neg_add_rev,← expand_add,← mul_assoc]; rfl

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
