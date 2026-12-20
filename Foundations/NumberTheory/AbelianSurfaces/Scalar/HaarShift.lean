/- Ravel Project, various models
Cancel the modular function on the exact patch translations. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RadicalChart
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory MeasureTheory.Measure Betti NumberField Set
open scoped NNReal Pointwise
noncomputable section

theorem right_preserved {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (dg : Measure G) [IsHaarMeasure dg] [InnerRegular dg]
    (g : G) (h : modularCharacter g = 1) (E : Set G) :
    dg.inv ((fun z => g⁻¹ * z) ⁻¹' E) = dg.inv E := by
  rw [inv_apply,inv_apply]
  have eq : ((fun z => g⁻¹ * z) ⁻¹' E)⁻¹ = (fun x => x*g) ⁻¹' E⁻¹ := by
    ext x
    change g⁻¹*x⁻¹ ∈ E ↔ (x*g)⁻¹ ∈ E
    rw [_root_.mul_inv_rev]
  rw [eq]
  have e := map_right_mul_eq_modularCharacterFun_smul dg g
  rw [show modularCharacterFun g = 1 from h,one_smul] at e
  exact ((MeasurableEquiv.mulRight g).map_apply E⁻¹ (μ := dg)).symm.trans
    (congrArg (fun d : Measure G => d E⁻¹) e)

variable {F : Type} [Field F] [NumberField F] {v : InfinitePlace F} (hv : v.IsReal)

theorem root_character (η : Global F →* ℝ≥0) (x y z : ℝ) : η (localRoot hv x y z) = 1 := by
  let a := expand hv (Real.log 2)
  let k := localRoot hv x y (z/3)
  have e : a*k = localRoot hv x y z * k * a := by
    apply mul_inv_eq_iff_eq_mul.mp
    have b := local_scale hv 2 (by decide) x y (z/3)
    dsimp only at b
    norm_num at b
    unfold a k
    rw [b,local_law]
    congr 1 <;> ring
  have nz (g : Global F) : η g ≠ 0 := ((Group.isUnit g).map η).ne_zero
  have h := congrArg η e
  simp only [map_mul] at h
  rw [mul_comm (η a)] at h
  exact mul_right_cancel₀ (nz k) ((mul_right_cancel₀ (nz a) h.symm).trans (one_mul _).symm)

theorem expansion_character (η : Global F →* ℝ≥0) (s : ℝ) :
    η (expand hv s) = 1 := by
  have h (z : ℝ) : η (expand hv z) = η (expand hv (-z)) := by
    let J : Global F := (turn (InfiniteAdeleRing F),1)
    have e := congrArg η (flip_real hv z)
    rw [map_mul,map_mul,mul_comm] at e
    exact mul_right_cancel₀ ((Group.isUnit J).map η).ne_zero e
  calc
    _ = η (expand hv (s/2)) * η (expand hv (s/2)) := by rw [← map_mul,expand_add,add_halves]
    _ = 1 := by
      conv_lhs => lhs; rw [h (s/2)]
      rw [← map_mul,expand_add,neg_add_cancel,expand_zero,map_one]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
