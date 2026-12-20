/- Ravel Project, various models
Affine boxes before extending coefficients. Multiplication is finite
over the rational base by lifting each fibre to the algebraic closure. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitMotion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime]

abbrev rationalPower (m : ℕ) := ((𝟙 A)^m).left

theorem power_forget (m : ℕ) :
    affineMap A m 0 ≫ forgetBase A = forgetBase A ≫ rationalPower A m := by
  rw [show affineMap A m 0 ≫ forgetBase A = (affinePoint A m 0).left from pullback.lift_fst _ _ _]
  have e : affinePoint A m 0 = universal A ≫ (𝟙 A)^m := by
    rw [MonObj.comp_pow,Category.comp_id,affinePoint]
    change _ * (baseMap A ≫ (1 : geometricPoint ⟶ A)) = _
    rw [MonObj.comp_one,mul_one]
  rw [e]; rfl

theorem power_cartesian (m : ℕ) :
    IsPullback (affineMap A m 0) (forgetBase A) (forgetBase A) (rationalPower A m) := by
  apply IsPullback.of_right _ (power_forget A m) (IsPullback.of_hasPullback A.hom geometricPoint.hom).flip
  rw [show rationalPower A m ≫ A.hom = A.hom from ((𝟙 A)^m).w,affine_over]
  exact (IsPullback.of_hasPullback A.hom geometricPoint.hom).flip

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
instance forget_surjective : Surjective (forgetBase A) := by
  have : Surjective geometricPoint.hom :=
    ⟨Function.surjective_to_subsingleton (α := ClosedBase) (β := Base) _⟩
  unfold forgetBase
  infer_instance

theorem rational_finite (d : FirstLevel A p) (n : ℕ) : IsFinite (rationalPower A (p^n)) := by
  let f := rationalPower A (p^n)
  let g := affineMap A (p^n) 0
  let i := forgetBase A
  have cart : IsPullback g i i f := power_cartesian A _
  have : IsFinite g := multiplication_finite A d n
  have : IsProper (f ≫ A.hom) := by rw [show f ≫ A.hom = _ from ((𝟙 A)^(p^n)).w]; infer_instance
  have : IsProper f := IsProper.of_comp _ A.hom
  refine (IsFinite.iff_isProper_and_locallyQuasiFinite f).mpr
    ⟨inferInstance,LocallyQuasiFinite.of_finite_preimage_singleton f (fun y => ?_)⟩
  obtain ⟨z,rfl⟩ := i.surjective y
  apply ((g.finite_preimage_singleton z).image i).subset
  intro x hx
  obtain ⟨w,hw,hx'⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := f) z x
    (show f x = i z from hx).symm
  refine ⟨cart.isoPullback.inv w,?_,?_⟩
  · change g _ = _
    rw [← Scheme.Hom.comp_apply,cart.isoPullback_inv_fst,hw]
  · rw [← Scheme.Hom.comp_apply,cart.isoPullback_inv_snd,hx']

abbrev ratPatch (U : A.left.Opens) := (forgetBase A) ⁻¹ᵁ U

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem rat_affine {U : A.left.Opens} (a : IsAffineOpen U) : IsAffineOpen (ratPatch A U) := by
  have f : IsAffineHom geometricPoint.hom := by unfold geometricPoint; dsimp; infer_instance
  have : IsAffineHom (forgetBase A) := by exact MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ f
  exact a.preimage _

theorem rat_pre (U : A.left.Opens) (m : ℕ) :
    affineMap A m 0 ⁻¹ᵁ ratPatch A U = ratPatch A (rationalPower A m ⁻¹ᵁ U) := by
  rw [ratPatch,ratPatch,← Scheme.Hom.comp_preimage,power_forget,Scheme.Hom.comp_preimage]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
