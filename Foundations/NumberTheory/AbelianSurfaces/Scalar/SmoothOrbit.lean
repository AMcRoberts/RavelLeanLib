/- Ravel Project, various models
Use translations of one smooth point, as in Mathlib's
AlgebraicGeometry.Group.Smooth, then descend smoothness via the
verified field square. The geometric model is integral. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IntermediateField
open scoped CategoryTheory.MonObj CategoryTheory.Obj CategoryTheory.MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CartesianMonoidalCategory in
theorem group_smooth_closed (X : ClosedVariety) [GrpObj X] [LocallyOfFiniteType X.hom]
    [IsIntegral X.left] : Smooth X.hom := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨y,hy,cy⟩ := nonempty_inter_closedPoints
    X.hom.dense_smoothLocus_of_perfectField.nonempty X.hom.smoothLocus.2.isLocallyClosed
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  apply top_unique
  intro z _
  by_contra miss
  obtain ⟨x,hx,cx⟩ := nonempty_inter_closedPoints (Z := (X.hom.smoothLocus : Set X.left)ᶜ)
    ⟨z,miss⟩ X.hom.smoothLocus.2.isClosed_compl.isLocallyClosed
  let u : 𝟙_ ClosedVariety ⟶ X := Over.homMk (pointOfClosedPoint X.hom x cx)
    (pointOfClosedPoint_comp _ _ _)
  let v : 𝟙_ ClosedVariety ⟶ X := Over.homMk (pointOfClosedPoint X.hom y cy)
    (pointOfClosedPoint_comp _ _ _)
  let t := GrpObj.mulRight (u⁻¹ * v)
  have hu : u ≫ t.hom = v := by
    change u ≫ (CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ (u⁻¹*v))) ≫ μ = _
    rw [← Category.assoc,comp_lift,Category.comp_id,← Category.assoc,comp_toUnit,toUnit_unit,
      Category.id_comp,← CategoryTheory.Hom.mul_def,mul_inv_cancel_left]
  let c := IsLocalRing.closedPoint Closure
  have tx : t.hom.left x = y := by
    have e := congrArg (fun a => a.left c) hu
    change t.hom.left ((pointOfClosedPoint X.hom x cx) c) = (pointOfClosedPoint X.hom y cy) c at e
    simpa only [pointOfClosedPoint_apply] using e
  have h : x ∈ t.hom.left ⁻¹ᵁ X.hom.smoothLocus := by
    change t.hom.left x ∈ X.hom.smoothLocus
    rw [tx]; exact hy
  rw! [Scheme.Hom.preimage_smoothLocus_eq,t.hom.w] at h
  exact hx h

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)

theorem arithmetic_smooth : Smooth (fieldModelBase A d L n) := by
  let H := L.fixingSubgroup
  have prop : IsProper (closedOrbit A d H n).hom := orbit_proper A d H n
  have int : IsIntegral (closedOrbit A d H n).left := orbit_integral A d H n
  have geo : Smooth (orbitBase A d H n) := group_smooth_closed (closedOrbit A d H n)
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (field_square A d L n).flip (extension_fpqc L) geo

theorem integral_after_extension :
    IsIntegral ((Over.pullback (fieldExtension L)).obj (arithObject A d L n)).left := by
  have : IsIntegral (closedOrbit A d L.fixingSubgroup n).left := orbit_integral A d L.fixingSubgroup n
  exact IsIntegral.of_isIso (geometricComparison A d L n).inv.left

theorem arithmetic_abelian_family :
    IsProper (arithObject A d L n).hom ∧ Smooth (arithObject A d L n).hom ∧
    IsIntegral (arithObject A d L n).left ∧
    IsIntegral ((Over.pullback (fieldExtension L)).obj (arithObject A d L n)).left ∧
    IsMonHom (arithIsogeny A d L n) ∧ IsFinite (arithIsogeny A d L n).left ∧
    Flat (arithIsogeny A d L n).left ∧ Surjective (arithIsogeny A d L n).left :=
  ⟨field_proper A d L n,arithmetic_smooth A d L n,field_integral A d L n,
   integral_after_extension A d L n,arithmetic_hom A d L n,arithmetic_finite A d L n,
   arithmetic_flat A d L n,arithmetic_surj A d L n⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
