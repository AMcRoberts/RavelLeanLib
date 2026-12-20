/- Ravel Project, various models
A group scheme over a field is separated. Send the zero section
in the second coordinate to the diagonal by a triangular automorphism. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticComparison
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {L : IntermediateField ℚ Closure} (Y : FieldVariety L) [GrpObj Y]

def fieldShearIso : Y ⊗ Y ≅ Y ⊗ Y where
  hom := CartesianMonoidalCategory.lift (fst Y Y) (fst Y Y * snd Y Y)
  inv := CartesianMonoidalCategory.lift (fst Y Y) ((fst Y Y)⁻¹ * snd Y Y)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.comp_mul,GrpObj.comp_inv]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.comp_mul]

theorem field_separated : IsSeparated Y.hom := by
  let h : Y ⟶ Y ⊗ Y := (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ η[Y])
  have hc : IsClosedImmersion h.left := by
    have unit : IsClosedImmersion η[Y].left :=
      isClosedImmersion_of_comp_eq_id (Y := numberBase L) Y.hom η[Y].left η[Y].w
    have c : IsClosedImmersion (𝟙 Y ⊗ₘ η[Y]).left := by
      rw [Over.tensorHom_left]
      exact MorphismProperty.pullbackMap (P := @IsClosedImmersion)
        (show IsClosedImmersion (𝟙 Y.left) from inferInstanceAs (IsClosedImmersion (𝟙 Y.left)))
        unit (Category.id_comp Y.hom).symm η[Y].w.symm
    unfold h
    rw [Over.comp_left]
    infer_instance
  have he : h = CartesianMonoidalCategory.lift (𝟙 Y) (1 : Y ⟶ Y) := by
    have u : (ρ_ Y).inv = CartesianMonoidalCategory.lift (𝟙 Y) (toUnit Y) := by
      apply (cancel_mono (ρ_ Y).hom).mp
      rw [Iso.inv_hom_id,lift_rightUnitor_hom]
    rw [show h = (ρ_ Y).inv ≫ _ from rfl,u,lift_map,Category.comp_id]
    rfl
  have hd : h ≫ (fieldShearIso Y).hom = CartesianMonoidalCategory.lift (𝟙 Y) (𝟙 Y) := by
    rw [he]
    apply CartesianMonoidalCategory.hom_ext <;> simp [fieldShearIso,MonObj.comp_mul]
  constructor
  have diag : pullback.diagonal Y.hom = (h ≫ (fieldShearIso Y).hom).left := by
    rw [hd]
    apply pullback.hom_ext <;> simp
  rw [diag,Over.comp_left]
  infer_instance
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)
local notation "H" => L.fixingSubgroup

theorem extension_fpqc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
    (fieldExtension L) :=
  ⟨⟨fieldSurj L,fieldFlat L⟩,
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom L.val.toRingHom)))⟩

theorem field_proper : IsProper (fieldModelBase A d L n) := by
  have := orbit_proper A d (H) n
  have ft : LocallyOfFiniteType (fieldModelBase A d L n) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (field_square A d L n).flip
      (extension_fpqc L) inferInstance
  have uc : UniversallyClosed (fieldModelBase A d L n) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (field_square A d L n).flip
      (extension_fpqc L) inferInstance
  have sep : IsSeparated (fieldModelBase A d L n) := field_separated (arithObject A d L n)
  constructor

theorem field_integral : IsIntegral (fieldModel A d L n) := by
  have ig := orbit_integral A d (H) n
  have sur := (extension_cover (field_square A d L n)).2.1
  have ir : IrreducibleSpace ↥(fieldModel A d L n) :=
    (fieldProjection A d L n).surjective.irreducibleSpace (fieldProjection A d L n).continuous
  have red : IsReduced (fieldModel A d L n) := by
    apply (IsReduced.iff_of_openCover _ (Scheme.IsLocallyDirected.openCover (fieldDiagram A d L n))).mpr
    intro U
    have tr := isReduced_of_isOpenImmersion (boxMap A d (H) n (extendBox A U))
    have geo : _root_.IsReduced (geoRing A d L n U) :=
      (affine_isReduced_iff (CommRingCat.of (geoRing A d L n U))).mp tr
    have ar : _root_.IsReduced (arithRing A d L n U) :=
      isReduced_of_injective (arithRing A d L n U).subtype Subtype.val_injective
    change IsReduced (Spec (CommRingCat.of (arithRing A d L n U)))
    infer_instance
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
