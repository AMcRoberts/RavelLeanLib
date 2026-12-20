/- Ravel Project, various models
A group scheme over a field is separated. Send the zero section
in the second coordinate to the diagonal by a triangular automorphism. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TestTranslations
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (Y : ClosedVariety) [GrpObj Y]

def shearIso : Y ⊗ Y ≅ Y ⊗ Y where
  hom := CartesianMonoidalCategory.lift (fst Y Y) (fst Y Y * snd Y Y)
  inv := CartesianMonoidalCategory.lift (fst Y Y) ((fst Y Y)⁻¹ * snd Y Y)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.comp_mul,GrpObj.comp_inv]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.comp_mul]

theorem group_separated : IsSeparated Y.hom := by
  let h : Y ⟶ Y ⊗ Y := (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ η[Y])
  have hc : IsClosedImmersion h.left := by
    have unit : IsClosedImmersion η[Y].left :=
      isClosedImmersion_of_comp_eq_id (Y := ClosedBase) Y.hom η[Y].left η[Y].w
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
  have hd : h ≫ (shearIso Y).hom = CartesianMonoidalCategory.lift (𝟙 Y) (𝟙 Y) := by
    rw [he]
    apply CartesianMonoidalCategory.hom_ext <;> simp [shearIso,MonObj.comp_mul]
  constructor
  have diag : pullback.diagonal Y.hom = (h ≫ (shearIso Y).hom).left := by
    rw [hd]
    apply pullback.hom_ext <;> simp
  rw [diag,Over.comp_left]
  infer_instance
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
