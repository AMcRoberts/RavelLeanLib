/- Ravel Project, various models
All levels are isogenous to level zero. The arrow from level zero
becomes the original projection via the canonical source isomorphism. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FieldProper
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PersistentTorsion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)
local notation "q" => forwardOver A d H

theorem zeroKernel (k : orbitKernel A d.basis H 0) : k = 0 := by
  apply Subtype.ext
  have h := orbit_killed A d.basis H 0 k.val k.property
  rwa [pow_zero,one_smul] at h

def zeroIso : totalObject A ≅ closedOrbit A d H 0 := by
  obtain ⟨r,hr⟩ := Classical.indefiniteDescription _
    (descend_invariant A d H 0 (𝟙 (totalSpace A)) (fun g => by
      rw [zeroKernel A d H g,totalMove,onFour_zero]; rfl)).exists
  have h : globalForward A d H 0 ≫ r = 𝟙 _ := hr
  have := quotient_effective A d H 0
  have base : r ≫ totalBase A = orbitBase A d H 0 := by
    rw [← cancel_epi (globalForward A d H 0),← Category.assoc,h,Category.id_comp,orbitBase,composite_base]
  exact ⟨q 0,Over.homMk r base,Over.OverMorphism.ext h,by
    rw [← cancel_epi (q 0),← Category.assoc,show (q 0) ≫ Over.homMk r base = 𝟙 _ from
      Over.OverMorphism.ext h,Category.id_comp,Category.comp_id]⟩

instance zeroHom : IsMonHom (zeroIso A d H).hom := projection_hom A d H 0

def geoIsogeny : closedOrbit A d H 0 ⟶ closedOrbit A d H n :=
  (zeroIso A d H).inv ≫ q n

instance geoHom : IsMonHom (geoIsogeny A d H n) := by unfold geoIsogeny; infer_instance

theorem geo_factor : globalForward A d H 0 ≫ (geoIsogeny A d H n).left =
    globalForward A d H n :=
  congrArg (fun a => a.left) ((zeroIso A d H).hom_inv_id_assoc (q n))

theorem geo_motion (g : H) :
    orbitMotion A d H 0 g ≫ (geoIsogeny A d H n).left =
      (geoIsogeny A d H n).left ≫ orbitMotion A d H n g := by
  have := quotient_effective A d H 0
  apply (cancel_epi (globalForward A d H 0)).mp
  rw [motion_square_assoc,geo_factor,← Category.assoc,geo_factor,motion_square]

instance geo_finite : IsFinite (geoIsogeny A d H n).left := by
  have : IsFinite (q n).left := global_finite A d H n
  rw [geoIsogeny,Over.comp_left]
  infer_instance

instance geo_flat : Flat (geoIsogeny A d H n).left := by
  have : Flat (q n).left := global_flat A d H n
  rw [geoIsogeny,Over.comp_left]
  infer_instance

instance geo_surj : Surjective (geoIsogeny A d H n).left := by
  have : Surjective (q n).left := ⟨global_onto A d H n⟩
  rw [geoIsogeny,Over.comp_left]
  infer_instance
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
