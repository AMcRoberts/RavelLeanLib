/- Ravel Project, various models
The geometric scheme is the pullback of the arithmetic scheme, and
the isomorphism identifies the original Galois action. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticGluing
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)
local notation "H" => L.fixingSubgroup
def fieldProjection : orbitScheme A d (H) n ⟶ fieldModel A d L n :=
  (modelIso A d L n).hom ≫ toField A d L n

theorem field_square : IsPullback (fieldProjection A d L n) (orbitBase A d (H) n)
    (fieldModelBase A d L n) (fieldExtension L) := by
  refine (IsPullback.of_hasPullback (fieldModelBase A d L n) (fieldExtension L)).of_iso
    (modelIso A d L n).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [fieldProjection,Iso.symm_hom,Iso.inv_hom_id_assoc,Iso.refl_hom,Category.comp_id]
  · rw [← model_over,Iso.symm_hom,Iso.inv_hom_id_assoc,Iso.refl_hom,Category.comp_id]
  · simp
  · simp

theorem field_projection_chart (U : QBox A) :
    oldChart A d L n U ≫ fieldProjection A d L n =
      arithProjection A d L n U ≫ fieldIn A d L n U := by
  have e : colimit.desc _ (oldCone A d L n) ≫ fieldProjection A d L n =
      colimit.desc _ (changedCone A d L n) ≫ toField A d L n := by
    change _ ≫ (inv (colimit.desc _ (oldCone A d L n)) ≫ colimit.desc _ (changedCone A d L n)) ≫ _ = _
    rw [Category.assoc,IsIso.hom_inv_id_assoc]
  have h := congrArg (fun f => colimit.ι (geoDiagram A d L n) U ≫ f) e
  rw [← Category.assoc,← Category.assoc,colimit.ι_desc,colimit.ι_desc] at h
  exact h.trans (pullback.lift_fst _ _ _)

theorem field_invariance_chart (U : QBox A) (g : H) :
    fieldChart A U (p^n) g.val ≫ localForward A d (H) n (extendBox A U) ≫ arithProjection A d L n U =
      localForward A d (H) n (extendBox A U) ≫ arithProjection A d L n U := by
  let j := CommRingCat.ofHom (geoRing A d L n U).subtype
  let i := CommRingCat.ofHom (arithRing A d L n U).subtype
  let t := fieldChart A U (p^n) g.val
  have fixed : (i ≫ j) ≫ t.appTop = i ≫ j := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    exact congrArg Subtype.val (x.property g)
  change t ≫ ((rationalSpace A U (p^n)).toSpecΓ ≫ Spec.map j) ≫ Spec.map i =
    ((rationalSpace A U (p^n)).toSpecΓ ≫ Spec.map j) ≫ Spec.map i
  rw [Category.assoc,← Spec.map_comp,← Category.assoc,Scheme.toSpecΓ_naturality,
    Category.assoc,← Spec.map_comp,fixed]

theorem field_invariant (g : H) :
    orbitMotion A d (H) n g ≫ fieldProjection A d L n = fieldProjection A d L n := by
  apply (cancel_epi (colimit.desc _ (oldCone A d L n))).mp
  apply colimit.hom_ext
  intro U
  have old : colimit.ι (geoDiagram A d L n) U ≫ colimit.desc _ (oldCone A d L n) =
      oldChart A d L n U := colimit.ι_desc _ _
  rw [← Category.assoc _ (colimit.desc _ (oldCone A d L n)),old,
    ← Category.assoc _ (colimit.desc _ (oldCone A d L n)),old]
  have := upstairs_affine A d n (extendBox A U)
  have ep : Epi (localForward A d (H) n (extendBox A U)) := by
    have := local_flat A d (H) n (extendBox A U)
    have : Surjective (localForward A d (H) n (extendBox A U)) :=
      ⟨projection_onto A d.basis (H) n (pre_stable (p := p) A n (extendBox A U).val)⟩
    exact Flat.epi_of_flat_of_surjective _
  apply (cancel_epi (localForward A d (H) n (extendBox A U))).mp
  let x := rationalEnter A U (p^n)
  let q := globalForward A d (H) n
  let j := oldChart A d L n U
  let t := fieldChart A U (p^n) g.val
  have r : x ≫ q = localForward A d (H) n (extendBox A U) ≫ j :=
    forward_restrict A d (H) n (extendBox A U)
  have e : x ≫ q ≫ orbitMotion A d (H) n g = t ≫ x ≫ q := by
    rw [show q = globalForward A d (H) n from rfl,motion_square,← Category.assoc t,field_enter,Category.assoc]
  let a := localForward A d (H) n (extendBox A U)
  let v := fieldProjection A d L n
  have h : a ≫ j ≫ orbitMotion A d (H) n g = t ≫ a ≫ j := by
    rw [← Category.assoc a,← r,Category.assoc,e]
  have k : j ≫ v = arithProjection A d L n U ≫ fieldIn A d L n U :=
    field_projection_chart A d L n U
  have b : t ≫ a ≫ arithProjection A d L n U = a ≫ arithProjection A d L n U :=
    field_invariance_chart A d L n U g
  change a ≫ j ≫ orbitMotion A d (H) n g ≫ v = a ≫ j ≫ v
  rw [← Category.assoc j,← Category.assoc a,h,Category.assoc,Category.assoc,k,
    ← Category.assoc a,← Category.assoc t,b,Category.assoc]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
