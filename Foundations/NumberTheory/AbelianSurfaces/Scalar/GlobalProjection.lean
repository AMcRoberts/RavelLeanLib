/- Ravel Project, various models
Surjective projection from the fourth power, and all four global
multiplication identities as equalities of scheme morphisms. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SourceAtlas
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

theorem forward_natural {U V : Box A} (f : U ⟶ V) :
    sourceArrow A (p^n) f ≫ localForward A d H n V =
    localForward A d H n U ≫ downMap A d H n f := by
  have := upstairs_affine A d n U
  exact (projection_square A d.basis H n (pre_stable (p := p) A n U.val)
    (pre_stable (p := p) A n V.val) (pre_le A (p^n) (show U.val ≤ V.val from leOfHom f))).symm

def forwardCocone : Cocone (sourceDiagram A (p^n)) where
  pt := orbitScheme A d H n
  «ι» := {
    app := fun U => localForward A d H n U ≫ boxMap A d H n U
    naturality := by
      intro U V f
      have e : downMap A d H n f ≫ boxMap A d H n V = boxMap A d H n U :=
        colimit.w (quotientDiagram A d H n) f
      change sourceArrow A (p^n) f ≫ _ ≫ _ = _ ≫ 𝟙 _
      rw [← Category.assoc,forward_natural,Category.assoc,e,Category.comp_id] }

def globalForward : totalSpace A ⟶ orbitScheme A d H n :=
  inv (sourceAssembly A (p^n)) ≫ colimit.desc _ (forwardCocone A d H n)

theorem forward_restrict (U : Box A) :
    enter A (p^n) U ≫ globalForward A d H n = localForward A d H n U ≫ boxMap A d H n U := by
  rw [← assembly_chart,globalForward,Category.assoc,IsIso.hom_inv_id_assoc]
  exact colimit.ι_desc (forwardCocone A d H n) U

theorem global_onto : Function.Surjective (globalForward A d H n) := by
  intro y
  obtain ⟨U,z,hz⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (quotientDiagram A d H n) y
  have := upstairs_affine A d n U
  obtain ⟨x,hx⟩ := projection_onto A d.basis H n (pre_stable (p := p) A n U.val) z
  refine ⟨enter A (p^n) U x,?_⟩
  rw [← Scheme.Hom.comp_apply,forward_restrict,Scheme.Hom.comp_apply]
  exact (congrArg (fun t => boxMap A d H n U t) hx).trans hz

abbrev totalCoord (i : Index) : totalSpace A ⟶ baseExt A :=
  (fourProj (fun j => patch A ((⊤ : Index → (baseExt A).Opens) j)) i).left ≫ ((⊤ : Index → (baseExt A).Opens) i).ι

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem coord_restrict (V : Index → (baseExt A).Opens) (i : Index) :
    chartInclusion A (le_top : V ≤ ⊤) ≫ totalCoord A i =
      (fourProj (fun j => patch A (V j)) i).left ≫ (V i).ι := by
  have proj := congrArg (fun z => z.left) (refine_proj _ _
    (patchInclusion A (le_top : V ≤ ⊤)) i)
  rw [Over.comp_left,Over.comp_left,patch_left] at proj
  rw [chartInclusion,totalCoord,← Category.assoc,proj,Category.assoc,Scheme.homOfLE_ι]

theorem total_ext {Y : Scheme} {f g : totalSpace A ⟶ Y} (m : ℕ)
    (eq : ∀ U : Box A, enter A m U ≫ f = enter A m U ≫ g) : f = g := by
  apply (cancel_epi (sourceAssembly A m)).mp
  apply colimit.hom_ext
  intro U
  rw [← Category.assoc,← Category.assoc,assembly_chart,eq]

theorem global_multiplication (i : Index) :
    globalForward A d H n ≫ globalBack A d H n i = totalCoord A i ≫ affineMap A (p^n) 0 := by
  apply total_ext A (p^n)
  intro U
  rw [← Category.assoc,forward_restrict,local_global_product,← Category.assoc,
    enter,coord_restrict,coordPower,Category.assoc,morphismRestrict_ι,Category.assoc]
  rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
