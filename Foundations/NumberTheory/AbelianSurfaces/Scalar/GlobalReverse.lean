/- Ravel Project, various models
Global coordinate morphisms from the glued quotient. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitGluing
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

def localBack (U : Box A) (i : Index) : downstairs A d H n U ⟶ (U.val i).toScheme :=
  (local_reverse A d.basis H n U.val d U.property i).choose

def localForward (U : Box A) : upstairs (p := p) A n U ⟶ downstairs A d H n U :=
  chartProjection A d.basis H n (pre_stable (p := p) A n U.val)

theorem local_product (U : Box A) (i : Index) :
    localForward A d H n U ≫ localBack A d H n U i = coordPower A U.val (p^n) i :=
  (local_reverse A d.basis H n U.val d U.property i).choose_spec.1

theorem back_natural {U V : Box A} (f : U ⟶ V) (i : Index) :
    downMap A d H n f ≫ localBack A d H n V i ≫ (V.val i).ι =
      localBack A d H n U i ≫ (U.val i).ι := by
  have := upstairs_affine A d n U
  have h := reverse_square A d.basis H n (show U.val ≤ V.val from leOfHom f) i
    (V.property i) _ _ (local_product A d H n U i) (local_product A d H n V i)
  rw [← Category.assoc]
  unfold downMap
  rw [h,Category.assoc,Scheme.homOfLE_ι]

def reverseCocone (i : Index) : Cocone (quotientDiagram A d H n) where
  pt := baseExt A
  «ι» :=
    { app := fun U => localBack A d H n U i ≫ (U.val i).ι
      naturality := by
        intro U V f
        exact (back_natural A d H n f i).trans (Category.comp_id _).symm }

def globalBack (i : Index) : orbitScheme A d H n ⟶ baseExt A :=
  colimit.desc _ (reverseCocone A d H n i)

abbrev boxMap (U : Box A) : downstairs A d H n U ⟶ orbitScheme A d H n :=
  colimit.ι (quotientDiagram A d H n) U

theorem back_restrict (U : Box A) (i : Index) :
    boxMap A d H n U ≫ globalBack A d H n i = localBack A d H n U i ≫ (U.val i).ι :=
  colimit.ι_desc (reverseCocone A d H n i) U

theorem local_global_product (U : Box A) (i : Index) :
    (localForward A d H n U ≫ boxMap A d H n U) ≫ globalBack A d H n i =
      coordPower A U.val (p^n) i ≫ (U.val i).ι := by
  rw [Category.assoc,back_restrict,← Category.assoc,local_product]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
