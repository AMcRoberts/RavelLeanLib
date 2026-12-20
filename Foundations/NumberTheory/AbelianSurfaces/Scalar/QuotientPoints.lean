/- Ravel Project, various models
Bijection of geometric points with the original additive quotient.
This precedes construction of a group scheme law on the target. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FourfoldPoints
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

def pointImage (x : Quad A) : closedPointsOf (closedOrbit A d H n) :=
  Additive.ofMul (orderedPoint A x ≫ forwardOver A d H n)

theorem image_onto : Function.Surjective (pointImage A d H n) := by
  intro y
  obtain ⟨z,hz⟩ := lift_orbit_point A d H n y
  obtain ⟨x,hx⟩ := ordered_surj A z.toMul
  exact ⟨x,congrArg Additive.ofMul ((congrArg (· ≫ forwardOver A d H n) hx).trans hz)⟩

theorem point_fibre (x y : Quad A) :
    pointImage A d H n x = pointImage A d H n y ↔
    projectOrbit A d.basis H n x = projectOrbit A d.basis H n y := by
  rw [projectOrbit,QuotientAddGroup.mk'_eq_mk']
  constructor
  · intro e
    let c := IsLocalRing.closedPoint Closure
    have z : globalForward A d H n ((orderedPoint A x).left c) =
        globalForward A d H n ((orderedPoint A y).left c) :=
      congrArg (fun t => t.toMul.left c) e
    obtain ⟨g,hg⟩ := (global_fibre A H n d _ _).mp z
    refine ⟨g.val,g.property,ordered_inj A (Over.OverMorphism.ext ?_)⟩
    apply section_ext (totalBase A) _ _ (orderedPoint A _).w (orderedPoint A _).w
    rw [← ordered_translate A d.basis H n x g]
    exact hg
  · rintro ⟨z,hz,rfl⟩
    apply congrArg Additive.ofMul
    apply Over.OverMorphism.ext
    change (orderedPoint A x).left ≫ globalForward A d H n =
      (orderedPoint A (x+z)).left ≫ globalForward A d H n
    rw [← ordered_translate A d.basis H n x ⟨z,hz⟩,Category.assoc,global_fixed]

def quotientPoint (x : orbitQuotient A d.basis H n) :=
  pointImage A d H n ((QuotientAddGroup.mk'_surjective (orbitKernel A d.basis H n) x).choose)

theorem quotient_point_eval (x : Quad A) :
    quotientPoint A d H n (projectOrbit A d.basis H n x) = pointImage A d H n x :=
  (point_fibre A d H n _ _).mpr (Exists.choose_spec (QuotientAddGroup.mk'_surjective _ _))

def geometricOrbit : orbitQuotient A d.basis H n ≃ closedPointsOf (closedOrbit A d H n) :=
  Equiv.ofBijective (quotientPoint A d H n) (by
    constructor
    · intro a b
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A d.basis H n) a
      obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A d.basis H n) b
      change quotientPoint A d H n (projectOrbit A d.basis H n x) =
        quotientPoint A d H n (projectOrbit A d.basis H n y) → _
      rw [quotient_point_eval,quotient_point_eval]
      exact (point_fibre A d H n x y).mp
    · intro a
      obtain ⟨x,rfl⟩ := image_onto A d H n a
      exact ⟨_,quotient_point_eval A d H n x⟩)

theorem geometric_reverse (i : Index) (y : closedPointsOf (closedOrbit A d H n)) :
    y.toMul.left ≫ globalBack A d H n i =
      liftPoint A (reverseOrbit A d.basis H n ((geometricOrbit A d H n).symm y) i) := by
  obtain ⟨x,rfl⟩ := image_onto A d H n y
  have e : (geometricOrbit A d H n).symm (pointImage A d H n x) =
      projectOrbit A d.basis H n x :=
    (geometricOrbit A d H n).symm_apply_eq.mpr (quotient_point_eval A d H n x).symm
  rw [e,back_forward]
  change ((orderedPoint A x).left ≫ globalForward A d H n) ≫ _ = _
  rw [Category.assoc,global_multiplication,← Category.assoc,ordered_eval,affine_eval,add_zero]
  rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
