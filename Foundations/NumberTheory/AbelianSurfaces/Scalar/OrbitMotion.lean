/- Ravel Project, various models
The Galois descent datum on the global quotient and its evaluation
on the geometric quotient. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FieldMotion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)
local notation "q" => globalForward A d H n

theorem shift_onto (g : H) : Function.Surjective (shiftConjugate A d H n g) := by
  intro k
  refine ⟨shiftConjugate A d H n g⁻¹ k,Subtype.ext ?_⟩
  funext i
  change action A g.val (action A (g.val)⁻¹ (k.val i)) = _
  change (action A g.val * action A g.val⁻¹) (k.val i) = _
  rw [← map_mul,mul_inv_cancel,map_one]; rfl

theorem motion_exists (g : H) :
    ∃! f : orbitScheme A d H n ⟶ orbitScheme A d H n,
      (q) ≫ f = sourceMotion A g.val ≫ q := by
  apply descend_invariant
  intro k
  obtain ⟨u,rfl⟩ := shift_onto A d H n g k
  rw [← Category.assoc,← shift_conjugacy,Category.assoc,global_fixed]

def orbitMotion (g : H) := (motion_exists A d H n g).choose

@[reassoc] theorem motion_square (g : H) :
    (q) ≫ orbitMotion A d H n g = sourceMotion A g.val ≫ q :=
  (motion_exists A d H n g).choose_spec.1

theorem motion_base (g : H) :
    orbitMotion A d H n g ≫ orbitBase A d H n = orbitBase A d H n ≫ baseMotion g.val := by
  have := quotient_effective A d H n
  apply (cancel_epi (q)).mp
  rw [motion_square_assoc,orbitBase,composite_base,← Category.assoc (q),composite_base,
    source_motion_base]

theorem orbit_motion_one : orbitMotion A d H n 1 = 𝟙 _ := by
  have := quotient_effective A d H n
  apply (cancel_epi (q)).mp
  rw [motion_square,Subgroup.coe_one,source_motion_one,Category.id_comp,Category.comp_id]

theorem orbit_motion_pair (g h : H) :
    orbitMotion A d H n g ≫ orbitMotion A d H n h = orbitMotion A d H n (g*h) := by
  have := quotient_effective A d H n
  apply (cancel_epi (q)).mp
  rw [motion_square_assoc,motion_square,motion_square,← Category.assoc,source_motion_pair]
  rfl

def motionIso (g : H) : orbitScheme A d H n ≅ orbitScheme A d H n where
  hom := orbitMotion A d H n g
  inv := orbitMotion A d H n g⁻¹
  hom_inv_id := by rw [orbit_motion_pair,mul_inv_cancel,orbit_motion_one]
  inv_hom_id := by rw [orbit_motion_pair,inv_mul_cancel,orbit_motion_one]

theorem motion_ordered (g : Galois) (x : Quad A) :
    baseMotion g ≫ (orderedPoint A x).left =
      (orderedPoint A (diagonalAction A g x)).left ≫ sourceMotion A g := by
  apply source_ext
  · have b (y : Quad A) : (orderedPoint A y).left ≫ totalBase A = 𝟙 _ := (orderedPoint A y).w
    rw [Category.assoc,Category.assoc,b,source_motion_base,← Category.assoc (orderedPoint A _).left,
      b,Category.id_comp]
    exact Category.comp_id _
  intro i
  rw [Category.assoc,Category.assoc,source_motion_coord,rationalCoord,← Category.assoc (orderedPoint A x).left,
    ordered_eval,lift_fst,← Category.assoc,ordered_eval,lift_fst]
  rfl

theorem motion_point (g : H) (x : orbitQuotient A d.basis H n) :
    baseMotion g.val ≫ (geometricOrbit A d H n x).toMul.left =
      (geometricOrbit A d H n (quotientAction A d.basis H n g x)).toMul.left ≫
        orbitMotion A d H n g := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A d.basis H n) x
  change baseMotion g.val ≫ (quotientPoint A d H n (projectOrbit A d.basis H n a)).toMul.left =
    (quotientPoint A d H n (projectOrbit A d.basis H n (diagonalAction A g.val a))).toMul.left ≫ _
  rw [quotient_point_eval,quotient_point_eval]
  change baseMotion g.val ≫ (orderedPoint A a).left ≫ (q) =
    ((orderedPoint A (diagonalAction A g.val a)).left ≫ (q)) ≫ _
  rw [← Category.assoc,motion_ordered,Category.assoc,Category.assoc,motion_square]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
