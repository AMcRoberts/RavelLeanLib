/- Ravel Project, various models
The scheme group law descends, and the constructed quotient itself
realizes the presentation used by the isogeny argument. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DescendedOperations
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)
local notation "P" => totalObject A
local notation "Y" => closedOrbit A d H n
local notation "q" => forwardOver A d H n

theorem target_left :
    (targetZero A d H n ▷ (Y)) ≫ targetSum A d H n = (λ_ (Y)).hom := by
  apply (cancel_epi (λ_ (Y)).inv).mp
  apply (cancel_epi (q)).mp
  have e : (q) ≫ (λ_ (Y)).inv = lift (toUnit (P)) (q) := by
    apply (cancel_mono (λ_ (Y)).hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,lift_leftUnitor_hom]
  rw [← Category.assoc (q),← Category.assoc (q),e,lift_leftUnitor_hom,
    ← Category.assoc,lift_whiskerRight,zero_lifts]
  have z := sum_lifts A d H n (nilFour A (P)) (𝟙 (P))
  have unit : plusFour A (nilFour A (P)) (𝟙 (P)) = 𝟙 (P) := by
    simp [plusFour,nilFour]
  rwa [unit,Category.id_comp] at z

theorem target_right :
    ((Y) ◁ targetZero A d H n) ≫ targetSum A d H n = (ρ_ (Y)).hom := by
  apply (cancel_epi (ρ_ (Y)).inv).mp
  apply (cancel_epi (q)).mp
  have e : (q) ≫ (ρ_ (Y)).inv = lift (q) (toUnit (P)) := by
    apply (cancel_mono (ρ_ (Y)).hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,lift_rightUnitor_hom]
  rw [← Category.assoc (q),← Category.assoc (q),e,lift_rightUnitor_hom,
    ← Category.assoc,lift_whiskerLeft,zero_lifts]
  have z := sum_lifts A d H n (𝟙 (P)) (nilFour A (P))
  have unit : plusFour A (𝟙 (P)) (nilFour A (P)) = 𝟙 (P) := by
    simp [plusFour,nilFour]
  rwa [unit,Category.id_comp] at z

private theorem assoc_eval {T B : ClosedVariety} (m : B ⊗ B ⟶ B)
    (x y z : T ⟶ B) :
    (lift (lift x y) z ≫ (m ▷ B) ≫ m = lift (lift x y ≫ m) z ≫ m) ∧
    (lift (lift x y) z ≫ (α_ B B B).hom ≫ (B ◁ m) ≫ m =
      lift x (lift y z ≫ m) ≫ m) := by
  constructor
  · rw [← Category.assoc,lift_whiskerRight]
  · rw [← Category.assoc,lift_lift_associator_hom,← Category.assoc,lift_whiskerLeft]

theorem target_assoc :
    (targetSum A d H n ▷ (Y)) ≫ targetSum A d H n =
      (α_ (Y) (Y) (Y)).hom ≫ ((Y) ◁ targetSum A d H n) ≫ targetSum A d H n := by
  apply triple_ext A d H n
  intro S x y z
  obtain ⟨l,r⟩ := assoc_eval (targetSum A d H n) (x ≫ q) (y ≫ q) (z ≫ q)
  have a : plusFour A (plusFour A x y) z = plusFour A x (plusFour A y z) := by
    apply (sourceCoords A S).injective
    simp only [plusFour,Equiv.apply_symm_apply,add_assoc]
  have L := congrArg (fun t : S ⟶ Y => lift t (z ≫ q) ≫ targetSum A d H n)
    (sum_lifts A d H n x y)
  have R := congrArg (fun t : S ⟶ Y => lift (x ≫ q) t ≫ targetSum A d H n)
    (sum_lifts A d H n y z)
  have ll := l.trans (L.trans (sum_lifts A d H n (plusFour A x y) z))
  have rr := r.trans (R.trans (sum_lifts A d H n x (plusFour A y z)))
  exact ll.trans ((congrArg (· ≫ q) a).trans rr.symm)

theorem target_inverse :
    lift (targetMinus A d H n) (𝟙 (Y)) ≫ targetSum A d H n =
      toUnit (Y) ≫ targetZero A d H n ∧
    lift (𝟙 (Y)) (targetMinus A d H n) ≫ targetSum A d H n =
      toUnit (Y) ≫ targetZero A d H n := by
  have i := minus_lifts A d H n (𝟙 (P))
  rw [Category.id_comp] at i
  have z := sum_lifts A d H n (minusFour A (𝟙 (P))) (𝟙 (P))
  have w := sum_lifts A d H n (𝟙 (P)) (minusFour A (𝟙 (P)))
  simp only [plusFour,minusFour,Equiv.apply_symm_apply,neg_add_cancel,add_neg_cancel,Category.id_comp] at z w
  constructor
  · apply (cancel_epi (q)).mp
    rw [← Category.assoc,comp_lift,Category.comp_id,i,← Category.assoc (q),comp_toUnit,zero_lifts]
    exact z
  · apply (cancel_epi (q)).mp
    rw [← Category.assoc,comp_lift,Category.comp_id,i,← Category.assoc (q),comp_toUnit,zero_lifts]
    exact w

instance orbitGroup : GrpObj (Y) where
  one := targetZero A d H n
  mul := targetSum A d H n
  inv := targetMinus A d H n
  one_mul := target_left A d H n
  mul_one := target_right A d H n
  mul_assoc := target_assoc A d H n
  left_inv := (target_inverse A d H n).1
  right_inv := (target_inverse A d H n).2

instance orbitComm : IsCommMonObj (Y) where
  mul_comm := by
    change (β_ (Y) (Y)).hom ≫ targetSum A d H n = targetSum A d H n
    apply binary_ext A d H n
    intro S x y
    rw [← Category.assoc,lift_braiding_hom,sum_lifts,sum_lifts,plus_comm]

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem ordered_plus (x y : Quad A) :
    plusFour A (orderedPoint A x) (orderedPoint A y) = orderedPoint A (x+y) := by
  apply (sourceCoords A closedOrigin).injective
  rw [plusFour,Equiv.apply_symm_apply]
  funext i
  apply congrArg Additive.ofMul
  apply Over.OverMorphism.ext
  have ex : (sourceCoords A closedOrigin (orderedPoint A x) i).toMul = (x i).toMul :=
    Over.OverMorphism.ext (read_ordered A x i)
  have ey : (sourceCoords A closedOrigin (orderedPoint A y) i).toMul = (y i).toMul :=
    Over.OverMorphism.ext (read_ordered A y i)
  change ((sourceCoords A closedOrigin (orderedPoint A x) i).toMul *
    (sourceCoords A closedOrigin (orderedPoint A y) i).toMul).left =
    (sourceCoords A closedOrigin (orderedPoint A (x+y)) i).toMul.left
  rw [ex,ey,read_ordered]; rfl

theorem point_add (x y : Quad A) :
    pointImage A d H n (x+y) = pointImage A d H n x + pointImage A d H n y := by
  have e := sum_lifts A d H n (orderedPoint A x) (orderedPoint A y)
  rw [ordered_plus] at e
  exact congrArg Additive.ofMul e.symm

def geometricGroupEquiv : orbitQuotient A d.basis H n ≃+ closedPointsOf (Y) where
  toEquiv := geometricOrbit A d H n
  map_add' x y := by
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A d.basis H n) x
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A d.basis H n) y
    change quotientPoint A d H n (projectOrbit A d.basis H n u + projectOrbit A d.basis H n v) =
      quotientPoint A d H n (projectOrbit A d.basis H n u) + quotientPoint A d H n (projectOrbit A d.basis H n v)
    rw [← map_add,quotient_point_eval,quotient_point_eval,quotient_point_eval,point_add]

theorem orbit_presented : presentsOrbit A d.basis H n (Y) :=
  ⟨geometricGroupEquiv A d H n,fun j =>
    ⟨(forwardAxis A d H n j).left,(forwardAxis A d H n j).w,geometric_forward A d H n j⟩,
    fun i => ⟨globalBack A d H n i,back_over A d H n i,geometric_reverse A d H n i⟩⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
