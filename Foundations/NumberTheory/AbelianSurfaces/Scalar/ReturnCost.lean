/- Ravel Project, various models
The part of the geometric kernel shared by EVERY backward homomorphism.
This uses each entry of the resulting integer matrix, and does not
require the homomorphism to be an isomorphism. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrincipalDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "Y" => principalOrbit A d

include d in
theorem lift_depth (k : ℕ) (x : Points A) (hx : p^k • x = 0) :
    ∃ t : Integral A p, t.val k = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,one_smul] at hx
    exact ⟨0,hx.symm⟩
  | succ k ih =>
    rw [pow_succ,mul_smul] at hx
    obtain ⟨t,ht⟩ := ih _ hx
    let z := x - t.val (k+1)
    have hz : p • z = 0 := by rw [show z = _ from rfl,smul_sub,t.property.2,ht,sub_self]
    let y := Tate.prolong d.divide d.right z hz
    let r : Integral A p := (p^k : ℕ) • y
    have hr : r.val (k+1) = z := by
      change (Tate.threads p (Points A)).subtype ((p^k : ℕ) • y) (k+1) = _
      rw [map_nsmul,Pi.smul_apply,add_comm k 1]
      exact Tate.drop y k 1
    exact ⟨r+t,show r.val (k+1) + t.val (k+1) = x by rw [hr]; exact sub_add_cancel _ _⟩

include d in
theorem lift_quad (k : ℕ) (x : Quad A) (hx : p^k • x = 0) :
    ∃ t : Index → Integral A p, (fun i => (t i).val k) = x := by
  choose t ht using fun i => lift_depth A d k (x i) (congrFun hx i)
  exact ⟨t,funext ht⟩

def quotientReading {n m : ℕ} (f : (Y) n ⟶ (Y) m) [IsMonHom f] :
    orbitQuotient A d.basis (H) n →+ orbitQuotient A d.basis (H) m :=
  let u : closedPointsOf ((Y) n) →+ closedPointsOf ((Y) m) := {
    toFun x := Additive.ofMul (x.toMul ≫ f)
    map_zero' := congrArg Additive.ofMul (MonObj.one_comp f)
    map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f) }
  (geometricGroupEquiv A d (H) m).symm.toAddMonoidHom.comp
    (u.comp (geometricGroupEquiv A d (H) n).toAddMonoidHom)

theorem return_corners {n m : ℕ} (f : (Y) n ⟶ (Y) m) [IsMonHom f] (i j : Index) :
    geometricMap A (corner A ((reverseOrbit A d.basis (H) m).comp
      ((quotientReading A d f).comp ((Q) n))) i j) := by
  let u := forwardAxis A d (H) n j
  let v := globalBack A d (H) m i
  refine ⟨u.left ≫ f.left ≫ v,?_,fun x => ?_⟩
  · exact (Category.assoc u.left (f.left ≫ v) (projection A)).trans
      ((congrArg (fun w => u.left ≫ w) ((Category.assoc f.left v (projection A)).trans
        (congrArg (fun z => f.left ≫ z) (back_over A d (H) m i)))).trans
        ((Category.assoc u.left f.left (orbitBase A d (H) m)).symm.trans (u ≫ f).w))
  · unfold u
    rw [← Category.assoc,geometric_forward]
    let y := geometricOrbit A d (H) n ((Q) n (Pi.single j x))
    exact (Category.assoc y.toMul.left f.left v).symm.trans
      (geometric_reverse A d (H) m i (Additive.ofMul (y.toMul ≫ f)))

theorem return_annihilates (sc : scalarEndomorphisms A) (m k : ℕ)
    (f : (Y) (m+k) ⟶ (Y) m) [IsMonHom f] (x : Quad A) (hx : p^k • x = 0) :
    quotientReading A d f ((Q) (m+k) x) = 0 := by
  let W := quotientReading A d f
  let C := (reverseOrbit A d.basis (H) m).comp (W.comp ((Q) (m+k)))
  have kill : C (fun i => (d.basis i).val (m+k)) = 0 := by
    unfold C
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      (project_zero A d.basis (H) _ _).mpr (orbit_base A d.basis (H) _),map_zero,map_zero]
  obtain ⟨t,rfl⟩ := lift_quad A d k x hx
  have e := scalar_kill A d.basis (scalar_on_points A sc) C (return_corners A d f) _ kill t
  let y : Quad A := fun i => (t i).val (m+k)
  have ey : p^m • y = (fun i => (t i).val k) := by
    funext i
    change p^m • (t i).val (m+k) = _
    rw [add_comm]; exact Tate.drop _ _ _
  have h := congrArg ((Q) m) e
  change (Q) m (reverseOrbit A d.basis (H) m (W ((Q) (m+k) y))) = (Q) m 0 at h
  rw [forward_back,← map_nsmul,← map_nsmul,ey,map_zero] at h
  exact h
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
