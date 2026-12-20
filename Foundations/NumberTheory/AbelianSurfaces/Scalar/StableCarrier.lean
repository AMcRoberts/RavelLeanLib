/- Ravel Project, various models
Exact arithmetic source of the coherent history carrier. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CoherentCarrier
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix Betti TraceComparison Spin CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime]
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)
local notation "K" => orbitKernel A d.basis (H)
local notation "Y" => orbitQuotient A d.basis (H)
local notation "W" => eventualKernel A d
local notation "R" => stableRead A d
local notation "D" => deepAlgebra (integralDual d.basis (action A)) (H)
abbrev StableTate := Tate.ModuleAt p (Quad A ⧸ eventualKernel A d)

theorem stable_zero (x : Quad A) : (R) x = 0 ↔ x ∈ (W) := by
  change QuotientAddGroup.mk' (W) x = 0 ↔ _
  rw [← AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']

def stableProjection (m : ℕ) : (Y) m →+ (Quad A ⧸ eventualKernel A d) :=
  QuotientAddGroup.lift ((K) m) (R) (fun x hx =>
    AddMonoidHom.mem_ker.mpr ((stable_zero A d x).mpr ⟨m,hx⟩))

def carrierMatrix : Four O →ₗ[O] StableTate A d where
  toFun X := ⟨fun k => (R) (matrixPoints A d.basis k X),by
    constructor
    · have z : matrixPoints A d.basis 0 X = 0 :=
        funext fun i => (Tate.synth d.basis (X i)).property.1
      exact (congrArg (R) z).trans (map_zero _)
    · intro k
      change p • (R) (matrixPoints A d.basis (k+1) X) = _
      rw [← map_nsmul]
      exact congrArg (R) (funext fun i => (Tate.synth d.basis (X i)).property.2 k)⟩
  map_add' X Z := by
    apply Subtype.ext
    funext k
    change (R) (matrixPoints A d.basis k (X+Z)) =
      (R) (matrixPoints A d.basis k X) + (R) (matrixPoints A d.basis k Z)
    rw [← map_add]
    apply congrArg (R)
    funext i
    change (Tate.synth d.basis (X i + Z i)).val k = _
    rw [map_add]; rfl
  map_smul' c X := by
    apply Subtype.ext
    funext k
    change (R) (matrixPoints A d.basis k (c • X)) =
      Tate.digit c k • (R) (matrixPoints A d.basis k X)
    rw [← map_nsmul]
    apply congrArg (R)
    funext i
    change (Tate.synth d.basis (c • X i)).val k = _
    rw [map_smul]; rfl

theorem carrier_kernel : (carrierMatrix A d).ker = (inside (D)).toSubmodule := by
  ext X
  change carrierMatrix A d X = 0 ↔ X ∈ inside (D)
  constructor
  · intro zero
    obtain ⟨M,hm⟩ := largest_absorbed A d
    apply inside_cancel (D) X M
    change integralCast p _ ∈ (D).toSubmodule
    rw [action_span]
    apply compatible_limit A d.basis (H)
    intro j
    rcases le_total M j with le|le
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [shift_points]
      have z : (R) (matrixPoints A d.basis k X) = 0 := congrFun (congrArg Subtype.val zero) k
      exact enter_all A d M hm k _ (funext fun i => Tate.torsion (Tate.synth d.basis (X i)) k)
        ((stable_zero A d _).mp z)
    · have z : matrixPoints A d.basis j ((p:O)^M • X) = 0 := by
        funext i
        change (Tate.synth d.basis ((p:O)^M • X i)).val j = 0
        rw [map_smul,← Nat.cast_pow,Tate.eval_nat]
        exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp
          ((addOrderOf_dvd_of_nsmul_eq_zero (Tate.torsion (Tate.synth d.basis (X i)) j)).trans
            (pow_dvd_pow p le))
      rw [z]; exact AddSubgroup.zero_mem _
  · intro mem
    obtain ⟨M,hM⟩ := hits_of_mem A d.basis (H) X (by rw [← action_span]; exact mem)
    apply Subtype.ext
    funext k
    exact (stable_zero A d _).mpr ⟨_,hM k⟩

theorem stable_division (x : Quad A) (hx : x ∈ (W)) :
    ∃ y ∈ (W), p • y = x := by
  obtain ⟨m,h⟩ := hx
  obtain ⟨y,hy,e⟩ := (kernel_drop A d m x).mp h
  exact ⟨y,⟨m+1,hy⟩,e⟩

theorem stable_lift (x : StableTate A d) :
    ∃ u : Index → Integral A p, ∀ k, (R) (strand A u k) = x.val k := by
  classical
  let L (k : ℕ) := {z : Quad A // (R) z = x.val k}
  have step (k : ℕ) (v : L k) : ∃ w : L (k+1), p • w.val = v.val := by
    obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective (W) (x.val (k+1))
    change (R) z = x.val (k+1) at hz
    have mem : p • z - v.val ∈ (W) := by
      rw [← stable_zero,map_sub,map_nsmul,hz,v.property,x.property.2,sub_self]
    obtain ⟨q,hq,eq⟩ := stable_division A d _ mem
    refine ⟨⟨z-q,by rw [map_sub,hz,(stable_zero A d _).mpr hq,sub_zero]⟩,?_⟩
    change p • (z-q) = _
    rw [smul_sub,eq,sub_sub_cancel]
  let y : ∀ k, L k := Nat.rec ⟨0,(map_zero _).trans x.property.1.symm⟩
    (fun k v => (step k v).choose)
  have drop (k : ℕ) : p • (y (k+1)).val = (y k).val := (step k (y k)).choose_spec
  let u (i : Index) : Integral A p := ⟨fun k => (y k).val i,by
    exact ⟨rfl,fun k => congrFun (drop k) i⟩⟩
  exact ⟨u,fun k => (y k).property⟩

theorem carrier_onto : Function.Surjective (carrierMatrix A d) := by
  intro x
  obtain ⟨u,hu⟩ := stable_lift A d x
  let X : Four O := Matrix.of fun i j => d.basis.repr (u i) j
  refine ⟨X,Subtype.ext (funext fun k => ?_)⟩
  change (R) (matrixPoints A d.basis k X) = x.val k
  rw [← hu]
  apply congrArg (R)
  funext i
  exact congrArg (fun t : Integral A p => t.val k) (d.basis.sum_repr (u i))

def carrierQuotient : (Four O ⧸ (inside (D)).toSubmodule) ≃ₗ[O] StableTate A d :=
  (Submodule.quotEquivOfEq _ _ (carrier_kernel A d).symm).trans
    ((carrierMatrix A d).quotKerEquivOfSurjective (carrier_onto A d))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
