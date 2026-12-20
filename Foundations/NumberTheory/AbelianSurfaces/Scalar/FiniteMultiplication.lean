/- Ravel Project, various models
Finite multiplication on the base change, including the nonclosed
points. The finite kernel at one level is the input, not finiteness
of the morphism or affineness of its charts. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AbsoluteOrbit
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] projection_proper
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
include d in
theorem torsion_levels (n : ℕ) : Set.Finite {x : Points A | p^n • x = 0} := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply ((ih.prod d.finite_torsion).image
      (fun z : Points A × Points A => d.divide z.1 + z.2)).subset
    intro x hx
    change p^(n+1) • x = 0 at hx
    rw [pow_succ,mul_smul] at hx
    refine ⟨(p • x, x - d.divide (p • x)),⟨hx,?_⟩,?_⟩
    · change p • (x - d.divide (p • x)) = 0
      rw [smul_sub,d.right,sub_self]
    · exact add_sub_cancel _ _

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem affine_on_point (m : ℕ) (t x : Points A) :
    affineMap A m t (evaluate A x) = evaluate A (m • x + t) := by
  unfold evaluate
  rw [← Scheme.Hom.comp_apply,affine_eval]

include d in
theorem closed_fibre (n : ℕ) (y : Points A) :
    Set.Finite ((affineMap A (p^n) 0) ⁻¹' {evaluate A y}) := by
  have jac : JacobsonSpace (baseExt A) := LocallyOfFiniteType.jacobsonSpace (projection A)
  have onto (k : ℕ) : Function.Surjective (fun x : Points A => p^k • x) := by
    induction k with
    | zero => intro x; exact ⟨x,by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨a,ha⟩ := ih x
      exact ⟨d.divide a,by change p^(k+1) • d.divide a = x; rw [pow_succ,mul_smul,d.right]; exact ha⟩
  obtain ⟨a,ha⟩ := onto n y
  change p^n • a = y at ha
  let S := (fun z => evaluate A (a+z)) '' {z : Points A | p^n • z = 0}
  have fin : S.Finite := (torsion_levels A d n).image _
  have cl : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact fin.isClosed_biUnion fun x hx => by
      obtain ⟨z,_,rfl⟩ := hx
      exact closed_eval A _
  apply fin.subset
  intro w hw
  by_contra miss
  have c := (closed_eval A y).preimage (affineMap A (p^n) 0).continuous
  obtain ⟨v,⟨hv,notin⟩,cv⟩ := nonempty_inter_closedPoints
    (Z := (affineMap A (p^n) 0) ⁻¹' {evaluate A y} ∩ Sᶜ)
    ⟨w,hw,miss⟩ (c.isLocallyClosed.inter cl.isOpen_compl.isLocallyClosed)
  obtain ⟨x,rfl⟩ := realize_closed A v cv
  change affineMap A (p^n) 0 (evaluate A x) = evaluate A y at hv
  rw [affine_on_point,add_zero] at hv
  exact notin ⟨x-a,show p^n • (x-a) = 0 by rw [smul_sub,eval_inj A hv,ha,sub_self],
    by simp⟩

include d in
theorem multiplication_finite (n : ℕ) : IsFinite (affineMap A (p^n) 0) := by
  let f := affineMap A (p^n) 0
  have : IsProper (f ≫ projection A) := by unfold f; rw [affine_over]; infer_instance
  have : IsProper f := IsProper.of_comp _ (projection A)
  have : JacobsonSpace (baseExt A) := LocallyOfFiniteType.jacobsonSpace (projection A)
  refine (IsFinite.iff_isProper_and_locallyQuasiFinite f).mpr ⟨inferInstance,?_⟩
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨z,hz,cz⟩ := nonempty_inter_closedPoints
    (Z := (f.quasiFiniteLocus : Set (baseExt A))ᶜ)
    ⟨x,hx⟩ f.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨a,rfl⟩ := realize_closed A z cz
  have finite : Set.Finite (f ⁻¹' {f (evaluate A a)}) := by
    unfold f
    rw [affine_on_point]
    exact closed_fibre A d n _
  have : Finite (f.fiber (f (evaluate A a))) := (f.fiberHomeo _).finite_iff.mpr finite
  exact hz (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
