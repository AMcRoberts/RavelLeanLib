/- Ravel Project, various models
The invariant quotient is finite globally. The pullback squares
are proved using saturation of each source chart. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RealizedOrbit
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

theorem local_integral (U : Box A) : IsIntegralHom (localForward A d H n U) := by
  have := upstairs_affine A d n U
  let h := pre_stable (p := p) A n U.val
  let f := Spec.map (CommRingCat.ofHom (chartInvariants A d.basis H n h).subtype)
  have fi : IsIntegralHom f := IsIntegralHom.SpecMap_iff.mpr
    (local_spectrum A d.basis H n h).1.1
  change IsIntegralHom ((upstairs (p := p) A n U).toSpecΓ ≫ f)
  infer_instance

theorem chart_cartesian (U : Box A) :
    IsPullback (localForward A d H n U) (enter A (p^n) U)
      (boxMap A d H n U) (globalForward A d H n) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (forward_restrict A d H n U)
  ext x
  change globalForward A d H n x ∈ Set.range (boxMap A d H n U) ↔
    x ∈ Set.range (enter A (p^n) U)
  constructor
  · rintro ⟨y,hy⟩
    have := upstairs_affine A d n U
    obtain ⟨a,ha⟩ := projection_onto A d.basis H n (pre_stable (p := p) A n U.val) y
    have eq : globalForward A d H n (enter A (p^n) U a) = globalForward A d H n x := by
      rw [← Scheme.Hom.comp_apply,forward_restrict,Scheme.Hom.comp_apply]
      exact (congrArg (fun t => boxMap A d H n U t) ha).trans hy
    obtain ⟨g,hg⟩ := (global_fibre A H n d _ _).mp eq
    exact ⟨_,(congrArg (fun f => f a) (translate_enter A d.basis H n U g)).trans hg⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,(congrArg (fun f => f a) (forward_restrict A d H n U)).symm⟩

theorem global_integral : IsIntegralHom (globalForward A d H n) := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsIntegralHom) (quotientCover A d H n)]
  intro U
  let e := (chart_cartesian A d H n U).flip.isoPullback
  have := local_integral A d H n U
  change IsIntegralHom (pullback.snd (globalForward A d H n) (boxMap A d H n U))
  rw [show pullback.snd (globalForward A d H n) (boxMap A d H n U) =
    e.inv ≫ localForward A d H n U from (chart_cartesian A d H n U).flip.isoPullback_inv_snd.symm]
  infer_instance

theorem global_finite : IsFinite (globalForward A d H n) := by
  have : LocallyOfFiniteType (globalForward A d H n ≫ orbitBase A d H n) := by
    rw [orbitBase,composite_base]; infer_instance
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨global_integral A d H n,locallyOfFiniteType_of_comp _ (orbitBase A d H n)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
