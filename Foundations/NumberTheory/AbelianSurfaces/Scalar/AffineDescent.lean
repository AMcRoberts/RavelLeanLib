/- Ravel Project, various models
Descent through the invariant chart, with equality of scheme morphisms
and uniqueness against every affine target. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AffineOrbit
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois) (n : ℕ)
  {V : Index → (baseExt A).Opens} (h : fixedPatches (p := p) A n V)

theorem projection_fixed (g : orbitKernel A b H n) :
    (onFour A b H n h g).left ≫ chartProjection A b H n h = chartProjection A b H n h := by
  rw [chartProjection,← Category.assoc,Scheme.toSpecΓ_naturality,Category.assoc,← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact x.property (Multiplicative.ofAdd g)

theorem descend_spec [IsAffine (chartSpace A V)] {R : CommRingCat}
    (f : chartSpace A V ⟶ Spec R)
    (hf : ∀ g, (onFour A b H n h g).left ≫ f = f) :
    ∃! u : localQuotient A b H n h ⟶ Spec R, chartProjection A b H n h ≫ u = f := by
  let X := chartSpace A V
  let i := X.toSpecΓ
  let r : R ⟶ chartRing A V := Spec.preimage (inv i ≫ f)
  have er : i ≫ Spec.map r = f := by
    rw [show Spec.map r = _ from Spec.map_preimage (inv i ≫ f),IsIso.hom_inv_id_assoc]
  have stable (a : R) : r.hom a ∈ chartInvariants A b H n h := by
    intro g
    let m := (onFour A b H n h g.toAdd).left
    have eq : m ≫ i ≫ Spec.map r = i ≫ Spec.map r := by rw [er]; exact hf _
    have nat : m ≫ i = i ≫ Spec.map m.appTop := Scheme.toSpecΓ_naturality m
    rw [← Category.assoc,nat,Category.assoc,← Spec.map_comp] at eq
    have e := Spec.map_injective ((cancel_epi i).mp eq)
    exact congrArg (fun k : R ⟶ chartRing A V => k.hom a) e
  let S := chartInvariants A b H n h
  let v : R ⟶ CommRingCat.of S := CommRingCat.ofHom (r.hom.codRestrict S stable)
  let j : CommRingCat.of S ⟶ chartRing A V := CommRingCat.ofHom S.subtype
  have jv : v ≫ j = r := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro a; rfl
  refine ⟨Spec.map v,?_,?_⟩
  · change (i ≫ Spec.map j) ≫ Spec.map v = _
    rw [Category.assoc,← Spec.map_comp,jv,er]
  · intro u hu
    let t : R ⟶ CommRingCat.of S := Spec.preimage u
    have et : Spec.map t = u := Spec.map_preimage u
    change (i ≫ Spec.map j) ≫ u = _ at hu
    rw [← et,Category.assoc,← Spec.map_comp] at hu
    have eq : t ≫ j = r := Spec.map_injective ((cancel_epi i).mp (hu.trans er.symm))
    have tv : t = v := by
      rw [← jv] at eq
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      exact Subtype.ext (congrArg (fun k : R ⟶ chartRing A V => k.hom a) eq)
    exact et.symm.trans (congrArg Spec.map tv)

theorem descend_affine [IsAffine (chartSpace A V)] {Y : Scheme} [IsAffine Y]
    (f : chartSpace A V ⟶ Y)
    (hf : ∀ g, (onFour A b H n h g).left ≫ f = f) :
    ∃! u : localQuotient A b H n h ⟶ Y, chartProjection A b H n h ≫ u = f := by
  obtain ⟨v,hv,unique⟩ := descend_spec A b H n h (f ≫ Y.toSpecΓ)
    (fun g => by rw [← Category.assoc,hf])
  refine ⟨v ≫ inv Y.toSpecΓ,?_,?_⟩
  · dsimp only at hv ⊢; rw [← Category.assoc,hv,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  · intro u hu
    have e := unique (u ≫ Y.toSpecΓ) (by dsimp only at hu ⊢; rw [← Category.assoc,hu])
    rw [← e,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
