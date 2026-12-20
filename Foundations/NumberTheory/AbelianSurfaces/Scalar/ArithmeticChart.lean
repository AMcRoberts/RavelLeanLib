/- Ravel Project, various models
Construct the arithmetic coordinate ring on each rational chart and
prove the base-change square against the existing quotient projection. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.InvariantDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (n : ℕ) (U : QBox A)
local notation "H" => L.fixingSubgroup
local notation "G" => deckGroup A d.basis (H) n
local notation "B" => rationalRing A U (p^n)
abbrev geoRing := chartInvariants A d.basis (H) n (pre_stable (p := p) A n (extendBox A U).val)

theorem deck_coeff (k : G) (a : Closure) :
    deckPull A d.basis (H) n (pre_stable (p := p) A n (extendBox A U).val) k (coeffMap A U (p^n) a) = coeffMap A U (p^n) a := by
  have e : chartDeck A d L n U k.toAdd ≫ rationalBase A U (p^n) = rationalBase A U (p^n) := by
    have h : chartDeck A d L n U k.toAdd ≫ rationalEnter A U (p^n) =
      rationalEnter A U (p^n) ≫ totalMove A d.basis (H) n k.toAdd :=
      translate_enter A d.basis (H) n (extendBox A U) _
    rw [rationalBase,← Category.assoc,h,Category.assoc]
    exact congrArg (rationalEnter A U (p^n) ≫ ·) (shiftOver A d (H) n k.toAdd).w
  exact congrArg (fun u => (((Scheme.ΓSpecIso (CommRingCat.of Closure)).inv) ≫ u.appTop).hom a) e

theorem field_permutation :
    letI : MulSemiringAction (G) (B) := deckAction A d.basis (H) n (pre_stable (p := p) A n (extendBox A U).val)
    letI := fieldOnRing A L U (p^n)
    ∀ g : H, ∃ e : (G) ≃ (G), ∀ k : G, ∀ x : B, g • k • x = e k • g • x := by
  let : MulSemiringAction (G) (B) := deckAction A d.basis (H) n (pre_stable (p := p) A n (extendBox A U).val)
  let := fieldOnRing A L U (p^n)
  intro g
  have : Finite (orbitKernel A d.basis (H) n) := kernel_finite A d.basis (H) n
  have sur := shift_onto A d (H) n g
  let e := Equiv.ofBijective _ ⟨(Finite.injective_iff_surjective).mpr sur,sur⟩
  refine ⟨Multiplicative.toAdd.trans (e.trans Multiplicative.ofAdd),fun k x => ?_⟩
  exact congrArg (fun u => u.appTop.hom x) (chart_conjugacy A d L n U g k.toAdd)

@[instance_reducible] def fieldOnGeo : MulSemiringAction (H) (geoRing A d L n U) :=
  letI := (coeffMap A U (p^n)).toAlgebra
  letI : MulSemiringAction (G) (B) := deckAction A d.basis (H) n (pre_stable (p := p) A n (extendBox A U).val)
  letI := fieldOnRing A L U (p^n)
  onInvariants L (B) (G) (field_permutation A d L n U)

def geoCoeff : Closure →+* geoRing A d L n U :=
  (coeffMap A U (p^n)).codRestrict _ (fun x k => deck_coeff A d L n U k x)

def arithRing : Subring (geoRing A d L n U) :=
  letI := fieldOnGeo A d L n U
  invRing L (geoRing A d L n U)

def arithCoeff : L →+* arithRing A d L n U :=
  ((geoCoeff A d L n U).comp L.val.toRingHom).codRestrict _ (fun x g => by
    apply Subtype.ext
    exact (field_scalar A U (p^n) g.val x.val).trans
      (congrArg (coeffMap A U (p^n)) ((mem_fixingSubgroup_iff _ _).mp g.property _ x.property)))

theorem scalar_square :
    IsPushout (CommRingCat.ofHom L.val.toRingHom)
      (CommRingCat.ofHom (arithCoeff A d L n U)) (CommRingCat.ofHom (geoCoeff A d L n U))
      (CommRingCat.ofHom (arithRing A d L n U).subtype) := by
  have : Finite (orbitKernel A d.basis (H) n) := kernel_finite A d.basis (H) n
  let := (coeffMap A U (p^n)).toAlgebra
  let : MulSemiringAction (G) (B) := deckAction A d.basis (H) n (pre_stable (p := p) A n (extendBox A U).val)
  let := fieldOnRing A L U (p^n)
  let := fieldOnGeo A d L n U
  let := (geoCoeff A d L n U).toAlgebra
  have sem (g : H) (a : Closure) :
      g • (geoCoeff A d L n U a) = geoCoeff A d L n U (g.val a) :=
    Subtype.ext (field_scalar A U (p^n) g.val a)
  have span := trace_span L (B) (G) (field_permutation A d L n U) (deck_coeff A d L n U)
    (source_fixed_span A d L n U)
  exact fixed_pushout L (geoRing A d L n U) sem span

abbrev arithChart := Spec (CommRingCat.of (arithRing A d L n U))
abbrev arithBase := Spec.map (CommRingCat.ofHom (arithCoeff A d L n U))
abbrev arithProjection := Spec.map (CommRingCat.ofHom (arithRing A d L n U).subtype)
abbrev fieldExtension (F : IntermediateField ℚ Closure) := Spec.map (CommRingCat.ofHom F.val.toRingHom)

theorem geo_base :
    Spec.map (CommRingCat.ofHom (geoCoeff A d L n U)) =
      boxMap A d (H) n (extendBox A U) ≫ orbitBase A d (H) n := by
  have := upstairs_affine A d n (extendBox A U)
  have e : localForward A d (H) n (extendBox A U) ≫ boxMap A d (H) n (extendBox A U) ≫
      orbitBase A d (H) n = rationalBase A U (p^n) := by
    rw [← Category.assoc,← forward_restrict,Category.assoc,orbitBase,composite_base]
  have h := descend_spec A d.basis (H) n (pre_stable (p := p) A n (extendBox A U).val) (rationalBase A U (p^n)) (fun k => by
    rw [← e,← Category.assoc,localForward,projection_fixed])
  apply h.unique _ e
  change ((rationalSpace A U (p^n)).toSpecΓ ≫ _) ≫ _ = _
  rw [Category.assoc,← Spec.map_comp]
  let v := rationalBase A U (p^n)
  change _ ≫ Spec.map ((Scheme.ΓSpecIso _).inv ≫ v.appTop) = v
  rw [Spec.map_comp,← Category.assoc,← Scheme.toSpecΓ_naturality,Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv,Category.comp_id]

theorem effective_chart :
    IsPullback (arithProjection A d L n U)
      (boxMap A d (H) n (extendBox A U) ≫ orbitBase A d (H) n)
      (arithBase A d L n U) (fieldExtension L) := by
  rw [← geo_base]
  exact (scalar_square A d L n U).op.map Scheme.Spec
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
