/- Ravel Project, various models
The rational open sections together with constants generate each
fourfold source chart. All generators come from pullback squares. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FixedChart
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def ContainsPull {X Y : Scheme.{0}} (C : Subring Γ(X,⊤)) (u : X ⟶ Y) : Prop :=
  ∀ a : Γ(Y,⊤), u.appTop.hom a ∈ C

theorem pullback_generators {X Y Z T W : Scheme.{0}} [IsAffine X] [IsAffine Y] [IsAffine Z]
    {a : T ⟶ X} {b : T ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (pb : IsPullback a b f g) (C : Subring Γ(W,⊤)) (u : W ⟶ T)
    (l : ContainsPull C (u ≫ a)) (r : ContainsPull C (u ≫ b)) : ContainsPull C u := by
  have e := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    (isPushout_appTop_of_isPullback pb)
  have h : Set.range a.appTop ∪ Set.range b.appTop ⊆ C.comap u.appTop.hom := by
    rintro _ (⟨x,rfl⟩|⟨x,rfl⟩)
    · exact l x
    · exact r x
  have t := Subring.closure_le.mpr h
  rw [e] at t
  exact fun x => t (show x ∈ (⊤ : Subring Γ(T,⊤)) from trivial)

theorem product_generators {Y : Index → ClosedVariety}
    (aff : ∀ i, IsAffine (Y i).left)
    (C : Subring Γ((fourProduct Y).left,⊤))
    (gens : ∀ i, ContainsPull C (fourProj Y i).left) : C = ⊤ := by
  let T := Y (.inl 0) ⊗ Y (.inl 1)
  let W := Y (.inr 0) ⊗ Y (.inr 1)
  have : IsAffine T.left := pair_affine _ _
  have : IsAffine W.left := pair_affine _ _
  have a := pullback_generators (IsPullback.of_hasPullback (Y (.inl 0)).hom (Y (.inl 1)).hom)
    C (pullback.fst T.hom W.hom) (gens (.inl 0)) (gens (.inl 1))
  have b := pullback_generators (IsPullback.of_hasPullback (Y (.inr 0)).hom (Y (.inr 1)).hom)
    C (pullback.snd T.hom W.hom) (gens (.inr 0)) (gens (.inr 1))
  apply top_unique
  intro x _
  exact pullback_generators (IsPullback.of_hasPullback T.hom W.hom) C (𝟙 _)
    (by rw [Category.id_comp]; exact a) (by rw [Category.id_comp]; exact b) x

theorem rat_generators (A : Variety) {X : Scheme.{0}} (C : Subring Γ(X,⊤))
    (V : (baseExt A).Opens) (W : A.left.Opens) (a : IsAffineOpen W)
    (e : V = ratPatch A W) (u : X ⟶ V.toScheme)
    (l : ContainsPull C (u ≫ V.ι ≫ projection A))
    (r : ∀ v : X ⟶ W.toScheme, v ≫ W.ι = u ≫ V.ι ≫ forgetBase A → ContainsPull C v) :
    ContainsPull C u := by
  subst V
  have : IsAffine W.toScheme := a
  have pb := (isPullback_morphismRestrict (forgetBase A) W).flip.paste_horiz
    (IsPullback.of_hasPullback A.hom geometricPoint.hom).flip
  have : IsAffine geometricPoint.left := inferInstanceAs (IsAffine ClosedBase)
  exact pullback_generators pb C u l (r _ (by rw [Category.assoc,morphismRestrict_ι]))

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (n : ℕ) (U : QBox A)

include d in
theorem chart_generators (C : Subring (rationalRing A U (p^n)))
    (scalar : ∀ x, coeffMap A U (p^n) x ∈ C)
    (fixed : ∀ a, (∀ g : L.fixingSubgroup, (fieldChart A U (p^n) g.val).appTop.hom a = a) →
      a ∈ C) : C = ⊤ := by
  let m := p^n
  let V := rationalBox A U m
  let Y := fun j => patch A (V j)
  have : IsFinite (affineMap A m 0) := multiplication_finite A d n
  have : IsFinite (rationalPower A m) := rational_finite A d n
  apply product_generators (Y := Y) (fun i =>
    ((extendBox A U).property i).preimage (affineMap A m 0))
  intro i
  let u := (fourProj Y i).left
  have e : rationalEnter A U m ≫ totalCoord A i = u ≫ (V i).ι := coord_restrict A V i
  apply rat_generators A C (V i) (rationalPower A m ⁻¹ᵁ U.val i)
    ((U.property i).preimage _) (rat_pre A _ _) u
  · have f : u ≫ (V i).ι ≫ projection A = rationalBase A U m := by
      rw [← Category.assoc,← e,Category.assoc,coord_over]
    rw [f]
    intro y
    let x := (Scheme.ΓSpecIso (CommRingCat.of Closure)).hom.hom y
    have z : (Scheme.ΓSpecIso (CommRingCat.of Closure)).inv.hom x = y :=
      Iso.hom_inv_id_apply (C := CommRingCat) _ _
    exact (congrArg (fun t => (rationalBase A U m).appTop.hom t) z) ▸ scalar x
  · intro v hv y
    apply fixed
    intro g
    have h : fieldChart A U m g.val ≫ v = v := by
      rw [← cancel_mono (rationalPower A m ⁻¹ᵁ U.val i).ι,Category.assoc,hv,
        ← Category.assoc u,← e,Category.assoc,field_enter_assoc,
        show totalCoord A i ≫ forgetBase A = rationalCoord A i from rfl,source_motion_coord]
    exact congrArg (fun a => a.appTop.hom y) h

include d in
theorem source_fixed_span :
    letI := (coeffMap A U (p^n)).toAlgebra
    letI := fieldOnRing A L U (p^n)
    Submodule.span Closure (invRing L (rationalRing A U (p^n)) :
      Set (rationalRing A U (p^n))) = ⊤ := by
  let := (coeffMap A U (p^n)).toAlgebra
  let := fieldOnRing A L U (p^n)
  let R := invRing L (rationalRing A U (p^n))
  let D := Algebra.adjoin Closure (R : Set (rationalRing A U (p^n)))
  have top : D.toSubring = ⊤ := chart_generators A d L n U D.toSubring
    (fun x => D.algebraMap_mem x) (fun a h => Algebra.subset_adjoin (show a ∈ R from h))
  have e : D.toSubmodule = Submodule.span Closure (R : Set (rationalRing A U (p^n))) := by
    unfold D
    rw [Algebra.adjoin_eq_span,show Submonoid.closure (R : Set (rationalRing A U (p^n))) =
      R.toSubmonoid from Submonoid.closure_eq R.toSubmonoid]
    rfl
  rw [← e]
  exact top_unique (fun x _ => show x ∈ D.toSubring by rw [top]; trivial)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
