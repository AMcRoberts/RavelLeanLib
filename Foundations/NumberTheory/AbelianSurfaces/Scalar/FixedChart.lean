/- Ravel Project, various models
Restriction of the field motion to the affine charts defined over Q.
All scalar and deck actions below are on the original source rings. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RationalPower
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FixedBaseChange
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety)
abbrev QBox := {W : Index → A.left.Opens // ∀ i, IsAffineOpen (W i)}
def extendBox (U : QBox A) : Box A := ⟨fun i => ratPatch A (U.val i),fun i => rat_affine A (U.property i)⟩
variable [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
  (n : ℕ) (U : QBox A)

abbrev rationalBox (m : ℕ) := preBox A m (extendBox A U)
abbrev rationalSpace (m : ℕ) := chartSpace A (rationalBox A U m)
abbrev rationalRing (m : ℕ) := chartRing A (rationalBox A U m)
abbrev rationalEnter (m : ℕ) := enter A m (extendBox A U)
abbrev rationalBase (m : ℕ) := rationalEnter A U m ≫ totalBase A
def coeffMap (m : ℕ) : Closure →+* rationalRing A U m :=
  (((Scheme.ΓSpecIso (CommRingCat.of Closure)).inv) ≫ (rationalBase A U m).appTop).hom

theorem rational_member (m : ℕ) (x : totalSpace A) :
    x ∈ Set.range (rationalEnter A U m) ↔
      ∀ i, rationalCoord A i x ∈ (rationalPower A m ⁻¹ᵁ U.val i) := by
  have e (i) : rationalBox A U m i = ratPatch A (rationalPower A m ⁻¹ᵁ U.val i) :=
    rat_pre A _ m
  constructor
  · rintro ⟨y,rfl⟩ i
    have mem : totalCoord A i (rationalEnter A U m y) ∈ rationalBox A U m i := by
      change (chartInclusion A (le_top : rationalBox A U m ≤ ⊤) ≫ totalCoord A i) y ∈ _
      rw [coord_restrict]; exact ((fourProj _ i).left y).property
    rw [e] at mem
    exact mem
  · intro h
    refine chart_membership A (le_top : rationalBox A U m ≤ ⊤) x (fun i => ?_)
    change totalCoord A i x ∈ rationalBox A U m i
    rw [e]
    exact h i

def fieldChart (m : ℕ) (g : Galois) : rationalSpace A U m ⟶ rationalSpace A U m :=
  IsOpenImmersion.lift (rationalEnter A U m) (rationalEnter A U m ≫ sourceMotion A g)
    (by
      rintro _ ⟨x,rfl⟩
      apply (rational_member A U m _).mpr
      intro i
      rw [← Scheme.Hom.comp_apply,Category.assoc,source_motion_coord]
      exact (rational_member A U m _).mp ⟨x,rfl⟩ i)

@[reassoc] theorem field_enter (m : ℕ) (g : Galois) :
    fieldChart A U m g ≫ rationalEnter A U m = rationalEnter A U m ≫ sourceMotion A g :=
  IsOpenImmersion.lift_fac _ _ _

theorem field_base (m : ℕ) (g : Galois) :
    fieldChart A U m g ≫ rationalBase A U m = rationalBase A U m ≫ baseMotion g := by
  rw [rationalBase,field_enter_assoc,source_motion_base,Category.assoc]

theorem field_chart_one (m : ℕ) : fieldChart A U m 1 = 𝟙 _ := by
  rw [← cancel_mono (rationalEnter A U m),field_enter,source_motion_one,Category.comp_id,Category.id_comp]

theorem field_chart_pair (m : ℕ) (g h : Galois) :
    fieldChart A U m (g*h) = fieldChart A U m g ≫ fieldChart A U m h := by
  rw [← cancel_mono (rationalEnter A U m),field_enter,Category.assoc,field_enter,
    field_enter_assoc,← source_motion_pair]

@[instance_reducible] def fieldOnRing (m : ℕ) :
    MulSemiringAction L.fixingSubgroup (rationalRing A U m) where
  smul g x := (fieldChart A U m g.val).appTop.hom x
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  smul_one _ := map_one _
  smul_mul _ _ _ := map_mul _ _ _
  one_smul x := by change (fieldChart A U m 1).appTop.hom x = x; rw [field_chart_one]; rfl
  mul_smul g h x := by
    change (fieldChart A U m (g.val*h.val)).appTop.hom x = _
    rw [field_chart_pair,Scheme.Hom.comp_appTop]
    rfl

theorem field_scalar (m : ℕ) (g : Galois) (x : Closure) :
    (fieldChart A U m g).appTop.hom (coeffMap A U m x) = coeffMap A U m (g x) := by
  have e := congrArg (fun f => f.appTop) (field_base A U m g)
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at e
  have s := congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of Closure)).inv ≫ f) e
  change _ = (Scheme.ΓSpecIso (CommRingCat.of Closure)).inv ≫
    (Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)).appTop ≫ _ at s
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc] at s
  exact congrArg (fun f => f.hom x) s

abbrev chartDeck (g : orbitKernel A d.basis L.fixingSubgroup n) :=
  (onFour A d.basis L.fixingSubgroup n (pre_stable (p := p) A n (extendBox A U).val) g).left

theorem chart_conjugacy (g : L.fixingSubgroup) (k : orbitKernel A d.basis L.fixingSubgroup n) :
    fieldChart A U (p^n) g.val ≫ chartDeck A d L n U k =
      chartDeck A d L n U (shiftConjugate A d L.fixingSubgroup n g k) ≫ fieldChart A U (p^n) g.val := by
  have h (z) : chartDeck A d L n U z ≫ rationalEnter A U (p^n) =
      rationalEnter A U (p^n) ≫ totalMove A d.basis L.fixingSubgroup n z :=
    translate_enter A d.basis L.fixingSubgroup n (extendBox A U) z
  rw [← cancel_mono (rationalEnter A U (p^n)),Category.assoc,Category.assoc,h,field_enter,
    field_enter_assoc,shift_conjugacy,← Category.assoc (chartDeck _ _ _ _ _ _),h,Category.assoc]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
