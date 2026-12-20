/- Ravel Project, various models
Arithmetic sections are precisely the geometric sections compatible
with every field motion. The comparison holds on arbitrary schemes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SemilinearGroup
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev FieldVariety (L : IntermediateField ℚ Closure) := Over (numberBase L)
variable {L : IntermediateField ℚ Closure}

def liftedTest (T : FieldVariety L) : ClosedVariety :=
  Over.mk (pullback.snd T.hom (fieldExtension L))
abbrev forgetTest (T : FieldVariety L) := pullback.fst T.hom (fieldExtension L)

theorem test_square (T : FieldVariety L) :
    IsPullback (forgetTest T) (liftedTest T).hom T.hom (fieldExtension L) :=
  .of_hasPullback _ _

instance test_effective (T : FieldVariety L) : EffectiveEpi (forgetTest T) := by
  obtain ⟨f,s,q⟩ := extension_cover (test_square T)
  infer_instance

theorem field_fixed (g : L.fixingSubgroup) :
    baseMotion g.val ≫ fieldExtension L = fieldExtension L := by
  change Spec.map (CommRingCat.ofHom g.val.toRingEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom L.val.toRingHom) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun x => (mem_fixingSubgroup_iff _ _).mp g.property x.val x.property)

def testTurn (T : FieldVariety L) (g : L.fixingSubgroup) :
    twistTest g.val (liftedTest T) ⟶ liftedTest T :=
  let e : forgetTest T ≫ T.hom =
      ((liftedTest T).hom ≫ baseMotion g.val) ≫ fieldExtension L := by
    rw [Category.assoc,field_fixed]; exact (test_square T).w
  Over.homMk ((test_square T).lift _ _ e) ((test_square T).lift_snd _ _ e)

theorem testTurn_forget (T : FieldVariety L) (g : L.fixingSubgroup) :
    (testTurn T g).left ≫ forgetTest T = forgetTest T :=
  (test_square T).lift_fst _ _ _

theorem test_relation {T : FieldVariety L} {Z : Scheme.{0}}
    (a b : Z ⟶ (liftedTest T).left) (g : L.fixingSubgroup)
    (e : a ≫ forgetTest T = b ≫ forgetTest T)
    (h : b ≫ (liftedTest T).hom = a ≫ (liftedTest T).hom ≫ baseMotion g.val) :
    a ≫ (testTurn T g).left = b := by
  apply (test_square T).hom_ext
  · rw [Category.assoc,testTurn_forget,e]
  · rw [Category.assoc,(testTurn T g).w]; exact h.symm

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)
local notation "H" => L.fixingSubgroup
local notation "Y" => closedOrbit A d (H) n
local notation "πf" => fieldProjection A d L n
def arithObject : FieldVariety L := Over.mk (fieldModelBase A d L n)
local notation "D" => arithObject A d L n
variable (T : FieldVariety L)

def fixedSections : Subgroup (liftedTest T ⟶ Y) where
  carrier := {z | ∀ g : H, testTurn T g ≫ z = turn A d L n g z}
  one_mem' := fun g => (MonObj.comp_one _).trans (map_one (turnHom A d L n g)).symm
  mul_mem' := fun {a b} ha hb g => by rw [MonObj.comp_mul,ha g,hb g,turn_mul]
  inv_mem' := fun {a} ha g => by
    rw [GrpObj.comp_inv,ha g]
    exact (map_inv (turnHom A d L n g) a).symm

def baseLift (f : T ⟶ D) : liftedTest T ⟶ Y :=
  let e : (forgetTest T ≫ f.left) ≫ fieldModelBase A d L n =
      (liftedTest T).hom ≫ fieldExtension L := by
    rw [Category.assoc,show f.left ≫ fieldModelBase A d L n = T.hom from f.w]
    exact (test_square T).w
  Over.homMk ((field_square A d L n).lift _ _ e) ((field_square A d L n).lift_snd _ _ e)

theorem lift_projection (f : T ⟶ D) :
    (baseLift A d L n T f).left ≫ πf = forgetTest T ≫ f.left :=
  (field_square A d L n).lift_fst _ _ _

theorem lift_fixed (f : T ⟶ D) : baseLift A d L n T f ∈ fixedSections A d L n T := by
  intro g
  apply Over.OverMorphism.ext
  apply (field_square A d L n).hom_ext
  · change ((testTurn T g).left ≫ (baseLift A d L n T f).left) ≫ (πf) =
      ((baseLift A d L n T f).left ≫ orbitMotion A d (H) n g) ≫ (πf)
    rw [Category.assoc,Category.assoc _ (orbitMotion _ _ _ _ _),field_invariant,
      lift_projection,← Category.assoc,testTurn_forget]
  · exact (testTurn T g ≫ baseLift A d L n T f).w.trans (turn A d L n g (baseLift A d L n T f)).w.symm

def testEquiv : (T ⟶ D) ≃ fixedSections A d L n T :=
  Equiv.ofBijective (fun f => ⟨_,lift_fixed A d L n T f⟩) (by
    constructor
    · intro a b h
      have e : baseLift A d L n T a = baseLift A d L n T b := congrArg Subtype.val h
      apply Over.OverMorphism.ext
      apply (cancel_epi (forgetTest T)).mp
      rw [← lift_projection,← lift_projection,e]
    · rintro ⟨z,hz⟩
      have comp (Z : Scheme.{0}) (a b : Z ⟶ (liftedTest T).left) (g : H)
          (e : a ≫ forgetTest T = b ≫ forgetTest T)
          (h : b ≫ (liftedTest T).hom = a ≫ (liftedTest T).hom ≫ baseMotion g.val) :
          a ≫ z.left ≫ (πf) = b ≫ z.left ≫ (πf) := by
        have w : (testTurn T g).left ≫ z.left = z.left ≫ orbitMotion A d (H) n g :=
          congrArg (fun u => u.left) (hz g)
        rw [← test_relation a b g e h,Category.assoc a,← Category.assoc (testTurn T g).left,
          w,Category.assoc z.left,field_invariant]
      obtain ⟨f,hf,_⟩ := descend_field_map (test_square T) (z.left ≫ (πf)) comp
      have e : f ≫ fieldModelBase A d L n = T.hom := by
        apply (cancel_epi (forgetTest T)).mp
        rw [← Category.assoc,hf,Category.assoc,(field_square A d L n).w,← Category.assoc z.left,
          show z.left ≫ orbitBase A d (H) n = _ from z.w,(test_square T).w]
      let f' : T ⟶ D := Over.homMk f e
      refine ⟨f',Subtype.ext (Over.OverMorphism.ext ?_)⟩
      apply (field_square A d L n).hom_ext
      · exact (lift_projection A d L n T f').trans hf
      · exact (baseLift A d L n T f').w.trans z.w.symm)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
