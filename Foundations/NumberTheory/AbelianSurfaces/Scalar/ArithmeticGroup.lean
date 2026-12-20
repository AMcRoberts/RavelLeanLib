/- Ravel Project, various models
Representation of the fixed geometric sections by the number-field
scheme. The arithmetic law uses no multiplication on the model as input. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticTests
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField Opposite
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {L : IntermediateField ℚ Closure} {T U : FieldVariety L}
def extendTest (f : T ⟶ U) : liftedTest T ⟶ liftedTest U :=
  let e : (forgetTest T ≫ f.left) ≫ U.hom = (liftedTest T).hom ≫ fieldExtension L := by
    rw [Category.assoc,f.w]; exact (test_square T).w
  Over.homMk ((test_square U).lift _ _ e) ((test_square U).lift_snd _ _ e)

theorem forget_extend (f : T ⟶ U) :
    (extendTest f).left ≫ forgetTest U = forgetTest T ≫ f.left :=
  (test_square U).lift_fst _ _ _

theorem test_naturality (f : T ⟶ U) (g : L.fixingSubgroup) :
    testTurn T g ≫ extendTest f = twistMap g.val (extendTest f) ≫ testTurn U g := by
  apply Over.OverMorphism.ext
  apply (test_square U).hom_ext
  · change ((testTurn T g).left ≫ (extendTest f).left) ≫ forgetTest U =
      ((extendTest f).left ≫ (testTurn U g).left) ≫ forgetTest U
    rw [Category.assoc,Category.assoc _ (testTurn U g).left,forget_extend,
      testTurn_forget,forget_extend,← Category.assoc,testTurn_forget]
  · exact (testTurn T g ≫ extendTest f).w.trans
      (twistMap g.val (extendTest f) ≫ testTurn U g).w.symm

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)
local notation "D" => arithObject A d L n
local notation "Y" => closedOrbit A d L.fixingSubgroup n

def fixedPull {T U : FieldVariety L} (f : T ⟶ U) :
    fixedSections A d L n U →* fixedSections A d L n T :=
  MonoidHom.mk' (fun z => ⟨extendTest f ≫ z.val,fun g => by
    rw [← Category.assoc,test_naturality,Category.assoc,z.property g,turn_pre]⟩)
    (fun x y => Subtype.ext (MonObj.comp_mul _ _ _))

theorem lift_natural {T U : FieldVariety L} (f : T ⟶ U) (a : U ⟶ D) :
    baseLift A d L n T (f ≫ a) = extendTest f ≫ baseLift A d L n U a := by
  apply Over.OverMorphism.ext
  apply (field_square A d L n).hom_ext
  · rw [lift_projection,Over.comp_left,Over.comp_left,Category.assoc (extendTest f).left,
      lift_projection,← Category.assoc (extendTest f).left,forget_extend,Category.assoc]
  · exact (baseLift A d L n T (f ≫ a)).w.trans (extendTest f ≫ baseLift A d L n U a).w.symm

theorem fixed_pull_lift {T U : FieldVariety L} (f : T ⟶ U) (a : U ⟶ D) :
    fixedPull A d L n f (testEquiv A d L n U a) = testEquiv A d L n T (f ≫ a) :=
  Subtype.ext (lift_natural A d L n f a).symm

def arithmeticFunctor : (FieldVariety L)ᵒᵖ ⥤ GrpCat.{0} where
  obj T := GrpCat.of (fixedSections A d L n T.unop)
  map f := GrpCat.ofHom (fixedPull A d L n f.unop)
  map_id T := by
    apply GrpCat.hom_ext; apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := (testEquiv A d L n T.unop).surjective x
    exact (fixed_pull_lift A d L n (𝟙 T.unop) y).trans
      (congrArg (testEquiv A d L n _) (Category.id_comp y))
  map_comp {T U V} f g := by
    apply GrpCat.hom_ext; apply MonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := (testEquiv A d L n T.unop).surjective x
    change fixedPull A d L n (g.unop ≫ f.unop) _ =
      fixedPull A d L n g.unop (fixedPull A d L n f.unop _)
    rw [fixed_pull_lift,fixed_pull_lift,fixed_pull_lift,Category.assoc]

def arithmeticRep : (arithmeticFunctor A d L n ⋙ forget _).RepresentableBy (D) where
  homEquiv {T} := testEquiv A d L n T
  homEquiv_comp f x := (fixed_pull_lift A d L n f x).symm

instance arithGroup : GrpObj (D) :=
  GrpObj.ofRepresentableBy _ _ (arithmeticRep A d L n)

theorem lift_mul {T : FieldVariety L} (x y : T ⟶ D) :
    baseLift A d L n T (x*y) = baseLift A d L n T x * baseLift A d L n T y := by
  let e := (yonedaGrpObjIsoOfRepresentableBy _ _ (arithmeticRep A d L n)).hom.app (op T)
  exact congrArg Subtype.val (e.hom.map_mul x y)

instance arithComm : IsCommMonObj (D) := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  constructor
  constructor
  intro x y
  apply (testEquiv A d L n X).injective
  apply Subtype.ext
  change baseLift A d L n X (x*y) = baseLift A d L n X (y*x)
  rw [lift_mul,lift_mul,mul_comm]

def groupBaseIso : liftedTest (D) ≅ Y :=
  Over.isoMk (modelIso A d L n).symm
    (by
      change (modelIso A d L n).inv ≫ orbitBase A d L.fixingSubgroup n = toClosure A d L n
      rw [← model_over,Iso.inv_hom_id_assoc])

theorem groupBaseIso_eval : (groupBaseIso A d L n).hom = baseLift A d L n (D) (𝟙 _) := by
  apply Over.OverMorphism.ext
  apply (field_square A d L n).hom_ext
  · rw [lift_projection]
    change (modelIso A d L n).inv ≫ fieldProjection A d L n = toField A d L n ≫ 𝟙 _
    rw [fieldProjection,Iso.inv_hom_id_assoc,Category.comp_id]
  · exact (groupBaseIso A d L n).hom.w.trans (baseLift A d L n (D) (𝟙 _)).w.symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
