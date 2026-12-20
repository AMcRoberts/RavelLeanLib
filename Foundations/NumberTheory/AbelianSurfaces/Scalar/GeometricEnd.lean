/- Ravel Project, various models
Read the geometric endomorphism condition as an equality of morphisms on
the base-changed product. The implication from geometric points uses
reducedness of the product and separatedness of the target. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.QuotientSections
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
attribute [local instance] projection_proper
abbrev geomSquare := pullback (projection A) (projection A)
abbrev firstG : geomSquare A ⟶ baseExt A := pullback.fst _ _
abbrev secondG : geomSquare A ⟶ baseExt A := pullback.snd _ _
abbrev squareBase := firstG A ≫ projection A
abbrev squareOver : Variety := Over.mk (squareBase A ≫ geometricPoint.hom)

def firstOver : squareOver A ⟶ baseObject A :=
  Over.homMk (firstG A) (Category.assoc _ _ _).symm
def secondOver : squareOver A ⟶ baseObject A :=
  Over.homMk (secondG A) (by
    change secondG A ≫ projection A ≫ geometricPoint.hom = squareBase A ≫ geometricPoint.hom
    rw [← Category.assoc]
    exact congrArg (· ≫ geometricPoint.hom) (pullback.condition (f := projection A)
      (g := projection A)).symm)

def geomMultiply : geomSquare A ⟶ baseExt A :=
  let f := (firstOver A ≫ universal A) * (secondOver A ≫ universal A)
  pullback.lift f.left (squareBase A) f.w

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem multiply_over : geomMultiply A ≫ projection A = squareBase A :=
  pullback.lift_snd _ _ _

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem multiply_points (z : ClosedBase ⟶ geomSquare A) (x y : Points A)
    (hx : z ≫ firstG A = liftPoint A x) (hy : z ≫ secondG A = liftPoint A y) :
    z ≫ geomMultiply A = liftPoint A (x+y) := by
  have h : z ≫ squareBase A = 𝟙 _ := by rw [squareBase,← Category.assoc,hx,lift_snd]
  let a : geometricPoint ⟶ squareOver A := Over.homMk z (by
    change z ≫ squareBase A ≫ _ = _
    rw [← Category.assoc,h,Category.id_comp])
  have i : a ≫ firstOver A = asOver A x := Over.OverMorphism.ext hx
  have j : a ≫ secondOver A = asOver A y := Over.OverMorphism.ext hy
  let f := (firstOver A ≫ universal A) * (secondOver A ≫ universal A)
  have e : a ≫ f = (x+y).toMul := by
    unfold f
    rw [MonObj.comp_mul,← Category.assoc,i,← Category.assoc,j,
      universal_eval,universal_eval]
    rfl
  apply pullback.hom_ext
  · rw [Category.assoc,show geomMultiply A ≫ forgetBase A = f.left from pullback.lift_fst _ _ _,
      lift_fst]
    exact congrArg (fun q => q.left) e
  · rw [Category.assoc,multiply_over,lift_snd,h]

def both (u : baseExt A ⟶ baseExt A) (hbase : u ≫ projection A = projection A) :
    geomSquare A ⟶ geomSquare A :=
  pullback.lift (firstG A ≫ u) (secondG A ≫ u)
    (by rw [Category.assoc,Category.assoc,hbase]; exact pullback.condition)

theorem preserves_multiply (f : Points A →+ Points A) (u : baseExt A ⟶ baseExt A)
    (hbase : u ≫ projection A = projection A)
    (ev : ∀ x, liftPoint A x ≫ u = liftPoint A (f x)) :
    geomMultiply A ≫ u = both A u hbase ≫ geomMultiply A := by
  have integral : IsIntegral (geomSquare A) := by
    let F := (Over.pullback geometricPoint.hom).obj A
    have sq : IsIntegral (F ⊗ F).left := by
      dsimp [F,geometricPoint,Base,Closure]; infer_instance
    exact sq
  have proper : IsProper (squareBase A) := by
    unfold squareBase firstG
    infer_instance
  have eq : (geomMultiply A ≫ u) ≫ projection A = squareBase A := by
    rw [Category.assoc,hbase,multiply_over]
  have ft : LocallyOfFiniteType ((geomMultiply A ≫ u) ≫ projection A) := by
    rw [eq]; infer_instance
  apply ext_of_apply_eq (projection A) Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro w _ hw
    let z := pointOfClosedPoint (squareBase A) w hw
    have hz : z ≫ squareBase A = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    have a : (z ≫ firstG A) ≫ projection A = 𝟙 _ := by rw [Category.assoc]; exact hz
    have c : (z ≫ secondG A) ≫ projection A = 𝟙 _ := by
      rw [Category.assoc,show secondG A ≫ projection A = squareBase A from pullback.condition.symm,hz]
    let x := descendPoint A _ a
    let y := descendPoint A _ c
    have hx : z ≫ firstG A = liftPoint A x := (lift_descend A _ a).symm
    have hy : z ≫ secondG A = liftPoint A y := (lift_descend A _ c).symm
    have mul := multiply_points A (z ≫ both A u hbase) (f x) (f y)
      (by rw [Category.assoc,both,pullback.lift_fst,← Category.assoc,hx,ev])
      (by rw [Category.assoc,both,pullback.lift_snd,← Category.assoc,hy,ev])
    have e : z ≫ geomMultiply A ≫ u = z ≫ both A u hbase ≫ geomMultiply A := by
      rw [← Category.assoc,multiply_points A z x y hx hy,ev,map_add,← Category.assoc,mul]
    have zw : z (IsLocalRing.closedPoint Closure) = w := pointOfClosedPoint_apply (squareBase A) w hw _
    rw [← zw,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,e]
  · rw [eq,Category.assoc,multiply_over]
    unfold squareBase
    rw [← Category.assoc,both,pullback.lift_fst,Category.assoc,hbase]

def integerEnd (z : ℤ) : baseExt A ⟶ baseExt A :=
  pullback.lift ((universal A)^z).left (projection A) ((universal A)^z).w

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem integer_eval (z : ℤ) (x : Points A) :
    liftPoint A x ≫ integerEnd A z = liftPoint A (z • x) := by
  have e : asOver A x ≫ (universal A)^z = (z • x).toMul := by
    rw [GrpObj.comp_zpow,universal_eval]; rfl
  apply pullback.hom_ext
  · rw [Category.assoc,show integerEnd A z ≫ forgetBase A = ((universal A)^z).left from
      pullback.lift_fst _ _ _,lift_fst]
    exact congrArg (fun q => q.left) e
  · rw [Category.assoc,show integerEnd A z ≫ projection A = projection A from
      pullback.lift_snd _ _ _,lift_snd,lift_snd]

def scalarEndomorphisms : Prop :=
  ∀ u : baseExt A ⟶ baseExt A, ∀ h : u ≫ projection A = projection A,
    geomMultiply A ≫ u = both A u h ≫ geomMultiply A → ∃ z : ℤ, u = integerEnd A z

theorem scalar_on_points (sc : scalarEndomorphisms A) : scalarGeometry A := by
  rintro f ⟨u,h,ev⟩
  obtain ⟨z,rfl⟩ := sc u h (preserves_multiply A f u h ev)
  exact ⟨z,fun x => lift_inj A ((ev x).symm.trans (integer_eval A z x))⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
