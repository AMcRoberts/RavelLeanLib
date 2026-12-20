/- Ravel Project, various models
Addition and negation respect the kernel relation on arbitrary schemes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SourceCoordinates
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem descend_over {X Y Z : ClosedVariety} (q : X ⟶ Y) [EffectiveEpi q.left]
    (a : X ⟶ Z) (eq : ∀ {T : ClosedVariety} (x y : T ⟶ X), x ≫ q = y ≫ q → x ≫ a = y ≫ a) :
    ∃ b : Y ⟶ Z, q ≫ b = a := by
  have rel {T : Scheme} (f g : T ⟶ X.left) (h : f ≫ q.left = g ≫ q.left) :
      f ≫ a.left = g ≫ a.left := by
    let W : ClosedVariety := Over.mk (f ≫ X.hom)
    let x : W ⟶ X := Over.homMk f rfl
    let y : W ⟶ X := Over.homMk g (by
      change g ≫ X.hom = f ≫ X.hom
      rw [← q.w,← Category.assoc,← Category.assoc,h])
    exact congrArg (fun z => z.left) (eq x y (Over.OverMorphism.ext h))
  let b := EffectiveEpi.desc q.left a.left rel
  have hb : q.left ≫ b = a.left := EffectiveEpi.fac _ _ _
  have base : b ≫ Z.hom = Y.hom := by
    rw [← cancel_epi q.left,← Category.assoc,hb,Over.w,Over.w]
  exact ⟨Over.homMk b base,Over.OverMorphism.ext hb⟩

theorem tensor_cover {X Y Z W : ClosedVariety} (f : X ⟶ Y) (g : Z ⟶ W)
    (ff : Flat f.left) (fg : Flat g.left) (ifin : IsFinite f.left) (jfin : IsFinite g.left)
    (sf : Surjective f.left) (sg : Surjective g.left) :
    Flat (f ⊗ₘ g).left ∧ IsFinite (f ⊗ₘ g).left ∧ Surjective (f ⊗ₘ g).left := by
  rw [Over.tensorHom_left]
  exact ⟨MorphismProperty.pullbackMap (P := @Flat) ff fg f.w.symm g.w.symm,
    MorphismProperty.pullbackMap (P := @IsFinite) ifin jfin f.w.symm g.w.symm,
    MorphismProperty.pullbackMap (P := @Surjective) sf sg f.w.symm g.w.symm⟩

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)
  {T U : ClosedVariety}

def plusFour (x y : T ⟶ totalObject A) :=
  (sourceCoords A T).symm (sourceCoords A T x + sourceCoords A T y)
def minusFour (x : T ⟶ totalObject A) :=
  (sourceCoords A T).symm (-sourceCoords A T x)
def nilFour (T : ClosedVariety) := (sourceCoords A T).symm 0

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem plus_pull (u : U ⟶ T) (x y : T ⟶ totalObject A) :
    u ≫ plusFour A x y = plusFour A (u ≫ x) (u ≫ y) := by
  apply (sourceCoords A U).injective
  rw [read_pull,plusFour,plusFour,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    map_add,read_pull,read_pull]

theorem minus_pull (u : U ⟶ T) (x : T ⟶ totalObject A) :
    u ≫ minusFour A x = minusFour A (u ≫ x) := by
  apply (sourceCoords A U).injective
  rw [read_pull,minusFour,minusFour,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    map_neg,read_pull]

theorem shift_cancel (x : T ⟶ totalObject A) (g : orbitKernel A d.basis H n) :
    (x ≫ shiftOver A d H n g) ≫ forwardOver A d H n = x ≫ forwardOver A d H n := by
  rw [Category.assoc]
  exact congrArg (x ≫ ·) (Over.OverMorphism.ext (global_fixed A H n d g))

theorem test_shift {Y : ClosedVariety} (x y : T ⟶ totalObject A)
    (eq : x ≫ forwardOver A d H n = y ≫ forwardOver A d H n)
    (f h : T ⟶ Y)
    (ok : ∀ {U : ClosedVariety} (z : U ⟶ T) (g : orbitKernel A d.basis H n),
      z ≫ x = (z ≫ y) ≫ shiftOver A d H n g → z ≫ f = z ≫ h) : f = h := by
  apply Over.OverMorphism.ext
  apply Scheme.hom_ext_of_forall
  intro t
  obtain ⟨V,hV,g,e⟩ := global_translates A d H n x.left y.left (congrArg (fun a => a.left) eq) t
  let U : ClosedVariety := Over.mk (V.ι ≫ T.hom)
  let z : U ⟶ T := Over.homMk V.ι rfl
  refine ⟨V,hV,?_⟩
  exact congrArg (fun a => a.left) (ok z g (Over.OverMorphism.ext
    (e.trans (Category.assoc _ _ _).symm)))

theorem plus_congr (x y z : T ⟶ totalObject A)
    (eq : x ≫ forwardOver A d H n = y ≫ forwardOver A d H n) :
    plusFour A x z ≫ forwardOver A d H n = plusFour A y z ≫ forwardOver A d H n := by
  apply test_shift A d H n x y eq
  intro U u g e
  have t : plusFour A ((u ≫ y) ≫ shiftOver A d H n g) (u ≫ z) =
      plusFour A (u ≫ y) (u ≫ z) ≫ shiftOver A d H n g := by
    apply (sourceCoords A U).injective
    simp only [plusFour,read_shift,Equiv.apply_symm_apply]
    abel
  rw [← Category.assoc,← Category.assoc,plus_pull,plus_pull,e,t,shift_cancel]

theorem minus_congr (x y : T ⟶ totalObject A)
    (eq : x ≫ forwardOver A d H n = y ≫ forwardOver A d H n) :
    minusFour A x ≫ forwardOver A d H n = minusFour A y ≫ forwardOver A d H n := by
  apply test_shift A d H n x y eq
  intro U u g e
  have t : minusFour A ((u ≫ y) ≫ shiftOver A d H n g) =
      minusFour A (u ≫ y) ≫ shiftOver A d H n (-g) := by
    apply (sourceCoords A U).injective
    simp only [minusFour,read_shift,Equiv.apply_symm_apply,AddSubgroup.coe_neg,map_neg]
    abel
  rw [← Category.assoc,← Category.assoc,minus_pull,minus_pull,e,t,shift_cancel]

theorem plus_comm (x y : T ⟶ totalObject A) : plusFour A x y = plusFour A y x := by
  rw [plusFour,plusFour,add_comm]

theorem plus_congr_both (x y z w : T ⟶ totalObject A)
    (e : x ≫ forwardOver A d H n = y ≫ forwardOver A d H n)
    (h : z ≫ forwardOver A d H n = w ≫ forwardOver A d H n) :
    plusFour A x z ≫ forwardOver A d H n = plusFour A y w ≫ forwardOver A d H n := by
  rw [plus_congr A d H n x y z e,plus_comm A y z,plus_comm A y w]
  exact plus_congr A d H n z w y h
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
