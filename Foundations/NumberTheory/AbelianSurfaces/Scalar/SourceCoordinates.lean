/- Ravel Project, various models
Functor of points of the actual source. Base change and multiplication
are handled before passing to the quotient. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TestTranslations
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
abbrev rationalTest (T : ClosedVariety) : Variety := Over.mk (T.hom ≫ geometricPoint.hom)
def testBase (T : ClosedVariety) : rationalTest T ⟶ geometricPoint := Over.homMk T.hom rfl
def testMap {T U : ClosedVariety} (f : T ⟶ U) : rationalTest T ⟶ rationalTest U :=
  Over.homMk f.left (by
    change f.left ≫ U.hom ≫ _ = T.hom ≫ _
    rw [← Category.assoc,Over.w])

variable (A : Variety) {T U : ClosedVariety}

def readCoord (x : T ⟶ totalObject A) (i : Index) : Additive (rationalTest T ⟶ A) :=
  Additive.ofMul (Over.homMk ((x.left ≫ totalCoord A i) ≫ forgetBase A) (by
    rw [Category.assoc,show forgetBase A ≫ A.hom = projection A ≫ geometricPoint.hom from
      pullback.condition,← Category.assoc,Category.assoc _ _ (projection A),coord_over]
    exact congrArg (· ≫ geometricPoint.hom) x.w))

def writeCoord (x : Index → Additive (rationalTest T ⟶ A)) : T ⟶ totalObject A :=
  fourLift (Y := fun _ => patch A ⊤) fun i =>
    intoTop A (pullback.lift (x i).toMul.left T.hom (x i).toMul.w) (pullback.lift_snd _ _ _)

theorem write_eval (x : Index → Additive (rationalTest T ⟶ A)) (i : Index) :
    (writeCoord A x).left ≫ totalCoord A i =
      pullback.lift (x i).toMul.left T.hom (x i).toMul.w := by
  rw [totalCoord,← Category.assoc,← Over.comp_left,writeCoord]
  have e := four_lift_proj (T := T) (Y := fun _ => patch A ⊤) (fun j =>
    intoTop A (pullback.lift (x j).toMul.left T.hom (x j).toMul.w) (pullback.lift_snd _ _ _)) i
  exact (congrArg (fun z => z.left ≫ (⊤ : (baseExt A).Opens).ι) e).trans
    ((Category.assoc _ _ _).trans (by rw [Scheme.toIso_inv_ι,Category.comp_id]))

def sourceCoords (T : ClosedVariety) :
    (T ⟶ totalObject A) ≃ (Index → Additive (rationalTest T ⟶ A)) where
  toFun := readCoord A
  invFun := writeCoord A
  left_inv f := by
    apply ordered_ext
    intro i
    rw [write_eval]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]; rfl
    · rw [pullback.lift_snd,Category.assoc,coord_over]; exact f.w.symm
  right_inv x := by
    funext i
    apply congrArg Additive.ofMul
    apply Over.OverMorphism.ext
    change ((writeCoord A x).left ≫ totalCoord A i) ≫ forgetBase A = _
    rw [write_eval,pullback.lift_fst]; rfl

variable [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem read_pull (u : T ⟶ U) (x : U ⟶ totalObject A) :
    sourceCoords A T (u ≫ x) = restrictFour A (testMap u) (sourceCoords A U x) := by
  funext i
  apply congrArg Additive.ofMul
  apply Over.OverMorphism.ext
  change ((u.left ≫ x.left) ≫ totalCoord A i) ≫ forgetBase A =
    u.left ≫ (x.left ≫ totalCoord A i) ≫ forgetBase A
  simp only [Category.assoc]

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem read_ordered (x : Quad A) (i : Index) :
    (sourceCoords A closedOrigin (orderedPoint A x) i).toMul.left = (x i).toMul.left := by
  change ((orderedPoint A x).left ≫ totalCoord A i) ≫ forgetBase A = _
  rw [ordered_eval,lift_fst]

variable {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)
abbrev shiftOver (g : orbitKernel A d.basis H n) : totalObject A ⟶ totalObject A :=
  onFour A d.basis H n (stable_top (p := p) A n) g

theorem read_shift (x : T ⟶ totalObject A) (g : orbitKernel A d.basis H n) :
    sourceCoords A T (x ≫ shiftOver A d H n g) =
      sourceCoords A T x + restrictFour A (testBase T) g.val := by
  funext i
  apply congrArg Additive.ofMul
  apply Over.OverMorphism.ext
  let z := x.left ≫ totalCoord A i
  have e : z ≫ projection A = T.hom := by rw [show z = x.left ≫ _ from rfl,Category.assoc,coord_over]; exact x.w
  let y : rationalTest T ⟶ baseObject A := Over.homMk z (by
    change z ≫ projection A ≫ _ = _
    rw [← Category.assoc,e]; rfl)
  have h : y ≫ affinePoint A 1 (g.val i) =
      (readCoord A x i).toMul * (testBase T ≫ (g.val i).toMul) := by
    have b : y ≫ baseMap A = testBase T := Over.OverMorphism.ext e
    rw [affinePoint,MonObj.comp_mul,MonObj.comp_pow,pow_one,← Category.assoc,b]
    rfl
  change ((x.left ≫ totalMove A d.basis H n g) ≫ totalCoord A i) ≫ forgetBase A = _
  rw [Category.assoc x.left,move_coordinate,← Category.assoc x.left,Category.assoc,
    show translateG A (g.val i) ≫ forgetBase A = (affinePoint A 1 (g.val i)).left from
      pullback.lift_fst _ _ _]
  exact congrArg (fun f => f.left) h
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
