/- Ravel Project, various models
The Galois action respects the descended group law on all tests.
Compatibility is checked on the faithfully flat cover of the product. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FieldDescent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def twistTest (g : Galois) (T : ClosedVariety) : ClosedVariety := Over.mk (T.hom ≫ baseMotion g)
def twistMap (g : Galois) {T S : ClosedVariety} (f : T ⟶ S) : twistTest g T ⟶ twistTest g S :=
  Over.homMk f.left (by
    change _ ≫ S.hom ≫ _ = T.hom ≫ _
    rw [← Category.assoc,f.w])
theorem twist_epi (g : Galois) {T S : ClosedVariety} (f : T ⟶ S) [Epi f.left] :
    Epi (twistMap g f) := by
  have : Epi (twistMap g f).left := ‹Epi f.left›
  exact Over.epi_of_epi_left _

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure)
    (n : ℕ) (g : L.fixingSubgroup) {T S : ClosedVariety}
local notation "H" => L.fixingSubgroup
local notation "Y" => closedOrbit A d (H) n
local notation "P" => totalObject A
local notation "q" => forwardOver A d (H) n

def sourceTurn (x : T ⟶ P) : twistTest g.val T ⟶ P :=
  Over.homMk (x.left ≫ sourceMotion A g.val) (by
    change _ ≫ totalBase A = T.hom ≫ _
    rw [Category.assoc,source_motion_base,← Category.assoc]; exact congrArg (· ≫ _) x.w)

def turn (x : T ⟶ Y) : twistTest g.val T ⟶ Y :=
  Over.homMk (x.left ≫ orbitMotion A d (H) n g) (by
    change _ ≫ orbitBase A d (H) n = T.hom ≫ _
    rw [Category.assoc,motion_base,← Category.assoc]; exact congrArg (· ≫ _) x.w)

theorem turn_pre (u : S ⟶ T) (x : T ⟶ Y) :
    turn A d L n g (u ≫ x) = twistMap g.val u ≫ turn A d L n g x :=
  Over.OverMorphism.ext (Category.assoc _ _ _)

theorem turn_forward (x : T ⟶ P) :
    turn A d L n g (x ≫ q) = sourceTurn A L g x ≫ q := by
  apply Over.OverMorphism.ext
  change (x.left ≫ globalForward A d (H) n) ≫ orbitMotion A d (H) n g =
    (x.left ≫ sourceMotion A g.val) ≫ globalForward A d (H) n
  rw [Category.assoc,motion_square,Category.assoc]

def twistRational (g : Galois) (T : ClosedVariety) :
    rationalTest (twistTest g T) ⟶ rationalTest T :=
  Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ _ = (T.hom ≫ baseMotion g) ≫ geometricPoint.hom
    rw [Category.id_comp,Category.assoc,show baseMotion g ≫ geometricPoint.hom = _ from (onSpec g).w]
    rfl)

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem turn_read (x : T ⟶ P) :
    sourceCoords A _ (sourceTurn A L g x) =
      restrictFour A (twistRational g.val T) (sourceCoords A T x) := by
  funext i
  apply congrArg Additive.ofMul
  apply Over.OverMorphism.ext
  change ((x.left ≫ sourceMotion A g.val) ≫ totalCoord A i) ≫ forgetBase A =
    𝟙 _ ≫ (x.left ≫ totalCoord A i) ≫ forgetBase A
  simp only [Category.assoc,Category.id_comp]
  exact congrArg (x.left ≫ ·) (source_motion_coord A g.val i)

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem source_turn_mul (x y : T ⟶ P) :
    sourceTurn A L g (x*y) = sourceTurn A L g x * sourceTurn A L g y := by
  apply (sourceCoords A _).injective
  rw [turn_read,tuple_mul,tuple_mul]
  simp only [plusFour,Equiv.apply_symm_apply,map_add,turn_read]

theorem turn_mul (x y : T ⟶ Y) :
    turn A d L n g (x*y) = turn A d L n g x * turn A d L n g y := by
  have e : turn A d L n g (fst (Y) (Y) * snd (Y) (Y)) =
      turn A d L n g (fst (Y) (Y)) * turn A d L n g (snd (Y) (Y)) := by
    have := twist_epi g.val ((q) ⊗ₘ (q))
    apply (cancel_epi (twistMap g.val ((q) ⊗ₘ (q)))).mp
    rw [MonObj.comp_mul (twistMap _ _) _ _,← turn_pre,← turn_pre,← turn_pre,
      MonObj.comp_mul,tensorHom_fst,tensorHom_snd,← MonObj.mul_comp,turn_forward,
      turn_forward,turn_forward,source_turn_mul,MonObj.mul_comp]
  have r := congrArg (fun a => twistMap g.val (lift x y) ≫ a) e
  rw [MonObj.comp_mul (twistMap _ _) _ _,← turn_pre,← turn_pre,← turn_pre,
    MonObj.comp_mul,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd] at r
  exact r

def turnHom : (T ⟶ Y) →* (twistTest g.val T ⟶ Y) :=
  MonoidHom.mk' (turn A d L n g) (turn_mul A d L n g)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
