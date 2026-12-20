/- Ravel Project, various models
Semilinear motion of the fourth power. The order is contravariant
on schemes and the action on geometric coordinates is on the left. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitIsogenyScheme
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev baseMotion (g : Galois) : ClosedBase ⟶ ClosedBase := (onSpec g).left
theorem motion_one : baseMotion 1 = 𝟙 _ := congrArg (fun f => f.left) onSpec_one
theorem motion_pair (g h : Galois) :
    baseMotion g ≫ baseMotion h = baseMotion (g*h) :=
  congrArg (fun f => f.left) (onSpec_mul g h).symm

variable (A : Variety)
abbrev rationalCoord (i : Index) := totalCoord A i ≫ forgetBase A

theorem coord_base (i : Index) :
    rationalCoord A i ≫ A.hom = totalBase A ≫ geometricPoint.hom := by
  rw [rationalCoord,Category.assoc,show forgetBase A ≫ A.hom =
      projection A ≫ geometricPoint.hom from pullback.condition,← Category.assoc,coord_over]

theorem source_ext {X : Scheme} (f g : X ⟶ totalSpace A)
    (base : f ≫ totalBase A = g ≫ totalBase A)
    (coords : ∀ i, f ≫ rationalCoord A i = g ≫ rationalCoord A i) : f = g := by
  let T : ClosedVariety := Over.mk (g ≫ totalBase A)
  let x : T ⟶ totalObject A := Over.homMk f base
  let y : T ⟶ totalObject A := Over.homMk g rfl
  suffices x = y from congrArg (fun z => z.left) this
  apply ordered_ext
  intro i
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]; exact coords i
  · change (f ≫ totalCoord A i) ≫ projection A = (g ≫ totalCoord A i) ≫ projection A
    rw [Category.assoc f,Category.assoc g,coord_over,base]

abbrev twistedSource (g : Galois) : ClosedVariety := Over.mk (totalBase A ≫ baseMotion g)
def twistedCoord (g : Galois) (i : Index) : Additive (rationalTest (twistedSource A g) ⟶ A) :=
  Additive.ofMul (Over.homMk (rationalCoord A i) (by
    change rationalCoord A i ≫ A.hom = (totalBase A ≫ baseMotion g) ≫ geometricPoint.hom
    rw [coord_base,Category.assoc,show baseMotion g ≫ geometricPoint.hom =
      geometricPoint.hom from (onSpec g).w]))

def sourceMotion (g : Galois) : totalSpace A ⟶ totalSpace A :=
  (writeCoord A (T := twistedSource A g) (twistedCoord A g)).left

@[reassoc] theorem source_motion_base (g : Galois) :
    sourceMotion A g ≫ totalBase A = totalBase A ≫ baseMotion g :=
  (writeCoord A (T := twistedSource A g) (twistedCoord A g)).w

@[reassoc] theorem source_motion_coord (g : Galois) (i : Index) :
    sourceMotion A g ≫ rationalCoord A i = rationalCoord A i := by
  rw [rationalCoord,← Category.assoc,sourceMotion,write_eval,pullback.lift_fst]; rfl

theorem source_motion_one : sourceMotion A 1 = 𝟙 _ := by
  apply source_ext
  · rw [source_motion_base,motion_one,Category.comp_id,Category.id_comp]
  intro i; rw [source_motion_coord,Category.id_comp]

theorem source_motion_pair (g h : Galois) :
    sourceMotion A g ≫ sourceMotion A h = sourceMotion A (g*h) := by
  apply source_ext
  · rw [Category.assoc,source_motion_base,source_motion_base_assoc,motion_pair,source_motion_base]
  intro i; rw [Category.assoc,source_motion_coord,source_motion_coord,source_motion_coord]

variable {p : ℕ} [Fact p.Prime] [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

theorem translate_formula (g : orbitKernel A d.basis H n) (i : Index) :
    totalMove A d.basis H n g ≫ rationalCoord A i =
      ((readCoord A (𝟙 (totalObject A)) i).toMul *
        (testBase (totalObject A) ≫ (g.val i).toMul)).left := by
  have h := congrArg (fun t => (t i).toMul.left) (read_shift A d H n (𝟙 (totalObject A)) g)
  rw [Category.id_comp] at h
  rw [rationalCoord,← Category.assoc]
  exact h

def shiftConjugate (g : H) (k : orbitKernel A d.basis H n) : orbitKernel A d.basis H n :=
  ⟨diagonalAction A g.val k.val,orbit_stable A d.basis H n g k.val k.property⟩

def rationalMotion (g : Galois) : rationalTest (totalObject A) ⟶ rationalTest (totalObject A) :=
  Over.homMk (sourceMotion A g) (by
    change _ ≫ totalBase A ≫ geometricPoint.hom = totalBase A ≫ geometricPoint.hom
    rw [← Category.assoc,source_motion_base,Category.assoc,
      show baseMotion g ≫ geometricPoint.hom = _ from (onSpec g).w])

theorem shift_conjugacy (g : H) (k : orbitKernel A d.basis H n) :
    sourceMotion A g.val ≫ totalMove A d.basis H n k =
      totalMove A d.basis H n (shiftConjugate A d H n g k) ≫ sourceMotion A g.val := by
  apply source_ext
  · have h (t : orbitKernel A d.basis H n) :
        totalMove A d.basis H n t ≫ totalBase A = totalBase A := (shiftOver A d H n t).w
    rw [Category.assoc,Category.assoc,h,source_motion_base,← Category.assoc,h]
  intro i
  rw [Category.assoc,Category.assoc,source_motion_coord,translate_formula,translate_formula]
  let r := rationalMotion A g.val
  let x := (readCoord A (𝟙 (totalObject A)) i).toMul
  let b := testBase (totalObject A)
  have ex : r ≫ x = x := by
    apply Over.OverMorphism.ext
    change sourceMotion A g.val ≫ ((𝟙 _ ≫ totalCoord A i) ≫ forgetBase A) =
      ((𝟙 _ ≫ totalCoord A i) ≫ forgetBase A)
    rw [Category.id_comp]; exact source_motion_coord A g.val i
  have eb : r ≫ b = b ≫ onSpec g.val := Over.OverMorphism.ext (source_motion_base A g.val)
  have e : r ≫ (x * (b ≫ (k.val i).toMul)) =
      x * (b ≫ ((shiftConjugate A d H n g k).val i).toMul) := by
    rw [MonObj.comp_mul,ex,← Category.assoc,eb,Category.assoc]; rfl
  exact congrArg (fun t => t.left) e
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
