/- Ravel Project, various models
The arithmetic input before choosing bases. Geometric points of a proper
geometrically integral group scheme and their left Galois action. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

abbrev Base := Spec (CommRingCat.of ℚ)
abbrev Variety := Over Base
abbrev Closure := AlgebraicClosure ℚ
abbrev Galois := Closure ≃ₐ[ℚ] Closure

def geometricPoint : Variety :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ Closure)))

/-- Both Spec and precomposition reverse order, giving a left action. -/
def onSpec (g : Galois) : geometricPoint ⟶ geometricPoint :=
  Over.homMk (Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ Closure)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ Closure))
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext (fun a => g.commutes a))

theorem onSpec_one : onSpec 1 = 𝟙 geometricPoint := by
  apply Over.OverMorphism.ext
  exact Spec.map_id _

theorem onSpec_mul (g h : Galois) : onSpec (g*h) = onSpec g ≫ onSpec h := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
instance pointCommutative : IsCommMonObj A :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A

abbrev Points := Additive (geometricPoint ⟶ A)

def action : Galois →* AddMonoid.End (Points A) where
  toFun g := {
    toFun := fun x => Additive.ofMul (onSpec g ≫ x.toMul)
    map_zero' := congrArg Additive.ofMul (MonObj.comp_one (M := A) (onSpec g))
    map_add' := fun x y => congrArg Additive.ofMul (MonObj.comp_mul (onSpec g) x.toMul y.toMul) }
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (onSpec 1 ≫ x.toMul) = x
    rw [onSpec_one,Category.id_comp]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (onSpec (g*h) ≫ x.toMul) =
      Additive.ofMul (onSpec g ≫ onSpec h ≫ x.toMul)
    rw [onSpec_mul,Category.assoc]

variable {A} {B : Variety} [GrpObj B] [IsProper B.hom] [GeometricallyIntegral B.hom]

def push (u : A ⟶ B) [IsMonHom u] : Points A →+ Points B where
  toFun x := Additive.ofMul (x.toMul ≫ u)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp u)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul u)

theorem push_action (u : A ⟶ B) [IsMonHom u] (g : Galois) (x : Points A) :
    push u (action A g x) = action B g (push u x) := by
  change Additive.ofMul ((onSpec g ≫ x.toMul) ≫ u) =
    Additive.ofMul (onSpec g ≫ x.toMul ≫ u)
  rw [Category.assoc]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
