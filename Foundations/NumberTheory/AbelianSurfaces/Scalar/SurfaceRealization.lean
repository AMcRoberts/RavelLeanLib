/- Ravel Project, various models
The contravariant rational Tate realization in dac:main. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfacePoints
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateDual
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (p : ℕ) [Fact p.Prime]

abbrev Integral := Tate.ModuleAt p (Points A)
abbrev Dual := Tate.Dual p (Points A)
def integralAction := Tate.action p (action A)
def representation := Tate.dualAction p (action A)

theorem pairing (g : Galois) (φ : Dual A p) (x : Integral A p) :
    representation A p g φ (integralAction A p g x) = φ x :=
  Tate.pairing p (action A) g φ x

theorem residue_iff (g h : Galois) (x : Integral A p) (n : ℕ) :
    action A g (x.val n) = action A h (x.val n) ↔
      ∃ y : Integral A p, (p : ℤ_[p])^n • y =
        integralAction A p g x - integralAction A p h x :=
  Tate.residue_iff p (action A) g h x n

variable {A} {B : Variety} [GrpObj B] [IsProper B.hom] [GeometricallyIntegral B.hom]

def isogenyEquiv (u : A ⟶ B) [IsMonHom u] (v : B ⟶ A) [IsMonHom v]
    (m : ℕ) (nz : m ≠ 0) (l : ∀ x, push v (push u x) = m • x)
    (r : ∀ x, push u (push v x) = m • x) : Dual B p ≃ₗ[ℚ_[p]] Dual A p :=
  Tate.isogenyEquiv p (push u) (push v) m nz l r

theorem isogeny_action (u : A ⟶ B) [IsMonHom u] (v : B ⟶ A) [IsMonHom v]
    (m : ℕ) (nz : m ≠ 0) (l : ∀ x, push v (push u x) = m • x)
    (r : ∀ x, push u (push v x) = m • x) (g : Galois) (φ : Dual B p) :
    isogenyEquiv p u v m nz l r (representation B p g φ) =
      representation A p g (isogenyEquiv p u v m nz l r φ) :=
  Tate.pull_intertwines p (action A) (action B) (push u) (push_action u) g φ
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
