/- Ravel Project, various models
A basis at a single torsion level suffices to form all the arithmetic
matrices of the contravariant Tate system at this prime. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceRealization
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TateBasis
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj
noncomputable section

variable {M I G : Type*} [AddCommGroup M] [Fintype I] [DecidableEq I] [Group G]
    {p : ℕ} [Fact p.Prime]

def matrixAction (b : Module.Basis I ℤ_[p] (Tate.ModuleAt p M)) (ρ : G →* AddMonoid.End M) :
    G →* Matrix I I ℚ_[p] :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    ((Tate.dualCoordinates b).conjRingEquiv.toMonoidHom.comp (Tate.dualAction p ρ))

theorem matrixAction_apply (b : Module.Basis I ℤ_[p] (Tate.ModuleAt p M))
    (ρ : G →* AddMonoid.End M) (g : G) (φ : Tate.Dual p M) :
    matrixAction b ρ g *ᵥ Tate.dualCoordinates b φ =
      Tate.dualCoordinates b (Tate.dualAction p ρ g φ) := by
  let e := Tate.dualCoordinates b
  let T := Tate.dualAction p ρ g
  change LinearMap.toMatrix' (e.conjRingEquiv T) *ᵥ e φ = e (T φ)
  rw [LinearMap.toMatrix'_mulVec]
  change e (T (e.symm (e φ))) = _
  rw [LinearEquiv.symm_apply_apply]

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

def atPrime (p : ℕ) [Fact p.Prime] (divide : Points A → Points A)
    (right : ∀ x, p • divide x = x)
    (b : Fin 4 → Points A) (killed : ∀ i, p • b i = 0)
    (span : ∀ x : Points A, p • x = 0 → ∃ r : Fin 4 → ZMod p, Tate.residueSum b r = x)
    (free : ∀ r : Fin 4 → ZMod p, Tate.residueSum b r = 0 → r = 0) :
    Galois →* Matrix (Fin 4) (Fin 4) ℚ_[p] :=
  matrixAction (Tate.basisOfDivision divide right b killed span free) (action A)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
