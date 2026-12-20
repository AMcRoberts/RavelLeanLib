/- Ravel Project, various models
The three spherical readings in terms of the surface's dual Tate
representation, with residue cardinality in the multiplier slot. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SpinReciprocity
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceMatrix
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    {Ω : Type} (frobenius : Ω → Galois) (norm : Ω → ℕ) (embedding : ℚ_[p] →+* ℂ)

def localMatrix (v : Ω) : Four ℚ_[p] := matrixAction b (action A) (frobenius v)

def readings (i : Ω × Fin 3) : ℂ :=
  let t := Spin.tested (localMatrix A b frobenius i.1) (norm i.1)
  embedding (![t.1,t.2.1,t.2.2] i.2)

theorem spin_at (v : Ω) (positive : 0 < norm v)
    (law : (localMatrix A b frobenius v)ᵀ * Matrix.J (Fin 2) ℚ_[p] * localMatrix A b frobenius v =
      (norm v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p]) (x : ℂ) :
    let c := readings A b frobenius norm embedding
    fullSpin (norm v : ℂ) (c (v,0)) (c (v,1)) (c (v,2)) x =
      ((localMatrix A b frobenius v).charpoly.map embedding).eval x := by
  have e := Spin.spin_identification _ (norm v : ℚ_[p]) (by exact_mod_cast positive.ne') law embedding x
  simp only [map_natCast] at e
  exact e

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
