/- Ravel Project, various models
Single-level input for the full surface comparison. All higher
coordinates are constructed after deriving division from properness. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeometricDivision
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiagramOccurrence
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceSpin
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix Betti AlgebraicGeometry MeasureTheory
noncomputable section

namespace Surface
open scoped CategoryTheory.MonObj
variable (A : Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (p : ℕ) [Fact p.Prime]

structure FirstLevel where
  roots : Index → Points A
  killed : ∀ i, p • roots i = 0
  span : ∀ x : Points A, p • x = 0 → ∃ r : Index → ZMod p, Tate.residueSum roots r = x
  free : ∀ r : Index → ZMod p, Tate.residueSum roots r = 0 → r = 0

variable {A p}
theorem FirstLevel.finite_torsion (d : FirstLevel A p) :
    Set.Finite {x : Points A | p • x = 0} := by
  apply (Set.finite_range (Tate.residueSum (p := p) d.roots)).subset
  intro x hx
  exact d.span x hx

theorem FirstLevel.surjective (d : FirstLevel A p) :
    Function.Surjective (fun x : Points A => p • x) :=
  division_surjective A p d.finite_torsion

def FirstLevel.divide (d : FirstLevel A p) (x : Points A) : Points A :=
  (d.surjective x).choose

theorem FirstLevel.right (d : FirstLevel A p) (x : Points A) : p • d.divide x = x :=
  (d.surjective x).choose_spec

def FirstLevel.basis (d : FirstLevel A p) : Module.Basis Index ℤ_[p] (Integral A p) :=
  Tate.basisOfDivision d.divide d.right d.roots d.killed d.span d.free

theorem FirstLevel.finrank (d : FirstLevel A p) : Module.finrank ℚ_[p] (Dual A p) = 4 := by
  rw [(Tate.dualCoordinates d.basis).finrank_eq]
  simp [Index]
end Surface
end
namespace Cusp
variable {F : Type} [Field F] [NumberField F] [∀ p, MeasurableSpace (Orbit F p)]
    (measures : ∀ p, Measure (Orbit F p))

theorem constantTerm_invariant (p : Parabolic) [MeasurableConstSMul (radical F p) (Orbit F p)]
    [SMulInvariantMeasure (radical F p) (Orbit F p) (measures p)]
    (f : Ambient F → ℂ) (g : Global F) (u : radical F p) :
    constantTerm measures f p (g*u.val) = constantTerm measures f p g := by
  have e := integral_smul_eq_self (μ := measures p) (g := u) (fun x => f (g • embed F p x))
  simpa only [embed_action,mul_smul,constantTerm] using e
end Cusp
end Foundations.NumberTheory.AbelianSurfaces.Scalar
