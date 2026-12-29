import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelCentralAction
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteSurvivalModularity

/-! The three spherical coordinates of a surface, at every finite precision,
and the central action on the actual adelic section and all of its translates. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceMatch
open Betti ArithmeticDiagram FiniteSurvivalModularity Matrix AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
noncomputable section

variable (A : Surface.Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Surface.Integral A p))
    (bad : Finset (Surface.Place ℚ))

abbrev PlaceIndex (p : ℕ) (bad : Finset (Surface.Place ℚ)) := Surface.Away ℚ p bad

/-- Use the same set of shifts for every surface. The inverse of q is
computed in the integral ring before passing to the finite quotient. -/
def finiteAction (n : ℕ) (v : PlaceIndex p bad) (i : Fin 3)
    (W : Radial.Profile (PlaceIndex p bad) → ZMod (p^n)) :=
  let q := (Surface.placesNorm ℚ p bad v : ZMod (p^n))
  let u := PadicInt.toZModPow n (normInvInt ℚ p bad v)
  ![u^2 • W, Radial.operator v 1 W,
    u • (Radial.operator v 2 W - ((q^3 + q)*u^2) • W)] i

theorem finite_match (n : ℕ) (v : PlaceIndex p bad) (i : Fin 3) :
    let W := Radial.system (Surface.finiteFactor A b bad n)
    finiteAction bad n v i W =
      PadicInt.toZModPow n (integralReading A b bad (v,i)) • W := by
  intro W
  have tr := (Surface.integralDual b (Surface.action A) (Surface.placesFrob ℚ p bad v)).trace_eq_neg_charpoly_coeff
  rw [show Fintype.card Index = 4 by simp [Index]] at tr
  have first := Surface.spectrum_finite A b bad n v 1 (by decide)
  have second := Surface.spectrum_finite A b bad n v 2 (by decide)
  change Radial.operator v 1 W = _ • W at first
  change Radial.operator v 2 W = _ • W at second
  fin_cases i
  · simp [finiteAction,integralReading]
  · simp only [finiteAction,integralReading,Matrix.cons_val_one,Matrix.cons_val_zero,
      Fin.reduceFinMk,first]
    rw [tr,← Surface.factor_reduction A b bad n v,Polynomial.coeff_map,map_neg]
    simp [Surface.integralFactor]
  · simp [finiteAction,integralReading,second,← Surface.factor_reduction A b bad n v,
      Polynomial.coeff_map,Surface.integralFactor,← sub_smul,smul_smul,mul_comm]

/-- Read the eigenvalue off the normalized finite eigenfunction at its
origin, without inserting a Frobenius trace into the operator. -/
def finiteEigenvalue (n : ℕ) (v : PlaceIndex p bad) (i : Fin 3) :=
  finiteAction bad n v i (Radial.system (Surface.finiteFactor A b bad n)) 0

theorem finite_value (n : ℕ) (v : PlaceIndex p bad) (i : Fin 3) :
    finiteEigenvalue A b bad n v i = PadicInt.toZModPow n (integralReading A b bad (v,i)) := by
  rw [finiteEigenvalue,finite_match,Pi.smul_apply,Radial.system_unit,smul_eq_mul,mul_one]

theorem lift_unique (v : PlaceIndex p bad) (i : Fin 3) :
    ∃! c : ℤ_[p], (∀ n, PadicInt.toZModPow n c = finiteEigenvalue A b bad n v i) ∧
      Surface.complexRead p c =
        Surface.readback bad (Radial.system (Surface.spinFactor A b bad)) (v,i) := by
  refine ⟨integralReading A b bad (v,i),⟨fun n => (finite_value A b bad n v i).symm,?_⟩,?_⟩
  · rw [Surface.readings_recovered]
    exact integralReading_eq_readings A b bad (v,i)
  intro y hy
  exact PadicInt.ext_of_toZModPow.mp fun n =>
    (hy.1 n).trans (finite_value A b bad n v i)

theorem central_target (v : PlaceIndex p bad) :
    Surface.readback bad (Radial.system (Surface.spinFactor A b bad)) (v,0) =
      ((Surface.placesNorm ℚ p bad v : ℂ)^2)⁻¹ := rfl

theorem actual_central (v : PlaceIndex p bad)
    [Fintype (Sheets principalFour (heckeElement ℚ p bad (v,0)))] (f : sections principalFour) :
    sectionHecke principalFour (heckeElement ℚ p bad (v,0)) f =
      Surface.complexRead p (integralReading A b bad (v,0)) • f := by
  have val := (integralReading_eq_readings A b bad (v,0)).trans
    (congrFun (Surface.readings_recovered A b bad).symm (v,0))
  rw [Surface.complexRead,RingHom.comp_apply,val,central_target]
  exact Central.central_eigen v f

#print axioms finite_match
#print axioms lift_unique
#print axioms actual_central
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceMatch
