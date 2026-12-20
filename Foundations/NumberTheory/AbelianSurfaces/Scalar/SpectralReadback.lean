/- Ravel Project, various models
Recover the three weight-two readings by evaluation of the joint
rank-four radial eigenfunction. The central normalization is q⁻². -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitSpectrum
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix CategoryTheory AlgebraicGeometry Betti Polynomial
open scoped CategoryTheory.MonObj
noncomputable section
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))

def readback (W : Radial.Profile (Away F p bad) → ℂ) (i : Away F p bad × Fin 3) : ℂ :=
  let h := recoverSpin (placesNorm F p bad i.1 : ℂ)
    (Radial.operator i.1 1 W 0) (Radial.operator i.1 2 W 0)
  ![h.1,h.2.1,h.2.2] i.2

theorem trace_from_shift (w : Away F p bad) :
    Radial.operator w 1 (Radial.system (spinFactor A b bad)) 0 =
      coefficientEmbedding p (localMatrix A b (placesFrob F p bad) w).trace := by
  rw [spectrum_spin A b bad w 1 (by decide),Pi.smul_apply,Radial.system_unit,smul_eq_mul,
    mul_one,spinFactor,coeff_map,pow_one,neg_one_mul,← map_neg]
  have h := (localMatrix A b (placesFrob F p bad) w).trace_eq_neg_charpoly_coeff
  rw [show Fintype.card Index = 4 by simp [Index]] at h
  exact congrArg (coefficientEmbedding p) h.symm

theorem middle_from_shift (w : Away F p bad) :
    Radial.operator w 2 (Radial.system (spinFactor A b bad)) 0 =
      coefficientEmbedding p ((localMatrix A b (placesFrob F p bad) w).charpoly.coeff 2) := by
  rw [spectrum_spin A b bad w 2 (by decide),Pi.smul_apply,Radial.system_unit,smul_eq_mul,
    mul_one,spinFactor,coeff_map]
  norm_num

theorem readings_recovered :
    readback bad (Radial.system (spinFactor A b bad)) =
      readings A b (placesFrob F p bad) (placesNorm F p bad) (coefficientEmbedding p) := by
  funext i
  rcases i with ⟨w,i⟩
  fin_cases i <;>
    simp [readback,readings,Spin.tested,recoverSpin,trace_from_shift,middle_from_shift]

theorem recovered_action {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : Away F p bad × Fin 3 → Module.End ℂ V) (z : V) :
    (∀ i, T i z = readback bad (Radial.system (spinFactor A b bad)) i • z) ↔
    (∀ i, T i z = readings A b (placesFrob F p bad) (placesNorm F p bad)
      (coefficientEmbedding p) i • z) := by
  rw [readings_recovered]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
