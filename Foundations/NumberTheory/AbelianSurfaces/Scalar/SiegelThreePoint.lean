import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelSurfaceTest

/-! Three evaluations suffice to detect failure of either scalar equation
on the opposite sheet. All the inputs are fixed before the scalar is chosen. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
open Matrix NumberField Places ArithmeticDiagram SpinSheets
open scoped Classical
noncomputable section

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)

open CategoryTheory AlgebraicGeometry FiniteSurvivalModularity
open scoped CategoryTheory.MonObj

variable [Fact p.Prime] (X : Surface.Variety) [GrpObj X] [IsProper X.hom]
    [GeometricallyIntegral X.hom] (basis : Module.Basis Index ℤ_[p] (Surface.Integral X p))

/-- Compare the lifted section with the exact values read off the surface
at every finite precision. The witnesses are among three adelic arguments. -/
theorem sheet_comparison (hp : 2 < prime v) (d : ℕ) (hd : 0 < d) :
    let f := (testSection v hp d).val
    let L := commonLevel v d
    let c := fun r => integralReading X basis bad (v,r)
    adelic L f ≠ 0 ∧
    (∀ r n, PadicInt.toZModPow n (c r) = SurfaceMatch.finiteEigenvalue X basis bad n v r) ∧
    (∀ r, Surface.complexRead p (c r) =
      Surface.readback bad (Radial.system (Surface.spinFactor X basis bad)) (v,r)) ∧
    (∀ _inst : Fintype (Sheets L (heckeElement ℚ p bad (v,0))),
      sectionHecke L (heckeElement ℚ p bad (v,0)) f = Surface.complexRead p (c 0) • f) ∧
    ∀ m : Bool, ∀ _inst : Fintype (Sheets L (symbol v m)),
      ∃ i : Fin 3, adelic L (sectionHecke L (symbol v m) f) (sheetProbes v d m i) ≠
        Surface.complexRead p (c (if m then 2 else 1)) * adelic L f (sheetProbes v d m i) := by
  intro f L c
  refine ⟨thetaTranslate_nonzero _ _,fun r n => (SurfaceMatch.finite_value X basis bad n v r).symm,
    ?_,?_,?_⟩
  · intro r
    rw [Surface.readings_recovered]
    exact integralReading_eq_readings X basis bad _
  · intro inst
    exact SurfaceMatch.translated_central X basis bad (moves (tower v d)) (oppositeSheet v hp d) v
  intro m inst
  exact three_point v hp d (hd.trans_le (Nat.le_add_left _ _)) m _

#print axioms sheet_comparison
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
