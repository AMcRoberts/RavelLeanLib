import Foundations.Substitutions.Evolution.FaceOracle
import Foundations.Substitutions.Evolution.FaceOracleProof
import Foundations.Substitutions.Evolution.FaceTrace
import Foundations.Substitutions.Evolution.FacePulse
import Foundations.Substitutions.Evolution.FaceTate
import Foundations.Substitutions.Evolution.OracleCounts
import Foundations.Substitutions.Evolution.FiniteSurvivalSlots
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence
import Implementation.Substitutions.OracleRealization
import Foundations.Substitutions.Evolution.ObserverMass
import Implementation.Substitutions.LinearOracle
import Implementation.Substitutions.FaceOracleMain

/-! Kernel audit for the pure-Lean Face Oracle, its Finite Survival / Wilson
Equivalence bridges, and the YM-backed `OracleRealization` layer (`CloverNative`,
`SlotBalance`, `Decoder`, `Assembly.selection`).
Verifies:
1. Strict legacy-free and `MeasureTheory`-free transitive dependencies on all
   pure discrete Oracle / Finite Survival / Wilson Equivalence declarations;
2. Legacy-free (`Galois`, `Faltings`, `AdelicSadic`, `PerronData`, `analyticSections`,
   `research`, `placeEval`, `libpari`) transitive dependencies and standard Lean
   axioms on the YM realization theorems. -/
namespace Foundations.Substitutions.Evolution.FaceOracleAudit

open Lean

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for d in c.getUsedConstantsAsSet do
      let path := d.toString
      if path.contains "Foundations." || path.contains "Implementation." ||
          path.contains "Ravel." || path.contains "research." then
        visit env d

private def legacyForbidden (n : Name) : Bool :=
  ["Galois", "Faltings", "AdelicSadic", "SadicGeomContext", "PerronData",
   "PerronCoordinate", "Scalar.Surface.placesFrob", "ClassicalSiegelForm",
   "analyticSections", "research", "placeEval", "libpari"].any
    (fun token => n.toString.contains token)

private def strictPureForbidden (n : Name) : Bool :=
  legacyForbidden n || n.toString.contains "MeasureTheory"

set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let deps := fun n => ((visit env n).run {}).2.toList
  for root in [
      ``Foundations.Substitutions.Evolution.FaceOracle.observe_correct,
      ``Foundations.Substitutions.Evolution.FaceOracle.checked_observe,
      ``Foundations.Substitutions.Evolution.FaceOracle.retreat_displacement,
      ``Foundations.Substitutions.Evolution.FiniteSurvivalSlots.column_unique,
      ``Foundations.Substitutions.Evolution.FiniteSurvivalSlots.unique_assignment,
      ``Foundations.Substitutions.Evolution.FiniteSurvivalSlots.slot_survival,
      ``Foundations.Substitutions.Evolution.FiniteSurvivalSlots.old_columns_fixed,
      ``Foundations.Substitutions.Evolution.FiniteSurvivalSlots.partner_exact,
      ``Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence.shear_exact,
      ``Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence.chart_equivalence,
      ``Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence.indexed_integral,
      ``Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence.wilson_equivalence,
      ``Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence.row_hecke,
      ``Foundations.Substitutions.OracleRealization.balanced_sum,
      ``Foundations.Substitutions.OracleRealization.oracle_trace_step,
      ``Foundations.Substitutions.OracleRealization.oracle_finite_survival,
      ``Implementation.Substitutions.LinearOracle.evaluateLinear,
      ``FaceCLI.process] do
    let used := deps root
    let hits := used.filter strictPureForbidden
    unless hits.isEmpty do
      throwError "Unexpected legacy/measure dependencies in {root}: {hits}"
    logInfo m!"{root} passed strict pure-discrete audit ({used.length} project declarations)"
  for root in [
      ``Foundations.Substitutions.OracleRealization.density_from_root,
      ``Foundations.Substitutions.OracleRealization.root_reading,
      ``Foundations.Substitutions.OracleRealization.sheet_readings,
      ``Foundations.Substitutions.OracleRealization.oracle_ym_wilson_realization,
      ``Foundations.Substitutions.OracleRealization.oracle_ym_finite_row_realization,
      ``Foundations.Substitutions.OracleRealization.oracle_ym_observable_carrier,
      ``Foundations.Substitutions.OracleRealization.oracle_ym_decoder_symmetric,
      ``Foundations.Substitutions.OracleRealization.oracle_ym_selection,
      ``Foundations.Substitutions.OracleRealization.oracle_ym_gravity_realization,
      ``Foundations.Substitutions.OracleRealization.oracle_ym_chain_gravity_realization,
      ``Foundations.Substitutions.Evolution.ObserverMass.ym_calibrated_readout,
      ``Foundations.Substitutions.Evolution.ObserverMass.ym_uniform_gravity_readout,
      ``Foundations.Substitutions.Evolution.ObserverMass.ym_lens_tie_break] do
    let used := deps root
    let hits := used.filter legacyForbidden
    unless hits.isEmpty do
      throwError "Unexpected legacy dependencies in {root}: {hits}"
    logInfo m!"{root} passed legacy-free YM realization audit ({used.length} project declarations)"

#print axioms Foundations.Substitutions.Evolution.FaceOracle.observe_correct
#print axioms Foundations.Substitutions.Evolution.FiniteSurvivalSlots.slot_survival
#print axioms Foundations.Substitutions.Evolution.FiniteSurvivalSlots.partner_exact
#print axioms Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence.wilson_equivalence
#print axioms Foundations.NumberTheory.AbelianSurfaces.PointCounts.WilsonEquivalence.row_hecke
#print axioms Foundations.Substitutions.OracleRealization.oracle_ym_wilson_realization
#print axioms Foundations.Substitutions.OracleRealization.oracle_ym_finite_row_realization
#print axioms Foundations.Substitutions.OracleRealization.oracle_ym_observable_carrier
#print axioms Foundations.Substitutions.OracleRealization.oracle_ym_decoder_symmetric
#print axioms Foundations.Substitutions.OracleRealization.oracle_ym_selection
#print axioms Foundations.Substitutions.OracleRealization.oracle_ym_gravity_realization
#print axioms Foundations.Substitutions.OracleRealization.oracle_ym_chain_gravity_realization
#print axioms Foundations.Substitutions.Evolution.ObserverMass.ym_calibrated_readout
#print axioms Foundations.Substitutions.Evolution.ObserverMass.ym_uniform_gravity_readout
#print axioms Foundations.Substitutions.Evolution.ObserverMass.ym_lens_tie_break

end Foundations.Substitutions.Evolution.FaceOracleAudit
