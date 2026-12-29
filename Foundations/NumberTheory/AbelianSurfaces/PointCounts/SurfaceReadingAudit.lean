import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceHistory
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceUnconditionalModularity

/-! Inspect the types and proof terms reachable from the point-count
readings and unconditional modularity. An import list alone cannot tell which arithmetic a proof used. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.Audit
open Lean Foundations.NumberTheory.AbelianSurfaces

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for d in c.getUsedConstantsAsSet do
      let path := d.toString
      if path.contains "Foundations." || path.contains "Ravel." then
        visit env d

private def forbidden (n : Name) : Bool :=
  ["Galois", "Faltings", "Surface.action", "Surface.spinFactor", "Surface.integralFactor",
   "Surface.finiteFactor", "Surface.placesFrob", "Surface.chosenFrob", "Surface.frobStage",
   "Surface.FirstLevel", "FiniteSurvivalModularity", "Surface.matrixAction",
   "ClassicalSiegelForm", "QuotientKernel", "Wilson", "MeasureTheory"].any
    (fun token => n.toString.contains token)

private def strictForbidden (n : Name) : Bool :=
  forbidden n || n.toString.contains "analyticSections"

set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let deps := fun n => ((visit env n).run {}).2.toList
  -- Check the traversal against a known legacy reading.
  unless (deps ``Scalar.Surface.spinFactor).contains ``Scalar.Surface.placesFrob do
    throwError "The control no longer reaches a tagged arithmetic declaration"
  for root in [
      ``LocalHecke.iwasawa, ``LocalHecke.phi_hecke_eigen, ``LocalHecke.exists_satake_params,
      ``LocalHecke.localHecke_zero_eigen, ``LocalHecke.localHecke_one_eigen,
      ``LocalHecke.localHecke_two_eigen,
      ``PointCounts.globalProfile_finiteProfile,
      ``PointCounts.unconditional_surface_modularity,
      ``ATG.sheet_mean, ``ATG.sheet_contrast, ``ATG.sheet_totals, ``ATG.sheet_center,
      ``PointCounts.signed_minor, ``PointCounts.signed_survival, ``PointCounts.distinguish, ``PointCounts.signed_reading, ``PointCounts.test_shear,
      ``PointCounts.pointed_model, ``PointCounts.full_population,
      ``PointCounts.covers, ``PointCounts.slot_bijection, ``ATG.integral_shear,
      ``ATG.frame_equality, ``ATG.weight_requires_asymmetry,
      ``PointCounts.variation_exact, ``PointCounts.stamp_uniform,
      ``ATG.site_action, ``ATG.simultaneous_inputs, ``PointCounts.shared_survival,
      ``PointCounts.realize_arrival, ``ATG.full_center, ``ATG.ambient_reading,
      ``ATG.quotient_action, ``ATG.quotient_central, ``ATG.extend_relation,
      ``ATG.section_of_table, ``ATG.frame_readings, ``ATG.finite_inputs,
      ``ATG.tensor_ordering, ``ATG.grouped_action, ``ATG.return_reading,
      ``ATG.tensor_power, ``ATG.endpoint_reading, ``ATG.profileAt_zero,
      ``PointCounts.smooth_places,
      ``PointCounts.intrinsic_readings, ``PointCounts.target,
      ``PointCounts.table_survival, ``PointCounts.all_survival, ``PointCounts.all_tables,
      ``PointCounts.readings_eq,
      ``PointCounts.table_reading, ``PointCounts.Counts.point_identities] do
    let used := deps root
    let hits := used.filter strictForbidden
    unless hits.isEmpty do
      throwError "Unexpected arithmetic dependencies in {root}: {hits}"
    logInfo m!"{root} passed strict audit ({used.length} project declarations)"
  -- Pre-existing refutation / observer lemmas that mention `Betti.analyticSections` directly:
  for root in [
      ``PointCounts.surface_history, ``ATG.stamp_not_analytic,
      ``PointCounts.variation_required, ``PointCounts.reflection,
      ``PointCounts.tableMatch_iff] do
    let used := deps root
    let hits := used.filter forbidden
    unless hits.isEmpty do
      throwError "Unexpected arithmetic dependencies in {root}: {hits}"
    logInfo m!"{root} passed legacy-free audit ({used.length} project declarations)"

end Foundations.NumberTheory.AbelianSurfaces.PointCounts.Audit
