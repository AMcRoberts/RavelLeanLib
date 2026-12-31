/- Ravel Project, various models -/
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLnModularity
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut used : Array Name := #[]
  let prefixes : List Name :=
    [ `Foundations.NumberTheory.AbelianSurfaces.LocalHecke
    , `Foundations.NumberTheory.AbelianSurfaces.PointCounts
    ]
  for (name, ci) in env.constants do
    if prefixes.any (·.isPrefixOf name) then
      if ci.isAxiom then
        throwError "Unexpected axiom {name}"
      if ci.isTheorem && !name.isInternal then
        checked := checked + 1
        for ax in ← collectAxioms name do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected dependency {ax} in {name}"
          unless used.contains ax do
            used := used.push ax
  logInfo m!"Audited {checked} theorems. Dependencies {used}"

#print axioms Foundations.NumberTheory.AbelianSurfaces.LocalHecke.iwasawaGL
#print axioms Foundations.NumberTheory.AbelianSurfaces.LocalHecke.phiGL_hecke_eigen
#print axioms Foundations.NumberTheory.AbelianSurfaces.LocalHecke.exists_satake_params_gl
#print axioms Foundations.NumberTheory.AbelianSurfaces.LocalHecke.glHecke_eigen
#print axioms Foundations.NumberTheory.AbelianSurfaces.LocalHecke.exists_glHecke_eigen_of_poly
#print axioms Foundations.NumberTheory.AbelianSurfaces.PointCounts.unconditional_surface_modularity
#print axioms Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.unconditional_gln_langlands
#print axioms Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.gln_isobaric_sum
#print axioms Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.gln_rankin_selberg
#print axioms Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.gln_contragredient
#print axioms Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.gln_exterior_power
#print axioms Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLn.unconditional_surface_gl4_lift
