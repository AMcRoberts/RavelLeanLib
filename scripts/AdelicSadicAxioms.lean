/- Ravel Project, various models -/
import Foundations.Substitutions.AdelicSadic
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut used : Array Name := #[]
  for (name, ci) in env.constants do
    if (`PisotSpec.AdelicSadic).isPrefixOf name then
      if ci.isAxiom then throwError "Unexpected axiom {name}"
      if ci.isTheorem && !name.isInternal then
        checked := checked + 1
        for ax in ← collectAxioms name do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected dependency {ax} in {name}"
          unless used.contains ax do used := used.push ax
  logInfo m!"Audited {checked} theorems. Dependencies {used}"
#print axioms PisotSpec.AdelicSadic.theorem_A
#print axioms PisotSpec.AdelicSadic.SadicGeomContext.unique_itinerary
#print axioms PisotSpec.AdelicSadic.theorem_B
#print axioms PisotSpec.AdelicSadic.ofCommon
#print axioms PisotSpec.AdelicSadic.exact_prime_readback
#print axioms PisotSpec.AdelicSadic.theorem_A_haar
#print axioms PisotSpec.AdelicSadic.SadicGeomContext.uniform_precision
#print axioms PisotSpec.AdelicSadic.SadicGeomContext.shift_pure_discrete
