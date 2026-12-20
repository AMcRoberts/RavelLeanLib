import Implementation.Substitutions.SourceNeighborExamples

/-- Explicit invocation only; importing the module does not run the search. -/
def main (args : List String) : IO Unit := do
  -- Usage: STAGE GRAPH_FUEL DRIFT_FUEL followed by integer relation coefficients.
  let stage := (args[0]?.bind String.toNat?).getD 2
  let graphFuel := (args[1]?.bind String.toNat?).getD 400
  let driftFuel := (args[2]?.bind String.toNat?).getD 60
  let rel := (args.drop 3).filterMap String.toInt?
  Implementation.Substitutions.neighborSearchStages
    (if rel.isEmpty then [-1,3] else rel) graphFuel driftFuel stage
