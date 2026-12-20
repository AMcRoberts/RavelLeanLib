import Implementation.Substitutions.SourceNeighborRingAssembly

/-- Explicit shared-showcase sweep; imports never execute this run. A single relation can
be selected with `row` followed by its integer coefficients. -/
def main (args : List String) : IO Unit := do
  let rows := if args[0]? == some "row" then
      [(args.drop 1).filterMap String.toInt?]
    else Implementation.Substitutions.parryShowcaseRels
  let out ← IO.FS.Handle.mk "deliverables/neighbor-ring-sweep.txt" .write
  out.putStrLn s!"rowCount={rows.length}; exact ring/basis coefficients; no Float"
  out.flush
  for rel in rows do
    -- Each relation is run serially. The stdout dump includes every component.
    out.putStrLn s!"started rel={rel}"
    out.flush
    Implementation.Substitutions.neighborRingSweepRow rel 200000 512 200000
    out.putStrLn s!"completed rel={rel}"
    out.flush
