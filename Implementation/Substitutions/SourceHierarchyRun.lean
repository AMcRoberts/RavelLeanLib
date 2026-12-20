import Implementation.Substitutions.SourceHierarchyAssembly

/-- Explicit staged runner over the shared annotated showcase. The full
corpus remains retained data; START/COUNT are execution settings only. -/
def main (args : List String) : IO Unit := do
  let start := (args[0]?.bind String.toNat?).getD 0
  let count := (args[1]?.bind String.toNat?).getD Implementation.Substitutions.parryShowcaseRels.length
  let depth := (args[2]?.bind String.toNat?).getD 1
  let path := args[3]?.getD "deliverables/parry-showcase-hierarchy-assembly.txt"
  let certificateBudget := (args[4]?.bind String.toNat?).getD 24
  Implementation.Substitutions.hierarchyCorpusRun start count depth path certificateBudget
