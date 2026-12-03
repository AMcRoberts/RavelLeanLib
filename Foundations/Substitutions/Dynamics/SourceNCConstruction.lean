import Foundations.Substitutions.Dynamics.SymbolicTrapCapacity

/-!
# Reverse construction of NC source choices

First recover minimal partial SOURCE assignments forcing a path to coincidence
or out of the supplied carrier. Then block these path obligations, retaining
consistent shared source choices. This exposes the NC construction moves before
counting their completions. Variables choose whole images exactly as in the
existing symbolic carrier; a variable cannot change between visits or branches.

Path depth and obligation number below are INTERNAL to a fixed source family.
Neither is an alphabet/image-size construction level. Comparing those levels
requires the family correspondence and its changed guards to be retained.
-/

namespace PisotSpec.SourceNCConstruction

open Lean Implementation.Substitutions.SymbolicTrapCapacity

def clauseSubset (a b : Clause) : Bool := a.all b.contains

def mergeClause (a b : Clause) : Option Clause := Id.run do
  let mut out := a
  for (v,c) in b do
    match out.find? (fun x => x.1 == v) with
    | some (_,old) => if old != c then return none
    | none => out := out.push (v,c)
  return some (out.qsort fun a b => a.1 < b.1)

def insertMinimal (family : Guard) (clause : Clause) : Guard :=
  if family.any (fun c => clauseSubset c clause) then family
  else (family.filter fun c => !clauseSubset clause c).push clause

def normalize (g : Guard) : Guard := g.foldl (fun out c =>
  match mergeClause #[] c with | none => out | some c => insertMinimal out c) #[]

def conjunction (a b : Guard) : Guard := Id.run do
  let mut out := #[]
  for x in a do
    for y in b do
      if let some z := mergeClause x y then out := insertMinimal out z
  return out

structure Escape where
  clause : Clause
  edges : Array Nat
  terminal : String
  deriving Inhabited, ToJson

def insertEscape (known : Array Escape) (candidate : Escape) : Array Escape :=
  if known.any (fun c => clauseSubset c.clause candidate.clause) then known
  else (known.filter fun c => !clauseSubset candidate.clause c.clause).push candidate

/-- Minimal sufficient source assignments for escape. The edge-index path is
retained. Carrier exits are explicitly distinguished from coincidences. -/
def escapePatterns (f : Family) : Array (Array Escape) × Array Nat := Id.run do
  let mut known := f.coincidence.map fun b =>
    if b then #[{clause := #[], edges := #[], terminal := "coincidence" : Escape}] else #[]
  let mut depthCounts := #[known.foldl (fun s es => s + es.size) 0]
  for _ in [0:f.coincidence.size] do
    let mut next := known
    for ei in [0:f.edges.size] do
      let e := f.edges[ei]!
      let tails : Array Escape := match e.target with
        | some v => known[v]!
        | none => #[{clause := #[], edges := #[], terminal := "carrier_exit"}]
      for head in normalize e.guard do
        for tail in tails do
          if let some clause := mergeClause head tail.clause then
            let candidate : Escape := ⟨clause, #[ei] ++ tail.edges, tail.terminal⟩
            next := next.modify e.source (fun es => insertEscape es candidate)
    let unchanged := (Array.range known.size).all fun v =>
      known[v]!.size == next[v]!.size &&
        known[v]!.all (fun c => next[v]!.any (fun d => c.clause == d.clause))
    known := next
    depthCounts := depthCounts.push (known.foldl (fun s es => s + es.size) 0)
    if unchanged then break
  return (known, depthCounts)

structure BlockingRung where
  obligation : Nat
  beforePatterns : Nat
  afterPatterns : Nat
  conflictingChoices : Nat
  deriving ToJson

/-- Blocking one escape clause requires choosing a different value for at least
one of its variables. This is the exact source-choice move set, not a choice of
an independent policy at each overlap. -/
def blockEscapes (domains : Array Nat) (initial : Guard) (escapes : Array Escape) :
    Guard × Array BlockingRung := Id.run do
  let mut patterns := normalize initial
  let mut rungs := #[]
  for ei in [0:escapes.size] do
    let clause := escapes[ei]!.clause
    let mut alternatives : Guard := #[]
    for (v,c) in clause do
      for other in [0:domains[v]!] do
        if other != c then alternatives := alternatives.push #[(v,other)]
    let before := patterns.size
    let mut next : Guard := #[]
    let mut conflicts := 0
    for prior in patterns do
      for alternative in alternatives do
        match mergeClause prior alternative with
        | none => conflicts := conflicts + 1
        | some c => next := insertMinimal next c
    patterns := next
    rungs := rungs.push ⟨ei,before,patterns.size,conflicts⟩
    if patterns.isEmpty then break
  return (patterns, rungs)

structure SeedResult where
  node : Nat
  escapeObligations : Array Escape
  ncPatterns : Guard
  blockingRungs : Array BlockingRung
  deriving ToJson

structure Analysis where
  name : String
  sourceChoiceDomains : Array Nat
  internalPathDepthCounts : Array Nat
  seeds : Array SeedResult
  deriving ToJson

def analyze (f : Family) : Except String Analysis := do
  validate f
  let (escapes, depthCounts) := escapePatterns f
  let seeds := f.seeds.map fun (v,g) =>
    let initial := conjunction (normalize f.admissible) (normalize g)
    let (patterns,rungs) := blockEscapes f.domains initial escapes[v]!
    {node := v, escapeObligations := escapes[v]!, ncPatterns := patterns,
      blockingRungs := rungs : SeedResult}
  return ⟨f.name,f.domains,depthCounts,seeds⟩

def runBatch (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: source-nc-construction FILE.json")
  let parsed := Json.parse (← IO.FS.readFile path) >>= fromJson? (α := Array Family)
  let families ← match parsed with | .ok fs => pure fs | .error e => throw (IO.userError e)
  let out ← IO.getStdout
  for f in families do
    match analyze f with
    | .error e => throw (IO.userError s!"{f.name}: {e}")
    | .ok result => out.putStrLn (toJson result).compress

end PisotSpec.SourceNCConstruction
