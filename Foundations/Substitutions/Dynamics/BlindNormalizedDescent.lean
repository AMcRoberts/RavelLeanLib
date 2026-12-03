import Foundations.Substitutions.Dynamics.BlindOutcomeLedger

/-!
Normalized descent through role identifications. Each next role joins an old
label or introduces the next fresh label. Every label partition occurs once.
The first already-false obligation prunes a whole subtree; its exact number of
completions at every alphabet size is retained beside its rejection witness.

No complete matrix pool or known NC class is used to define this descent.
Positive leaves are structural source witnesses. Affine geometry and actual
return admission remain separate witness obligations.
-/

namespace PisotSpec.BlindNormalizedDescent
open Lean BlindDescriptionSupports BlindOutcomeLedger

deriving instance Inhabited for Constraint

structure Obligation where
  stage : String
  location : Array Nat
  constraint : Constraint
  deriving Inhabited, ToJson

/-- `none` means not yet decided by this prefix. A false result cannot be
repaired by assigning any of the remaining roles. -/
def partialEval (labels : Array Nat) : Constraint → Option Bool
  | .truth => some true
  | .equal a b =>
      if a == b then some true
      else if a < labels.size && b < labels.size then some (labels[a]! == labels[b]!)
      else none
  | .neg p => (partialEval labels p).map (!·)
  | .both p q =>
      match partialEval labels p, partialEval labels q with
      | some false, _ | _, some false => some false
      | some true, some true => some true
      | _, _ => none

def obligations (d : Description) : Except String (Array Obligation) := do
  let _ ← d.constraint
  let mut out : Array Obligation := #[]
  -- Indexed target labels are unconditional equalities and are imposed first.
  for v in [0:d.states.size] do
    let s := d.states[v]!
    let a := d.images[s.plusImage]!
    let b := d.images[s.minusImage]!
    for e in orderedEdges s do
      let t := d.states[e.target]!
      out := out.push ⟨"child_plus",#[v,e.plusIndex,e.minusIndex,e.target],
        .equal a.children[e.plusIndex]! d.images[t.plusImage]!.parent⟩
      out := out.push ⟨"child_minus",#[v,e.plusIndex,e.minusIndex,e.target],
        .equal b.children[e.minusIndex]! d.images[t.minusImage]!.parent⟩
  for i in [0:d.images.size] do
    for j in [i+1:d.images.size] do
      let a := d.images[i]!
      let b := d.images[j]!
      out := out.push ⟨"shared_source_word",#[i,j],
        sharedImage a.parent b.parent a.children b.children⟩
  for v in [0:d.states.size] do
    let s := d.states[v]!
    if s.zeroDisplacement then
      out := out.push ⟨"aligned_NC",#[v],
        ncLabels d.images[s.plusImage]!.parent d.images[s.minusImage]!.parent true⟩
  -- A complete source cannot invent a new child label without its own image.
  -- This also prevents free unused roles from masquerading as alphabet growth.
  for r in [0:d.roles] do
    let differentFromEveryParent := d.images.foldl
      (fun p im => .both p (.neg (.equal r im.parent))) Constraint.truth
    out := out.push ⟨"source_coverage",#[r],.neg differentFromEveryParent⟩
  return out

/-- Exact number of normalized completions with n total labels, given b
existing labels and k unassigned roles. -/
def completions : Nat → Nat → Nat → Nat
  | 0, b, n => if b == n then 1 else 0
  | k+1, b, n => b * completions k b n + completions k (b+1) n

structure Rejection where
  obligation : Nat
  deadPrefixes : Nat := 0
  excludedByAlphabet : Array Nat
  prefixes : Array (Array Nat) := #[]
  deriving Inhabited, ToJson

structure SourceWitness where
  roleAssignment : Array Nat
  alphabetSize : Nat
  minimalImageBound : Nat
  sourceKey : String
  matrixKey : String
  status : String := "source_consistent; geometry_return_and_closed_NC_witnesses_pending"
  deriving ToJson

structure Work where
  rejected : Array Rejection
  accepted : Array (Array Nat) := #[]
  visitedPrefixes : Nat := 0

def descend (roles : Nat) (obs : Array Obligation) :
    Nat → Array Nat → Nat → Work → Work
  | remaining, trail, used, work => Id.run do
    let mut work := { work with visitedPrefixes := work.visitedPrefixes+1 }
    let firstFalse := (Array.range obs.size).find? fun i =>
      partialEval trail obs[i]!.constraint == some false
    if let some i := firstFalse then
      let updated := work.rejected.modify i fun r => { r with
        deadPrefixes := r.deadPrefixes+1
        excludedByAlphabet := (Array.range (roles+1)).map fun n =>
          r.excludedByAlphabet[n]! + completions remaining used n
        prefixes := r.prefixes.push trail }
      return { work with rejected := updated }
    match remaining with
    | 0 => return { work with accepted := work.accepted.push trail }
    | k+1 =>
      for a in [0:used+1] do
        work := descend roles obs k (trail.push a) (max used (a+1)) work
      return work

structure Report where
  name : String
  canonicalDescription : String
  roles : Nat
  obligations : Array Obligation
  visitedPrefixes : Nat
  structuralSupportCounts : Array Nat
  rawPartitionCounts : Array Nat
  excludedByAlphabet : Array Nat
  partitionBalance : Bool
  rejections : Array Rejection
  sourceWitnesses : Array SourceWitness
  inputFile : Option String := none
  inputRecord : Option Nat := none
  scope : String := "normalized_role_descent; NC_realization_not_inferred_from_structural_survival"
  deriving ToJson

def analyze (d : Description) : Except String Report := do
  let key ← canonicalDescription d
  let obs ← obligations d
  let init : Work := { rejected := (Array.range obs.size).map fun i =>
    ⟨i,0,Array.replicate (d.roles+1) 0,#[]⟩ }
  let work := descend d.roles obs d.roles #[] 0 init
  let mut witnesses : Array SourceWitness := #[]
  let mut counts := Array.replicate (d.roles+1) 0
  for labels in work.accepted do
    let source ← reconstructSource d labels
    let n := source.size
    counts := counts.modify n (·+1)
    witnesses := witnesses.push {
      roleAssignment := labels
      alphabetSize := n
      minimalImageBound := source.foldl (fun l w => max l w.size) 0
      sourceKey := "source:v1:" ++ canonicalSource source
      matrixKey := "matrix:v1:" ++ canonicalMatrix (incidence source) }
  let excluded := (Array.range (d.roles+1)).map fun n =>
    work.rejected.foldl (fun c r => c+r.excludedByAlphabet[n]!) 0
  let raw := (Array.range (d.roles+1)).map (stirling d.roles)
  let balance := (Array.range (d.roles+1)).all fun n => counts[n]!+excluded[n]! == raw[n]!
  unless balance do throw "internal error: normalized descent lost partition mass"
  return {
    name := d.name
    canonicalDescription := key
    roles := d.roles
    obligations := obs
    visitedPrefixes := work.visitedPrefixes
    structuralSupportCounts := counts
    rawPartitionCounts := raw
    excludedByAlphabet := excluded
    partitionBalance := balance
    rejections := work.rejected.filter (·.deadPrefixes > 0)
    sourceWitnesses := witnesses }

/-- Positive structural leaves enter the same provenance ledger, with their
exact minimal source budget and the full normalized assignment path. -/
def discoveryWitnesses (path : String) (record : Nat) (d : Description) (r : Report) :
    Array Discovery :=
  r.sourceWitnesses.map fun w => {
    origin := {
      run := "normalized-descent"
      input := path
      record := record
      alphabetSize := w.alphabetSize
      imageBound := w.minimalImageBound
      construction := "structural_source_witness"
      parents := #["description:v1:" ++ r.canonicalDescription]
      path := (Array.range w.roleAssignment.size).map fun i => s!"role {i} -> label {w.roleAssignment[i]!}" }
    description := d
    roleAssignment := some w.roleAssignment }

def runBatch (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: --blind-descent DESCRIPTIONS.json")
  let contents ← IO.FS.readFile path
  let parsed : Except String (Array Description) :=
    if args.contains "--jsonl" then
      ((contents.splitOn "\n").filter (fun s => !s.trimAscii.isEmpty)).toArray.mapM
        (fun s => Json.parse s >>= fromJson? (α := Description))
    else Json.parse contents >>= fromJson? (α := Array Description)
  let ds ← match parsed with | .ok ds => pure ds | .error e => throw (IO.userError e)
  let out ← IO.getStdout
  let mut discoveries : Array Discovery := #[]
  for i in [0:ds.size] do
    let d := ds[i]!
    match analyze d with
    | .ok r =>
      if args.contains "--ledger" || args.contains "--emit-discoveries" then
        discoveries := discoveries ++ discoveryWitnesses path i d r
      else out.putStrLn (toJson { r with inputFile := some path, inputRecord := some i }).compress
    | .error e => throw (IO.userError s!"{d.name}: {e}")
  if args.contains "--ledger" then
    match BlindOutcomeLedger.build discoveries with
    | .ok r => out.putStrLn (toJson r).compress
    | .error e => throw (IO.userError e)
  else if args.contains "--emit-discoveries" then
    out.putStrLn (toJson discoveries).compress

end PisotSpec.BlindNormalizedDescent
