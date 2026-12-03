import Foundations.Substitutions.Dynamics.BlindDescriptionSupports
import Std.Data.HashMap

/-!
One row per canonical outcome, retaining every discovery and its provenance.
Description keys preserve the complete indexed graph and role-sharing pattern.
Source keys preserve word order. Matrix keys forget word order, but conjugate
rows and columns together. Hash maps compare full canonical strings, so hash
collisions cannot identify different outcomes.

This is structural accounting. It does not upgrade a blind description or a
source reconstructed from its role assignment to an actual return-admissible
NC trap.
-/

namespace PisotSpec.BlindOutcomeLedger
open Lean BlindDescriptionSupports

deriving instance Inhabited for Description

def permutations : Nat → List Nat → List (Array Nat)
  | 0, _ => [#[]]
  | k+1, xs => xs.flatMap fun a =>
      (permutations k (xs.erase a)).map fun p => #[a] ++ p

def renameSource (p : Array Nat) (words : Array (Array Nat)) : Array (Array Nat) :=
  (Array.range words.size).foldl (fun out a =>
    out.set! p[a]! (words[a]!.map fun b => p[b]!))
    (Array.replicate words.size #[])

def canonicalSource (words : Array (Array Nat)) : String := Id.run do
  let mut best : Option String := none
  for p in permutations words.size (List.range words.size) do
    let s := (toJson (renameSource p words)).compress
    if best.isNone || s < best.getD "" then best := some s
  return best.getD "[]"

/-- Row a, column b is the number of occurrences of a in image b. -/
def incidence (words : Array (Array Nat)) : Array (Array Nat) :=
  (Array.range words.size).map fun a =>
    words.map fun w => (w.filter (· == a)).size

def renameMatrix (p : Array Nat) (m : Array (Array Nat)) : Array (Array Nat) :=
  (Array.range m.size).foldl (fun out a =>
    (Array.range m.size).foldl (fun out b =>
      out.modify p[a]! (·.set! p[b]! m[a]![b]!)) out)
    (Array.replicate m.size (Array.replicate m.size 0))

def canonicalMatrix (m : Array (Array Nat)) : String := Id.run do
  let mut best : Option String := none
  for p in permutations m.size (List.range m.size) do
    let s := (toJson (renameMatrix p m)).compress
    if best.isNone || s < best.getD "" then best := some s
  return best.getD "[]"

def orderedEdges (s : StateDeclaration) : Array IndexedEdge :=
  s.children.qsort fun a b =>
    a.plusIndex < b.plusIndex ||
      (a.plusIndex == b.plusIndex && a.minusIndex < b.minusIndex)

def reachableOrder (d : Description) (root : Nat) : Array Nat := Id.run do
  let mut order := #[root]
  let mut seen := (Array.replicate d.states.size false).set! root true
  for i in [0:d.states.size] do
    if i < order.size then
      for e in orderedEdges d.states[order[i]!]! do
        if !seen[e.target]! then
          seen := seen.set! e.target true
          order := order.push e.target
  return order

/-- State names and role names are erased, while their identifications and all
indexed edges are preserved. Image-declaration IDs are representation details. -/
def encodeDescription (d : Description) (order : Array Nat) : String := Id.run do
  let mut inverse := Array.replicate order.size 0
  for i in [0:order.size] do inverse := inverse.set! order[i]! i
  let mut roles : Array Nat := #[]
  let mut rows : Array Json := #[]
  for v in order do
    let s := d.states[v]!
    let a := d.images[s.plusImage]!
    let b := d.images[s.minusImage]!
    let raw := #[a.parent,b.parent] ++ a.children ++ b.children
    let mut named : Array Nat := #[]
    for r in raw do
      let id := (roles.toList.idxOf? r).getD roles.size
      if id == roles.size then roles := roles.push r
      named := named.push id
    let edges := (orderedEdges s).map fun e =>
      #[e.plusIndex,e.minusIndex,inverse[e.target]!]
    rows := rows.push (Json.arr #[toJson a.children.size,toJson b.children.size,
      toJson named,toJson s.zeroDisplacement,toJson edges])
  return (Json.arr #[toJson d.roles,Json.arr rows]).compress

def canonicalDescription (d : Description) : Except String String := do
  let _ ← d.constraint
  -- Unused declarations can impose hidden constraints. They must not silently
  -- disappear from a supposedly complete behavior key.
  for i in [0:d.images.size] do
    unless d.states.any (fun s => s.plusImage == i || s.minusImage == i) do
      throw "unreferenced image declaration in closed description"
  let mut orders : Array (Array Nat) := #[]
  for root in [0:d.states.size] do
    let order := reachableOrder d root
    if order.size == d.states.size then orders := orders.push order
  -- A descendant closure is reachable from its seed. For general disconnected
  -- descriptions use the exhaustive graph-isomorphism fallback.
  if orders.isEmpty then
    orders := (permutations d.states.size (List.range d.states.size)).toArray
  let mut best : Option String := none
  for order in orders do
    let s := encodeDescription d order
    if best.isNone || s < best.getD "" then best := some s
  return best.getD "[]"

def reconstructSource (d : Description) (labels : Array Nat) :
    Except String (Array (Array Nat)) := do
  let p ← d.constraint
  unless labels.size == d.roles do throw "role assignment has wrong length"
  unless p.eval labels do throw "role assignment violates description constraints"
  let names := labels.toList.eraseDups
  let label (r : Nat) := (names.idxOf? labels[r]!).getD names.length
  let mut words : Array (Option (Array Nat)) := Array.replicate names.length none
  for im in d.images do
    let a := label im.parent
    let w := im.children.map label
    match words[a]! with
    | none => words := words.set! a (some w)
    | some old => unless old == w do throw "identified parents have different images"
  if words.any Option.isNone then throw "a source label has no image declaration"
  return words.map (·.getD #[])

structure Origin where
  run : String
  input : String
  record : Nat
  alphabetSize : Nat
  imageBound : Nat
  construction : String := ""
  parents : Array String := #[]
  path : Array String := #[]
  occurrences : Nat := 1
  deriving Inhabited, FromJson, ToJson

structure Discovery where
  origin : Origin
  description : Description
  roleAssignment : Option (Array Nat) := none
  deriving Inhabited, FromJson, ToJson

structure Incoming where
  inputIndex : Nat
  occurrences : Nat
  fromOutcome : Option String := none
  deriving Inhabited, FromJson, ToJson

structure Outcome where
  key : String
  kind : String
  canonical : String
  discoveryCount : Nat := 0
  incoming : Array Incoming := #[]
  parentOutcomeKeys : Array String := #[]
  evidence : String := "structural_candidate; affine_geometry_and_actual_returns_pending"
  deriving Inhabited, FromJson, ToJson

structure Ledger where
  rows : Array Outcome := #[]
  index : Std.HashMap String Nat := {}

def Ledger.record (l : Ledger) (kind canonical : String) (i : Incoming) : Ledger := Id.run do
  let key := kind ++ ":v1:" ++ canonical
  if let some slot := l.index[key]? then
    let updated := l.rows.modify slot fun r => { r with
      discoveryCount := r.discoveryCount+i.occurrences
      incoming := r.incoming.push i }
    return { l with rows := updated }
  let row : Outcome := {
    key := key
    kind := kind
    canonical := canonical
    discoveryCount := i.occurrences
    incoming := #[i] }
  return { rows := l.rows.push row, index := l.index.insert key l.rows.size }

structure LevelSummary where
  kind : String
  alphabetSize : Nat
  imageBound : Nat
  distinctOutcomes : Nat
  discoveryCount : Nat
  firstObservedHere : Nat
  observedAtSmallerAlphabet : Nat
  deriving Inhabited, FromJson, ToJson

def summaries (ds : Array Discovery) (rows : Array Outcome) : Array LevelSummary := Id.run do
  let mut out : Array LevelSummary := #[]
  let levels := ((ds.map fun d => (d.origin.alphabetSize,d.origin.imageBound)).toList.eraseDups).toArray
  let kinds := ((rows.map (·.kind)).toList.eraseDups).toArray
  for kind in kinds do
    for (n,l) in levels do
      let mut distinct := 0
      let mut total := 0
      let mut old := 0
      for r in rows do
        if r.kind != kind then continue
        let here := r.incoming.filter fun i =>
          ds[i.inputIndex]!.origin.alphabetSize == n && ds[i.inputIndex]!.origin.imageBound == l
        if here.isEmpty then continue
        distinct := distinct+1
        total := here.foldl (fun c i => c+i.occurrences) total
        if r.incoming.any (fun i => ds[i.inputIndex]!.origin.imageBound == l &&
            ds[i.inputIndex]!.origin.alphabetSize < n) then old := old+1
      if distinct > 0 then out := out.push ⟨kind,n,l,distinct,total,distinct-old,old⟩
  return out.qsort fun a b =>
    a.kind < b.kind || (a.kind == b.kind &&
      (a.imageBound < b.imageBound ||
        (a.imageBound == b.imageBound && a.alphabetSize < b.alphabetSize)))

structure Report where
  discoveries : Array Discovery
  outcomes : Array Outcome
  levels : Array LevelSummary
  scope : String := "observed_discovery_ledger; first_observed_is_not_a_proved_family_birth"
  deriving FromJson, ToJson

def build (ds : Array Discovery) : Except String Report := do
  let mut ledger : Ledger := {}
  for i in [0:ds.size] do
    let d := ds[i]!
    if d.origin.occurrences == 0 then throw s!"input {i}: zero discovery weight"
    let canon ← canonicalDescription d.description
    let key := "description:v1:" ++ canon
    ledger := ledger.record "description" canon ⟨i,d.origin.occurrences,none⟩
    if let some labels := d.roleAssignment then
      let words ← reconstructSource d.description labels
      unless words.size == d.origin.alphabetSize do
        throw s!"input {i}: reconstructed alphabet does not match origin level"
      unless words.all (fun w => 0 < w.size && w.size ≤ d.origin.imageBound) do
        throw s!"input {i}: source image outside recorded level"
      let source := canonicalSource words
      let sourceKey := "source:v1:" ++ source
      ledger := ledger.record "source" source ⟨i,d.origin.occurrences,some key⟩
      ledger := ledger.record "matrix" (canonicalMatrix (incidence words))
        ⟨i,d.origin.occurrences,some sourceKey⟩
  let rows := (ledger.rows.map fun r => { r with parentOutcomeKeys :=
    ((r.incoming.toList.filterMap (·.fromOutcome)).eraseDups.toArray).qsort (· < ·) }).qsort
      (fun a b => a.key < b.key)
  return { discoveries := ds, outcomes := rows, levels := summaries ds rows }

def runBatch (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: --blind-ledger DISCOVERIES.json")
  let parsed := Json.parse (← IO.FS.readFile path) >>= fromJson? (α := Array Discovery)
  let result := parsed >>= build
  match result with
  | .error e => throw (IO.userError e)
  | .ok r =>
    let out ← IO.getStdout
    if args.contains "--tsv" then
      out.putStrLn "kind\tcanonical_outcome\tdiscovery_count\tdistinct_parent_outcomes\twhere"
      for row in r.outcomes do
        let locations := row.incoming.map fun i => Json.mkObj [
          ("inputIndex",toJson i.inputIndex), ("fromOutcome",toJson i.fromOutcome),
          ("origin",toJson r.discoveries[i.inputIndex]!.origin)]
        out.putStrLn s!"{row.kind}\t{row.canonical}\t{row.discoveryCount}\t{row.parentOutcomeKeys.size}\t{(toJson locations).compress}"
    else out.putStrLn (toJson r).compress

end PisotSpec.BlindOutcomeLedger
