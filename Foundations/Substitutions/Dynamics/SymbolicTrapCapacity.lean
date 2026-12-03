import Std.Data.HashMap
import Lean

/-!
Exact family counting for a finite guarded overlap carrier.

A variable chooses one WHOLE source image. Guards on all occurrences use that
same choice, so histories cannot choose a different image at each visit. All
indexed edges, including coincidence exits and exits from the supplied carrier,
are inputs. Reduced multi-valued decision diagrams share source constraints.

This kernel does not produce the geometric carrier or claim its completeness.
Its result counts assignments supporting a closed NC set in that carrier that
meets a supplied seed. Guards must be supplied by exact source construction.
-/

namespace Implementation.Substitutions.SymbolicTrapCapacity

open Lean

abbrev Clause := Array (Nat × Nat)
abbrev Guard := Array Clause

structure Edge where
  source : Nat
  target : Option Nat
  plusIndex : Nat
  minusIndex : Nat
  guard : Guard
  deriving Inhabited, FromJson

structure Family where
  name : String := ""
  domains : Array Nat
  coincidence : Array Bool
  seeds : Array (Nat × Guard)
  edges : Array Edge
  admissible : Guard := #[#[]]

instance : FromJson Family where
  fromJson? j := do
    let name ← match j.getObjVal? "name" with
      | .error _ => pure ""
      | .ok x => fromJson? x
    let admissible ← match j.getObjVal? "admissible" with
      | .error _ => pure #[#[]]
      | .ok x => fromJson? x
    return {
      name := name
      domains := ← j.getObjValAs? (Array Nat) "domains"
      coincidence := ← j.getObjValAs? (Array Bool) "coincidence"
      seeds := ← j.getObjValAs? (Array (Nat × Guard)) "seeds"
      edges := ← j.getObjValAs? (Array Edge) "edges"
      admissible := admissible }

structure Node where
  axis : Nat
  children : Array Nat
  deriving Inhabited

structure Manager where
  domains : Array Nat
  nodes : Array Node := #[⟨0, #[]⟩, ⟨0, #[]⟩]
  unique : Std.HashMap (Nat × List Nat) Nat := {}
  binary : Std.HashMap (Bool × Nat × Nat) Nat := {}
  negated : Std.HashMap Nat Nat := {}
  counts : Std.HashMap (Nat × Nat) Nat := {}

abbrev Build := StateM Manager

def mkNode (v : Nat) (cs : Array Nat) : Build Nat := do
  if cs.isEmpty then return 0
  if cs.all (· == cs[0]!) then return cs[0]!
  let key := (v, cs.toList)
  if let some i := (← get).unique[key]? then return i
  let i := (← get).nodes.size
  modify fun m => {m with nodes := m.nodes.push ⟨v, cs⟩, unique := m.unique.insert key i}
  return i

def level (m : Manager) (i : Nat) : Nat :=
  if i < 2 then m.domains.size else m.nodes[i]!.axis

def branch (m : Manager) (i v a : Nat) : Nat :=
  if i ≥ 2 && m.nodes[i]!.axis == v then m.nodes[i]!.children[a]! else i

/-- `true` selects conjunction, `false` disjunction. -/
partial def combine (isAnd : Bool) (left right : Nat) : Build Nat := do
  let l := min left right
  let r := max left right
  if l == r then return l
  if isAnd then
    if l == 0 then return 0
    if l == 1 then return r
  else
    if l == 0 then return r
    if l == 1 then return 1
  let key := (isAnd, l, r)
  if let some i := (← get).binary[key]? then return i
  let m ← get
  let v := min (level m l) (level m r)
  let mut cs := #[]
  for a in [0:m.domains[v]!] do
    cs := cs.push (← combine isAnd (branch m l v a) (branch m r v a))
  let i ← mkNode v cs
  modify fun m => {m with binary := m.binary.insert key i}
  return i

partial def complement (i : Nat) : Build Nat := do
  if i < 2 then return 1 - i
  if let some j := (← get).negated[i]? then return j
  let node := (← get).nodes[i]!
  let mut cs := #[]
  for c in node.children do cs := cs.push (← complement c)
  let j ← mkNode node.axis cs
  modify fun m => {m with negated := m.negated.insert i j}
  return j

def literal (v a : Nat) : Build Nat := do
  let d := (← get).domains[v]!
  mkNode v ((Array.range d).map fun k => if k == a then 1 else 0)

def guardDiagram (g : Guard) : Build Nat := do
  let mut result := 0
  for clause in g do
    let mut term := 1
    for (v, a) in clause do term ← combine true term (← literal v a)
    result ← combine false result term
  return result

def skipped (ds : Array Nat) (start stop : Nat) : Nat := Id.run do
  let mut prod := 1
  for v in [start:stop] do prod := prod * ds[v]!
  return prod

partial def modelCount (i start : Nat) : Build Nat := do
  if i == 0 then return 0
  let m ← get
  if i == 1 then return skipped m.domains start m.domains.size
  if let some c := m.counts[(i, start)]? then return c
  let node := m.nodes[i]!
  let mut total := 0
  for child in node.children do total := total + (← modelCount child (node.axis + 1))
  let c := skipped m.domains start node.axis * total
  modify fun m => {m with counts := m.counts.insert (i, start) c}
  return c

structure Result where
  assignments : Nat
  admitted : Nat
  trapped : Nat
  diagramNodes : Nat
  rounds : Nat
  deriving Repr, ToJson

def validGuard (ds : Array Nat) (g : Guard) : Bool :=
  g.all fun cl => cl.all fun (v, a) => v < ds.size && a < ds[v]!

def validate (f : Family) : Except String Unit := do
  if f.domains.any (· == 0) then throw "image-choice domains must be nonempty"
  if !validGuard f.domains f.admissible then throw "invalid admissibility guard"
  for (v, g) in f.seeds do
    if v ≥ f.coincidence.size || !validGuard f.domains g then throw "invalid seed"
  for e in f.edges do
    if e.source ≥ f.coincidence.size then throw "invalid edge source"
    if let some t := e.target then
      if t ≥ f.coincidence.size then throw "invalid edge target"
    if !validGuard f.domains e.guard then throw "invalid edge guard"

def countCore (f : Family) : Build Result := do
  let admitted ← guardDiagram f.admissible
  let guards ← f.edges.mapM fun e => guardDiagram e.guard
  let mut good := f.coincidence.map fun b => if b then 1 else 0
  let mut rounds := 0
  -- At most |V| steps: a path to coincidence or outside can be made simple.
  for _ in [0:f.coincidence.size] do
    let mut next := good
    for i in [0:f.edges.size] do
      let e := f.edges[i]!
      let target := match e.target with | none => 1 | some v => good[v]!
      let follows ← combine true guards[i]! target
      let combined ← combine false next[e.source]! follows
      next := next.set! e.source combined
    rounds := rounds + 1
    if next == good then break
    good := next
  let mut trapped := 0
  for (v, guard) in f.seeds do
    let hit ← combine true (← guardDiagram guard) (← complement good[v]!)
    trapped ← combine false trapped hit
  trapped ← combine true admitted trapped
  let a ← modelCount admitted 0
  let t ← modelCount trapped 0
  return ⟨skipped f.domains 0 f.domains.size, a, t, (← get).nodes.size, rounds⟩

/-- Uniform batch count; no complete source-assignment enumeration. -/
def count (f : Family) : Except String Result := do
  validate f
  return ((countCore f).run {domains := f.domains}).1

/-- The spectral machine consumes a batch of guarded source-image families. -/
def runBatch (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: --capacity-graphs FILE.json")
  let txt ← IO.FS.readFile path
  let parsed := Json.parse txt >>= fromJson? (α := Array Family)
  let families ← match parsed with
    | .error e => throw (IO.userError e)
    | .ok fs => pure fs
  let out ← IO.getStdout
  for f in families do
    match count f with
    | .error e => throw (IO.userError s!"{f.name}: {e}")
    | .ok result => out.putStrLn <| (Json.mkObj [
        ("family", toJson f.name), ("scope", toJson "supplied finite guarded carrier"),
        ("counts", toJson result)]).compress

end Implementation.Substitutions.SymbolicTrapCapacity
