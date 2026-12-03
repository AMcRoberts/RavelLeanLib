import Lean
import Std.Data.HashMap

/-!
Exact source-position counting for original integral branch equations.
Eliminate offsets once, then count source words by a joint residue distribution.
This counts arithmetic-compatible assignments for a supplied indexed template.
Overlap inequalities, full closure and return ancestry are further constraints;
the output is never labelled a count of actual traps.
-/

namespace PisotSpec.OriginalBranchCountingMachine
open Lean

structure Edge where
  source : Nat
  target : Nat
  plusIndex : Nat
  minusIndex : Nat
  deriving FromJson, Inhabited

structure Input where
  name : String
  matrix : Array (Array Int)
  labels : Array (Nat × Nat)
  edges : Array Edge
  /-- Optional projected (Perron) lattice: the monic Perron factor, low → high, and D·Λ_a in its power basis.
  When present, offsets live in Z^d with the companion step instead of Z^n with M. For irreducible M the two
  coincide (Λ injective); for reducible M only this mode sees the traps that close in Q(β). -/
  pc : Option (Array Int) := none
  lam : Option (Array (Array Int)) := none
  deriving FromJson

structure Constraint where
  coefficients : Array Int
  modulus : Nat
  deriving Inhabited

structure Result where
  sourcePositions : Nat
  offsetVariables : Nat
  indexedEquations : Nat
  congruences : Nat
  equalities : Nat
  compatibleSources : Nat
  peakSignatureStates : Nat
  deriving ToJson, Repr

structure StructuralResult where
  sourcePositions : Nat
  forcedPositions : Nat
  plusCoveredPositions : Nat
  sourceAssignments : Nat
  reason : String
  deriving ToJson, Repr

private def factorial (n : Nat) : Nat := Id.run do
  let mut result := 1
  for k in [1:n+1] do result := result * k
  return result

/-- Exact multinomial count BEFORE imposing any branch-lattice equations.
All indexed edges that refer to one source position impose the same letter.
This distinguishes structural exhaustion from arithmetic exhaustion. -/
def structuralCount (input : Input) : Except String StructuralResult := do
  let n := input.matrix.size
  if n == 0 || input.matrix.any (fun r => r.size != n || r.any (· < 0)) then
    throw "expected a nonnegative square original matrix"
  let lengths := (Array.range n).map fun a =>
    (Array.range n).foldl (fun s b => s + input.matrix[b]![a]!.toNat) 0
  if lengths.any (· == 0) then throw "erasing source image"
  let total := lengths.foldl (· + ·) 0
  let mut starts : Array Nat := #[]
  let mut next := 0
  for size in lengths do
    starts := starts.push next
    next := next + size
  let mut forced : Array (Option Nat) := Array.replicate total none
  let mut plusSeen : Array Bool := Array.replicate total false
  for e in input.edges do
    if e.source ≥ input.labels.size || e.target ≥ input.labels.size then throw "invalid edge endpoint"
    let (a,b) := input.labels[e.source]!
    let (c,d) := input.labels[e.target]!
    if a ≥ n || b ≥ n || c ≥ n || d ≥ n then throw "invalid original label"
    if e.plusIndex ≥ lengths[a]! || e.minusIndex ≥ lengths[b]! then
      return ⟨total, 0, 0, 0, "occurrence_out_of_range"⟩
    plusSeen := plusSeen.set! (starts[a]! + e.plusIndex) true
    for (slot, letter) in #[(starts[a]! + e.plusIndex,c), (starts[b]! + e.minusIndex,d)] do
      if let some prior := forced[slot]! then
        if prior != letter then return ⟨total, 0, 0, 0, "conflicting_source_letters"⟩
      forced := forced.set! slot (some letter)
  let used := (forced.filter Option.isSome).size
  let plusUsed := (plusSeen.filter id).size
  let mut count := 1
  for a in [0:n] do
    let mut remaining := (Array.range n).map fun b => input.matrix[b]![a]!
    for j in [0:lengths[a]!] do
      if let some b := forced[starts[a]! + j]! then
        remaining := remaining.set! b (remaining[b]! - 1)
    if remaining.any (· < 0) then return ⟨total, used, plusUsed, 0, "incidence_exhausted"⟩
    let free := remaining.foldl (fun s x => s + x.toNat) 0
    let denominator := remaining.foldl (fun s x => s * factorial x.toNat) 1
    count := count * (factorial free / denominator)
  return ⟨total, used, plusUsed, count, "structurally_compatible"⟩

/-- RREF with the complete row-operation matrix attached. Full column rank is
required for unique offset elimination; failure is reported, never counted as zero. -/
def eliminate (rows : Array (Array Int)) (variables : Nat) : Except String (Array Constraint) := do
  let m := rows.size
  let mut A := (Array.range m).map fun i =>
    (rows[i]!.map fun (x : Int) => (x : Rat)) ++
      ((Array.range m).map fun j => if i == j then (1 : Rat) else 0)
  let mut rank := 0
  for c in [0:variables] do
    let mut pivot := rank
    while pivot < m && A[pivot]![c]! == 0 do pivot := pivot + 1
    if pivot < m then
      let old := A[rank]!
      A := (A.set! rank A[pivot]!).set! pivot old
      let q := A[rank]![c]!
      let normalized := A[rank]!.map (· / q)
      A := A.set! rank normalized
      for i in [0:m] do
        if i != rank then
          let x := A[i]![c]!
          if x != 0 then
            A := A.set! i ((Array.range (variables + m)).map fun j => A[i]![j]! - x * normalized[j]!)
      rank := rank + 1
  if rank != variables then throw "branch operator is not injective: unique-offset regime unavailable"
  let mut result := #[]
  for i in [0:m] do
    let row := A[i]!.extract variables (variables + m)
    let den := row.foldl (fun a x => Nat.lcm a x.den) 1
    let coeff := row.map fun x => (x * (den : Rat)).num
    let modulus := if i < variables then den else 0
    if modulus != 1 && !(coeff.all (· == 0)) then result := result.push ⟨coeff, modulus⟩
  return result

/-! Forward-propagation elimination for UNIMODULAR steps (integral S⁻¹): follow one outgoing edge per vertex; every
vertex is on a cycle or hangs off one. Cycle: (I − S^r) D = g, solvable iff a small Smith congruence on g holds; trees
propagate by S⁻¹; every other edge is one exact equality. All forms are linear in the edge digits (index e·dim + k), the same
indexing as the dense elimination, which stays as the fallback. -/
private def invRat (A : Array (Array Rat)) : Option (Array (Array Rat)) := Id.run do
  let d := A.size
  let mut M := (Array.range d).map fun i => A[i]! ++ ((Array.range d).map fun j => if i == j then (1 : Rat) else 0)
  for c in [0:d] do
    let mut p := c
    while p < d && M[p]![c]! == 0 do p := p + 1
    if p == d then return none
    let tmp := M[c]!
    M := (M.set! c M[p]!).set! p tmp
    let q := M[c]![c]!
    M := M.set! c (M[c]!.map (· / q))
    for i in [0:d] do
      if i != c then
        let x := M[i]![c]!
        if x != 0 then M := M.set! i ((Array.range (2 * d)).map fun j => M[i]![j]! - x * M[c]![j]!)
  return some (M.map fun r => r.extract d (2 * d))

private def matMulR (A B : Array (Array Rat)) : Array (Array Rat) :=
  let cols : Nat := if B.isEmpty then 0 else B[0]!.size
  A.map fun (row : Array Rat) => (Array.range cols).map fun c =>
    (Array.range row.size).foldl (fun (s : Rat) (k : Nat) => if row[k]! == 0 then s else s + row[k]! * (B[k]!)[c]!) (0 : Rat)

private def addR (A B : Array (Array Rat)) (sign : Rat) : Array (Array Rat) :=
  (Array.range A.size).map fun i => (Array.range A[i]!.size).map fun j => A[i]![j]! + sign * B[i]![j]!

def eliminateFast (step : Array (Array Int)) (dim nv : Nat) (src tgt : Array Nat) :
    Except String (Array Constraint) := do
  let E := src.size
  let W := E * dim
  let S : Array (Array Rat) := step.map fun (r : Array Int) => r.map fun (x : Int) => (x : Rat)
  let some Sinv := invRat S | throw "step not invertible"
  if !(Sinv.all fun r => r.all fun x => x.den == 1) then throw "step not unimodular"
  let mut f : Array Nat := Array.replicate nv E
  for e in [0:E] do
    if f[src[e]!]! == E then f := f.set! src[e]! e
  if f.any (· == E) then throw "vertex without outgoing edge"
  let sel (e : Nat) : Array (Array Rat) :=
    (Array.range dim).map fun i => (Array.range W).map fun c => if c == e * dim + i then (1 : Rat) else 0
  -- cycles of the functional graph v ↦ tgt (f v)
  let mut color : Array Nat := Array.replicate nv 0
  let mut cycles : Array (Array Nat) := #[]
  for s0 in [0:nv] do
    if color[s0]! == 0 then
      let mut path : Array Nat := #[]
      let mut v := s0
      while color[v]! == 0 do
        color := color.set! v 1
        path := path.push v
        v := tgt[f[v]!]!
      if color[v]! == 1 then
        let idx := (path.findIdx? (· == v)).getD 0
        cycles := cycles.push (path.extract idx path.size)
      for u in path do color := color.set! u 2
  let maxR := cycles.foldl (fun m c => max m c.size) 1
  let mut pows : Array (Array (Array Rat)) := #[(Array.range dim).map fun i => (Array.range dim).map fun j => if i == j then (1 : Rat) else 0]
  for _ in [0:maxR] do pows := pows.push (matMulR S pows.back!)
  let mut D : Array (Array (Array Rat)) := Array.replicate nv #[]
  let mut onCycle : Array Bool := Array.replicate nv false
  let mut conds : Array Constraint := #[]
  for cyc in cycles do
    let r := cyc.size
    let mut Mg : Array (Array Rat) := (Array.range dim).map fun _ => Array.replicate W 0
    for k in [0:r] do
      Mg := addR Mg (matMulR pows[r - 1 - k]! (sel f[cyc[k]!]!)) 1
    let A : Array (Array Rat) := addR pows[0]! pows[r]! (-1)
    let some Ainv := invRat A | throw "I - S^r singular"
    let Arows : Array (Array Int) := A.map fun row => row.map fun x => x.num
    let cs ← eliminate Arows dim
    for c in cs do
      let coeff : Array Int := (Array.range W).map fun col =>
        (Array.range dim).foldl (fun t i => t + c.coefficients[i]! * (Mg[i]![col]!).num) 0
      conds := conds.push ⟨coeff, c.modulus⟩
    D := D.set! cyc[0]! (matMulR Ainv Mg)
    for k in [0:r - 1] do
      D := D.set! cyc[k + 1]! (addR (matMulR S D[cyc[k]!]!) (sel f[cyc[k]!]!) 1)
    for z in cyc do onCycle := onCycle.set! z true
  -- trees: children of w are vertices v off the cycles with tgt (f v) = w; BFS outward from the cycles
  let mut kids : Array (Array Nat) := Array.replicate nv #[]
  for v in [0:nv] do
    if !onCycle[v]! then
      let w := tgt[f[v]!]!
      kids := kids.set! w (kids[w]!.push v)
  let mut queue : Array Nat := (Array.range nv).filter fun v => onCycle[v]!
  let mut h := 0
  while h < queue.size do
    let w := queue[h]!
    h := h + 1
    for v in kids[w]! do
      D := D.set! v (matMulR Sinv (addR D[w]! (sel f[v]!) (-1)))
      queue := queue.push v
  if D.any (·.isEmpty) then throw "unreached vertex"
  -- every non-chosen edge: D_target − S D_source − digit = 0, one exact equality per coordinate
  for e in [0:E] do
    if f[src[e]!]! != e then
      let form := addR (addR D[tgt[e]!]! (matMulR S D[src[e]!]!) (-1)) (sel e) (-1)
      for i in [0:dim] do
        let row := form[i]!
        if row.any (· != 0) then
          let den := row.foldl (fun a x => Nat.lcm a x.den) 1
          conds := conds.push ⟨row.map fun x => (x * (den : Rat)).num, 0⟩
  return conds

def count (input : Input) : Except String Result := do
  let n := input.matrix.size
  let nv := input.labels.size
  if n == 0 || nv == 0 || input.matrix.any (fun r => r.size != n || r.any (· < 0)) then
    throw "expected a nonnegative square original matrix and a nonempty template"
  if input.labels.any (fun (a,b) => a ≥ n || b ≥ n) then throw "invalid original label"
  let lengths := (Array.range n).map fun a =>
    (Array.range n).foldl (fun s b => s + input.matrix[b]![a]!.toNat) 0
  if lengths.any (· == 0) then throw "erasing source image"
  for e in input.edges do
    if e.source ≥ nv || e.target ≥ nv then throw "invalid edge endpoint"
    let (a,b) := input.labels[e.source]!
    if e.plusIndex ≥ lengths[a]! || e.minusIndex ≥ lengths[b]! then throw "invalid occurrence index"
  if (Array.range nv).any (fun v => !(input.edges.any (fun e => e.source == v))) then
    throw "every template vertex must have an indexed outgoing edge"
  -- offset lattice: Z^n with M (original), or Z^d with the companion step of P (projected)
  let (dim, step, digitOf) : Nat × Array (Array Int) × (Nat → Array Int) :=
    match input.pc, input.lam with
    | some pc, some lam =>
      let d := pc.size - 1
      let S := (Array.range d).map fun k => (Array.range d).map fun c =>
        if c + 1 < d then (if k == c + 1 then (1 : Int) else 0) else -pc[k]!
      (d, S, fun b => lam[b]!)
    | _, _ => (n, input.matrix, fun b => (Array.range n).map fun k => if k == b then (1 : Int) else 0)
  let variables := nv * dim
  let equations := input.edges.size * dim
  let conditions ← match eliminateFast step dim nv (input.edges.map (·.source)) (input.edges.map (·.target)) with
    | .ok c => pure c
    | .error _ =>
      let rows := (Array.range equations).map fun r =>
        let e := input.edges[r / dim]!
        let coordinate := r % dim
        (Array.range variables).map fun c =>
          (if c / dim == e.target && c % dim == coordinate then (1 : Int) else 0) -
          (if c / dim == e.source then step[coordinate]![c % dim]! else 0)
      eliminate rows variables
  let countSize := n * n
  let target := input.matrix.flatten
  let mut distribution : Std.HashMap (List Int) Nat := {}
  distribution := distribution.insert (List.replicate (countSize + conditions.size) 0) 1
  let mut peak := 1
  let mut positions := 0
  for a in [0:n] do
    for pos in [0:lengths[a]!] do
      positions := positions + 1
      let allowed := (Array.range n).filter fun b => input.edges.all fun e =>
        let (plus,minus) := input.labels[e.source]!
        let (childPlus,childMinus) := input.labels[e.target]!
        (!(plus == a && e.plusIndex == pos) || childPlus == b) &&
        (!(minus == a && e.minusIndex == pos) || childMinus == b)
      let weights := allowed.map fun b => conditions.map fun condition =>
        (Array.range input.edges.size).foldl (fun s ei =>
          let e := input.edges[ei]!
          let (plus,minus) := input.labels[e.source]!
          let sign : Int := (if minus == a && pos < e.minusIndex then 1 else 0) -
            (if plus == a && pos < e.plusIndex then 1 else 0)
          let dv := digitOf b
          s + sign * (Array.range dim).foldl (fun t k => t + condition.coefficients[ei * dim + k]! * dv[k]!) 0) 0
      let mut next : Std.HashMap (List Int) Nat := {}
      for (stateList, multiplicity) in distribution.toList do
        let state := stateList.toArray
        for choice in [0:allowed.size] do
          let b := allowed[choice]!
          let ci := b * n + a
          if state[ci]! < target[ci]! then
            let mut updated := state.set! ci (state[ci]! + 1)
            for r in [0:conditions.size] do
              let value := state[countSize + r]! + weights[choice]![r]!
              let modulus := conditions[r]!.modulus
              updated := updated.set! (countSize + r)
                (if modulus == 0 then value else value % (modulus : Int))
            let key := updated.toList
            next := next.insert key ((next[key]?).getD 0 + multiplicity)
      distribution := next
      peak := max peak distribution.size
  let finalKey := (target ++ Array.replicate conditions.size 0).toList
  return ⟨positions, variables, equations,
    (conditions.filter fun c => c.modulus > 0).size,
    (conditions.filter fun c => c.modulus == 0).size,
    (distribution[finalKey]?).getD 0, peak⟩

/-- Restrict a template to the kept vertices, pruning vertices left without an outgoing kept edge until stable. -/
def restrictTo (input : Input) (keep0 : Array Bool) : Input := Id.run do
  let mut keep := keep0
  let mut changed := true
  while changed do
    changed := false
    for v in [0:keep.size] do
      if keep[v]! && !(input.edges.any fun e => e.source == v && keep[e.target]!) then
        keep := keep.set! v false
        changed := true
  let mut newId : Array Nat := Array.replicate keep.size 0
  let mut labels : Array (Nat × Nat) := #[]
  for v in [0:keep.size] do
    if keep[v]! then
      newId := newId.set! v labels.size
      labels := labels.push input.labels[v]!
  let edges := (input.edges.filter fun e => keep[e.source]! && keep[e.target]!).map fun e =>
    { e with source := newId[e.source]!, target := newId[e.target]! }
  return { input with labels := labels, edges := edges }

/-- Forward ball of radius r around vertex 0. -/
def forwardBall (input : Input) (r : Nat) : Array Bool := Id.run do
  let nv := input.labels.size
  let mut seen : Array Bool := Array.replicate nv false
  seen := seen.set! 0 true
  let mut frontier : Array Nat := #[0]
  for _ in [0:r] do
    let mut next : Array Nat := #[]
    for e in input.edges do
      if frontier.contains e.source && !seen[e.target]! then
        seen := seen.set! e.target true
        next := next.push e.target
    frontier := next
  return seen

/-- A count of ZERO on a sub-template (a closed sub-graph of the core, same indexed edges) proves zero for the whole
template: every constraint of the sub-template is a constraint of the template. Radii grow only while no ball gives zero;
the full template is the exact fallback. -/
def countSmart (input : Input) : Except String Result := do
  if input.edges.size ≤ 48 || input.labels.isEmpty then return ← count input
  for r in [1, 2, 3, 5, 8] do
    let sub := restrictTo input (forwardBall input r)
    if !sub.labels.isEmpty && sub.edges.size < input.edges.size then
      match count sub with
      | .ok res => if res.compatibleSources == 0 then return res
      | .error _ => pure ()
  count input

def runBatch (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: --branch-count FILE.json")
  let parsed := Json.parse (← IO.FS.readFile path) >>= fromJson? (α := Array Input)
  let inputs ← match parsed with | .ok xs => pure xs | .error e => throw (IO.userError e)
  let out ← IO.getStdout
  for input in inputs do
    let fields := [("name", toJson input.name),
      ("scope", toJson "original integral branch compatibility; geometry and realization not asserted")]
    match structuralCount input with
    | .error e => out.putStrLn ((Json.mkObj (fields ++ [("unresolved", toJson e)])).compress)
    | .ok s =>
      let fields := fields ++ [("structural", toJson s)]
      -- `complete` declares the input to be a proposed FULL child-closed core.
      -- It must not be used for selected cycles or partial sub-templates.
      if s.sourceAssignments == 0 ||
          (args.contains "complete" && s.plusCoveredPositions != s.sourcePositions) then
        out.putStrLn ((Json.mkObj (fields ++ [("compatibleSources", toJson (0 : Nat)),
          ("excludedBy", toJson (if s.sourceAssignments == 0 then s.reason else "missing_full_core_occurrence"))])).compress)
      else if args.contains "structure" then
        out.putStrLn ((Json.mkObj fields).compress)
      else
        match countSmart input with
        | .ok r => out.putStrLn ((Json.mkObj (fields ++ [("count", toJson r)])).compress)
        | .error e => out.putStrLn ((Json.mkObj (fields ++ [("unresolved", toJson e)])).compress)

end PisotSpec.OriginalBranchCountingMachine
