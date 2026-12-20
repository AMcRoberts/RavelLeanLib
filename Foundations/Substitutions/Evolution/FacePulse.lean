import Foundations.Substitutions.Evolution.FaceOracle

/-! Parallel legal flips inside a fixed refinement. Each run starts
from a chosen ideal. A probe may hold one newly ready cell for one
tick. A tick is a causal layer, distinct from a refinement. -/
namespace Foundations.Substitutions.Evolution.FaceOracle
abbrev FaceKey := List Int × Nat
abbrev Sheet := Std.HashSet FaceKey

structure CellPorts where
  incoming : List FaceKey
  outgoing : List FaceKey
  deriving Inhabited

def ports {n : Nat} (P : Program n) (x : Vec n) : CellPorts :=
  let axes := List.finRange n
  ⟨axes.map (fun j => (coordList x,j.val)),
   axes.map (fun j => (coordList (fun i => x i + P.col j i),j.val))⟩

def ready (S : Sheet) (p : CellPorts) : Bool :=
  p.incoming.all S.contains && !p.outgoing.any S.contains

def flipCell (S : Sheet) (p : CellPorts) : Sheet :=
  p.outgoing.foldl (fun s a => s.insert a) (p.incoming.foldl (fun s a => s.erase a) S)

def initialPorts {n : Nat} (P : Program n) (I : Seed n) (cells : Array CellPorts) : Sheet := Id.run do
  let mut s : Sheet := {}
  for p in cells do
    for (v,i) in p.incoming ++ p.outgoing do
      if let some j := (if h : i < n then some (⟨i,h⟩ : Fin n) else none) then
        if (observe P I (vector n v) j).isSome then s := s.insert (v,i)
  return s

def sweepWithOpenings (cells : Array CellPorts) (initial : Sheet)
    (done : List Nat) (hold : Option Nat) (watch : List (Nat × Nat))
    (outgoing : List (Nat × Nat)) : Except String (Array Nat × List Bool × List Bool) := do
  let mut sheet := initial
  let mut dates := Array.replicate cells.size (cells.size+2)
  for i in done do
    unless i < cells.size && ready sheet cells[i]! do throw "illegal initial pulse cut"
    sheet := flipCell sheet cells[i]!
    dates := dates.set! i 0
  let snapshot ← watch.mapM fun (i,j) => do
    let some site := cells[i]? | throw "invalid watched cell"
    let some port := site.incoming[j]? | throw "invalid watched direction"
    return sheet.contains port
  let ports ← outgoing.mapM fun (i,j) => do
    let some site := cells[i]? | throw "invalid opening cell"
    let some port := site.outgoing[j]? | throw "invalid opening direction"
    return (port, sheet.contains port)
  let mut opened := ports.map fun _ => false
  let mut left := (Array.range cells.size).filter (fun i => dates[i]! != 0)
  let mut probe := hold
  for t in [1:cells.size+2] do
    if left.isEmpty then break
    let mut batch := #[]
    let mut rest := #[]
    for i in left do
      if ready sheet cells[i]! then
        if probe == some i then
          probe := none
          rest := rest.push i
        else batch := batch.push i
      else rest := rest.push i
    for i in batch do
      unless ready sheet cells[i]! do throw "parallel pulse conflict"
      sheet := flipCell sheet cells[i]!
      dates := dates.set! i t
    if t == 1 then
      opened := ports.map fun (port,seen) => !seen && sheet.contains port
    left := rest
  unless left.isEmpty && probe.isNone do throw "incomplete pulse sweep or unreachable probe"
  return (dates,snapshot,opened)

def sweepWatched (cells : Array CellPorts) (initial : Sheet)
    (done : List Nat) (hold : Option Nat) (watch : List (Nat × Nat)) : Except String (Array Nat × List Bool) := do
  let (dates, snapshot, _) ← sweepWithOpenings cells initial done hold watch []
  return (dates,snapshot)

def sweep (cells : Array CellPorts) (initial : Sheet)
    (done : List Nat) (hold : Option Nat) : Except String (Array Nat) := do
  return (← sweepWatched cells initial done hold []).1

end Foundations.Substitutions.Evolution.FaceOracle
