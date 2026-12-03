import Foundations.Substitutions.Dynamics.BlindFieldTrapConstructor

/-! A uniform exact normalization of a positive Q(beta) length ray. Normalize
at every tile anchor, clear denominators primitively, and choose minimum
coefficient height with a deterministic tie-break. No source, factor-support
or NC-specific adjustment is made. Multiplication by the returned field
element transports every prefix/return/overlap coordinate in all completions.
-/
namespace PisotSpec.BlindAnchorNormalization
open Lean

abbrev IVec := Array Int
abbrev QVec := Array Rat
def asRat (x : Int) : Rat := x

def timesBeta (p v : IVec) : IVec :=
  (Array.range v.size).map fun (i : Nat) =>
    (if i == 0 then (0 : Int) else v[i-1]!) - p[i]!*v.back!

structure Normalization where
  lengths : Array IVec
  multiplier : QVec
  anchor : Nat
  height : Nat
  deriving Inhabited

def atAnchor (p : IVec) (lengths : Array IVec) (anchor : Nat) : Option Normalization := do
  let d := p.size-1
  let n := lengths.size
  if d == 0 || anchor ≥ n || lengths.any (·.size != d) then none else do
    let mut columns := #[lengths[anchor]!]
    for _ in [1:d] do columns := columns.push (timesBeta p columns.back!)
    -- Solve multiplication by the anchor against every tile length and 1.
    let mut rows : Array QVec := (Array.range d).map fun i =>
      ((Array.range d).map fun j => asRat columns[j]![i]!) ++
      ((Array.range n).map fun a => asRat lengths[a]![i]!) ++
      #[if i == 0 then 1 else 0]
    for col in [0:d] do
      let pivot ← (Array.range d).find? fun row => row ≥ col && rows[row]![col]! != 0
      let old := rows[col]!
      rows := (rows.set! col rows[pivot]!).set! pivot old
      let divisor := rows[col]![col]!
      let reduced := rows[col]!.map (· / divisor)
      rows := rows.set! col reduced
      for row in [0:d] do
        if row == col then continue
        let coefficient := rows[row]![col]!
        rows := rows.set! row ((Array.zip rows[row]! reduced).map fun (a,b) => a-coefficient*b)
    let quotients : Array QVec := (Array.range n).map fun a =>
      (Array.range d).map fun i => rows[i]![d+a]!
    let denominator : Nat := quotients.foldl (fun (v : Nat) row =>
      row.foldl (fun (v : Nat) x => Nat.lcm v x.den) v) 1
    let integral := quotients.map fun row => row.map fun x => (x*(denominator : Rat)).num
    let inverse : QVec := (Array.range d).map fun i => rows[i]![d+n]!*(denominator : Rat)
    let height := integral.foldl (fun m row => row.foldl (fun m x => max m x.natAbs) m) 0
    return { lengths := integral, multiplier := inverse, anchor, height }

def best (p : IVec) (lengths : Array IVec) : Option Normalization := Id.run do
  let mut result : Option Normalization := none
  for anchor in [0:lengths.size] do
    if let some candidate := atAnchor p lengths anchor then
      let take := match result with
        | none => true
        | some old => candidate.height < old.height ||
          (candidate.height == old.height && (toJson candidate.lengths).compress < (toJson old.lengths).compress)
      if take then result := some candidate
  return result

end PisotSpec.BlindAnchorNormalization
