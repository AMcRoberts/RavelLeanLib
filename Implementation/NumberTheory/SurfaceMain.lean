/- Ravel Project, various models
References and scope in docs/AbelianSurfaces.md. -/
import Lean.Data.Json
import Foundations.NumberTheory.AbelianSurfaces.Local
open Lean Foundations.NumberTheory.AbelianSurfaces

structure Input where
  bound : Nat
  factors : Array (Nat × Array Int)
  deriving FromJson

def expandInput (r : Input) : Except String Json := do
  let mut t : Std.HashMap Nat Euler := {}
  for (p,v) in r.factors do
    if p < 2 || (List.range (Nat.sqrt p + 1)).any (fun i => i ≥ 2 && p % i == 0) then
      throw s!"nonprime index {p}"
    if t.contains p then throw s!"duplicate prime {p}"
    let [a,b,c,d] := v.toList | throw "expected four signed polynomial coefficients"
    t := t.insert p ⟨a,b,c,d⟩
  return toJson ((List.range r.bound).map fun i => coefficient (fun p => t[p]?) (i+1))

def main : IO Unit := do
  let raw ← (← IO.getStdin).getLine
  let result := do
    let j ← Json.parse raw
    let r ← fromJson? j
    expandInput r
  match result with
  | .ok j => IO.println j.compress
  | .error e => throw (IO.userError e)
