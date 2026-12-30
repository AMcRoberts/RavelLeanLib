import Lean.Data.Json
import Std.Data.HashMap
import Foundations.Substitutions.Evolution.FaceOracle
import Foundations.Substitutions.Evolution.FacePulse
import Foundations.Substitutions.Evolution.FaceTrace
import Foundations.Substitutions.Evolution.FaceTate

/-! **Pure Lean Exact Linear & Finite-Survival Oracle Backend**
Replaces legacy PARI/GP (`places.c`, `places.gp`, `scalar.gp`) and Perron root-isolation
with exact arbitrary-precision `ℤ`/`ℚ` linear algebra, Hermite/Smith normal forms, causal
`FacePulse` DAG aggregation, discrete `FiniteSurvival` contact splitting, and `FaceTate` /
`WilsonEquivalence` modular thread realization. -/
namespace Implementation.Substitutions.LinearOracle

open Lean
open Foundations.Substitutions.Evolution.FaceOracle
open Foundations.Substitutions.Evolution.FaceTate

section RationalArithmetic

/-- Exact reduced rational `num / den` (`den > 0`). -/
structure Q where
  num : Int
  den : Nat := 1
  deriving BEq, Repr, Inhabited

namespace Q

def mkNorm (n : Int) (d : Int) : Q :=
  if d == 0 then ⟨0, 1⟩
  else
    let (n', d') := if d < 0 then (-n, (-d).toNat) else (n, d.toNat)
    let g := Nat.gcd n'.natAbs d'
    if g ≤ 1 then ⟨n', d'⟩ else ⟨n' / (g : Int), d' / g⟩

def ofInt (n : Int) : Q := ⟨n, 1⟩

def add (a b : Q) : Q :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) ((a.den : Int) * (b.den : Int))

def sub (a b : Q) : Q :=
  mkNorm (a.num * (b.den : Int) - b.num * (a.den : Int)) ((a.den : Int) * (b.den : Int))

def mul (a b : Q) : Q :=
  mkNorm (a.num * b.num) ((a.den : Int) * (b.den : Int))

def div (a b : Q) : Q :=
  mkNorm (a.num * (b.den : Int)) ((a.den : Int) * b.num)

def neg (a : Q) : Q := ⟨-a.num, a.den⟩

def toPairJson (a : Q) : Json := Json.arr #[toJson a.num, toJson (a.den : Int)]

instance : Add Q := ⟨Q.add⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨Q.div⟩
instance : Neg Q := ⟨Q.neg⟩

end Q

def ceilDiv (a b : Int) : Int :=
  if b ≤ 0 then 0
  else
    let r := a.emod b
    let q := a.ediv b
    if r == 0 then q else q + 1

end RationalArithmetic

section IntegerMatrices

abbrev IVec := Array Int
abbrev IMat := Array (Array Int)
abbrev QMat := Array (Array Q)

def iVecZero (n : Nat) : IVec := Array.replicate n 0

def iMatZero (r c : Nat) : IMat := Array.replicate r (Array.replicate c 0)

def iMatId (n : Nat) : IMat :=
  Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j => if i == j then 1 else 0

def iVecAdd (a b : IVec) : IVec :=
  Array.ofFn (n := a.size) fun i => a[i]! + b[i]!

def iVecSub (a b : IVec) : IVec :=
  Array.ofFn (n := a.size) fun i => a[i]! - b[i]!

def iVecDot (a b : IVec) : Int := Id.run do
  let mut s : Int := 0
  for i in [:a.size] do
    s := s + a[i]! * b[i]!
  return s

def iVecSum (a : IVec) : Int := a.foldl (· + ·) 0

def iMatAdd (A B : IMat) : IMat :=
  Array.ofFn (n := A.size) fun i =>
    Array.ofFn (n := A[i]!.size) fun j => A[i]![j]! + B[i]![j]!

def iMatSub (A B : IMat) : IMat :=
  Array.ofFn (n := A.size) fun i =>
    Array.ofFn (n := A[i]!.size) fun j => A[i]![j]! - B[i]![j]!

def iMatMul (A B : IMat) : IMat :=
  let r := A.size
  let k := if r == 0 then 0 else A[0]!.size
  let c := if B.size == 0 then 0 else B[0]!.size
  Array.ofFn (n := r) fun i =>
    Array.ofFn (n := c) fun j => Id.run do
      let mut s : Int := 0
      for t in [:k] do
        s := s + A[i]![t]! * B[t]![j]!
      return s

def iMatMulVec (A : IMat) (v : IVec) : IVec :=
  Array.ofFn (n := A.size) fun i => iVecDot A[i]! v

def iMatCol (A : IMat) (j : Nat) : IVec :=
  Array.ofFn (n := A.size) fun i => A[i]![j]!

def iMatTranspose (A : IMat) : IMat :=
  if A.isEmpty then #[]
  else
    let r := A.size
    let c := A[0]!.size
    Array.ofFn (n := c) fun j => Array.ofFn (n := r) fun i => A[i]![j]!

def iMatConcatCols (A B : IMat) : IMat :=
  if A.isEmpty then B
  else if B.isEmpty then A
  else Array.ofFn (n := A.size) fun i => A[i]! ++ B[i]!

def qMatMul (A B : QMat) : QMat :=
  let r := A.size
  let k := if r == 0 then 0 else A[0]!.size
  let c := if B.size == 0 then 0 else B[0]!.size
  Array.ofFn (n := r) fun i =>
    Array.ofFn (n := c) fun j => Id.run do
      let mut s := Q.ofInt 0
      for t in [:k] do
        s := s + A[i]![t]! * B[t]![j]!
      return s

def qMatMulVec (A : QMat) (v : IVec) : Array Q :=
  Array.ofFn (n := A.size) fun i => Id.run do
    let mut s := Q.ofInt 0
    for j in [:v.size] do
      s := s + A[i]![j]! * Q.ofInt v[j]!
    return s

/-- Exact determinant, integer adjugate (`det * M⁻¹`), and rational inverse via Gauss-Jordan. -/
def detAdjInv (M : IMat) : Except String (Int × IMat × QMat) := do
  let n := M.size
  if n == 0 then return (1, #[], #[])
  for row in M do
    if row.size != n then throw "expected square matrix"
  let mut aug : Array (Array Q) := Array.ofFn (n := n) fun i =>
    Array.ofFn (n := 2 * n) fun j =>
      if j < n then Q.ofInt M[i]![j]! else if j - n == i then Q.ofInt 1 else Q.ofInt 0
  let mut det := Q.ofInt 1
  for col in [:n] do
    let mut piv? : Option Nat := none
    for r in [col:n] do
      if aug[r]![col]!.num != 0 then
        piv? := some r
        break
    let some piv := piv? | throw "singular matrix"
    if piv != col then
      let tmp := aug[col]!
      aug := aug.set! col aug[piv]!
      aug := aug.set! piv tmp
      det := -det
    let pVal := aug[col]![col]!
    det := det * pVal
    let pRow := aug[col]!.map (· / pVal)
    aug := aug.set! col pRow
    for r in [:n] do
      if r != col then
        let factor := aug[r]![col]!
        if factor.num != 0 then
          let newRow := Array.ofFn (n := 2 * n) fun c =>
            aug[r]![c]! - factor * pRow[c]!
          aug := aug.set! r newRow
  unless det.den == 1 do throw "internal non-integral determinant"
  let inv : QMat := aug.map (fun row => row.extract n (2 * n))
  let adj : IMat := inv.map (fun row => row.map (fun q => (det * q).num))
  return (det.num, adj, inv)

/-- Row-major vectorization of `X ↦ X * G`, matching `sright(G)`. -/
def rightMulOp (G : IMat) : IMat :=
  let h := G.size
  let hh := h * h
  Array.ofFn (n := hh) fun i =>
    Array.ofFn (n := hh) fun j =>
      if i / h == j / h then G[j % h]![i % h]! else 0

end IntegerMatrices

section PrimesAndNormalForms

def isPrimeNat (p : Nat) : Bool :=
  if p < 2 then false
  else Id.run do
    let mut d := 2
    while d * d ≤ p do
      if p % d == 0 then return false
      d := if d == 2 then 3 else d + 2
    return true

/-- Prime factorization of positive `m`, returning `(p, e, p^e)` triples in ascending `p` order. -/
def factorNat (m : Nat) : Array (Nat × Nat × Nat) := Id.run do
  if m ≤ 1 then return #[]
  let mut rem := m
  let mut out : Array (Nat × Nat × Nat) := #[]
  let mut p := 2
  while p * p ≤ rem do
    if rem % p == 0 then
      let mut e := 0
      let mut pe := 1
      while rem % p == 0 do
        rem := rem / p
        e := e + 1
        pe := pe * p
      out := out.push (p, e, pe)
    p := if p == 2 then 3 else p + 2
  if rem > 1 then
    out := out.push (rem, 1, rem)
  return out

def padicVal (n p : Nat) : Nat := Id.run do
  if n == 0 || p < 2 then return 0
  let mut rem := n
  let mut e := 0
  while rem % p == 0 do
    rem := rem / p
    e := e + 1
  return e

def natPow (b e : Nat) : Nat := b ^ e

def intMod (a : Int) (m : Nat) : Int :=
  if m == 0 then a else a.emod (Int.ofNat m)

def invMod (a : Int) (m : Nat) : Except String Int := do
  if m ≤ 1 then return 0
  let mI := Int.ofNat m
  let mut oldR := a.emod mI
  let mut r := mI
  let mut oldS : Int := 1
  let mut s : Int := 0
  while r != 0 do
    let q := oldR.ediv r
    let nextR := oldR - q * r
    let nextS := oldS - q * s
    oldR := r; r := nextR
    oldS := s; s := nextS
  unless oldR == 1 do throw "element is not invertible modulo prime power"
  return oldS.emod mI

/-- Canonical column Hermite Normal Form of a column-generated sublattice in `ℤ^d`. -/
def colHnf (H : IMat) : IMat := Id.run do
  let d := H.size
  if d == 0 then return #[]
  let c := H[0]!.size
  if c == 0 then return #[]
  let mut A := H
  let mut pivCol := 0
  for row in [:d] do
    if pivCol ≥ c then break
    let mut progress := true
    while progress do
      let mut bestCol? : Option Nat := none
      let mut bestAbs : Nat := 0
      for j in [pivCol:c] do
        let v := A[row]![j]!.natAbs
        if v > 0 && (bestCol?.isNone || v < bestAbs) then
          bestCol? := some j
          bestAbs := v
      match bestCol? with
      | none =>
        progress := false
      | some j =>
        if j != pivCol then
          for i in [:d] do
            let tmp := A[i]![pivCol]!
            A := A.set! i ((A[i]!.set! pivCol A[i]![j]!).set! j tmp)
        if A[row]![pivCol]! < 0 then
          for i in [:d] do
            A := A.set! i (A[i]!.set! pivCol (-A[i]![pivCol]!))
        let piv := A[row]![pivCol]!
        let mut anyRem := false
        for k in [(pivCol + 1):c] do
          let ak := A[row]![k]!
          if ak != 0 then
            let q := ak.ediv piv
            if q != 0 then
              for i in [:d] do
                A := A.set! i (A[i]!.set! k (A[i]![k]! - q * A[i]![pivCol]!))
            if A[row]![k]! != 0 then
              anyRem := true
        if !anyRem then
          progress := false
    if A[row]![pivCol]! > 0 then
      let piv := A[row]![pivCol]!
      for k in [:pivCol] do
        let ak := A[row]![k]!
        let q := ak.ediv piv
        if q != 0 then
          for i in [:d] do
            A := A.set! i (A[i]!.set! k (A[i]![k]! - q * A[i]![pivCol]!))
      pivCol := pivCol + 1
  if pivCol == 0 then return #[]
  return Array.ofFn (n := d) fun i => A[i]!.extract 0 pivCol

/-- Nonzero invariant factors `[s_1, ..., s_r]` (`s_1 ∣ ... ∣ s_r`) via integer Smith Normal Form. -/
def smithFactors (H : IMat) : Array Int := Id.run do
  let m := H.size
  if m == 0 then return #[]
  let k := H[0]!.size
  if k == 0 then return #[]
  let mut A := H
  let mut r := 0
  let mut c := 0
  let mut diag : Array Int := #[]
  let swapRows (M : IMat) (i₁ i₂ : Nat) : IMat :=
    if i₁ == i₂ then M else
    let tmp := M[i₁]!
    (M.set! i₁ M[i₂]!).set! i₂ tmp
  let swapCols (M : IMat) (j₁ j₂ : Nat) : IMat := Id.run do
    if j₁ == j₂ then return M
    let mut M' := M
    for i in [:M.size] do
      let tmp := M'[i]![j₁]!
      M' := M'.set! i ((M'[i]!.set! j₁ M'[i]![j₂]!).set! j₂ tmp)
    return M'
  while r < m && c < k do
    let mut best? : Option (Nat × Nat × Nat) := none
    for i in [r:m] do
      for j in [c:k] do
        let v := A[i]![j]!.natAbs
        if v > 0 then
          match best? with
          | none => best? := some (v, i, j)
          | some (bv, _, _) => if v < bv then best? := some (v, i, j)
    let some (_, pi, pj) := best? | break
    A := swapRows A r pi
    A := swapCols A c pj
    if A[r]![c]! < 0 then
      A := A.set! r (A[r]!.map (-·))
    let mut doneStep := false
    while !doneStep do
      let mut minFound? : Option (Nat × Bool × Nat) := none
      let piv := A[r]![c]!
      for i in [(r + 1):m] do
        let val := A[i]![c]!
        if val != 0 then
          let q := val.ediv piv
          if q != 0 then
            let rowR := A[r]!
            let rowI := A[i]!
            A := A.set! i (Array.ofFn (n := k) fun j => rowI[j]! - q * rowR[j]!)
          let rem := A[i]![c]!.natAbs
          if rem > 0 then
            match minFound? with
            | none => minFound? := some (rem, true, i)
            | some (bv, _, _) => if rem < bv then minFound? := some (rem, true, i)
      if let some (_, true, idx) := minFound? then
        A := swapRows A r idx
        if A[r]![c]! < 0 then A := A.set! r (A[r]!.map (-·))
        continue
      for j in [(c + 1):k] do
        let val := A[r]![j]!
        if val != 0 then
          let q := val.ediv piv
          if q != 0 then
            for i in [:m] do
              A := A.set! i (A[i]!.set! j (A[i]![j]! - q * A[i]![c]!))
          let rem := A[r]![j]!.natAbs
          if rem > 0 then
            match minFound? with
            | none => minFound? := some (rem, false, j)
            | some (bv, _, _) => if rem < bv then minFound? := some (rem, false, j)
      if let some (_, false, idx) := minFound? then
        A := swapCols A c idx
        if A[r]![c]! < 0 then A := A.set! r (A[r]!.map (-·))
        continue
      let piv2 := A[r]![c]!
      let mut badCell? : Option (Nat × Nat) := none
      for i in [(r + 1):m] do
        if badCell?.isNone then
          for j in [(c + 1):k] do
            if A[i]![j]!.emod piv2 != 0 then
              badCell? := some (i, j)
              break
      match badCell? with
      | some (bi, _) =>
        let rowR := A[r]!
        let rowB := A[bi]!
        A := A.set! r (Array.ofFn (n := k) fun j => rowR[j]! + rowB[j]!)
      | none =>
        doneStep := true
    diag := diag.push A[r]![c]!
    r := r + 1
    c := c + 1
  return diag

def imageExponents (factors : Array Int) (ps : Array Nat) (depth : Nat) :
    Array (Nat × Array Nat) :=
  ps.map fun p =>
    let exps := Array.ofFn (n := depth) fun idx => Id.run do
      let l := idx.val + 1
      let mut s := 0
      for f in factors do
        let v := padicVal f.natAbs p
        if l > v then s := s + (l - v)
      return s
    (p, exps)

end PrimesAndNormalForms

section LinearComponents

structure ContactSpec where
  left : Nat
  right : Nat
  offset : List Int
  deriving FromJson, ToJson

/-- Pure linear scalar/Wilson request (zero PARI/Perron fields). -/
structure LinearRequest where
  primes : List Nat := []
  precision : Nat := 1
  axis : Nat := 0
  weights : List Int := []
  continuation : List Nat := []
  pairs : List (List Nat) := []
  offsets : List (List Int) := []
  targets : List Nat := []
  via : List Nat := []
  sheets : List Nat := [0]
  dag : Bool := true
  generators : List (List (List Int)) := []
  scale : Int := 1
  contacts : List ContactSpec := []
  deriving FromJson, ToJson

def buildGenerators (n : Nat) (custom : List (List (List Int))) (scale : Int) :
    Except String (Array IMat) := do
  if !custom.isEmpty then
    unless custom.length == n do throw "one transport per axis required"
    let arr := custom.toArray.map (fun m => m.toArray.map (·.toArray))
    let h := arr[0]!.size
    if h == 0 then throw "empty transport"
    for g in arr do
      unless g.size == h && g.all (fun r => r.size == h) do
        throw "expected square unimodular transport"
      let (d, _, _) ← detAdjInv g
      unless d == 1 || d == -1 do throw "expected square unimodular transport"
    return arr
  let v : IMat :=
    if n == 4 then #[#[1,0,1,0], #[0,0,1,0], #[0,1,0,0], #[0,0,0,1]]
    else iMatId n
  let J : IMat :=
    if n == 4 then #[#[0,0,1,0], #[0,0,0,1], #[-1,0,0,0], #[0,-1,0,0]]
    else Array.ofFn (n := n) fun i => Array.ofFn (n := n) fun j =>
      (if j.val == i.val + 1 then (1 : Int) else 0) - (if i.val == j.val + 1 then (1 : Int) else 0)
  return Array.ofFn (n := n) fun idx =>
    let vi := iMatCol v idx.val
    let jvi := iMatMulVec J vi
    Array.ofFn (n := n) fun a =>
      Array.ofFn (n := n) fun b =>
        (if a == b then 1 else 0) + scale * vi[a.val]! * jvi[b.val]!

def ruleMatrix (n : Nat) (words : Array (Array Nat)) : IMat :=
  Array.ofFn (n := n) fun a =>
    Array.ofFn (n := n) fun b => Id.run do
      let mut cnt : Int := 0
      for x in words[b.val]! do
        if x == a.val then cnt := cnt + 1
      return cnt

structure LevelInfo where
  det : Int
  adjugate : IMat
  places : Array (Nat × Nat × Nat)
  invQ : QMat
  deriving Inhabited

def buildLevel (M : IMat) (errMsg : String) : Except String LevelInfo := do
  let (d, adj, inv) ← match detAdjInv M with
    | .ok res => pure res
    | .error _ => throw errMsg
  return ⟨d, adj, factorNat d.natAbs, inv⟩

def buildLevels (mats : Array IMat) (actions : Array Nat) (cont : Array Nat) :
    Except String (Array LevelInfo × Array QMat) := do
  let n := mats[0]!.size
  let mut P := iMatId n
  let mut invs : Array QMat := #[P.map (·.map Q.ofInt)]
  let mut levels : Array LevelInfo := #[]
  for a in actions do
    P := iMatMul P mats[a]!
    let lvl ← buildLevel P "singular action"
    invs := invs.push lvl.invQ
    levels := levels.push lvl
  for a in cont do
    P := iMatMul P mats[a]!
    let lvl ← buildLevel P "singular continuation"
    levels := levels.push lvl
  return (levels, invs)

def evalWordProd (w : Array Nat) (words : Array IMat) : IMat := Id.run do
  let h := words[0]!.size
  let mut u := iMatId h
  for idx in w do
    u := iMatMul u words[idx]!
  return u

def buildOccurrences (rules : Array (Array (Array Nat))) (actions : Array Nat)
    (kinds : Array (Array Nat)) (paths : Array (Array Nat)) (G : Array IMat)
    (traces : Array (Array IVec)) (invs : Array QMat) : Except String (Array Json) := do
  if kinds.isEmpty then return #[]
  let n := G.size
  let h := G[0]!.size
  let d := actions.size
  let mut words := G
  let mut prods : Array IMat := Array.replicate kinds.size (iMatId h)
  let mut table : Array (Array Json) := Array.replicate kinds.size #[]
  for t in [:d] do
    let s := rules[actions[t]!]!
    for i in [:kinds.size] do
      let k := kinds[i]![t + 1]!
      let p := paths[i]![d - 1 - t]!
      let w := s[k]!
      unless w[p]! == kinds[i]![t]! do throw "occurrence letter mismatch"
      let g := evalWordProd (w.extract 0 p) words
      let prodNew := iMatMul g prods[i]!
      prods := prods.set! i prodNew
      let tr := traces[i]!
      let diff := iVecSub tr[t + 1]! tr[t]!
      let priorQ := qMatMulVec invs[t]! diff
      let prior := priorQ.map (·.num)
      let expected : IVec := Array.ofFn (n := n) fun ax => Id.run do
        let mut c : Int := 0
        for b in [:p] do
          if w[b]! == ax.val then c := c + 1
        return c
      unless prior == expected do throw "occurrence prefix mismatch"
      let left := iVecSub tr[t + 1]! tr[0]!
      let mut right := left
      let k0 := kinds[i]![0]!
      right := right.set! k0 (right[k0]! + 1)
      let row := Json.mkObj [
        ("index", toJson p),
        ("prefix", toJson prior),
        ("left", toJson left),
        ("right", toJson right),
        ("before", toJson prodNew),
        ("after", toJson (iMatMul prodNew G[k0]!))
      ]
      table := table.set! i (table[i]!.push row)
    if t + 1 < actions.size then
      words := Array.ofFn (n := n) fun j => evalWordProd s[j.val]! words
  return table.map Json.arr

def buildPairs (pairs : Array (Nat × Nat)) (kinds : Array (Array Nat))
    (traces : Array (Array IVec)) (invs : Array QMat) (mats : Array IMat)
    (actions : Array Nat) (occ : Array Json) : Except String (Array Json) := do
  let stride := invs.size
  let n := mats[0]!.size
  let mut out : Array Json := #[]
  for (a, b) in pairs do
    let typed : Bool := Nat.max a b < kinds.size
    let trA := traces[a]!
    let trB := traces[b]!
    let mut rows : Array Json := #[]
    let mut firstEq : Int := -1
    let mut firstDist : Int := -1
    let mut start : Array Q := #[]
    let mut R := iMatId n
    let mut u : Array Q := Array.replicate n (Q.ofInt 0)
    let mut prev : Array Q := #[]
    for stepRev in [:stride] do
      let t := stride - 1 - stepRev
      let delta := iVecSub trA[t]! trB[t]!
      let now := qMatMulVec invs[t]! delta
      let step : Array Q :=
        if stepRev == 0 then
          Array.replicate n (Q.ofInt 0)
        else
          let M := mats[actions[t]!]!
          let mPrev := Array.ofFn (n := n) fun i => Id.run do
            let mut s := Q.ofInt 0
            for j in [:n] do
              s := s + Q.ofInt M[i]![j]! * prev[j]!
            return s
          Array.ofFn (n := n) fun i => now[i]! - mPrev[i]!
      if stepRev == 0 then
        start := now
      else
        let M := mats[actions[t]!]!
        R := iMatMul M R
        let uShift := Array.ofFn (n := n) fun i => Id.run do
          let mut s := Q.ofInt 0
          for j in [:n] do
            s := s + Q.ofInt M[i]![j]! * u[j]!
          return s + step[i]!
        u := uShift
      let isZero := delta.all (· == 0)
      let sameKind := !typed || (kinds[a]![t]! == kinds[b]![t]!)
      let equal := isZero && sameKind
      if equal && firstEq < 0 then firstEq := Int.ofNat stepRev
      if !equal && firstDist < 0 then firstDist := Int.ofNat stepRev
      let mut relPref : Json := Json.arr #[]
      if typed && t > 0 then
        let gArr := (occ[a]!.getArr?.toOption.getD #[])[t - 1]!.getObjVal? "before"
        let hArr := (occ[b]!.getArr?.toOption.getD #[])[t - 1]!.getObjVal? "before"
        if let (.ok gv, .ok hv) := (gArr, hArr) then
          if let (.ok gm, .ok hm) := (fromJson? (α := IMat) gv, fromJson? (α := IMat) hv) then
            let (_, _, gInv) ← detAdjInv gm
            let hmQ := hm.map (·.map Q.ofInt)
            let prod := qMatMul gInv hmQ
            relPref := Json.arr (prod.map fun r => Json.arr (r.map Q.toPairJson))
      rows := rows.push (Json.mkObj [
        ("frame", toJson t),
        ("difference", toJson delta),
        ("moving", Json.arr (now.map Q.toPairJson)),
        ("correction", Json.arr (step.map Q.toPairJson)),
        ("accumulated", Json.arr (u.map Q.toPairJson)),
        ("equal", toJson (if equal then (1 : Nat) else 0)),
        ("relativePrefix", relPref)
      ])
      prev := now
    out := out.push (Json.mkObj [
      ("pair", toJson #[a, b]),
      ("hasKinds", toJson typed),
      ("firstEqual", toJson firstEq),
      ("firstDistinct", toJson firstDist),
      ("states", Json.arr rows)
    ])
  return out

structure NodeState where
  best : IVec
  arcs : Array (Nat × Nat)
  ways : Nat
  tot : IMat
  wt : IVec
  quad : IMat
  first : IMat
  alt? : Option IMat
  content : Nat
  hnf : IMat
  deriving Inhabited

structure TargetRes where
  cell : Nat
  count : Nat
  roots : Array (Nat × Nat × IVec)
  via : Array Nat
  tot : IMat
  wt : IVec
  quad : IMat
  first : IMat
  alt? : Option IMat
  rel : IMat
  diamonds : Array (Array Nat)
  best : IVec
  content : Nat
  firstDistinctPower : Array (Nat × Int)
  diffBasis : Array IVec
  smith : Array Int
  imageExponents : Array (Nat × Array Nat)
  rootProducts : Array IMat
  deriving Inhabited

def matGcd (M : IMat) : Nat := Id.run do
  let mut g : Nat := 0
  for row in M do
    for x in row do
      g := Nat.gcd g x.natAbs
  return g

def runHistory (C : Array IVec) (parents : Array (Array (Option Nat)))
    (ticks : Array Nat) (targets via : Array Nat) (full : Bool)
    (G : Array IMat) (B : IMat) (weights : IVec) (placeset : Array Nat) (depth : Nat) :
    Except String (Array (Nat × IVec × Array (Nat × Nat) × Nat) × Array TargetRes) := do
  let n := G.size
  let h := G[0]!.size
  let N := C.size
  let unit := iMatId h
  let mut order := Array.ofFn (n := N) fun i => i.val
  order := order.qsort (fun a b => ticks[a]! < ticks[b]!)
  let mut needed := Array.replicate N false
  for t in targets do
    needed := needed.set! t true
  for iiRev in [:N] do
    let idx := order[N - 1 - iiRev]!
    if needed[idx]! && ticks[idx]! != 0 then
      for j in [:n] do
        if let some p := parents[idx]![j]! then
          if ticks[p]! != 0 then
            if ticks[p]! ≥ ticks[idx]! then throw "noncausal pulse edge"
            needed := needed.set! p true
  let rightOps := G.map rightMulOp
  let zeroVec := iVecZero n
  let zeroState : NodeState :=
    ⟨zeroVec, #[], 0, iMatZero h h, zeroVec, iMatZero n n, unit, none, 0, #[]⟩
  let mut states := Array.replicate N zeroState
  for idx in order do
    if !needed[idx]! || ticks[idx]! == 0 then continue
    let mut best := zeroVec
    let mut bestScore : Int := 0
    let mut haveCand := false
    let mut arcs : Array (Nat × Nat) := #[]
    for j in [:n] do
      if let some p := parents[idx]![j]! then
        if ticks[p]! == 0 then continue
        let cand := iVecAdd states[p]!.best (iMatCol B j)
        let sc := iVecDot weights cand
        if !haveCand || sc > bestScore then
          haveCand := true
          best := cand
          bestScore := sc
          arcs := #[(p, j)]
        else if sc == bestScore then
          arcs := arcs.push (p, j)
    if arcs.isEmpty then
      states := states.set! idx ⟨zeroVec, #[], 1, unit, zeroVec, iMatZero n n, unit, none, 0, #[]⟩
    else
      let mut ways : Nat := 0
      let mut tot := iMatZero h h
      let mut wt := zeroVec
      let mut quad := iMatZero n n
      let mut first := unit
      let mut alt? : Option IMat := none
      let mut content : Nat := 0
      let mut hnf : IMat := #[]
      for k in [:arcs.size] do
        let (p, axis) := arcs[k]!
        let sv := states[p]!
        ways := ways + sv.ways
        tot := iMatAdd tot (iMatMul sv.tot G[axis]!)
        wt := (iVecAdd wt sv.wt).set! axis (wt[axis]! + sv.wt[axis]! + Int.ofNat sv.ways)
        let colAxis := iVecZero n
        let quadAdded := iMatAdd quad sv.quad
        let quadCol := Array.ofFn (n := n) fun r =>
          quadAdded[r]!.set! axis (quadAdded[r]![axis]! + sv.wt[r]!)
        quad := quadCol
        let _ := colAxis
        let rMat := iMatMul sv.first G[axis]!
        if k == 0 then first := rMat
        if rMat != first then
          let diff := iMatSub rMat first
          content := Nat.gcd content (matGcd diff)
          let diffCol : IMat := Array.ofFn (n := h * h) fun idx =>
            #[diff[idx / h]![idx % h]!]
          hnf := colHnf (iMatConcatCols hnf diffCol)
          if alt?.isNone then alt? := some rMat
        content := Nat.gcd content sv.content
        if !sv.hnf.isEmpty then
          hnf := colHnf (iMatConcatCols hnf (iMatMul rightOps[axis]! sv.hnf))
        if alt?.isNone then
          if let some a := sv.alt? then
            alt? := some (iMatMul a G[axis]!)
      states := states.set! idx ⟨best, arcs, ways, tot, wt, quad, first, alt?, content, hnf⟩
  let mut answers : Array TargetRes := #[]
  for idx in targets do
    if ticks[idx]! == 0 then
      answers := answers.push ⟨idx, 0, #[], Array.replicate via.size 0, #[], #[], #[], #[], none, #[], #[], #[], 0, #[], #[], #[], #[], #[]⟩
      continue
    let mut refs := Array.replicate N 0
    refs := refs.set! idx 1
    let mut roots : Array (Nat × Nat × IVec) := #[]
    let mut squares : Array (Array Nat) := #[]
    let mut suffix := Array.replicate N (iMatZero h h)
    suffix := suffix.set! idx unit
    let mut rootMats : Array IMat := #[]
    for iiRev in [:N] do
      let p := order[N - 1 - iiRev]!
      if refs[p]! == 0 then continue
      let sv := states[p]!
      if sv.arcs.isEmpty then
        roots := roots.push (p, refs[p]!, iVecSub C[idx]! C[p]!)
        rootMats := rootMats.push suffix[p]!
      for j in [:sv.arcs.size] do
        let (arcP, arcAx) := sv.arcs[j]!
        refs := refs.set! arcP (refs[arcP]! + refs[p]!)
        suffix := suffix.set! arcP (iMatAdd suffix[arcP]! (iMatMul G[arcAx]! suffix[p]!))
        for k in [:j] do
          let (otherP, otherAx) := sv.arcs[k]!
          if let some o := parents[arcP]![otherAx]! then
            if parents[otherP]![arcAx]! == some o && ticks[o]! != 0 then
              if states[arcP]!.arcs.contains (o, otherAx) && states[otherP]!.arcs.contains (o, arcAx) then
                let comm := if iMatMul G[otherAx]! G[arcAx]! == iMatMul G[arcAx]! G[otherAx]! then 1 else 0
                squares := squares.push #[o, arcP, otherP, p, otherAx, arcAx, comm]
    let sv := states[idx]!
    let rootSum := roots.foldl (fun s r => s + r.2.1) 0
    unless rootSum == sv.ways do throw "history multiplicity mismatch"
    let viaCounts := via.map fun v =>
      if refs[v]! != 0 then refs[v]! * states[v]!.ways else 0
    let suffixSum := rootMats.foldl iMatAdd (iMatZero h h)
    unless suffixSum == sv.tot do throw "inconsistent root transport"
    let relMat ← match sv.alt? with
      | none => pure unit
      | some alt =>
        let (_, _, fInv) ← detAdjInv sv.first
        let prod := qMatMul fInv (alt.map (·.map Q.ofInt))
        pure (prod.map (·.map (·.num)))
    let snf := smithFactors sv.hnf
    let fdp := placeset.map fun p =>
      (p, if sv.content == 0 then (-1 : Int) else Int.ofNat (1 + padicVal sv.content p))
    let imgExps := imageExponents snf placeset depth
    let diffBasis := if sv.hnf.isEmpty then #[] else iMatTranspose sv.hnf
    answers := answers.push ⟨idx, sv.ways, roots, viaCounts, sv.tot, sv.wt, sv.quad, sv.first,
      sv.alt?, relMat, squares, sv.best, sv.content, fdp, diffBasis, snf, imgExps, rootMats⟩
  let mut nodes : Array (Nat × IVec × Array (Nat × Nat) × Nat) := #[]
  if full then
    for i in [:N] do
      if needed[i]! && ticks[i]! != 0 then
        nodes := nodes.push (i, states[i]!.best, states[i]!.arcs, states[i]!.ways)
  return (nodes, answers)

def buildJoins (runs : Array (Nat × Nat × Array TargetRes)) (C : Array IVec)
    (parents : Array (Array (Option Nat))) (targets : Array Nat)
    (allNodes : Array (Array (Nat × IVec × Array (Nat × Nat) × Nat))) : Except String (Array Json) := do
  let N := C.size
  let n := parents[0]!.size
  let mut ord := Array.ofFn (n := N) fun i => i.val
  ord := ord.qsort (fun a b => iVecSum C[a]! < iVecSum C[b]!)
  let mut maps : Array (Std.HashMap Nat (Array (Nat × Nat))) := Array.replicate runs.size {}
  for j in [:runs.size] do
    let mut mp : Std.HashMap Nat (Array (Nat × Nat)) := {}
    for (cell, _, arcs, _) in allNodes[j]! do
      mp := mp.insert cell arcs
    maps := maps.set! j mp
  let mut out : Array Json := #[]
  for tIdx in [:targets.size] do
    let targetCell := targets[tIdx]!
    let mut start : List Nat := []
    for j in [:runs.size] do
      if maps[j]!.contains targetCell then
        start := start ++ [j]
    let mut front : Array (Std.HashMap (List Nat) Nat) := Array.replicate N {}
    if !start.isEmpty then
      front := front.set! targetCell (({} : Std.HashMap (List Nat) Nat).insert start 1)
    let mut classes : Std.HashMap (List Nat) Nat := {}
    for iiRev in [:N] do
      let i := ord[N - 1 - iiRev]!
      let mp := front[i]!
      if mp.isEmpty then continue
      for (support, count) in mp.toList do
        let mut stops : List Nat := []
        let mut active : Array (List Nat) := Array.replicate n []
        for member in support do
          let arcs := maps[member]![i]?.getD #[]
          if arcs.isEmpty then
            stops := stops ++ [member]
          for (_, ax) in arcs do
            active := active.set! ax (active[ax]! ++ [member])
        if !stops.isEmpty then
          let prev := classes[stops]?.getD 0
          classes := classes.insert stops (prev + count)
        for ax in [:n] do
          let act := active[ax]!
          if !act.isEmpty then
            if let some p := parents[i]![ax]! then
              let pMap := front[p]!
              let prev := pMap[act]?.getD 0
              front := front.set! p (pMap.insert act (prev + count))
    let ans := classes.toArray.qsort (fun a b => a.1.length < b.1.length || (a.1.length == b.1.length && a.1 < b.1))
    let mut tot := Array.replicate runs.size 0
    for (sup, cnt) in ans do
      for m in sup do
        tot := tot.set! m (tot[m]! + cnt)
    for j in [:runs.size] do
      unless tot[j]! == runs[j]!.2.2[tIdx]!.count do throw "incompatible path accounting"
    let distinctPaths := ans.foldl (fun s p => s + p.2) 0
    let bySupport := ans.map fun (sup, cnt) => Json.arr #[toJson sup, toJson cnt]
    out := out.push (Json.mkObj [
      ("cell", toJson targetCell),
      ("distinctPaths", toJson distinctPaths),
      ("bySupport", Json.arr bySupport)
    ])
  return out

/-- Pure integer-weight `FiniteSurvival` contact partition (zero `nfinit` / `nfeltsign`). -/
def widthLinear (L : IVec) (a b : Nat) (v : IVec) : Int :=
  let dv := iVecDot L v
  let m1 := min L[a]! (dv + L[b]!)
  let m2 := min 0 (-dv)
  m1 + m2

structure ContactState where
  depth : Nat
  left : Nat
  right : Nat
  delta : IVec
  count : Nat
  width : Int
  hMat : IMat
  hSum : IMat
  const : Bool
  coincident : Bool
  deriving Inhabited

def runContacts (seed : ContactSpec) (mats : Array IMat) (rules : Array (Array (Array Nat)))
    (actions : Array Nat) (G : Array IMat) (weights : IVec) : Except String Json := do
  let n := mats[0]!.size
  let d := actions.size
  let h := G[0]!.size
  let unit := iMatId h
  let a := seed.left
  let b := seed.right
  let v := seed.offset.toArray
  let mut prefProds : Array IMat := #[iMatId n]
  let mut curP := iMatId n
  for act in actions do
    curP := iMatMul curP mats[act]!
    prefProds := prefProds.push curP
  let upper := prefProds[d]!
  let topL := iVecAdd (Array.replicate n 0) (Array.ofFn (n := n) fun i => iVecDot weights (iMatCol upper i))
  let mass := widthLinear topL a b v
  if mass ≤ 0 then throw "entry seed has no positive overlap"
  let mut wordsPerLevel : Array (Array IMat) := Array.replicate d #[]
  let mut gs := G
  for t in [:d] do
    wordsPerLevel := wordsPerLevel.set! t gs
    if t + 1 < d then
      let r := rules[actions[t]!]!
      gs := Array.ofFn (n := n) fun j => evalWordProd r[j.val]! gs
  let rootCo := a == b && v.all (· == 0)
  let mut states : Array ContactState := #[⟨0, a, b, v, 1, mass, unit, unit, true, rootCo⟩]
  let mut edges : Array Json := #[]
  let mut hit : Int := if rootCo then mass else 0
  let mut live : Array Nat := if rootCo then #[] else #[0]
  for tRev in [:d] do
    if live.isEmpty then break
    let t := d - 1 - tRev
    let rule := rules[actions[t]!]!
    let M := mats[actions[t]!]!
    let pMat := prefProds[t]!
    let L := Array.ofFn (n := n) fun i => iVecDot weights (iMatCol pMat i)
    let mut seen : Std.HashMap (Nat × Nat × List Int) Nat := {}
    let mut later : Array Nat := #[]
    for pid in live do
      let st := states[pid]!
      let u := rule[st.left]!
      let w := rule[st.right]!
      let sh := iMatMulVec M st.delta
      let mut left := iVecZero n
      let mut right := iVecZero n
      let mut i := 0
      let mut k := 0
      let mut gl := unit
      let mut gr := unit
      let mut part : Int := 0
      while i < u.size && k < w.size do
        let ai := u[i]!
        let bi := w[k]!
        let delta := iVecSub (iVecAdd sh right) left
        let vol := widthLinear L ai bi delta
        if vol > 0 then
          part := part + vol
          let key := (ai, bi, delta.toList)
          let co := ai == bi && delta.all (· == 0)
          let (_, _, glInv) ← detAdjInv gl
          let glInvI := glInv.map (·.map (·.num))
          let hMat := iMatMul (iMatMul glInvI st.hMat) gr
          let hsMat := iMatMul (iMatMul glInvI st.hSum) gr
          let cid ← match seen[key]? with
            | none =>
              let id := states.size
              seen := seen.insert key id
              states := states.push ⟨d - t, ai, bi, delta, st.count, vol, hMat, hsMat, st.const, co⟩
              if !co then later := later.push id
              pure id
            | some id =>
              let old := states[id]!
              states := states.set! id {
                old with
                count := old.count + st.count
                hSum := iMatAdd old.hSum hsMat
                const := old.const && st.const && old.hMat == hMat
              }
              pure id
          if co then hit := hit + vol * Int.ofNat st.count
          let wFrac := Q.mkNorm vol st.width
          edges := edges.push (Json.mkObj [
            ("source", toJson pid),
            ("target", toJson cid),
            ("leftIndex", toJson i),
            ("rightIndex", toJson k),
            ("leftCut", toJson left),
            ("rightCut", toJson right),
            ("leftTransport", toJson gl),
            ("rightTransport", toJson gr),
            ("weight", wFrac.toPairJson)
          ])
        let xl := left.set! ai (left[ai]! + 1)
        let xr := right.set! bi (right[bi]! + 1)
        let diff := iVecSub (iVecSub xl sh) xr
        let cmp := iVecDot L diff
        if cmp ≤ 0 then
          left := xl
          gl := iMatMul gl wordsPerLevel[t]![ai]!
          i := i + 1
        if cmp ≥ 0 then
          right := xr
          gr := iMatMul gr wordsPerLevel[t]![bi]!
          k := k + 1
      unless part == st.width do throw "unbalanced contact partition"
    live := later
  let liveMass := live.foldl (fun s idx => s + Int.ofNat states[idx]!.count * states[idx]!.width) 0
  unless mass == hit + liveMass do throw "unbalanced first entry"
  return Json.mkObj [
    ("states", Json.arr (states.map fun st =>
      let rMat := if st.depth == 0 then upper else Id.run do
        let mut rem := iMatId n
        for step in [(d - st.depth):d] do
          rem := iMatMul rem mats[actions[step]!]!
        return rem
      let prefixDiff := iVecSub (iMatMulVec rMat v) st.delta
      Json.mkObj [
        ("depth", toJson st.depth),
        ("left", toJson st.left),
        ("right", toJson st.right),
        ("offset", toJson st.delta),
        ("prefixDifference", toJson prefixDiff),
        ("count", toJson st.count),
        ("width", (Q.ofInt st.width).toPairJson),
        ("representative", toJson st.hMat),
        ("relativeSum", toJson st.hSum),
        ("constant", toJson (if st.const then (1 : Nat) else 0)),
        ("coincident", toJson (if st.coincident then (1 : Nat) else 0))
      ])),
    ("edges", Json.arr edges),
    ("initialWidth", (Q.ofInt mass).toPairJson),
    ("enteredFraction", (Q.mkNorm hit mass).toPairJson),
    ("survivors", toJson live)
  ]

def buildMarkRow (v : IVec) (levels : Array LevelInfo) (aux : Array Nat) : Json := Id.run do
  let mut first : Int := -1
  let mut rr : Array Json := #[]
  for i in [:levels.size] do
    let lvl := levels[i]!
    let a := iMatMulVec lvl.adjugate v
    let dAbs := lvl.det.natAbs
    let mut placeRows : Array Json := #[]
    for (_, _, pe) in lvl.places do
      placeRows := placeRows.push (toJson (a.map (intMod · pe)))
    rr := rr.push (Json.arr placeRows)
    if first < 0 && a.any (fun x => intMod x dAbs != 0) then
      first := Int.ofNat (i + 1)
  let auxRow := aux.map fun m => v.map (intMod · m)
  return Json.mkObj [
    ("offset", toJson v),
    ("firstNonzero", toJson first),
    ("residues", Json.arr rr),
    ("auxiliary", toJson auxRow)
  ]

def targetToJson (t : TargetRes) : Json :=
  Json.mkObj [
    ("cell", toJson t.cell),
    ("count", toJson t.count),
    ("roots", Json.arr (t.roots.map fun (c, m, d) => Json.arr #[toJson c, toJson m, toJson d])),
    ("via", toJson t.via),
    ("productSum", toJson t.tot),
    ("letterSum", toJson t.wt),
    ("orderedPairSum", toJson t.quad),
    ("representative", toJson t.first),
    ("alternative", match t.alt? with | none => Json.arr #[] | some m => toJson m),
    ("relative", toJson t.rel),
    ("diamonds", toJson t.diamonds),
    ("displacement", toJson t.best),
    ("differenceGcd", toJson t.content),
    ("firstDistinctPower", Json.arr (t.firstDistinctPower.map fun (p, v) => Json.arr #[toJson p, toJson v])),
    ("differenceBasis", toJson t.diffBasis),
    ("smith", toJson t.smith),
    ("imageExponents", Json.arr (t.imageExponents.map fun (p, e) => Json.arr #[toJson p, toJson e])),
    ("rootProducts", toJson t.rootProducts)
  ]

/-- A place of one quotient power. The modulus is retained for root residues. -/
structure PhasePlace where
  prime : Nat
  exponent : Nat
  modulus : Nat
  inverse : Int
  residues : IVec
  deriving Inhabited

structure RealizationClass where
  indexSum : Int
  normalized : IVec
  stable : Array Q
  digits : Array IVec
  phases : Array (Array PhasePlace)
  deriving Inhabited

/-- One entry of a target's root list, paired with its transport from
the same position in `rootProducts`. The run index addresses the output
array, while sheet and run are the original schedule identifiers. -/
structure RootSlot where
  runIndex : Nat
  targetIndex : Nat
  rootIndex : Nat
  mark : Nat
  classId : Nat
  sheet : Nat
  run : Nat
  targetCell : Nat
  rootCell : Nat
  multiplicity : Nat
  displacement : IVec
  X : IMat
  deriving Inhabited

structure RootThread where
  slot : RootSlot
  primes : Array Nat
  precision : Nat
  normalized : IVec
  phases : Array (Array PhasePlace)
  deriving Inhabited

structure RootValues where
  integral : Array IMat
  digits : Array (Array IMat)
  principalTwo : Array (Array IMat)
  phaseDigits : Array (Array (Array IMat))
  deriving Inhabited

/-- Compute all four tensors directly from the root transport and its
class coordinates. The outer phase indices are power and place. -/
def RootThread.values (r : RootThread) : RootValues :=
  let X := r.slot.X
  let integral := r.normalized.map fun b => X.map (·.map (coordinate b))
  let digits := r.primes.map fun p => r.normalized.map fun b =>
    X.map (·.map (digit p r.precision b))
  let principalTwo :=
    if X.size == 4 then
      r.primes.map fun p => r.normalized.map fun b =>
        Array.ofFn (n := X.size) fun i =>
          Array.ofFn (n := X[i.val]!.size) fun j =>
            principal p b X[i.val]![j.val]! X[0]![0]! (i.val == j.val)
    else #[]
  let phaseDigits := r.phases.map fun layer => layer.map fun place =>
    place.residues.map fun b =>
      X.map (·.map fun entry => intMod (coordinate b entry) place.modulus)
  ⟨integral, digits, principalTwo, phaseDigits⟩

structure RealizationData where
  axis : Nat
  weights : IVec
  primes : Array Nat
  precision : Nat
  markClass : Array Nat
  classes : Array RealizationClass
  rootThreads : Array RootThread
  dimension : Nat

def RealizationData.root (r : RealizationData) (i : Fin r.rootThreads.size) : RootThread :=
  r.rootThreads[i.val]

def RealizationClass.json (c : RealizationClass) : Json :=
  Json.mkObj [
    ("indexSum", toJson c.indexSum),
    ("normalized", toJson c.normalized),
    ("stable", Json.arr (c.stable.map Q.toPairJson)),
    ("digits", toJson c.digits),
    ("phases", Json.arr (c.phases.map fun layer => Json.arr (layer.map fun a =>
      Json.arr #[toJson a.prime, toJson a.exponent, toJson a.inverse, toJson a.residues])))
  ]

def RootThread.json (r : RootThread) : Json :=
  let values := r.values
  Json.mkObj [
    ("runIndex", toJson r.slot.runIndex),
    ("targetIndex", toJson r.slot.targetIndex),
    ("rootIndex", toJson r.slot.rootIndex),
    ("mark", toJson r.slot.mark),
    ("classId", toJson r.slot.classId),
    ("integral", toJson values.integral),
    ("digits", toJson values.digits),
    ("principalTwo", toJson values.principalTwo),
    ("phaseDigits", toJson values.phaseDigits)
  ]

def RealizationData.json (r : RealizationData) : Json :=
  Json.mkObj [
    ("axis", toJson r.axis),
    ("weights", toJson r.weights),
    ("primes", toJson r.primes),
    ("precision", toJson r.precision),
    ("markClass", toJson r.markClass),
    ("classes", Json.arr (r.classes.map RealizationClass.json)),
    ("rootThreads", Json.arr (r.rootThreads.map RootThread.json)),
    ("dimension", toJson r.dimension)
  ]

def buildRealizationData (axis : Nat) (weights : IVec) (ps : Array Nat) (depth : Nat)
    (marks : Array IVec) (runs : Array (Nat × Nat × Array TargetRes))
    (refMat : IMat) (dim : Nat) : Except String RealizationData := do
  let n := weights.size
  let wSum := iVecSum weights
  if wSum ≤ 0 then throw "linear weights must have positive sum"
  let ww := iVecDot weights weights
  let mut qLevels : Array LevelInfo := #[]
  let mut cur := iMatId n
  for _ in [:depth] do
    cur := iMatMul cur refMat
    qLevels := qLevels.push (← buildLevel cur "singular realization power")
  let mut allPrimes := ps
  let mut pSet : Std.HashMap Nat Unit := {}
  for p in ps do pSet := pSet.insert p ()
  if !qLevels.isEmpty then
    for (p, _, _) in qLevels[0]!.places do
      if !pSet.contains p then
        pSet := pSet.insert p ()
        allPrimes := allPrimes.push p
  allPrimes := allPrimes.qsort (· < ·)
  let mut heightMap : Std.HashMap Int Nat := {}
  let mut heights : Array Int := #[]
  for v in marks do
    let h := iVecSum v
    if !heightMap.contains h then
      heightMap := heightMap.insert h heights.size
      heights := heights.push h
  heights := heights.qsort (· < ·)
  heightMap := {}
  for i in [:heights.size] do
    heightMap := heightMap.insert heights[i]! i
  let markClass := marks.map fun v => heightMap[iVecSum v]!
  let mut classes : Array RealizationClass := #[]
  for h in heights do
    let ceilings := weights.map fun wi => ceilDiv (h * wi) wSum
    let tot := iVecSum ceilings
    let normalized := Array.ofFn (n := n) fun i => balanced h tot ceilings[i.val]! (i.val == axis)
    unless iVecSum normalized == h do throw "unbalanced quotient representative"
    let wq := iVecDot weights normalized
    let projQ := Array.ofFn (n := n) fun i =>
      Q.ofInt normalized[i.val]! - (Q.mkNorm wq ww) * Q.ofInt weights[i.val]!
    let digits := allPrimes.map fun p => normalized.map (intMod · (natPow p depth))
    let mut phases : Array (Array PhasePlace) := #[]
    for lvl in qLevels do
      let D := lvl.det
      let rows := iMatMulVec lvl.adjugate normalized
      let mut placeEntries : Array PhasePlace := #[]
      for (p, e, modulus) in lvl.places do
        let dCleared := D.ediv (Int.ofNat modulus)
        let s ← invMod dCleared modulus
        let res := rows.map fun x => intMod (s * x) modulus
        placeEntries := placeEntries.push ⟨p, e, modulus, s, res⟩
      phases := phases.push placeEntries
    classes := classes.push ⟨h, normalized, projQ, digits, phases⟩
  let mut markMap : Std.HashMap (List Int) Nat := {}
  for i in [:marks.size] do
    markMap := markMap.insert marks[i]!.toList i
  let mut links : Array RootThread := #[]
  for rIdx in [:runs.size] do
    let (sheet, run, tRes) := runs[rIdx]!
    for tIdx in [:tRes.size] do
      let trg := tRes[tIdx]!
      for rootIdx in [:trg.roots.size] do
        let (cell, count, disp) := trg.roots[rootIdx]!
        let mId := markMap[disp.toList]!
        let cid := markClass[mId]!
        let cls := classes[cid]!
        let slot : RootSlot := ⟨rIdx, tIdx, rootIdx, mId, cid, sheet, run, trg.cell,
          cell, count, disp, trg.rootProducts[rootIdx]!⟩
        links := links.push ⟨slot, allPrimes, depth, cls.normalized, cls.phases⟩
  return ⟨axis, weights, allPrimes, depth, markClass, classes, links, dim⟩

def buildRealization (axis : Nat) (weights : IVec) (ps : Array Nat) (depth : Nat)
    (marks : Array IVec) (runs : Array (Nat × Nat × Array TargetRes))
    (refMat : IMat) (dim : Nat) : Except String Json := do
  return (← buildRealizationData axis weights ps depth marks runs refMat dim).json

/-- Return the CLI result and the very population serialized in its
`realization` field, without rerunning the history search. -/
def evaluateLinearData (req : LinearRequest) (rules : Array (Array (Array Nat)))
    (actions : Array Nat) (traces : Array (Array IVec)) (kinds paths : Array (Array Nat))
    (pairs : Array (Nat × Nat)) (pulseCells : Array IVec)
    (pulseSchedules : Array (Nat × Nat × Array Nat)) : Except String (Json × RealizationData) := do
  let n := rules[0]!.size
  unless req.axis < n do throw "invalid quotient axis"
  unless req.precision > 0 && req.primes.Nodup && req.sheets.Nodup do
    throw "need positive precision and distinct primes and sheets"
  unless req.continuation.all (· < rules.size) do throw "unknown continuation rule"
  let prArr := req.primes.toArray
  for p in prArr do
    unless isPrimeNat p do throw "auxiliary place is not prime"
  let weights : IVec ←
    if req.weights.isEmpty then pure (Array.replicate n 1)
    else
      unless req.weights.length == n && req.weights.all (· > 0) do
        throw "linear weights must match dimension with positive entries"
      pure req.weights.toArray
  let mats := rules.map (ruleMatrix n)
  let G ← buildGenerators n req.generators req.scale
  let (levels, invs) ← buildLevels mats actions req.continuation.toArray
  let aux := prArr.map (natPow · req.precision)
  let mut placeset : Std.HashMap Nat Unit := {}
  for p in prArr do placeset := placeset.insert p ()
  for lvl in levels do
    for (p, _, _) in lvl.places do
      placeset := placeset.insert p ()
  let placesArr := (placeset.toArray.map (·.1)).qsort (· < ·)
  let occ ← buildOccurrences rules actions kinds paths G traces invs
  let pairJson ← buildPairs pairs kinds traces invs mats actions occ
  let mut allVecs : Std.HashMap (List Int) IVec := {}
  let addVec (m : Std.HashMap (List Int) IVec) (v : IVec) := m.insert v.toList v
  for tr in traces do
    let mut prev := tr[0]!
    for v in tr do
      allVecs := addVec (addVec allVecs v) (iVecSub v prev)
      prev := v
  for i in [:occ.size] do
    if let .ok rows := occ[i]!.getArr? then
      for row in rows do
        if let .ok lv := fromJson? (α := IVec) (row.getObjValD "left") then allVecs := addVec allVecs lv
        if let .ok rv := fromJson? (α := IVec) (row.getObjValD "right") then allVecs := addVec allVecs rv
  let B := if actions.isEmpty then iMatId n else Id.run do
    let mut cur := iMatId n
    for act in actions do
      cur := iMatMul cur mats[act]!
    return cur
  let mut cellLookup : Std.HashMap (List Int) Nat := {}
  for i in [:pulseCells.size] do
    cellLookup := cellLookup.insert pulseCells[i]!.toList i
  let parents := Array.ofFn (n := pulseCells.size) fun i =>
    Array.ofFn (n := n) fun j =>
      let prev := iVecSub pulseCells[i.val]! (iMatCol B j.val)
      cellLookup[prev.toList]?
  let targets := req.targets.toArray
  let via := req.via.toArray
  let mut runsRes : Array (Nat × Nat × Array TargetRes) := #[]
  let mut runsJson : Array Json := #[]
  let mut allNodes : Array (Array (Nat × IVec × Array (Nat × Nat) × Nat)) := #[]
  if !targets.isEmpty then
    for (sheetId, runId, ticks) in pulseSchedules do
      let (nodes, ans) ← runHistory pulseCells parents ticks targets via req.dag G B weights placesArr req.precision
      for (_, disp, _, _) in nodes do
        allVecs := addVec allVecs disp
      for t in ans do
        for (_, _, rDisp) in t.roots do
          allVecs := addVec allVecs rDisp
      runsRes := runsRes.push (sheetId, runId, ans)
      allNodes := allNodes.push nodes
      let nodesJson := nodes.map fun (cell, disp, arcs, cnt) =>
        Json.mkObj [
          ("cell", toJson cell),
          ("displacement", toJson disp),
          ("parents", Json.arr (arcs.map fun (p, a) => Json.arr #[toJson p, toJson a])),
          ("count", toJson cnt)
        ]
      runsJson := runsJson.push (Json.mkObj [
        ("sheet", toJson sheetId),
        ("run", toJson runId),
        ("nodes", Json.arr nodesJson),
        ("targets", Json.arr (ans.map targetToJson))
      ])
  let mut contactsJson : Array Json := #[]
  for cSpec in req.contacts do
    unless cSpec.left < n && cSpec.right < n && cSpec.offset.length == n do
      throw "invalid contact"
    let cRes ← runContacts cSpec mats rules actions G weights
    if let .ok sts := cRes.getObjVal? "states" then
      if let .ok arr := sts.getArr? then
        for st in arr do
          if let .ok ov := fromJson? (α := IVec) (st.getObjValD "offset") then allVecs := addVec allVecs ov
          if let .ok pv := fromJson? (α := IVec) (st.getObjValD "prefixDifference") then allVecs := addVec allVecs pv
    contactsJson := contactsJson.push cRes
  let joinsJson ←
    if req.dag && !targets.isEmpty then
      buildJoins runsRes pulseCells parents targets allNodes
    else pure #[]
  let marks := (allVecs.toArray.map (·.2)).qsort (fun a b => a.toList < b.toList)
  let mut markIndex : Std.HashMap (List Int) Nat := {}
  for i in [:marks.size] do
    markIndex := markIndex.insert marks[i]!.toList i
  let pointIds := traces.map fun tr => Id.run do
    let mut prev := tr[0]!
    let mut rowIds : Array (Nat × Nat) := #[]
    for v in tr do
      rowIds := rowIds.push (markIndex[v.toList]!, markIndex[(iVecSub v prev).toList]!)
      prev := v
    return rowIds
  let levelsJson := levels.map fun lvl =>
    Json.mkObj [
      ("det", toJson lvl.det),
      ("adjugate", toJson lvl.adjugate),
      ("places", Json.arr (lvl.places.map fun (p, e, pe) => Json.arr #[toJson p, toJson e, toJson pe]))
    ]
  let marksJson := marks.map fun v => buildMarkRow v levels aux
  let refMat := if actions.isEmpty then mats[0]! else B
  let realization ← buildRealizationData req.axis weights prArr req.precision marks runsRes refMat G[0]!.size
  let output := Json.mkObj [
    ("levels", Json.arr levelsJson),
    ("auxiliaryModuli", toJson aux),
    ("marks", Json.arr marksJson),
    ("pointMarkIds", Json.arr (pointIds.map fun r => Json.arr (r.map fun (a, b) => Json.arr #[toJson a, toJson b]))),
    ("occurrences", Json.arr occ),
    ("pairs", Json.arr pairJson),
    ("generators", toJson G),
    ("contacts", Json.arr contactsJson),
    ("joins", Json.arr joinsJson),
    ("runs", Json.arr runsJson),
    ("realization", realization.json)
  ]
  return (output, realization)

def evaluateLinear (req : LinearRequest) (rules : Array (Array (Array Nat)))
    (actions : Array Nat) (traces : Array (Array IVec)) (kinds paths : Array (Array Nat))
    (pairs : Array (Nat × Nat)) (pulseCells : Array IVec)
    (pulseSchedules : Array (Nat × Nat × Array Nat)) : Except String Json := do
  return (← evaluateLinearData req rules actions traces kinds paths pairs pulseCells pulseSchedules).1

end LinearComponents

end Implementation.Substitutions.LinearOracle
