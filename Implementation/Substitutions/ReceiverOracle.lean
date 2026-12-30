import Implementation.Substitutions.LinearOracle

/-! Direct observations on an empty initial ideal with sparse, dated waits. -/
namespace Implementation.Substitutions.ReceiverOracle
open Lean Implementation.Substitutions.LinearOracle
set_option autoImplicit false

structure Query where
  rule : IVec
  steps : IMat
  receiver : IVec
  axis : Nat
  records : Array (IVec × IVec)
  tick : IVec
  deriving FromJson

/-- Newton traces paired with the coordinates of the left clock eigenvector. -/
def traces (r : IVec) : IMat := Id.run do
  let n := r.size
  let mut t : IVec := #[n]
  for k in [1:3*n] do
    let mut a : Int := if k ≤ n then (k:Int)*r[k-1]! else 0
    for j in [:min (k-1) n] do a := a + r[j]! * t[k-j-1]!
    t := t.push a
  let mut rows := #[]
  for k in [:2*n] do
    let mut row := #[]
    for i in [:n] do
      let mut a := t[k+i]!
      for j in [:i] do a := a - r[j]! * t[k+i-j-1]!
      row := row.push a
    rows := rows.push row
  return rows

/-- Fraction-free symmetric elimination. On a zero diagonal add a basis
vector with nonzero cross term to create the next pivot. -/
def inertia (M : IMat) : Int := Id.run do
  let mut a := M
  let mut total : Int := 0
  for _ in [:M.size] do
    let ix := Array.range a.size
    let some i := ix.find? (fun i => a[i]!.any (· != 0)) | return total
    if a[i]![i]! == 0 then
      let some j := ix.find? (fun j => a[i]![j]! != 0) | return total
      if a[j]![j]! != 0 then
        let swap := fun k => if k == i then j else if k == j then i else k
        a := ix.map fun u => ix.map fun v => a[swap u]![swap v]!
      else
        a := a.set! i (iVecAdd a[i]! a[j]!)
        a := a.map fun row => row.set! i (row[i]! + row[j]!)
    let p := a[i]![i]!
    let s := p.sign
    total := total + s
    let rest := ix.filter (· != i)
    a := rest.map fun u => rest.map fun v =>
      s * (p * a[u]![v]! - a[u]![i]! * a[i]![v]!)
  return total

/-- The two signatures cancel on negative roots. The nonnegative companion
recurrence with a positive last entry has exactly one positive root. -/
def clock (q : Query) (T : IMat) (x : IVec) : Int := Id.run do
  let n := q.rule.size
  let mut v := x
  for _ in [:n] do
    if v.all (· >= 0) then return if v.all (· == 0) then 0 else 1
    if v.all (· <= 0) then return -1
    v := #[iVecDot q.rule v] ++ v.extract 0 (n-1)
  let tr := iMatMulVec T v
  let form := fun (k : Nat) => (Array.range n).map fun i => tr.extract (k+i) (k+i+n)
  return (inertia (form 0) + inertia (form 1)) / 2

abbrev Labels := Std.HashMap IVec IVec

def retain (cmp : IVec → Int) (m : Labels) (c v : IVec) : Labels :=
  match m[c]? with
  | none => m.insert c v
  | some w => if cmp (iVecSub v w) < 0 then m.insert c v else m

/-- The surviving label of each binary carry is the least reachable origin
prefix. All higher continuations depend only on the carry. -/
def originAt (can : IVec → Bool) (q : Query) (cmp : IVec → Int) (x : IVec) : IVec := Id.run do
  let zero := iVecZero x.size
  let mut live : Labels := (∅ : Labels).insert zero zero
  let mut unit := (iMatId x.size)[0]!
  for u in iMatId x.size do
    if cmp (iVecSub u unit) < 0 then unit := u
  let mut place : Int := 1
  for _ in [:x.foldl (fun m v => max m v.toNat.log2) 0 + 1] do
    let top := x.map (· / place)
    for step in q.steps do
      let mut out := live
      for (c,a) in live do
        let s := iVecAdd c step
        if (iVecSub top s).all (· >= 0) then out := retain cmp out s a
      live := out
    let mut out : Labels := ∅
    for (s,a) in live do
      let bit := (iVecSub top s).map (· % 2)
      let c := (iVecAdd s bit).map (· / 2)
      out := retain cmp out c (iVecAdd a (bit.map (· * place)))
    live := out
    place := place * 2
    if place >= 8 && top.any (· > 16) then
      let floor := unit.map (· * place)
      let mut best := none
      for (_,a) in live do
        if cmp (iVecSub a floor) <= 0 && can (iVecSub x a) then
          if cmp (iVecSub a (best.getD floor)) <= 0 then best := some a
      if let some a := best then return a
  return live[zero]!

def reaches (det : Int) (adj : IMat) (v : IVec) : Bool :=
  (iMatMulVec adj v).all fun a => a % det == 0 && a / det >= 0

/-- Date offset propagated from a measured wait is constant on its forward cone. -/
def dated (cmp : IVec → Int) (can : IVec → Bool) (records : Array (IVec × IVec))
    (x base : IVec) : IVec := Id.run do
  let mut best := base
  for (g,t) in records do
    let diff := iVecSub x g
    if can diff then
      let a := iVecAdd t diff
      if cmp (iVecSub a best) > 0 then best := a
  return best

structure Index where
  offsets : IMat
  cosets : Std.HashMap IVec Nat
  cuts : Array (Array (Int × Nat))

def compileIndex (cmp : IVec → Int) (det : Int) (adj : IMat)
    (records : Array (IVec × IVec)) : Index := Id.run do
  let rows := records.map fun (g,t) => (iMatMulVec adj g, iVecSub t g)
  let rows := rows.qsort fun a b => cmp (iVecSub a.2 b.2) < 0
  let mut cosets : Std.HashMap IVec Nat := ∅
  for i in [:rows.size] do
    let key := rows[i]!.1.map (· % det)
    cosets := cosets.insert key (cosets.getD key 0 ||| (1 <<< i))
  let mut cuts := #[]
  for j in [:adj.size] do
    let mut points := #[]
    for i in [:rows.size] do
      points := points.push (rows[i]!.1[j]! * det.sign, (1:Nat) <<< i)
    let mut acc := 0
    let mut table := #[]
    for (v,b) in points.qsort (fun a b => a.1 < b.1) do
      acc := acc ||| b
      table := table.push (v,acc)
    cuts := cuts.push table
  return ⟨rows.map Prod.snd,cosets,cuts⟩

def below (cuts : Array (Int × Nat)) (x : Int) : Nat := Id.run do
  let mut lo := 0
  let mut hi := cuts.size
  for _ in [:cuts.size.log2+1] do
    if lo == hi then break
    let mid := (hi+lo)/2
    if cuts[mid]!.1 ≤ x then lo := mid+1 else hi := mid
  return if lo == 0 then 0 else cuts[lo-1]!.2

def lookup (idx : Index) (det : Int) (adj : IMat) (cmp : IVec → Int)
    (x base : IVec) : IVec := Id.run do
  if idx.offsets.isEmpty then return base
  let y := iMatMulVec adj x
  let mut mask := idx.cosets.getD (y.map (· % det)) 0
  for j in [:y.size] do
    mask := mask &&& below idx.cuts[j]! (y[j]! * det.sign)
  if mask == 0 then return base
  let candidate := iVecAdd x idx.offsets[mask.log2]!
  return if cmp (iVecSub candidate base) > 0 then candidate else base

def run (q : Query) : Except String Json := do
  let n := q.rule.size
  let valid := fun (x : IVec) => x.size == n && x.all (· >= 0)
  unless (n == 4 || n == 5) && valid q.rule && q.rule[n-1]! > 0 &&
      q.axis < n && valid q.receiver && q.tick.size == n && q.steps.size == n &&
      q.steps.all valid do throw "invalid receiver chart"
  let (det,adj,_) ← detAdjInv (iMatTranspose q.steps)
  let can := reaches det adj
  let cmp := clock q (traces q.rule)
  let base := fun x => if can x then x else iVecSub x (originAt can q cmp x)
  let mut records := #[]
  let mut shifts := #[]
  for (g,t) in q.records.qsort (fun a b => iVecSum a.1 < iVecSum b.1) do
    unless valid g && t.size == n && q.steps.any (fun v => valid (iVecSub g v)) do
      throw "invalid transit site or date"
    if records.any (fun a : IVec × IVec => a.1 == g) then throw "duplicate transit site"
    let shift := iVecSub t (dated cmp can records g (base g))
    unless cmp shift > 0 do throw "expected a positive measured wait"
    shifts := shifts.push (g,shift)
    records := records.push (g,t)
  let read := lookup (compileIndex cmp det adj records) det adj cmp
  let c := q.receiver
  let input := q.steps[q.axis]!
  let tail := iVecSub c input
  unless valid tail do throw "receiver outside chart"
  let start := read tail (base tail)
  let finish := read c (base c)
  let now := iVecAdd start q.tick
  let mut cache : Labels := ∅
  let mut views : Array Json := #[]
  let axes := Array.range n
  for omitted in [:if n == 4 then 1 else n] do
    if n == 5 && n-1-omitted == q.axis then continue
    let view := axes.filter (fun k => n == 4 || k != n-1-omitted)
    let mut scores : Array Nat := #[0,0,0,0]
    for i in view do
      for j in view do
        if i >= j then continue
        let u := q.steps[i]!
        let v := q.steps[j]!
        for z in #[c,iVecSub c v,iVecSub c u,iVecSub (iVecSub c u) v] do
          unless valid z do throw "clover outside chart"
          let a := iVecAdd z u
          let b := iVecAdd z v
          let y := iVecAdd a v
          let mut bits := #[false,false,false,false]
          for (x,k) in #[(a,i),(y,j),(b,j),(y,i)] do
            let w := q.steps[k]!
            let p := iVecSub x w
            for point in #[p,x] do
              if !cache.contains point then
                cache := cache.insert point (read point (base point))
            let t := cache[p]!
            let openNow := cmp (iVecSub t now) <= 0 && cmp (iVecSub now cache[x]!) < 0
            let waiting := openNow && cmp (iVecSub (iVecAdd t w) now) <= 0
            let incident := x == c && k == q.axis
            let flags := #[openNow,waiting,waiting && !incident,waiting && x == c]
            bits := bits.zipWith (· != ·) flags
          scores := scores.zipWith (fun total bit => total + bit.toNat) bits
    views := views.push (Json.mkObj [("axes",toJson view),("rawTwice",toJson scores[0]!),
      ("waitingTwice",toJson scores[1]!),("maskedTwice",toJson scores[2]!),
      ("starTwice",toJson scores[3]!)])
  return Json.mkObj [("tick",toJson q.tick),("shifts",toJson shifts),
    ("consumption",toJson (iVecSub finish start)),("corrected",toJson (iVecSub (base c) (base tail))),
    ("views",toJson views)]

end Implementation.Substitutions.ReceiverOracle
