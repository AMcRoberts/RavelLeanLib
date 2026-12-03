import Foundations.Substitutions.Dynamics.BlindFiniteTrapConstructor

/-!
Source-family certificates for the one-unit mass budget. A branch fixes
image choices at original letters. An escape potential must pass the
mass inequality on every indexed row still available throughout the box.
A lower certificate needs both complete closure and access from a census seed.
-/
namespace PisotSpec.BlindMassBudget

open Lean BlindTrapConstructor BlindFieldTrapConstructor BlindFiniteTrapConstructor

private abbrev Box := Array (Array Nat)
abbrev Key := Nat × Nat × IVec

private def scale (c : Int) (v : IVec) := v.map (c * ·)
private def zeroV (d : Nat) : IVec := Array.replicate d 0

private def evalRat (v : IVec) (t : Rat) : Rat := v.foldr (fun (z : Int) s => (z : Rat) + t*s) 0

/-- Unrestricted exact fallback for large coefficients in a trial potential.
The input field has a single simple root above one and is given by the blind
field generator. A nonzero reduced vector cannot vanish at that root. -/
private partial def refineSign (p v : IVec) (lo hi : Rat) : Int := Id.run do
  let mut lower : Rat := 0
  let mut upper : Rat := 0
  for i in [0:v.size] do
    let a := (v[i]! : Rat)*lo^i
    let b := (v[i]! : Rat)*hi^i
    lower := lower + min a b
    upper := upper + max a b
  if lower > 0 then return 1
  if upper < 0 then return -1
  let mid := (lo+hi)/2
  let y := evalRat p mid
  if y == 0 then return (evalRat v mid).num.sign
  if y < 0 then return refineSign p v mid hi
  return refineSign p v lo mid

private def cmp (f : Arithmetic) (L : Nat) (v : IVec) : Int := Id.run do
  if v.all (· == 0) then return 0
  if v.size == 1 then return v[0]!.sign
  -- w_j = floor(S beta^j). The dot product error is at most ||v||_1
  -- even when a trial coefficient exceeds the constructor's sign box.
  let center := (Array.zip v f.signWeights).foldl (fun s t => s+t.1*t.2) 0
  let error : Int := v.foldl (fun s z => s + z.natAbs) 0
  if center > error then return 1
  if center < -error then return -1
  -- second tier: the same bound with the fine weights, before exact bisection
  if f.fineWeights.size == v.size then
    let fine := (Array.zip v f.fineWeights).foldl (fun s t => s+t.1*t.2) 0
    if fine > error then return 1
    if fine < -error then return -1
  return refineSign f.polynomial v 1 L

/-- exact sign of a field element (public form of `cmp`) -/
def exactSign (f : Arithmetic) (L : Nat) (v : IVec) : Int := cmp f L v
def zeroVec (d : Nat) : IVec := zeroV d

inductive Child where
  | nc (target : Nat)
  | coin (label : Nat)
  deriving Inhabited

structure Row where
  plusChoice : Nat
  minusChoice : Nat
  -- j, k and the normalized target of each positive overlap
  children : Array (Nat × Nat × Child)
  deriving Inhabited

/-- Flat storage: rows of state s are rowStart[s] ≤ r < rowStart[s+1]; children of row r are
childStart[r] ≤ c < childStart[r+1]; childT[c] = 2·id for a noncoincident child state, 2·label+1 for
a coincident tile. Small naturals are unboxed array entries. -/
structure Graph where
  nodes : Array Key
  mass : Array IVec
  rowStart : Array Nat
  rowPlus : Array Nat
  rowMinus : Array Nat
  childStart : Array Nat
  childJ : Array Nat
  childK : Array Nat
  childT : Array Nat
  seeds : Array Nat
  deriving Inhabited

namespace Graph
def decode (code : Nat) : Child := if code % 2 == 0 then .nc (code / 2) else .coin (code / 2)
def rowsAt (g : Graph) (s : Nat) : Array Row :=
  (Array.range (g.rowStart[s+1]! - g.rowStart[s]!)).map fun i =>
    let r := g.rowStart[s]! + i
    ⟨g.rowPlus[r]!, g.rowMinus[r]!,
      (Array.range (g.childStart[r+1]! - g.childStart[r]!)).map fun q =>
        let c := g.childStart[r]! + q
        (g.childJ[c]!, g.childK[c]!, decode g.childT[c]!)⟩
end Graph

private def intervalMass (f : Arithmetic) (L : Nat) (ell : Array IVec) (a b : Nat) (u : IVec) : IVec :=
  let right := add u ell[b]!
  let r := if cmp f L (sub ell[a]! right) ≤ 0 then ell[a]! else right
  sub r (if cmp f L u ≥ 0 then u else zeroV u.size)

/-- Fixed-point weights w_j = ⌊2^128 β_hi^j⌋ from an exact bracket of β of width 2^-150; then
|w_j - 2^128 β^j| ≤ 1, so v·w = 2^128 value(v) ± ‖v‖₁. -/
def fineWeightsOf (c : Config) (f : Arithmetic) : Array Int := Id.run do
  if f.fineWeights.size == f.polynomial.size - 1 then return f.fineWeights
  let p := f.polynomial
  let mut blo : Rat := 1
  let mut bhi : Rat := c.imageBound
  for _ in [0:150] do
    let mid := (blo + bhi) / 2
    if evalRat p mid < 0 then blo := mid else bhi := mid
  return (List.range (p.size - 1)).toArray.map fun j => ((2 ^ 128 : Rat) * bhi ^ j).floor

def makeGraph (c : Config) (f : Arithmetic) (g : Geometry) (initial : Option (Array Key) := none) :
    Except String Graph := do
  let n := c.alphabet
  let d := f.polynomial.size-1
  let zero := zeroV d
  -- fixed-point evaluation: value v·W within ‖v‖₁ of 2^128·value(v); exact `cmp` only inside that band
  let W := fineWeightsOf c f
  let val (v : IVec) : Int := (Array.zip v W).foldl (fun s t => s+t.1*t.2) 0
  let nrm (v : IVec) : Int := v.foldl (fun s z => s + z.natAbs) 0
  -- sign of x given its value xv and error bound xe; `exact` decides the band
  let sgn (xv xe : Int) (exact : Unit → Int) : Int := if xv > xe then 1 else if xv < -xe then -1 else exact ()
  if g.lengths.size != n || g.words.size != n || g.words.any Array.isEmpty then throw "invalid word domain"
  for a in [0:n] do
    if g.lengths[a]!.size != d || cmp f c.imageBound g.lengths[a]! ≤ 0 then throw "invalid length"
    for w in g.words[a]! do
      if w.isEmpty || w.size > c.imageBound || w.any (· ≥ n) then throw "invalid occurrence domain"
      if w.foldl (fun v b => add v g.lengths[b]!) zero != beta f g.lengths[a]! then
        throw "image fails the exact inflation equation"
  let offsets := g.words.map fun ws => ws.map fun w => w.foldl
    (fun (s : Array IVec × IVec) b => (s.1.push s.2, add s.2 g.lengths[b]!)) (#[],zero) |>.1
  let lenV := g.lengths.map val
  let lenN := g.lengths.map nrm
  let offV := offsets.map (·.map (·.map val))
  let offN := offsets.map (·.map (·.map nrm))
  -- interned prefix offsets: a child of a fixed parent is determined by (p, m, id_b, id_a)
  let mut offIdx : Std.HashMap IVec Nat := {}
  let mut offId : Array (Array (Array Nat)) := #[]
  for ws in offsets do
    let mut perWord := #[]
    for os in ws do
      let mut ids := #[]
      for o in os do
        let id := (offIdx[o]?).getD offIdx.size
        if id == offIdx.size then offIdx := offIdx.insert o id
        ids := ids.push id
      perWord := perWord.push ids
    offId := offId.push perWord
  -- dense child cache: slot ((p·n + m)·K + id_b)·K + id_a, valid when its stamp is the parent's index
  let K := offIdx.size
  let cacheSize := n * n * K * K
  let mut cStamp : Array Nat := Array.replicate cacheSize 0
  let mut cCode : Array Nat := Array.replicate cacheSize 0       -- 0 = no overlap, else code + 1
  let mut cMass : Array IVec := Array.replicate cacheSize #[]
  let mut nodes : Array Key := #[]
  let mut ids : Std.HashMap Key Nat := {}
  match initial with
  | none =>
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          ids := ids.insert (a,b,zero) nodes.size
          nodes := nodes.push (a,b,zero)
  | some keys =>
    -- an explicit seed carrier (e.g. overlaps licensed by actual returns); each must be a genuine overlap
    for key in keys do
      if !ids.contains key then
        ids := ids.insert key nodes.size
        nodes := nodes.push key
  let seeds := Array.range nodes.size
  let mut rowStart : Array Nat := #[]
  let mut rowPlus : Array Nat := #[]
  let mut rowMinus : Array Nat := #[]
  let mut childStart : Array Nat := #[]
  let mut childJ : Array Nat := #[]
  let mut childK : Array Nat := #[]
  let mut childT : Array Nat := #[]
  let mut masses := #[]
  let mut head := 0
  while head < nodes.size do
    if nodes.size > c.stateBudget then throw "reachable carrier exceeds state budget; level incomplete"
    let (a,b,u) := nodes[head]!
    let mass := intervalMass f c.imageBound g.lengths a b u
    if cmp f c.imageBound mass ≤ 0 then throw "invalid parent overlap"
    masses := masses.push mass
    rowStart := rowStart.push rowPlus.size
    let bu := beta f u
    let bm := beta f mass
    let stamp := head + 1
    let buV := val bu
    let buN := nrm bu
    for ip in [0:g.words[a]!.size] do
      for im in [0:g.words[b]!.size] do
        if a == b && ip != im then continue
        let wp := g.words[a]![ip]!
        let wm := g.words[b]![im]!
        let mut children : Array (Nat × Nat × Nat) := #[]
        let mut rowMass := zero
        for j in [0:wp.size] do
          for k in [0:wm.size] do
            let p := wp[j]!
            let m := wm[k]!
            let ck := ((p * n + m) * K + offId[b]![im]![k]!) * K + offId[a]![ip]![j]!
            if cStamp[ck]! == stamp then
              let code1 := cCode[ck]!
              if code1 > 0 then
                rowMass := add rowMass cMass[ck]!
                children := children.push (j,k,code1 - 1)
              continue
            cStamp := cStamp.set! ck stamp
            -- overlap ⟺ v < ℓ_p ∧ -ℓ_m < v; decided from values, exactly only inside the error band
            let vv := buV + offV[b]![im]![k]! - offV[a]![ip]![j]!
            let ve := buN + offN[b]![im]![k]! + offN[a]![ip]![j]!
            let mkV := fun (_ : Unit) => sub (add bu offsets[b]![im]![k]!) offsets[a]![ip]![j]!
            if sgn (lenV[p]! - vv) (lenN[p]! + ve) (fun _ => cmp f c.imageBound (sub g.lengths[p]! (mkV ()))) ≤ 0 then
              cCode := cCode.set! ck 0
              continue
            if sgn (vv + lenV[m]!) (ve + lenN[m]!) (fun _ => cmp f c.imageBound (add (mkV ()) g.lengths[m]!)) ≤ 0 then
              cCode := cCode.set! ck 0
              continue
            let v := mkV ()
            -- interval mass min(ℓ_p, v+ℓ_m) - max(0, v), each choice decided the same way
            let right := add v g.lengths[m]!
            let r := if sgn (lenV[p]! - vv - lenV[m]!) (lenN[p]! + ve + lenN[m]!)
                (fun _ => cmp f c.imageBound (sub g.lengths[p]! right)) ≤ 0 then g.lengths[p]! else right
            let childMass := sub r (if sgn vv ve (fun _ => cmp f c.imageBound v) ≥ 0 then v else zero)
            if v.any (fun x => x.natAbs > f.offsetCap) then throw "positive child exceeds computed field cap"
            rowMass := add rowMass childMass
            if p == m && v == zero then
              if childMass != g.lengths[p]! then throw "coincidence does not remove one whole tile"
              children := children.push (j,k,2*p+1)
              cCode := cCode.set! ck (2*p+2); cMass := cMass.set! ck childMass
            else
              let key : Key := (p,m,v)
              let id := (ids[key]?).getD nodes.size
              if id == nodes.size then
                ids := ids.insert key id
                nodes := nodes.push key
              children := children.push (j,k,2*id)
              cCode := cCode.set! ck (2*id+1); cMass := cMass.set! ck childMass
        if children.isEmpty || rowMass != bm then throw "indexed row fails mass partition"
        rowPlus := rowPlus.push ip
        rowMinus := rowMinus.push im
        childStart := childStart.push childT.size
        for (j,k,code) in children do
          childJ := childJ.push j; childK := childK.push k; childT := childT.push code
    head := head+1
  rowStart := rowStart.push rowPlus.size
  childStart := childStart.push childT.size
  return { nodes, mass := masses, rowStart, rowPlus, rowMinus, childStart, childJ, childK, childT, seeds }

private def enabled (box : Box) (v : Key) (r : Row) : Bool :=
  box[v.1]!.contains r.plusChoice && box[v.2.1]!.contains r.minusChoice

/-- Is global row r of state s enabled by the box? -/
private def rowOn (graph : Graph) (box : Box) (s r : Nat) : Bool :=
  let (a,b,_) := graph.nodes[s]!
  box[a]!.contains graph.rowPlus[r]! && box[b]!.contains graph.rowMinus[r]!

private def accessible (graph : Graph) (box : Box) : Array Nat := Id.run do
  let mut work := graph.seeds
  let mut seen := Array.replicate graph.nodes.size false
  for i in work do seen := seen.set! i true
  let mut h := 0
  while h < work.size do
    let s := work[h]!
    for r in [graph.rowStart[s]!:graph.rowStart[s+1]!] do
      if rowOn graph box s r then
        for c in [graph.childStart[r]!:graph.childStart[r+1]!] do
          let code := graph.childT[c]!
          if code % 2 == 0 then
            let t := code / 2
            if !seen[t]! then
              seen := seen.set! t true
              work := work.push t
    h := h+1
  return work

private def allRows (graph : Graph) (box : Box) (s : Nat) (p : Row → Bool) : Bool :=
  (graph.rowsAt s).all fun row => !(enabled box graph.nodes[s]! row) || p row

/-- Produce a common finite-height ranking. Each available row must offer
one strictly lower child (or a whole coincident tile). Equivalently
rank(s) = 1 + max over enabled rows of (min over its children of their rank), a coincident child
counting 0 and an unranked one ∞. Ranks are assigned in increasing order by a worklist over
reverse edges (each row is satisfied by its first ranked child, a state is ranked when its last
row is), so the cost is linear in the box's edges. -/
private def grades (graph : Graph) (box : Box) (states : Array Nat) : Array Nat := Id.run do
  let n := graph.nodes.size
  let mut rank := Array.replicate n 0
  let mut inBox := Array.replicate n false
  for s in states do inBox := inBox.set! s true
  -- row slots of enabled rows; pending rows per state; reverse edges child -> row slot
  let mut slotState : Array Nat := #[]
  let mut slotDone : Array Bool := #[]
  let mut pending := Array.replicate n 0
  let mut rev : Array (Array Nat) := Array.replicate n #[]
  let mut ready : Array Nat := #[]   -- states all of whose rows hit a coincident tile
  for s in states do
    let mut open_ := 0
    for r in [graph.rowStart[s]!:graph.rowStart[s+1]!] do
      if rowOn graph box s r then
        let lo := graph.childStart[r]!
        let hi := graph.childStart[r+1]!
        let coin := (List.range (hi - lo)).any fun q => graph.childT[lo+q]! % 2 == 1
        if !coin then
          let slot := slotState.size
          slotState := slotState.push s
          slotDone := slotDone.push false
          open_ := open_ + 1
          for c in [lo:hi] do
            let t := graph.childT[c]! / 2
            if inBox[t]! then rev := rev.modify t (·.push slot)
    pending := pending.set! s open_
    if open_ == 0 then ready := ready.push s
  -- layer k holds the states of rank k; a state's rank is one more than the rank that closed its last row
  let mut layer := ready
  let mut k := 1
  while !layer.isEmpty && k ≤ states.size do
    for s in layer do rank := rank.set! s k
    let mut next : Array Nat := #[]
    for t in layer do
      for slot in rev[t]! do
        if !slotDone[slot]! then
          slotDone := slotDone.set! slot true
          let s := slotState[slot]!
          let p := pending[s]! - 1
          pending := pending.set! s p
          if p == 0 && rank[s]! == 0 then next := next.push s
    layer := next
    k := k + 1
  return rank

/-- Direct field check of the supersolution. This verifies the inequality
at every row independently of how the ranks were proposed. -/
private def checkPotential (c : Config) (f : Arithmetic) (g : Geometry) (graph : Graph)
    (box : Box) (states rank : Array Nat) : Except String (Nat × Nat × Nat) := do
  let L := c.imageBound
  let h := states.foldl (fun m s => max m rank[s]!) 0
  if states.isEmpty then return (0,0,0)
  if states.any (fun s => rank[s]! == 0) then throw "incomplete potential rank"
  let largest := g.lengths.foldl (fun m x => if cmp f L (sub x m) > 0 then x else m) g.lengths[0]!
  let smallest := (g.lengths ++ states.map (graph.mass[·]!)).foldl
    (fun m x => if cmp f L (sub x m) < 0 then x else m) largest
  if cmp f L smallest ≤ 0 then throw "nonpositive mass scale"
  let top := scale (Int.ofNat (L*(L+1)^h)) largest
  let mut B := 1
  while cmp f L (sub (scale (Int.ofNat B) smallest) top) < 0 do B := 2*B
  -- children of the box's states stay among them, so Q is needed only there
  let mut Q : Array IVec := Array.replicate graph.nodes.size #[]
  for s in states do
    Q := Q.set! s (sub (scale (Int.ofNat B) graph.mass[s]!) (scale (Int.ofNat (L*(L+1)^(h-rank[s]!))) largest))
  let mut checked := 0
  for s in states do
    if cmp f L Q[s]! < 0 then throw "negative trial potential"
    for r in [graph.rowStart[s]!:graph.rowStart[s+1]!] do
      if rowOn graph box s r then
        let mut sum := zeroV (f.polynomial.size-1)
        for c in [graph.childStart[r]!:graph.childStart[r+1]!] do
          let code := graph.childT[c]!
          if code % 2 == 0 then sum := add sum Q[code / 2]!
        if cmp f L (sub (beta f (sub Q[s]! graph.mass[s]!)) sum) < 0 then
          throw "one-sided Q(beta) row inequality failed"
        checked := checked+1
  return (h,B,checked)

private def resolution : Nat := 1048576
/-- grid weight of every child (meaningful for noncoincident children), aligned with childT -/
private abbrev Rates := Array Nat

/-- Integer lower grid for proposing a potential: rate = ⌊D·m_t / (β m_s)⌋ in
closed form. Each mass is evaluated once against fixed-point weights
⌊2^128 β^j⌋ (one exact bracket of β per field), and each rate is a single
integer division. The grid only proposes the trial; the certificate is
verified exactly on the full Q(β) rows. -/
private def rateTable (c : Config) (f : Arithmetic) (graph : Graph) : Rates := Id.run do
  let p := f.polynomial
  let d := p.size - 1
  let mut blo : Rat := 1
  let mut bhi : Rat := c.imageBound
  for _ in [0:140] do
    let mid := (blo + bhi) / 2
    if evalRat p mid < 0 then blo := mid else bhi := mid
  let fine : Array Int := (List.range d).toArray.map fun j => ((2 ^ 128 : Rat) * blo ^ j).floor
  let value (v : IVec) : Int := (Array.zip v fine).foldl (fun s t => s+t.1*t.2) 0
  let vals := graph.mass.map value
  let D : Int := resolution
  let mut out : Array Nat := Array.replicate graph.childT.size 0
  for s in [0:graph.nodes.size] do
    let den := value (beta f graph.mass[s]!)
    if den > 0 then
      for c in [graph.childStart[graph.rowStart[s]!]!:graph.childStart[graph.rowStart[s+1]!]!] do
        let code := graph.childT[c]!
        if code % 2 == 0 then
          out := out.set! c (min resolution (max 0 (D * vals[code / 2]! / den)).toNat)
  return out

private structure Dwell where
  bound : Nat
  iteration : Nat := 0
  drift : Nat := 0
  checked : Nat := 0
  /-- last iterate, for warm-starting a longer pass on the same box -/
  vec : Array Nat := #[]

/-- Right-preconditioned BiCGSTAB for (I - K) f = b, K given by sparse rows over positions.
Preconditioner: the lower triangle of I - K (one forward Gauss–Seidel substitution per
application). Unboxed `FloatArray` vectors updated in place; the convergence test is on the true
residual. -/
private def bicgstab (rowsK : Array (Array (Nat × Float))) (b0 x0 : Array Float) (maxIter : Nat) :
    Option (Array Float) := Id.run do
  let m := rowsK.size
  let zeros : FloatArray := ⟨Array.replicate m 0⟩
  let b : FloatArray := ⟨b0⟩
  let apply (v : FloatArray) : FloatArray := Id.run do
    let mut out := zeros
    for i in [0:m] do
      let mut acc := v[i]!
      for (j,k) in rowsK[i]! do acc := acc - k * v[j]!
      out := out.set! i acc
    return out
  -- forward substitution with the lower triangle (diagonal 1 - K_ii)
  let diag : FloatArray := ⟨(Array.range m).map fun i =>
    1 - rowsK[i]!.foldl (fun acc (j,k) => if j == i then acc + k else acc) 0⟩
  let precond (z : FloatArray) : FloatArray := Id.run do
    let mut y := zeros
    for i in [0:m] do
      let mut acc := z[i]!
      for (j,k) in rowsK[i]! do
        if j < i then acc := acc + k * y[j]!
      y := y.set! i (acc / diag[i]!)
    return y
  let dot (a c : FloatArray) : Float := Id.run do
    let mut acc := 0
    for i in [0:m] do acc := acc + a[i]! * c[i]!
    return acc
  if (Array.range m).any (fun i => !(diag[i]! > 0)) then return none
  let mut x : FloatArray := if x0.size == m then ⟨x0⟩ else zeros
  let ax := apply x
  let mut r := zeros
  for i in [0:m] do r := r.set! i (b[i]! - ax[i]!)
  let rhat := r
  let mut rho : Float := 1; let mut alpha : Float := 1; let mut omega : Float := 1
  let mut v := zeros
  let mut pv := zeros
  let norm0 := Float.sqrt (dot b b)
  if Float.sqrt (dot r r) < 1e-11 * norm0 then return some x.data
  for _ in [0:maxIter] do
    let rho1 := dot rhat r
    if rho1 == 0 then return none
    let beta := (rho1 / rho) * (alpha / omega)
    for i in [0:m] do pv := pv.set! i (r[i]! + beta * (pv[i]! - omega * v[i]!))
    let ph := precond pv
    v := apply ph
    let den := dot rhat v
    if den == 0 then return none
    alpha := rho1 / den
    -- s = r - α v (kept in r), h = x + α p̂ (kept in x)
    for i in [0:m] do
      r := r.set! i (r[i]! - alpha * v[i]!)
      x := x.set! i (x[i]! + alpha * ph[i]!)
    if Float.sqrt (dot r r) < 1e-11 * norm0 then return some x.data
    let sh := precond r
    let t := apply sh
    let tt := dot t t
    if tt == 0 then return none
    omega := dot t r / tt
    for i in [0:m] do
      x := x.set! i (x[i]! + omega * sh[i]!)
      r := r.set! i (r[i]! - omega * t[i]!)
    rho := rho1
    if Float.sqrt (dot r r) < 1e-11 * norm0 then return some x.data
  return none

/-- Solve (I - K) f = 1 through the condensation of K's graph. Tarjan (iterative) emits strongly
connected components sinks first; a component without a cycle is one exact back-substitution step,
f_q = 1 + Σ k f_j over already solved children; only cyclic components go to BiCGSTAB, with the
solved outside values moved to the right-hand side. -/
private def sccSolve (rowsK : Array (Array (Nat × Float))) (x0 : Array Float) (maxIter : Nat) :
    Option (Array Float) := Id.run do
  let m := rowsK.size
  let mut index : Array Nat := Array.replicate m 0      -- 0 = unvisited, else dfs number + 1
  let mut low : Array Nat := Array.replicate m 0
  let mut onStack : Array Bool := Array.replicate m false
  let mut stack : Array Nat := #[]
  let mut counter := 1
  let mut f : Array Float := Array.replicate m 0
  let mut solved : Array Bool := Array.replicate m false
  let mut compOf : Array Nat := Array.replicate m 0
  let mut compId := 0
  for root in [0:m] do
    if index[root]! != 0 then continue
    -- explicit dfs stack of (node, next child position)
    let mut work : Array (Nat × Nat) := #[(root, 0)]
    index := index.set! root counter; low := low.set! root counter; counter := counter + 1
    stack := stack.push root; onStack := onStack.set! root true
    while !work.isEmpty do
      let (v, i) := work.back!
      let row := rowsK[v]!
      if i < row.size then
        work := work.set! (work.size - 1) (v, i + 1)
        let w := row[i]!.1
        if index[w]! == 0 then
          index := index.set! w counter; low := low.set! w counter; counter := counter + 1
          stack := stack.push w; onStack := onStack.set! w true
          work := work.push (w, 0)
        else if onStack[w]! then
          low := low.set! v (min low[v]! index[w]!)
      else
        work := work.pop
        if !work.isEmpty then
          let (u, _) := work.back!
          low := low.set! u (min low[u]! low[v]!)
        if low[v]! == index[v]! then
          -- pop the component
          let mut comp : Array Nat := #[]
          let mut go := true
          while go do
            let w := stack.back!
            stack := stack.pop; onStack := onStack.set! w false
            comp := comp.push w
            compOf := compOf.set! w compId
            if w == v then go := false
          let selfLoop := comp.size == 1 && rowsK[v]!.any (·.1 == v)
          if comp.size == 1 && !selfLoop then
            f := f.set! v (1 + row.foldl (fun acc (j,k) => acc + k * f[j]!) 0)
          else
            -- local system on the component, solved outside values on the right
            let mut loc : Std.HashMap Nat Nat := {}
            for q in [0:comp.size] do loc := loc.insert comp[q]! q
            let sub : Array (Array (Nat × Float)) := comp.map fun q =>
              rowsK[q]!.filterMap fun (j,k) => (loc[j]?).map (·, k)
            let rhs : Array Float := comp.map fun q =>
              1 + rowsK[q]!.foldl (fun acc (j,k) => if loc.contains j then acc else acc + k * f[j]!) 0
            let guess : Array Float := if x0.size == m then comp.map (x0[·]!) else #[]
            let some y := bicgstab sub rhs guess maxIter | return none
            for q in [0:comp.size] do f := f.set! comp[q]! y[q]!
          for w in comp do solved := solved.set! w true
          compId := compId + 1
  return some f

/-- Dwell proposal by policy iteration: at every state take the enabled row with the largest
transfer under the current values (the worst completion of the box), solve that linear system
by BiCGSTAB, re-choose, until the policy is stable (≤ 8 rounds). Propose x = ⌈1.01·D·f⌉. Only a
proposal: the caller checks the drift over ALL enabled rows exactly and verifies the Q(β) rows. -/
private def krylovProposal (graph : Graph) (rates : Rates) (allowed : Array (Array Nat))
    (states : Array Nat) (nodes : Nat) (start : Array Nat := #[]) : Option (Array Nat) := Id.run do
  let m := states.size
  let linear := states.all fun s => allowed[s]!.size == 1
  -- a shared box gets a short budget: if its worst-case mix does not settle fast it is split
  let (rounds, maxIter) := if linear then (1, 600) else (3, 150)
  let mut pos : Array Nat := Array.replicate nodes m
  for i in [0:m] do pos := pos.set! states[i]! i
  let Df : Float := (resolution : Nat).toFloat
  -- sparse rows of every enabled (state, row), built once; slot i of state q is allowed[s][i]
  let sparse : Array (Array (Array (Nat × Float))) := (Array.range m).map fun q =>
    allowed[states[q]!]!.map fun r => Id.run do
      let mut row : Array (Nat × Float) := #[]
      for c in [graph.childStart[r]!:graph.childStart[r+1]!] do
        let code := graph.childT[c]!
        if code % 2 == 0 && pos[code / 2]! < m then row := row.push (pos[code / 2]!, rates[c]!.toFloat / Df)
      return row
  let value (f : Array Float) (q i : Nat) : Float :=
    sparse[q]![i]!.foldl (fun acc (j,k) => acc + k * f[j]!) 0
  -- initial policy: the first enabled row, or the best row under the warm start
  let warm : Array Float := if start.size == nodes then states.map fun s => start[s]!.toFloat else #[]
  -- policy entries are slots 0 ≤ i < allowed[s].size
  let mut policy : Array Nat := states.map fun _ => 0
  if warm.size == m then
    policy := (Array.range m).map fun q =>
      let s := states[q]!
      (List.range allowed[s]!.size).foldl (fun best i => if value warm q i > value warm q best then i else best) 0
  let mut f : Array Float := if warm.size == m then warm.map (· / (1.01 * Df)) else #[]
  for _ in [0:rounds] do
    let rowsK := (Array.range m).map fun q => sparse[q]![policy[q]!]!
    let some sol := sccSolve rowsK f maxIter | return none
    f := sol
    let next := (Array.range m).map fun q =>
      let s := states[q]!
      let cur := policy[q]!
      -- switch only on a strict improvement, so the policy cannot cycle on ties
      (List.range allowed[s]!.size).foldl (fun best i => if value f q i > value f q best + 1e-9 then i else best) cur
    if next == policy then break
    policy := next
  if f.size != m || f.any (fun z => !(z > 0) || z.isNaN || z.isInf) then return none
  let mut out : Array Nat := Array.replicate nodes 0
  for q in [0:m] do out := out.set! states[q]! (1.01 * Df * f[q]!).ceil.toUInt64.toNat
  return some out

/-- Positive dwell supersolutions for every completion of a shared box.
Iterate lower grid weights, upper-bound the defect with the upper grid,
then verify the chosen scaled trial on the original Q(beta) rows.
The already verified rank potential supplies a bound for every search budget. -/
private def improveDwell (c : Config) (f : Arithmetic) (graph : Graph) (rates : Rates)
    (box : Box) (states : Array Nat) (rankBound limit : Nat) (start : Array Nat := #[]) :
    Except String Dwell := do
  if states.isEmpty then return ⟨0,0,0,0,#[]⟩
  let D := resolution
  -- rows enabled by the box, for the box's states only
  let mut allowed : Array (Array Nat) := Array.replicate graph.nodes.size #[]
  for s in states do
    allowed := allowed.set! s ((Array.range (graph.rowStart[s+1]! - graph.rowStart[s]!)).filterMap fun i =>
      let r := graph.rowStart[s]! + i
      if rowOn graph box s r then some r else none)
  -- Σ over the noncoincident children of row r of (w + slack)·x_t
  let rowDot (r slack : Nat) (x : Array Nat) : Nat := Id.run do
    let mut acc := 0
    for c in [graph.childStart[r]!:graph.childStart[r+1]!] do
      let code := graph.childT[c]!
      if code % 2 == 0 then acc := acc + (rates[c]! + slack) * x[code / 2]!
    return acc
  let krylov := if limit > 32 then krylovProposal graph rates allowed states graph.nodes.size start else none
  let linear := states.all fun s => allowed[s]!.size == 1
  let mut x := match krylov with
    | some k => k
    | none => if start.size == graph.nodes.size then start else Array.replicate graph.nodes.size 0
  let mut best : Dwell := { bound := rankBound }
  let mut bestX := #[]
  let mut checkpoint := 1
  let mut lastValid := 0
  -- a converged Krylov proposal is checked as it stands (a sweep would erase its margin)
  -- a shared box whose solve failed gets only the short trial; it will be split
  let mut sweeps := if krylov.isNone && !linear then min limit 32 else limit
  if krylov.isSome then
    let mut drift := D * x[states[0]!]!
    let mut xmax := 0
    for s in states do
      xmax := max xmax x[s]!
      for r in allowed[s]! do
        drift := min drift (D*x[s]! - rowDot r 2 x)
    if drift > 0 then
      best := { bound := (D*xmax + drift - 1) / drift, iteration := 1, drift := drift }
      bestX := x
      sweeps := 0
    else
      x := if start.size == graph.nodes.size then start else Array.replicate graph.nodes.size 0
  for k in [1:sweeps+1] do
    -- Gauss–Seidel in reverse discovery order: children (found later) are updated
    -- before their parents, so parents see this sweep's values
    let mut stable := true
    for s in states.reverse do
      let mut high := 0
      for r in allowed[s]! do
        high := max high (rowDot r 0 x)
      let v := D + high / D
      if v != x[s]! then stable := false
      x := x.set! s v
    if k == checkpoint || stable || k == limit then
      checkpoint := checkpoint * 2
      let mut drift := D * x[states[0]!]!
      let mut xmax := 0
      for s in states do
        xmax := max xmax x[s]!
        for r in allowed[s]! do
          -- the closed-form grid is within one unit of the true rate: w+2 bounds it above
          drift := min drift (D*x[s]! - rowDot r 2 x)
      let mut plateau := false
      if drift > 0 then
        let B := (D*xmax + drift - 1) / drift
        -- stop once a doubling of the iteration count improves the bound by < 1%
        if lastValid > 0 && 100 * B ≥ 99 * lastValid then plateau := true
        lastValid := B
        if best.bound == 0 || B < best.bound then
          best := { bound := B, iteration := k, drift := drift }
          bestX := x
      if plateau then break
    if stable then break
  if best.iteration == 0 then return { best with vec := x }
  -- Q_s = m_s D x_s / drift. Clear the same positive denominator at
  -- every occurrence, including the parent. Check the upper bound as well.
  -- Children of the box's states stay among them, so Q is needed only there.
  let mut Q : Array IVec := Array.replicate graph.nodes.size #[]
  for s in states do Q := Q.set! s (scale (D*bestX[s]!) graph.mass[s]!)
  let mut checked := 0
  for s in states do
    if D*bestX[s]! > best.bound*best.drift then throw "dwell upper bound failed"
    let parent := beta f (sub Q[s]! (scale best.drift graph.mass[s]!))
    for r in allowed[s]! do
      let mut acc := zeroV graph.mass[s]!.size
      for c in [graph.childStart[r]!:graph.childStart[r+1]!] do
        let code := graph.childT[c]!
        if code % 2 == 0 then acc := add acc Q[code / 2]!
      if cmp f c.imageBound (sub parent acc) < 0 then throw "physical dwell row verification failed"
      checked := checked+1
  return { best with checked := checked, vec := x }

/-- Independent lower construction. A closed set is contained in every
completion, and each allowed row along the approach has a way into it. -/
private def closedCover (graph : Graph) (box : Box) (states : Array Nat) : Option (Array Nat × Nat) := Id.run do
  let mut safe := Array.replicate graph.nodes.size false
  for s in states do safe := safe.set! s true
  for _ in [0:states.size] do
    let old := safe
    for s in states do
      if old[s]! then safe := safe.set! s (allRows graph box s fun row =>
        row.children.all fun (_,_,target) => match target with | .coin _ => false | .nc t => old[t]!)
    if safe == old then break
  let core := states.filter (safe[·]!)
  if core.isEmpty then return none
  for s in core do
    if !allRows graph box s (fun row => row.children.all fun (_,_,target) =>
      match target with | .coin _ => false | .nc t => safe[t]!) then return none
  let mut access := safe
  for k in [0:states.size+1] do
    if graph.seeds.any (access[·]!) then return some (core,k)
    let old := access
    for s in states do
      if !old[s]! then access := access.set! s (allRows graph box s fun row =>
        row.children.any fun (_,_,target) => match target with | .coin _ => false | .nc t => old[t]!)
    if old == access then break
  return none

/-- Decide whether some common power contains every ordered pair. Repeated
Boolean supports terminate the test with the exact answer. -/
def primitive (rows : Array Nat) : Bool := Id.run do
  let n := rows.size
  let full := (1 <<< n)-1
  let mut power := rows
  let mut seen : Std.HashSet (Array Nat) := {}
  while !seen.contains power do
    if power.all (· == full) then return true
    if power.contains 0 then return false
    seen := seen.insert power
    power := power.map fun mask => (Array.range n).foldl (fun out j =>
      if (mask >>> j) % 2 == 1 then out ||| rows[j]! else out) 0
  return false

/-- The cofactor column of n-1 length equations. Only prefix-free integer
demand counts are selected. The omitted original row is never an input.
All matching word choices are recovered after the ray is found. -/
def cofactorGeometries (c : Config) (f : Arithmetic) : Except String (Array Geometry) := do
  let n := c.alphabet
  let L := c.imageBound
  let d := f.polynomial.size-1
  if n < 2 || d == 0 || c.arityProfile.size != n then throw "invalid cofactor geometry dimensions"
  let zero := zeroV d
  let one := zero.set! 0 1
  let bet := beta f one
  let choices := c.arityProfile.map (weakCompositions n)
  let words := c.arityProfile.map (wordsOfLength n)
  let perms := BlindOutcomeLedger.permutations (n-1) (List.range (n-1))
  let terms := perms.map fun perm =>
    let inversions := (List.range perm.size).foldl (fun k i => k +
      ((List.range i).filter fun j => perm[j]! > perm[i]!).length) 0
    (perm, inversions % 2 == 1)
  let mut output : Array Geometry := #[]
  for omittedParent in [0:n] do
    let parents := (Array.range n).filter (· != omittedParent)
    let count := parents.foldl (fun z a => z*choices[a]!.size) 1
    for code in [0:count] do
      let mut index := code
      let mut rows : Array (Array IVec) := #[]
      for a in parents do
        let rad := choices[a]!.size
        let counts := choices[a]![index % rad]!
        index := index / rad
        rows := rows.push ((Array.range n).map fun b =>
          sub (if a == b then bet else zero) (scale counts[b]! one))
      let mut ray := #[]
      for omitCol in [0:n] do
        let cols := (Array.range n).filter (· != omitCol)
        let mut entry := zero
        for (perm,negative) in terms do
          let mut prod := one
          for j in [0:parents.size] do
            let factor := rows[j]![cols[perm[j]!]!]!
            if factor == zero then
              prod := zero
              break
            prod := mulField f prod factor
          entry := if negative then sub entry prod else add entry prod
        ray := ray.push (if (omittedParent + omitCol) % 2 == 0 then entry else scale (-1) entry)
      if cmp f L ray[0]! < 0 then ray := ray.map (scale (-1))
      if ray.any (fun v => cmp f L v ≤ 0) then continue
      if !(Array.range n).all (fun i => (Array.range i).all fun j =>
          c.arityProfile[i]! != c.arityProfile[j]! || cmp f L (sub ray[i]! ray[j]!) ≥ 0) then continue
      let content : Nat := ray.foldl (fun g v => v.foldl (fun a z => Nat.gcd a z.natAbs) g) 0
      if content > 1 then ray := ray.map (fun v => v.map (· / (content : Int)))
      if output.any (fun g => (Array.range n).all fun i =>
          mulField f ray[i]! g.lengths[0]! == mulField f g.lengths[i]! ray[0]!) then continue
      let opts := (Array.range n).map fun a => words[a]!.filter fun w =>
        w.foldl (fun v b => add v ray[b]!) zero == beta f ray[a]!
      if opts.any Array.isEmpty then continue
      let support := opts.map fun ws => ws.foldl (fun bits w =>
        w.foldl (fun m b => m ||| (1 <<< b)) bits) 0
      if primitive support then output := output.push ⟨ray,opts⟩
  return output

private def adjacencyBounds (g : Geometry) (box : Box) : Array Nat × Array Nat := Id.run do
  let mut lower := #[]
  let mut upper := #[]
  for a in [0:box.size] do
    let masks := box[a]!.map fun i => g.words[a]![i]!.foldl (fun m b => m ||| (1 <<< b)) 0
    lower := lower.push (masks.foldl (· &&& ·) masks[0]!)
    upper := upper.push (masks.foldl (· ||| ·) 0)
  return (lower,upper)

structure Result where
  escape : Nat := 0
  closed : Nat := 0
  invalid : Nat := 0
  trialCap : Nat := 0
  rankCap : Nat := 0
  checkedRows : Nat := 0
  sharedEscape : Nat := 0
  sharedClosed : Nat := 0
  directEscape : Nat := 0
  leaves : Array Json := #[]
  deriving ToJson

/-- Sign weights w_j = ⌊2^128 β_hi^j⌋ from an exact bracket β ∈ [β_lo, β_hi] of width 2^-150.
Then w_j ≤ 2^128 β_hi^j < 2^128 β^j + 1/100 and w_j > 2^128 β_hi^j - 1 ≥ 2^128 β^j - 1, so
|w_j - 2^128 β^j| ≤ 1: the error bound `cmp` uses for `signWeights` holds, and almost every
comparison is decided by one dot product instead of rational bisection. -/
private def fineArithmetic (c : Config) (f : Arithmetic) : Arithmetic :=
  { f with fineWeights := fineWeightsOf c f }

/-- Every split is disjoint and fixes the same original control everywhere.
Source multiplicity at a leaf is the product of its local domain sizes. -/
def certify (c : Config) (f0 : Arithmetic) (g : Geometry) : Except String Result := do
  let f := fineArithmetic c f0
  let graph ← makeGraph c f g
  let rates := rateTable c f graph
  let initial := g.words.map fun opts => Array.range opts.size
  -- each pending box carries its parent's last dwell iterate as a warm start
  let mut pending : Array (Box × Array Nat) := #[(initial, #[])]
  let mut result : Result := {}
  -- latest solved iterate in this cell: neighbouring boxes differ in one image choice
  let mut lastVec : Array Nat := #[]
  while !pending.isEmpty do
    let (box, warm0) := pending.back!
    pending := pending.pop
    let warm := if warm0.isEmpty then lastVec else warm0
    let mass := box.foldl (fun p opts => p*opts.size) 1
    let (lower,upper) := adjacencyBounds g box
    if !primitive upper then
      result := { result with invalid := result.invalid + mass }
      continue
    if primitive lower then
      let states := accessible graph box
      -- This first positive-mass trial sees only the indexed rows of the
      -- shared box. It runs before either escape ranking or NC construction.
      -- a singleton box cannot split: its linear dwell system goes straight to the Krylov solve
      -- singletons: warm-started Krylov solve; shared boxes: the short trial (their worst-case
      -- mixes rarely settle, and an uncertified shared box is split)
      let direct ← improveDwell c f graph rates box states 0
        (if mass == 1 then min 4096 (max 128 (4*states.size)) else 32) warm
      let rank := grades graph box states
      let rankComplete := states.all (fun s => rank[s]! > 0)
      if direct.drift > 0 || rankComplete then
        if !rankComplete then throw "verified physical escape contradicts the independent rank pass"
        -- A shared box takes the worst row at every state, which can mix rows
        -- of different completions into a slower policy than any of them.
        -- Split it, before the long dwell pass, unless the direct trial is already
        -- small; leaves stay disjoint.
        let splittable := (Array.range box.size).find? (fun a => box[a]!.size > 1)
        if mass > 1 && splittable.isSome &&
            (direct.drift == 0 || direct.bound > 4 * states.size || direct.bound > 500) then
          let a := splittable.get!
          for i in box[a]! do pending := pending.push (box.set! a #[i], direct.vec)
          continue
        let (height,rankBound,checked) ← checkPotential c f g graph box states rank
        -- Only large heights move the certified depth: tighten (warm-started from
        -- the direct iterate) only when the direct trial failed or is above 64.
        let limit := min 4096 (max 128 (4*states.size))
        let best ← if direct.drift > 0 && (direct.bound ≤ 64 || mass == 1) then pure direct
          else improveDwell c f graph rates box states rankBound limit direct.vec
        let dwell := if direct.drift > 0 && direct.bound ≤ best.bound then direct else best
        lastVec := best.vec
        let record := Json.mkObj [("type","escape"),("box",toJson box),("completions",toJson mass),
          ("height",toJson height),("rankUpperBound",toJson rankBound),("potentialUpperBound",toJson dwell.bound),
          ("directDwellBeforeRank",toJson (direct.drift != 0)),("directTrialBound",toJson direct.bound),
          ("dwellIterations",toJson dwell.iteration),("driftNumerator",toJson dwell.drift),
          ("checkedRankRows",toJson checked),("checkedDwellRows",toJson dwell.checked),
          ("states",toJson states.size)]
        result := { result with
          escape := result.escape + mass
          checkedRows := result.checkedRows + checked + dwell.checked
          trialCap := result.trialCap + mass*dwell.bound
          rankCap := result.rankCap + mass*rankBound
          sharedEscape := result.sharedEscape + (if mass>1 then mass else 0)
          directEscape := result.directEscape + (if direct.drift>0 then mass else 0)
          leaves := result.leaves.push record }
        continue
      if let some (core,depth) := closedCover graph box states then
        let record := Json.mkObj [("type","closed"),("box",toJson box),("completions",toJson mass),
          ("closedStates",toJson core),("accessDepth",toJson depth)]
        result := { result with
          closed := result.closed + mass
          sharedClosed := result.sharedClosed + (if mass>1 then mass else 0)
          leaves := result.leaves.push record }
        continue
    let some a := (Array.range box.size).find? (fun a => box[a]!.size > 1) |
      throw "no certificate on a singleton box"
    for i in box[a]! do pending := pending.push (box.set! a #[i], warm)
  if result.escape + result.closed + result.invalid != initial.foldl (fun z b => z*b.size) 1 then
    throw "source partition failed"
  return result

/-- Diagnostic: the phases of `certify` with wall-clock times (ms), same box
schedule. Used only under BLIND_PROFILE; it produces no certificate. -/
def certifyTimed (c : Config) (f0 : Arithmetic) (g : Geometry) : IO String := do
  let f := fineArithmetic c f0
  let force (n : Nat) : IO Unit := if n == 0xFFFFFFFFFFFF then IO.println "" else pure ()
  let t0 ← IO.monoMsNow
  let graph ← IO.ofExcept (makeGraph c f g)
  force graph.nodes.size
  let t1 ← IO.monoMsNow
  IO.eprintln s!"  graph nodes={graph.nodes.size} rows={graph.rowPlus.size} children={graph.childT.size} ms={t1-t0}"
  let rates := rateTable c f graph
  force rates.size
  let t2 ← IO.monoMsNow
  IO.eprintln s!"  rates ms={t2-t1}"
  let mut tAcc := 0; let mut tDirect := 0; let mut tGrades := 0; let mut tCheck := 0; let mut tBest := 0
  let mut tCover := 0; let mut boxes := 0; let mut bestIters := 0; let mut maxStates := 0; let mut maxH := 0
  let initial := g.words.map fun opts => Array.range opts.size
  let mut pending : Array (Box × Array Nat) := #[(initial, #[])]
  let mut lastVec : Array Nat := #[]
  while !pending.isEmpty do
    let (box, warm0) := pending.back!
    pending := pending.pop
    let warm := if warm0.isEmpty then lastVec else warm0
    boxes := boxes + 1
    let mass := box.foldl (fun p opts => p*opts.size) 1
    let (lower,upper) := adjacencyBounds g box
    if !primitive upper then continue
    if primitive lower then
      let a0 ← IO.monoMsNow
      let states := accessible graph box
      force states.size
      maxStates := max maxStates states.size
      let a1 ← IO.monoMsNow
      if mass == 1 then
        let k0 ← IO.monoMsNow
        let mut allowedT : Array (Array Nat) := Array.replicate graph.nodes.size #[]
        for s in states do
          allowedT := allowedT.set! s ((Array.range (graph.rowStart[s+1]! - graph.rowStart[s]!)).filterMap fun i =>
            let r := graph.rowStart[s]! + i
            if rowOn graph box s r then some r else none)
        let k1 ← IO.monoMsNow
        let kp := krylovProposal graph rates allowedT states graph.nodes.size warm
        force (match kp with | some v => v.size | none => 0)
        let k2 ← IO.monoMsNow
        IO.eprintln s!"    krylov states={states.size} allowed={k1-k0}ms proposal={k2-k1}ms ok={kp.isSome}"
      let direct ← IO.ofExcept (improveDwell c f graph rates box states 0
        (if mass == 1 then min 4096 (max 128 (4*states.size)) else 32) warm)
      force direct.bound
      let a2 ← IO.monoMsNow
      IO.eprintln s!"  direct mass={mass} states={states.size} ms={a2-a1} it={direct.iteration} T={direct.bound} drift={direct.drift}"
      let rank := grades graph box states
      let rankComplete := states.all (fun s => rank[s]! > 0)
      force (if rankComplete then 1 else 2)
      let a3 ← IO.monoMsNow
      tAcc := tAcc + (a1 - a0); tDirect := tDirect + (a2 - a1); tGrades := tGrades + (a3 - a2)
      if direct.drift > 0 || rankComplete then
        let splittable := (Array.range box.size).find? (fun a => box[a]!.size > 1)
        if mass > 1 && splittable.isSome &&
            (direct.drift == 0 || direct.bound > 4 * states.size || direct.bound > 500) then
          let a := splittable.get!
          for i in box[a]! do pending := pending.push (box.set! a #[i], direct.vec)
          continue
        let (height,rankBound,_) ← IO.ofExcept (checkPotential c f g graph box states rank)
        force rankBound
        maxH := max maxH height
        let a4 ← IO.monoMsNow
        let limit := min 4096 (max 128 (4*states.size))
        let best ← if direct.drift > 0 && (direct.bound ≤ 64 || mass == 1) then pure direct
          else IO.ofExcept (improveDwell c f graph rates box states rankBound limit direct.vec)
        force best.bound
        let a5 ← IO.monoMsNow
        tCheck := tCheck + (a4 - a3); tBest := tBest + (a5 - a4); bestIters := max bestIters best.iteration
        IO.eprintln s!"  box mass={mass} states={states.size} ms: accessible={a1-a0} direct={a2-a1} (it {direct.iteration}, T {direct.bound}) grades={a3-a2} check={a4-a3} best={a5-a4} (it {best.iteration}, T {best.bound})"
        lastVec := best.vec
        continue
      let a6 ← IO.monoMsNow
      let cover := closedCover graph box states
      force (if cover.isSome then 1 else 2)
      let a7 ← IO.monoMsNow
      tCover := tCover + (a7 - a6)
      if cover.isSome then continue
    let some a := (Array.range box.size).find? (fun a => box[a]!.size > 1) | throw (IO.userError "singleton")
    for i in box[a]! do pending := pending.push (box.set! a #[i], warm)
  return s!"nodes={graph.nodes.size} boxes={boxes} maxStates={maxStates} maxHeight={maxH} bestIters={bestIters} ms: graph={t1-t0} rates={t2-t1} accessible={tAcc} direct={tDirect} grades={tGrades} checkPotential={tCheck} bestDwell={tBest} closedCover={tCover}"

/-- A geometry orbit restores the labelled multiplicity of its ordered
arity/length representative. A positive ray fixed by a finite permutation
has scale one. -/
def labelMultiplier (c : Config) (g : Geometry) : Nat := Id.run do
  let mut stabilizer := 1
  for a in [0:c.alphabet] do
    stabilizer := stabilizer * (1 + ((List.range a).filter (fun b =>
      c.arityProfile[b]! == c.arityProfile[a]! && g.lengths[b]! == g.lengths[a]!)).length)
  return (List.range c.alphabet).foldl (fun z i => z*(i+1)) 1 / stabilizer

end PisotSpec.BlindMassBudget
