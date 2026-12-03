import Foundations.Substitutions.Dynamics.BlindFiniteCounting

/-! Blind path constraints for correlated NC families. The original field
rows supply only word options and indexed overlap geometry. Owner columns
are read from those options after constructing the root predicates. -/
namespace PisotSpec.BlindHistoryFamilies
open Lean BlindTrapConstructor BlindFieldTrapConstructor BlindFiniteTrapConstructor
open BlindFiniteCounting

/-- A pattern is one mixed-radix natural: digit a ∈ 0..|options a| (zero is free, i+1 fixes option i). -/
private abbrev Pattern := Nat
private structure History where
  fixed : Pattern
  depth : Nat
  deriving Inhabited

/-- radices and place values of the pattern code of one geometry -/
private structure Rx where
  radix : Array Nat
  place : Array Nat

private def rxOf (g : Geometry) : Rx :=
  let radix := g.words.map (·.size + 1)
  ⟨radix, (Array.range radix.size).map fun a => (List.range a).foldl (fun z b => z * radix[b]!) 1⟩

private def dig (R : Rx) (c a : Nat) : Nat := (c / R.place[a]!) % R.radix[a]!

private def decodeP (R : Rx) (c : Nat) : Array Nat := (Array.range R.radix.size).map (dig R c)

private def impose (R : Rx) (p : Pattern) (a i size : Nat) : Option Pattern :=
  let d := dig R p a
  if size == 1 || d == i+1 then some p
  else if d == 0 then some (p + (i+1) * R.place[a]!) else none

private structure Arc where
  target : Nat
  a : Nat
  i : Nat
  b : Nat
  j : Nat
  deriving Inhabited, BEq, Hashable

private def imposeArc (g : Geometry) (R : Rx) (p : Pattern) (e : Arc) : Option Pattern := do
  let q ← impose R p e.a e.i g.words[e.a]!.size
  impose R q e.b e.j g.words[e.b]!.size

/-- Minimal patterns reachable at each state. Patterns are processed in order of the number of
fixed controls; imposing an arc never frees a control, so every strictly broader pattern at a state is
stored before a narrower one is examined. Subsumption is an exact lookup of the ≤ 2^k sub-patterns of a
k-control pattern. Memory-lean: a pattern is one mixed-radix natural (digit a ∈ 0..|options a|), queues are
flat arrays of naturals, and (state, pattern) pairs are queued at most once, with a subsumption filter at push
time; the test at pop time remains the authoritative one. -/
private def saturate (g : Geometry) (edges : Array (Array Arc)) (initial : Array (Nat × History)) :
    Array (Array History) := Id.run do
  let n := g.words.size
  let R := rxOf g
  let radix := R.radix
  let place := R.place
  let space := radix.foldl (· * ·) 1
  let fixedCount (c : Nat) : Nat := (List.range n).foldl (fun z a => if (c / place[a]!) % radix[a]! > 0 then z+1 else z) 0
  let mut stored : Array (Std.HashSet Nat) := Array.replicate edges.size {}
  let mut out : Array (Array (Nat × Nat)) := Array.replicate edges.size #[]
  let mut queued : Std.HashSet Nat := {}
  let mut bS : Array (Array Nat) := Array.replicate (n+1) #[]
  let mut bC : Array (Array Nat) := Array.replicate (n+1) #[]
  let mut bD : Array (Array Nat) := Array.replicate (n+1) #[]
  -- is pattern c, or a broader one, stored at state s?
  let covered (stored : Array (Std.HashSet Nat)) (s c : Nat) : Bool := Id.run do
    let fixedAt := (Array.range n).filter fun a => (c / place[a]!) % radix[a]! > 0
    for mask in [0:2^fixedAt.size] do
      let mut sub := 0
      for t in [0:fixedAt.size] do
        if (mask >>> t) % 2 == 1 then
          let a := fixedAt[t]!
          sub := sub + ((c / place[a]!) % radix[a]!) * place[a]!
      if stored[s]!.contains sub then return true
    return false
  for (s,h) in initial do
    let c := h.fixed
    let k := fixedCount c
    if !queued.contains (s * space + c) then
      queued := queued.insert (s * space + c)
      bS := bS.modify k (·.push s); bC := bC.modify k (·.push c); bD := bD.modify k (·.push h.depth)
  for k in [0:n+1] do
    let mut front := 0
    while front < bS[k]!.size do
      let s := bS[k]![front]!; let c := bC[k]![front]!; let dep := bD[k]![front]!
      front := front+1
      if covered stored s c then continue
      stored := stored.modify s (·.insert c)
      out := out.modify s (·.push (c, dep))
      for e in edges[s]! do
        if let some c' := imposeArc g R c e then
          let key := e.target * space + c'
          if queued.contains key || covered stored e.target c' then continue
          queued := queued.insert key
          let k' := fixedCount c'
          bS := bS.modify k' (·.push e.target); bC := bC.modify k' (·.push c'); bD := bD.modify k' (·.push (dep+1))
    -- this bucket is done: release it
    bS := bS.set! k #[]; bC := bC.set! k #[]; bD := bD.set! k #[]
  return out.map (·.map fun (c, dep) => ⟨c, dep⟩)

/-- the arcs of the overlap graph (forward, backward) and the guards of rows with a coincident child -/
private def arcs (graph : BlindMassBudget.Graph) :
    Array (Array Arc) × Array (Array Arc) × Array Arc := Id.run do
  let mut forward := Array.replicate graph.nodes.size #[]
  let mut back := Array.replicate graph.nodes.size #[]
  let mut exits := #[]
  for s in [0:graph.nodes.size] do
    let (a,b,_) := graph.nodes[s]!
    for row in graph.rowsAt s do
      -- Multiplicity remains on the indexed geometry. Repeated edges with
      -- the same guard and target define the same existential history.
      let mut seen : Std.HashSet Nat := {}
      let mut coin := false
      for (_,_,child) in row.children do
        match child with
        | .coin _ => coin := true
        | .nc t =>
          if !seen.contains t then
            seen := seen.insert t
            forward := forward.modify s (·.push ⟨t,a,row.plusChoice,b,row.minusChoice⟩)
            back := back.modify t (·.push ⟨s,a,row.plusChoice,b,row.minusChoice⟩)
      if coin then exits := exits.push ⟨s,a,row.plusChoice,b,row.minusChoice⟩
  return (forward, back, exits)

private def historyFn (R : Rx) (lits : Array (Array Nat)) (h : History) : StateM Diagram Nat := do
  let mut x := 1
  for a in [0:R.radix.size] do
    let v := dig R h.fixed a
    if v > 0 then x ← combine true x lits[a]![v-1]!
  return x

private def historyUnion (R : Rx) (lits : Array (Array Nat)) (hs : Array History) : StateM Diagram Nat := do
  let mut u := 0
  for h in hs do u ← combine false u (← historyFn R lits h)
  return u

private structure Owner where
  columns : Array (Array Nat)
  choices : Nat
  deriving Inhabited

/-- Group available images by their actual Parikh columns. A primitive
domain mask is calculated only from these shared original controls. -/
private def ownerGroups (g : Geometry) (lits : Array (Array Nat)) : StateM Diagram (Array Owner) := do
  let n := g.words.size
  let mut groups := #[Owner.mk #[] 1]
  for a in [0:n] do
    let mut hist : Std.HashMap (Array Nat) Nat := {}
    for i in [0:g.words[a]!.size] do
      let col := g.words[a]![i]!.foldl (fun v b => v.modify b (·+1)) (Array.replicate n 0)
      hist := hist.insert col (← combine false (hist.getD col 0) lits[a]![i]!)
    let mut next := #[]
    for group in groups do
      for (col,guard) in hist.toArray do
        next := next.push ⟨group.columns.push col,← combine true group.choices guard⟩
    groups := next
  return groups.filter fun owner => BlindMassBudget.primitive (owner.columns.map fun col =>
    (Array.range n).foldl (fun mask b => if col[b]! > 0 then mask ||| (1 <<< b) else mask) 0)

private def marginalBox (group : Nat) (lits : Array (Array Nat)) :
    StateM Diagram (Array (Array Nat) × Nat) := do
  let mut box := #[]
  let mut guard := 1
  for row in lits do
    let mut allowed := #[]
    let mut rowGuard := 0
    for i in [0:row.size] do
      if (← combine true group row[i]!) != 0 then
        allowed := allowed.push i
        rowGuard ← combine false rowGuard row[i]!
    box := box.push allowed
    guard ← combine true guard rowGuard
  return (box,guard)

/-- Recover an actual occurrence-index path using exactly the retained
history requirements. The graph supplies original row and occurrence IDs. -/
private def indexedOpening (g : Geometry) (graph : BlindMassBudget.Graph) (root : Nat) (h : History) :
    Option (Array Json) := Id.run do
  let mut queue := #[root]
  let mut head := 0
  let mut seen := Array.replicate graph.nodes.size false
  seen := seen.set! root true
  let mut prev : Std.HashMap Nat (Nat × Json) := {}
  while head < queue.size do
    let s := queue[head]!
    head := head+1
    let (a,b,u) := graph.nodes[s]!
    for row in graph.rowsAt s do
      if (g.words[a]!.size>1 && dig (rxOf g) h.fixed a != row.plusChoice+1) ||
         (g.words[b]!.size>1 && dig (rxOf g) h.fixed b != row.minusChoice+1) then continue
      for (j,k,child) in row.children do
        let hop := Json.mkObj [("from",toJson (a,b,u)),("options",toJson (row.plusChoice,row.minusChoice)),
          ("occurrences",toJson (j,k)),("to",match child with
            | .nc t => toJson graph.nodes[t]!
            | .coin z => toJson (z,z,Array.replicate u.size (0 : Int)))]
        match child with
        | .coin _ =>
          let mut path := #[hop]
          let mut cur := s
          while cur != root do
            let some (p,step) := prev[cur]? | return none
            path := path.push step
            cur := p
          return some path.reverse
        | .nc t =>
          if !seen[t]! then
            seen := seen.set! t true
            prev := prev.insert t (s,hop)
            queue := queue.push t
  return none

/-- shortest path from `root` to a coincidence using only rows of the concrete source `choice`; returns the
indexed path and the pattern of the controls it actually uses (zero free, i+1 fixes option i) -/
private def openingPath (g : Geometry) (graph : BlindMassBudget.Graph) (root : Nat) (choice : Array Nat) :
    Option (Array Json × Array Nat) := Id.run do
  let n := g.words.size
  let mut queue := #[root]
  let mut head := 0
  let mut seen := Array.replicate graph.nodes.size false
  seen := seen.set! root true
  let mut prev : Std.HashMap Nat (Nat × Json × (Nat × Nat × Nat × Nat)) := {}
  while head < queue.size do
    let s := queue[head]!
    head := head+1
    let (a,b,u) := graph.nodes[s]!
    for row in graph.rowsAt s do
      if (g.words[a]!.size>1 && choice[a]! != row.plusChoice) ||
         (g.words[b]!.size>1 && choice[b]! != row.minusChoice) then continue
      let use := (a, row.plusChoice, b, row.minusChoice)
      for (j,k,child) in row.children do
        let hop := Json.mkObj [("from",toJson (a,b,u)),("options",toJson (row.plusChoice,row.minusChoice)),
          ("occurrences",toJson (j,k)),("to",match child with
            | .nc t => toJson graph.nodes[t]!
            | .coin z => toJson (z,z,Array.replicate u.size (0 : Int)))]
        match child with
        | .coin _ =>
          let mut path := #[hop]
          let mut uses := #[use]
          let mut cur := s
          while cur != root do
            let some (p,step,us) := prev[cur]? | return none
            path := path.push step
            uses := uses.push us
            cur := p
          let mut fixed : Array Nat := Array.replicate n 0
          for (a', i, b', j') in uses do
            if g.words[a']!.size > 1 then fixed := fixed.set! a' (i+1)
            if g.words[b']!.size > 1 then fixed := fixed.set! b' (j'+1)
          return some (path.reverse, fixed)
        | .nc t =>
          if !seen[t]! then
            seen := seen.set! t true
            prev := prev.insert t (s,hop,use)
            queue := queue.push t
  return none

private def oneSource (guard : Nat) (lits : Array (Array Nat)) : StateM Diagram (Array Nat) := do
  let mut partialMask := guard
  let mut chosen := #[]
  for row in lits do
    for i in [0:row.size] do
      let next ← combine true partialMask row[i]!
      if next != 0 then
        chosen := chosen.push i
        partialMask := next
        break
  return chosen

/-- Actual return admission at depth `k` (the convention of `admittedWinning`): all four occurrences
lie in one root supertile σ^k(r) under one consistent source choice; tile a at P_a, tile b at P_b and a
same-label return c at Q, c at Q + y license the overlap (a, b, P_b − P_a − y). Returns the licensed overlap
states with the cube (partial choice: −1 free) under which each is licensed. -/
def licensedCubes (c : Config) (f : Arithmetic) (g : Geometry) (k : Nat) : Array (BlindMassBudget.Key × Array Int × Json) := Id.run do
  let n := g.words.size
  let d := f.polynomial.size - 1
  let zero := BlindMassBudget.zeroVec d
  let W := BlindMassBudget.fineWeightsOf c f
  let val (v : IVec) : Int := (Array.zip v W).foldl (fun s t => s+t.1*t.2) 0
  let nrm (v : IVec) : Int := v.foldl (fun s z => s + z.natAbs) 0
  let sgn (xv xe : Int) (exact : Unit → Int) : Int := if xv > xe then 1 else if xv < -xe then -1 else exact ()
  let offsets := g.words.map fun ws => ws.map fun w => w.foldl
    (fun (s : Array IVec × IVec) b => (s.1.push s.2, add s.2 g.lengths[b]!)) (#[],zero) |>.1
  let union (x y : Array Int) : Option (Array Int) := Id.run do
    let mut out := x
    for a in [0:n] do
      if y[a]! >= 0 then
        if out[a]! < 0 then out := out.set! a y[a]!
        else if out[a]! != y[a]! then return none
    return some out
  let mut seen : Std.HashSet String := {}
  let mut result : Array (BlindMassBudget.Key × Array Int × Json) := #[]
  for root in [0:n] do
    -- leaves: (label, position, cube), deduplicated
    let mut leaves : Array (Nat × IVec × Array Int) := #[(root, zero, Array.replicate n (-1))]
    for _ in [0:k] do
      let mut next : Array (Nat × IVec × Array Int) := #[]
      let mut keys : Std.HashSet String := {}
      for (lab, pos, cube) in leaves do
        for i in [0:g.words[lab]!.size] do
          if cube[lab]! >= 0 && cube[lab]! != (i : Int) then continue
          let cube' := if g.words[lab]!.size > 1 then cube.set! lab (i : Int) else cube
          let w := g.words[lab]![i]!
          for j in [0:w.size] do
            let leaf := (w[j]!, add (beta f pos) offsets[lab]![i]![j]!, cube')
            let key := (toJson leaf).compress
            if !keys.contains key then
              keys := keys.insert key
              next := next.push leaf
      leaves := next
    -- ordered pairs (a at P_a, b at P_b), z = P_b − P_a, and same-label returns y
    let mut pairs : Array (Nat × Nat × IVec × Array Int × IVec) := #[]
    let mut returns : Array (IVec × Array Int × IVec × Nat) := #[]
    let mut pk : Std.HashSet String := {}
    let mut rk : Std.HashSet String := {}
    for (la, pa, ca) in leaves do
      for (lb, pb, cb) in leaves do
        let some cu := union ca cb | continue
        let z := sub pb pa
        let e := (toJson (la, lb, z, cu)).compress
        if !pk.contains e then
          pk := pk.insert e
          pairs := pairs.push (la, lb, z, cu, pa)
        if la == lb && z != zero then
          let r := (toJson (z, cu)).compress
          if !rk.contains r then
            rk := rk.insert r
            returns := returns.push (z, cu, pa, la)
    let rv := returns.map fun (y, _) => (val y, nrm y)
    for (la, lb, z, cz, pa) in pairs do
      let zv := val z
      let zn := nrm z
      for idx in [0:returns.size] do
        let (y, cy, qy, ly) := returns[idx]!
        let (yv, yn) := rv[idx]!
        -- overlap: x < ℓ_a and −ℓ_b < x, with x = z − y
        let xv := zv - yv
        let xe := zn + yn
        let mk := fun (_ : Unit) => sub z y
        if sgn (val g.lengths[la]! - xv) (nrm g.lengths[la]! + xe) (fun _ => BlindMassBudget.exactSign f c.imageBound (sub g.lengths[la]! (mk ()))) ≤ 0 then continue
        if sgn (xv + val g.lengths[lb]!) (xe + nrm g.lengths[lb]!) (fun _ => BlindMassBudget.exactSign f c.imageBound (add (mk ()) g.lengths[lb]!)) ≤ 0 then continue
        let some cu := union cz cy | continue
        let x := mk ()
        if la == lb && x == zero then continue  -- a coincidence, not an NC overlap
        let key : BlindMassBudget.Key := (la, lb, x)
        let e := (toJson (key, cu)).compress
        if !seen.contains e then
          seen := seen.insert e
          result := result.push (key, cu, Json.mkObj [("root", toJson root), ("depth", toJson k),
            ("plusAt", toJson pa), ("minusTileAt", toJson (add pa z)), ("returnLabel", toJson ly),
            ("returnFrom", toJson qy), ("returnShift", toJson y)])
  return result

/-! ### The return carrier

Solomyak: pure discrete spectrum ⇔ d(T, T − βⁿy) → 0 for every return y. The disagreement density is
subadditive and every return is a sum of first returns, so the overlaps O(y) of (T, T − y) for the returns
|y| ≤ Y (Y ≥ every first-return length) seed the whole question. O(y) is read off the realized tile pairs
(a → b, z) (tile b at distance z from tile a in a legal tiling), the least fixed point of: merged (Z, Z, 0),
adjacent (Z, Z', ℓ_Z) and (Z', Z, −ℓ_Z) for legal ZZ', and children (a_j → b_k, βz + o_b(k) − o_a(j)),
pruned at |z| ≤ R; pruning is safe for R ≥ c/(β−1) (every ancestor of a kept pair is kept). -/

structure PairGraph where
  nodes : Array BlindMassBudget.Key
  /-- per node: rows (option of the first tile, option of the second, child node ids) -/
  rows : Array (Array (Nat × Nat × Array Nat))
  merged : Array Bool
  /-- adjacent base pairs: node id, left label, right label -/
  adjacent : Array (Nat × Nat × Nat)
  returnBound : IVec
  /-- per letter c: every gap between consecutive c-tiles is at most this (2 β^{p_c} ℓ_max) -/
  letterBound : Array IVec
  pruneBound : IVec
  exponents : Array Nat := #[]

def pairGraph (c : Config) (f : Arithmetic) (g : Geometry) : PairGraph := Id.run do
  let n := g.words.size
  let d := f.polynomial.size - 1
  let zero := BlindMassBudget.zeroVec d
  let sgn (v : IVec) : Int := BlindMassBudget.exactSign f c.imageBound v
  let offsets := g.words.map fun ws => ws.map fun w => w.foldl
    (fun (s : Array IVec × IVec) b => (s.1.push s.2, add s.2 g.lengths[b]!)) (#[],zero) |>.1
  -- longest tile, primitivity exponent p of M, first-return bound Y = 2 β^p ℓ_max
  let mut lmax := g.lengths[0]!
  for a in [1:n] do
    if sgn (sub g.lengths[a]! lmax) > 0 then lmax := g.lengths[a]!
  -- Matrices differ between image options of one cell; only primitive owners carry valid sources. For each
  -- letter c take the largest p_c (least power with c in every σ^p(Z)) over the primitive support patterns.
  let maskOf (w : Array Nat) : Nat := w.foldl (fun m b => m ||| (1 <<< b)) 0
  let supports : Array (Array Nat) := (Array.range n).map fun a =>
    (g.words[a]!.map maskOf).foldl (fun acc m => if acc.contains m then acc else acc.push m) #[]
  let mut pcs : Array Nat := Array.replicate n 1
  let mut combo : Array Nat := Array.replicate n 0
  let mut more := true
  while more do
    let rows := (Array.range n).map fun a => supports[a]![combo[a]!]!
    if BlindMassBudget.primitive rows then
      let mut power := rows
      let mut first : Array Nat := Array.replicate n 0
      for k in [1:n*n+2] do
        for cl in [0:n] do
          if first[cl]! == 0 && power.all (fun m => (m >>> cl) % 2 == 1) then first := first.set! cl k
        power := power.map fun mask => (Array.range n).foldl (fun out j =>
          if (mask >>> j) % 2 == 1 then out ||| rows[j]! else out) 0
      for cl in [0:n] do pcs := pcs.set! cl (max pcs[cl]! first[cl]!)
    -- next support pattern (mixed radix)
    let mut a := 0
    let mut carry := true
    while carry && a < n do
      if combo[a]! + 1 < supports[a]!.size then
        combo := combo.set! a (combo[a]! + 1)
        carry := false
      else
        combo := combo.set! a 0
        a := a + 1
    if carry then more := false
  let pexp := pcs.foldl max 1
  let mut y := lmax
  for _ in [0:pexp] do y := beta f y
  let Y := add y y
  let mut letterBound : Array IVec := #[]
  let exps : Array Nat := #[pexp] ++ pcs
  for cl in [0:n] do
    let mut yc := lmax
    for _ in [0:pcs[cl]!] do yc := beta f yc
    letterBound := letterBound.push (add yc yc)
  -- prune bound from the largest per-letter return bound
  let mut Ymax := letterBound[0]!
  for cl in [1:n] do
    if sgn (sub letterBound[cl]! Ymax) > 0 then Ymax := letterBound[cl]!
  -- K ≥ 1 + β/(β−1) from the exact bracket behind the fine weights (w₁ = ⌊2^128 β_hi⌋)
  let W := BlindMassBudget.fineWeightsOf c f
  let w1 : Int := W[1]!
  let two128 : Int := 2 ^ 128
  let K : Int := 2 + (w1 + 1) / (w1 - 1 - two128)
  let R := add Ymax ((lmax.map (· * K)))
  let inR (z : IVec) : Bool := sgn (sub R z) ≥ 0 && sgn (add R z) ≥ 0
  let mut nodes : Array BlindMassBudget.Key := #[]
  let mut ids : Std.HashMap BlindMassBudget.Key Nat := {}
  let mut merged : Array Bool := #[]
  let mut adjacent : Array (Nat × Nat × Nat) := #[]
  for a in [0:n] do
    ids := ids.insert (a,a,zero) nodes.size
    nodes := nodes.push (a,a,zero)
    merged := merged.push true
  for a in [0:n] do
    for b in [0:n] do
      for key in #[((a,b,g.lengths[a]!) : BlindMassBudget.Key), (b,a,zero.zipWith (fun _ x => -x) g.lengths[a]!)] do
        let id := (ids[key]?).getD nodes.size
        if id == nodes.size then
          ids := ids.insert key id
          nodes := nodes.push key
          merged := merged.push false
        adjacent := adjacent.push (id, a, b)
  let mut rows : Array (Array (Nat × Nat × Array Nat)) := #[]
  let mut head := 0
  while head < nodes.size do
    let (A, B, z) := nodes[head]!
    let bz := beta f z
    let mut nodeRows := #[]
    for ia in [0:g.words[A]!.size] do
      for ib in [0:g.words[B]!.size] do
        if A == B && ia != ib then continue
        let wa := g.words[A]![ia]!
        let wb := g.words[B]![ib]!
        let mut kids := #[]
        for j in [0:wa.size] do
          for k in [0:wb.size] do
            let z' := sub (add bz offsets[B]![ib]![k]!) offsets[A]![ia]![j]!
            if !inR z' then continue
            let key : BlindMassBudget.Key := (wa[j]!, wb[k]!, z')
            let id := (ids[key]?).getD nodes.size
            if id == nodes.size then
              ids := ids.insert key id
              nodes := nodes.push key
              merged := merged.push false
            kids := kids.push id
        nodeRows := nodeRows.push (ia, ib, kids)
    rows := rows.push nodeRows
    head := head + 1
  return { nodes, rows, merged, adjacent, returnBound := Y, letterBound, pruneBound := R, exponents := exps }

/-- Guards (diagrams over source choices) of the return-carrier seeds: legal two-letter words, realized
pairs, returns |y| ≤ Y and the licensed overlaps O(y) = {(a, b, z − y)}. Returns seed keys and guards. -/
def returnSeeds (c : Config) (f : Arithmetic) (g : Geometry) (P : PairGraph) :
    StateM Diagram (Array BlindMassBudget.Key × Array Nat × Json) := do
  let n := g.words.size
  let d := f.polynomial.size - 1
  let zero := BlindMassBudget.zeroVec d
  let sgn (v : IVec) : Int := BlindMassBudget.exactSign f c.imageBound v
  let mut lits : Array (Array Nat) := #[]
  for a in [0:n] do
    let mut row := #[]
    for i in [0:g.words[a]!.size] do row := row.push (← literal a i)
    lits := lits.push row
  let litG (a i : Nat) : Nat := if g.words[a]!.size > 1 then lits[a]![i]! else 1
  -- legal two-letter words
  let mut leg : Array Nat := Array.replicate (n*n) 0
  for a in [0:n] do
    for i in [0:g.words[a]!.size] do
      let w := g.words[a]![i]!
      for t in [0:w.size - 1] do
        leg := leg.set! (w[t]!*n + w[t+1]!) (← combine false leg[w[t]!*n + w[t+1]!]! (litG a i))
  let mut changed := true
  while changed do
    changed := false
    for z in [0:n] do
      for z' in [0:n] do
        let l := leg[z*n+z']!
        if l == 0 then continue
        for i in [0:g.words[z]!.size] do
          for i' in [0:g.words[z']!.size] do
            if z == z' && i != i' then continue
            let u := (g.words[z]![i]!).back!
            let v := (g.words[z']![i']!)[0]!
            let gd ← combine true l (← combine true (litG z i) (litG z' i'))
            let nv ← combine false leg[u*n+v]! gd
            if nv != leg[u*n+v]! then
              leg := leg.set! (u*n+v) nv
              changed := true
  -- realized pairs: least fixed point over the pair graph
  let np := P.nodes.size
  let mut pg : Array Nat := Array.replicate np 0
  let mut work : Array Nat := #[]
  for i in [0:np] do
    if P.merged[i]! then
      pg := pg.set! i 1
      work := work.push i
  for (id, a, b) in P.adjacent do
    let nv ← combine false pg[id]! leg[a*n+b]!
    if nv != pg[id]! then
      pg := pg.set! id nv
      work := work.push id
  let mut queued : Array Bool := Array.replicate np false
  for i in work do queued := queued.set! i true
  while !work.isEmpty do
    let t := work.back!
    work := work.pop
    queued := queued.set! t false
    let (A, B, _) := P.nodes[t]!
    for (ia, ib, kids) in P.rows[t]! do
      let rowG ← if A == B then pure (litG A ia) else combine true (litG A ia) (litG B ib)
      let rg ← combine true pg[t]! rowG
      if rg == 0 then continue
      for k in kids do
        let nv ← combine false pg[k]! rg
        if nv != pg[k]! then
          pg := pg.set! k nv
          if !queued[k]! then
            queued := queued.set! k true
            work := work.push k
  -- returns |y| ≤ Y
  let Y := P.returnBound
  let mut retIdx : Std.HashMap IVec Nat := {}
  let mut rets : Array (IVec × Nat) := #[]
  for i in [0:np] do
    let (a, b, y) := P.nodes[i]!
    if a != b || y == zero || pg[i]! == 0 then continue
    let Yc := P.letterBound[a]!
    if sgn (sub Yc y) < 0 || sgn (add Yc y) < 0 then continue
    match retIdx[y]? with
    | some r => rets := rets.set! r (y, ← combine false rets[r]!.2 pg[i]!)
    | none =>
      retIdx := retIdx.insert y rets.size
      rets := rets.push (y, pg[i]!)
  -- licensed overlaps (a, b, z − y): returns sorted by fixed-point value; only y with
  -- z − ℓ_a < y < z + ℓ_b can contribute, and exact signs are needed only inside the error band
  let W := BlindMassBudget.fineWeightsOf c f
  let val (v : IVec) : Int := (Array.zip v W).foldl (fun s t => s+t.1*t.2) 0
  let nrm (v : IVec) : Int := v.foldl (fun s z => s + z.natAbs) 0
  let sorted := (rets.map fun (y, rg) => (val y, nrm y, y, rg)).qsort (fun p q => p.1 < q.1)
  let maxErr := sorted.foldl (fun m t => max m t.2.1) 0
  let lenVal := g.lengths.map val
  let lenErr := g.lengths.map nrm
  let lowerIdx (t : Int) : Nat := Id.run do
    -- first index with value ≥ t
    let mut lo := 0
    let mut hi := sorted.size
    while lo < hi do
      let mid := (lo + hi) / 2
      if sorted[mid]!.1 < t then lo := mid + 1 else hi := mid
    return lo
  let sgnV (xv xe : Int) (exact : Unit → Int) : Int := if xv > xe then 1 else if xv < -xe then -1 else exact ()
  let mut seedIdx : Std.HashMap BlindMassBudget.Key Nat := {}
  let mut keys : Array BlindMassBudget.Key := #[]
  let mut guards : Array Nat := #[]
  for i in [0:np] do
    if pg[i]! == 0 then continue
    let (a, b, z) := P.nodes[i]!
    let zv := val z
    let zn := nrm z
    let slack := zn + maxErr + lenErr[a]! + lenErr[b]! + 2
    let mut j := lowerIdx (zv - lenVal[a]! - slack)
    while j < sorted.size && sorted[j]!.1 ≤ zv + lenVal[b]! + slack do
      let (yv, yn, y, rg) := sorted[j]!
      j := j + 1
      let xv := zv - yv
      let xe := zn + yn
      let mk := fun (_ : Unit) => sub z y
      if sgnV (lenVal[a]! - xv) (lenErr[a]! + xe) (fun _ => sgn (sub g.lengths[a]! (mk ()))) ≤ 0 then continue
      if sgnV (xv + lenVal[b]!) (xe + lenErr[b]!) (fun _ => sgn (add (mk ()) g.lengths[b]!)) ≤ 0 then continue
      let x := mk ()
      if a == b && x == zero then continue
      let gd ← combine true pg[i]! rg
      if gd == 0 then continue
      let key : BlindMassBudget.Key := (a, b, x)
      match seedIdx[key]? with
      | some r => guards := guards.set! r (← combine false guards[r]! gd)
      | none =>
        seedIdx := seedIdx.insert key keys.size
        keys := keys.push key
        guards := guards.push gd
  let info := Json.mkObj [("pairNodes", toJson np), ("returns", toJson rets.size), ("seeds", toJson keys.size),
    ("returnBound", toJson Y), ("letterBounds", toJson P.letterBound), ("exponents", toJson P.exponents),
    ("pruneBound", toJson P.pruneBound)]
  return (keys, guards, info)

/-! Per-source return carrier. Realized pairs, returns and O(y) depend on one concrete source; computing
them per source keeps every set small. A seed's guard is the disjunction of the minterms of the valid
sources that license it. -/

/-- word of letter `a` under the concrete source `choice` -/
private def wordOf (g : Geometry) (choice : Array Nat) (a : Nat) : Array Nat := g.words[a]![choice[a]!]!

/-- Bounds of one source, or `none` when its matrix is not primitive (no valid source): the per-letter
first-return bounds Y_c = 2 β^{p_c} ℓ_max and the prune bound R = max Y_c + K ℓ_max, K ≥ 1 + β/(β−1). -/
def sourceBounds (c : Config) (f : Arithmetic) (g : Geometry) (choice : Array Nat) :
    Option (Array IVec × IVec) := Id.run do
  let n := g.words.size
  let sgn (v : IVec) : Int := BlindMassBudget.exactSign f c.imageBound v
  let rows := (Array.range n).map fun a => (wordOf g choice a).foldl (fun m b => m ||| (1 <<< b)) 0
  if !BlindMassBudget.primitive rows then return none
  let mut lmax := g.lengths[0]!
  for a in [1:n] do
    if sgn (sub g.lengths[a]! lmax) > 0 then lmax := g.lengths[a]!
  let mut power := rows
  let mut first : Array Nat := Array.replicate n 0
  for k in [1:n*n+2] do
    for cl in [0:n] do
      if first[cl]! == 0 && power.all (fun m => (m >>> cl) % 2 == 1) then first := first.set! cl k
    power := power.map fun mask => (Array.range n).foldl (fun out j =>
      if (mask >>> j) % 2 == 1 then out ||| rows[j]! else out) 0
  let mut bounds : Array IVec := #[]
  for cl in [0:n] do
    let mut yc := lmax
    for _ in [0:first[cl]!] do yc := beta f yc
    bounds := bounds.push (add yc yc)
  let mut ymax := bounds[0]!
  for cl in [1:n] do
    if sgn (sub bounds[cl]! ymax) > 0 then ymax := bounds[cl]!
  let W := BlindMassBudget.fineWeightsOf c f
  let w1 : Int := W[1]!
  let K : Int := 2 + (w1 + 1) / (w1 - 1 - (2 ^ 128 : Int))
  return some (bounds, add ymax (lmax.map (· * K)))

/-- Realized pairs (a → b, z), |z| ≤ R, of one concrete source: merged and adjacent (legal two-letter word)
base pairs and their inflation children. -/
def realizedPairs (c : Config) (f : Arithmetic) (g : Geometry) (choice : Array Nat) (R : IVec) :
    Array BlindMassBudget.Key := Id.run do
  let n := g.words.size
  let d := f.polynomial.size - 1
  let zero := BlindMassBudget.zeroVec d
  let sgn (v : IVec) : Int := BlindMassBudget.exactSign f c.imageBound v
  -- |z| ≤ R from fixed-point values; the exact sign only inside the error band
  let W := BlindMassBudget.fineWeightsOf c f
  let val (v : IVec) : Int := (Array.zip v W).foldl (fun s t => s+t.1*t.2) 0
  let nrm (v : IVec) : Int := v.foldl (fun s z => s + z.natAbs) 0
  let rV := val R
  let rN := nrm R
  let inR (z : IVec) : Bool :=
    let zv := val z
    let e := nrm z + rN
    let upper := if rV - zv > e then true else if rV - zv < -e then false else sgn (sub R z) ≥ 0
    upper && (if rV + zv > e then true else if rV + zv < -e then false else sgn (add R z) ≥ 0)
  let word := wordOf g choice
  let offs : Array (Array IVec) := (Array.range n).map fun a => (word a).foldl
    (fun (s : Array IVec × IVec) b => (s.1.push s.2, add s.2 g.lengths[b]!)) (#[],zero) |>.1
  -- legal two-letter words
  let mut legal : Array Bool := Array.replicate (n*n) false
  for a in [0:n] do
    let w := word a
    for t in [0:w.size - 1] do legal := legal.set! (w[t]!*n + w[t+1]!) true
  let mut grew := true
  while grew do
    grew := false
    for u in [0:n] do
      for v in [0:n] do
        if legal[u*n+v]! then
          let k := (word u).back! * n + (word v)[0]!
          if !legal[k]! then
            legal := legal.set! k true
            grew := true
  let mut seen : Std.HashSet BlindMassBudget.Key := {}
  let mut queue : Array BlindMassBudget.Key := #[]
  for a in [0:n] do
    seen := seen.insert (a,a,zero)
    queue := queue.push (a,a,zero)
  for u in [0:n] do
    for v in [0:n] do
      if legal[u*n+v]! then
        for key in #[((u,v,g.lengths[u]!) : BlindMassBudget.Key), (v,u,zero.zipWith (fun _ x => -x) g.lengths[u]!)] do
          if !seen.contains key then
            seen := seen.insert key
            queue := queue.push key
  let mut head := 0
  while head < queue.size do
    let (A, B, z) := queue[head]!
    head := head + 1
    let bz := beta f z
    let wa := word A
    let wb := word B
    for j in [0:wa.size] do
      for k in [0:wb.size] do
        let z' := sub (add bz offs[B]![k]!) offs[A]![j]!
        let key : BlindMassBudget.Key := (wa[j]!, wb[k]!, z')
        if seen.contains key then continue
        if !inR z' then continue
        seen := seen.insert key
        queue := queue.push key
  return queue

/-- The licensed overlaps O(y) of one concrete source, for its returns 0 < |y| ≤ Y_c. -/
def sourceSeeds (c : Config) (f : Arithmetic) (g : Geometry) (choice : Array Nat) :
    Option (Array BlindMassBudget.Key × Nat × Nat) := Id.run do
  let some (bounds, R) := sourceBounds c f g choice | return none
  let d := f.polynomial.size - 1
  let zero := BlindMassBudget.zeroVec d
  let sgn (v : IVec) : Int := BlindMassBudget.exactSign f c.imageBound v
  let pairs := realizedPairs c f g choice R
  let W := BlindMassBudget.fineWeightsOf c f
  let val (v : IVec) : Int := (Array.zip v W).foldl (fun s t => s+t.1*t.2) 0
  let nrm (v : IVec) : Int := v.foldl (fun s z => s + z.natAbs) 0
  let mut rets : Array IVec := #[]
  for (a, b, y) in pairs do
    if a != b || y == zero then continue
    if sgn (sub bounds[a]! y) < 0 || sgn (add bounds[a]! y) < 0 then continue
    if !rets.contains y then rets := rets.push y
  let sorted := (rets.map fun y => (val y, nrm y, y)).qsort (fun p q => p.1 < q.1)
  let maxErr := sorted.foldl (fun m t => max m t.2.1) 0
  let lenVal := g.lengths.map val
  let lenErr := g.lengths.map nrm
  let lowerIdx (t : Int) : Nat := Id.run do
    let mut lo := 0
    let mut hi := sorted.size
    while lo < hi do
      let mid := (lo + hi) / 2
      if sorted[mid]!.1 < t then lo := mid + 1 else hi := mid
    return lo
  let sgnV (xv xe : Int) (exact : Unit → Int) : Int := if xv > xe then 1 else if xv < -xe then -1 else exact ()
  let mut out : Std.HashSet BlindMassBudget.Key := {}
  for (a, b, z) in pairs do
    let zv := val z
    let zn := nrm z
    let slack := zn + maxErr + lenErr[a]! + lenErr[b]! + 2
    let mut j := lowerIdx (zv - lenVal[a]! - slack)
    while j < sorted.size && sorted[j]!.1 ≤ zv + lenVal[b]! + slack do
      let (yv, yn, y) := sorted[j]!
      j := j + 1
      let xv := zv - yv
      let xe := zn + yn
      let mk := fun (_ : Unit) => sub z y
      if sgnV (lenVal[a]! - xv) (lenErr[a]! + xe) (fun _ => sgn (sub g.lengths[a]! (mk ()))) ≤ 0 then continue
      if sgnV (xv + lenVal[b]!) (xe + lenErr[b]!) (fun _ => sgn (add (mk ()) g.lengths[b]!)) ≤ 0 then continue
      let x := mk ()
      if a == b && x == zero then continue
      out := out.insert (a, b, x)
  return some (out.toArray, pairs.size, rets.size)

/-- Independent check of `realizedPairs`: all pairs (a → b, z), |z| ≤ R, read directly from the words
σ^k(r) (every root r, exact positions). Returns (pairs in the words but not in the fixed point, pairs in the
fixed point but not in the words). The first must be 0 (completeness); the second is 0 once k is large. -/
def validatePairs (c : Config) (f : Arithmetic) (g : Geometry) (choice : Array Nat) (k : Nat)
    (factor : Nat := 40) (cap : Nat := 300000) : Option (Nat × Nat) := Id.run do
  let some (_, R) := sourceBounds c f g choice | return none
  let n := g.words.size
  let d := f.polynomial.size - 1
  let zero := BlindMassBudget.zeroVec d
  let sgn (v : IVec) : Int := BlindMassBudget.exactSign f c.imageBound v
  let fixed : Std.HashSet BlindMassBudget.Key := (realizedPairs c f g choice R).foldl (·.insert ·) {}
  let W := BlindMassBudget.fineWeightsOf c f
  let val (v : IVec) : Int := (Array.zip v W).foldl (fun s t => s+t.1*t.2) 0
  let nrm (v : IVec) : Int := v.foldl (fun s z => s + z.natAbs) 0
  let rV := val R
  let rN := nrm R
  let mut brute : Std.HashSet BlindMassBudget.Key := {}
  for r in [0:n] do
    let mut w : Array Nat := #[r]
    -- at least k inflations, and until the word is physically ≥ 40 R long (capped at 300000 letters)
    let mut steps := 0
    while steps < k || (w.size < cap &&
        (factor : Int) * rV > w.foldl (fun s a => s + val g.lengths[a]!) 0) do
      w := w.foldl (fun acc a => acc ++ wordOf g choice a) #[]
      steps := steps + 1
    let mut pos : Array IVec := #[]
    let mut p := zero
    for a in w do
      pos := pos.push p
      p := add p g.lengths[a]!
    let pv := pos.map val
    let pn := pos.map nrm
    for i in [0:w.size] do
      let mut j := i
      while j < w.size do
        let zv := pv[j]! - pv[i]!
        let zn := pn[j]! + pn[i]!
        -- positions increase; stop once z > R surely
        if zv - rV > zn + rN then break
        let z := sub pos[j]! pos[i]!
        if sgn (sub R z) ≥ 0 then
          brute := brute.insert (w[i]!, w[j]!, z)
          brute := brute.insert (w[j]!, w[i]!, zero.zipWith (fun _ x => -x) z)
        j := j + 1
  let missingFixed := (brute.toArray.filter (!fixed.contains ·)).size
  let missingBrute := (fixed.toArray.filter (!brute.contains ·)).size
  return some (missingFixed, missingBrute)

/-- value of a decision diagram at one concrete source choice -/
partial def evalAt (id : Nat) (choice : Array Nat) : StateM Diagram Bool := do
  if id < 2 then return id == 1
  let node := (← get).nodes[id]!
  evalAt node.children[choice[node.level]!]! choice

/-- shortest coincidence-witness depth of every overlap under the concrete source `choice`
(0 = none), by one reverse breadth-first search from the rows with a coincident child -/
private def witnessDepths (g : Geometry) (graph : BlindMassBudget.Graph) (choice : Array Nat) : Array Nat := Id.run do
  let ns := graph.nodes.size
  let mut preds : Array (Array Nat) := Array.replicate ns #[]
  let mut dist : Array Nat := Array.replicate ns 0
  let mut queue : Array Nat := #[]
  for s in [0:ns] do
    let (a,b,_) := graph.nodes[s]!
    let mut exit := false
    for row in graph.rowsAt s do
      if (g.words[a]!.size>1 && choice[a]! != row.plusChoice) ||
         (g.words[b]!.size>1 && choice[b]! != row.minusChoice) then continue
      for (_,_,child) in row.children do
        match child with
        | .nc t => preds := preds.modify t (·.push s)
        | .coin _ => exit := true
    if exit then
      dist := dist.set! s 1
      queue := queue.push s
  let mut head := 0
  while head < queue.size do
    let t := queue[head]!
    head := head + 1
    for s in preds[t]! do
      if dist[s]! == 0 then
        dist := dist.set! s (dist[t]! + 1)
        queue := queue.push s
  return dist

/-- overlaps reachable from the aligned seeds using only rows of the concrete source `choice` -/
private def liveUnder (g : Geometry) (graph : BlindMassBudget.Graph) (choice : Array Nat)
    (seeds : Array Nat) : Array Nat := Id.run do
  let mut seen := Array.replicate graph.nodes.size false
  let mut queue : Array Nat := #[]
  for sd in seeds do
    if !seen[sd]! then
      seen := seen.set! sd true
      queue := queue.push sd
  let mut head := 0
  while head < queue.size do
    let s := queue[head]!
    head := head + 1
    let (a,b,_) := graph.nodes[s]!
    for row in graph.rowsAt s do
      if (g.words[a]!.size>1 && choice[a]! != row.plusChoice) ||
         (g.words[b]!.size>1 && choice[b]! != row.minusChoice) then continue
      for (_,_,child) in row.children do
        match child with
        | .nc t =>
          if !seen[t]! then
            seen := seen.set! t true
            queue := queue.push t
        | .coin _ => pure ()
  return queue

/-- Indexed dump of the trap of one concrete source: its witness-free live states, each with its children in
sweep order (by left cut, exact signs) and its first and last descendant. -/
def trapDump (c : Config) (f : Arithmetic) (g : Geometry) (graph : BlindMassBudget.Graph) (choice : Array Nat)
    (seedKeys : Array BlindMassBudget.Key) : Json := Id.run do
  let n := g.words.size
  let d := f.polynomial.size - 1
  let zero := BlindMassBudget.zeroVec d
  let sgn (v : IVec) : Int := BlindMassBudget.exactSign f c.imageBound v
  let word := wordOf g choice
  let offs : Array (Array IVec) := (Array.range n).map fun a => (word a).foldl
    (fun (st : Array IVec × IVec) b => (st.1.push st.2, add st.2 g.lengths[b]!)) (#[],zero) |>.1
  let mut ids : Std.HashMap BlindMassBudget.Key Nat := {}
  for i in [0:graph.nodes.size] do ids := ids.insert graph.nodes[i]! i
  let mine : Std.HashSet BlindMassBudget.Key := (match sourceSeeds c f g choice with
    | some (ks, _, _) => ks | none => #[]).foldl (·.insert ·) {}
  let seedIds := seedKeys.filterMap fun k => if mine.contains k then ids[k]? else none
  let live := liveUnder g graph choice seedIds
  let depth := witnessDepths g graph choice
  let trap := live.filter (depth[·]! == 0)
  let mut out : Array Json := #[]
  for s in trap do
    let (a, b, u) := graph.nodes[s]!
    let bu := beta f u
    -- the row of this source
    let mut kids : Array (IVec × Nat × Nat × Nat) := #[]  -- (left cut, j, k, child id)
    for row in graph.rowsAt s do
      if (g.words[a]!.size > 1 && choice[a]! != row.plusChoice) ||
         (g.words[b]!.size > 1 && choice[b]! != row.minusChoice) then continue
      for (j, k, child) in row.children do
        match child with
        | .nc t =>
          let pl := offs[a]![j]!
          let ml := add bu offs[b]![k]!
          let lc := if sgn (sub pl ml) ≥ 0 then pl else ml
          kids := kids.push (lc, j, k, t)
        | .coin _ => pure ()
    -- insertion sort by left cut (exact)
    let mut sorted : Array (IVec × Nat × Nat × Nat) := #[]
    for x in kids do
      let mut pos := sorted.size
      for q in [0:sorted.size] do
        if pos == sorted.size && sgn (sub x.1 sorted[q]!.1) < 0 then pos := q
      sorted := sorted.insertIdx! pos x
    -- right cut: +1 the minus tile ends first, -1 the plus tile ends first, 0 common cut
    let cut := sgn (sub g.lengths[a]! (add u g.lengths[b]!))
    out := out.push (Json.mkObj [("id", toJson s), ("key", toJson graph.nodes[s]!), ("uSign", toJson (sgn u)),
      ("cut", toJson cut),
      ("children", toJson (sorted.map fun (_, j, k, t) => (j, k, t))),
      ("first", toJson (sorted[0]?.map (·.2.2.2))), ("last", toJson (sorted.back?.map (·.2.2.2)))])
  return Json.mkObj [("field", toJson f.polynomial), ("words", toJson ((Array.range n).map word)),
    ("lengths", toJson g.lengths), ("choice", toJson choice), ("live", toJson live.size), ("trap", Json.arr out)]

private def runDiagram (g : Geometry) (graph : BlindMassBudget.Graph)
    (forward back : Array (Array Arc)) (exitArcs : Array Arc) (witnessMode : Bool := false)
    (lic : Array (BlindMassBudget.Key × Array Int × Json) := #[]) (seedGuard : Array Nat := #[]) :
    StateM Diagram Json := do
  let n := g.words.size
  let ns := graph.nodes.size
  let mut lits := #[]
  for a in [0:n] do
    let mut row := #[]
    for i in [0:g.words[a]!.size] do row := row.push (← literal a i)
    lits := lits.push row
  -- guard of an arc: the controls its row fixes (a letter with one option is unconstrained)
  let guard (lits : Array (Array Nat)) (e : Arc) : StateM Diagram Nat := do
    let ga := if g.words[e.a]!.size > 1 then lits[e.a]![e.i]! else 1
    let gb := if g.words[e.b]!.size > 1 then lits[e.b]![e.j]! else 1
    combine true ga gb
  -- arrival: arrive_s = seed_s ∨ ⋁_{t → s} (arrive_t ∧ guard), worklist to the least fixed point
  let mut arrive : Array Nat := Array.replicate ns 0
  let mut work : Array Nat := #[]
  let mut sg := seedGuard
  -- seeds enter unconditionally (aligned carrier) or under their own guard (return carrier)
  for sd in graph.seeds do
    arrive := arrive.set! sd (if seedGuard.isEmpty then 1 else seedGuard[sd]!)
    if arrive[sd]! != 0 then work := work.push sd
  let mut inWork : Array Bool := Array.replicate ns false
  for sd in work do inWork := inWork.set! sd true
  while !work.isEmpty do
    -- keep the diagram store to the live functions: arrival values and literals
    if ← needCompact then
      let remap ← compact (arrive ++ lits.flatten ++ sg)
      sg := sg.map (remap[·]!)
      arrive := arrive.map (remap[·]!)
      lits := lits.map (·.map (remap[·]!))
    let t := work.back!
    work := work.pop
    inWork := inWork.set! t false
    for e in forward[t]! do
      let add ← combine true arrive[t]! (← guard lits e)
      let nv ← combine false arrive[e.target]! add
      if nv != arrive[e.target]! then
        arrive := arrive.set! e.target nv
        if !inWork[e.target]! then inWork := inWork.set! e.target true; work := work.push e.target
  -- escape: exits_s = ⋁ coincidence-row guards at s ∨ ⋁_{s → t} (exits_t ∧ guard)
  let mut exitsD : Array Nat := Array.replicate ns 0
  inWork := Array.replicate ns false
  for e in (if witnessMode then #[] else exitArcs) do
    let nv ← combine false exitsD[e.target]! (← guard lits e)
    if nv != exitsD[e.target]! then
      exitsD := exitsD.set! e.target nv
      if !inWork[e.target]! then inWork := inWork.set! e.target true; work := work.push e.target
  while !work.isEmpty do
    if ← needCompact then
      let remap ← compact (arrive ++ exitsD ++ lits.flatten ++ sg)
      sg := sg.map (remap[·]!)
      arrive := arrive.map (remap[·]!)
      exitsD := exitsD.map (remap[·]!)
      lits := lits.map (·.map (remap[·]!))
    let t := work.back!
    work := work.pop
    inWork := inWork.set! t false
    for e in back[t]! do
      -- back[t] holds the forward arcs e.target → t
      let add ← combine true exitsD[t]! (← guard lits e)
      let nv ← combine false exitsD[e.target]! add
      if nv != exitsD[e.target]! then
        exitsD := exitsD.set! e.target nv
        if !inWork[e.target]! then inWork := inWork.set! e.target true; work := work.push e.target
  if witnessMode then
    -- Paired blocking step: E_d(s) = sources under which overlap s has a coincidence witness
    -- (actual labelled occurrence pairs ending in a coincident child) within d levels.
    -- Good_d = sources all of whose live overlaps have one; `surviving_le_of_witnesses`.
    let owners ← ownerGroups g lits
    let mut valid := 0
    for owner in owners do valid ← combine false valid owner.choices
    let validCount ← count valid
    let mut exitG : Array Nat := Array.replicate ns 0
    for e in exitArcs do
      exitG := exitG.set! e.target (← combine false exitG[e.target]! (← guard lits e))
    -- arc guards once; E_d is updated only where a successor changed at d−1 (synchronous)
    let mut eg : Array (Array Nat) := #[]
    for s in [0:ns] do
      let mut row := #[]
      for e in forward[s]! do row := row.push (← guard lits e)
      eg := eg.push row
    -- segment tree over s of bad_s = arrive_s ∧ ¬E_d(s); the root is ⋁_s bad_s
    let mut size := 1
    while size < ns do size := 2 * size
    let mut tree : Array Nat := Array.replicate (2 * size) 0
    for s in [0:ns] do tree := tree.set! (size + s) arrive[s]!
    for i' in [0:size-1] do
      let i := size - 1 - i'
      if i ≥ 1 then tree := tree.set! i (← combine false tree[2*i]! tree[2*i+1]!)
    let mut prev : Array Nat := Array.replicate ns 0
    let mut spectrum : Array (Nat × Nat) := #[]
    let mut covered := 0
    let mut d := 0
    let mut goodPrev := 0
    let mut deepDiff := 0
    -- depth 0: sources with no live overlap at all
    let good0 ← combine true valid (← complement tree[1]!)
    let c0 ← count good0
    if c0 > 0 then
      spectrum := spectrum.push (0, c0)
      covered := c0
    goodPrev := good0
    let mut cand : Array Nat := (Array.range ns).filter (exitG[·]! != 0)
    while !cand.isEmpty do
      d := d + 1
      if ← needCompact then
        let remap ← compact (arrive ++ prev ++ exitG ++ lits.flatten ++ eg.flatten ++ tree ++ #[valid, goodPrev, deepDiff] ++ sg)
        sg := sg.map (remap[·]!)
        arrive := arrive.map (remap[·]!)
        prev := prev.map (remap[·]!)
        exitG := exitG.map (remap[·]!)
        lits := lits.map (·.map (remap[·]!))
        eg := eg.map (·.map (remap[·]!))
        tree := tree.map (remap[·]!)
        valid := remap[valid]!
        goodPrev := remap[goodPrev]!
        deepDiff := remap[deepDiff]!
      let mut updates : Array (Nat × Nat) := #[]
      for s in cand do
        let mut v := exitG[s]!
        let fs := forward[s]!
        for k in [0:fs.size] do
          v ← combine false v (← combine true eg[s]![k]! prev[fs[k]!.target]!)
        if v != prev[s]! then updates := updates.push (s, v)
      if updates.isEmpty then break
      let mut nextCand : Std.HashSet Nat := {}
      for (s, v) in updates do
        prev := prev.set! s v
        for e in back[s]! do nextCand := nextCand.insert e.target
        let mut i := size + s
        tree := tree.set! i (← combine true arrive[s]! (← complement v))
        while i > 1 do
          i := i / 2
          tree := tree.set! i (← combine false tree[2*i]! tree[2*i+1]!)
      cand := nextCand.toArray
      let good ← combine true valid (← complement tree[1]!)
      let c ← count good
      if c > covered then
        spectrum := spectrum.push (d, c - covered)
        covered := c
        deepDiff ← combine true good (← complement goodPrev)
      goodPrev := good
    -- prev is now the least fixed point: sources under which s has some coincidence witness
    let mut allNC := 0
    for s in [0:ns] do
      allNC ← combine false allNC (← combine true arrive[s]! (← complement prev[s]!))
    let closedD ← combine true allNC valid
    let closed ← count closedD
    -- the closed sources themselves (concrete choices), for characterizing the obstructions
    let mut closedChoices : Array (Array Nat) := #[]
    if closed > 0 then
      let mut ch : Array Nat := Array.replicate n 0
      let mut more := true
      while more && closedChoices.size < 400 do
        if ← evalAt closedD ch then closedChoices := closedChoices.push ch
        let mut a := 0
        let mut carry := true
        while carry && a < n do
          if ch[a]! + 1 < g.words[a]!.size then
            ch := ch.set! a (ch[a]! + 1)
            carry := false
          else
            ch := ch.set! a 0
            a := a + 1
        if carry then more := false
    let maxDepth := spectrum.foldl (fun z (d, _) => max z d) 0
    -- the deepest witness, recovered by direct search under one concrete source
    let mut deepest : Json := .null
    if maxDepth > 0 then
      let choice ← oneSource deepDiff lits
      let depthOf := witnessDepths g graph choice
      let mut far : Option Nat := none
      let mut liveSeeds : Array Nat := #[]
      for sd in graph.seeds do
        if sg.isEmpty || (← evalAt sg[sd]! choice) then liveSeeds := liveSeeds.push sd
      for s in liveUnder g graph choice liveSeeds do
        match far with
        | some t => if depthOf[s]! > depthOf[t]! then far := some s
        | none => far := some s
      let best : Option (Nat × Array Json) := match far with
        | some s => (openingPath g graph s choice).map fun (path, _) => (s, path)
        | none => none
      if let some (s, path) := best then
        deepest := Json.mkObj [("searchDepth", toJson path.size), ("choice", toJson choice),
          ("words", toJson ((Array.range n).map fun a => g.words[a]![choice[a]!]!)),
          ("lengths", toJson g.lengths), ("start", toJson graph.nodes[s]!), ("path", toJson path)]
    -- Actual return admission against the aligned carrier (BLIND_LICENSE_DEPTH)
    let mut licReport : Json := .null
    if !lic.isEmpty then
      let mut ids : Std.HashMap BlindMassBudget.Key Nat := {}
      for s in [0:ns] do ids := ids.insert graph.nodes[s]! s
      let mut licD : Array Nat := Array.replicate ns 0
      let mut outside := 0
      let mut inGraph := 0
      let mut offGraph := 0
      let mut sample : Json := .null
      for (key, cube, cfg) in lic do
        let mut cd := 1
        for a in [0:n] do
          if cube[a]! >= 0 then cd ← combine true cd lits[a]![cube[a]!.toNat]!
        match ids[key]? with
        | some s =>
          licD := licD.set! s (← combine false licD[s]! cd)
          inGraph := inGraph + 1
        | none =>
          outside ← combine false outside cd
          offGraph := offGraph + 1
          if sample == .null && (← combine true valid cd) != 0 then
            sample := Json.mkObj [("state", toJson key), ("cube", toJson cube), ("configuration", cfg),
              ("words", toJson g.words), ("lengths", toJson g.lengths)]
      let licOutside ← count (← combine true valid outside)
      let mut missing := 0
      for s in [0:ns] do
        missing ← combine false missing (← combine true licD[s]! (← complement arrive[s]!))
      let licUnreached ← count (← combine true valid missing)
      let mut unlicSeed := 0
      for sd in graph.seeds do unlicSeed ← combine false unlicSeed (← complement licD[sd]!)
      let seedsUnlicensed ← count (← combine true valid unlicSeed)
      -- licensed carrier: forward closure of the licensed overlaps (inside the graph)
      let mut arr2 := licD
      let mut work2 : Array Nat := #[]
      let mut in2 : Array Bool := Array.replicate ns false
      for s in [0:ns] do
        if arr2[s]! != 0 then
          work2 := work2.push s
          in2 := in2.set! s true
      while !work2.isEmpty do
        let t := work2.back!
        work2 := work2.pop
        in2 := in2.set! t false
        for e in forward[t]! do
          let add2 ← combine true arr2[t]! (← guard lits e)
          let nv ← combine false arr2[e.target]! add2
          if nv != arr2[e.target]! then
            arr2 := arr2.set! e.target nv
            if !in2[e.target]! then
              in2 := in2.set! e.target true
              work2 := work2.push e.target
      let mut nc2 := 0
      for s in [0:ns] do nc2 ← combine false nc2 (← combine true arr2[s]! (← complement prev[s]!))
      let closedLicD ← combine true nc2 valid
      let closedAlD ← combine true allNC valid
      licReport := Json.mkObj [("licensedRecords", toJson lic.size), ("recordsInGraph", toJson inGraph),
        ("recordsOutsideGraph", toJson offGraph), ("sourcesLicensedOutsideGraph", toJson licOutside),
        ("sourcesLicensedUnreached", toJson licUnreached), ("sourcesWithUnlicensedSeed", toJson seedsUnlicensed),
        ("closedOnLicensedCarrier", toJson (← count closedLicD)),
        ("closedLicensedNotAligned", toJson (← count (← combine true closedLicD (← complement closedAlD)))),
        ("closedAlignedNotLicensed", toJson (← count (← combine true closedAlD (← complement closedLicD)))),
        ("outsideExample", sample)]
    return Json.mkObj [("witnessSpectrum", toJson spectrum), ("witnessCovered", toJson covered),
      ("closed", toJson closed), ("valid", toJson validCount),
      ("maxWitnessDepth", toJson maxDepth), ("deepest", deepest), ("licensing", licReport),
      ("closedChoices", toJson closedChoices)]
  let mut roots := #[]
  let mut approaches := #[]
  let mut allNC := 0
  for s in [0:ns] do
    let arr := arrive[s]!
    let exits := exitsD[s]!
    let owned ← combine true arr (← complement exits)
    roots := roots.push owned
    approaches := approaches.push arr
    allNC ← combine false allNC owned
  let owners ← ownerGroups g lits
  let mut valid := 0
  for owner in owners do valid ← combine false valid owner.choices
  let globallyEscaping ← combine true valid (← complement allNC)
  let mut assigned := 0
  let mut firstTotal := 0
  let mut multiple := 0
  let mut witnessed := 0
  let mut escapingMixes := 0
  let mut records := #[]
  let mut ownerInventory := #[]
  for owner in owners do
    let inside ← combine true allNC owner.choices
    let size ← count inside
    let (marginals,rect) ← marginalBox inside lits
    -- At a fixed original owner, arbitrary recombinations of its column
    -- choices keep primitivity. Its marginal product decomposes into NC
    -- sources and the entire complement produced by mixing those choices.
    let rectSize ← count rect
    let outside ← count (← combine true rect globallyEscaping)
    ownerInventory := ownerInventory.push <| Json.mkObj [("columns",toJson owner.columns),
      ("images",toJson (← count owner.choices)),("nc",toJson size),("marginalChoices",toJson marginals),
      ("marginalProduct",toJson rectSize),("escapingRecombinations",toJson outside)]
  for s in [0:roots.size] do
    let family ← combine true valid roots[s]!
    if family == 0 then continue
    let fresh ← combine true family (← complement assigned)
    firstTotal := firstTotal + (← count fresh)
    assigned ← combine false assigned family
    for owner in owners do
      let members ← combine true family owner.choices
      let size ← count members
      if size < 2 then continue
      multiple ← combine false multiple members
      let (marginals,recombined) ← marginalBox members lits
      let mix ← combine true (← combine true recombined approaches[s]!) globallyEscaping
      let mixes ← count mix
      if mixes == 0 then continue
      -- A concrete escaping recombination and its shortest path to a coincidence. Its controls fire on the
      -- mixture and every family member blocks them, so by `mixing_needs_two_varying_controls` the path
      -- constrains at least two controls that vary inside the family.
      let actual ← oneSource mix lits
      let best : Option (Nat × Array Json × Array Nat) := match openingPath g graph s actual with
        | some (path, fixed) =>
          let width := (Array.range n).foldl (fun w a =>
            if fixed[a]! > 0 && marginals[a]!.size > 1 then w+1 else w) 0
          some (width, path, fixed)
        | none => none
      let (a,b,u) := graph.nodes[s]!
      let root := Json.mkObj [("plus",toJson a),("minus",toJson b),("offset",toJson u)]
      let mut witness : Json := .null
      if let some (w, path, fixed) := best then
        let mut parents := #[]
        for i in [0:actual.size] do
          let parent ← oneSource (← combine true members lits[i]![actual[i]!]!) lits
          if !parents.contains parent then parents := parents.push parent
        witness := Json.mkObj [("varyingControls",toJson w),("depth",toJson path.size),
          ("optionsOneBasedZeroFree",toJson fixed),("path",toJson path),
          ("mixedOptions",toJson actual),("ncSourceOptionsCoveringEveryControl",toJson parents)]
      records := records.push (Json.mkObj [("root",root),("ownerColumns",toJson owner.columns),
        ("closedRootSources",toJson size),("mixedReachableEscapingSources",toJson mixes),
        ("marginals",toJson marginals),("openingHistory",toJson witness)])
      witnessed ← combine false witnessed members
      escapingMixes ← combine false escapingMixes mix
  let total ← count (← combine true allNC valid)
  return Json.mkObj [("nc",toJson total),("firstRootCount",toJson firstTotal),
    ("valid",toJson (← count valid)),("sharedRootOwnerSources",toJson (← count multiple)),
    ("coupledSources",toJson (← count witnessed)),("escapingMixes",toJson (← count escapingMixes)),
    ("accessPatterns",toJson ((arrive.filter (· != 0)).size)),
    ("escapePatterns",toJson ((exitsD.filter (· != 0)).size)),("families",toJson records),
    ("ownerInventory",toJson ownerInventory)]

/-- resident memory in MB (Linux /proc), for BLIND_PROFILE diagnostics -/
def rssMB : IO Nat := do
  let txt ← IO.FS.readFile "/proc/self/status"
  for line in txt.splitOn "\n" do
    if line.startsWith "VmRSS:" then
      let digits := (line.toList.filter Char.isDigit).asString
      return digits.toNat! / 1024
  return 0

def run (c : Config) (f : Arithmetic) : IO Unit := do
  unless c.returnDepth == 0 && c.geometryMode == "cofactor" && c.selfOccurrences.isNone do
    throw (IO.userError "history families use the complete cofactor geometry and aligned census seeds")
  let tg0 ← IO.monoMsNow
  let gs ← IO.ofExcept (BlindMassBudget.cofactorGeometries c f)
  let tg1 ← IO.monoMsNow
  if (← IO.getEnv "BLIND_PROFILE").isSome then IO.eprintln s!"history geometries={gs.size} ms={tg1-tg0}"
  let out ← IO.getStdout
  let mut total := 0
  -- cell-level resume: replay, in cell order, the witness_cell lines a previous run of this unit wrote
  let resumeLines : Array Json ← do
    match (← IO.getEnv "BLIND_RESUME_FILE") with
    | none => pure #[]
    | some path =>
      if !(← System.FilePath.pathExists path) then pure #[]
      else
        let mut acc : Array Json := #[]
        for line in (← IO.FS.readFile path).splitOn "\n" do
          match Json.parse line with
          | .ok j =>
            if (j.getObjValAs? String "event").toOption == some "witness_cell" &&
                (j.getObjVal? "field").toOption == some (toJson f.polynomial) &&
                (j.getObjVal? "profile").toOption == some (toJson c.arityProfile) then
              acc := acc.push j
          | .error _ => pure ()  -- an interrupted last line
        pure acc
  let mut cellIndex := 0
  for g in gs do
    if cellIndex < resumeLines.size then
      let j := resumeLines[cellIndex]!
      cellIndex := cellIndex + 1
      let mult ← IO.ofExcept (j.getObjValAs? Nat "labelMultiplier")
      let closed ← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "witness")).getObjValAs? Nat "closed")
      total := total + mult * closed
      out.putStrLn j.compress
      out.flush
      continue
    cellIndex := cellIndex + 1
    let tc0 ← IO.monoMsNow
    let some cap := cellOffsetCap c f g | throw (IO.userError "failed to derive offset cap")
    let tc1 ← IO.monoMsNow
    if (← IO.getEnv "BLIND_PROFILE").isSome then IO.eprintln s!"history cap={cap} ms={tc1-tc0}"
    let t0 ← IO.monoMsNow
    -- the aligned carrier is not needed when the return carrier replaces it
    let returnsMode := (← IO.getEnv "BLIND_WITNESS").isSome && (← IO.getEnv "BLIND_SEEDS") == some "returns"
    let graph ← IO.ofExcept (BlindMassBudget.makeGraph c {f with offsetCap := cap} g
      (if returnsMode then some #[] else none))
    if graph.nodes.size == 0xFFFFFFFFFFFF then IO.println ""
    let t1 ← IO.monoMsNow
    if (← IO.getEnv "BLIND_PROFILE").isSome then
      IO.eprintln s!"history graph nodes={graph.nodes.size} rows={graph.rowPlus.size} ms={t1-t0} rssMB={← rssMB}"
    let (forward, back, exitArcs) := arcs graph
    let patterns := forward.foldl (fun z h => z+h.size) 0
    if patterns == 0xFFFFFFFFFFFF then IO.println ""
    let t2 ← IO.monoMsNow
    if (← IO.getEnv "BLIND_PROFILE").isSome then IO.eprintln s!"history arcs={patterns} ms={t2-t1} rssMB={← rssMB}"
    let witnessMode := (← IO.getEnv "BLIND_WITNESS").isSome
    let licDepth := ((← IO.getEnv "BLIND_LICENSE_DEPTH").bind String.toNat?).getD 0
    let lic := if witnessMode && licDepth > 0 then licensedCubes c f g licDepth else #[]
    let carrier := (← IO.getEnv "BLIND_SEEDS").getD "aligned"
    let domains : Array Nat := g.words.map (·.size)
    let validateK := ((← IO.getEnv "BLIND_VALIDATE_PAIRS").bind String.toNat?).getD 0
    let validateFactor := ((← IO.getEnv "BLIND_VALIDATE_FACTOR").bind String.toNat?).getD 40
    let validateCap := ((← IO.getEnv "BLIND_VALIDATE_CAP").bind String.toNat?).getD 300000
    -- return carrier: per-source seeds (pure), then the seeded overlap graph, then the diagram census
    let mut perSource : Array (Array Nat × Array BlindMassBudget.Key) := #[]
    let mut carrierInfo : Json := .null
    let mut graph2 : BlindMassBudget.Graph := graph
    let mut seedKeys : Array BlindMassBudget.Key := #[]
    if witnessMode && carrier == "returns" then
      let ts0 ← IO.monoMsNow
      let n := g.words.size
      let mut choice : Array Nat := Array.replicate n 0
      let mut more := true
      let mut maxPairs := 0
      let mut maxRets := 0
      let mut vMissingFixed := 0
      let mut vMissingBrute := 0
      let mut seedIdx : Std.HashMap BlindMassBudget.Key Nat := {}
      while more do
        if validateK > 0 then
          if let some (mf, mb) := validatePairs c f g choice validateK validateFactor validateCap then
            vMissingFixed := vMissingFixed + mf
            vMissingBrute := vMissingBrute + mb
        if let some (ks, np, nr) := sourceSeeds c f g choice then
          maxPairs := max maxPairs np
          maxRets := max maxRets nr
          perSource := perSource.push (choice, ks)
          for key in ks do
            if !seedIdx.contains key then
              seedIdx := seedIdx.insert key seedKeys.size
              seedKeys := seedKeys.push key
        let mut a := 0
        let mut carry := true
        while carry && a < n do
          if choice[a]! + 1 < g.words[a]!.size then
            choice := choice.set! a (choice[a]! + 1)
            carry := false
          else
            choice := choice.set! a 0
            a := a + 1
        if carry then more := false
      let ts1 ← IO.monoMsNow
      graph2 ← IO.ofExcept (BlindMassBudget.makeGraph c {f with offsetCap := cap} g (some seedKeys))
      let ts2 ← IO.monoMsNow
      if (← IO.getEnv "BLIND_PROFILE").isSome then
        IO.eprintln s!"returns seeds sources={perSource.size} seeds={seedKeys.size} maxPairs={maxPairs} ms={ts1-ts0}; graph nodes={graph2.nodes.size} rows={graph2.rowPlus.size} ms={ts2-ts1} rssMB={← rssMB}"
      carrierInfo := Json.mkObj [("validSources", toJson perSource.size), ("maxPairs", toJson maxPairs),
        ("validatedPairsMissingFromFixedPoint", toJson vMissingFixed),
        ("validatedPairsMissingFromWords", toJson vMissingBrute),
        ("maxReturns", toJson maxRets), ("seeds", toJson seedKeys.size), ("graphNodes", toJson graph2.nodes.size)]
    let (result,_) := if witnessMode && carrier == "returns" then
        (show StateM Diagram Json from do
          let n := g.words.size
          let mut lits : Array (Array Nat) := #[]
          for a in [0:n] do
            let mut row := #[]
            for i in [0:g.words[a]!.size] do row := row.push (← literal a i)
            lits := lits.push row
          let mut seedIdx : Std.HashMap BlindMassBudget.Key Nat := {}
          for i in [0:seedKeys.size] do seedIdx := seedIdx.insert seedKeys[i]! i
          let mut guards : Array Nat := Array.replicate seedKeys.size 0
          for (choice, ks) in perSource do
            let mut mt := 1
            for a in [0:n] do
              if g.words[a]!.size > 1 then mt ← combine true mt lits[a]![choice[a]!]!
            for key in ks do
              let r := seedIdx[key]!
              guards := guards.set! r (← combine false guards[r]! mt)
          let (fw, bk, ex) := arcs graph2
          let r ← runDiagram g graph2 fw bk ex true #[] guards
          return r.setObjVal! "carrier" carrierInfo
        ).run (initial domains)
      else (runDiagram g graph forward back exitArcs witnessMode lic).run (initial domains)
    if let .ok e := result.getObjValAs? String "error" then throw (IO.userError s!"return carrier: {e}")
    if let some dumpPath := (← IO.getEnv "BLIND_TRAP_DUMP") then
      if witnessMode && carrier == "returns" then
        if let .ok closed := (result.getObjVal? "witness" |>.toOption.getD result).getObjValAs? (Array (Array Nat)) "closedChoices" then
          let hdl ← IO.FS.Handle.mk dumpPath .append
          for choice in closed.extract 0 200 do
            hdl.putStrLn ((trapDump c f g graph2 choice seedKeys).compress)
    if witnessMode then
      let covered ← IO.ofExcept (result.getObjValAs? Nat "witnessCovered")
      let closed ← IO.ofExcept (result.getObjValAs? Nat "closed")
      let valid ← IO.ofExcept (result.getObjValAs? Nat "valid")
      if covered + closed != valid then throw (IO.userError s!"witness spectrum incomplete: {covered}+{closed}≠{valid}")
      let maxDepth ← IO.ofExcept (result.getObjValAs? Nat "maxWitnessDepth")
      if maxDepth > 0 then
        let deep ← IO.ofExcept (result.getObjVal? "deepest")
        let found ← IO.ofExcept (deep.getObjValAs? Nat "searchDepth")
        if found != maxDepth then throw (IO.userError s!"deepest witness search {found} ≠ diagram depth {maxDepth}")
      let mult := BlindMassBudget.labelMultiplier c g
      total := total + mult*closed
      if (← IO.getEnv "BLIND_PROFILE").isSome then
        IO.eprintln s!"witness cell nodes={graph.nodes.size} ms={(← IO.monoMsNow) - t2} rssMB={← rssMB}"
      let geometry : Json := if closed > 0 then toJson g else Json.null
      out.putStrLn (Json.mkObj [("event","witness_cell"),("field",toJson f.polynomial),("profile",toJson c.arityProfile),
        ("labelMultiplier",toJson mult),("nodes",toJson graph.nodes.size),("witness",result),
        ("closedGeometry",geometry)]).compress
      out.flush
      continue
    if result.compress.length == 0xFFFFFFFFFFFF then IO.println ""
    let t3 ← IO.monoMsNow
    if (← IO.getEnv "BLIND_PROFILE").isSome then
      IO.eprintln s!"history cell nodes={graph.nodes.size} patterns={patterns} ms: graph={t1-t0} saturate={t2-t1} diagram={t3-t2} rssMB={← rssMB}"
    let nc ← IO.ofExcept (result.getObjValAs? Nat "nc")
    if nc != (← IO.ofExcept (result.getObjValAs? Nat "firstRootCount")) then throw (IO.userError "root projection failed")
    let families ← IO.ofExcept (result.getObjValAs? (Array Json) "families")
    for o in (← IO.ofExcept (result.getObjValAs? (Array Json) "ownerInventory")) do
      let size ← IO.ofExcept (o.getObjValAs? Nat "nc")
      let mixed ← IO.ofExcept (o.getObjValAs? Nat "escapingRecombinations")
      let rect ← IO.ofExcept (o.getObjValAs? Nat "marginalProduct")
      if rect != size + mixed then throw (IO.userError "incomplete coupled-owner inventory")
    for entry in families do
      let proof ← IO.ofExcept (entry.getObjVal? "openingHistory")
      let width ← IO.ofExcept (proof.getObjValAs? Nat "varyingControls")
      if width < 2 then throw (IO.userError "recombination witness lacks two varying source controls")
      let path ← IO.ofExcept (proof.getObjValAs? (Array Json) "path")
      if path.isEmpty || path.size > (← IO.ofExcept (proof.getObjValAs? Nat "depth")) then
        throw (IO.userError "failed to reconstruct indexed coincidence path")
    let mult := BlindMassBudget.labelMultiplier c g
    total := total + mult*nc
    out.putStrLn (Json.mkObj [("event","history_cell"),("field",toJson f.polynomial),("profile",toJson c.arityProfile),
      ("labelMultiplier",toJson mult),("geometry",toJson g),("history",result)]).compress
  let doneEvent := if (← IO.getEnv "BLIND_WITNESS").isSome then "witness_profile_complete" else "history_profile_complete"
  out.putStrLn (Json.mkObj [("event",doneEvent),("field",toJson f.polynomial),
    ("profile",toJson c.arityProfile),("labelledNC",toJson total),("cells",toJson gs.size)]).compress
  out.flush

end PisotSpec.BlindHistoryFamilies
