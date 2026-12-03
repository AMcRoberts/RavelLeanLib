import Foundations.Substitutions.Dynamics.BlindFieldTrapConstructor
import Foundations.Substitutions.Dynamics.BlindAnchorNormalization

/-! A finite safety-game backend. Exact geometry cells and all potential NC
states are constructed before selecting source words. Every indexed child
under the shared word choices is a closure obligation, including coincidences.
No known source, matrix, supporting factor or trap is an input. Coefficient
caps are explicit search budgets, not a claim of all-level exhaustion. -/
namespace PisotSpec.BlindFiniteTrapConstructor
open Lean BlindTrapConstructor BlindFieldTrapConstructor

abbrev IVec := Array Int
def add (a b : IVec) : IVec := (Array.zip a b).map fun (x,y) => x+y
def sub (a b : IVec) : IVec := (Array.zip a b).map fun (x,y) => x-y
def beta (f : Arithmetic) (v : IVec) : IVec :=
  (Array.range v.size).map fun (i : Nat) => (if i == 0 then (0 : Int) else v[i-1]!) - f.polynomial[i]!*v.back!
def sign (f : Arithmetic) (v : IVec) : Int :=
  ((Array.zip f.signWeights v).foldl (fun s (x,y) => s+x*y) (0 : Int)).sign
def box (d cap : Nat) : Array IVec := Id.run do
  let mut result := #[#[]]
  for _ in [0:d] do
    result := result.flatMap fun v => (Array.range (2*cap+1)).map fun (i : Nat) =>
      v.push ((i : Int)-(cap : Int))
  return result
def wordsOfLength (n : Nat) : Nat → Array (Array Nat)
  | 0 => #[#[]]
  | k+1 => (wordsOfLength n k).flatMap fun w => (Array.range n).map (w.push ·)

structure Geometry where
  lengths : Array IVec
  words : Array (Array (Array Nat))
  deriving ToJson, Inhabited

/-- Unary images demand a literal child length. Missing distinct demanded
lengths require distinct remaining roles; impossible partial palettes are
discarded before expanding them. This is a source rule, not an NC/factor hint. -/
def unaryDemandsFit (c : Config) (f : Arithmetic) (lengths : Array IVec) : Bool := Id.run do
  let mut missing : Array IVec := #[]
  for a in [0:lengths.size] do
    if c.arityProfile[a]! != 1 then continue
    let target := beta f lengths[a]!
    if lengths.contains target then continue
    if !(target.all (fun x => x.natAbs ≤ f.lengthCap)) then return false
    let place := (Array.range c.alphabet).any fun b => b ≥ lengths.size &&
      (Array.range lengths.size).all (fun old => c.arityProfile[old]! != c.arityProfile[b]! ||
        sign f (sub target lengths[old]!) ≥ 0)
    if !place then return false
    if !missing.contains target then missing := missing.push target
  return missing.size ≤ c.alphabet-lengths.size

def lengthSums (lengths : Array IVec) (d : Nat) : Nat → Array IVec
  | 0 => #[Array.replicate d 0]
  | k+1 => Id.run do
      let mut sums : Std.HashMap String IVec := {}
      for v in lengthSums lengths d k do
        for w in lengths do
          let s := add v w
          sums := sums.insert (toJson s).compress s
      return sums.toArray.map (·.2)

/-- For the final role v, an r-letter image with k self occurrences obeys
(beta-k)*v = a sum of r-k already assigned lengths. A primitive source has
k<r. Exact inverse lookup therefore supplies ALL possible final lengths;
there is no need to try the whole coefficient palette at every leaf. -/
def finalLengths (inverse : Array (Std.HashMap String IVec)) (lengths : Array IVec)
    (d r : Nat) : Array IVec := Id.run do
  let mut values : Std.HashMap String IVec := {}
  for k in [0:r] do
    for s in lengthSums lengths d (r-k) do
      if let some v := inverse[k]![(toJson s).compress]? then
        values := values.insert (toJson v).compress v
  return values.toArray.map (·.2)

/-- Exhaust the normalized integral length palettes, not source matrices.
Each image option is an exact decomposition of beta*Lambda_a. -/
def firstTileGeometries (c : Config) (f : Arithmetic) : Array Geometry := Id.run do
  let d := f.polynomial.size-1
  let n := c.alphabet
  if c.arityProfile.size != n then return #[]
  let palette := (box d f.lengthCap).filter (sign f · > 0)
  let words := c.arityProfile.map (wordsOfLength n)
  let mut result := #[]
  for scale in [1:f.lengthCap+1] do
    let first : IVec := (Array.range d).map fun i => if i == 0 then (scale : Int) else 0
    let lowestArity := c.arityProfile.foldl min c.imageBound
    let nextArity := (c.arityProfile.filter (lowestArity < ·)).foldl min (c.imageBound+1)
    let shortestInFirstGroup := c.arityProfile[0]! == lowestArity &&
      f.polynomial.foldr (fun x s => x+(nextArity : Int)*s) 0 > 0
    let available := if shortestInFirstGroup then palette.filter (fun v => sign f (sub v first) ≥ 0) else palette
    let inverse := (Array.range c.imageBound).map fun (k : Nat) => Id.run do
      let mut table : Std.HashMap String IVec := {}
      for v in available do
        let target := sub (beta f v) (v.map fun x => (k : Int)*x)
        -- If beta=k, a positive sum of r-k>=1 earlier lengths cannot be zero.
        if !target.all (· == 0) then table := table.insert (toJson target).compress v
      return table
    let mut partials := #[#[first]]
    for a in [1:n] do
      partials := partials.flatMap fun lengths =>
        let choices := if a+1 == n then finalLengths inverse lengths d c.arityProfile[a]! else available
        choices.filterMap fun v =>
        if (List.range a).all (fun b => c.arityProfile[b]! != c.arityProfile[a]! ||
            sign f (sub v lengths[b]!) ≥ 0) && unaryDemandsFit c f (lengths.push v)
          then some (lengths.push v) else none
    for lengths in partials do
      let content := lengths.foldl (fun g v => v.foldl (fun g x => Nat.gcd g x.natAbs) g) 0
      if content != 1 then continue
      let options := (Array.range n).map fun a => words[a]!.filter fun w =>
        w.foldl (fun v b => add v lengths[b]!) (Array.replicate d 0) == beta f lengths[a]!
      if options.any Array.isEmpty then continue
      -- Actual source primitivity remains a shared-word constraint. Its
      -- union graph must already be primitive, a necessary early rejection.
      let edges := (Array.range n).map fun a => (Array.range n).map fun b => options[a]!.any (·.contains b)
      let mut reach := (Array.range n).map fun a => (Array.range n).map (· == a)
      for _ in [0:(n-1)*(n-1)+1] do
        reach := (Array.range n).map fun a => (Array.range n).map fun b =>
          (Array.range n).any fun z => reach[a]![z]! && edges[z]![b]!
      if reach.all (·.all id) then result := result.push { lengths, words := options }
  return result

def scalarLength (v : IVec) : Bool :=
  !v.isEmpty && v[0]! > 0 && ((Array.range v.size).all fun i => i == 0 || v[i]! == 0)

def compatibleLength (c : Config) (f : Arithmetic) (anchor : Nat) (shortestFirst : Bool)
    (partialLengths : Array (Option IVec)) (a : Nat) (v : IVec) : Bool := Id.run do
  if a < anchor && scalarLength v then return false
  for b in [0:partialLengths.size] do
    if let some w := partialLengths[b]! then
      if c.arityProfile[a]! == c.arityProfile[b]! then
        if b < a && sign f (sub v w) < 0 then return false
        if a < b && sign f (sub w v) < 0 then return false
      if shortestFirst then
        if a == 0 && sign f (sub w v) < 0 then return false
        if b == 0 && sign f (sub v w) < 0 then return false
  return true

def partialAnchorFits (c : Config) (f : Arithmetic) (anchor : Nat) (shortestFirst : Bool)
    (lengths : Array (Option IVec)) : Bool := Id.run do
  let present := lengths.filterMap id
  let mut missing : Array IVec := #[]
  for a in [0:lengths.size] do
    let some v := lengths[a]! | continue
    if c.arityProfile[a]! != 1 then continue
    let target := beta f v
    if present.contains target then continue
    if !(target.all (fun x => x.natAbs ≤ f.lengthCap)) then return false
    let place := (Array.range lengths.size).any fun b => lengths[b]!.isNone &&
      compatibleLength c f anchor shortestFirst lengths b target
    if !place then return false
    if !missing.contains target then missing := missing.push target
  return missing.size ≤ lengths.size-present.size

/-- Quotient the arbitrary positive field scale uniformly. Every tile anchor
is allowed during construction; primitive integer content and the globally
best anchor normalization choose one representative of each length ray. -/
def canonicalAnchorGeometries (c : Config) (f : Arithmetic) : Array Geometry := Id.run do
  let d := f.polynomial.size-1
  let n := c.alphabet
  if c.arityProfile.size != n then return #[]
  let palette := (box d f.lengthCap).filter (sign f · > 0)
  let words := c.arityProfile.map (wordsOfLength n)
  let inverse := (Array.range c.imageBound).map fun (k : Nat) => Id.run do
    let mut table : Std.HashMap String IVec := {}
    for v in palette do
      let target := sub (beta f v) (v.map fun x => (k : Int)*x)
      if !target.all (· == 0) then table := table.insert (toJson target).compress v
    return table
  let smallest := c.arityProfile.foldl min c.imageBound
  let next := (c.arityProfile.filter (smallest < ·)).foldl min (c.imageBound+1)
  let shortestFirst := c.arityProfile[0]! == smallest &&
    f.polynomial.foldr (fun x s => x+(next : Int)*s) 0 > 0
  let mut result := #[]
  for anchor in [0:n] do
    let roles := (Array.range n).filter (· != anchor)
    for scale in [1:f.lengthCap+1] do
      let fixed : IVec := (Array.range d).map fun i => if i == 0 then (scale : Int) else 0
      let start := (Array.replicate n none).set! anchor (some fixed)
      if !partialAnchorFits c f anchor shortestFirst start then continue
      let mut partials := #[start]
      for step in [0:roles.size] do
        let a := roles[step]!
        partials := partials.flatMap fun lengths =>
          let choices := if step+1 == roles.size then
              finalLengths inverse (lengths.filterMap id) d c.arityProfile[a]!
            else palette
          choices.filterMap fun v =>
            if compatibleLength c f anchor shortestFirst lengths a v then
              let assigned := lengths.set! a (some v)
              if partialAnchorFits c f anchor shortestFirst assigned then some assigned else none
            else none
      for assignment in partials do
        let lengths := assignment.map (·.getD (Array.replicate d 0))
        let content := lengths.foldl (fun g v => v.foldl (fun g x => Nat.gcd g x.natAbs) g) 0
        if content != 1 then continue
        let options := (Array.range n).map fun a => words[a]!.filter fun w =>
          w.foldl (fun v b => add v lengths[b]!) (Array.replicate d 0) == beta f lengths[a]!
        if options.any Array.isEmpty then continue
        let edges := (Array.range n).map fun a => (Array.range n).map fun b => options[a]!.any (·.contains b)
        let mut reach := (Array.range n).map fun a => (Array.range n).map (· == a)
        for _ in [0:(n-1)*(n-1)+1] do
          reach := (Array.range n).map fun a => (Array.range n).map fun b =>
            (Array.range n).any fun z => reach[a]![z]! && edges[z]![b]!
        if !(reach.all (·.all id)) then continue
        let some normalized := BlindAnchorNormalization.best f.polynomial lengths | continue
        if normalized.lengths == lengths then result := result.push { lengths, words := options }
  return result

/-- Exact product in the power basis of the field. -/
def mulField (f : Arithmetic) (v w : IVec) : IVec := Id.run do
  let mut acc : IVec := Array.replicate w.size 0
  let mut cur := w
  for i in [0:v.size] do
    acc := add acc (cur.map (v[i]! * ·))
    cur := beta f cur
  return acc

/-- Index in Z[beta] of the Z[beta]-module generated by the lengths (0 when
it has rank below d). Integer row reduction by Euclid on each column. -/
def moduleIndex (f : Arithmetic) (lengths : Array IVec) : Nat := Id.run do
  let d := f.polynomial.size-1
  let mut rows : Array IVec := #[]
  for v in lengths do
    let mut cur := v
    for _ in [0:d] do
      rows := rows.push cur
      cur := beta f cur
  let mut index : Nat := 1
  for col in [0:d] do
    let mut done := false
    let mut fuel := 100000
    while !done && fuel > 0 do
      fuel := fuel-1
      let mut best : Option Nat := none
      for r in [0:rows.size] do
        let x := rows[r]![col]!.natAbs
        if x != 0 then
          match best with
          | none => best := some r
          | some b => if x < rows[b]![col]!.natAbs then best := some r
      match best with
      | none => return 0
      | some b =>
        let pivot := rows[b]!
        let mut changed := false
        let mut next : Array IVec := #[]
        for r in [0:rows.size] do
          if r == b then next := next.push pivot
          else
            let x := rows[r]![col]!
            if x == 0 then next := next.push rows[r]!
            else
              let q := x / pivot[col]!
              next := next.push ((Array.zip rows[r]! pivot).map fun (u,w) => u-q*w)
              changed := true
        rows := next
        if !changed then
          index := index * pivot[col]!.natAbs
          rows := (rows.extract 0 b) ++ (rows.extract (b+1) rows.size)
          done := true
    if !done then return 0
  return index

/-- Claude, 2026-11-10. Normalization by the LENGTH MODULE instead of by one
tile. The first-tile mode writes lengths as integer vectors with the first tile
a rational integer D; D is the norm-type denominator of the ratios and the
coefficient box then silently bounds D. Here every tile, the first included,
ranges over the coefficient box, unit and non-unit scalings alike. A positive
length ray is produced as soon as ANY of its representatives fits the box; no
principality is assumed and no tile is forced to be rational. Representatives of
one ray are identified by exact cross-multiplication, and the one whose lengths
generate the Z[beta]-module of smallest index is kept (index 1 when the module
is principal and that representative fits). When beta is a unit the scaling by
powers of beta is NOT removed by a first-tile window (see `firsts`), so no ray is lost to the box.
Depth-first, so no partial-tuple table is held in memory. -/
def principalModuleGeometries (c : Config) (f : Arithmetic) : Array Geometry := Id.run do
  let d := f.polynomial.size-1
  let n := c.alphabet
  if c.arityProfile.size != n then return #[]
  let palette := (box d f.lengthCap).filter (sign f · > 0)
  let words := c.arityProfile.map (wordsOfLength n)
  let one : IVec := (Array.range d).map fun i => if i == 0 then (1 : Int) else 0
  let betaVec := beta f one
  let unit := f.polynomial[0]!.natAbs == 1
  -- Claude, 2026-11-17: no unit-case window on the first tile. Under a coefficient box the window
  -- "1 ≤ first tile < β" can discard the only in-box representative of a ray (β-scaling leaves the
  -- box); rays are identified by cross-multiplication below, so every in-box representative is
  -- admitted and duplicates merge. This is what `LengthCap.ray_in_box` needs for completeness.
  let _ := (unit, one, betaVec)
  let firsts := palette
  let inverse := (Array.range c.imageBound).map fun (k : Nat) => Id.run do
    let mut table : Std.HashMap String IVec := {}
    for v in palette do
      let target := sub (beta f v) (v.map fun x => (k : Int)*x)
      if !target.all (· == 0) then table := table.insert (toJson target).compress v
    return table
  let mut result : Array Geometry := #[]
  let mut stack : Array (Array IVec) := firsts.filterMap fun v =>
    if unaryDemandsFit c f #[v] then some #[v] else none
  while !stack.isEmpty do
    let lengths := stack.back!
    stack := stack.pop
    let a := lengths.size
    if a == n then
      let options := (Array.range n).map fun r => words[r]!.filter fun w =>
        w.foldl (fun v b => add v lengths[b]!) (Array.replicate d 0) == beta f lengths[r]!
      if options.any Array.isEmpty then continue
      let edges := (Array.range n).map fun x => (Array.range n).map fun y => options[x]!.any (·.contains y)
      let mut reach := (Array.range n).map fun x => (Array.range n).map (· == x)
      for _ in [0:(n-1)*(n-1)+1] do
        reach := (Array.range n).map fun x => (Array.range n).map fun y =>
          (Array.range n).any fun z => reach[x]![z]! && edges[z]![y]!
      if !(reach.all (·.all id)) then continue
      -- Any representative in the box is admitted, unit or not: the module index only
      -- chooses the canonical representative of the ray (smallest index, first found).
      let index := moduleIndex f lengths
      if index == 0 then continue
      let mut found := false
      for i in [0:result.size] do
        let g := result[i]!
        if (Array.range n).all (fun r =>
            mulField f lengths[r]! g.lengths[0]! == mulField f g.lengths[r]! lengths[0]!) then
          found := true
          if index < moduleIndex f g.lengths then result := result.set! i { lengths, words := options }
      if !found then result := result.push { lengths, words := options }
    else
      let choices := if a+1 == n then finalLengths inverse lengths d c.arityProfile[a]! else palette
      for v in choices do
        if (List.range a).all (fun b => c.arityProfile[b]! != c.arityProfile[a]! ||
            sign f (sub v lengths[b]!) ≥ 0) && unaryDemandsFit c f (lengths.push v) then
          stack := stack.push (lengths.push v)
  return result

/-- All ways to write `total` as an ordered sum of `parts` natural numbers. -/
def weakCompositions : Nat → Nat → Array (Array Nat)
  | 0, total => if total == 0 then #[#[]] else #[]
  | parts+1, total => (Array.range (total+1)).flatMap fun k =>
      (weakCompositions parts (total-k)).map fun rest => #[k] ++ rest

/-- Claude, 2026-11-10. The same geometry cells as `principalModuleGeometries` (image bound 2),
generated from the image equations instead of by scanning the coefficient box for every tile.
Every letter of a primitive source is reached from the first tile through images, so the SET of
lengths is the closure of the first tile under three moves, each read off one equation
beta*v = (one or two lengths): add beta*v (a unary image); add beta*v - x for a present x (a
binary image with one known part); add an unknown pair z, beta*v - z (a binary image with two
new parts — the only move that scans the box). A finished set must give every length a unary
or a binary decomposition inside the set; roles are then the multisets of such lengths that use
every length, ordered as in the other modes, with the first role equal to the starting tile.
No source word, matrix or reference enters; acceptance below is identical to the scanning mode. -/
def demandDrivenGeometries (c : Config) (f : Arithmetic) : Array Geometry := Id.run do
  let d := f.polynomial.size-1
  let n := c.alphabet
  if c.arityProfile.size != n then return #[]
  let cap := f.lengthCap
  let inBox (v : IVec) : Bool := v.all (fun x => x.natAbs ≤ cap) && sign f v > 0
  let palette := (box d cap).filter (sign f · > 0)
  let words := c.arityProfile.map (wordsOfLength n)
  let one : IVec := (Array.range d).map fun i => if i == 0 then (1 : Int) else 0
  let betaVec := beta f one
  let unit := f.polynomial[0]!.natAbs == 1
  -- Claude, 2026-11-17: no unit-case window on the first tile. Under a coefficient box the window
  -- "1 ≤ first tile < β" can discard the only in-box representative of a ray (β-scaling leaves the
  -- box); rays are identified by cross-multiplication below, so every in-box representative is
  -- admitted and duplicates merge. This is what `LengthCap.ray_in_box` needs for completeness.
  let _ := (unit, one, betaVec)
  let firsts := palette
  let less (a b : IVec) : Bool := sign f (sub b a) > 0
  let unaryCount := (c.arityProfile.filter (· == 1)).size
  let binaryCount := (c.arityProfile.filter (· == 2)).size
  let unarySat (s : Array IVec) (v : IVec) : Bool := s.contains (beta f v)
  let binarySat (s : Array IVec) (v : IVec) : Bool :=
    let t := beta f v
    s.any fun x => s.contains (sub t x)
  -- inverse tables over the positive box: (beta+k)*w -> w for k = 0, -1, 1, 2
  let invTable (k : Int) : Std.HashMap IVec IVec := Id.run do
    let mut table : Std.HashMap IVec IVec := {}
    for w in palette do
      table := table.insert (add (beta f w) (w.map (k * ·))) w
    return table
  let invB := invTable 0
  let invBm1 := invTable (-1)
  let invBp1 := invTable 1
  let invBp2 := invTable 2
  let mut result : Array Geometry := #[]
  let mut cPop := 0
  let mut cNexts := 0
  let mut cNew := 0
  let mut cLeafSets := 0
  let mut cAssign := 0
  let mut cRootOk := 0
  let mut cOptionsOk := 0
  let mut cPrimOk := 0
  for root in firsts do
    let mut visited : Std.HashSet String := {}
    let mut stack : Array (Array IVec) := #[#[root]]
    visited := visited.insert (toJson #[root]).compress
    while !stack.isEmpty do
      let s := stack.back!
      stack := stack.pop
      cPop := cPop+1
      -- role assignments of a finished set
      if s.all (fun v => (unaryCount > 0 && unarySat s v) || (binaryCount > 0 && binarySat s v)) then
        cLeafSets := cLeafSets+1
        let unaryPool := if unaryCount > 0 then s.filter (unarySat s) else #[]
        let binaryPool := if binaryCount > 0 then s.filter (binarySat s) else #[]
        for mu in weakCompositions unaryPool.size unaryCount do
          for mb in weakCompositions binaryPool.size binaryCount do
            let used (v : IVec) : Bool :=
              ((Array.range unaryPool.size).any fun i => unaryPool[i]! == v && mu[i]! > 0) ||
              ((Array.range binaryPool.size).any fun i => binaryPool[i]! == v && mb[i]! > 0)
            if !(s.all used) then continue
            cAssign := cAssign+1
            let expand (pool : Array IVec) (m : Array Nat) : Array IVec :=
              ((Array.range pool.size).flatMap fun i => Array.replicate m[i]! pool[i]!).qsort less
            let unaryList := expand unaryPool mu
            let binaryList := expand binaryPool mb
            let mut lengths : Array IVec := #[]
            let mut iu := 0
            let mut ib := 0
            for a in [0:n] do
              if c.arityProfile[a]! == 1 then
                lengths := lengths.push unaryList[iu]!
                iu := iu+1
              else
                lengths := lengths.push binaryList[ib]!
                ib := ib+1
            if lengths[0]! != root then continue
            cRootOk := cRootOk+1
            let options := (Array.range n).map fun r => words[r]!.filter fun w =>
              w.foldl (fun v b => add v lengths[b]!) (Array.replicate d 0) == beta f lengths[r]!
            if options.any Array.isEmpty then continue
            cOptionsOk := cOptionsOk+1
            let edges := (Array.range n).map fun x => (Array.range n).map fun y => options[x]!.any (·.contains y)
            let mut reach := (Array.range n).map fun x => (Array.range n).map (· == x)
            for _ in [0:(n-1)*(n-1)+1] do
              reach := (Array.range n).map fun x => (Array.range n).map fun y =>
                (Array.range n).any fun z => reach[x]![z]! && edges[z]![y]!
            if !(reach.all (·.all id)) then continue
            cPrimOk := cPrimOk+1
            let index := moduleIndex f lengths
            if index == 0 then continue
            let mut found := false
            for i in [0:result.size] do
              let g := result[i]!
              if (Array.range n).all (fun r =>
                  mulField f lengths[r]! g.lengths[0]! == mulField f g.lengths[r]! lengths[0]!) then
                found := true
                if index < moduleIndex f g.lengths then result := result.set! i { lengths, words := options }
            if !found then result := result.push { lengths, words := options }
      -- closure moves: EXACTLY the original move set (every length, all three moves, two new
      -- vectors allowed for every length — three attempts to restrict them each lost cells).
      -- Claude, 2026-11-12: two pure prunings that change no finished set. (a) Dedup by the
      -- SORTED set, so a set reached in different orders is expanded once. (b) A pair vector
      -- below the root cannot occur: the root is the first tile, which the normalization makes
      -- the smallest length of its cell when beta is a unit (1 <= root < beta and every other
      -- tile is a positive combination at least as large in the dominant embedding), so a
      -- candidate z or y smaller than the root can never be part of a cell rooted here.
      if s.size < n then
        let mut nexts : Array (Array IVec) := #[]
        let aboveRoot (w : IVec) : Bool := !unit || sign f (sub w root) ≥ 0
        for v in s do
          let t := beta f v
          if unaryCount > 0 && inBox t && !s.contains t then nexts := nexts.push (s.push t)
          if binaryCount > 0 then
            for x in s do
              let y := sub t x
              if inBox y && aboveRoot y && !s.contains y then nexts := nexts.push (s.push y)
            -- Claude, 2026-11-12: the unknown pair z, y = t - z needs BOTH in the coefficient box, so
            -- z is confined to the box intersected with its reflection through t. Enumerate that
            -- intersection directly instead of scanning the whole palette and testing y afterwards.
            -- Same pairs, nothing skipped (the case y = z has z in the intersection as well).
            let lows : Array Int := t.map fun x => max (-(cap : Int)) (x - (cap : Int))
            let highs : Array Int := t.map fun x => min (cap : Int) (x + (cap : Int))
            -- Claude, 2026-11-12 (counters): with one free role left the scan can only ever push the
            -- case y = z, i.e. z = t/2; test that single vector instead of scanning (most popped
            -- sets have size n-1, and the scan there produced nothing else).
            if s.size+2 > n then
              if t.all (fun x => x % 2 == 0) then
                let z := t.map (· / 2)
                if z.all (fun x => x.natAbs ≤ cap) && sign f z > 0 && !s.contains z && aboveRoot z then
                  nexts := nexts.push (s.push z)
            else if s.size+2 == n && d ≥ 2 then
              -- Claude, 2026-11-13: an unknown pair that FILLS the set. No move follows, so the
              -- set is kept only if every length, the two new ones included, has a decomposition
              -- inside it. For a new vector w (partner t-w) that leaves exactly these cases:
              -- beta*w = a; (beta+1)*w = t; beta*w = a+b; (beta-1)*w = a; (beta+1)*w = a+t;
              -- (beta+2)*w = 2t  (a, b in s; beta*w = 2w needs beta = 2, excluded by d >= 2, and
              -- beta*w = w+(t-w) gives w = v, not new). Each is one table lookup; the box is not
              -- scanned. The finished-set test above still decides acceptance.
              -- The half z = t/2 adds ONE vector, leaves a free role, and so is not subject to
              -- the filling condition: pushed unconditionally, as in the scan.
              if t.all (fun x => x % 2 == 0) then
                let h := t.map (· / 2)
                if h.all (fun x => x.natAbs ≤ cap) && sign f h > 0 && !s.contains h && aboveRoot h then
                  nexts := nexts.push (s.push h)
              let mut cands : Array IVec := #[]
              let t2 := t.map (· * 2)
              for key in #[t] do
                if let some w := invBp1[key]? then cands := cands.push w
              if let some w := invBp2[t2]? then cands := cands.push w
              for a in s do
                if let some w := invB[a]? then cands := cands.push w
                if let some w := invBm1[a]? then cands := cands.push w
                if let some w := invBp1[add a t]? then cands := cands.push w
                for b in s do
                  if let some w := invB[add a b]? then cands := cands.push w
              for w in cands do
                let w2 := sub t w
                if inBox w2 then
                  let z := if less w2 w then w2 else w
                  let y := sub t z
                  if !s.contains z && aboveRoot z then
                    if y == z then nexts := nexts.push (s.push z)
                    else if !s.contains y then nexts := nexts.push ((s.push z).push y)
            else if (Array.range d).all (fun i => lows[i]! ≤ highs[i]!) then
              let mut z := lows
              let mut more := true
              while more do
                if sign f z > 0 && !s.contains z && aboveRoot z then
                  let y := sub t z
                  if y == z then nexts := nexts.push (s.push z)
                  else if s.size+2 ≤ n && less z y && inBox y && !s.contains y then
                    nexts := nexts.push ((s.push z).push y)
                let mut i := 0
                let mut carry := true
                while carry && i < d do
                  if z[i]! < highs[i]! then
                    z := z.set! i (z[i]! + 1)
                    carry := false
                  else
                    z := z.set! i lows[i]!
                    i := i+1
                if carry then more := false
        cNexts := cNexts+nexts.size
        for s2 in nexts do
          let k := (toJson (s2.qsort less)).compress
          if !visited.contains k then
            visited := visited.insert k
            cNew := cNew+1
            stack := stack.push s2
  return dbgTrace s!"GEN field {f.polynomial} profile {c.arityProfile} A {cap}: popped {cPop} nexts {cNexts} newSets {cNew} satisfiedSets {cLeafSets} assignments {cAssign} rootOk {cRootOk} optionsOk {cOptionsOk} primitiveOk {cPrimOk} cells {result.size}" fun _ => result

def geometries (c : Config) (f : Arithmetic) : Array Geometry :=
  if c.lengthNormalization == "canonical_anchor" then canonicalAnchorGeometries c f
  else if c.lengthNormalization == "principal_module" then principalModuleGeometries c f
  else if c.lengthNormalization == "ray_demand" then
    (if c.imageBound == 2 then demandDrivenGeometries c f else principalModuleGeometries c f)
  else firstTileGeometries c f

def signedValues (stdout : String) : Except String (Std.HashMap String Int) := do
  let tokens := tokenize stdout
  unless tokens.head? == some "sat" do throw "expected a satisfiable geometry model"
  let (body,_) ← parseSexp tokens.length tokens.tail
  let .list pairs := body | throw "expected geometry get-value list"
  let mut result : Std.HashMap String Int := {}
  for pair in pairs do
    let .list [.atom name,value] := pair | throw "invalid geometry get-value pair"
    let number ← match value with
      | .atom s => match s.toInt? with | some i => pure i | none => throw "noninteger geometry value"
      | .list [.atom "-",.atom s] => match s.toInt? with | some i => pure (-i) | none => throw "noninteger geometry value"
      | _ => throw "noninteger geometry value"
    result := result.insert name number
  return result

/-- Solve ONLY the shared length/source-feasibility equations. Query lengths,
never source words. Each blocking clause excludes an entire positive length
ray, simultaneously covering every source arrangement with that geometry.
The subsequent NC count still comes from the complete behavior game. -/
def synthesizeGeometries (c : Config) (f : Arithmetic) : IO (Array Geometry) := do
  unless c.lengthNormalization == "first_tile" do
    throw (IO.userError "linear geometry synthesis currently uses first_tile normalization")
  let base ← match BlindFieldTrapConstructor.emit c f true false with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let n := c.alphabet
  let d := f.polynomial.size-1
  let names := (List.range n).flatMap fun a => (List.range d).map fun i => s!"length_{a}_{i}"
  let query := "(check-sat-using (then simplify solve-eqs smt))\n" ++
    app "get-value" ["(" ++ " ".intercalate names ++ ")"] ++ "\n"
  let stem := c.outputStem ++ "-length-rays"
  let mut blocks := ""
  let mut cells := #[]
  let mut seen : Std.HashSet String := {}
  let wordOptions := c.arityProfile.map (wordsOfLength n)
  let out ← IO.getStdout
  for _ in [0:c.modelLimit] do
    IO.FS.writeFile (stem ++ ".smt2") (base ++ blocks ++ query)
    let answer ← IO.Process.output { cmd := "z3", args := #["-smt2",stem ++ ".smt2"] }
    IO.FS.writeFile (stem ++ ".solver.txt") (answer.stdout ++ answer.stderr)
    let status := (tokenize answer.stdout).headD "solver_error"
    if status != "sat" then
      out.putStrLn (Json.mkObj [("event",toJson "geometry_synthesis_finished"),("status",toJson status),
        ("config",toJson c),("geometryCells",toJson cells.size)]).compress
      out.flush
      if status == "unsat" then return cells
      throw (IO.userError "geometry synthesis incomplete; no exhaustive count claimed")
    let values ← match signedValues answer.stdout with | .ok x => pure x | .error e => throw (IO.userError e)
    let mut lengths : Array IVec := #[]
    for a in [0:n] do
      let mut row := #[]
      for i in [0:d] do
        let some x := values[s!"length_{a}_{i}"]? | throw (IO.userError "missing length coefficient")
        row := row.push x
      lengths := lengths.push row
    let content := lengths.foldl (fun v row => row.foldl (fun v x => Nat.gcd v x.natAbs) v) 0
    unless content > 0 do throw (IO.userError "zero geometry returned")
    lengths := lengths.map fun row => row.map (· / (content : Int))
    let D := lengths[0]![0]!
    unless D > 0 do throw (IO.userError "nonpositive geometry scale")
    let sameRay := conj ((List.range n).flatMap fun a => (List.range d).map fun i =>
      eqE (mulE D s!"length_{a}_{i}") (mulE lengths[a]![i]! "length_0_0"))
    blocks := blocks ++ s!"(assert (not {sameRay}))\n"
    let key := (toJson lengths).compress
    if seen.contains key then throw (IO.userError "ray blocking failed")
    seen := seen.insert key
    let options := (Array.range n).map fun a => wordOptions[a]!.filter fun w =>
      w.foldl (fun v b => add v lengths[b]!) (Array.replicate d 0) == beta f lengths[a]!
    if options.any Array.isEmpty then throw (IO.userError "geometry model has an unrealizable image length")
    let g : Geometry := { lengths, words := options }
    out.putStrLn (Json.mkObj [("event",toJson "geometry_ray"),("config",toJson c),
      ("geometryIndex",toJson cells.size),("geometry",toJson g),
      ("sourceWordsQueried",toJson false)]).compress
    out.flush
    cells := cells.push g
  throw (IO.userError "geometry model limit reached; no exhaustive count claimed")

def geometryList (c : Config) (f : Arithmetic) : IO (Array Geometry) := do
  if c.geometryMode == "linear" then synthesizeGeometries c f
  else if c.geometryMode == "palette" then pure (geometries c f)
  else throw (IO.userError "unknown geometry generation mode")

structure State where
  plus : Nat
  minus : Nat
  offset : IVec
  deriving ToJson, Inhabited
def key (s : State) : String := (toJson s).compress
def canon (f : Arithmetic) (a b : Nat) (v : IVec) : State :=
  if a > b || (a == b && sign f v < 0) then ⟨b,a,v.map (- ·)⟩ else ⟨a,b,v⟩
def gridStates (c : Config) (f : Arithmetic) (g : Geometry) : Array State := Id.run do
  let vectors := box (f.polynomial.size-1) f.offsetCap
  let mut states := #[]
  for a in [0:c.alphabet] do
    for b in [a:c.alphabet] do
      for v in vectors do
        if (a < b || sign f v > 0) && sign f (sub g.lengths[a]! v) > 0 && sign f (add g.lengths[b]! v) > 0 then
          states := states.push ⟨a,b,v⟩
  return states

/-- Blind expansion from every seam through EVERY possible image pair. Source
choices are still unknown, so this is a universal behavior graph. The later
shared-choice masks remove inconsistent histories. Unreachable grid points
need not be generated or counted. All losing children remain in the rules. -/
def reachableStates (c : Config) (f : Arithmetic) (g : Geometry) : Array State := Id.run do
  let d := f.polynomial.size-1
  let mut states : Array State := #[]
  let mut seen : Std.HashSet String := {}
  for a in [0:c.alphabet] do
    for b in [a+1:c.alphabet] do
      for v in #[Array.replicate d 0,sub g.lengths[a]! g.lengths[b]!] do
        if !v.all (fun x => x.natAbs ≤ f.offsetCap) then continue
        let state := canon f a b v
        if !seen.contains (key state) then
          seen := seen.insert (key state)
          states := states.push state
  let offsets := g.words.map fun options => options.map fun w => Id.run do
    let mut v := Array.replicate d 0
    let mut result := #[]
    for a in w do
      result := result.push v
      v := add v g.lengths[a]!
    return result
  let mut head := 0
  while head < states.size do
    let s := states[head]!
    for ip in [0:g.words[s.plus]!.size] do
      for im in [0:g.words[s.minus]!.size] do
        if s.plus == s.minus && ip != im then continue
        let wp := g.words[s.plus]![ip]!
        let wm := g.words[s.minus]![im]!
        for j in [0:wp.size] do
          for k in [0:wm.size] do
            let a := wp[j]!
            let b := wm[k]!
            let v := sub (add (beta f s.offset) offsets[s.minus]![im]![k]!) offsets[s.plus]![ip]![j]!
            if !v.all (fun x => x.natAbs ≤ f.offsetCap) then continue
            if a == b && v.all (· == 0) then continue
            if sign f (sub g.lengths[a]! v) ≤ 0 || sign f (add g.lengths[b]! v) ≤ 0 then continue
            let target := canon f a b v
            if !seen.contains (key target) then
              seen := seen.insert (key target)
              states := states.push target
    head := head+1
  return states

/-- Claude, 2026-11-13. Number of places where the offset budget actually cut the design
universe: seam seeds, and indexed children of universe states under ANY image pair, that
overlap (exact sign tests, inside the certified comparison bound) but have a coordinate
beyond `offsetCap`. Such a child is scored as losing by the count. If this number is 0 the
budget never acted: the universe is closed under every possible child, and the cell's count
is the count of the unbounded process. If it is positive the cell's count is only a lower
bound. Design mode (depth 0) only. -/
def offsetWallHits (c : Config) (f : Arithmetic) (g : Geometry) (states : Array State) : Nat := Id.run do
  let d := f.polynomial.size-1
  let mut hits := 0
  for a in [0:c.alphabet] do
    for b in [a+1:c.alphabet] do
      let v := sub g.lengths[a]! g.lengths[b]!
      if !v.all (fun x => x.natAbs ≤ f.offsetCap) then hits := hits+1
  let offsets := g.words.map fun options => options.map fun w => Id.run do
    let mut v := Array.replicate d 0
    let mut result := #[]
    for a in w do
      result := result.push v
      v := add v g.lengths[a]!
    return result
  for s in states do
    for ip in [0:g.words[s.plus]!.size] do
      for im in [0:g.words[s.minus]!.size] do
        if s.plus == s.minus && ip != im then continue
        let wp := g.words[s.plus]![ip]!
        let wm := g.words[s.minus]![im]!
        for j in [0:wp.size] do
          for k in [0:wm.size] do
            let v := sub (add (beta f s.offset) offsets[s.minus]![im]![k]!) offsets[s.plus]![ip]![j]!
            if v.all (fun x => x.natAbs ≤ f.offsetCap) then continue
            if sign f (sub g.lengths[wp[j]!]! v) > 0 && sign f (add g.lengths[wm[k]!]! v) > 0 then
              hits := hits+1
  return hits


def statesFor (c : Config) (f : Arithmetic) (g : Geometry) : Array State :=
  if c.returnDepth == 0 then reachableStates c f g else gridStates c f g

def emitGame (c : Config) (f : Arithmetic) (g : Geometry) (states : Array State) : Except String String := do
  let n := c.alphabet
  let l := c.imageBound
  let d := f.polynomial.size-1
  unless g.lengths.size == n && g.words.size == n && !g.words.any Array.isEmpty do throw "invalid geometry cell"
  unless f.comparisonCap ≥ comparisonBound f.polynomial l f.lengthCap f.offsetCap do throw "insufficient sign box"
  let mut lines := #["(set-logic QF_LIA)","(set-option :produce-models true)",s!"(set-option :timeout {c.timeoutMs})"]
  let ass (s : String) := s!"(assert {s})"
  let defI (s e : String) := s!"(define-fun {s} () Int {e})"
  let defB (s e : String) := s!"(define-fun {s} () Bool {e})"
  let choice (a : Nat) := s!"imageChoice_{a}"
  let chosen (a i : Nat) := eqE (choice a) (toString i)
  let alive (s : Nat) := s!"alive_{s}"
  let mut index : Std.HashMap String Nat := {}
  for s in [0:states.size] do
    index := index.insert (key states[s]!) s
    lines := lines.push s!"(declare-const {alive s} Bool)"
  for a in [0:n] do
    lines := lines ++ integerChoice (choice a) (Array.range g.words[a]!.size)
    lines := lines.push (defI (ar a) (toString c.arityProfile[a]!))
    for j in [0:l] do
      lines := lines.push (defI (wd a j) (lookup (choice a) (g.words[a]!.map fun w => toString (w.getD j 0))))
  if let some count := c.selfOccurrences then
    let terms := (List.range n).map fun a => lookup (choice a) (g.words[a]!.map fun w => toString ((w.filter (· == a)).size))
    lines := lines.push (ass (eqE (sumE terms) (toString count)))
  for a in [0:n] do
    for b in [0:n] do
      let edge := disj ((List.range g.words[a]!.size).filterMap fun i => if g.words[a]![i]!.contains b then some (chosen a i) else none)
      lines := lines.push (defB s!"edge_{a}_{b}" edge)
      lines := lines.push (defB s!"reach_0_{a}_{b}" (if a == b then "true" else "false"))
  let exponent := (n-1)*(n-1)+1
  for t in [0:exponent] do
    for a in [0:n] do
      for b in [0:n] do
        lines := lines.push s!"(declare-const reach_{t+1}_{a}_{b} Bool)"
        let step := disj ((List.range n).map fun z => conj [s!"reach_{t}_{a}_{z}",s!"edge_{z}_{b}"])
        lines := lines.push (ass (eqE s!"reach_{t+1}_{a}_{b}" step))
  for a in [0:n] do
    for b in [0:n] do lines := lines.push (ass s!"reach_{exponent}_{a}_{b}")
  let offsets := g.words.map fun options => options.map fun w => Id.run do
    let mut v := Array.replicate d 0
    let mut result := #[]
    for a in w do
      result := result.push v
      v := add v g.lengths[a]!
    return result
  for s in [0:states.size] do
    let state := states[s]!
    for ip in [0:g.words[state.plus]!.size] do
      for im in [0:g.words[state.minus]!.size] do
        if state.plus == state.minus && ip != im then continue
        let wp := g.words[state.plus]![ip]!
        let wm := g.words[state.minus]![im]!
        let mut children := #[]
        for j in [0:wp.size] do
          for k in [0:wm.size] do
            let a := wp[j]!
            let b := wm[k]!
            let v := sub (add (beta f state.offset) offsets[state.minus]![im]![k]!) offsets[state.plus]![ip]![j]!
            if sign f (sub g.lengths[a]! v) > 0 && sign f (add g.lengths[b]! v) > 0 then
              children := children.push ((index[key (canon f a b v)]?).map alive |>.getD "false")
        -- Every child is retained. A coincidence or envelope exit is false.
        lines := lines.push (ass (app "=>" [conj [alive s,chosen state.plus ip,chosen state.minus im],conj children.toList]))
  if c.stateBudget < states.size then
    let count := sumE ((List.range states.size).map fun s => app "ite" [alive s,"1","0"])
    lines := lines.push (ass (app "<=" [count,toString c.stateBudget]))
  for a in [0:n] do
    lines := lines.push (ass (disj ((List.range states.size).filterMap fun s =>
      if states[s]!.plus == a || states[s]!.minus == a then some (alive s) else none)))
  for name in ["plus_0","minus_0"] do lines := lines ++ integerChoice name (Array.range n)
  if c.returnDepth == 0 then
    lines := lines ++ integerChoice "seamSide" #[0,1]
    let seeds := (List.range states.size).flatMap fun s => (List.range 2).filterMap fun side =>
      let state := states[s]!
      let target := if side == 0 then Array.replicate d 0 else sub g.lengths[state.plus]! g.lengths[state.minus]!
      if state.offset != target then none else some (conj [alive s,eqE "plus_0" (toString state.plus),
        eqE "minus_0" (toString state.minus),eqE "seamSide" (toString side)])
    lines := lines.push (ass (disj seeds))
  else
    lines := lines.push s!"(define-fun arity ((a Int)) Int {lookup "a" (c.arityProfile.map toString)})"
    for j in [0:l] do
      lines := lines.push s!"(define-fun column_{j} ((a Int)) Int {lookup "a" ((Array.range n).map fun a => wd a j)})"
      for i in [0:d] do
        let parentOffsets := (Array.range n).map fun a => lookup (choice a)
          ((Array.range g.words[a]!.size).map fun w => intE ((offsets[a]![w]!.getD j (Array.replicate d 0))[i]!))
        lines := lines.push s!"(define-fun prefix_{j}_{i} ((a Int)) Int {lookup "a" parentOffsets})"
    lines := lines ++ integerChoice "rootLetter" (Array.range n)
    let branches := #["returnA","returnB","plusOccurrence","minusOccurrence"]
    for b in branches do
      lines := lines.push (defI s!"pathLabel_{b}_0" "rootLetter")
      lines := lines.push (defI s!"pathAddress_{b}_0" "0")
    for i in [0:d] do lines := lines.push (defI s!"returnDelta_0_{i}" "0")
    lines := lines.push (defB "separated_0" "false")
    for t in [0:c.returnDepth] do
      for b in branches do
        let label := s!"pathLabel_{b}_{t}"
        let pi := s!"pathIndex_{b}_{t}"
        lines := lines ++ integerChoice pi (Array.range l)
        lines := lines.push (ass (app "<" [pi,app "arity" [label]]))
        lines := lines ++ integerChoice s!"pathLabel_{b}_{t+1}" (Array.range n)
        lines := lines.push (ass (eqE s!"pathLabel_{b}_{t+1}" (lookup pi ((Array.range l).map fun j => wordAt j label))))
        for i in [0:d] do
          lines := lines.push (defI s!"pathDigit_{b}_{t}_{i}" (lookup pi ((Array.range l).map fun j => app s!"prefix_{j}_{i}" [label])))
        lines := lines.push (defI s!"pathAddress_{b}_{t+1}" (app "+" [app "*" [toString l,s!"pathAddress_{b}_{t}"],pi]))
      let next := vecSub (vecAdd (betaMul f (vector s!"returnDelta_{t}" d))
          (vecAdd (vector s!"pathDigit_returnB_{t}" d) (vector s!"pathDigit_minusOccurrence_{t}" d)))
        (vecAdd (vector s!"pathDigit_returnA_{t}" d) (vector s!"pathDigit_plusOccurrence_{t}" d))
      for i in [0:d] do
        lines := lines.push s!"(declare-const returnDelta_{t+1}_{i} Int)"
        lines := lines.push (ass (eqE s!"returnDelta_{t+1}_{i}" next[i]!))
      lines := lines.push (defB s!"separated_{t+1}" (disj [s!"separated_{t}",
        app "not" [eqE s!"pathIndex_returnA_{t}" s!"pathIndex_returnB_{t}"]]))
    for b in branches do lines := lines.push (defI b s!"pathAddress_{b}_{c.returnDepth}")
    lines := lines.push (ass s!"separated_{c.returnDepth}")
    lines := lines.push (ass (eqE s!"pathLabel_returnA_{c.returnDepth}" s!"pathLabel_returnB_{c.returnDepth}"))
    lines := lines.push (ass (eqE "plus_0" s!"pathLabel_plusOccurrence_{c.returnDepth}"))
    lines := lines.push (ass (eqE "minus_0" s!"pathLabel_minusOccurrence_{c.returnDepth}"))
    lines := lines.push (ass (disj ((List.range states.size).map fun s => conj [alive s,
      eqE "plus_0" (toString states[s]!.plus),eqE "minus_0" (toString states[s]!.minus),
      vecEq (vector s!"returnDelta_{c.returnDepth}" d) (states[s]!.offset.map intE)])))
  return String.intercalate "\n" lines.toList ++ "\n"

def runFinite (c : Config) (f : Arithmetic) : IO Unit := do
  let out ← IO.getStdout
  let cells ← geometryList c f
  out.putStrLn (Json.mkObj [("event",toJson "complete_bounded_geometry_domain"),
    ("config",toJson c),("arithmetic",toJson f),("geometryCells",toJson cells.size)]).compress
  out.flush
  for i in [0:cells.size] do
    let g := cells[i]!
    let states := statesFor c f g
    let next := { c with
      deterministicBFS := false
      historyNormalForm := false
      outputStem := c.outputStem ++ s!"-geometry-{i}" }
    let base ← match emitGame next f g states with | .ok s => pure s | .error e => throw (IO.userError e)
    out.putStrLn (Json.mkObj [("event",toJson "finite_safety_game"),("geometry",toJson g),
      ("universeStates",toJson states.size),("config",toJson next)]).compress
    out.flush
    BlindTrapConstructor.run next (some base) (toJson f)

end PisotSpec.BlindFiniteTrapConstructor
