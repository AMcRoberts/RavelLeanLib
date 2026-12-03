import Foundations.Substitutions.Dynamics.BlindFiniteTrapConstructor
import Foundations.Substitutions.Dynamics.BlindMassBudget

/-! Exact counts from the full finite behavior game, before source enumeration.
Reduced multi-valued decision diagrams retain the SHARED image choices. The
losing fixed point eliminates the support variables. Burnside over the exact
geometry stabilizer counts source orbits, not graphs, seeds, or descriptions.
Executable Lean, not yet a kernel refinement theorem. Bounds remain explicit.
-/
namespace PisotSpec.BlindFiniteCounting
open Lean BlindTrapConstructor BlindFieldTrapConstructor BlindFiniteTrapConstructor

structure Node where
  level : Nat
  children : Array Nat := #[]
  mass : Nat := 0
  deriving Inhabited
structure Diagram where
  domains : Array Nat
  nodes : Array Node
  unique : Std.HashMap (Nat × Array Nat) Nat := {}
  cache : Std.HashMap (Nat × Nat × Nat) Nat := {}
  work : Nat := 0

def initial (domains : Array Nat) : Diagram :=
  { domains, nodes := #[⟨domains.size,#[],0⟩,⟨domains.size,#[],1⟩] }
def productBetween (a : Array Nat) (lo hi : Nat) : Nat :=
  (List.range (hi-lo)).foldl (fun s j => s*a[lo+j]!) 1

def intern (level : Nat) (children : Array Nat) : StateM Diagram Nat := do
  if children.all (· == children[0]!) then return children[0]!
  let k := (level, children)
  let b ← get
  if let some id := b.unique[k]? then return id
  let mass := children.foldl (fun total child =>
    total + productBetween b.domains (level+1) b.nodes[child]!.level * b.nodes[child]!.mass) 0
  let id := b.nodes.size
  set { b with nodes := b.nodes.push ⟨level,children,mass⟩, unique := b.unique.insert k id }
  return id

partial def combine (isAnd : Bool) (x y : Nat) : StateM Diagram Nat := do
  if x == y then return x
  if isAnd then
    if x == 0 || y == 0 then return 0
    if x == 1 then return y
    if y == 1 then return x
  else
    if x == 1 || y == 1 then return 1
    if x == 0 then return y
    if y == 0 then return x
  let i := min x y
  let j := max x y
  let k : Nat × Nat × Nat := (if isAnd then 1 else 0, i, j)
  let b ← get
  if let some id := b.cache[k]? then return id
  let ni := b.nodes[i]!
  let nj := b.nodes[j]!
  let level := min ni.level nj.level
  let mut children := #[]
  for a in [0:b.domains[level]!] do
    let ci := if ni.level == level then ni.children[a]! else i
    let cj := if nj.level == level then nj.children[a]! else j
    children := children.push (← combine isAnd ci cj)
  let id ← intern level children
  modify fun b => { b with cache := b.cache.insert k id, work := b.work+1 }
  return id

partial def complement (x : Nat) : StateM Diagram Nat := do
  if x < 2 then return 1-x
  let k : Nat × Nat × Nat := (2, x, 0)
  let b ← get
  if let some id := b.cache[k]? then return id
  let node := b.nodes[x]!
  let mut children := #[]
  for child in node.children do children := children.push (← complement child)
  let id ← intern node.level children
  modify fun b => { b with cache := b.cache.insert k id, work := b.work+1 }
  return id

def literal (a i : Nat) : StateM Diagram Nat := do
  let b ← get
  intern a ((Array.range b.domains[a]!).map fun j => if j == i then 1 else 0)
def count (id : Nat) : StateM Diagram Nat := do
  let b ← get
  return productBetween b.domains 0 b.nodes[id]!.level * b.nodes[id]!.mass

/-- Rebuild only live Boolean functions. Intermediate apply results are not
mathematical states and must not accumulate across fixed-point layers. -/
def compact (roots : Array Nat) : StateM Diagram (Array Nat) := do
  let b ← get
  let mut live := Array.replicate b.nodes.size false
  let mut pending := roots
  while !pending.isEmpty do
    let id := pending.back!
    pending := pending.pop
    if live[id]! then continue
    live := live.set! id true
    if id ≥ 2 then pending := pending ++ b.nodes[id]!.children
  let mut remap := (Array.replicate b.nodes.size 0).set! 1 1
  let mut fresh := initial b.domains
  for id in [2:b.nodes.size] do
    if !live[id]! then continue
    let old := b.nodes[id]!
    let (newId,next) := (intern old.level (old.children.map (remap[·]!))).run fresh
    remap := remap.set! id newId
    fresh := next
  set { fresh with work := b.work }
  return remap

/-- Claude, 2026-11-10. The apply cache holds one entry per visited operand pair, so it
can be far larger than the node table; a node-count threshold alone lets it grow without
bound. Rebuild when EITHER table is large. -/
def needCompact : StateM Diagram Bool := do
  let b ← get
  return b.nodes.size > 250000 || b.cache.size > 1500000

/-- Boolean matrix product that rebuilds the diagram between rows when it has grown, keeping
both factors, the finished rows and the caller's live functions `keep`. Returns the product
together with the (possibly renumbered) factors and `keep`. -/
def matrixProduct (a b : Array (Array Nat)) (keep : Array Nat) :
    StateM Diagram (Array (Array Nat) × Array (Array Nat) × Array (Array Nat) × Array Nat) := do
  let n := a.size
  let mut a := a
  let mut b := b
  let mut keep := keep
  let mut result : Array (Array Nat) := #[]
  for i in [0:n] do
    let mut row := #[]
    for j in [0:n] do
      let mut entry := 0
      for k in [0:n] do entry ← combine false entry (← combine true a[i]![k]! b[k]![j]!)
      row := row.push entry
    result := result.push row
    if (← needCompact) then
      let remap ← compact (a.flatten ++ b.flatten ++ result.flatten ++ keep)
      a := a.map fun r => r.map (remap[·]!)
      b := b.map fun r => r.map (remap[·]!)
      result := result.map fun r => r.map (remap[·]!)
      keep := keep.map (remap[·]!)
  return (result,a,b,keep)

structure Rule where
  guard : Nat
  children : Array (Option Nat)

structure Leaf where
  label : Nat
  address : Nat
  position : IVec
  guard : Nat
  deriving Inhabited

/-- Symbolic four-occurrence admission. All four leaves come from one root,
and their guards are functions of the SAME image choices. Difference joins
avoid enumerating quadruples or complete substitutions. Intermediate path
positions are unrestricted exact vectors; only the final overlap is tested
against the finite carrier. -/
def admittedWinning (c : Config) (f : Arithmetic) (g : Geometry)
    (bad : Array Nat) (index : Std.HashMap String Nat) (literals : Array (Array Nat))
    (offsets : Array (Array (Array IVec))) : StateM Diagram (Nat × Json) := do
  let d := f.polynomial.size-1
  let mut possible := 0
  for losing in bad do possible ← combine false possible (← complement losing)
  if possible == 0 then return (0,Json.mkObj [("leafRecords",toJson (0 : Nat))])
  let wFix := (← get).work
  let mut winning := 0
  let mut leafRecords := 0
  let mut returnRecords := 0
  let mut pairRecords := 0
  let mut joins := 0
  for root in [0:c.alphabet] do
    let mut leaves : Array Leaf := #[⟨root,0,Array.replicate d 0,possible⟩]
    for _ in [0:c.returnDepth] do
      let mut next : Array Leaf := #[]
      let mut lookupLeaf : Std.HashMap String Nat := {}
      for leaf in leaves do
        for choice in [0:g.words[leaf.label]!.size] do
          let guard ← combine true leaf.guard literals[leaf.label]![choice]!
          if guard == 0 then continue
          let word := g.words[leaf.label]![choice]!
          for j in [0:word.size] do
            let address := c.imageBound*leaf.address+j
            let position := add (beta f leaf.position) offsets[leaf.label]![choice]![j]!
            let k := (toJson (word[j]!,address,position)).compress
            match lookupLeaf[k]? with
            | some i =>
                let old := next[i]!
                next := next.set! i { old with guard := ← combine false old.guard guard }
            | none =>
                lookupLeaf := lookupLeaf.insert k next.size
                next := next.push ⟨word[j]!,address,position,guard⟩
      leaves := next
    leafRecords := leafRecords+leaves.size
    let mut returns : Array (IVec × Nat) := #[]
    let mut pairs : Array (State × Nat) := #[]
    let mut returnIndex : Std.HashMap String Nat := {}
    let mut pairIndex : Std.HashMap String Nat := {}
    for a in leaves do
      for b in leaves do
        let guard ← combine true a.guard b.guard
        if guard == 0 then continue
        let difference := sub b.position a.position
        let pair : State := ⟨a.label,b.label,difference⟩
        let pk := key pair
        match pairIndex[pk]? with
        | some i => pairs := pairs.set! i (pair,← combine false pairs[i]!.2 guard)
        | none =>
            pairIndex := pairIndex.insert pk pairs.size
            pairs := pairs.push (pair,guard)
        if a.label == b.label && a.address != b.address && !difference.all (· == 0) then
          let rk := (toJson difference).compress
          match returnIndex[rk]? with
          | some i => returns := returns.set! i (difference,← combine false returns[i]!.2 guard)
          | none =>
              returnIndex := returnIndex.insert rk returns.size
              returns := returns.push (difference,guard)
    returnRecords := returnRecords+returns.size
    pairRecords := pairRecords+pairs.size
    for (globalReturn,returnGuard) in returns do
      for (pair,pairGuard) in pairs do
        let displacement := add pair.offset globalReturn
        -- Formation vectors may exceed the sign compiler's box. Reject
        -- outside the seed carrier BEFORE asking for a canonical real sign.
        if !displacement.all (fun x => x.natAbs ≤ f.offsetCap) then continue
        let some state := index[key (canon f pair.plus pair.minus displacement)]? | continue
        let admissible ← combine true returnGuard pairGuard
        if admissible == 0 then continue
        joins := joins+1
        winning ← combine false winning (← combine true admissible (← complement bad[state]!))
  return (winning,Json.mkObj [("leafRecords",toJson leafRecords),("returnDifferenceRecords",toJson returnRecords),
    ("pairDifferenceRecords",toJson pairRecords),("admissibleCarrierJoins",toJson joins),
    ("commonRootRequired",toJson true),("returnDepth",toJson c.returnDepth)])

def compute (c : Config) (f : Arithmetic) (g : Geometry) (states : Array State)
    (bySlots : Bool := false) : StateM Diagram Json := do
  let n := c.alphabet
  let d := f.polynomial.size-1
  let mut slotIndex := Array.replicate n (Array.replicate c.imageBound 0)
  let mut slotCount := 0
  for j in [0:c.imageBound] do
    for a in [0:n] do
      if j < c.arityProfile[a]! then
        slotIndex := slotIndex.modify a (·.set! j slotCount)
        slotCount := slotCount+1
  let mut literals := #[]
  let mut sourceDomain := 1
  for a in [0:n] do
    let mut row := #[]
    let mut someWord := 0
    for i in [0:g.words[a]!.size] do
      let mut image := 1
      if bySlots then
        for j in [0:g.words[a]![i]!.size] do
          image ← combine true image (← literal slotIndex[a]![j]! g.words[a]![i]![j]!)
      else image ← literal a i
      row := row.push image
      someWord ← combine false someWord image
    sourceDomain ← combine true sourceDomain someWord
    literals := literals.push row
  let mut index : Std.HashMap String Nat := {}
  for s in [0:states.size] do index := index.insert (key states[s]!) s
  -- numeric index for rule construction (the string index is kept for the admission join)
  let mut fast : Std.HashMap (Nat × Nat × Array Int) Nat := {}
  for s in [0:states.size] do fast := fast.insert (states[s]!.plus, states[s]!.minus, states[s]!.offset) s
  let offsets := g.words.map fun options => options.map fun w => Id.run do
    let mut v := Array.replicate d 0
    let mut result := #[]
    for a in w do
      result := result.push v
      v := add v g.lengths[a]!
    return result
  let mut rules : Array (Array Rule) := #[]
  let mut indexedChildren := 0
  for s in states do
    let mut row := #[]
    for ip in [0:g.words[s.plus]!.size] do
      for im in [0:g.words[s.minus]!.size] do
        if s.plus == s.minus && ip != im then continue
        let guard ← combine true literals[s.plus]![ip]! literals[s.minus]![im]!
        let mut children := #[]
        let wp := g.words[s.plus]![ip]!
        let wm := g.words[s.minus]![im]!
        for j in [0:wp.size] do
          for k in [0:wm.size] do
            let a := wp[j]!
            let b := wm[k]!
            let v := sub (add (beta f s.offset) offsets[s.minus]![im]![k]!) offsets[s.plus]![ip]![j]!
            if sign f (sub g.lengths[a]! v) > 0 && sign f (add g.lengths[b]! v) > 0 then
              let target := canon f a b v
              children := children.push fast[(target.plus, target.minus, target.offset)]?
              indexedChildren := indexedChildren+1
        row := row.push ⟨guard,children⟩
    rules := rules.push row
  let wRules := (← get).work
  -- A state's value can change in a round only if one of its child states changed in the
  -- previous round (its own value already contains the previous contribution), so unchanged
  -- states are carried over. This is the same synchronous iteration, not a different order.
  let deps : Array (Array Nat) := rules.map fun row => Id.run do
    let mut seen : Std.HashSet Nat := {}
    for r in row do
      for ch in r.children do
        if let some t := ch then seen := seen.insert t
    return seen.toArray
  let mut changed := Array.replicate states.size true
  let mut bad := Array.replicate states.size 0
  let mut rounds := 0
  let mut stabilized := false
  for _ in [0:states.size+1] do
    let mut next := #[]
    for s in [0:states.size] do
      if rounds > 0 && !(deps[s]!.any (changed[·]!)) then
        next := next.push bad[s]!
        continue
      let mut value := bad[s]!
      for rule in rules[s]! do
        let mut loses := 0
        -- Only children that changed in the previous round can add anything: the contribution of
        -- an unchanged child is already contained in bad[s]. Missing targets (coincidence or
        -- envelope exit) are constant and enter in the first round.
        for child in rule.children do
          match child with
          | none => if rounds == 0 then loses := 1
          | some t => if rounds == 0 || changed[t]! then loses ← combine false loses bad[t]!
        if loses != 0 then value ← combine false value (← combine true rule.guard loses)
      next := next.push value
      if (← needCompact) then
        let roots := (literals.flatten ++ (rules.flatten.map (·.guard)) ++ bad ++ next).push sourceDomain
        let remap ← compact roots
        literals := literals.map fun row => row.map (remap[·]!)
        rules := rules.map fun row => row.map fun r => { r with guard := remap[r.guard]! }
        bad := bad.map (remap[·]!)
        next := next.map (remap[·]!)
        sourceDomain := remap[sourceDomain]!
    rounds := rounds+1
    if next == bad then
      stabilized := true
      break
    changed := (Array.range states.size).map fun s => next[s]! != bad[s]!
    bad := next
    if (← needCompact) then
      let roots := (literals.flatten ++ (rules.flatten.map (·.guard)) ++ bad).push sourceDomain
      let remap ← compact roots
      literals := literals.map fun row => row.map (remap[·]!)
      rules := rules.map fun row => row.map fun r => { r with guard := remap[r.guard]! }
      bad := bad.map (remap[·]!)
      sourceDomain := remap[sourceDomain]!
  let wFix := (← get).work
  let mut winning := 0
  let mut admission : Json := .null
  if c.returnDepth == 0 then
    for s in [0:states.size] do
      let state := states[s]!
      if state.offset.all (· == 0) || state.offset == sub g.lengths[state.plus]! g.lengths[state.minus]! then
        winning ← combine false winning (← complement bad[s]!)
  else
    let (value,details) ← admittedWinning c f g bad index literals offsets
    winning := value
    admission := details
  winning ← combine true winning sourceDomain
  let wSeeds := (← get).work
  -- A primitive source has an exit from every nonempty proper letter set.
  -- Apply these exact connectivity cuts before the more expensive power
  -- calculation. No matrix or source tuple is enumerated by these masks.
  for subset in [1:2^n-1] do
    let inside (a : Nat) := subset / 2^a % 2 == 1
    let mut escape := 0
    for a in [0:n] do
      if inside a then
        for i in [0:g.words[a]!.size] do
          if g.words[a]![i]!.any (fun b => !inside b) then
            escape ← combine false escape literals[a]![i]!
    winning ← combine true winning escape
    if (← needCompact) then
      let remap ← compact (literals.flatten.push winning)
      literals := literals.map fun row => row.map (remap[·]!)
      winning := remap[winning]!
  let wCuts := (← get).work
  -- Primitivity is a Boolean function of the shared choices, not a test on
  -- a list of generated matrices. (Claude, 2026-11-10: replaces the symbolic matrix powers.)
  -- The cuts above are exactly strong connectivity. A strongly connected source is primitive
  -- iff its period is 1, and it has period divisible by a prime p iff the letters admit a
  -- surjective colouring by Z/p in which every image letter of a has colour(a)+1. Each such
  -- colouring is a conjunction of one-variable conditions, so it is excluded directly; no
  -- reachability matrix is formed. Letter 0 is given colour 0 (rotation of the colours).
  for p in (List.range (n+1)).filter (fun q => q ≥ 2 && (List.range q).all fun r => r < 2 || q % r != 0) do
    for code in [0:p^(n-1)] do
      let colour (a : Nat) : Nat := if a == 0 then 0 else code / p^(a-1) % p
      if !((List.range p).all fun k => (List.range n).any fun a => colour a == k) then continue
      let mut periodic := winning
      for a in [0:n] do
        if periodic == 0 then break
        let mut ok := 0
        for i in [0:g.words[a]!.size] do
          if g.words[a]![i]!.all (fun b => colour b == (colour a+1) % p) then
            ok ← combine false ok literals[a]![i]!
        periodic ← combine true periodic ok
      if periodic != 0 then winning ← combine true winning (← complement periodic)
      if (← needCompact) then
        let remap ← compact (literals.flatten.push winning)
        literals := literals.map fun row => row.map (remap[·]!)
        winning := remap[winning]!
  let wAper := (← get).work
  let raw ← count winning
  let mut groupSize := 0
  let mut fixedSum := 0
  let mut fixedCounts : Array Json := #[]
  for p in BlindOutcomeLedger.permutations n (List.range n) do
    let pa := p
    if !((Array.range n).all fun a => g.lengths[a]! == g.lengths[pa[a]!]! &&
        c.arityProfile[a]! == c.arityProfile[pa[a]!]!) then continue
    groupSize := groupSize+1
    let mut fixed := winning
    for a in [0:n] do
      let mut condition := 0
      for i in [0:g.words[a]!.size] do
        let mapped := g.words[a]![i]!.map fun b => pa[b]!
        if let some j := (Array.range g.words[pa[a]!]!.size).find? (fun j => g.words[pa[a]!]![j]! == mapped) then
          condition ← combine false condition (← combine true literals[a]![i]! literals[pa[a]!]![j]!)
      fixed ← combine true fixed condition
    let fixedCount ← count fixed
    fixedSum := fixedSum+fixedCount
    fixedCounts := fixedCounts.push (Json.mkObj [("permutation",toJson p),("fixedSources",toJson fixedCount)])
    if (← needCompact) then
      let remap ← compact (literals.flatten.push winning)
      literals := literals.map fun row => row.map (remap[·]!)
      winning := remap[winning]!
  let b ← get
  return Json.mkObj [("stabilized",toJson stabilized),("rounds",toJson rounds),
    ("rawSourceCount",toJson raw),("canonicalSourceCount",toJson (fixedSum/groupSize)),
    ("fixedPointSum",toJson fixedSum),("geometryStabilizerOrder",toJson groupSize),
    ("burnsideIntegral",toJson (fixedSum%groupSize == 0)),("fixedCounts",toJson fixedCounts),
    ("decisionDiagramNodes",toJson b.nodes.size),("universeStates",toJson states.size),
    ("indexedPotentialChildren",toJson indexedChildren),("admission",admission),
    ("stageWork",toJson #[wRules,wFix,wSeeds,wCuts,wAper,b.work]),
    ("decisionOrder",toJson (if bySlots then "occurrences_by_column" else "whole_parent_images"))]

/-- Claude, 2026-11-11. Direct evaluation of ONE geometry cell, for cells whose image-choice
space is small. It computes exactly the quantities of `compute` at depth 0 — sources (one image
per letter, from the cell's own options) that are primitive and have a seam seed whose whole
descendant closure avoids coincidences and envelope exits; and their orbits under the cell's
stabilizer — by running the same transition rules once per image choice instead of propagating
Boolean functions of all choices. The cell, its states and its rules are built blind exactly as
before; only the evaluation of the fixed point differs. Decision diagrams are far slower on
cells where many letters share a length (e.g. 18,432 choices, 391 states: 14 million diagram
operations against about 30 million array steps here). -/
def computeExplicit (c : Config) (f : Arithmetic) (g : Geometry) (states : Array State) : Json := Id.run do
  let n := c.alphabet
  let d := f.polynomial.size-1
  let ns := states.size
  let mut fast : Std.HashMap (Nat × Nat × Array Int) Nat := {}
  for s in [0:ns] do fast := fast.insert (states[s]!.plus, states[s]!.minus, states[s]!.offset) s
  let offsets := g.words.map fun options => options.map fun w => Id.run do
    let mut v := Array.replicate d 0
    let mut result := #[]
    for a in w do
      result := result.push v
      v := add v g.lengths[a]!
    return result
  let wsize := g.words.map (·.size)
  let plusOf := states.map (·.plus)
  let minusOf := states.map (·.minus)
  -- children of every state under every pair of image choices; `ns` marks a losing child
  let mut base : Array Nat := #[]
  let mut table : Array (Array Nat) := #[]
  let mut indexedChildren := 0
  for s in states do
    base := base.push table.size
    for ip in [0:wsize[s.plus]!] do
      for im in [0:wsize[s.minus]!] do
        let mut children : Array Nat := #[]
        if !(s.plus == s.minus && ip != im) then
          let wp := g.words[s.plus]![ip]!
          let wm := g.words[s.minus]![im]!
          for j in [0:wp.size] do
            for k in [0:wm.size] do
              let a := wp[j]!
              let b := wm[k]!
              let v := sub (add (beta f s.offset) offsets[s.minus]![im]![k]!) offsets[s.plus]![ip]![j]!
              if sign f (sub g.lengths[a]! v) > 0 && sign f (add g.lengths[b]! v) > 0 then
                let target := canon f a b v
                children := children.push ((fast[(target.plus, target.minus, target.offset)]?).getD ns)
                indexedChildren := indexedChildren+1
        table := table.push children
  let seeds := (Array.range ns).filter fun s =>
    let state := states[s]!
    state.offset.all (· == 0) || state.offset == sub g.lengths[state.plus]! g.lengths[state.minus]!
  let masks := g.words.map fun options => options.map fun w => w.foldl (fun m b => m ||| (1 <<< b)) 0
  let full := (1 <<< n) - 1
  -- stabilizer of the cell and its action on image choices
  let mut perms : Array (Array Nat) := #[]
  let mut action : Array (Array (Array (Option Nat))) := #[]
  for p in BlindOutcomeLedger.permutations n (List.range n) do
    if !((Array.range n).all fun a => g.lengths[a]! == g.lengths[p[a]!]! &&
        c.arityProfile[a]! == c.arityProfile[p[a]!]!) then continue
    perms := perms.push p
    action := action.push ((Array.range n).map fun a => g.words[a]!.map fun w =>
      let mapped := w.map fun b => p[b]!
      (Array.range g.words[p[a]!]!.size).find? fun j => g.words[p[a]!]![j]! == mapped)
  let total := wsize.foldl (· * ·) 1
  let mut choice := Array.replicate n 0
  let mut seen := Array.replicate ns 0
  let mut lost := Array.replicate ns 0
  let mut queue := Array.replicate ns 0
  let mut stamp := 0
  let mut raw := 0
  let mut fixed := Array.replicate perms.size 0
  for _ in [0:total] do
    stamp := stamp+1
    let mut size := 0
    for s in seeds do
      if seen[s]! != stamp then
        seen := seen.set! s stamp
        queue := queue.set! size s
        size := size+1
    let mut head := 0
    while head < size do
      let s := queue[head]!
      head := head+1
      let children := table[base[s]! + choice[plusOf[s]!]! * wsize[minusOf[s]!]! + choice[minusOf[s]!]!]!
      for t in children do
        if t == ns then lost := lost.set! s stamp
        else if seen[t]! != stamp then
          seen := seen.set! t stamp
          queue := queue.set! size t
          size := size+1
    let mut changed := true
    while changed do
      changed := false
      for back in [0:size] do
        let s := queue[size-1-back]!
        if lost[s]! != stamp then
          let children := table[base[s]! + choice[plusOf[s]!]! * wsize[minusOf[s]!]! + choice[minusOf[s]!]!]!
          if children.any (fun t => t != ns && lost[t]! == stamp) then
            lost := lost.set! s stamp
            changed := true
    if seeds.any (fun s => lost[s]! != stamp) then
      -- primitivity: the (n-1)^2+1 power of the incidence relation is full
      let adjacency := (Array.range n).map fun a => masks[a]![choice[a]!]!
      let mut reach := adjacency
      for _ in [0:(n-1)*(n-1)] do
        reach := reach.map fun row => Id.run do
          let mut next := 0
          for b in [0:n] do
            if (row >>> b) &&& 1 == 1 then next := next ||| adjacency[b]!
          return next
      if reach.all (· == full) then
        raw := raw+1
        for pi in [0:perms.size] do
          let p := perms[pi]!
          if (Array.range n).all (fun a => action[pi]![a]![choice[a]!]! == some choice[p[a]!]!) then
            fixed := fixed.modify pi (· + 1)
    let mut position := 0
    let mut carry := true
    while carry && position < n do
      if choice[position]! + 1 < wsize[position]! then
        choice := choice.set! position (choice[position]! + 1)
        carry := false
      else
        choice := choice.set! position 0
        position := position+1
  let groupSize := perms.size
  let fixedSum := fixed.foldl (· + ·) 0
  let fixedCounts := (Array.range perms.size).map fun pi =>
    Json.mkObj [("permutation",toJson perms[pi]!),("fixedSources",toJson fixed[pi]!)]
  return Json.mkObj [("stabilized",toJson true),("rounds",toJson (0 : Nat)),
    ("rawSourceCount",toJson raw),("canonicalSourceCount",toJson (fixedSum/groupSize)),
    ("fixedPointSum",toJson fixedSum),("geometryStabilizerOrder",toJson groupSize),
    ("burnsideIntegral",toJson (fixedSum%groupSize == 0)),("fixedCounts",toJson fixedCounts),
    ("decisionDiagramNodes",toJson (0 : Nat)),("universeStates",toJson ns),
    ("indexedPotentialChildren",toJson indexedChildren),("admission",Json.null),
    ("imageChoicesEvaluated",toJson total),
    ("decisionOrder",toJson "explicit_image_choices")]

/-! ### A priori offset cap per geometry cell (Claude, 2026-11-17; ported from the exact census MTrap25)

`capOf` bounds the power-basis coefficients of every reachable overlapping offset from the cell's lengths,
the largest digit l1-norm `T`, an integer bound `H ≥ β`, a Schur–Cohn margin `k` (all non-Perron roots
have modulus < 1 - 1/k) and the field discriminant: expanding coordinate ≤ Eb, contracting coordinates
≤ T·k, coefficients by the inverse Vandermonde bound. Same carrier logic as `AlgebraicOverlapCarrier`. -/

def capTrim (p : Array Int) : Array Int := Id.run do
  let mut q := p
  while q.size > 0 && q.back! == 0 do q := q.pop
  return q

partial def capInsideCount (f0 : Array Int) : Option Nat :=
  let f := capTrim f0
  let m := f.size - 1
  if m == 0 then some 0 else
  let a0 := f[0]!; let am := f[m]!
  let rev := f.reverse
  if am.natAbs > a0.natAbs then
    let g := (List.range f.size).toArray.map fun i => am * f[i]! - a0 * rev[i]!
    (capInsideCount (g.extract 1 g.size)).map (· + 1)
  else if am.natAbs < a0.natAbs then
    let g := (List.range f.size).toArray.map fun i => a0 * rev[i]! - am * f[i]!
    (capInsideCount (g.extract 1 g.size)).map fun k => m - (k + 1)
  else none

def capScaled (p : Array Int) (num den : Nat) : Array Int :=
  let d := p.size - 1
  (List.range p.size).toArray.map fun j => p[j]! * (Int.ofNat num) ^ j * (Int.ofNat den) ^ (d - j)

/-- some k: every non-Perron root has modulus < (k-1)/k (exact Schur–Cohn count). -/
def capMargin (p : Array Int) : Option Nat := Id.run do
  let d := p.size - 1
  if d ≤ 1 then return some 1
  let mut k := 2
  for _ in [0:40] do
    match capInsideCount (capScaled p (k - 1) k) with
    | some c => if c == d - 1 then return some k
    | none => pure ()
    k := 2 * k
  return none

def capBareiss (A0 : Array (Array Int)) : Int := Id.run do
  let n := A0.size
  let mut A := A0
  let mut prev : Int := 1
  let mut sgn : Int := 1
  for k in [0:n] do
    let mut piv := k
    while piv < n && A[piv]![k]! == 0 do piv := piv + 1
    if piv == n then return 0
    if piv != k then
      let t := A[k]!; A := A.set! k A[piv]!; A := A.set! piv t; sgn := -sgn
    for i in [k+1:n] do
      let row := (List.range n).toArray.map fun j =>
        if j ≤ k then (if j == k then 0 else A[i]![j]!) else (A[i]![j]! * A[k]![k]! - A[i]![k]! * A[k]![j]!) / prev
      A := A.set! i row
    prev := A[k]![k]!
  return sgn * A[n-1]![n-1]!

def capDisc (p : Array Int) : Nat :=
  let d := p.size - 1
  if d ≤ 1 then 1 else
  let dp := (List.range d).toArray.map fun i => Int.ofNat (i + 1) * p[i+1]!
  let sz := 2 * d - 1
  let rowOf (q : Array Int) (shift : Nat) : Array Int :=
    (List.range sz).toArray.map fun c =>
      let e := (q.size - 1) - (c - shift)
      if c < shift || c - shift ≥ q.size then 0 else q[e]!
  let rows := ((List.range (d - 1)).toArray.map (rowOf p ·)) ++ ((List.range d).toArray.map (rowOf dp ·))
  (capBareiss rows).natAbs

def capOf (p : Array Int) (H margin disc : Nat) (ell : Array (Array Int)) (T : Nat) : Nat := Id.run do
  let d := p.size - 1
  let absSumH (c : Array Int) (R : Nat) : Nat := (List.range c.size).foldl (fun s k => s + c[k]!.natAbs * R ^ k) 0
  let Eb := ell.foldl (fun m c => max m (absSumH c H)) 0
  if d == 1 then return Eb + 1
  let Ec := T * margin
  let U (R : Nat) : Nat := (List.range p.size).foldl (fun s k => if k == 0 then s else s + k * p[k]!.natAbs * R ^ (k - 1)) 0
  let U1 := U 1; let Ub := U H
  let qb := absSumH p H; let qc := absSumH p 1
  let num := Eb * qb * U1 ^ (d - 1) + (d - 1) * Ec * qc * Ub * U1 ^ (d - 2)
  return (num + disc - 1) / disc + 1

/-- The computed offset cap of one geometry cell: digits are differences of image-prefix offsets. -/
def cellOffsetCap (c : Config) (f : Arithmetic) (g : Geometry) : Option Nat := do
  let d := f.polynomial.size - 1
  let margin ← capMargin f.polynomial
  let prefixes : Array (Array Int) := (g.words.foldl (fun acc options => acc ++ options.foldl (fun acc2 w => Id.run do
    let mut v := Array.replicate d (0 : Int)
    let mut res := acc2
    for a in w do
      res := res.push v
      v := (List.range d).toArray.map fun i => v[i]! + g.lengths[a]![i]!
    return res) #[]) #[])
  let mut T := 0
  for u in prefixes do
    for v in prefixes do
      T := max T ((List.range d).foldl (fun s i => s + (v[i]! - u[i]!).natAbs) 0)
  return capOf f.polynomial (c.imageBound + 1) margin (capDisc f.polynomial) g.lengths T

/-- Certify the one-unit budget directly on shared image boxes. -/
def runMassBudget (c : Config) (f : Arithmetic) : IO Unit := do
  unless c.returnDepth == 0 && c.selfOccurrences.isNone && c.lengthNormalization == "principal_module" do
    throw (IO.userError "mass budget requires the census seeds, all self-counts and principal_module length rays")
  let cells ← if c.geometryMode == "cofactor" then IO.ofExcept (BlindMassBudget.cofactorGeometries c f)
    else geometryList c f
  let out ← IO.getStdout
  let mut nc := 0
  let mut escapes := 0
  let mut bound := 0
  let mut tested := 0
  for g in cells do
    let some cap := cellOffsetCap c f g | throw (IO.userError "could not derive the offset cap")
    if (← IO.getEnv "BLIND_PROFILE").isSome then
      IO.eprintln (← BlindMassBudget.certifyTimed c { f with offsetCap := cap } g)
    let result ← IO.ofExcept (BlindMassBudget.certify c { f with offsetCap := cap } g)
    let copies := BlindMassBudget.labelMultiplier c g
    nc := nc + copies * result.closed
    escapes := escapes + copies * result.escape
    bound := bound + copies * result.trialCap
    tested := tested + result.checkedRows
    out.putStrLn (Json.mkObj [("event","mass_budget_cell"),("field",toJson f.polynomial),
      ("profile",toJson c.arityProfile),("geometry",toJson g),("labelMultiplier",toJson copies),
      ("offsetCap",toJson cap),("certificates",toJson result)]).compress
  out.putStrLn (Json.mkObj [("event","mass_budget_profile_complete"),("field",toJson f.polynomial),
    ("profile",toJson c.arityProfile),("cells",toJson cells.size),("labelledClosed",toJson nc),
    ("labelledEscaping",toJson escapes),("trialCapSum",toJson bound),("rowChecks",toJson tested)]).compress
  out.flush

def runCount (c : Config) (f : Arithmetic) (bySlots : Bool := false) : IO Unit := do
  if c.selfOccurrences.isSome then
    throw (IO.userError "symbolic count covers all self-occurrence counts; remove the optional SELF shard")
  let out ← IO.getStdout
  let cells ← geometryList c f
  let mut canonical := 0
  for i in [0:cells.size] do
    let g := cells[i]!
    -- BLIND_COMPUTED_OFFSET_CAP: the offset box of this cell is the computed a priori cap, not B
    let f ← if (← IO.getEnv "BLIND_COMPUTED_OFFSET_CAP").isSome then
        match cellOffsetCap c f g with
        | some cap => pure { f with offsetCap := cap }
        | none => throw (IO.userError s!"no Schur–Cohn margin for {f.polynomial}")
      else pure f
    let t0 ← IO.monoMsNow
    let states := statesFor c f g
    unless c.stateBudget ≥ states.size do throw (IO.userError "symbolic count requires graph budget >= entire finite state universe")
    let t1 ← IO.monoMsNow
    let domains := if bySlots then Array.replicate (c.arityProfile.foldl (·+·) 0) c.alphabet
      else g.words.map (·.size)
    -- Cells with a small image-choice space are evaluated directly when BLIND_EXPLICIT_LIMIT is set
    -- (depth 0 only); the answer is the same function value, computed without decision diagrams.
    let explicitLimit := ((← IO.getEnv "BLIND_EXPLICIT_LIMIT").bind String.toNat?).getD 0
    let choiceSpace := g.words.foldl (fun s w => s*w.size) 1
    let result := if c.returnDepth == 0 && choiceSpace ≤ explicitLimit then computeExplicit c f g states
      else ((compute c f g states bySlots).run (initial domains)).1
    unless (result.getObjValAs? Bool "stabilized").toOption == some true &&
        (result.getObjValAs? Bool "burnsideIntegral").toOption == some true do
      throw (IO.userError "symbolic fixed-point/count consistency failure")
    canonical := canonical+(result.getObjValAs? Nat "canonicalSourceCount").toOption.getD 0
    if (← IO.getEnv "BLIND_TIMING").isSome then
      IO.eprintln s!"TIMING cell {i} states {states.size} statesMs {t1-t0} computeMs {(← IO.monoMsNow)-t1}"
    out.putStrLn (Json.mkObj [("event",toJson "symbolic_behavior_count"),("config",toJson c),
      ("arithmetic",toJson f),("geometry",toJson g),("geometryIndex",toJson i),("count",result),
      ("offsetWallHits",toJson (if c.returnDepth == 0 then offsetWallHits c f g states else 0)),
      ("cellOffsetCap",toJson f.offsetCap)]).compress
    out.flush
  out.putStrLn (Json.mkObj [("event",toJson "symbolic_profile_finished"),("config",toJson c),
    ("arithmetic",toJson f),("geometryCells",toJson cells.size),("canonicalSources",toJson canonical)]).compress
  out.flush

end PisotSpec.BlindFiniteCounting
