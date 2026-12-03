import Lean
import Foundations.Substitutions.Dynamics.BlindOutcomeLedger

/-!
Blind bounded construction of complete NC overlap graphs. Source words, their
positive eigenlengths, beta, overlap labels and offsets are solved together.
No incidence matrix, factor list, NC census or supplied trap is an input.

The external real-algebraic solver produces candidates, not Lean certificates.
Every legal indexed child must remain in the NC graph. Graphs are quotiented
by exchanging the sheets. Duplicate state slots allow supports smaller than
the stated budget. A separate mode demands a literal four-occurrence return
witness in an actual substitution word, with shared source variables.
-/

namespace PisotSpec.BlindTrapConstructor
open Lean
open BlindOutcomeLedger (canonicalSource permutations renameSource)

structure Config where
  alphabet : Nat
  imageBound : Nat
  stateBudget : Nat
  returnDepth : Nat := 0 -- zero: either seam; positive: common-source return
  timeoutMs : Nat := 20000
  modelLimit : Nat := 10000
  outputStem : String
  arityProfile : Array Nat := #[]
  solverTactic : String := "smt"
  priorCandidates : String := ""
  historyNormalForm : Bool := true
  deterministicBFS : Bool := true
  betaSlices : Nat := 1
  betaSlice : Nat := 0
  selfOccurrences : Option Nat := none
  returnEncoding : String := "paths"
  charpolyAnchor : Bool := true
  firstCycleLengths : Array Nat := #[]
  fieldDegree : Nat := 0 -- zero: domain checked after construction
  complexPairs : Nat := 0
  lengthNormalization : String := "first_tile"
  geometryMode : String := "palette"
  deriving ToJson

def app (f : String) (xs : List String) : String := "(" ++ f ++ " " ++ " ".intercalate xs ++ ")"
def conj (xs : List String) : String := if xs.isEmpty then "true" else app "and" xs
def disj (xs : List String) : String := if xs.isEmpty then "false" else app "or" xs
def sumE (xs : List String) : String := if xs.isEmpty then "0" else app "+" xs
def eqE (a b : String) : String := app "=" [a,b]
def lookup (v : String) (xs : Array String) : String :=
  (List.range xs.size).foldr (fun i rest => app "ite" [eqE v (toString i),xs[i]!,rest]) "0"
def ar (a : Nat) : String := s!"arity_{a}"
def wd (a j : Nat) : String := s!"word_{a}_{j}"
def plen (a : String) : String := app "tileLength" [a]
def wordAt (j : Nat) (a : String) : String := app s!"column_{j}" [a]
def preAt (j : Nat) (a : String) : String := app s!"prefix_{j}" [a]

/-- Finite source/state choices are Boolean selectors, not unconstrained real
variables with integrality-like disjunctions. The only real unknowns left are
the geometric quantities. This is an exact encoding of the same domains. -/
def finiteChoice (name : String) (choices : Array Nat) : Array String := Id.run do
  if choices.size == 1 then return #[s!"(define-fun {name} () Real {choices[0]!})"]
  let mut lines := #[]
  for i in [0:choices.size] do lines := lines.push s!"(declare-const {name}_choice_{i} Bool)"
  lines := lines.push ("(assert " ++ disj ((List.range choices.size).map fun i => s!"{name}_choice_{i}") ++ ")")
  for i in [0:choices.size] do
    for j in [i+1:choices.size] do
      lines := lines.push s!"(assert (not (and {name}_choice_{i} {name}_choice_{j})))"
  let term := (List.range choices.size).foldr
    (fun i rest => app "ite" [s!"{name}_choice_{i}",toString choices[i]!,rest]) "0"
  return lines.push s!"(define-fun {name} () Real {term})"

def binomial (n k : Nat) : Nat := Id.run do
  let mut row := (Array.replicate (k+1) 0).set! 0 1
  for _ in [0:n] do
    let old := row
    for j in [1:k+1] do row := row.set! j (old[j]!+old[j-1]!)
  return row[k]!

def mulPolynomialExpr (a b : Array String) : Array String :=
  (Array.range (a.size+b.size-1)).map fun k =>
    sumE ((List.range a.size).filterMap fun i =>
      if i ≤ k && k-i < b.size then some (app "*" [a[i]!,b[k-i]!]) else none)

def emit (c : Config) : Except String String := do
  unless c.lengthNormalization == "first_tile" do throw "real backend requires first_tile normalization"
  unless c.alphabet ≥ 2 && c.imageBound ≥ 2 && c.stateBudget ≥ 1 do
    throw "require alphabet>=2, imageBound>=2, stateBudget>=1"
  let n := c.alphabet
  let l := c.imageBound
  let q := c.stateBudget
  unless c.arityProfile.isEmpty || (c.arityProfile.size == n &&
      c.arityProfile.all (fun a => 1 ≤ a && a ≤ l)) do throw "invalid arity profile"
  unless c.betaSlices > 0 && c.betaSlice < c.betaSlices do throw "invalid beta interval shard"
  unless c.firstCycleLengths.isEmpty ||
      (c.firstCycleLengths.all (fun k => 1 ≤ k && k ≤ n) && c.firstCycleLengths.foldl (·+·) 0 ≤ n) do
    throw "invalid first-column cycle signature"
  unless c.fieldDegree == 0 || (c.fieldDegree ≤ n && 2*c.complexPairs < c.fieldDegree) do
    throw "invalid Pisot field degree/root signature"
  let mut lines : Array String := #["(set-logic QF_NRA)","(set-option :produce-models true)",
    s!"(set-option :timeout {c.timeoutMs})"]
  let declare (name : String) := s!"(declare-const {name} Real)"
  let assertE (e : String) := s!"(assert {e})"
  lines := lines.push (declare "beta")
  lines := lines.push (assertE (conj [app ">" ["beta","1"],app "<=" ["beta",toString l]]))
  let scaledBeta := app "*" [toString c.betaSlices,"beta"]
  lines := lines.push (assertE (conj [
    app ">" [scaledBeta,toString (c.betaSlices+(l-1)*c.betaSlice)],
    app "<=" [scaledBeta,toString (c.betaSlices+(l-1)*(c.betaSlice+1))]]))
  for a in [0:n] do
    lines := lines.push (declare s!"length_{a}")
    lines := lines.push (assertE (app ">" [s!"length_{a}","0"]))
    -- Short connecting paths and beta<=l give these exact normalized bounds.
    let b := toString (l^(n-1))
    lines := lines.push (assertE (conj [app "<=" [s!"length_{a}",b],
      app ">=" [app "*" [b,s!"length_{a}"],"1"]]))
    lines := lines ++ finiteChoice (ar a) (if c.arityProfile.isEmpty then
      (Array.range l).map (·+1) else #[c.arityProfile[a]!])
    for j in [0:l] do
      lines := lines ++ finiteChoice (wd a j) (if !c.arityProfile.isEmpty && c.arityProfile[a]! ≤ j
        then #[0] else Array.range n)
      lines := lines.push (assertE (app "=>" [app "<=" [ar a,toString j],eqE (wd a j) "0"]))
    -- A primitive source on >=2 labels cannot have a self-only image.
    lines := lines.push (assertE (disj ((List.range l).map fun j => conj
      [app "<" [toString j,ar a],app "not" [eqE (wd a j) (toString a)]])))
  lines := lines.push "(assert (= length_0 1))"
  if let some count := c.selfOccurrences then
    let terms := (List.range n).flatMap fun a => (List.range l).map fun j =>
      app "ite" [conj [app "<" [toString j,ar a],eqE (wd a j) (toString a)],"1","0"]
    lines := lines.push (assertE (eqE (sumE terms) (toString count)))
  if !c.arityProfile.isEmpty then
    let smallest := c.arityProfile.foldl min l
    let largest := c.arityProfile.foldl max 0
    if smallest < largest then
      -- Min/max length conservation, and propagation through the primitive
      -- source graph, make both arity bounds strict for a nonuniform source.
      lines := lines.push (assertE (conj [app ">" ["beta",toString smallest],
        app "<" ["beta",toString largest]]))
    -- Relabel inside equal-arity blocks to order their positive tile lengths.
    for a in [0:n] do
      for b in [a+1:n] do
        if c.arityProfile[a]! == c.arityProfile[b]! then
          lines := lines.push (assertE (app "<=" [s!"length_{a}",s!"length_{b}"]))
    if smallest < largest then
      for a in [0:n] do
        if c.arityProfile[a]! == smallest || c.arityProfile[a]! == largest then
          -- A minimum-arity image has a longer child; a maximum-arity image
          -- has a shorter child. Ordered lengths within equal-arity blocks
          -- turn this into a source-choice clause before nonlinear geometry.
          let up := c.arityProfile[a]! == smallest
          let allowed := (List.range n).filter fun b =>
            c.arityProfile[b]! != c.arityProfile[a]! || (if up then a < b else b < a)
          let step := disj ((List.range c.arityProfile[a]!).map fun j =>
            disj (allowed.map fun b => eqE (wd a j) (toString b)))
          lines := lines.push (assertE step)
    if c.arityProfile[0]! == smallest && smallest < largest then
      let next := (c.arityProfile.filter (smallest < ·)).foldl min l
      -- If beta is below the next arity, a shortest tile must have the
      -- smallest arity. Our normalization then makes every length at least 1.
      lines := lines.push (assertE (app "=>" [app "<" ["beta",toString next],
        conj ((List.range n).map fun a => app ">=" [s!"length_{a}","1"])]))
  -- In n iterations every letter reaches a branching letter. Applying the
  -- length equation at a shortest tile gives beta^n >= 2.
  lines := lines.push (assertE (app ">=" [app "*" (List.replicate n "beta"),"2"]))
  lines := lines.push s!"(define-fun tileLength ((a Real)) Real {lookup "a" ((Array.range n).map fun a => s!"length_{a}")})"
  lines := lines.push s!"(define-fun arity ((a Real)) Real {lookup "a" ((Array.range n).map ar)})"
  for j in [0:l] do
    lines := lines.push s!"(define-fun column_{j} ((a Real)) Real {lookup "a" ((Array.range n).map fun a => wd a j)})"
  for j in [0:l+1] do
    lines := lines.push s!"(define-fun prefix_{j} ((a Real)) Real {sumE ((List.range j).map fun k => plen (wordAt k "a"))})"
  -- Necessary endpoint paths, with shared source choices. These are separate
  -- first-only and last-only paths; we do NOT replace unequal-length overlap
  -- dynamics with a two-column synchronizing automaton.
  for a in [0:n] do
    lines := lines.push s!"(define-fun firstIter_0_{a} () Real {a})"
    lines := lines.push s!"(define-fun lastIter_0_{a} () Real {a})"
  for t in [1:n+1] do
    for a in [0:n] do
      lines := lines.push s!"(define-fun firstIter_{t}_{a} () Real {wordAt 0 s!"firstIter_{t-1}_{a}"})"
      let previous := s!"lastIter_{t-1}_{a}"
      let lastIndex := app "-" [app "arity" [previous],"1"]
      lines := lines.push s!"(define-fun lastIter_{t}_{a} () Real {lookup lastIndex ((Array.range l).map fun j => wordAt j previous)})"
    lines := lines.push s!"(define-fun firstPower_{t} ((a Real)) Real {lookup "a" ((Array.range n).map fun a => s!"firstIter_{t}_{a}")})"
    lines := lines.push s!"(define-fun lastPower_{t} ((a Real)) Real {lookup "a" ((Array.range n).map fun a => s!"lastIter_{t}_{a}")})"
  if !c.firstCycleLengths.isEmpty then
    -- This is a source-action shard, not a polynomial-factor restriction.
    -- Every finite first-column map has exactly one such cycle signature.
    for period in [1:n+1] do
      let cyclic := (List.range n).map fun a => app "ite" [
        conj (eqE s!"firstIter_{period}_{a}" (toString a) ::
          ((List.range (period-1)).map fun t => app "not" [eqE s!"firstIter_{t+1}_{a}" (toString a)])),
        "1","0"]
      let wanted := period*(c.firstCycleLengths.filter (· == period)).size
      lines := lines.push (assertE (eqE (sumE cyclic) (toString wanted)))
  for a in [0:n] do
    let total := sumE ((List.range l).map fun j => app "ite"
      [app "<" [toString j,ar a],plen (wd a j),"0"])
    lines := lines.push (assertE (eqE (app "*" ["beta",s!"length_{a}"]) total))
  if c.charpolyAnchor || c.fieldDegree > 0 then
    -- Redundant algebraic consequence of the SAME unknown source words and
    -- their positive eigenlength equation. No polynomial/factor catalogue is
    -- supplied: every coefficient below is derived from the word choices.
    for a in [0:n] do
      for b in [0:n] do
        let entry := sumE ((List.range l).map fun j => app "ite"
          [conj [app "<" [toString j,ar b],eqE (wd b j) (toString a)],"1","0"])
        lines := lines.push s!"(define-fun sourceM_{a}_{b} () Real {entry})"
        lines := lines.push s!"(define-fun sourcePow_1_{a}_{b} () Real sourceM_{a}_{b})"
    for k in [2:n+1] do
      for a in [0:n] do
        for b in [0:n] do
          let entry := sumE ((List.range n).map fun z =>
            app "*" [s!"sourcePow_{k-1}_{a}_{z}",s!"sourceM_{z}_{b}"])
          lines := lines.push s!"(define-fun sourcePow_{k}_{a}_{b} () Real {entry})"
    lines := lines.push "(define-fun sourceCoef_0 () Real 1)"
    lines := lines.push "(define-fun sourceHorner_0 () Real 1)"
    for k in [1:n+1] do
      lines := lines.push s!"(define-fun sourceTrace_{k} () Real {sumE ((List.range n).map fun a => s!"sourcePow_{k}_{a}_{a}")})"
      let numerator := sumE ((List.range k).map fun j =>
        app "*" [s!"sourceCoef_{k-j-1}",s!"sourceTrace_{j+1}"])
      let coefficient := app "-" [app "/" [numerator,toString k]]
      lines := lines.push s!"(define-fun sourceCoef_{k} () Real {coefficient})"
      lines := lines.push s!"(define-fun sourceHorner_{k} () Real {app "+" [app "*" ["beta",s!"sourceHorner_{k-1}"],s!"sourceCoef_{k}"]})"
    lines := lines.push (assertE (eqE s!"sourceHorner_{n}" "0"))
  if c.fieldDegree > 0 then
    let degree := c.fieldDegree
    let reals := degree-1-2*c.complexPairs
    let mut polynomial := #["(- beta)","1"]
    for i in [0:reals] do
      let a := s!"stableReal_{i}"
      lines := lines.push (declare a)
      lines := lines.push (assertE (conj [app "<" ["(- 1)",a],app "<" [a,"1"]]))
      if i > 0 then lines := lines.push (assertE (app "<=" [s!"stableReal_{i-1}",a]))
      polynomial := mulPolynomialExpr polynomial #[app "-" [a],"1"]
    for i in [0:c.complexPairs] do
      let u := s!"stablePairLinear_{i}"
      let v := s!"stablePairConstant_{i}"
      lines := lines.push (declare u)
      lines := lines.push (declare v)
      -- t^2+u*t+v: a nonreal conjugate pair of modulus sqrt(v)<1.
      lines := lines.push (assertE (conj [app "<" ["0",v],app "<" [v,"1"],
        app "<" [app "*" [u,u],app "*" ["4",v]]]))
      polynomial := mulPolynomialExpr polynomial #[v,u,"1"]
    for j in [0:degree] do
      let k := degree-j
      let bound := binomial (degree-1) k + l*binomial (degree-1) (k-1)
      let raw := s!"perronIntegerChoice_{j}"
      lines := lines ++ finiteChoice raw (Array.range (2*bound+1))
      lines := lines.push s!"(define-fun perronCoef_{j} () Real {app "-" [raw,toString bound]})"
      lines := lines.push (assertE (eqE s!"perronCoef_{j}" polynomial[j]!))
    lines := lines.push s!"(define-fun perronCoef_{degree} () Real 1)"
    lines := lines.push "(assert (not (= perronCoef_0 0)))"
    -- The monic integer polynomial has one root beta>1, all others strictly
    -- inside the unit disk, and nonzero constant. Thus it is the minimal
    -- polynomial: a proper monic integer factor without beta would have
    -- nonzero integer constant of modulus <1. No catalogue/count is used.
    -- Enforce its divisibility into the original source characteristic
    -- polynomial coefficientwise. The quotient is allowed to be 1 (d=n).
    let mut remainder := (Array.range (n+1)).map fun j => s!"sourceCoef_{n-j}"
    let mut quotient := Array.replicate (n-degree+1) "0"
    for step in [0:n-degree+1] do
      let k := n-step
      let leading := remainder[k]!
      quotient := quotient.set! (k-degree) leading
      let old := remainder
      for j in [0:degree+1] do
        let atIndex := k-degree+j
        let term := app "-" [old[atIndex]!,app "*" [leading,s!"perronCoef_{j}"]]
        let name := s!"sourceDivision_{step}_{atIndex}"
        lines := lines.push s!"(define-fun {name} () Real {term})"
        remainder := remainder.set! atIndex name
    for j in [0:degree] do lines := lines.push (assertE (eqE remainder[j]! "0"))
    let qvalue := quotient.toList.foldr (fun a acc => app "+" [a,app "*" ["beta",acc]]) "0"
    lines := lines.push (assertE (app "not" [eqE qvalue "0"]))
    if n-degree == 1 then
      lines := lines.push (assertE (conj [app "<" [app "-" ["beta"],quotient[0]!],
        app "<" [quotient[0]!,"beta"]]))
    if n-degree == 2 then
      let b2 := app "*" ["beta","beta"]
      let q0 := quotient[0]!
      let q1 := quotient[1]!
      -- Elementary radius condition for a real monic quadratic: its endpoint
      -- values at +/-beta are positive and its root product has modulus <beta^2.
      lines := lines.push (assertE (conj [app "<" [app "-" [b2],q0],app "<" [q0,b2],
        app ">" [sumE [b2,app "*" [q1,"beta"],q0],"0"],
        app ">" [sumE [b2,app "-" [app "*" [q1,"beta"]],q0],"0"]]))
  -- Same positive matrix-power criterion used by the spectral machine.
  for a in [0:n] do
    for b in [0:n] do
      let edge := disj ((List.range l).map fun j => conj
        [app "<" [toString j,ar a],eqE (wd a j) (toString b)])
      lines := lines.push s!"(define-fun edge_{a}_{b} () Bool {edge})"
      lines := lines.push s!"(define-fun reach_0_{a}_{b} () Bool {if a == b then "true" else "false"})"
  let exponent := (n-1)*(n-1)+1
  for t in [0:exponent] do
    for a in [0:n] do
      for b in [0:n] do
        let step := disj ((List.range n).map fun z => conj [s!"reach_{t}_{a}_{z}",s!"edge_{z}_{b}"])
        lines := lines.push s!"(declare-const reach_{t+1}_{a}_{b} Bool)"
        lines := lines.push (assertE (eqE s!"reach_{t+1}_{a}_{b}" step))
  for a in [0:n] do
    for b in [0:n] do lines := lines.push (assertE s!"reach_{exponent}_{a}_{b}")
  if c.deterministicBFS then
    lines := lines.push (declare "nodeCount")
    lines := lines.push (assertE (conj [app "<=" ["1","nodeCount"],app "<=" ["nodeCount",toString q]]))
  for v in [0:q] do
    lines := lines.push (declare s!"delta_{v}")
    for name in [s!"plus_{v}",s!"minus_{v}"] do
      lines := lines ++ finiteChoice name (Array.range n)
    let p := s!"plus_{v}"
    let m := s!"minus_{v}"
    let d := s!"delta_{v}"
    lines := lines.push (assertE (conj [app "<" [d,plen p],app "<" [app "-" [plen m],d]]))
    -- Canonical sheet orientation, excluding coincidences exactly.
    lines := lines.push (assertE (disj [app "<" [p,m],conj [eqE p m,app ">" [d,"0"]]]))
  -- A derived normalization, not a restriction to uniform sources. If all
  -- arities are t, positivity and primitivity force beta=t and all normalized
  -- lengths to be 1. Seam/actual-return descendants then have offset zero.
  -- Restricting to the seed's reachable closure gives such a bounded witness.
  for t in [2:l+1] do
    let uniform := conj ((List.range n).map fun a => eqE (ar a) (toString t))
    let normal := conj (eqE "beta" (toString t) ::
      ((List.range n).map fun a => eqE s!"length_{a}" "1") ++
      ((List.range q).map fun v => eqE s!"delta_{v}" "0"))
    lines := lines.push (assertE (app "=>" [uniform,normal]))
  for t in [1:n+1] do
    let distinct (which : String) := app "not" [eqE (app s!"{which}Power_{t}" ["plus_0"])
      (app s!"{which}Power_{t}" ["minus_0"])]
    lines := lines.push (assertE (app "=>" [eqE "delta_0" "0",distinct "first"]))
    lines := lines.push (assertE (app "=>" [eqE "delta_0" (app "-" [plen "plus_0",plen "minus_0"]),distinct "last"]))
  if !c.deterministicBFS && !c.historyNormalForm then
    for v in [1:q-1] do
      let a := v
      let b := v+1
      lines := lines.push (assertE (disj [app "<" [s!"plus_{a}",s!"plus_{b}"],
        conj [eqE s!"plus_{a}" s!"plus_{b}",app "<" [s!"minus_{a}",s!"minus_{b}"]],
        conj [eqE s!"plus_{a}" s!"plus_{b}",eqE s!"minus_{a}" s!"minus_{b}",
          app "<=" [s!"delta_{a}",s!"delta_{b}"]]]))
  for v in [0:q] do
    for j in [0:l] do
      for k in [0:l] do
        let p := s!"plus_{v}"
        let m := s!"minus_{v}"
        let cp := wordAt j p
        let cm := wordAt k m
        let cd := app "+" [app "*" ["beta",s!"delta_{v}"],preAt k m,app "-" [preAt j p]]
        let guard := conj [app "<" [toString j,app "arity" [p]],app "<" [toString k,app "arity" [m]],
          app "<" [cd,plen cp],app "<" [app "-" [plen cm],cd]]
        for t in [0:q] do
          let matched := disj [
            conj [eqE s!"plus_{t}" cp,eqE s!"minus_{t}" cm,eqE s!"delta_{t}" cd],
            conj [eqE s!"plus_{t}" cm,eqE s!"minus_{t}" cp,eqE s!"delta_{t}" (app "-" [cd])]]
          lines := lines.push s!"(define-fun target_{v}_{j}_{k}_{t} () Bool {matched})"
        let target := disj ((List.range q).map fun t =>
          if c.deterministicBFS then conj [app "<" [toString t,"nodeCount"],s!"target_{v}_{j}_{k}_{t}"]
          else s!"target_{v}_{j}_{k}_{t}")
        lines := lines.push s!"(define-fun overlap_{v}_{j}_{k} () Bool {guard})"
        let activeGuard := if c.deterministicBFS then conj [app "<" [toString v,"nodeCount"],guard] else guard
        lines := lines.push s!"(define-fun legal_{v}_{j}_{k} () Bool {activeGuard})"
        lines := lines.push (assertE (app "=>" [s!"legal_{v}_{j}_{k}",target]))
  if c.deterministicBFS then
    -- Symbolic execution of complete BFS. Source words and geometry remain
    -- unknown, but the state numbering has no independent freedom.
    lines := lines.push "(define-fun discovered_0 () Real 1)"
    for v in [0:q] do
      for j in [0:l] do
        for k in [0:l] do
          let step := v*l*l+j*l+k
          let before := s!"discovered_{step}"
          let after := s!"discovered_{step+1}"
          let enabled := conj [app "<" [toString v,before],s!"overlap_{v}_{j}_{k}"]
          let oldTarget := disj ((List.range q).map fun t =>
            conj [app "<" [toString t,before],s!"target_{v}_{j}_{k}_{t}"])
          lines := lines.push s!"(define-fun fresh_{step} () Bool {conj [enabled,app "not" [oldTarget]]})"
          let nextTarget := disj ((List.range q).map fun t =>
            conj [eqE before (toString t),s!"target_{v}_{j}_{k}_{t}"])
          lines := lines.push (assertE (app "=>" [s!"fresh_{step}",
            conj [app "<" [before,toString q],nextTarget]]))
          lines := lines.push (declare after)
          lines := lines.push (assertE (eqE after (app "ite"
            [s!"fresh_{step}",app "+" [before,"1"],before])))
    lines := lines.push (assertE (eqE "nodeCount" s!"discovered_{q*l*l}"))
    for v in [1:q] do
      let copy := conj [eqE s!"plus_{v}" "plus_0",eqE s!"minus_{v}" "minus_0",eqE s!"delta_{v}" "delta_0"]
      lines := lines.push (assertE (app "=>" [app "<=" ["nodeCount",toString v],copy]))
  -- Consequence of the project's proved occurrence-coverage theorem for a
  -- primitive positive child-closed support. Mirror normalization may place
  -- an occurrence on either sheet, so both positions are retained here.
  for a in [0:n] do
    for j in [0:l] do
      let used := disj ((List.range q).flatMap fun v => (List.range l).flatMap fun k =>
        [conj [eqE s!"plus_{v}" (toString a),s!"legal_{v}_{j}_{k}"],
         conj [eqE s!"minus_{v}" (toString a),s!"legal_{v}_{k}_{j}"]])
      lines := lines.push (assertE (app "=>" [app "<" [toString j,ar a],used]))
  if !c.deterministicBFS && c.historyNormalForm then
    -- Every new node has an actual earlier predecessor, or copies an earlier
    -- node to pad a smaller graph. Every reachable finite closure has such an
    -- enumeration. This removes unrelated free-offset components while
    -- retaining all descendants and their indexed source histories.
    for v in [1:q] do
      let inherited := (List.range v).flatMap fun u =>
        conj [eqE s!"plus_{u}" s!"plus_{v}",eqE s!"minus_{u}" s!"minus_{v}",
          eqE s!"delta_{u}" s!"delta_{v}"] ::
        ((List.range l).flatMap fun j => (List.range l).map fun k =>
          conj [s!"legal_{u}_{j}_{k}",s!"target_{u}_{j}_{k}_{v}"])
      lines := lines.push (assertE (disj inherited))
  if c.returnDepth == 0 then
    lines := lines ++ finiteChoice "seamSide" #[0,1]
    lines := lines.push "(assert (= delta_0 (ite (= seamSide 0) 0 (- (tileLength plus_0) (tileLength minus_0)))))"
  else if c.returnEncoding == "tree" then
    -- The complete bounded substitution tree uses the SAME source variables.
    lines := lines ++ finiteChoice "rootLetter" (Array.range n)
    lines := lines.push "(define-fun leaf_0_0 () Real rootLetter)"
    lines := lines.push "(define-fun alive_0_0 () Bool true)"
    for depth in [0:c.returnDepth] do
      for i in [0:l^depth] do
        for j in [0:l] do
          lines := lines.push s!"(define-fun leaf_{depth+1}_{l*i+j} () Real {wordAt j s!"leaf_{depth}_{i}"})"
          lines := lines.push s!"(define-fun alive_{depth+1}_{l*i+j} () Bool {conj [s!"alive_{depth}_{i}",app "<" [toString j,app "arity" [s!"leaf_{depth}_{i}"]]]})"
    let leaves := l^c.returnDepth
    lines := lines.push "(define-fun position_0 () Real 0)"
    for i in [0:leaves] do
      lines := lines.push s!"(define-fun position_{i+1} () Real {app "+" [s!"position_{i}",app "ite" [s!"alive_{c.returnDepth}_{i}",plen s!"leaf_{c.returnDepth}_{i}","0"]]})"
    lines := lines.push s!"(define-fun leafLabel ((i Real)) Real {lookup "i" ((Array.range leaves).map fun i => s!"leaf_{c.returnDepth}_{i}")})"
    lines := lines.push s!"(define-fun leafPosition ((i Real)) Real {lookup "i" ((Array.range leaves).map fun i => s!"position_{i}")})"
    for name in ["returnA","returnB","plusOccurrence","minusOccurrence"] do
      lines := lines ++ finiteChoice name (Array.range leaves)
      lines := lines.push (assertE (disj ((List.range leaves).map fun i => conj
        [eqE name (toString i),s!"alive_{c.returnDepth}_{i}"])))
    lines := lines.push "(assert (not (= returnA returnB)))"
    lines := lines.push "(assert (= (leafLabel returnA) (leafLabel returnB)))"
    lines := lines.push "(assert (= plus_0 (leafLabel plusOccurrence)))"
    lines := lines.push "(assert (= minus_0 (leafLabel minusOccurrence)))"
    lines := lines.push "(assert (= delta_0 (+ (leafPosition minusOccurrence) (- (leafPosition returnB) (leafPosition returnA)) (- (leafPosition plusOccurrence)))))"
  else
    -- Four literal paths in ONE source tree. This has linear rather than
    -- L^depth size and carries only the combined displacement in the solver.
    -- Full addresses remain available for independent exact reconstruction of
    -- both the global return and the local overlap.
    lines := lines ++ finiteChoice "rootLetter" (Array.range n)
    let branches := #["returnA","returnB","plusOccurrence","minusOccurrence"]
    for b in branches do
      lines := lines.push s!"(define-fun pathLabel_{b}_0 () Real rootLetter)"
      lines := lines.push s!"(define-fun pathAddress_{b}_0 () Real 0)"
    lines := lines.push "(define-fun returnDelta_0 () Real 0)"
    lines := lines.push "(define-fun separated_0 () Bool false)"
    for t in [0:c.returnDepth] do
      for b in branches do
        let label := s!"pathLabel_{b}_{t}"
        let index := s!"pathIndex_{b}_{t}"
        lines := lines ++ finiteChoice index (Array.range l)
        lines := lines.push (assertE (app "<" [index,app "arity" [label]]))
        lines := lines ++ finiteChoice s!"pathLabel_{b}_{t+1}" (Array.range n)
        lines := lines.push (assertE (eqE s!"pathLabel_{b}_{t+1}"
          (lookup index ((Array.range l).map fun j => wordAt j label))))
        lines := lines.push s!"(define-fun pathDigit_{b}_{t} () Real {lookup index ((Array.range l).map fun j => preAt j label)})"
        lines := lines.push s!"(define-fun pathAddress_{b}_{t+1} () Real {app "+" [app "*" [toString l,s!"pathAddress_{b}_{t}"],index]})"
      lines := lines.push (declare s!"returnDelta_{t+1}")
      let next := app "+" [app "*" ["beta",s!"returnDelta_{t}"],
        s!"pathDigit_returnB_{t}",app "-" [s!"pathDigit_returnA_{t}"],
        s!"pathDigit_minusOccurrence_{t}",app "-" [s!"pathDigit_plusOccurrence_{t}"]]
      lines := lines.push (assertE (eqE s!"returnDelta_{t+1}" next))
      lines := lines.push s!"(define-fun separated_{t+1} () Bool {disj [s!"separated_{t}",app "not" [eqE s!"pathIndex_returnA_{t}" s!"pathIndex_returnB_{t}"]]})"
    for b in branches do
      lines := lines.push s!"(define-fun {b} () Real pathAddress_{b}_{c.returnDepth})"
    lines := lines.push (assertE s!"separated_{c.returnDepth}")
    lines := lines.push (assertE (eqE s!"pathLabel_returnA_{c.returnDepth}" s!"pathLabel_returnB_{c.returnDepth}"))
    lines := lines.push (assertE (eqE "plus_0" s!"pathLabel_plusOccurrence_{c.returnDepth}"))
    lines := lines.push (assertE (eqE "minus_0" s!"pathLabel_minusOccurrence_{c.returnDepth}"))
    lines := lines.push (assertE (eqE "delta_0" s!"returnDelta_{c.returnDepth}"))
  return String.intercalate "\n" lines.toList ++ "\n"

inductive Sexp where
  | atom (s : String)
  | list (xs : List Sexp)
  deriving Repr

def tokenize (s : String) : List String :=
  (((s.replace "(" " ( ").replace ")" " ) ").splitOn "\n").flatMap fun line =>
    (line.splitOn " ").filter (· != "")

def parseSexp : Nat → List String → Except String (Sexp × List String)
  | 0, _ => .error "S-expression parser fuel exhausted"
  | _+1, [] => .error "missing S-expression"
  | fuel+1, "(" :: rest => do
      let mut xs := []
      let mut rest := rest
      for _ in [0:fuel+1] do
        match rest with
        | ")" :: tail => return (.list xs.reverse,tail)
        | _ =>
          let (x,tail) ← parseSexp fuel rest
          xs := x::xs
          rest := tail
      throw "unterminated S-expression"
  | _+1, s :: rest => .ok (.atom s,rest)

def natValue : Sexp → Except String Nat
  | .atom s =>
      let parts := s.splitOn "."
      if parts.length > 2 || (parts.length == 2 && !(parts[1]!.toList.all (· == '0'))) then
        .error s!"expected exact integral source value, got {s}"
      else match parts[0]!.toNat? with | some n => .ok n | none => .error s!"invalid natural: {s}"
  | x => .error s!"unexpected source value {repr x}"

def values (stdout : String) : Except String (Std.HashMap String Nat) := do
  let toks := tokenize stdout
  unless toks.head? == some "sat" do throw "solver did not report sat"
  let (body,_) ← parseSexp toks.length toks.tail
  let .list pairs := body | throw "expected get-value list"
  let mut out : Std.HashMap String Nat := {}
  for item in pairs do
    let .list [.atom name,value] := item | throw "invalid get-value pair"
    out := out.insert name (← natValue value)
  return out

def sourceFromValues (c : Config) (v : Std.HashMap String Nat) : Except String (Array (Array Nat)) := do
  let mut words := #[]
  for a in [0:c.alphabet] do
    let some len := v[ar a]? | throw "missing source arity"
    unless 0 < len && len ≤ c.imageBound do throw "invalid source arity"
    let mut w := #[]
    for j in [0:len] do
      let some b := v[wd a j]? | throw "missing source letter"
      unless b < c.alphabet do throw "invalid source label"
      w := w.push b
    words := words.push w
  return words

def blockSource (words : Array (Array Nat)) : String :=
  "(assert (not " ++ conj ((List.range words.size).flatMap fun a =>
    eqE (ar a) (toString words[a]!.size) ::
      ((List.range words[a]!.size).map fun j => eqE (wd a j) (toString words[a]![j]!))) ++ "))\n"

def run (c : Config) (prepared : Option String := none) (arithmetic : Json := .null) : IO Unit := do
  let base ← match prepared with
    | some s => pure s
    | none => match emit c with | .ok s => pure s | .error e => throw (IO.userError e)
  let sourceNames := (List.range c.alphabet).flatMap fun a =>
    ar a :: ((List.range c.imageBound).map (wd a))
  let queryNames := sourceNames ++ ["plus_0","minus_0"] ++
    (if c.deterministicBFS then ["nodeCount"] else []) ++
    (if c.returnDepth == 0 then ["seamSide"] else ["rootLetter","returnA","returnB","plusOccurrence","minusOccurrence"])
  unless c.solverTactic == "smt" || c.solverTactic == "nlsat" do throw (IO.userError "unknown solver tactic")
  let tactic := if c.solverTactic == "nlsat" then "qfnra-nlsat" else "smt"
  let query := s!"(check-sat-using (then simplify solve-eqs {tactic}))\n" ++
    app "get-value" ["(" ++ " ".intercalate queryNames ++ ")"] ++ "\n"
  let out ← IO.getStdout
  let mut blocks := ""
  let mut seen : Std.HashSet String := {}
  let mut prior : Std.HashSet String := {}
  if c.priorCandidates != "" then
    for line in (← IO.FS.readFile c.priorCandidates).splitOn "\n" do
      if line.trimAscii.isEmpty then continue
      let obj ← match Json.parse line with | .ok j => pure j | .error e => throw (IO.userError e)
      if (obj.getObjValAs? String "status").toOption == some "rejected_or_unresolved" then continue
      let old := (obj.getObjVal? "candidate").toOption.getD obj
      if (old.getObjValAs? String "event").toOption != some "candidate" then continue
      let words ← match old.getObjValAs? (Array (Array Nat)) "images" with
        | .ok w => pure w | .error e => throw (IO.userError e)
      let oldCfg ← match old.getObjVal? "config" with | .ok j => pure j | .error e => throw (IO.userError e)
      let h := (oldCfg.getObjValAs? Nat "returnDepth").toOption.getD 0
      let oldBudget := (oldCfg.getObjValAs? Nat "stateBudget").toOption.getD 0
      let size := ((obj.getObjValAs? (Array Json) "nodes").toOption.map (·.size)).getD oldBudget
      if words.size != c.alphabet || size > c.stateBudget ||
          (h == 0) != (c.returnDepth == 0) || h > c.returnDepth then continue
      if !(words.all (fun w => w.size ≤ c.imageBound)) then continue
      if !c.arityProfile.isEmpty && (words.map (·.size)).qsort (· < ·) != c.arityProfile then continue
      if let some count := c.selfOccurrences then
        let actual := (Array.range words.size).foldl
          (fun total a => total+(words[a]!.filter (· == a)).size) 0
        if actual != count then continue
      let key := canonicalSource words
      if prior.contains key then continue
      prior := prior.insert key
      let mut orbit : Std.HashSet String := {}
      for p in permutations c.alphabet (List.range c.alphabet) do
        let b := blockSource (renameSource p words)
        if !orbit.contains b then
          orbit := orbit.insert b
          blocks := blocks ++ b
  let mut models := 0
  for _ in [0:c.modelLimit] do
    IO.FS.writeFile (c.outputStem ++ ".smt2") (base ++ blocks ++ query)
    let result ← IO.Process.output { cmd := "z3", args := #["-smt2",c.outputStem ++ ".smt2"] }
    IO.FS.writeFile (c.outputStem ++ ".solver.txt") (result.stdout ++ result.stderr)
    let status := (tokenize result.stdout).headD "solver_error"
    if status != "sat" then
      out.putStrLn (Json.mkObj [("event",toJson "finished"),("status",toJson status),
        ("models",toJson models),("canonicalSources",toJson seen.size),
        ("priorSourceOrbitsBlocked",toJson prior.size),("config",toJson c),
        ("arithmetic",arithmetic)]).compress
      return
    let vals ← match values result.stdout with | .ok v => pure v | .error e => throw (IO.userError e)
    let words ← match sourceFromValues c vals with | .ok w => pure w | .error e => throw (IO.userError e)
    let key := canonicalSource words
    models := models+1
    seen := seen.insert key
    let row := "|".intercalate (words.toList.map fun w => ",".intercalate (w.toList.map toString))
    out.putStrLn (Json.mkObj [("event",toJson "candidate"),("images",toJson words),("row",toJson row),
      ("canonicalSource",toJson key),("config",toJson c),("arithmetic",arithmetic),
      ("discreteWitness",Json.mkObj (queryNames.filterMap fun name => vals[name]?.map fun v => (name,toJson v))),
      ("status",toJson "exact_solver_candidate; independent_Qbeta_validation_pending")]).compress
    out.flush
    -- One model per source orbit; state embeddings and names do not inflate it.
    let mut orbit : Std.HashSet String := {}
    for p in permutations c.alphabet (List.range c.alphabet) do
      let renamed := renameSource p words
      let b := blockSource renamed
      if !orbit.contains b then
        orbit := orbit.insert b
        blocks := blocks ++ b
  out.putStrLn (Json.mkObj [("event",toJson "finished"),("status",toJson "model_limit"),
    ("models",toJson models),("canonicalSources",toJson seen.size),
    ("priorSourceOrbitsBlocked",toJson prior.size),("config",toJson c),
    ("arithmetic",arithmetic)]).compress

def arityProfiles (l : Nat) : Nat → Nat → Array (Array Nat)
  | 0, _ => #[#[]]
  | k+1, start => ((Array.range (l+1)).filter (fun a => start ≤ a)).flatMap fun a =>
      (arityProfiles l k a).map (#[a] ++ ·)

def runBatch (args : List String) : IO Unit := do
  let get (i : Nat) (fallback : Nat) := (args[i]?.bind String.toNat?).getD fallback
  let some stem := args[4]? | throw (IO.userError "usage: --blind-trap N L STATES RETURN_DEPTH OUTPUT_STEM [TIMEOUT_MS] [MODEL_LIMIT]")
  let c : Config := {
    alphabet := get 0 2
    imageBound := get 1 2
    stateBudget := get 2 3
    returnDepth := get 3 0
    outputStem := stem
    timeoutMs := get 5 20000
    modelLimit := get 6 10000
    solverTactic := args[8]?.getD "smt"
    priorCandidates := args[9]?.getD ""
    historyNormalForm := args[10]? != some "lex"
    deterministicBFS := args[10]? != some "lex" && args[10]? != some "history"
    betaSlices := get 11 1
    betaSlice := get 12 0
    selfOccurrences := args[13]?.bind String.toNat?
    returnEncoding := args[14]?.getD "paths"
    charpolyAnchor := args[15]? != some "nochar"
    firstCycleLengths := match args[16]? with
      | none => #[]
      | some s => if s == "any" then #[] else ((s.splitOn ",").map String.toNat!).toArray
    fieldDegree := get 17 0
    complexPairs := get 18 0 }
  let profiles := if args[7]? == some "all" then
      (arityProfiles c.imageBound c.alphabet 1).filter (! ·.all (· == 1))
    else #[match args[7]? with
      | none => #[]
      | some s => ((s.splitOn ",").map String.toNat!).toArray]
  let fields := if args[17]? == some "all" then
      (Array.range c.alphabet).flatMap fun j =>
        (Array.range (j/2+1)).map fun pairs => (j+1,pairs)
    else #[(c.fieldDegree,c.complexPairs)]
  for profile in profiles do
    for (degree,pairs) in fields do
      let suffix := (if args[7]? == some "all" then
        "-arity-" ++ "_".intercalate (profile.toList.map toString) else "") ++
        (if args[17]? == some "all" then s!"-field-{degree}-{pairs}" else "")
      let next := { c with
        arityProfile := profile
        fieldDegree := degree
        complexPairs := pairs
        outputStem := c.outputStem ++ suffix }
      run next

end PisotSpec.BlindTrapConstructor
