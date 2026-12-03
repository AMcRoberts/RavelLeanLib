import Foundations.Substitutions.Dynamics.BlindTrapConstructor

/-!
Exact integer-coordinate backend for the blind complete-trap constructor.

The arithmetic service supplies ALL Pisot fields of the allowed degree and
Perron range, from coefficient bounds and exact root tests, never a catalogue
of factors supporting NC. For each field, source words, integral eigenlengths
and the entire reachable overlap graph are jointly unknown. No source matrix
is enumerated before solving the behavior constraints.

Finite-place information is not replaced by a real surrogate: vector updates
are identities in Z[beta]. The integer sign functional is certified on a
specified coefficient box using the algebraic norm separation bound. It is
used only for order, never for equality or field arithmetic. Return admission
still uses four literal paths in one source tree.

This is executable search, not a kernel proof of solver UNSAT or exhaustion.
The length and offset coefficient caps are explicit budgets.
-/

namespace PisotSpec.BlindFieldTrapConstructor
open Lean BlindTrapConstructor

structure Arithmetic where
  polynomial : Array Int
  complexPairs : Nat
  lengthCap : Nat
  offsetCap : Nat
  comparisonCap : Nat
  signScale : Nat
  signWeights : Array Int
  rootInterval : Array String
  /-- optional second tier for comparisons: ⌊2^128 β_hi^j⌋ with |w_j - 2^128 β^j| ≤ 1 -/
  fineWeights : Array Int := #[]
  deriving ToJson, FromJson

def intE (x : Int) : String := if x < 0 then s!"(- {x.natAbs})" else toString x
def negE (x : String) : String := app "-" [x]
def subE (x y : String) : String := app "-" [x,y]
def mulE (x : Int) (y : String) : String :=
  if x == 0 then "0" else if x == 1 then y else if x == -1 then negE y else app "*" [intE x,y]
def vecEq (a b : Array String) : String := conj ((Array.zip a b).toList.map fun (x,y) => eqE x y)
def vecAdd (a b : Array String) : Array String := (Array.zip a b).map fun (x,y) => app "+" [x,y]
def vecSub (a b : Array String) : Array String := (Array.zip a b).map fun (x,y) => subE x y
def vecNeg (a : Array String) : Array String := a.map negE
def vector (name : String) (d : Nat) : Array String := (Array.range d).map fun i => s!"{name}_{i}"
def betaMul (f : Arithmetic) (a : Array String) : Array String :=
  (Array.range (f.polynomial.size-1)).map fun i =>
    subE (if i == 0 then "0" else a[i-1]!) (mulE f.polynomial[i]! a.back!)
def orderValue (f : Arithmetic) (a : Array String) : String :=
  sumE ((Array.zip f.signWeights a).toList.map fun (x,y) => mulE x y)
def positive (f : Arithmetic) (a : Array String) : String := app ">" [orderValue f a,"0"]

def integerChoice (name : String) (choices : Array Nat) : Array String :=
  (finiteChoice name choices).map fun s => s.replace " Real " " Int "

def comparisonBound (p : Array Int) (l a b : Nat) : Nat :=
  (1 + p.foldl (fun m x => max m x.natAbs) 0)*b + (2*l+1)*a + 2*a + 2*b + 1

def emit (c : Config) (f : Arithmetic) (sourceOnly : Bool := false)
    (primitiveScale : Bool := true) : Except String String := do
  unless c.lengthNormalization == "first_tile" do throw "free integer backend requires first_tile normalization"
  let n := c.alphabet
  let l := c.imageBound
  let q := c.stateBudget
  let d := f.polynomial.size-1
  unless n ≥ 2 && l ≥ 2 && q ≥ 1 && 0 < d && d ≤ n && f.polynomial.back! == 1 do
    throw "invalid field-constructor dimensions"
  unless c.deterministicBFS && (c.returnEncoding == "paths") do
    throw "integer backend requires deterministic BFS and four-path return encoding"
  unless c.arityProfile.isEmpty || (c.arityProfile.size == n &&
      c.arityProfile.all (fun a => 1 ≤ a && a ≤ l)) do throw "invalid arity profile"
  unless f.lengthCap > 0 && f.offsetCap > 0 && f.signWeights.size == d &&
      f.comparisonCap ≥ comparisonBound f.polynomial l f.lengthCap f.offsetCap do
    throw "invalid coefficient/sign budget"
  let mut lines := #["(set-logic QF_LIA)","(set-option :produce-models true)",
    s!"(set-option :timeout {c.timeoutMs})"]
  let assertE (s : String) := s!"(assert {s})"
  let decl (s : String) := s!"(declare-const {s} Int)"
  let defI (s e : String) := s!"(define-fun {s} () Int {e})"
  let defB (s e : String) := s!"(define-fun {s} () Bool {e})"
  let zero := Array.replicate d "0"
  let length (a : Nat) := vector s!"length_{a}" d
  let delta (v : Nat) := vector s!"delta_{v}" d
  let tile (a : String) := (Array.range d).map fun i => app s!"tile_{i}" [a]
  let pref (j : Nat) (a : String) := (Array.range d).map fun i => app s!"prefix_{j}_{i}" [a]
  let within (cap : Nat) (x : String) := conj
    [app "<=" [intE (-(cap : Int)),x],app "<=" [x,toString cap]]
  for a in [0:n] do
    for x in length a do
      lines := lines.push (decl x)
      lines := lines.push (assertE (within f.lengthCap x))
    lines := lines.push (assertE (positive f (length a)))
    lines := lines ++ integerChoice (ar a) (if c.arityProfile.isEmpty then
      (Array.range l).map (·+1) else #[c.arityProfile[a]!])
    for j in [0:l] do
      lines := lines ++ integerChoice (wd a j) (if !c.arityProfile.isEmpty && c.arityProfile[a]! ≤ j
        then #[0] else Array.range n)
      lines := lines.push (assertE (app "=>" [app "<=" [ar a,toString j],eqE (wd a j) "0"]))
    lines := lines.push (assertE (disj ((List.range l).map fun j => conj
      [app "<" [toString j,ar a],app "not" [eqE (wd a j) (toString a)]])))
  -- Clear common denominators after normalizing the first length to 1.
  -- The integer scale is UNKNOWN: fixing it to 1 would discard valid fields.
  lines := lines.push (assertE (app ">" ["length_0_0","0"]))
  for i in [1:d] do lines := lines.push (assertE (eqE s!"length_0_{i}" "0"))
  -- Pick the primitive integral vector, removing common integer rescalings.
  -- Any common divisor is <=length_0_0<=A, so these finitely many prime
  -- divisibility clauses express content=1 exactly within this box.
  for prime in [2:if primitiveScale then f.lengthCap+1 else 2] do
    if (List.range (prime-2)).all (fun k => prime % (k+2) != 0) then
      let allDivisible := conj ((List.range n).flatMap fun a => (length a).toList.map fun x =>
        eqE (app "mod" [x,toString prime]) "0")
      lines := lines.push (assertE (app "not" [allDivisible]))
  if let some count := c.selfOccurrences then
    let terms := (List.range n).flatMap fun a => (List.range l).map fun j =>
      app "ite" [conj [app "<" [toString j,ar a],eqE (wd a j) (toString a)],"1","0"]
    lines := lines.push (assertE (eqE (sumE terms) (toString count)))
  if !c.arityProfile.isEmpty then
    for a in [0:n] do
      for b in [a+1:n] do
        if c.arityProfile[a]! == c.arityProfile[b]! then
          lines := lines.push (assertE (app ">=" [orderValue f (vecSub (length b) (length a)),"0"]))
      let count := c.arityProfile[a]!
      let evaluated := f.polynomial.foldr (fun x s => x+(count : Int)*s) 0
      if evaluated != 0 then
        let longer := evaluated < 0
        let allowed := (List.range n).filter fun b =>
          c.arityProfile[b]! != count || (if longer then a < b else b < a)
        lines := lines.push (assertE (disj ((List.range count).map fun j =>
          disj (allowed.map fun b => eqE (wd a j) (toString b)))))
    if c.arityProfile.all (· == c.arityProfile[0]!) then
      for a in [0:n] do
        lines := lines.push (assertE (vecEq (length a) ((Array.range d).map fun i => if i == 0 then "1" else "0")))
  lines := lines.push s!"(define-fun arity ((a Int)) Int {lookup "a" ((Array.range n).map ar)})"
  for i in [0:d] do
    lines := lines.push s!"(define-fun tile_{i} ((a Int)) Int {lookup "a" ((Array.range n).map fun a => (length a)[i]!)})"
  for j in [0:l] do
    lines := lines.push s!"(define-fun column_{j} ((a Int)) Int {lookup "a" ((Array.range n).map fun a => wd a j)})"
  for j in [0:l+1] do
    for i in [0:d] do
      let value := sumE ((List.range j).map fun k => (tile (wordAt k "a"))[i]!)
      lines := lines.push s!"(define-fun prefix_{j}_{i} ((a Int)) Int {value})"
  for a in [0:n] do
    let total := (Array.range d).map fun i => sumE ((List.range l).map fun j =>
      app "ite" [app "<" [toString j,ar a],(tile (wd a j))[i]!,"0"])
    lines := lines.push (assertE (vecEq (betaMul f (length a)) total))
  if c.charpolyAnchor && n ≤ 5 && l ≤ 3 then
    -- Derive the ORIGINAL characteristic coefficients from the same unknown
    -- occurrence choices, by signed cycle covers of principal submatrices.
    -- Each product of incidence entries is expanded into indexed occurrence
    -- indicators, so the encoding stays LINEAR integer arithmetic. This is
    -- a redundant consequence of the eigenlength equations, not a supplied
    -- factor-support answer. The quotient is allowed to have degree zero.
    let mut coefficients := Array.replicate (n+1) "0"
    coefficients := coefficients.set! n "1"
    for k in [1:n+1] do
      let mut terms : Array String := #[]
      for mask in [1:2^n] do
        let subset := (Array.range n).filter fun a => mask / 2^a % 2 == 1
        if subset.size != k then continue
        for permutation in BlindOutcomeLedger.permutations k (List.range k) do
          let inversions := (List.range k).foldl (fun total i => total+
            ((List.range k).filter (fun j => i < j && permutation[i]! > permutation[j]!)).length) 0
          for occurrence in [0:l^k] do
            let conditions := (List.range k).flatMap fun i =>
              let a := subset[i]!
              let b := subset[permutation[i]!]!
              let j := occurrence / l^i % l
              [app "<" [toString j,ar a],eqE (wd a j) (toString b)]
            let term := app "ite" [conj conditions,"1","0"]
            terms := terms.push (if (k+inversions)%2 == 0 then term else negE term)
      let name := s!"sourceCoefficient_{n-k}"
      lines := lines.push s!"(define-fun {name} () Int {sumE terms.toList})"
      coefficients := coefficients.set! (n-k) name
    let mut remainder := coefficients
    for step in [0:n-d+1] do
      let degree := n-step
      let lead := remainder[degree]!
      for j in [0:d] do
        let position := degree-d+j
        let name := s!"sourceRemainder_{step}_{position}"
        lines := lines.push s!"(define-fun {name} () Int {subE remainder[position]! (mulE f.polynomial[j]! lead)})"
        remainder := remainder.set! position name
      remainder := remainder.set! degree "0"
    for j in [0:d] do lines := lines.push (assertE (eqE remainder[j]! "0"))
  -- Primitivity comes from the SAME unknown source, never from a matrix list.
  for a in [0:n] do
    for b in [0:n] do
      let edge := disj ((List.range l).map fun j => conj
        [app "<" [toString j,ar a],eqE (wd a j) (toString b)])
      lines := lines.push (defB s!"edge_{a}_{b}" edge)
      lines := lines.push (defB s!"reach_0_{a}_{b}" (if a == b then "true" else "false"))
  let exponent := (n-1)*(n-1)+1
  for t in [0:exponent] do
    for a in [0:n] do
      for b in [0:n] do
        lines := lines.push s!"(declare-const reach_{t+1}_{a}_{b} Bool)"
        let step := disj ((List.range n).map fun z => conj [s!"reach_{t}_{a}_{z}",s!"edge_{z}_{b}"])
        lines := lines.push (assertE (eqE s!"reach_{t+1}_{a}_{b}" step))
  for a in [0:n] do
    for b in [0:n] do lines := lines.push (assertE s!"reach_{exponent}_{a}_{b}")
  if sourceOnly then return String.intercalate "\n" lines.toList ++ "\n"
  lines := lines.push (decl "nodeCount")
  lines := lines.push (assertE (conj [app "<=" ["1","nodeCount"],app "<=" ["nodeCount",toString q]]))
  for v in [0:q] do
    for x in delta v do
      lines := lines.push (decl x)
      lines := lines.push (assertE (within f.offsetCap x))
    for name in [s!"plus_{v}",s!"minus_{v}"] do
      lines := lines ++ integerChoice name (Array.range n)
    let p := s!"plus_{v}"
    let m := s!"minus_{v}"
    lines := lines.push (assertE (conj [positive f (vecSub (tile p) (delta v)),
      positive f (vecAdd (tile m) (delta v))]))
    lines := lines.push (assertE (disj [app "<" [p,m],conj [eqE p m,positive f (delta v)]]))
    if !c.arityProfile.isEmpty && c.arityProfile.all (· == c.arityProfile[0]!) then
      lines := lines.push (assertE (vecEq (delta v) zero))
  -- All legal children, with occurrence multiplicities, including those
  -- which would be coincident (and consequently make an NC model impossible).
  for v in [0:q] do
    for j in [0:l] do
      for k in [0:l] do
        let p := s!"plus_{v}"
        let m := s!"minus_{v}"
        let cp := wordAt j p
        let cm := wordAt k m
        let child := vecSub (vecAdd (betaMul f (delta v)) (pref k m)) (pref j p)
        let cd := vector s!"child_{v}_{j}_{k}" d
        for i in [0:d] do lines := lines.push (defI cd[i]! child[i]!)
        let guard := conj [app "<" [toString j,app "arity" [p]],app "<" [toString k,app "arity" [m]],
          positive f (vecSub (tile cp) cd),positive f (vecAdd (tile cm) cd)]
        lines := lines.push (defB s!"overlap_{v}_{j}_{k}" guard)
        lines := lines.push (defB s!"legal_{v}_{j}_{k}" (conj [app "<" [toString v,"nodeCount"],s!"overlap_{v}_{j}_{k}"]))
        for t in [0:q] do
          let matched := disj [
            conj [eqE s!"plus_{t}" cp,eqE s!"minus_{t}" cm,vecEq (delta t) cd],
            conj [eqE s!"plus_{t}" cm,eqE s!"minus_{t}" cp,vecEq (delta t) (vecNeg cd)]]
          lines := lines.push (defB s!"target_{v}_{j}_{k}_{t}" matched)
        let target := disj ((List.range q).map fun t =>
          conj [app "<" [toString t,"nodeCount"],s!"target_{v}_{j}_{k}_{t}"])
        lines := lines.push (assertE (app "=>" [s!"legal_{v}_{j}_{k}",target]))
  lines := lines.push (defI "discovered_0" "1")
  for v in [0:q] do
    for j in [0:l] do
      for k in [0:l] do
        let step := v*l*l+j*l+k
        let before := s!"discovered_{step}"
        let after := s!"discovered_{step+1}"
        let enabled := conj [app "<" [toString v,before],s!"overlap_{v}_{j}_{k}"]
        let oldTarget := disj ((List.range q).map fun t =>
          conj [app "<" [toString t,before],s!"target_{v}_{j}_{k}_{t}"])
        lines := lines.push (defB s!"fresh_{step}" (conj [enabled,app "not" [oldTarget]]))
        let nextTarget := disj ((List.range q).map fun t =>
          conj [eqE before (toString t),s!"target_{v}_{j}_{k}_{t}"])
        lines := lines.push (assertE (app "=>" [s!"fresh_{step}",conj [app "<" [before,toString q],nextTarget]]))
        lines := lines.push (decl after)
        lines := lines.push (assertE (eqE after (app "ite" [s!"fresh_{step}",app "+" [before,"1"],before])))
  lines := lines.push (assertE (eqE "nodeCount" s!"discovered_{q*l*l}"))
  for v in [1:q] do
    let copy := conj [eqE s!"plus_{v}" "plus_0",eqE s!"minus_{v}" "minus_0",vecEq (delta v) (delta 0)]
    lines := lines.push (assertE (app "=>" [app "<=" ["nodeCount",toString v],copy]))
  for a in [0:n] do
    for j in [0:l] do
      let used := disj ((List.range q).flatMap fun v => (List.range l).flatMap fun k =>
        [conj [eqE s!"plus_{v}" (toString a),s!"legal_{v}_{j}_{k}"],
         conj [eqE s!"minus_{v}" (toString a),s!"legal_{v}_{k}_{j}"]])
      lines := lines.push (assertE (app "=>" [app "<" [toString j,ar a],used]))
  if c.returnDepth == 0 then
    lines := lines ++ integerChoice "seamSide" #[0,1]
    let right := vecSub (tile "plus_0") (tile "minus_0")
    lines := lines.push (assertE (vecEq (delta 0) ((Array.range d).map fun i =>
      app "ite" [eqE "seamSide" "0","0",right[i]!])) )
  else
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
        let index := s!"pathIndex_{b}_{t}"
        lines := lines ++ integerChoice index (Array.range l)
        lines := lines.push (assertE (app "<" [index,app "arity" [label]]))
        lines := lines ++ integerChoice s!"pathLabel_{b}_{t+1}" (Array.range n)
        lines := lines.push (assertE (eqE s!"pathLabel_{b}_{t+1}"
          (lookup index ((Array.range l).map fun j => wordAt j label))))
        for i in [0:d] do
          lines := lines.push (defI s!"pathDigit_{b}_{t}_{i}"
            (lookup index ((Array.range l).map fun j => (pref j label)[i]!)))
        lines := lines.push (defI s!"pathAddress_{b}_{t+1}"
          (app "+" [app "*" [toString l,s!"pathAddress_{b}_{t}"],index]))
      let next := vecSub (vecAdd (betaMul f (vector s!"returnDelta_{t}" d))
          (vecAdd (vector s!"pathDigit_returnB_{t}" d) (vector s!"pathDigit_minusOccurrence_{t}" d)))
        (vecAdd (vector s!"pathDigit_returnA_{t}" d) (vector s!"pathDigit_plusOccurrence_{t}" d))
      for i in [0:d] do
        lines := lines.push (decl s!"returnDelta_{t+1}_{i}")
        lines := lines.push (assertE (eqE s!"returnDelta_{t+1}_{i}" next[i]!))
      lines := lines.push (defB s!"separated_{t+1}" (disj [s!"separated_{t}",
        app "not" [eqE s!"pathIndex_returnA_{t}" s!"pathIndex_returnB_{t}"]]))
    for b in branches do lines := lines.push (defI b s!"pathAddress_{b}_{c.returnDepth}")
    lines := lines.push (assertE s!"separated_{c.returnDepth}")
    lines := lines.push (assertE (eqE s!"pathLabel_returnA_{c.returnDepth}" s!"pathLabel_returnB_{c.returnDepth}"))
    lines := lines.push (assertE (eqE "plus_0" s!"pathLabel_plusOccurrence_{c.returnDepth}"))
    lines := lines.push (assertE (eqE "minus_0" s!"pathLabel_minusOccurrence_{c.returnDepth}"))
    lines := lines.push (assertE (vecEq (delta 0) (vector s!"returnDelta_{c.returnDepth}" d)))
  let _ := zero
  return String.intercalate "\n" lines.toList ++ "\n"

def run (c : Config) (f : Arithmetic) : IO Unit := do
  let base ← match emit c f with | .ok s => pure s | .error e => throw (IO.userError e)
  BlindTrapConstructor.run c (some base) (toJson f)

end PisotSpec.BlindFieldTrapConstructor
