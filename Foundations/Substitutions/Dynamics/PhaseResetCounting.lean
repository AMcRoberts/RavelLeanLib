import Lean

/-!
Counts for the cyclic-phase/reset spine, derived from accessible pointed
column systems and cyclic arrangements. No source or matrix enumeration is
used to produce these counts. See deliverables/phase-reset-spine/DERIVATION.md.
-/

namespace PisotSpec.PhaseResetCounting
open Lean

def factorial (n : Nat) : Nat := (List.range n).foldl (fun a i => a*(i+1)) 1

def choose (n k : Nat) : Nat := Id.run do
  if n < k then return 0
  let mut row := (Array.replicate (k+1) 0).set! 0 1
  for _ in [0:n] do
    let old := row
    for j in [1:k+1] do row := row.set! j (old[j]!+old[j-1]!)
  return row[k]!

/-- A_r(s), with a specified root: subtract the disjoint possibilities for its
proper reachable set. The outside columns remain arbitrary maps to all s
vertices. T_r(s)=A_r(s)/(s-1)! counts pointed types, since accessibility makes
every root-fixing automorphism trivial. -/
def componentCounts (r n : Nat) : Except String (Array Nat × Array Nat) := do
  let mut accessible := Array.replicate (n+1) 0
  let mut types := Array.replicate (n+1) 0
  for s in [1:n+1] do
    let total := s^(r*s)
    let rejected := (List.range (s-1)).foldl (fun acc j =>
      let k := j+1
      acc + choose (s-1) (k-1) * accessible[k]! * s^(r*(s-k))) 0
    if rejected > total then throw "reachable-set count exceeds all maps"
    let a := total-rejected
    let denom := factorial (s-1)
    unless a % denom == 0 do throw "pointed automorphism division is not integral"
    accessible := accessible.set! s a
    types := types.set! s (a/denom)
  return (accessible,types)

def coefficient (series : Array Nat) (power degree : Nat) : Nat := Id.run do
  let mut row := (Array.replicate (degree+1) 0).set! 0 1
  for _ in [0:power] do
    let old := row
    row := (Array.range (degree+1)).map fun i =>
      (List.range i).foldl (fun acc j => acc + series[j+1]! * old[i-j-1]!) 0
  return row[degree]!

def totient (d : Nat) : Nat := ((List.range d).filter (fun k => Nat.gcd k d == 1)).length

/-- Primitive cyclic words of component types, still with a distinguished
starting position. Subtract their disjoint proper-repeat classes. -/
def primitiveCoefficients (series : Array Nat) (m n : Nat) :
    Except String (Array (Array Nat)) := do
  let mut table := Array.replicate (m+1) (Array.replicate (n+1) 0)
  for k in [1:m+1] do
    let mut row := Array.replicate (n+1) 0
    for w in [1:n+1] do
      let repeated := (List.range (k-1)).foldl (fun acc j =>
        let d := j+2
        if k % d == 0 && w % d == 0 then acc+table[k/d]![w/d]! else acc) 0
      let total := coefficient series k w
      if repeated > total then throw "repeat classes exceed all component words"
      row := row.set! w (total-repeated)
    table := table.set! k row
  return table

structure BirthFactor where
  additionalRoot : Int
  exponent : Nat
  canonicalBirths : Nat
  deriving FromJson, ToJson

structure MultiplicityClass where
  rotationalStabilizer : Nat
  firstAlphabet : Nat
  supportStride : Nat
  canonicalReturnNC : Nat
  labelledReturnNC : Nat
  distinctPhasePresentations : Nat
  firstEntryCount : Nat
  firstEntryAdditionalFactors : Array BirthFactor
  deriving FromJson, ToJson

structure Counts where
  alphabetSize : Nat
  imageLength : Nat
  phases : Nat
  pointedComponentTypes : Array Nat
  labelledColumnNC : Nat
  canonicalColumnNC : Nat
  labelledReturnNC : Nat
  canonicalReturnNC : Nat
  excludedPeriodicResetPositions : Array Nat
  multiplicities : Array MultiplicityClass
  forcedOriginalFactor : Array Int
  deriving FromJson, ToJson

/-- Exactly one exception has periodic phase language: two phases, length
three, with the reset in the middle column. Such a phase distinction is not
licensed by an actual same-letter return; within-phase pairs reset immediately.
The other columns/phase counts have aperiodic phase language. -/
def count (n l m : Nat) : Except String Counts := do
  unless 2 ≤ l && 2 ≤ m && m ≤ n do throw "require imageLength>=2 and 2<=phases<=alphabetSize"
  let (_,types) ← componentCounts (l-1) n
  let coeff := coefficient types m n
  let necklace := (List.range m).foldl (fun acc j =>
    let d := j+1
    if m % d == 0 && n % d == 0 then
      acc + totient d * coefficient types (m/d) (n/d)
    else acc) 0
  let periodic := l == 3 && m == 2
  let eligible := if periodic then l-1 else l
  let numerators := #[l*factorial n*coeff, l*necklace,
    eligible*factorial n*coeff, eligible*necklace]
  unless numerators.all (fun v => v % m == 0) do throw "cyclic orbit count is not integral"
  let primitive ← primitiveCoefficients types m n
  let mut classes : Array MultiplicityClass := #[]
  for d in [1:m+1] do
    if m % d != 0 then continue
    let k := m/d
    let p := if n % d == 0 then primitive[k]![n/d]! else 0
    unless p % k == 0 do throw "primitive cyclic word orbit is not free"
    let canon := eligible*(p/k)
    let first := if d == m then m else m+d
    unless (canon > 0) == (n % d == 0 && first ≤ n) do
      throw "exact entry/stride rule failed"
    let r := l-1
    let births := if d == m then #[] else
      (Array.range (2*r)).map fun (i : Nat) =>
        let theta := Int.ofNat i - Int.ofNat r
        let maps := choose (2*r) (2*r-i) - choose r (2*r-i)
        { additionalRoot := theta, exponent := d, canonicalBirths := eligible*maps : BirthFactor }
    let firstCount := if d == m then eligible else eligible*(2^r)*(2^r-1)
    if d != m then
      unless births.foldl (fun s b => s+b.canonicalBirths) 0 == firstCount do
        throw "first-entry polynomial factors do not fill the birth count"
    classes := classes.push ⟨d,first,d,canon,canon*factorial n/d,canon*k,firstCount,births⟩
  unless classes.foldl (fun s c => s+c.canonicalReturnNC) 0 == numerators[3]!/m &&
      classes.foldl (fun s c => s+c.labelledReturnNC) 0 == numerators[2]!/m do
    throw "multiplicity classes do not sum to the orbit count"
  return {
    alphabetSize := n
    imageLength := l
    phases := m
    pointedComponentTypes := types
    labelledColumnNC := numerators[0]!/m
    canonicalColumnNC := numerators[1]!/m
    labelledReturnNC := numerators[2]!/m
    canonicalReturnNC := numerators[3]!/m
    excludedPeriodicResetPositions := if periodic then #[1] else #[]
    multiplicities := classes
    forcedOriginalFactor := (Array.range (m+1)).map fun j =>
      (choose m j : Int) * (-Int.ofNat (l-1))^(m-j) - if j == 0 then 1 else 0 }

def runBatch (args : List String) : IO Unit := do
  let some nmax := args[0]?.bind String.toNat? | throw (IO.userError "usage: --phase-reset-spine NMAX LMAX")
  let some lmax := args[1]?.bind String.toNat? | throw (IO.userError "missing LMAX")
  let out ← IO.getStdout
  for n in [2:nmax+1] do
    for l in [2:lmax+1] do
      for m in [2:n+1] do
        match count n l m with
        | .ok r => out.putStrLn (toJson r).compress
        | .error e => throw (IO.userError e)

end PisotSpec.PhaseResetCounting
