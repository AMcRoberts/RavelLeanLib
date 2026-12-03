import Lean

/-!
Exact alphabet-support counts for blind equality descriptions.

Compile a Boolean circuit of role equalities into a signed sum of equality
conjunctions. A conjunction with c equality components has S(c,n) partitions
using exactly n labels, up to label renaming. No source matrix, polynomial,
NC census or substitution enumeration is an input.

These counts retain the positions/roles of the description. They are NOT yet
source-isomorphism counts: different descriptions can realize the same source.
Arithmetic realizability is not inferred from the equality constraints.
-/

namespace PisotSpec.BlindDescriptionSupports
open Lean

inductive Constraint where
  | truth
  | equal (a b : Nat)
  | both (p q : Constraint)
  | neg (p : Constraint)
  deriving Repr, FromJson, ToJson

def Constraint.implies (p q : Constraint) : Constraint :=
  .neg (.both p (.neg q))

def Constraint.eval (labels : Array Nat) : Constraint → Bool
  | .truth => true
  | .equal a b => labels[a]! == labels[b]!
  | .both p q => p.eval labels && q.eval labels
  | .neg p => !(p.eval labels)

def Constraint.valid (roles : Nat) : Constraint → Bool
  | .truth => true
  | .equal a b => a < roles && b < roles
  | .both p q => p.valid roles && q.valid roles
  | .neg p => p.valid roles

structure Term where
  coefficient : Int
  equalities : List (Nat × Nat)
  deriving Repr

def Constraint.compile : Constraint → List Term
  | .truth => [⟨1,[]⟩]
  | .equal a b => [⟨1,[(a,b)]⟩]
  | .both p q => p.compile.flatMap fun a => q.compile.map fun b =>
      ⟨a.coefficient*b.coefficient, a.equalities ++ b.equalities⟩
  | .neg p => ⟨1,[]⟩ :: p.compile.map fun a => ⟨-a.coefficient,a.equalities⟩

/-- Enforce one shared ordered source image whenever two parent roles are
identified. Different arities forbid the identification. -/
def sharedImage (a b : Nat) (xs ys : Array Nat) : Constraint :=
  let consequent := if xs.size != ys.size then Constraint.neg .truth
    else (xs.zip ys).foldl (fun p ij => .both p (.equal ij.1 ij.2)) .truth
  (Constraint.equal a b).implies consequent

/-- A zero-displacement NC state must use distinct labels. For nonzero
displacement no label inequality is imposed. The displacement flag has to be
justified by the cut/affine part of the description. -/
def ncLabels (a b : Nat) (zeroDisplacement : Bool) : Constraint :=
  if zeroDisplacement then .neg (.equal a b) else .truth

structure ImageDeclaration where
  parent : Nat
  children : Array Nat
  deriving Inhabited, FromJson, ToJson

structure IndexedEdge where
  plusIndex : Nat
  minusIndex : Nat
  target : Nat
  deriving Inhabited, FromJson, ToJson

structure StateDeclaration where
  plusImage : Nat
  minusImage : Nat
  zeroDisplacement : Bool
  children : Array IndexedEdge
  deriving Inhabited, FromJson, ToJson

/-- A finite blind behavior assembly. The word choices are role declarations,
not a supplied substitution. Every outgoing index pair is retained. Offset
equations and return realization still have to accompany this assembly. -/
structure Description where
  name : String := ""
  roles : Nat
  images : Array ImageDeclaration
  states : Array StateDeclaration
  deriving FromJson, ToJson

/-- Compile source sharing, target labels and NC label restrictions uniformly.
The local completeness masks are the cut-order grammar, independent of beta. -/
def Description.constraint (d : Description) : Except String Constraint := do
  if d.states.isEmpty then throw "description has no states"
  let mut p := Constraint.truth
  for im in d.images do
    unless im.parent < d.roles && im.children.all (· < d.roles) do
      throw "image role outside description"
    unless im.children.size == 1 || im.children.size == 2 do
      throw "this entry grammar is for image bound 2"
  for i in [0:d.images.size] do
    for j in [i+1:d.images.size] do
      let a := d.images[i]!
      let b := d.images[j]!
      p := .both p (sharedImage a.parent b.parent a.children b.children)
  for s in d.states do
    unless s.plusImage < d.images.size && s.minusImage < d.images.size do
      throw "state image outside description"
  for s in d.states do
    let a := d.images[s.plusImage]!
    let b := d.images[s.minusImage]!
    p := .both p (ncLabels a.parent b.parent s.zeroDisplacement)
    let mut pairs : Array (Nat × Nat) := #[]
    let mut mask := 0
    for e in s.children do
      unless e.plusIndex < a.children.size && e.minusIndex < b.children.size &&
          e.target < d.states.size do throw "edge outside description"
      if pairs.contains (e.plusIndex,e.minusIndex) then
        throw "same indexed child declared twice"
      pairs := pairs.push (e.plusIndex,e.minusIndex)
      mask := mask + 2^(e.plusIndex*b.children.size+e.minusIndex)
      let t := d.states[e.target]!
      p := .both p (.equal a.children[e.plusIndex]! d.images[t.plusImage]!.parent)
      p := .both p (.equal b.children[e.minusIndex]! d.images[t.minusImage]!.parent)
    let allowed := if a.children.size == 2 && b.children.size == 2 then
      #[2,4,3,5,10,12,9,11,13]
      else if a.children.size == 1 && b.children.size == 1 then #[1]
      else #[1,2,3]
    unless allowed.contains mask do throw "incomplete or impossible local child-index pattern"
  return p

def componentCount (roles : Nat) (edges : List (Nat × Nat)) : Nat := Id.run do
  let mut reps := Array.range roles
  for (a,b) in edges do
    let ra := reps[a]!
    let rb := reps[b]!
    let root := min ra rb
    reps := reps.map fun r => if r == ra || r == rb then root else r
  return (reps.toList.eraseDups).length

def stirling : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | r+1, k+1 => (k+1) * stirling r (k+1) + stirling r k

/-- Coefficients in the Stirling basis. Equality components are found by union
of roles, not by testing all labelings. -/
def signature (roles : Nat) (p : Constraint) : Array Int := Id.run do
  let mut out := Array.replicate (roles+1) 0
  for t in p.compile do
    let c := componentCount roles t.equalities
    out := out.modify c (· + t.coefficient)
  return out

def supportCounts (roles : Nat) (p : Constraint) : Array Int :=
  let sig := signature roles p
  (Array.range (roles+1)).map fun n =>
    (Array.range (roles+1)).foldl
      (fun total c => total + sig[c]! * Int.ofNat (stirling c n)) 0

structure Request where
  name : String := ""
  roles : Nat
  constraint : Constraint
  deriving FromJson, ToJson

structure Result where
  name : String
  roles : Nat
  stirlingCoefficients : Array Int
  exactSupportCounts : Array Int
  supportedAlphabetSizes : Array Nat
  scope : String := "role_identifications; arithmetic_realization_and_source_orbits_not_counted"
  deriving ToJson

def analyze (req : Request) : Except String Result := do
  unless req.constraint.valid req.roles do throw "role index outside description"
  let counts := supportCounts req.roles req.constraint
  if counts.any (· < 0) then throw "internal error: negative support count"
  return {
    name := req.name
    roles := req.roles
    stirlingCoefficients := signature req.roles req.constraint
    exactSupportCounts := counts
    supportedAlphabetSizes := (Array.range (req.roles+1)).filter (fun n => counts[n]! > 0) }

def runDescriptions (path : String) : IO Unit := do
  let parsed := Json.parse (← IO.FS.readFile path) >>= fromJson? (α := Array Description)
  let descriptions ← match parsed with
    | .ok ds => pure ds
    | .error e => throw (IO.userError e)
  let out ← IO.getStdout
  for d in descriptions do
    let result := do
      let p ← d.constraint
      analyze { name := d.name, roles := d.roles, constraint := p }
    match result with
      | .ok r => out.putStrLn (toJson r).compress
      | .error e => throw (IO.userError s!"{d.name}: {e}")

def runBatch (args : List String) : IO Unit := do
  if args.head? == some "--descriptions" then
    let some path := args[1]? | throw (IO.userError "missing description-list JSON")
    return ← runDescriptions path
  let some path := args.head? | throw (IO.userError "usage: --blind-supports FILE.json")
  let parsed := Json.parse (← IO.FS.readFile path) >>= fromJson? (α := Array Request)
  let requests ← match parsed with
    | .ok rs => pure rs
    | .error e => throw (IO.userError e)
  let out ← IO.getStdout
  for req in requests do
    match analyze req with
    | .ok r => out.putStrLn (toJson r).compress
    | .error e => throw (IO.userError s!"{req.name}: {e}")

end PisotSpec.BlindDescriptionSupports
