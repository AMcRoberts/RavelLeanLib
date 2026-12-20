import Std

/-! Exact numerator-address descent for finite chronological directives.
The executable uses only integer coordinates. The path is ordered from
the outermost word toward the original seed and retains occurrence indices.
-/
namespace Foundations.Substitutions.Evolution.FaceOracle

abbrev Vec (n : Nat) := Fin n → Int
abbrev Rule (n : Nat) := Fin n → List (Fin n)
variable {n : Nat}

structure Hit (n : Nat) where
  origin : Vec n
  kind : Fin n
  path : List Nat

def Hit.enter (k : Nat) (h : Hit n) : Hit n := { h with path := k :: h.path }

def unit (i : Fin n) : Vec n := fun j => if j = i then 1 else 0

def minus (x y : Vec n) : Vec n := fun i => x i - y i

/-- Force a finite table once. This prevents coordinate functions
from recursively recomputing entire columns at every lookup. -/
@[noinline] def cache {α : Type} (f : Fin n → α) : Vector α n := Vector.ofFn f

def width (col : Fin n → Vec n) (w : List (Fin n)) : Vec n :=
  fun i => (w.map (fun a => col a i)).sum

structure Program (n : Nat) where
  col : Fin n → Vec n
  read : (Vec n → Bool) → Vec n → Fin n → Option (Hit n)

def base (n : Nat) : Program n where
  col := unit
  read p x i := if p (minus x (unit i)) then some ⟨x,i,[]⟩ else none

def seek (P : Program n) (p : Vec n → Bool) (x : Vec n) (k : Nat) :
    List (Fin n) → Option (Hit n)
  | [] => none
  | i :: w =>
    let y := (cache (minus x (P.col i))).get
    if p y then (P.read p x i).map (Hit.enter k)
    else seek P p y (k+1) w

def extend (P : Program n) (s : Rule n) : Program n where
  col := let cols := cache fun i => cache (width P.col (s i))
         fun i => (cols.get i).get
  read p x i := seek P p x 0 (s i)

/-- Chronological order. Each new word uses the previous level's columns. -/
def compile (n : Nat) (seq : List (Rule n)) := seq.foldl extend (base n)

def lookup (P : Program n) (p : Vec n → Bool) (face : Vec n → Fin n → Bool)
    (x : Vec n) (i : Fin n) : Option (Hit n) :=
  if p x || !(p (minus x (P.col i))) then none
  else (P.read p x i).filter fun h => face h.origin h.kind

def coordList (x : Vec n) : List Int := List.ofFn x

structure Seed (n : Nat) where
  box : Vec n
  cells : List (List Int)

def Seed.below (I : Seed n) (x : Vec n) : Bool :=
  (List.finRange n).any (fun i => x i < 0) || I.cells.contains (coordList x)

def vector (n : Nat) (xs : List Int) : Vec n := fun i => xs[i.val]?.getD 0

def Seed.closed (I : Seed n) : Bool :=
  I.cells.all fun xs => (List.finRange n).all fun i =>
    I.below (minus (vector n xs) (unit i))

def Seed.face (I : Seed n) (x : Vec n) (i : Fin n) : Bool :=
  (List.finRange n).all (fun j => 0 ≤ x j && x j ≤ I.box j && (j == i || x j < I.box j)) &&
    !(I.below x) && I.below (minus x (unit i))

def observe (P : Program n) (I : Seed n) (x : Vec n) (i : Fin n) :=
  lookup P I.below I.face x i

def common : List Nat → List Nat → List Nat
  | a::s, b::t => if a = b then a :: common s t else []
  | _, _ => []

def age (hits : List (Option (Hit n))) : Int :=
  match hits.mapM (fun h => h.map Hit.path) with
  | some (p::ps) => (ps.foldl common p).length
  | _ => -1

end Foundations.Substitutions.Evolution.FaceOracle
