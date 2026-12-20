/- Ravel Project, various models -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar
open Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison Matrix
def check (n : ℕ) : Bool :=
  let A : Fin (n*n) → Sq ℚ n := fun j => Matrix.of fun x y =>
    if x.val*n+y.val = j.val then 1 else 0
  let B : Fin (n*n) → Sq ℚ n := fun j => Matrix.of fun x y =>
    A j (Fin.rev x) (Fin.rev y)
  match solveFrame A B with
  | none => false
  | some M => M != 0 && (List.finRange (n*n)).all fun i => decide (B i * M = M * A i)
#guard ([1,2,3,4].all check)

open Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters

def coordinateCheck (k : ℕ) : Bool :=
  let m := 3^k
  let xs := List.range m
  xs.all fun i => xs.all fun j =>
    let x := Multiplicative.ofAdd (i : ZMod (3^k))
    let y := Multiplicative.ofAdd (j : ZMod (3^k))
    let ab := liftCoordinates k x y
    decide (coordinates ab.1 ab.2 = (x,y))

#guard ([0,1,2,3,4].all coordinateCheck)
#guard select (fun x : ℕ => x % 3) [0,3,6,7,8] == some 7
#guard select (fun x : ℕ => x % 3) [0,3,6] == none

def deckCheck : Bool :=
  let χ : (ZMod 7)ˣ →* ZMod 7 := Units.coeHom _
  let V : (ZMod 7)ˣ → Fin 4 → ZMod 7 := fun g j => (g : ZMod 7)^j.val
  (List.finRange 4).all fun j =>
    decide (evaluateDeck χ V j = ∑ g : (ZMod 7)ˣ, (g : ZMod 7)^(j.val+1)) &&
    decide (specialize χ 1 (evaluateDeck χ V) j = evaluateDeck χ V j)
#guard deckCheck

open Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor

-- Reciprocal pairs of primitive fifth roots modulo 11.
def orderingCheck : Bool :=
  let x : (ZMod 11)ˣ := ⟨3,4,by decide,by decide⟩
  let z : Slot → (ZMod 11)ˣ := fun i => x ^ (![1,2,4,3] (⟨i.val,i.val_lt⟩ : Fin 4) : ℕ)
  (1 :: others).all fun w => decide (search z (readings z w) = some w)

#guard orderingCheck
#guard ([0,1,2,3,4,8,9,10].map depth == [0,0,1,1,2,2,2,3])

-- A Jordan block with square-zero shift. The first Frobenius power
-- fixes the whole desired block and kills the other block.
def jordan (a : ZMod 3) : Module.End (ZMod 3) (ZMod 3 × ZMod 3) where
  toFun x := (a*x.1+x.2,a*x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

def jordanCheck : Bool :=
  (List.range 3).all fun i => (List.range 3).all fun j =>
    let v := ((i : ZMod 3),(j : ZMod 3))
    decide (factor (jordan 1) 1 2 1 v = v) &&
    decide (factor (jordan 2) 1 2 1 v = 0)
#guard jordanCheck

namespace ScalarRuntime
open Foundations.NumberTheory.AbelianSurfaces.Scalar

def primeCheck (N bound : ℕ) : Bool :=
  let (q,l,z) := Boundary.select N bound
  decide (q.Prime ∧ 3 < q ∧ ¬ q ∣ N ∧ l.Prime ∧ bound < l ∧ q ∣ l-1 ∧
    z ≠ 1 ∧ z^q % l = 1)

#guard ([1,2,3,5,6,10,12].all fun n => primeCheck n (2*n+7))

def spinCheck (q : ℕ) (a b : ℤ) : Bool :=
  let h := Betti.recoverSpin (q : ℚ) a b
  [(-1:ℚ),0,1/2,2,3].all fun t =>
    decide (Betti.reciprocalSpin (q : ℚ) h.1 h.2.1 h.2.2 t =
      Betti.evalEuler (Foundations.NumberTheory.AbelianSurfaces.Euler.good q a b) t)

#guard ([2,3,4,5,7,8,9,11].all fun q =>
  [-7,0,5].all fun a => [-2,0,9].all fun b => spinCheck q a b)
end ScalarRuntime

namespace ScalarRuntime
open Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
-- Powers of a diagonal joint operator. The last entry lies outside
-- the singleton spectrum. Test all singleton entries and the quotient.
def separationCheck (n : ℕ) : Bool :=
  let C : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun i => i.val+1)
  let coeff (z : ℚ) :=
    rationalSeparator C (fun _ : Fin 1 => (1:ℚ)) (fun _ _ => z) 0
  ((List.range n).all (fun i => coeff (i+1) == 0)) && coeff (n+1) == (n.factorial : ℚ)
#guard (List.range 7).all separationCheck
end ScalarRuntime

namespace ScalarRuntime
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
-- Exercise all elementary shifts at the first chamber point, including
-- polynomials with repeated roots. No eigenvalues or roots are computed.
def radialCheck (a b c d : ℚ) : Bool :=
  let w := value (companion a b c d)
  let expected := [1,a,b,c,d]
  (List.range 5).all fun r => elementary r w origin == expected[r]!

#guard (List.range 4).all fun m =>
  let t : ℚ := m
  radialCheck (4*t) (6*t^2) (4*t^3) (t^4) && radialCheck (t-1) (t+2) (t^2+1) (-t-3)
end ScalarRuntime

namespace ScalarRuntime
open Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
-- Ordered joint frames. Removing a required frame must change the answer
-- even when all four coordinates still occur separately in the list.
def frameCheck (n : ℕ) : Bool :=
  let x := fourPoints (1 : ℤ) (n+2) (n+3) (n+4)
  let ys := returns x
  occurs x ys.reverse && !(occurs x (ys.drop 1 ++ [fourPoints ((n:ℤ)+2) 1 0 0, fourPoints (0 : ℤ) 0 (n+4) (n+3)]))
#guard (List.range 30).all frameCheck
end ScalarRuntime
