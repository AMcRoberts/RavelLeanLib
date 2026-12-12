import Mathlib

/-!
Complete executable finite root-isolation implementation.

The C++ source contract is `RootInterval` plus the generic Sturm isolator in
`math/sturm.hpp` and `exact_pisot.h`.  Sturm's theorem is the mathematical
source (Sturm, 1829); polynomial pseudo-division follows Knuth II §4.6.1
and Cohen §3.1.  This file keeps every polynomial as a finite rational
coefficient list, so evaluation, division, chain construction, signs, and
bisection are all computable.
-/
namespace Foundations
namespace RootIsolationComplete

structure PolyQ where
  coeffs : List ℚ

def PolyQ.zero : PolyQ := ⟨[]⟩

def PolyQ.normalize (p : PolyQ) : PolyQ :=
  ⟨p.coeffs.reverse.dropWhile (· = 0) |>.reverse⟩

def PolyQ.coeff (p : PolyQ) (n : ℕ) : ℚ :=
  p.normalize.coeffs.getD n 0

def PolyQ.isZero (p : PolyQ) : Bool :=
  p.normalize.coeffs = []

def PolyQ.degree (p : PolyQ) : ℕ :=
  p.normalize.coeffs.length - 1

def PolyQ.leadingCoeff (p : PolyQ) : ℚ :=
  p.normalize.coeffs.getLastD 0

def PolyQ.add (p q : PolyQ) : PolyQ :=
  let n := max p.normalize.coeffs.length q.normalize.coeffs.length
  { coeffs := (List.range n).map (fun i => p.coeff i + q.coeff i) } |>.normalize

def PolyQ.neg (p : PolyQ) : PolyQ :=
  { coeffs := p.normalize.coeffs.map (-·) } |>.normalize

def PolyQ.sub (p q : PolyQ) : PolyQ :=
  p.add q.neg

def PolyQ.scale (p : PolyQ) (c : ℚ) : PolyQ :=
  { coeffs := p.normalize.coeffs.map (c * ·) } |>.normalize

def PolyQ.shift (p : PolyQ) (n : ℕ) : PolyQ :=
  { coeffs := List.replicate n 0 ++ p.normalize.coeffs } |>.normalize

def PolyQ.mul (p q : PolyQ) : PolyQ :=
  let p := p.normalize
  let q := q.normalize
  { coeffs := (List.range (p.coeffs.length + q.coeffs.length)).map (fun n =>
      (List.range (n + 1)).foldl (fun value i =>
        value + p.coeff i * q.coeff (n - i)) 0) } |>.normalize

def PolyQ.derivative (p : PolyQ) : PolyQ :=
  { coeffs := (List.range p.normalize.coeffs.length).map (fun n =>
      (n : ℚ) * p.coeff (n + 1)) } |>.normalize

def PolyQ.divModFuel : ℕ → PolyQ → PolyQ → PolyQ × PolyQ
  | 0, p, q => (PolyQ.zero, p.normalize)
  | fuel + 1, p, q =>
      let p := p.normalize
      let q := q.normalize
      if q.isZero then
        (PolyQ.zero, p)
      else if p.isZero || p.degree < q.degree then
        (PolyQ.zero, p)
      else
        let shift := p.degree - q.degree
        let factor := p.leadingCoeff / q.leadingCoeff
        let term := q.scale factor |>.shift shift
        let next := p.sub term
        let (quotient, remainder) := PolyQ.divModFuel fuel next q
        (quotient.add { coeffs := List.replicate shift 0 ++ [factor] }, remainder)

def PolyQ.divMod (p q : PolyQ) : PolyQ × PolyQ :=
  PolyQ.divModFuel (p.normalize.coeffs.length + q.normalize.coeffs.length + 1) p q

def PolyQ.remainder (p q : PolyQ) : PolyQ :=
  (p.divMod q).2

def PolyQ.eval (p : PolyQ) (x : ℚ) : ℚ :=
  p.normalize.coeffs.reverse.foldl (fun value coefficient => value * x + coefficient) 0

def PolyQ.fromIntegerCoeffs (coefficients : List ℤ) : PolyQ :=
  ⟨coefficients.map (fun c => (c : ℚ))⟩

def sturmChainAux : ℕ → PolyQ → PolyQ → List PolyQ
  | 0, previous, current => [previous, current]
  | fuel + 1, previous, current =>
      if current.isZero then [previous]
      else
        let next := (previous.remainder current).neg
        previous :: sturmChainAux fuel current next

def sturmChain (p : PolyQ) : List PolyQ :=
  if p.isZero then []
  else sturmChainAux (p.normalize.coeffs.length + 1) p p.derivative

def rationalSign (x : ℚ) : Int :=
  if x < 0 then -1 else if x > 0 then 1 else 0

def signChangesAux : Option Int → List Int → ℕ
  | previous, [] => 0
  | none, sign :: rest => signChangesAux (some sign) rest
  | some previous, sign :: rest =>
      (if sign ≠ 0 ∧ sign ≠ previous then 1 else 0) +
        signChangesAux (some sign) rest

def signChanges (values : List ℚ) : ℕ :=
  signChangesAux none (values.map rationalSign |>.filter (· ≠ 0))

def sturmVariationAt (p : PolyQ) (x : ℚ) : ℕ :=
  signChanges ((sturmChain p).map (fun q => q.eval x))

def rootCount (p : PolyQ) (lower upper : ℚ) : ℕ :=
  sturmVariationAt p lower - sturmVariationAt p upper

structure RootIsolationInput where
  coefficients : List ℤ
  lower : ℚ
  upper : ℚ
  lower_le_upper : lower ≤ upper
  precision : ℕ

structure RationalInterval where
  lower : ℚ
  upper : ℚ

def bisectStep (p : PolyQ) (interval : RationalInterval) : RationalInterval :=
  let midpoint := (interval.lower + interval.upper) / 2
  let lowerValue := p.eval interval.lower
  let midpointValue := p.eval midpoint
  if lowerValue = 0 then
    { lower := interval.lower, upper := interval.lower }
  else if midpointValue = 0 then
    { lower := midpoint, upper := midpoint }
  else if lowerValue * midpointValue ≤ 0 then
    { lower := interval.lower, upper := midpoint }
  else
    { lower := midpoint, upper := interval.upper }

def refine (p : PolyQ) : ℕ → RationalInterval → RationalInterval
  | 0, interval => interval
  | steps + 1, interval => refine p steps (bisectStep p interval)

structure RootIsolationResult where
  polynomial : PolyQ
  interval : RationalInterval
  rootCount : ℕ

def isolateRealRoot (input : RootIsolationInput) : RootIsolationResult :=
  let polynomial := PolyQ.fromIntegerCoeffs input.coefficients
  let interval := refine polynomial input.precision
    { lower := input.lower, upper := input.upper }
  { polynomial := polynomial
    interval := interval
    rootCount := rootCount polynomial interval.lower interval.upper }

def hasUniqueRoot (result : RootIsolationResult) : Bool :=
  result.rootCount = 1

end RootIsolationComplete
end Foundations
