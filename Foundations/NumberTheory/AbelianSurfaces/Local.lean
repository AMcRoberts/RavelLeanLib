/- Ravel Project, various models
References and scope in docs/AbelianSurfaces.md. -/
import Std

/-! Exact arithmetic of degree-at-most-four inverse Euler polynomials.
The convention is P(T) = det(1 - T F | (ker N)^I). A missing place
is represented by none, while some 1 denotes a known trivial factor. -/
namespace Foundations.NumberTheory.AbelianSurfaces

structure Euler where
  c₁ : Int
  c₂ : Int
  c₃ : Int
  c₄ : Int
  deriving DecidableEq, Repr, Inhabited

namespace Euler

def trivial : Euler := ⟨0,0,0,0⟩

def good (p trace middle : Int) : Euler :=
  ⟨-trace,middle,-p*trace,p^2⟩

/-- The trace and middle coefficient from #C(F_p), #C(F_{p²}).
Reject a nonintegral middle coefficient. Smoothness is checked by the caller. -/
def fromCounts (p n₁ n₂ : Int) : Option Euler :=
  let a := p + 1 - n₁
  let m := a^2 - (p^2 + 1 - n₂)
  if m % 2 = 0 then some (good p a (m / 2)) else none

def extensionCounts (p : Int) (e : Euler) : Int × Int :=
  (p + 1 + e.c₁, p^2 + 1 - (e.c₁^2 - 2*e.c₂))

/-- Includes multiplicative and additive elliptic reduction by taking
the quadratic term to be zero at those primes. -/
def product (a b c d : Int) : Euler :=
  ⟨a+c, b+a*c+d, a*d+b*c,b*d⟩

def split (p a b : Int) := product (-a) p (-b) p
def inert (p trace : Int) : Euler := ⟨0,-trace,0,p^2⟩

/-- Substitution T ↦ χT. At a ramified twist one must first recompute inertia. -/
def scale (χ : Int) (e : Euler) : Euler :=
  ⟨χ*e.c₁,χ^2*e.c₂,χ^3*e.c₃,χ^4*e.c₄⟩

def eval (e : Euler) (t : Int) : Int :=
  1 + t*(e.c₁+t*(e.c₂+t*(e.c₃+t*e.c₄)))

/-- State after r steps stores a(p^r),...,a(p^(r-3)), padded by zero. -/
def state (e : Euler) : Nat → Int × Int × Int × Int
  | 0 => (1,0,0,0)
  | r+1 =>
    let (a,b,c,d) := e.state r
    (-(e.c₁*a + e.c₂*b + e.c₃*c + e.c₄*d),a,b,c)

def coeff (e : Euler) (r : Nat) := (e.state r).1

/-- A degree-four factor is a product of rational elliptic good
factors only if there is a pair of integral traces with these values. -/
def ellipticTraces (p : Int) (e : Euler) : Option (Int × Int) :=
  let d := e.c₁^2 - 4*(e.c₂ - 2*p)
  let t : Int := Nat.sqrt d.toNat
  let a := (-e.c₁+t)/2
  let b := -e.c₁-a
  if split p a b = e then some (a,b) else none
end Euler

abbrev LocalSystem := Nat → Option Euler

/-- Expand an already factored integer. Missing primes propagate. -/
def onFactors (F : LocalSystem) : List (Nat × Nat) → Option Int
  | [] => some 1
  | (p,r)::xs => do
    let e ← F p
    let a ← onFactors F xs
    return e.coeff r * a

/-- Trial division, stopping as soon as the remaining cofactor is prime.
A zero exponent does not require any data at that prime. -/
def coefficient (F : LocalSystem) (n : Nat) : Option Int := Id.run do
  if n == 0 then return none
  let mut rem := n
  let mut ans : Int := 1
  for p in [2:n+1] do
    if rem == 1 then break
    if p*p > rem then
      let some e := F rem | return none
      return some (ans*e.coeff 1)
    if rem % p == 0 then
      let some e := F p | return none
      let mut r := 0
      for _ in [0:n] do
        if rem % p != 0 then break
        rem := rem / p
        r := r+1
      ans := ans*e.coeff r
  return some ans

end Foundations.NumberTheory.AbelianSurfaces
