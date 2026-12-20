/- Ravel Project, various models
The point-count evaluator for Y² = x⁶ + 2x³ + 4x² + 4x + 1 at primes
p ≡ 3 (mod 4). Over 𝔽_{p²} = 𝔽_p[i], i² = -1, the sextic at a + b i is
computed by Horner steps on coordinate pairs; the quadratic character of
𝔽_{p²} is read on the norm and that of 𝔽_p directly, both from one two-bit
table of `1 + χ_p`. Conjugate points `a ± b i` have the same norm, so each
row counts `b = 0` once and `b = 1, …, (p-1)/2` twice. All arithmetic is
written with the primitive operations the kernel evaluates directly.
`Curve249Points` proves what these numbers count. -/
import Mathlib.Data.Nat.Prime.Basic
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count

/-- Two-bit table: field `y` holds `1` at zero, `2` at the nonzero squares
`x²` (`1 ≤ x ≤ p - 1`) and `0` elsewhere. -/
def table (p : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1
    (fun x m => Nat.lor m (Nat.shiftLeft 2 (Nat.mul 2 (Nat.mod (Nat.mul (Nat.succ x) (Nat.succ x)) p))))
    (Nat.sub p 1)

def look (t y : ℕ) : ℕ := Nat.mod (Nat.shiftRight t (Nat.mul 2 y)) 4

/-- One Horner step `(u + v i)(a + b i) + c` on reduced residues. -/
def step (p a b u v c : ℕ) : ℕ × ℕ :=
  (Nat.mod (Nat.add (Nat.add (Nat.mul u a) (Nat.mul (Nat.sub p 1) (Nat.mod (Nat.mul v b) p))) c) p,
   Nat.mod (Nat.add (Nat.mul u b) (Nat.mul v a)) p)

/-- Coordinates of `x⁶ + 2x³ + 4x² + 4x + 1` at `x = a + b i`. -/
def chain (p a b : ℕ) : ℕ × ℕ :=
  match step p a b a b 0 with
  | (u₂, v₂) => match step p a b u₂ v₂ 2 with
  | (u₃, v₃) => match step p a b u₃ v₃ 4 with
  | (u₄, v₄) => match step p a b u₄ v₄ 4 with
  | (u₅, v₅) => step p a b u₅ v₅ 1

/-- The norm of the sextic at `a + b i`. -/
def sexticNorm (p a b : ℕ) : ℕ :=
  match chain p a b with
  | (u, v) => Nat.mod (Nat.add (Nat.mul u u) (Nat.mul v v)) p

/-- Affine points over `𝔽_{p²}` with real part `a`. -/
def row (p t a : ℕ) : ℕ :=
  Nat.add (look t (sexticNorm p a 0))
    (Nat.mul 2 (Nat.rec (motive := fun _ => ℕ) 0
      (fun b acc => Nat.add acc (look t (sexticNorm p a (Nat.succ b)))) (Nat.div (Nat.sub p 1) 2)))

/-- Projective points over `𝔽_{p²}`: the affine rows and two points at infinity. -/
def pointsSquare (p : ℕ) : ℕ :=
  Nat.add 2 (Nat.rec (motive := fun _ => ℕ) 0 (fun a acc => Nat.add acc (row p (table p) a)) p)

/-- Projective points over `𝔽_p`: the sextic at `a` is the first coordinate at `b = 0`. -/
def pointsLine (p : ℕ) : ℕ :=
  Nat.add 2 (Nat.rec (motive := fun _ => ℕ) 0
    (fun a acc => Nat.add acc (look (table p) (chain p a 0).1)) p)

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count
