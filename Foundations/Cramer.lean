import Mathlib

/-!
Exact linear algebra over ℚ and over `Q(β) = ℚ[X]/(minpoly)`.

Two routes coexist:

* `replaceColumn` / `rationalSolve` — Cramer's rule via `Matrix.det`.
  Correct as a statement, but NON-REDUCING: Mathlib's `Matrix.det` is the
  Leibniz permutation sum, `Classical`-dependent, with no compiled
  implementation.  Kept for statement value only.

* `FRat`, `gaussSolveF`, `fqMul`, `fqSolve`, `fqInv`, `rightEigenvectorF`
  — the functional route: Gaussian elimination with partial pivoting
  (Gauss; see H. Cohen, *A Course in Computational Algebraic Number
  Theory*, GTM 138, §2.2–2.3) over exact rationals in lowest terms, and
  power-basis arithmetic in `Q(β)` reduced modulo the minimal polynomial
  (Cohen §4.2; Ch. Frougny & B. Solomyak, *Finite β-expansions*, Theoret.
  Comput. Sci. 65 (1992), 197–219).  `#eval`-reduces; `Classical.choice`-free.

A finite coefficient algebra `Fin d → ·` is lifted to ordinary linear
algebra by its regular representation: multiplication by a fixed element
is a `d×d` matrix over the ground field.
-/
namespace Foundations
namespace Cramer

def replaceColumn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (b : ι → ℚ) (column : ι) : Matrix ι ι ℚ :=
  fun i j => if j = column then b i else M i j

def rationalSolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ) (b : ι → ℚ) : Option (ι → ℚ) :=
  let denominator := M.det
  if denominator = 0 then none
  else some (fun j => (replaceColumn M b j).det / denominator)

def multiplicationMatrix {d : ℕ}
    (mul : (Fin d → ℚ) → (Fin d → ℚ) → (Fin d → ℚ))
    (basis : Fin d → Fin d → ℚ)
    (a : Fin d → ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  fun i j => mul a (basis j) i

def inverseViaCramer {d : ℕ}
    (mul : (Fin d → ℚ) → (Fin d → ℚ) → (Fin d → ℚ))
    (basis : Fin d → Fin d → ℚ)
    (one : Fin d → ℚ) (a : Fin d → ℚ) : Option (Fin d → ℚ) :=
  rationalSolve (multiplicationMatrix mul basis a) one

def blockMatrix {d n : ℕ}
    (mul : (Fin d → ℚ) → (Fin d → ℚ) → (Fin d → ℚ))
    (basis : Fin d → Fin d → ℚ)
    (M : Fin n → Fin n → (Fin d → ℚ)) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℚ :=
  fun (i, a) (j, b) => mul (M i j) (basis b) a

def blockRhs {d n : ℕ} (b : Fin n → Fin d → ℚ) :
    Fin n × Fin d → ℚ :=
  fun (i, a) => b i a

def blockSolve {d n : ℕ}
    (mul : (Fin d → ℚ) → (Fin d → ℚ) → (Fin d → ℚ))
    (basis : Fin d → Fin d → ℚ)
    (M : Fin n → Fin n → (Fin d → ℚ))
    (b : Fin n → Fin d → ℚ) :
    Option (Fin n → Fin d → ℚ) :=
  (rationalSolve (blockMatrix mul basis M) (blockRhs b)).map
    (fun solution i a => solution (i, a))


/-! ############################################################
### `FRat` — exact rationals in lowest terms (numerator `Int`, denominator `Nat`)
############################################################ -/

structure FRat where
  num : Int
  den : Nat
deriving Repr, DecidableEq

instance : Inhabited FRat := ⟨0, 1⟩

namespace FRat

/-- Normalize `n / d` (`d : Nat`, treated as positive; `d = 0 ↦ 0`). -/
def normN (n : Int) (d : Nat) : FRat :=
  if d = 0 then ⟨0, 1⟩ else
  let g := Nat.gcd n.natAbs d
  if g = 0 then ⟨0, 1⟩ else ⟨n / (g : Int), d / g⟩

def ofInt (n : Int) : FRat := ⟨n, 1⟩
def zero : FRat := ⟨0, 1⟩
def one : FRat := ⟨1, 1⟩
def isZero (q : FRat) : Bool := q.num == 0
def neg (q : FRat) : FRat := ⟨-q.num, q.den⟩
def add (a b : FRat) : FRat :=
  normN (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
def sub (a b : FRat) : FRat := add a (neg b)
def mul (a b : FRat) : FRat := normN (a.num * b.num) (a.den * b.den)
def inv (a : FRat) : FRat :=
  if a.num == 0 then ⟨0, 1⟩
  else if a.num < 0 then normN (-(a.den : Int)) a.num.natAbs
  else normN (a.den : Int) a.num.natAbs
def div (a b : FRat) : FRat := mul a (inv b)
noncomputable def toReal (q : FRat) : ℝ := (q.num : ℝ) / (q.den : ℝ)

end FRat

/-! ############################################################
### `Q(β)` power-basis arithmetic and Gaussian elimination (Cohen §2.2–2.3, §4.2)
############################################################ -/

/-- A `Q(β)` element: `d` power-basis coordinates over `FRat`. -/
abbrev FQ (d : ℕ) := Fin d → FRat

/-- `Q(β)` field data: the monic integer charpoly `x^d + Σ_{i<d} cp i · x^i`. -/
structure FQRing (d : ℕ) where
  cp : Fin (d + 1) → Int
  monic : cp ⟨d, Nat.lt_succ_self d⟩ = 1

def fqZero (d : ℕ) : FQ d := fun _ => FRat.zero
def fqOne (d : ℕ) : FQ d := fun i => if i.1 = 0 then FRat.one else FRat.zero
def fqInt (d : ℕ) (n : Int) : FQ d := fun i => if i.1 = 0 then FRat.ofInt n else FRat.zero
def fqBasis (d k : ℕ) : FQ d := fun i => if i.1 = k then FRat.one else FRat.zero
def fqBeta (d : ℕ) : FQ d := fqBasis d 1
def fqAdd {d : ℕ} (x y : FQ d) : FQ d := fun i => FRat.add (x i) (y i)
def fqNeg {d : ℕ} (x : FQ d) : FQ d := fun i => FRat.neg (x i)
def fqSub {d : ℕ} (x y : FQ d) : FQ d := fun i => FRat.sub (x i) (y i)

/-- `Q(β)` multiplication: power-basis convolution, then reduce every
`β^k` with `k ≥ d` by `β^d = -Σ_{i<d} cp i · β^i` (reduction modulo the
minimal polynomial; Cohen §4.2). -/
def fqMul {d : ℕ} (R : FQRing d) (x y : FQ d) : FQ d := Id.run do
  let mut v : Array FRat := Array.replicate (2 * d) FRat.zero
  for i in List.finRange d do
    for j in List.finRange d do
      let idx := i.1 + j.1
      v := v.set! idx (FRat.add (v[idx]!) (FRat.mul (x i) (y j)))
  for k in (List.range (2 * d)).reverse do
    if d ≤ k ∧ k < 2 * d then
      let lead := v[k]!
      v := v.set! k FRat.zero
      for i in List.finRange d do
        let tgt := k - d + i.1
        let c := if h : i.1 < d + 1 then R.cp ⟨i.1, h⟩ else 0
        v := v.set! tgt (FRat.sub (v[tgt]!) (FRat.mul lead (FRat.ofInt c)))
  return (fun i => v[i.1]!)

/-- `∑ᵢ xᵢ · yᵢ` in `Q(β)`. -/
def fqDot {d : ℕ} (R : FQRing d) (x y : Fin d → FQ d) : FQ d :=
  (List.finRange d).foldl (fun acc i => fqAdd acc (fqMul R (x i) (y i))) (fqZero d)

/-- Gaussian elimination with partial pivoting over `FRat`; solves
`A x = b` for the `n×n` rational system (Gauss; Cohen §2.2). -/
def gaussSolveF (n : ℕ) (A : Fin n → Fin n → FRat) (b : Fin n → FRat) :
    Option (Fin n → FRat) := Id.run do
  let mut aug : Array (Array FRat) := Array.ofFn (fun i : Fin n =>
    (Array.ofFn (fun j : Fin n => A i j)).push (b i))
  for col in List.finRange n do
    let mut piv : Option (Fin n) := none
    for row in List.finRange n do
      if row.1 ≥ col.1 && piv.isNone && !FRat.isZero ((aug[row.1]!)[col.1]!) then
        piv := some row
    match piv with
    | none => return none
    | some p =>
      if p.1 ≠ col.1 then
        let tmp := aug[p.1]!
        aug := aug.set! p.1 (aug[col.1]!)
        aug := aug.set! col.1 tmp
      let pv := (aug[col.1]!)[col.1]!
      for row in List.finRange n do
        if row.1 > col.1 then
          let factor := FRat.div ((aug[row.1]!)[col.1]!) pv
          if !FRat.isZero factor then
            let newrow := Array.ofFn (fun k : Fin (n + 1) =>
              FRat.sub ((aug[row.1]!)[k.1]!) (FRat.mul factor ((aug[col.1]!)[k.1]!)))
            aug := aug.set! row.1 newrow
  let mut x : Array FRat := Array.replicate n FRat.zero
  for row in (List.finRange n).reverse do
    let mut s := (aug[row.1]!)[n]!
    for k in List.finRange n do
      if k.1 > row.1 then
        s := FRat.sub s (FRat.mul ((aug[row.1]!)[k.1]!) (x[k.1]!))
    let diag := (aug[row.1]!)[row.1]!
    if FRat.isZero diag then return none
    x := x.set! row.1 (FRat.div s diag)
  return some (fun i => x[i.1]!)

/-! ############################################################
### §3–§4 — the contracting projection π, exact over `Q(β)`

Paper (§3): P is the plane orthogonal to the positive left eigenvector
`vλ` of `E₀(σ)`; π (§4) projects onto P along the positive right
eigendirection `uλ`; π(x) = x − (⟨x,vλ⟩ / ⟨uλ,vλ⟩)·uλ.  Over `Q(β)`
every step is exact and reducing.
############################################################ -/

/-- Solve a `Q(β)`-linear `m×m` system `C v = b` by expanding to the
`(m·d)`-square regular-representation rational system and running
`gaussSolveF`. -/
def fqSolve {d : ℕ} (R : FQRing d) (m : ℕ)
    (C : Fin m → Fin m → FQ d) (b : Fin m → FQ d) : Option (Fin m → FQ d) :=
  let A : Fin (m * d) → Fin (m * d) → FRat := fun I J =>
    let i := I.1 / d; let k := I.1 % d; let j := J.1 / d; let l := J.1 % d
    if hi : i < m then if hj : j < m then if hk : k < d then
      fqMul R (C ⟨i, hi⟩ ⟨j, hj⟩) (fqBasis d l) ⟨k, hk⟩ else FRat.zero
      else FRat.zero else FRat.zero
  let rhs : Fin (m * d) → FRat := fun I =>
    let i := I.1 / d; let k := I.1 % d
    if hi : i < m then (if hk : k < d then b ⟨i, hi⟩ ⟨k, hk⟩ else FRat.zero) else FRat.zero
  match gaussSolveF (m * d) A rhs with
  | none => none
  | some sol => some (fun j l =>
      if h : j.1 * d + l.1 < m * d then sol ⟨j.1 * d + l.1, h⟩ else FRat.zero)

/-- Exact `Q(β)` inverse of a single element, via the `d×d`
regular-representation solve `L_a y = 1`. -/
def fqInv {d : ℕ} (R : FQRing d) (a : FQ d) : Option (FQ d) :=
  match fqSolve R 1 (fun _ _ => a) (fun _ => fqOne d) with
  | none => none
  | some y => some (y ⟨0, Nat.one_pos⟩)

/-- Right eigenvector of an integer `d×d` matrix `N` for the Pisot root
β over `Q(β)`, normalised `v[d-1] = 1`: solves the reduced
`(d-1)×(d-1)` system `(N − βI)[<d-1] v[<d-1] = −N[<d-1,d-1]`. -/
def rightEigenvectorF {d : ℕ} (R : FQRing d) (hd : 1 < d)
    (N : Fin d → Fin d → Int) : Option (Fin d → FQ d) :=
  let m := d - 1
  let C : Fin m → Fin m → FQ d := fun i j =>
    let ii : Fin d := ⟨i.1, by omega⟩
    let jj : Fin d := ⟨j.1, by omega⟩
    if i.1 = j.1 then fqSub (fqInt d (N ii jj)) (fqBeta d) else fqInt d (N ii jj)
  let b : Fin m → FQ d := fun i =>
    fqNeg (fqInt d (N ⟨i.1, by omega⟩ ⟨d - 1, by omega⟩))
  match fqSolve R m C b with
  | none => none
  | some v => some (fun k => if hk : k.1 < m then v ⟨k.1, hk⟩ else fqOne d)

end Cramer
end Foundations
