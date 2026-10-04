import Foundations.Substitutions.GreedyBoundCertificate

/-!
# Executable certificate generator

Exact rational arithmetic only.  The Lyapunov equation `H - AᵀHA = I` is solved by
Gaussian elimination, the factors come from rational LDL, and the root bracket by
bisection of the relation polynomial.  Nothing here is trusted: the output is a
candidate, and `GreedyBoundCertificate.check` is the only authority.
-/

namespace Foundations.Substitutions.CertificateGenerator

open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.RootIsolation

abbrev Mat := Array (Array ℚ)

def Mat.get (M : Mat) (i j : ℕ) : ℚ := (M.getD i #[]).getD j 0

def matOfFn (n : ℕ) (f : Fin n → Fin n → ℚ) : Mat :=
  Array.ofFn fun i => Array.ofFn fun j => f i j

/-- Gauss--Jordan elimination on an augmented `m × (m+1)` system. -/
def solveAug (m : ℕ) (rows : Array (Array ℚ)) : Option (Array ℚ) := Id.run do
  let mut a := rows
  for c in [0:m] do
    let mut piv : Option ℕ := none
    for r in [c:m] do
      if piv.isNone && (a[r]!)[c]! ≠ 0 then piv := some r
    match piv with
    | none => return none
    | some r =>
      let tmp := a[c]!
      a := a.set! c a[r]!
      a := a.set! r tmp
      let pv := (a[c]!)[c]!
      let rowc := (a[c]!).map (· / pv)
      a := a.set! c rowc
      for r2 in [0:m] do
        if r2 ≠ c then
          let f := (a[r2]!)[c]!
          if f ≠ 0 then
            a := a.set! r2 ((Array.range (m + 1)).map fun k => (a[r2]!)[k]! - f * rowc[k]!)
  return some ((Array.range m).map fun i => (a[i]!)[m]!)

/-- Rational `L D Lᵀ` of a symmetric matrix; fails on a negative pivot. -/
def ldl (n : ℕ) (M : Mat) : Option (Mat × Array ℚ) := Id.run do
  let mut m := M
  let mut L : Mat := (Array.range n).map fun i => (Array.range n).map fun j =>
    if i = j then 1 else 0
  let mut d : Array ℚ := (Array.range n).map fun _ => 0
  for k in [0:n] do
    let dk := m.get k k
    if dk < 0 then return none
    d := d.set! k dk
    if dk = 0 then
      for i in [k+1:n] do
        if m.get i k ≠ 0 then return none
    else
      for i in [k+1:n] do
        L := L.set! i ((L[i]!).set! k (m.get i k / dk))
      for i in [k+1:n] do
        for j in [k+1:n] do
          let v := m.get i j - L.get i k * dk * L.get j k
          m := m.set! i ((m[i]!).set! j v)
  return some (L, d)

/-- Gauss--Jordan with free columns set to zero (always returns a solution of a
consistent system; the caller checks the result). -/
def solveAugFree (m : ℕ) (rows : Array (Array ℚ)) : Array ℚ := Id.run do
  let mut a := rows
  let mut pivCol : Array ℕ := #[]
  let mut nextRow := 0
  for c in [0:m] do
    let mut piv : Option ℕ := none
    for r in [nextRow:m] do
      if piv.isNone && (a[r]!)[c]! ≠ 0 then piv := some r
    match piv with
    | none => pure ()
    | some r =>
      let tmp := a[nextRow]!
      a := a.set! nextRow a[r]!
      a := a.set! r tmp
      let pv := (a[nextRow]!)[c]!
      let rowc := (a[nextRow]!).map (· / pv)
      a := a.set! nextRow rowc
      for r2 in [0:m] do
        if r2 ≠ nextRow then
          let f := (a[r2]!)[c]!
          if f ≠ 0 then
            a := a.set! r2 ((Array.range (m + 1)).map fun k => (a[r2]!)[k]! - f * rowc[k]!)
      pivCol := pivCol.push c
      nextRow := nextRow + 1
  let mut x : Array ℚ := (Array.range m).map fun _ => 0
  for t in [0:pivCol.size] do
    x := x.set! pivCol[t]! ((a[t]!)[m]!)
  return x

/-- Evaluation functional `(t^i)`. -/
def evalVec (n : ℕ) (t : ℚ) : Fin n → ℚ := fun i => t ^ i.val

/-- Least-squares solution of `H - AᵀHA = Q`, symmetrized.  When two eigenvalues of `A`
multiply to one (a reciprocal conjugate pair) the operator is singular and `Q` is
chosen orthogonal to its kernel, up to the bracket's precision. -/
def lyapunovLeastSquares (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ)
    (Q : Mat) : Mat :=
  let Af : ℕ → ℕ → ℚ := fun a b => if h : a < n ∧ b < n then A ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
  let m := n * n
  let coef : ℕ → ℕ → ℚ := fun r c =>
    let i := r / n
    let j := r % n
    let a := c / n
    let b := c % n
    (if a = i ∧ b = j then 1 else 0) - Af a i * Af b j
  let rhs : ℕ → ℚ := fun r => Q.get (r / n) (r % n)
  let rows : Array (Array ℚ) := (Array.range m).map fun c1 =>
    (Array.range (m + 1)).map fun c2 =>
      if c2 = m then (Finset.range m).sum fun r => coef r c1 * rhs r
      else (Finset.range m).sum fun r => coef r c1 * coef r c2
  let x := solveAugFree m rows
  (Array.range n).map fun i => (Array.range n).map fun j =>
    (x[i * n + j]! + x[j * n + i]!) / 2

/-- Solve `H - AᵀHA = I` for the power-basis companion `A`. -/
def lyapunovSolution (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : Option Mat := do
  let Af : ℕ → ℕ → ℚ := fun a b => if h : a < n ∧ b < n then A ⟨a, h.1⟩ ⟨b, h.2⟩ else 0
  let rows : Array (Array ℚ) := (Array.range (n * n)).map fun r =>
    let i := r / n
    let j := r % n
    (Array.range (n * n + 1)).map fun c =>
      if c = n * n then (if i = j then 1 else 0)
      else
        let a := c / n
        let b := c % n
        (if a = i ∧ b = j then 1 else 0) - Af a i * Af b j
  let x ← solveAug (n * n) rows
  pure ((Array.range n).map fun i => (Array.range n).map fun j => x[i * n + j]!)

def matrixOfMat (n : ℕ) (M : Mat) : Matrix (Fin n) (Fin n) ℚ := fun i j => M.get i j

def bracketUpper (rel : List ℤ) : Option ℚ :=
  ((List.range 2000).map (fun m => ((m + 2 : ℕ) : ℚ))).find?
    fun x => 0 < (quotientRelationPolynomial rel).eval x

/-- Bisect keeping `p(lo) < 0 < p(hi)`; a rational root shrinks the bracket around itself. -/
def bisectBracket (rel : List ℤ) (lo hi : ℚ) : ℕ → ℚ × ℚ
  | 0 => (lo, hi)
  | k + 1 =>
    let mid := (lo + hi) / 2
    let v := (quotientRelationPolynomial rel).eval mid
    if v < 0 then bisectBracket rel mid hi k
    else if 0 < v then bisectBracket rel lo mid k
    else bisectBracket rel (mid - (hi - lo) / 4) (mid + (hi - lo) / 4) k

def refineWidth (rel : List ℤ) (n : ℕ) (tau eta : ℚ) (lo hi : ℚ) : ℕ → ℚ × ℚ
  | 0 => (lo, hi)
  | k + 1 =>
    if tau * (hi - lo) * powerLipschitzSum n (intervalRadius lo hi) ≤ eta then (lo, hi)
    else
      let (l', h') := bisectBracket rel lo hi 1
      refineWidth rel n tau eta l' h' k

/-- Coefficients of `p(x)/(x - t)` (synthetic division): an approximate right eigenvector
of the companion for the eigenvalue `t`. -/
def rightEigenvector (rel : List ℤ) (t : ℚ) : Fin rel.length → ℚ :=
  let c : Array ℚ := ((rel.map Neg.neg ++ [1]).map fun z => (z : ℚ)).toArray
  let n := rel.length
  let q : Array ℚ := Id.run do
    let mut q : Array ℚ := (Array.range n).map fun _ => 0
    let mut cur : ℚ := 1
    q := q.set! (n - 1) cur
    for step in [0:n - 1] do
      let i := n - 1 - step
      cur := c.getD i 0 + t * cur
      q := q.set! (i - 1) cur
    return q
  fun i => q[i.val]!

/-- Right-hand side of the Lyapunov equation: the identity, corrected by the
reciprocal-pair cokernel `r_t r_{1/t}ᵀ + r_{1/t} r_tᵀ` when `recip`.  The operator
`H ↦ H - AᵀHA` has the evaluation pair as kernel and the right-eigenvector pair as
cokernel, so `Q` must be orthogonal to the latter. -/
def lyapunovRhs (rel : List ℤ) (recip : Bool) (t : ℚ) :
    Matrix (Fin rel.length) (Fin rel.length) ℚ :=
  if recip then
    let a := rightEigenvector rel t
    let b := rightEigenvector rel (1 / t)
    let ab : ℚ := a ⬝ᵥ b
    let s : ℚ := -ab / ((a ⬝ᵥ a) * (b ⬝ᵥ b) + ab ^ 2)
    fun i j => (if i = j then 1 else 0) + s * (a i * b j + b i * a j)
  else 1

/-- The candidate certificate at refinement level `j`.  Mode `recip = false` solves
`H - AᵀHA = I` exactly; mode `true` handles a reciprocal conjugate pair. -/
def generateWith (rel : List ℤ) (recip : Bool) (j : ℕ) : Option (GreedyBoundCertificate rel) := do
  let n := rel.length
  let A := greedyBoundMatrix rel
  let hi0 ← bracketUpper rel
  let lo0 : ℚ := 1 + 1 / 2 ^ (j + 1)
  let (lo1, hi1) := bisectBracket rel lo0 hi0 (j + 8)
  let mid1 := (lo1 + hi1) / 2
  let Hm ← if recip then some (lyapunovLeastSquares n A (matOfFn n (lyapunovRhs rel true mid1)))
    else lyapunovSolution n A
  let H := matrixOfMat n Hm
  let eps : ℚ := if recip then 1 / 8 else 1 / 2
  let defect : Matrix (Fin n) (Fin n) ℚ := H - A.transpose * H * A - eps • 1
  let (L1, d1) ← ldl n (matOfFn n defect)
  let eta : ℚ := 1 / 2 ^ (j + 1)
  let mut tau : ℚ := 1
  let mut found := false
  for _ in [0:j + 1] do
    if !found then
      let M2 : Matrix (Fin n) (Fin n) ℚ := H + tau • powerGram n mid1 - (2 * eta) • 1
      if (ldl n (matOfFn n M2)).isSome then found := true else tau := 2 * tau
  let (lo, hi) := refineWidth rel n tau eta lo1 hi1 400
  let mid := (lo + hi) / 2
  let M3 : Matrix (Fin n) (Fin n) ℚ := H + tau • powerGram n mid - (2 * eta) • 1
  let (L3, d3) ← ldl n (matOfFn n M3)
  pure ⟨⟨H, fun i k => L1.get k i, fun i => d1.getD i 0, eps⟩,
    ⟨lo, hi, tau, eta, fun i k => L3.get k i, fun i => d3.getD i 0⟩⟩

/-- The candidate at index `j`: the exact solve, else the reciprocal-pair mode. -/
def generate (rel : List ℤ) (j : ℕ) : Option (GreedyBoundCertificate rel) :=
  match generateWith rel false j with
  | some C => if C.check then some C else generateWith rel true j
  | none => generateWith rel true j

end Foundations.Substitutions.CertificateGenerator
