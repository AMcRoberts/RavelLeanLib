import Foundations.RootIsolation

/-! Retained executable exact-root diagnostics used to enumerate the shared
research corpus. These Boolean observations do not certify the Law; the
constructor's checked certificate remains the admission evidence. -/
namespace Implementation.Substitutions
open Foundations.RootIsolation

def dtRelBound (rel : List ℤ) : ℕ :=
  1 + rel.foldl (fun bound c => max bound c.natAbs) 0


def dtCharPolyQ (rel : List ℤ) : PolyQ :=
  PolyQ.fromIntegerCoeffs ((rel.map Neg.neg) ++ [1])


def dtPolyQPow (p : PolyQ) : ℕ → PolyQ
  | 0 => PolyQ.fromIntegerCoeffs [1]
  | k + 1 => p.mul (dtPolyQPow p k)

def dtLawCayleyPolynomial (rel : List ℤ) : PolyQ :=
  let p := dtCharPolyQ rel
  let plus := PolyQ.fromIntegerCoeffs [1, 1]
  let minus := PolyQ.fromIntegerCoeffs [1, -1]
  (List.range (rel.length + 1)).foldl (fun acc i =>
    acc.add (((dtPolyQPow plus i).mul (dtPolyQPow minus (rel.length - i))).scale
      (p.coeff i))) PolyQ.zero

/-- Real and imaginary parts `P`, `Q` (as polynomials in `y`) of `q(i*y)` for
a real polynomial `q`. -/
def dtLawImaginaryAxisParts (q : PolyQ) : PolyQ × PolyQ :=
  let c := q.normalize.coeffs
  let signed (k : ℕ) : ℚ := (if (k / 2) % 2 = 0 then 1 else -1) * c.getD k 0
  (⟨(List.range c.length).map fun k => if k % 2 = 0 then signed k else 0⟩,
   ⟨(List.range c.length).map fun k => if k % 2 = 1 then signed k else 0⟩)

/-- The library's generalized Sturm chain `f0, f1, -rem(f0, f1), ...`; it ends
at `gcd(f0, f1)`, and Euclid never needs a nonzero pivot. -/
def dtGenSturmSeq (f0 f1 : PolyQ) : List PolyQ :=
  sturmChainAux (f0.normalize.coeffs.length + f1.normalize.coeffs.length + 2) f0 f1

/-- Cauchy index over the real line of `f1 / f0`, from sign changes of the
generalized Sturm chain at `-oo` and `+oo`. -/
def dtCauchyIndex (f0 f1 : PolyQ) : ℤ :=
  if f0.isZero then 0 else
  let seq := dtGenSturmSeq f0 f1
  let atPlus := seq.map fun f => f.leadingCoeff
  let atMinus := seq.map fun f =>
    if f.degree % 2 = 0 then f.leadingCoeff else -f.leadingCoeff
  (signChanges atMinus : ℤ) - (signChanges atPlus : ℤ)

/-- Real roots of `g` counted with multiplicity: sum over the chain
`g_{j+1} = gcd(g_j, g_j')` of the distinct real roots of the squarefree
quotient `g_j / g_{j+1}`. Roots lie in `(-B, B)` by the Cauchy bound. -/
private def dtRealRootsWithMultiplicity : ℕ → PolyQ → ℕ
  | 0, _ => 0
  | fuel + 1, g =>
      if g.isZero || g.degree == 0 then 0 else
      let bound : ℚ := 1 + (g.normalize.coeffs.map fun c => |c / g.leadingCoeff|).foldl max 0
      let h := ((sturmChain g).getLast?).getD PolyQ.zero
      let squarefree := (g.divMod h).1
      rootCount squarefree (-bound) bound + dtRealRootsWithMultiplicity fuel h

/-- Number of roots on the imaginary axis, with multiplicity: the real roots
(with multiplicity) of `gcd(P, Q)`; a common non-real root of `P` and `Q` is a
root off the axis. When `Q = 0` the gcd is `P` itself. -/
def dtLawAxisRootCount (P Q : PolyQ) : ℕ :=
  let g := if Q.isZero then P else ((dtGenSturmSeq Q P).getLast?).getD PolyQ.zero
  dtRealRootsWithMultiplicity (g.normalize.coeffs.length + 1) g

/-- Net winding of `q(i*y)` over the real line divided by `pi`, which equals
`#(Re s < 0) - #(Re s > 0)` when no root is on the axis (and the correct
signed count otherwise, since common factors cancel). Argument principle:
`-I(Q/P)` counts the passages of `arg(P + iQ)` through `pi/2 (mod pi)`, plus
an end term when `Q/P` diverges at `+-oo` (`deg Q > deg P`, odd difference). -/
def dtLawLeftMinusRight (P Q : PolyQ) : ℤ :=
  if P.isZero || Q.isZero then 0 else
  let endTerm : ℤ :=
    if P.degree < Q.degree && (Q.degree - P.degree) % 2 = 1 then
      (if 0 < P.leadingCoeff * Q.leadingCoeff then 1 else -1)
    else 0
  endTerm - dtCauchyIndex P Q

/-- One uniform exact inertia computation: `(inside, on, outside)` counts of
roots of the relation polynomial relative to the unit circle, with
multiplicity. Cayley transform `z = (s+1)/(s-1)`; roots at `z = 1` are the
degree drop of the transformed polynomial. No zero-pivot case exists. -/
def dtLawUnitDiskInertia (rel : List ℤ) : ℕ × ℕ × ℕ :=
  let n := rel.length
  let q := (dtLawCayleyPolynomial rel).normalize
  let m := q.coeffs.length - 1
  let (P, Q) := dtLawImaginaryAxisParts q
  let diff := dtLawLeftMinusRight P Q
  let d := dtLawAxisRootCount P Q
  let rest : ℤ := (m : ℤ) - d
  (((rest + diff) / 2).toNat, d + (n - m), ((rest - diff) / 2).toNat)


def dtGreedyInDomain (rel : List ℤ) : Bool :=
  let inertia := dtLawUnitDiskInertia rel
  rel.getD 0 0 != 0 && inertia.1 + 1 == rel.length &&
    inertia.2.1 == 0 && inertia.2.2 == 1


end Implementation.Substitutions

