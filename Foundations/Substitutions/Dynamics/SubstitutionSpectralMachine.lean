import Std.Data.HashSet
import Std.Data.HashMap
import Foundations.Substitutions.Dynamics.SymbolicTrapCapacity
import Foundations.Substitutions.Dynamics.BlindOutcomeLedger
import Foundations.Substitutions.Dynamics.BlindNormalizedDescent
import Foundations.Substitutions.Dynamics.PhaseResetCounting
import Foundations.Substitutions.Dynamics.BlindTrapConstructor
import Foundations.Substitutions.Dynamics.BlindFieldTrapConstructor
import Foundations.Substitutions.Dynamics.BlindFiniteTrapConstructor
import Foundations.Substitutions.Dynamics.BlindFiniteCounting
import Foundations.Substitutions.Dynamics.BlindHistoryFamilies
import Foundations.Substitutions.Dynamics.BlindAnchorNormalization

/-!
# Substitution spectral machine

Regenerates each substitution of an ordered list from the enumerator arguments
`(N, maxL) = (2,5), (3,3), (4,2)` (`allWords`, `tuples`, `primitive`, as in
`coincidence-exact-20261009/spectral_types_enum.lean`) and prints a record of its dynamical
spectral machine: incidence matrix, factored characteristic polynomial, Perron data, tile
offsets, Fourier cocycle, torus and dilation, the overlap graph for Pisot cases, and the
spectrum these imply. The order file supplies only which substitutions to take and their
order; the seed-verdict column is never read.

Imports only `Std`. The saved table was produced by an earlier version and
contains incorrect answers. `--check ORDER.tsv TABLE.md` audits all saved
records; `--self-test` checks deliberate corruptions and independent controls.
`--actual IMAGES` constructs overlaps from the complete source language and
actual return translations, using exact rational root intervals. The current
producer corrects realised-overlap and flat-cocycle mistakes and explicitly
retains unresolved spectral obligations. It is not a complete binary verifier.
These are executable calculations, not formal proofs of the spectral criteria.
-/
namespace Foundations.Substitutions.Dynamics.SpectralMachine

abbrev Poly := Array Rat
def trim (p : Poly) : Poly := Id.run do
  let mut p := p
  while p.size > 0 && p.back! == 0 do p := p.pop
  return p
def padd (p q : Poly) : Poly := trim <| (Array.range (max p.size q.size)).map fun i => p.getD i 0 + q.getD i 0
def pscale (c : Rat) (p : Poly) : Poly := trim (p.map (c * ·))
def pmul (p q : Poly) : Poly := Id.run do
  if p.size == 0 || q.size == 0 then return #[]
  let mut r : Array Rat := Array.replicate (p.size + q.size - 1) 0
  for i in [0:p.size] do
    for j in [0:q.size] do
      r := r.set! (i+j) (r[i+j]! + p[i]! * q[j]!)
  return trim r
def pdivmod (p q : Poly) : Poly × Poly := Id.run do
  let q := trim q
  let mut r := trim p
  let mut quo : Array Rat := Array.replicate (if r.size ≥ q.size then r.size - q.size + 1 else 0) 0
  while r.size ≥ q.size && r.size > 0 do
    let k := r.size - q.size
    let c := r.back! / q.back!
    quo := quo.set! k c
    r := trim <| (Array.range r.size).map fun i => if i ≥ k then r[i]! - c * q[i-k]! else r[i]!
  return (trim quo, r)
def pdiv? (p q : Poly) : Option Poly := let (a, r) := pdivmod p q; if r.size == 0 then some a else none
def pstr (p : Poly) : String :=
  if p.size == 0 then "0" else
  let terms := (List.range p.size).reverse.filterMap fun i =>
    let c := p[i]!
    if c == 0 then none else
    let cs := if c.den == 1 then s!"{c.num}" else s!"({c.num}/{c.den})"
    some (if i == 0 then cs else if i == 1 then (if c == 1 then "x" else cs ++ "x") else (if c == 1 then s!"x^{i}" else cs ++ s!"x^{i}"))
  " + ".intercalate terms
abbrev Mat := Array (Array Rat)
def mmul (A B : Mat) : Mat := A.map fun row => (Array.range (B[0]!.size)).map fun j => (Array.range row.size).foldl (fun s k => s + row[k]! * B[k]![j]!) 0
def madd (A B : Mat) : Mat := (Array.range A.size).map fun i => (Array.range A[i]!.size).map fun j => A[i]![j]! + B[i]![j]!
def mid (n : Nat) : Mat := (Array.range n).map fun i => (Array.range n).map fun j => if i == j then 1 else 0
def mscale (c : Rat) (A : Mat) : Mat := A.map (·.map (c * ·))
def mtrace (A : Mat) : Rat := (Array.range A.size).foldl (fun s i => s + A[i]![i]!) 0
def charpoly (M : Mat) : Poly := Id.run do
  let n := M.size
  if n == 0 then return #[1]
  let mut Mk := M
  let mut ck := - mtrace Mk
  let mut cs : Array Rat := #[ck]
  for k in [2:n+1] do
    Mk := mmul M (madd Mk (mscale ck (mid n)))
    ck := (- mtrace Mk) / (k : Rat)
    cs := cs.push ck
  return (cs.reverse.push 1)
def evalMat (p : Poly) (M : Mat) : Mat := Id.run do
  let n := M.size
  let mut R : Mat := mscale 0 (mid n)
  for i in (List.range p.size).reverse do
    R := madd (mmul R M) (mscale p[i]! (mid n))
  return R
def rank (A : Mat) : Nat := Id.run do
  let mut A := A
  let rows := A.size
  let cols := if rows == 0 then 0 else A[0]!.size
  let mut r := 0
  for c in [0:cols] do
    if r < rows then
      let mut piv := none
      for i in [r:rows] do
        if piv.isNone && A[i]![c]! != 0 then piv := some i
      match piv with
      | none => pure ()
      | some pi =>
        let tmp := A[r]!
        A := A.set! r A[pi]!
        A := A.set! pi tmp
        for i in [0:rows] do
          if i != r && A[i]![c]! != 0 then
            let f := A[i]![c]! / A[r]![c]!
            A := A.set! i ((Array.range cols).map fun j => A[i]![j]! - f * A[r]![j]!)
        r := r + 1
  return r
def nullity (A : Mat) : Nat := A.size - rank A
def powM (A : Mat) (k : Nat) : Mat := (List.range k).foldl (fun R _ => mmul R A) (mid A.size)
-- divisors of a natural
def divisors (n : Nat) : List Nat := (List.range (n+1)).filter fun d => d > 0 && n % d == 0
-- strip multiplicity of a factor
def stripFactor (p0 f : Poly) : Poly × Nat := Id.run do
  let mut p := p0
  let mut m := 0
  for _ in [0:8] do
    if p.size > 0 && f.size ≥ 2 then
      match pdiv? p f with
      | some q =>
        p := q
        m := m + 1
      | none => pure ()
  return (p, m)
def cyc : List (String × Poly) :=
  [("Phi1",#[-1,1]),("Phi2",#[1,1]),("Phi3",#[1,1,1]),("Phi4",#[1,0,1]),("Phi5",#[1,1,1,1,1]),("Phi6",#[1,-1,1]),
   ("Phi8",#[1,0,0,0,1]),("Phi10",#[1,-1,1,-1,1]),("Phi12",#[1,0,-1,0,1])]
-- Routh: number of sign changes in first column of q(w); none if degenerate
def bilinear (p : Poly) : Poly := Id.run do
  let n := p.size - 1
  let mut q : Poly := #[]
  for k in [0:p.size] do
    let t := pmul (Array.range k |>.foldl (fun r _ => pmul r #[1,1]) #[1]) ((Array.range (n-k)).foldl (fun r _ => pmul r #[1,-1]) #[1])
    q := padd q (pscale p[k]! t)
  return q
def routhRHP (q : Poly) : Option Nat := Id.run do
  let n := q.size - 1
  let co := (List.range q.size).reverse.map (fun i => q[i]!)   -- high->low
  let mut r1 : List Rat := (co.zipIdx.filter (fun (_,i) => i % 2 == 0)).map (·.1)
  let mut r2 : List Rat := (co.zipIdx.filter (fun (_,i) => i % 2 == 1)).map (·.1)
  let mut firsts : List Rat := [r1.headD 0]
  for _ in [0:n] do
    let a := r2.headD 0
    if a == 0 then return none
    let r1t := r1.tail; let r2t := r2.tail
    let m := max r1t.length r2t.length
    let new := (List.range m).map fun i => (a * r1t.getD i 0 - r1.headD 0 * r2t.getD i 0) / a
    firsts := firsts ++ [a]
    r1 := r2; r2 := new
  -- count sign changes among firsts (length n+1)
  let mut ch := 0
  for i in [0:firsts.length-1] do
    if firsts[i]! * firsts[i+1]! < 0 then ch := ch + 1
  return some ch
def neg1 (p : Poly) : Rat := (Array.range p.size).foldl (fun s i => s + p[i]! * (if i % 2 == 0 then 1 else -1)) 0
-- quadratic split search for a monic integer poly with nonzero constant
def intDivs (c : Rat) : List Int :=
  (divisors c.num.natAbs).flatMap (fun (d : Nat) => [Int.ofNat d, -Int.ofNat d])
def splitQuad (g : Poly) : Option (Poly × Poly) := Id.run do
  let H := g.foldl (fun m c => max m c.num.natAbs) 0
  let B : Int := 2 * (1 + (H:Int))
  for b in intDivs g[0]! do
    for a in List.range (2*B.toNat+1) do
      let a : Int := (a:Int) - B
      let f : Poly := #[(b:Rat), (a:Rat), 1]
      match pdiv? g f with
      | some q => return some (f, q)
      | none => pure ()
  return none
-- cubic split search (degree >= 6): monic integer cubic factor x^3 + a x^2 + b x + c with c | g(0),
-- coefficients bounded by the Cauchy root bound R = 1 + max|g_i|
def splitCubic (g : Poly) : Option (Poly × Poly) := Id.run do
  let H := g.foldl (fun m c => max m c.num.natAbs) 0
  let R : Int := 1 + (H : Int)
  for c in intDivs g[0]! do
    for a in List.range (6*R.toNat+1) do
      let a : Int := (a : Int) - 3*R
      for b in List.range (6*R.toNat*R.toNat+1) do
        let b : Int := (b : Int) - 3*R*R
        let f : Poly := #[(c : Rat), (b : Rat), (a : Rat), 1]
        match pdiv? g f with
        | some q => return some (f, q)
        | none => pure ()
  return none
partial def irredFactors (g : Poly) : List Poly :=
  if g.size ≤ 2 then (if g.size == 2 then [g] else []) else
  if g.size ≤ 4 then [g] else
  match splitQuad g with
  | some (f, q) => irredFactors f ++ irredFactors q
  | none =>
    if g.size ≥ 7 then
      match splitCubic g with
      | some (f, q) => irredFactors f ++ irredFactors q
      | none => [g]
    else [g]
def pderiv (p : Poly) : Poly := trim <| (Array.range (p.size - 1)).map fun i => p[i+1]! * ((i+1 : Nat) : Rat)
def peval (p : Poly) (x : Rat) : Rat := p.foldr (fun c s => s * x + c) 0
def sturmSeq (p : Poly) : List Poly := Id.run do
  let mut seq := [p, pderiv p]
  let mut a := p
  let mut b := pderiv p
  -- Every nonzero Euclidean remainder has smaller degree. Use the input
  -- degree, rather than a fixed truncation, for the complete sequence.
  for _ in [0:p.size] do
    if b.size > 0 then
      let (_, r) := pdivmod a b
      let r := pscale (-1) r
      if r.size > 0 then
        seq := seq ++ [r]
      a := b
      b := r
  return seq
def signChanges (l : List Rat) : Nat := Id.run do
  let l := l.filter (· != 0)
  let mut c := 0
  for i in [0:l.length - 1] do
    if l[i]! * l[i+1]! < 0 then c := c + 1
  return c
def sturmAt (s : List Poly) (x : Rat) : Nat := signChanges (s.map (peval · x))
def sturmInf (s : List Poly) (pos : Bool) : Nat :=
  signChanges (s.map fun q => if q.size == 0 then 0 else (if pos then q.back! else (if (q.size - 1) % 2 == 0 then q.back! else -q.back!)))
def isPalin (f : Poly) : Bool := (Array.range f.size).all fun i => f[i]! == f[f.size - 1 - i]!
def toH (f : Poly) : Poly := Id.run do
  let m := (f.size - 1) / 2
  let mut sk : Array Poly := #[#[2], #[0,1]]
  for k in [2:m+1] do
    sk := sk.push (padd (pmul #[0,1] sk[k-1]!) (pscale (-1) sk[k-2]!))
  let mut h : Poly := #[f[m]!]
  for k in [1:m+1] do
    h := padd h (pscale f[m+k]! sk[k]!)
  return h
def coefAt (p : Poly) (i : Int) : Rat := if i < 0 then 0 else p.getD i.toNat 0
-- Schur-Cohn matrix; (pi, nu, delta) of it = (inside, outside, ...) for a polynomial with no roots on or symmetric about the circle
def schurMat (p : Poly) : Mat :=
  let n := p.size - 1
  (Array.range n).map fun (i0 : Nat) => (Array.range n).map fun (j0 : Nat) =>
    let i : Int := i0 + 1
    let j : Int := j0 + 1
    (List.range (Nat.min i0 j0 + 1)).foldl (fun (s : Rat) (k0 : Nat) =>
      let k : Int := k0 + 1
      s + coefAt p ((n:Int) - i + k) * coefAt p ((n:Int) - j + k) - coefAt p (i - k) * coefAt p (j - k)) 0
def schurIn (p : Poly) : Option Nat :=
  let n := p.size - 1
  if n == 0 then some 0 else
  let cp := charpoly (schurMat p)          -- low -> high, monic
  let z := (List.range cp.size).takeWhile (fun i => cp[i]! == 0) |>.length
  if z > 0 then none else
  let hi := (List.range cp.size).reverse.map (fun i => cp[i]!)
  let altern := (List.range cp.size).reverse.map (fun i => if i % 2 == 0 then cp[i]! else -cp[i]!)
  let pos := signChanges hi
  let neg := signChanges altern
  if pos + neg == n then some pos else none
def classify (f : Poly) : String :=
  if f.size > 2 && f.size % 2 == 1 && isPalin f then
    let h := toH f
    let s := sturmSeq h
    let totalReal := sturmInf s false - sturmInf s true
    let inMid := sturmAt s (-2) - sturmAt s 2
    let complexT := (h.size - 1) - totalReal
    let outsideReal := totalReal - inMid
    s!"self-reciprocal: on-circle={2*inMid} outside={outsideReal + 2*complexT} inside={outsideReal + 2*complexT}"
  else
  if f.size == 2 then
    let r := -f[0]!
    (if r.num.natAbs < r.den then "inside" else if r.num.natAbs == r.den then "ON" else "OUTSIDE")
  else if neg1 f == 0 then "contains -1"
  else match schurIn f with
    | none => "degenerate"
    | some k => s!"outside={f.size-1-k} inside={k}"
def incMat (N : Nat) (imgs : List (List Nat)) : Mat :=
  (Array.range N).map fun a => (Array.range N).map fun b => ((imgs[b]!.filter (· == a)).length : Rat)
def primitive (M : Mat) : Bool := Id.run do
  let n := M.size
  let mut P := M
  for _ in [0:(n-1)*(n-1)+2] do
    if P.all (fun r => r.all (· > 0)) then return true
    P := mmul P M
  return P.all (fun r => r.all (· > 0))
def factorize (M : Mat) : Poly × List (Poly × Nat) := Id.run do
  let cp := charpoly M
  let z := (List.range cp.size).takeWhile (fun i => cp[i]! == 0) |>.length
  let mut g : Poly := cp.extract z cp.size
  let mut facts : List (Poly × Nat) := []
  if z > 0 then facts := facts ++ [(#[0,1], z)]
  for d in intDivs g[0]! do
    let f : Poly := #[(-(d:Rat)), 1]
    let (g', m) := stripFactor g f
    if m > 0 then
      g := g'
      facts := facts ++ [(f, m)]
  for (_, f) in cyc do
    let (g', m) := stripFactor g f
    if m > 0 then
      g := g'
      facts := facts ++ [(f, m)]
  for f in irredFactors g do
    let (g', m) := stripFactor g f
    if m > 0 then
      g := g'
      facts := facts ++ [(f, m)]
  if g.size > 1 then facts := facts ++ [(g, 1)]
  return (cp, facts)
def linClass (f : Poly) : String :=
  let r := -f[0]!
  if r == 0 then "0" else if r.num.natAbs < r.den then "in" else if r.num.natAbs == r.den then (if r > 0 then "+1" else "-1") else s!"out({r.num})"
def sigOf (M : Mat) (facts : List (Poly × Nat)) : String :=
  " * ".intercalate <| facts.map fun (f, m) =>
    let nul := nullity (evalMat f M)
    let nulm := nullity (powM (evalMat f M) m)
    let semis := if nul == nulm then "ss" else "JORDAN"
    let c := if f.size == 2 then linClass f else match cyc.find? (fun x => x.2 == f) with | some (nm, _) => s!"CYCLOTOMIC {nm}" | none => s!"deg{f.size-1}[{classify f}]"
    s!"{c}^{m}:{semis}"
def rrefAug (A : Array (Array Rat)) (cols : Nat) : Array (Array Rat) × List Nat := Id.run do
  let mut A := A
  let rows := A.size
  let mut piv : List Nat := []
  let mut r := 0
  for c in [0:cols] do
    if r < rows then
      let mut p := none
      for i in [r:rows] do
        if p.isNone && A[i]![c]! != 0 then p := some i
      match p with
      | none => pure ()
      | some pi =>
        let tmp := A[r]!
        A := A.set! r A[pi]!
        A := A.set! pi tmp
        let pv := A[r]![c]!
        A := A.set! r (A[r]!.map (· / pv))
        for i in [0:rows] do
          if i != r && A[i]![c]! != 0 then
            let f := A[i]![c]!
            A := A.set! i ((Array.range A[i]!.size).map fun j => A[i]![j]! - f * A[r]![j]!)
        piv := piv ++ [c]
        r := r + 1
  return (A, piv)
-- nullspace of rows R (m x n): {f | R f = 0}
def nullspaceQ (R : List (List Rat)) (n : Nat) : List (List Rat) := Id.run do
  let A := (R.map List.toArray).toArray
  let (B, piv) := rrefAug A n
  let mut out : List (List Rat) := []
  for j in List.range n do
    if !piv.contains j then
      let mut f := List.replicate n (0 : Rat)
      f := f.set j 1
      for (pc, i) in piv.zipIdx do
        f := f.set pc (-(B[i]![j]!))
      out := out ++ [f]
  return out
-- solve A x = b (A: m x n) ; free variables set to 0
def solveLinQ (A : List (List Rat)) (b : List Rat) (n : Nat) : Option (List Rat) := Id.run do
  let aug := ((A.zip b).map fun (row, bi) => (row ++ [bi]).toArray).toArray
  let (B, piv) := rrefAug aug n
  -- consistency: a row of zeros in A part with nonzero rhs
  for i in [0:B.size] do
    if (List.range n).all (fun j => B[i]![j]! == 0) && B[i]![n]! != 0 then return none
  let mut x := List.replicate n (0 : Rat)
  for (pc, i) in piv.zipIdx do
    x := x.set pc (B[i]![n]!)
  return some x
def lcmDen (v : List Rat) : Nat := v.foldl (fun l r => Nat.lcm l r.den) 1
def primitiveInt (v : List Rat) : List Int :=
  let d := lcmDen v
  let w : List Int := v.map fun r => (r * (d : Rat)).num
  let g := w.foldl (fun g x => Nat.gcd g x.natAbs) 0
  if g == 0 then w else w.map fun x => x / (g : Int)

def ratAbs (q : Rat) : Rat := if q < 0 then -q else q
def rpow (r : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => r * rpow r n
def popc (m : Nat) : Nat := (List.range 40).foldl (fun s i => s + ((m >>> i) &&& 1)) 0
def gcdL (l : List Nat) : Nat := l.foldl Nat.gcd 0
def scalePoly (f : Poly) (r : Rat) : Poly := (Array.range f.size).map fun i => f[i]! * rpow r i
def radiusHi (f : Poly) : Rat := Id.run do
  if f.size == 2 then return ratAbs (f[0]! / f[1]!)
  let d := f.size - 1
  let mut lo : Rat := 0
  let mut hi : Rat := 1 + (f.foldl (fun m c => max m (ratAbs (c / f.back!))) 0)
  for _ in [0:45] do
    let mid := (lo + hi) / 2
    match schurIn (scalePoly f mid) with
    | some k => if k == d then hi := mid else lo := mid
    | none => lo := mid
  return hi

-- ================= machine record generator =================
-- formatting helpers
def ratS (q : Rat) : String := if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"
def vecS (v : Array Rat) : String := "(" ++ ",".intercalate (v.toList.map ratS) ++ ")"
def listS (l : List String) : String := "[" ++ ",".intercalate l ++ "]"

-- companion multiplication by beta on coordinate vectors (monic g)
def mulBeta (g : Poly) (v : Array Rat) : Array Rat :=
  let d := g.size - 1
  let lead := g[d]!
  let top := v[d-1]!
  (Array.range d).map fun k => (if k == 0 then (0 : Rat) else v[k-1]!) - top * (g[k]! / lead)

def vadd (u v : Array Rat) : Array Rat := (Array.range u.size).map fun i => u[i]! + v[i]!
def vsub (u v : Array Rat) : Array Rat := (Array.range u.size).map fun i => u[i]! - v[i]!
def vneg (u : Array Rat) : Array Rat := u.map (- ·)
def vzero (d : Nat) : Array Rat := Array.replicate d 0
def vIsZero (u : Array Rat) : Bool := u.all (· == 0)

-- left Perron vector in coordinates (1,beta,..,beta^{d-1}), Lambda_0 = 1
def lambdaVec (g : Poly) (imgsL : List (List Nat)) : Option (Array (Array Rat)) := Id.run do
  let n := imgsL.length
  let d := g.size - 1
  let nv := n * d
  -- unknown index: a*d + r ; equations for b, r: (beta*L_b)_r - sum_i (L_{sigma(b)_i})_r = 0
  let mut rows : List (List Rat) := []
  let mut rhs : List Rat := []
  for b in [0:n] do
    for r in [0:d] do
      let mut row : Array Rat := Array.replicate nv 0
      -- beta * L_b : coordinates via mulBeta on unit vectors
      for k in [0:d] do
        let ek : Array Rat := (Array.range d).map fun i => if i == k then 1 else 0
        let img := mulBeta g ek
        row := row.set! (b*d + k) (row[b*d+k]! + img[r]!)
      for a in imgsL[b]! do
        row := row.set! (a*d + r) (row[a*d+r]! - 1)
      rows := rows ++ [row.toList]
      rhs := rhs ++ [0]
  -- normalisation Lambda_0 = 1
  for r in [0:d] do
    let mut row : Array Rat := Array.replicate nv 0
    row := row.set! r 1
    rows := rows ++ [row.toList]
    rhs := rhs ++ [if r == 0 then 1 else 0]
  match solveLinQ rows rhs nv with
  | none => return none
  | some x =>
    return some ((Array.range n).map fun a => (Array.range d).map fun r => x[a*d + r]!)
-- integer Hermite-style lattice basis of the Z-span of vectors in Q^d
def hnfBasis (vs : Array (Array Rat)) (d : Nat) : Array (Array Rat) := Id.run do
  let D : Nat := vs.foldl (fun l v => v.foldl (fun l q => Nat.lcm l q.den) l) 1
  let mut rows : Array (Array Int) := vs.map fun v => v.map fun q => (q * (D : Rat)).num
  let mut basis : Array (Array Int) := #[]
  for c in [0:d] do
    let mut changed := true
    let mut guard := 0
    while changed && guard < 10000 do
      guard := guard + 1
      changed := false
      let nz := (List.range rows.size).filter fun i => rows[i]![c]! != 0
      if nz.length ≥ 2 then
        let piv := nz.foldl (fun b i => if (rows[i]![c]!).natAbs < (rows[b]![c]!).natAbs then i else b) nz.head!
        for i in nz do
          if i != piv then
            let q := rows[i]![c]! / rows[piv]![c]!
            rows := rows.set! i ((Array.range d).map fun k => rows[i]![k]! - q * rows[piv]![k]!)
            changed := true
    let nz := (List.range rows.size).filter fun i => rows[i]![c]! != 0
    match nz with
    | [i] =>
      basis := basis.push rows[i]!
      rows := rows.set! i (Array.replicate d 0)
    | _ => pure ()
  return basis.map fun v => v.map fun (x : Int) => (Rat.ofInt x) / (D : Rat)

-- exact inverse over Rat
def invQ (A : Array (Array Rat)) : Option (Array (Array Rat)) := Id.run do
  let n := A.size
  let aug : Array (Array Rat) := (Array.range n).map fun i => A[i]! ++ (Array.range n).map fun j => if i == j then 1 else 0
  let (B, piv) := rrefAug aug n
  if piv.length < n then return none
  return some ((Array.range n).map fun i => (Array.range n).map fun j => B[i]![n + j]!)

-- power sums Tr(beta^m) from monic-normalised g
def powerSums (g : Poly) (upto : Nat) : Array Rat := Id.run do
  let d := g.size - 1
  let lead := g[d]!
  let a : Array Rat := g.map (· / lead)   -- a[d] = 1
  let mut p : Array Rat := #[(d : Rat)]
  for k in [1:upto+1] do
    let mut s : Rat := 0
    for i in [1:min k d + 1] do
      -- coefficient of x^{d-i} times p_{k-i}
      s := s + a[d-i]! * p[k-i]!
    if k ≤ d then s := s + (k : Rat) * a[d-k]!
    -- for k<=d the Newton term k*a_{d-k} replaces a_{d-k}*p_0 (p_0 = d) -> adjust
    if k ≤ d then s := s - a[d-k]! * (d : Rat)
    p := p.push (- s)
  return p

def transpose (A : Array (Array Rat)) : Array (Array Rat) :=
  if A.size == 0 then #[] else (Array.range A[0]!.size).map fun j => (Array.range A.size).map fun i => A[i]![j]!
def matmulA (A B : Array (Array Rat)) : Array (Array Rat) :=
  (Array.range A.size).map fun i => (Array.range B[0]!.size).map fun j =>
    (Array.range B.size).foldl (fun s k => s + A[i]![k]! * B[k]![j]!) 0
def dualInfo (g : Poly) (basis : Array (Array Rat)) : String :=
  let d := g.size - 1
  let ps := powerSums g (2*d)
  let G : Array (Array Rat) := (Array.range d).map fun k => (Array.range d).map fun l =>
    (Array.range d).foldl (fun s u => s + (Array.range d).foldl (fun s2 v => s2 + basis[k]![u]! * basis[l]![v]! * ps[u+v]!) 0) 0
  match invQ G with
  | none => "dual lattice not computed"
  | some Gi =>
    let Dm := matmulA Gi basis
    "dual lattice basis (coefficients of 1,beta,..): " ++ listS (Dm.toList.map vecS)

def factN (n : Nat) : Nat := (List.range n).foldl (fun p i => p * (i + 1)) 1

def detQ (A : Array (Array Rat)) : Rat := Id.run do
  let n := A.size
  let mut M := A
  let mut det : Rat := 1
  for c in [0:n] do
    let mut p := c
    while p < n && M[p]![c]! == 0 do p := p + 1
    if p == n then return 0
    if p != c then
      let tmp := M[c]!
      M := M.set! c M[p]!
      M := M.set! p tmp
      det := -det
    det := det * M[c]![c]!
    for i in [c+1:n] do
      let f := M[i]![c]! / M[c]![c]!
      M := M.set! i ((Array.range n).map fun j => M[i]![j]! - f * M[c]![j]!)
  return det

def sigmaS (imgsL : List (List Nat)) : String :=
  ", ".intercalate (imgsL.zipIdx.map fun (w, a) => s!"{a}->" ++ "".intercalate (w.map toString))

def matRowsS (M : Mat) : String :=
  "rows" ++ ",".intercalate (M.toList.map fun r => "(" ++ ",".intercalate (r.toList.map ratS) ++ ")")
def factorsS (facts : List (Poly × Nat)) : String :=
  " * ".intercalate (facts.map fun (f, m) => "(" ++ pstr f ++ ")" ++ (if m > 1 then s!"^{m}" else "") ++ s!"[{classify f}]")
def detM (M : Mat) : Rat := Id.run do
  let n := M.size
  let cp := charpoly M
  return if n % 2 == 0 then cp[0]! else - cp[0]!

def stepMask (imgs : Array (Array Nat)) (m j : Nat) : Nat := Id.run do
  let mut r := 0
  for a in [0:imgs.size] do
    if (m >>> a) &&& 1 == 1 then r := r ||| (1 <<< (imgs[a]![j]!))
  return r

def chainBFS (imgs : Array (Array Nat)) : Option (List Nat × Nat) := Id.run do
  let n := imgs.size
  let l := imgs[0]!.size
  let full := (1 <<< n) - 1
  let mut parent : Std.HashMap Nat (Nat × Nat) := {}
  let mut queue : Array Nat := #[full]
  let mut head := 0
  parent := parent.insert full (full, 0)
  while head < queue.size do
    let m := queue[head]!
    head := head + 1
    if popc m == 1 then
      let mut path : List Nat := []
      let mut cur := m
      let mut guard := 0
      while cur != full && guard < 100000 do
        guard := guard + 1
        let (p, dg) := parent[cur]!
        path := dg :: path
        cur := p
      let letter := (List.range n).find? (fun a => (m >>> a) &&& 1 == 1)
      return some (path, letter.getD 0)
    for j in [0:l] do
      let m2 := stepMask imgs m j
      if !parent.contains m2 then
        parent := parent.insert m2 (m, j)
        queue := queue.push m2
  return none

-- cocycle matrix text for a constant-length substitution
def cocycleConst (imgs : Array (Array Nat)) : String :=
  let n := imgs.size
  let ent (a b : Nat) : String :=
    let js := (List.range imgs[b]!.size).filter fun j => imgs[b]![j]! == a
    if js.isEmpty then "0" else "+".intercalate (js.map fun j => if j == 0 then "1" else s!"e({j})")
  "B(theta)=rows" ++ ",".intercalate ((List.range n).map fun a => "(" ++ ",".intercalate ((List.range n).map fun b => ent a b) ++ ")")

/-! Independent answer checks. These are exact finite checks, not a claim
that a finite collection of tests decides every dynamical spectrum. PASS is
local to its named obligation; UNCHECKED is retained whenever no decisive
check of a reported spectral or flow claim is available. -/

abbrev IMat := Array (Array Int)

def letterMaps (n : Nat) : List (Array Nat) :=
  (List.range n).foldl (fun ls _ =>
    ls.flatMap fun p => (List.range n).map fun a => p.push a) [#[]]

-- Exactly the maps p of {0..n-1} with p (p a) = a and p a ≠ a (fixed-point-free involutions), in the same
-- lexicographic order as `letterMaps`; these are the only maps `flatBlock?` accepts, and there are (n-1)!! of them
-- instead of n^n.
partial def freeInvolutionsAux (n : Nat) (p : Array (Option Nat)) : List (Array Nat) :=
  match (List.range n).find? (fun a => p[a]!.isNone) with
  | none => [p.map (·.getD 0)]
  | some a =>
    (List.range n).flatMap fun b =>
      if b > a && p[b]!.isNone then freeInvolutionsAux n ((p.set! a (some b)).set! b (some a)) else []

-- All permutations of {0..n-1} as arrays, in the lexicographic order `letterMaps` lists them (n! of them, not n^n).
partial def permutationsAux (n : Nat) (p : Array Nat) : List (Array Nat) :=
  if p.size == n then [p] else
    (List.range n).flatMap fun b => if p.contains b then [] else permutationsAux n (p.push b)

def permutationsLex (n : Nat) : List (Array Nat) := permutationsAux n #[]

def freeInvolutions (n : Nat) : List (Array Nat) :=
  freeInvolutionsAux n (Array.replicate n none)

structure FlatBlockWitness where
  involution : Array Nat
  representatives : Array Nat
  digits : Array IMat
  deriving Inhabited, Repr

def flatBlock? (imgs : Array (Array Nat)) (flip : Array Nat) : Option FlatBlockWitness := Id.run do
  let n := imgs.size
  if n == 0 || flip.size != n then return none
  let l := imgs[0]!.size
  if l < 2 || !(imgs.all fun w => w.size == l && w.all (· < n)) then return none
  for a in [0:n] do
    if flip[a]! ≥ n || flip[a]! == a then return none
    if flip[flip[a]!]! != a then return none
    for j in [0:l] do
      if imgs[flip[a]!]![j]! != flip[imgs[a]![j]!]! then return none
  let reps := (Array.range n).filter fun a => a < flip[a]!
  let m := reps.size
  let ds : Array IMat := (Array.range l).map fun j =>
    (Array.range m).map fun p => (Array.range m).map fun c =>
      let a := imgs[reps[c]!]![j]!
      if a == reps[p]! then 1 else if a == flip[reps[p]!]! then -1 else 0
  -- Coefficients of A(z)A(z)^*: zero off the constant coefficient,
  -- and L I at the constant coefficient. All arithmetic is in Int.
  for k in [0:l] do
    for a in [0:m] do
      for b in [0:m] do
        let coefficient : Int := (List.range (l-k)).foldl (fun s j =>
          s + (List.range m).foldl (fun t c => t + ds[j+k]![a]![c]! * ds[j]![b]![c]!) 0) 0
        if coefficient != (if k == 0 && a == b then (l : Int) else 0) then return none
  return some ⟨flip, reps, ds⟩

def findFlatBlock? (imgs : Array (Array Nat)) : Option FlatBlockWitness :=
  (freeInvolutions imgs.size).findSome? (flatBlock? imgs)

def flatBlockText (w : FlatBlockWitness) : String :=
  s!"commuting involution={w.involution.toList}; representatives={w.representatives.toList}; " ++
  s!"signed digit matrices={w.digits.toList.map (fun m => m.toList.map Array.toList)}; " ++
  "integer coefficient check A(z)A(z)^*=L I: PASS; a nonzero absolutely continuous component is present"

def involutionQuotient (imgs : Array (Array Nat)) (w : FlatBlockWitness) : Array (Array Nat) :=
  w.representatives.map fun a => imgs[a]!.map fun b =>
    ((List.range w.representatives.size).find? fun i =>
      b == w.representatives[i]! || b == w.involution[w.representatives[i]!]!).getD 0

-- Exact modulus-sqrt(L) test for the irreducible integer factors occurring
-- here. For an irreducible cubic, a complex pair with product L would leave
-- the third root rational; a real sqrt(L) root has degree at most two.
def sqrtLengthEigenvalue? (facts : List (Poly × Nat)) (l : Nat) : Option Bool := Id.run do
  let mut undecided := false
  for (f,_) in facts do
    if (intDivs f[0]!).any (fun r => (r : Rat)*(r : Rat) == (l : Rat) && peval f (r : Rat) == 0) then
      return some true
    if f.back! != 1 || !(f.all fun c => c.den == 1) then
      undecided := true
    else if f.size == 2 then
      if f[0]! * f[0]! == (l : Rat) then return some true
    else if f.size == 3 then
      if (f[1]! == 0 && f[0]! == -(l : Rat)) ||
          (f[0]! == (l : Rat) && f[1]! * f[1]! < (4*l : Nat)) then return some true
    else if f.size == 4 then
      if f[0]! == 0 || (intDivs f[0]!).any (fun r => peval f (r : Rat) == 0) then
        undecided := true
    else if f.size > 4 then undecided := true
  return if undecided then none else some false

structure AnswerCheck where
  name : String
  status : String
  detail : String
  deriving Inhabited, Repr

def check (name : String) (ok : Bool) (detail : String := "") : AnswerCheck :=
  ⟨name, if ok then "PASS" else "FAIL", detail⟩

def unchecked (name detail : String) : AnswerCheck := ⟨name, "UNCHECKED", detail⟩

-- All legal adjacent pairs: internal pairs followed by closure under image
-- boundaries. This is a finite fixed point, with no word-length cutoff.
def legalPairs (imgs : Array (Array Nat)) : Array (Nat × Nat) := Id.run do
  let mut pairs : Array (Nat × Nat) := #[]
  for w in imgs do
    for i in [0:w.size-1] do
      let e := (w[i]!, w[i+1]!)
      if !pairs.contains e then pairs := pairs.push e
  let mut head := 0
  while head < pairs.size do
    let (a,b) := pairs[head]!
    head := head+1
    let e := (imgs[a]!.back!, imgs[b]![0]!)
    if !pairs.contains e then pairs := pairs.push e
  return pairs

def minimalColumnImage (imgs : Array (Array Nat)) : Nat := Id.run do
  let full := (1 <<< imgs.size)-1
  let mut queue := #[full]
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert full
  let mut head := 0
  let mut smallest := full
  while head < queue.size do
    let mask := queue[head]!
    head := head+1
    if popc mask < popc smallest then smallest := mask
    for j in [0:imgs[0]!.size] do
      let next := stepMask imgs mask j
      if !seen.contains next then
        seen := seen.insert next
        queue := queue.push next
  return smallest

def columnNumber (imgs : Array (Array Nat)) : Nat := popc (minimalColumnImage imgs)

def constantHeight (imgs : Array (Array Nat)) : Nat := Id.run do
  let edges := legalPairs imgs
  let mut distances : Array (Option Int) := Array.replicate imgs.size none
  distances := distances.set! 0 (some 0)
  let mut queue := #[0]
  let mut head := 0
  while head < queue.size do
    let a := queue[head]!
    head := head+1
    for (u,b) in edges do
      if u == a && distances[b]!.isNone then
        distances := distances.set! b (some (distances[a]!.getD 0 + 1))
        queue := queue.push b
  let mut h := edges.foldl (fun h (a,b) =>
    Nat.gcd h ((distances[a]!.getD 0 + 1 - distances[b]!.getD 0).natAbs)) 0
  let l := imgs[0]!.size
  while h > 0 && Nat.gcd h l > 1 do h := h / Nat.gcd h l
  return h

def constantBadPairs (imgs : Array (Array Nat)) : Array Nat × Bool := Id.run do
  let n := imgs.size
  let adj := (Array.range (n*n)).map fun p =>
    (Array.range imgs[0]!.size).map fun j => imgs[p/n]![j]!*n + imgs[p%n]![j]!
  let mut good := (Array.range (n*n)).map fun p => p/n == p%n
  let mut changed := true
  while changed do
    changed := false
    for p in [0:n*n] do
      if !good[p]! && adj[p]!.any (fun q => good[q]!) then
        good := good.set! p true
        changed := true
  let bad := (Array.range (n*n)).filter fun p => !good[p]!
  return (bad, bad.all fun p => adj[p]!.all fun q => bad.contains q)

structure ColumnFibre where
  degree : Nat
  groupOrder : Nat
  root : Array Nat
  states : Array (Array Nat)
  deriving Inhabited

-- Minimal columns are actual images of the entire alphabet under digit
-- words. Every later digit is injective on them, so ordered tuples give a
-- finite permutation groupoid. Exhaust it, including all return loops.
def columnFibre? (imgs : Array (Array Nat)) : Option ColumnFibre := Id.run do
  let n := imgs.size
  if n == 0 then return none
  let l := imgs[0]!.size
  if l < 2 || !(imgs.all fun w => w.size == l && w.all (· < n)) then return none
  if !primitive (incMat n (imgs.toList.map Array.toList)) then return none
  let h := constantHeight imgs
  let mask := minimalColumnImage imgs
  let c := popc mask
  if h == 0 || c % h != 0 then return none
  let mut phases : Array (Option Nat) := Array.replicate n none
  phases := phases.set! 0 (some 0)
  let mut queue := #[0]
  let mut head := 0
  let pairs := legalPairs imgs
  while head < queue.size do
    let a := queue[head]!
    head := head+1
    for (u,b) in pairs do
      if u == a && phases[b]!.isNone then
        phases := phases.set! b (some ((phases[a]!.getD 0+1)%h))
        queue := queue.push b
  if phases.any Option.isNone || !(pairs.all fun (a,b) =>
      phases[b]!.getD 0 == (phases[a]!.getD 0+1)%h) then return none
  let phaseOffset := phases[imgs[0]![0]!]!.getD 0
  if !((Array.range n).all fun a => (Array.range l).all fun j =>
      phases[imgs[a]![j]!]!.getD 0 == (phaseOffset+l*phases[a]!.getD 0+j)%h) then return none
  let root := (Array.range n).filter fun a =>
    mask &&& (1 <<< a) != 0 && phases[a]!.getD 0 == 0
  if root.size != c/h || root.isEmpty then return none
  let mut states := #[root]
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert (reprStr root.toList)
  head := 0
  while head < states.size do
    let tuple := states[head]!
    head := head+1
    for j in [0:l] do
      let next := tuple.map fun a => imgs[a]![j]!
      if next.toList.eraseDups.length != root.size then return none
      let key := reprStr next.toList
      if !seen.contains key then
        seen := seen.insert key
        states := states.push next
  let loops := states.filter fun t => t.all root.contains
  return some ⟨c/h, loops.size, root, states⟩

def fibreText (f : ColumnFibre) : String :=
  s!"Fibre over the Kronecker factor: {f.degree} sheets; holonomy group of order {f.groupOrder}. Minimal-column phase-zero root={f.root.toList}; complete ordered-column groupoid states={f.states.size}; no tuple or search cutoff"

def naturalAfter? (s marker : String) : Option Nat := do
  let tail ← (s.splitOn marker)[1]?
  (((tail.splitOn " ")[0]!).splitOn ".")[0]!.toNat?

def fibreChecks (record : String) (f : ColumnFibre) : Array AnswerCheck :=
  #[check "fibre degree" (naturalAfter? record "Fibre over the Kronecker factor: " == some f.degree)
      (fibreText f),
    check "holonomy order" (naturalAfter? record "holonomy group of order " == some f.groupOrder)
      "complete permutation-groupoid return loops, without a tuple-size bound"]

-- Search the finite sequence of sets of column permutations of powers.
-- A repeated set closes the search; there is no guessed power bound.
def commutingPowerSingularity? (imgs : Array (Array Nat)) : Option String := Id.run do
  let n := imgs.size
  if n < 2 then return none
  let l := imgs[0]!.size
  if l < 2 || !(imgs.all fun w => w.size == l && w.all (· < n)) then return none
  if !primitive (incMat n (imgs.toList.map Array.toList)) ||
      columnNumber imgs == constantHeight imgs then return none
  let base := ((Array.range l).map fun j => (Array.range n).map fun a => imgs[a]![j]!).toList.eraseDups
  if !(base.all fun p => p.toList.eraseDups.length == n) then return none
  let permutations := permutationsLex n
  let compose (f g : Array Nat) := (Array.range n).map fun a => f[g[a]!]!
  let mut current := permutations.filter base.contains
  let mut seen : Std.HashSet String := {}
  let mut power := 1
  while true do
    let key := reprStr (current.map Array.toList)
    if seen.contains key then return none
    seen := seen.insert key
    if current.all (fun f => current.all fun g => compose f g == compose g f) then
      return some s!"source is primitive and bijective, column number={columnNumber imgs} > height={constantHeight imgs}; power={power} has exactly the column permutations {reprStr (current.map Array.toList)}, all pairwise commuting; Bartlett Theorem 3.19 (https://arxiv.org/abs/1410.8106) excludes Lebesgue spectrum for that same substitution system; the nonzero continuous part is singular"
    let products := current.flatMap fun f => base.map (compose f)
    current := permutations.filter products.contains
    power := power+1
  return none

def psdQ (m : Mat) : Bool :=
  (List.range m.size).all (fun i => (List.range m.size).all fun j => m[i]![j]! == m[j]![i]!) &&
  (List.range (1 <<< m.size)).all fun mask =>
    let indices := ((List.range m.size).filter fun i => mask &&& (1 <<< i) != 0).toArray
    detQ (indices.map fun i => indices.map fun j => m[i]![j]!) ≥ 0

-- Check the periods of every terminal communicating class of a finite
-- directed graph. All states and edges are supplied, with no depth cutoff.
def terminalPeriodsOne (adj : Array (Array Nat)) : Bool := Id.run do
  let n := adj.size
  let mut reach := (Array.range n).map fun i => (Array.range n).map fun j => i == j || adj[i]!.contains j
  for k in [0:n] do
    for i in [0:n] do
      for j in [0:n] do
        if reach[i]![k]! && reach[k]![j]! then reach := reach.set! i (reach[i]!.set! j true)
  for root in [0:n] do
    let cls := (Array.range n).filter fun j => reach[root]![j]! && reach[j]![root]!
    if cls[0]! == root && cls.all (fun j => adj[j]!.all (fun k => cls.contains k)) then
      let mut ds : Array (Option Int) := Array.replicate n none
      ds := ds.set! root (some 0)
      let mut queue := #[root]
      let mut head := 0
      while head < queue.size do
        let i := queue[head]!
        head := head+1
        for j in adj[i]! do
          if ds[j]!.isNone then
            ds := ds.set! j (some (ds[i]!.getD 0 + 1))
            queue := queue.push j
      let period := cls.foldl (fun g i => adj[i]!.foldl (fun g j =>
        Nat.gcd g ((ds[i]!.getD 0 + 1 - ds[j]!.getD 0).natAbs)) g) 0
      if period != 1 then return false
  return true

-- Bartlett's spectral-hull calculation, with an explicitly checked
-- two-ray cone. J represents delta_0. The other normalized positive ray V
-- satisfies V f=0; a nonzero nonconstant Fourier coefficient excludes Haar.
-- This is a sufficient exact certificate, not an assumption that every
-- spectral hull has two rays. Source: arXiv:1410.8106, §§3.3--4.
def twoRaySingularity? (imgs : Array (Array Nat)) : Option String := Id.run do
  let n := imgs.size
  if n < 2 then return none
  let l := imgs[0]!.size
  if l < 2 || !(imgs.all fun w => w.size == l && w.all (· < n)) then return none
  if constantHeight imgs != 1 || columnNumber imgs == 1 then return none
  let m := n*n
  let adj := (Array.range m).map fun p => (Array.range l).map fun j => imgs[p/n]![j]!*n + imgs[p%n]![j]!
  if !terminalPeriodsOne adj then return none
  let equations := (Array.range m).map fun p => (Array.range m).map fun q =>
    ((adj[p]!.filter (· == q)).size : Rat) - (if p == q then (l : Rat) else 0)
  let kernel := nullspaceQ (equations.toList.map Array.toList) m
  if kernel.length != 2 then return none
  let some v := kernel.find? (fun v => v.any (· != v[0]!)) | return none
  if !((List.range n).all fun a => v[a*n+a]! == v[0]!) then return none
  let w : Mat := (Array.range n).map fun a => (Array.range n).map fun b => v[a*n+b]! - v[0]!
  let M := incMat n (imgs.toList.map Array.toList)
  if !primitive M then return none
  let freqRows := ((Array.range n).map fun a => (Array.range n).map fun b =>
    M[a]![b]! - if a == b then (l : Rat) else 0).toList.map Array.toList
  let some fs := solveLinQ (freqRows ++ [List.replicate n 1])
    (List.replicate n 0 ++ [1]) n | return none
  if !(fs.all (· > 0)) then return none
  let u := w.map fun row => (List.range n).foldl (fun s b => s + row[b]!*fs[b]!) 0
  let c := u[0]!
  if c == 0 || !(u.all (· == c)) then return none
  let V := w.map (fun row => row.map fun x => 1-x/c)
  if !psdQ V then return none
  let q0 := (Array.range m).map fun p => if p/n == p%n then fs[p/n]! else 0
  let rhs := (Array.range m).map fun p => (List.range n).foldl (fun (s : Rat) a =>
    s + fs[a]! * (((List.range (l-1)).filter fun j =>
      imgs[a]![j]! == p/n && imgs[a]![j+1]! == p%n).length : Rat)) 0
  let cross := (Array.range m).map fun p => (Array.range m).map fun q =>
    (if p == q then (l : Rat) else 0) -
      if imgs[q/n]!.back! == p/n && imgs[q%n]![0]! == p%n then 1 else 0
  let some first := solveLinQ (cross.toList.map Array.toList) rhs.toList m | return none
  let mut correlations : Array (Array Rat) := #[q0, first.toArray]
  for k in [2:17] do
    let mut q := Array.replicate m (0 : Rat)
    for p in [0:m] do
      for j in [0:l] do
        let parent := k/l + (j+k%l)/l
        let target := imgs[p/n]![j]!*n + imgs[p%n]![(j+k%l)%l]!
        q := q.set! target (q[target]! + correlations[parent]![p]! / (l : Rat))
    correlations := correlations.push q
  for k in [1:correlations.size] do
    let coefficient := (List.range m).foldl (fun s p => s + V[p/n]![p%n]!*correlations[k]![p]!) 0
    if coefficient != 0 then
      return some (s!"full coincidence eigenspace dimension=2; all terminal periods=1; normalized spectral-hull rays J and V={matRowsS V}; V is PSD by every principal minor; V*f=0; exact non-Haar Fourier witness lag={k}, coefficient={ratS coefficient}; Bartlett Theorem 3.15: the nontrivial component is singular continuous")
  return none

-- In the quotient by actual same-letter returns, every occurrence of a
-- letter has the same position. Each legal edge therefore imposes
-- p_b=p_a+Lambda_a. Conversely these edge relations telescope along every
-- actual return word. A spanning-tree potential gives the whole module.
def exactReturnGenerators (imgs : Array (Array Nat)) (Lam : Array (Array Rat))
    (d : Nat) : Array (Array Rat) := Id.run do
  let edges := legalPairs imgs
  let mut potentials : Array (Option (Array Rat)) := Array.replicate imgs.size none
  potentials := potentials.set! 0 (some (vzero d))
  let mut queue := #[0]
  let mut head := 0
  while head < queue.size do
    let a := queue[head]!
    head := head+1
    for (u,b) in edges do
      if u == a && potentials[b]!.isNone then
        potentials := potentials.set! b (some (vadd potentials[a]!.get! Lam[a]!))
        queue := queue.push b
  return edges.map fun (a,b) =>
    vsub (vadd (potentials[a]!.getD (vzero d)) Lam[a]!)
      (potentials[b]!.getD (vzero d))

def latticeContains (basis : Array (Array Rat)) (v : Array Rat) : Bool := Id.run do
  let mut r := v
  for b in basis do
    match (List.range b.size).find? (fun i => b[i]! != 0) with
    | none => pure ()
    | some i =>
      let q := r[i]! / b[i]!
      if q.den != 1 then return false
      r := vsub r (b.map (q * ·))
  return vIsZero r

def parseRat? (s : String) : Option Rat := do
  let p := s.trimAscii.toString.splitOn "/"
  let a ← p[0]!.toInt?
  let b ← if p.length == 1 then some 1 else p[1]!.toNat?
  if b == 0 then none else some ((a : Rat) / (b : Rat))

def printedReturnBasis? (record : String) : Option (Array (Array Rat)) := do
  let tail ← (record.splitOn "return lattice basis [")[1]?
  let s := (tail.splitOn "]")[0]!
  let vs ← (s.splitOn "),(").mapM fun v =>
    ((v.replace "(" "" |>.replace ")" "").splitOn ",").mapM parseRat?
  return vs.toArray.map List.toArray

def polyInterval (p : Poly) (lo hi : Rat) : Rat × Rat :=
  (List.range p.size).foldl (fun (l,u) i =>
    let a := p[i]! * lo^i
    let b := p[i]! * hi^i
    (l + min a b, u + max a b)) (0,0)

def decimal? (s : String) : Option Rat := do
  let parts := s.trimAscii.toString.splitOn "."
  let digits ← (s.trimAscii.toString.replace "." "").toInt?
  return (digits : Rat) / ((10^(parts[1]?.getD "").length : Nat) : Rat)

def refineBracket (g : Poly) (a b : Rat) : Rat × Rat := Id.run do
  let mut lo := a
  let mut hi := b
  for _ in [0:18] do
    let m := (lo+hi)/2
    if peval g lo * peval g m ≤ 0 then hi := m else lo := m
  return (lo, hi)

def fieldSign (g v : Poly) (a b : Rat) : Int := Id.run do
  if vIsZero v then return 0
  let mut lo := a
  let mut hi := b
  while true do
    let (l,u) := polyInterval v lo hi
    if l > 0 then return 1
    if u < 0 then return -1
    let bounds := refineBracket g lo hi
    lo := bounds.1
    hi := bounds.2
  return 0

-- ===== exact real numbers: rational intervals, Sturm-style bisection, exact decimals =====
-- exact decimal expansion of a rational, rounded half away from zero at `digits` places
def ratDec (q : Rat) (digits : Nat := 5) : String :=
  let neg := q < 0
  let a : Rat := if neg then -q else q
  let scale : Nat := 10 ^ digits
  let n : Nat := ((a * (scale : Rat)) + (1 : Rat)/2).floor.toNat
  let ip := n / scale
  let fp := toString (n % scale)
  let fp := "".pushn '0' (digits - fp.length) ++ fp
  (if neg && n != 0 then "-" else "") ++ (if digits == 0 then s!"{ip}" else s!"{ip}.{fp}")

-- bracket (lo, hi) of the Perron root of g, refined by bisection until it is narrower than `width`
def perronBracket (g : Poly) (width : Rat := (1 : Rat)/10^14) : Option (Rat × Rat) :=
  let h := radiusHi g
  let a := h - (1 : Rat)/1000000
  let b := h + (1 : Rat)/1000000
  if a ≤ 1 || peval g a * peval g b > 0 then none else Id.run do
    let mut lo := a
    let mut hi := b
    let mut guard := 0
    while hi - lo > width && guard < 200 do
      let (l, u) := refineBracket g lo hi
      lo := l
      hi := u
      guard := guard + 1
    return some (lo, hi)

-- the value of a Q(beta) element (coordinates in 1,beta,..) at the root bracketed by (lo, hi), as a decimal
def realDec (_g : Poly) (lo hi : Rat) (v : Array Rat) (digits : Nat := 5) : String :=
  let (l, u) := polyInterval v lo hi
  ratDec ((l + u) / 2) digits

def fieldMul (g a b : Poly) : Poly :=
  let remainder := (pdivmod (pmul a b) g).2
  (Array.range (g.size-1)).map fun i => remainder.getD i 0

def fieldInv? (g a : Poly) : Option Poly :=
  let d := g.size-1
  let columns := (Array.range d).map fun i =>
    fieldMul g a ((Array.range d).map fun j => if i == j then 1 else 0)
  let rows := (List.range d).map fun i => (List.range d).map fun j => columns[j]![i]!
  (solveLinQ rows ((List.range d).map fun i => if i == 0 then 1 else 0) d).map List.toArray

def exactFrequencies? (g : Poly) (M : Mat) : Option (Array Poly) := do
  let n := M.size
  let transposedWords := (List.range n).map fun b => (List.range n).flatMap fun a =>
    List.replicate M[b]![a]!.num.toNat a
  let v ← lambdaVec g transposedWords
  let sum := v.foldl vadd (vzero (g.size-1))
  let inverse ← fieldInv? g sum
  let f := v.map (fieldMul g inverse)
  let one := (Array.range (g.size-1)).map fun i => if i == 0 then (1 : Rat) else 0
  if f.foldl vadd (vzero (g.size-1)) != one then none else
  if !((Array.range n).all fun a =>
      (Array.range n).foldl (fun s b => vadd s (f[b]!.map (M[a]![b]! * ·)))
        (vzero (g.size-1)) == mulBeta g f[a]!) then none
  else some f

def roundedFieldCorrect (g value : Poly) (lo hi printed : Rat) : Bool :=
  let constant (q : Rat) := (Array.range (g.size-1)).map fun i => if i == 0 then q else 0
  let eps : Rat := (1 : Rat)/200000
  fieldSign g (vsub value (constant (printed-eps))) lo hi ≥ 0 &&
    fieldSign g (vsub (constant (printed+eps)) value) lo hi > 0

def checkRenderedGeometry (imgs : Array (Array Nat)) (g : Poly) (Lam : Array (Array Rat))
    (M : Mat) (lo hi : Rat) (record : String) : Array AnswerCheck := Id.run do
  let mut offsetsOK := true
  let mut endsOK := true
  for b in [0:imgs.size] do
    match (record.splitOn s!"sigma{b}=")[1]? with
    | none => offsetsOK := false; endsOK := false
    | some tail =>
      let chunks := tail.splitOn " ends "
      let positions := chunks[0]!.splitOn ")(" 
      if positions.length != imgs[b]!.size then offsetsOK := false
      let mut offset := vzero Lam[0]!.size
      for j in [0:imgs[b]!.size] do
        let printed := ((positions[j]?.getD "").replace "(" "" |>.replace ")" "").splitOn "@"
        match printed[0]!.toNat?, printed[1]?.bind decimal? with
        | some a, some pos =>
          if a != imgs[b]![j]! || !roundedFieldCorrect g offset lo hi pos then offsetsOK := false
        | _, _ => offsetsOK := false
        offset := vadd offset Lam[imgs[b]![j]!]!
      match chunks[1]? with
      | none => endsOK := false
      | some tail =>
        match decimal? (tail.splitOn "=")[0]! with
        | none => endsOK := false
        | some pos => if !roundedFieldCorrect g offset lo hi pos then endsOK := false
  let mut result := #[check "rendered child offsets" offsetsOK,
    check "rendered supertile endpoints" endsOK]
  let renderedLengths := do
    let tail ← (record.splitOn ") = (")[1]?
    ((tail.splitOn ")")[0]!.splitOn ",").mapM decimal?
  result := result.push (check "rendered real eigenlengths"
    (match renderedLengths with
     | some xs => xs.length == imgs.size && (List.range imgs.size).all fun a =>
         (xs[a]?.map fun x => roundedFieldCorrect g Lam[a]! lo hi x).getD false
     | none => false))
  let frequencies := do
    let tail ← (record.splitOn "; f=(")[1]?
    ((tail.splitOn ")")[0]!.splitOn ",").mapM decimal?
  match frequencies, exactFrequencies? g M with
  | some fs, some exact =>
    let freqOK := fs.length == imgs.size && (List.range imgs.size).all fun a =>
      (fs[a]?.map fun f => roundedFieldCorrect g exact[a]! lo hi f).getD false
    result := result.push (check "rendered invariant frequencies" freqOK)
    let meanValue := (List.range imgs.size).foldl (fun s a =>
      vadd s (fieldMul g exact[a]! Lam[a]!)) (vzero (g.size-1))
    let mean := do
      let tail ← (record.splitOn "mean tile length ")[1]?
      decimal? (tail.splitOn ";")[0]!
    result := result.push (check "rendered mean tile length"
      (match mean with
       | some x => roundedFieldCorrect g meanValue lo hi x
       | none => false))
  | _, _ =>
    result := result.push (check "rendered invariant frequencies" false)
    result := result.push (check "rendered mean tile length" false)
  return result

-- Exact language closure. A factor of length at most K in an image has a
-- minimal nonempty preimage of length at most K (nonerasing images).
def legalFactors (imgs : List (List Nat)) (k : Nat) : Array (List Nat) := Id.run do
  let mut queue := (List.range imgs.length).toArray.map (fun a => [a])
  let mut seen : Std.HashSet (List Nat) := queue.foldl (fun s w => s.insert w) {}
  let mut head := 0
  while head < queue.size do
    let image := (queue[head]!.flatMap fun a => imgs[a]!).toArray
    head := head+1
    for i in [0:image.size] do
      for len in [1:min k (image.size-i)+1] do
        let w := (image.extract i (i+len)).toList
        if !seen.contains w then
          seen := seen.insert w
          queue := queue.push w
  return queue

structure ActualOverlapResult where
  translations : Array (Array Rat)
  languageLength : Nat
  languageFactors : Nat
  nodes : Array (Nat × Nat × Array Rat)
  edges : Array (Array Nat)
  reachesCoincidence : Array Bool
  complete : Bool
  deriving Inhabited

-- Begin with actual return translations and all legal local patches meeting
-- those translations. Forward closure then contains actual overlaps only.
-- No arbitrary lattice point is asserted to be realised. For Pisot input
-- contraction in every other embedding makes this forward closure finite.
def actualOverlaps (imgsL : List (List Nat)) (g : Poly) (Lam : Array (Array Rat))
    (lo hi : Rat) : ActualOverlapResult := Id.run do
  let imgs := imgsL.toArray.map List.toArray
  let d := g.size-1
  let n := imgs.size
  let legal := legalPairs imgs
  let completeRet := exactReturnGenerators imgs Lam d
  let mut sample := #[0]
  let mut pairCoverage := false
  while !pairCoverage && sample.size ≤ 1000000 do
    sample := (sample.toList.flatMap fun a => imgsL[a]!).toArray
    pairCoverage := legal.all fun e => (List.range (sample.size-1)).any fun i =>
      (sample[i]!, sample[i+1]!) == e
  if !pairCoverage then return ⟨#[], 0, 0, #[], #[], #[], false⟩
  let mut last : Array (Option (Array Rat)) := Array.replicate n none
  let mut pos := vzero d
  let mut translations : Array (Array Rat) := #[]
  let mut basis : Array (Array Rat) := #[]
  for a in sample do
    match last[a]! with
    | none => pure ()
    | some p =>
      let v := vsub pos p
      if !latticeContains basis v then
        translations := translations.push v
        basis := hnfBasis translations d
    last := last.set! a (some pos)
    pos := vadd pos Lam[a]!
  -- Both ordered same-letter return witnesses exist in the SAME patch.
  -- This records source data; it does not append unlicensed mirrored states.
  translations := translations ++ translations.map vneg
  -- The complete edge relations must be in the span of these actual
  -- returns; pair coverage supplies every relation, rather than a cutoff.
  if !(completeRet.all (latticeContains basis)) then
    return ⟨translations, 0, 0, #[], #[], #[], false⟩
  let minLen := Lam.foldl (fun s v => min s (polyInterval v lo hi).1) (polyInterval Lam[0]! lo hi).1
  let maxLen := Lam.foldl (fun s v => max s (polyInterval v lo hi).2) 0
  let maxReturn := translations.foldl (fun s v => max s (polyInterval v lo hi).2) 0
  let bound := (maxReturn+2*maxLen)/minLen
  let k := bound.num.toNat / bound.den + 3
  let language := (legalFactors imgsL k).filter (fun w => w.length == k)
  if language.size > 200000 then return ⟨translations, 0, 0, #[], #[], #[], false⟩
  let valid (a b : Nat) (t : Poly) : Bool :=
    fieldSign g (vsub Lam[a]! t) lo hi > 0 &&
    fieldSign g (vadd Lam[b]! t) lo hi > 0
  let key (a b : Nat) (t : Poly) := s!"{a},{b},{vecS t}"
  let mut ids : Std.HashMap String Nat := {}
  let mut nodes : Array (Nat × Nat × Poly) := #[]
  for v in translations do
    for word in language do
      let positions := word.foldl (fun (ps : Array Poly) letter =>
        ps.push (vadd ps.back! Lam[letter]!)) #[vzero d]
      for i in [0:word.length] do
        for j in [0:word.length] do
          let a := word[i]!
          let b := word[j]!
          let t := vsub (vsub positions[j]! positions[i]!) v
          if valid a b t && !ids.contains (key a b t) then
            ids := ids.insert (key a b t) nodes.size
            nodes := nodes.push (a,b,t)
  let offsets : Array (Array Poly) := imgs.map fun w => Id.run do
    let mut p := vzero d
    let mut os := #[]
    for a in w do
      os := os.push p
      p := vadd p Lam[a]!
    return os
  let mut edges : Array (Array Nat) := #[]
  let mut head := 0
  while head < nodes.size && nodes.size ≤ 400000 do
    let (a,b,t) := nodes[head]!
    head := head+1
    let mut es := #[]
    for i in [0:imgs[a]!.size] do
      for j in [0:imgs[b]!.size] do
        let u := vadd (mulBeta g t) (vsub offsets[b]![j]! offsets[a]![i]!)
        let ai := imgs[a]![i]!
        let bj := imgs[b]![j]!
        if valid ai bj u then
          let target := match ids[key ai bj u]? with
            | some z => z
            | none => nodes.size
          if target == nodes.size then
            ids := ids.insert (key ai bj u) target
            nodes := nodes.push (ai,bj,u)
          if !es.contains target then es := es.push target
    edges := edges.push es
  if head < nodes.size then return ⟨translations, 0, 0, #[], #[], #[], false⟩
  let mut good := nodes.map fun (a,b,t) => a == b && vIsZero t
  let mut changed := true
  while changed do
    changed := false
    for i in [0:nodes.size] do
      if !good[i]! && edges[i]!.any (fun j => good[j]!) then
        good := good.set! i true
        changed := true
  return ⟨translations, k, language.size, nodes, edges, good,
    !language.isEmpty && !nodes.isEmpty && edges.size == nodes.size⟩

def exactPisot? (g : Poly) : Option Bool :=
  if g.size == 2 then some (-g[0]! > 1) else
  if g.size > 3 && isPalin g then some false else
  match schurIn g with
  | some inside => some (inside == g.size-2)
  | none =>
    if g.size == 3 then
      let hi := radiusHi g
      if hi-(1 : Rat)/1000000 > ratAbs g[0]! then some true
      else if hi < ratAbs g[0]! then some false else none
    else none

def perronData? (imgs : List (List Nat)) : Option (Poly × Array (Array Rat) × Rat × Rat) := do
  let (_, facts) := factorize (incMat imgs.length imgs)
  let (f,_) ← facts.foldl (fun best (f,_) =>
    let radius := radiusHi f
    match best with
    | none => some (f,radius)
    | some (_,r) => if radius > r then some (f,radius) else best) none
  let g := f.map (· / f.back!)
  let Lam ← lambdaVec g imgs
  let h := radiusHi g
  let a := h-(1 : Rat)/1000000
  let b := h+(1 : Rat)/1000000
  if a ≤ 1 || peval g a * peval g b > 0 then none else
  let (lo,hi) := refineBracket g a b
  if !(Lam.all fun v => (polyInterval v lo hi).1 > 0) then none
  else some (g,Lam,lo,hi)

structure UniformRefinement where
  images : List (List Nat)
  pieces : Array Nat
  scale : Nat
  cutMap : Array (Option Nat)
  characteristicIdentity : Bool
  deriving Inhabited

-- Subdivide rational Perron lengths into equal units. The induced map on
-- internal cuts is a partial function, so its eigenvalues are zero or roots
-- of unity. Check the full characteristic identity from the source words.
def uniformRefinement? (imgs : List (List Nat)) (Lam : Array (Array Rat))
    (l : Nat) : Option UniformRefinement := Id.run do
  let n := imgs.length
  if n == 0 || l < 2 || Lam.size != n || !(Lam.all fun v => v.size == 1 && v[0]! > 0) then return none
  let scale := Lam.foldl (fun d v => Nat.lcm d v[0]!.den) 1
  let q := Lam.map fun v => ((v[0]! * (scale : Rat)).num.toNat)
  if !((Array.range n).all fun a => q[a]! > 0 &&
      (q[a]! : Rat)/(scale : Rat) == Lam[a]![0]!) then return none
  let mut starts := #[]
  let mut cutStarts := #[]
  let mut total := 0
  let mut cutTotal := 0
  for a in [0:n] do
    starts := starts.push total
    cutStarts := cutStarts.push cutTotal
    total := total+q[a]!
    cutTotal := cutTotal+q[a]!-1
  let mut refined : List (List Nat) := []
  let mut cuts : Array (Option Nat) := #[]
  for a in [0:n] do
    let expanded := (imgs[a]!.flatMap fun b => (List.range q[b]!).map fun i => starts[b]!+i).toArray
    if expanded.size != l*q[a]! then return none
    for i in [0:q[a]!] do
      refined := refined ++ [(expanded.extract (l*i) (l*(i+1))).toList]
    for i in [1:q[a]!] do
      let position := l*i
      let mut p := 0
      let mut target := none
      let mut found := false
      for b in imgs[a]! do
        if p == position then found := true
        if p < position && position < p+q[b]! then
          target := some (cutStarts[b]!+position-p-1)
          found := true
        p := p+q[b]!
      if !found then return none
      cuts := cuts.push target
  if cuts.size != cutTotal || !(cuts.all fun t => t.all (· < cutTotal)) then return none
  let M := incMat n imgs
  let U := incMat total refined
  let E : Mat := (Array.range total).map fun i => (Array.range n).map fun a =>
    if starts[a]! ≤ i && i < starts[a]!+q[a]! then 1 else 0
  if mmul U E != mmul E M || !primitive U then return none
  let T : Mat := (Array.range cutTotal).map fun i => (Array.range cutTotal).map fun j =>
    if cuts[j]! == some i then 1 else 0
  let exact := charpoly U == pmul (charpoly M) (charpoly T)
  if !exact then return none
  return some ⟨refined, q, scale, cuts, exact⟩

def uniformRefinementText (u : UniformRefinement) : String :=
  let a := u.images.toArray.map List.toArray
  s!"unit subdivision: source tile a has pieces q={u.pieces.toList}; unit length=1/{u.scale}; refined substitution={u.images}; internal-cut partial function={u.cutMap.toList}; exact incidence intertwining and charpoly(U)=charpoly(M)*charpoly(cut map): PASS; extra eigenvalues are zero or roots of unity; refined height={constantHeight a}, column number={columnNumber a}"

abbrev IVec := Array Int
def ikey (v : IVec) : String := reprStr v.toList
def iadd (a b : IVec) : IVec := (Array.range a.size).map fun i => a[i]!+b[i]!
def isub (a b : IVec) : IVec := (Array.range a.size).map fun i => a[i]!-b[i]!
def idot (a b : IVec) : Int := (List.range a.size).foldl (fun s i => s+a[i]!*b[i]!) 0

-- Monic integer polynomials of the degrees present in the exhaustive table.
-- A quartic without a linear factor is reducible only through a monic
-- integer quadratic. Cauchy's root bound bounds that factor's linear term.
def irreducibleSmall (g : Poly) : Bool := Id.run do
  let d := g.size-1
  if d == 0 || d > 4 || g.back! != 1 || g[0]! == 0 || !(g.all fun c => c.den == 1) then return false
  if d == 1 then return true
  if (intDivs g[0]!).any (fun r => peval g (r : Rat) == 0) then return false
  if d < 4 then return true
  let bound := 2*(1+g.foldl (fun b c => max b c.num.natAbs) 0)
  for q in intDivs g[0]! do
    for j in [0:2*bound+1] do
      let p := (j : Int)-(bound : Int)
      if (pdiv? g #[(q : Rat),(p : Rat),1]).isSome then return false
  return true

-- Exponents of each entry of the actual level-k Fourier matrix, in the
-- integral lattice (1/D) Z[beta]. No rounded physical positions are used.
def wordFourierSupports (imgs : List (List Nat)) (Lam : Array (Array Rat))
    (power : Nat) : Array (Array IVec) × Array IVec := Id.run do
  let n := imgs.length
  let d := Lam[0]!.size
  let den := Lam.foldl (fun a v => v.foldl (fun a q => Nat.lcm a q.den) a) 1
  let tiles := Lam.map fun v => v.map fun q => (q*(den : Rat)).num
  let mut entries : Array (Array IVec) := Array.replicate (n*n) #[]
  for b in [0:n] do
    let word := (List.range power).foldl (fun w _ => w.flatMap (fun a => imgs[a]!)) [b]
    let mut p : IVec := Array.replicate d 0
    for a in word do
      let index := a*n+b
      entries := entries.set! index (entries[index]!.push p)
      p := iadd p tiles[a]!
  return (entries,tiles)

structure SpectralGapWitness where
  power : Nat
  support : Array IVec
  coefficients : Array Rat
  separatingDirection : IVec
  energy : Rat
  contextLength : Nat := 0
  deriving Inhabited

structure WordContextModel where
  words : Array (Array Nat)
  images : Array (Array Nat)
  roots : Array Nat
  deriving Inhabited

-- Higher-block substitution from actual right contexts of every seed.
-- Only starts inside the image of the first letter are needed. Its nth
-- iterate counts all K-blocks starting in sigma^n(seed), including the
-- explicitly bounded final K-1 boundary positions.
def wordContextModel? (imgs : List (List Nat)) (k : Nat) : Option WordContextModel := Id.run do
  let n := imgs.length
  if n == 0 || k == 0 || !(imgs.all fun w => !w.isEmpty && w.all (· < n)) ||
      !primitive (incMat n imgs) || !(imgs.any fun w => w.length > 1) then return none
  let mut sample := [0]
  let mut contexts : Array (Option (Array Nat)) := Array.replicate n none
  while contexts.any Option.isNone do
    let a := sample.toArray
    if a.size ≥ k then
      for i in [0:a.size-k+1] do
        if contexts[a[i]!]!.isNone then contexts := contexts.set! a[i]! (some (a.extract i (i+k)))
    if contexts.any Option.isNone then sample := sample.flatMap fun a => imgs[a]!
  let mut words : Array (Array Nat) := #[]
  let mut ids : Std.HashMap String Nat := {}
  let mut roots := #[]
  for w in contexts do
    let w := w.get!
    let key := reprStr w.toList
    let index := ids.getD key words.size
    if index == words.size then
      ids := ids.insert key index
      words := words.push w
    roots := roots.push index
  let mut head := 0
  let mut images : Array (Array Nat) := #[]
  while head < words.size do
    let w := words[head]!
    head := head+1
    let expanded := (w.toList.flatMap fun a => imgs[a]!).toArray
    let starts := imgs[w[0]!]!.length
    if expanded.size < starts+k-1 then return none
    let mut image := #[]
    for j in [0:starts] do
      let target := expanded.extract j (j+k)
      let key := reprStr target.toList
      let index := ids.getD key words.size
      if index == words.size then
        ids := ids.insert key index
        words := words.push target
      image := image.push index
    images := images.push image
  return some ⟨words,images,roots⟩

def contextCounts (m : WordContextModel) (power : Nat) : Array Nat := Id.run do
  let mut counts := Array.replicate m.words.size 0
  for i in m.roots do counts := counts.set! i (counts[i]!+1)
  for _ in [0:power] do
    let mut next := Array.replicate m.words.size 0
    for i in [0:counts.size] do
      if counts[i]! > 0 then
        for j in m.images[i]! do next := next.set! j (next[j]!+counts[i]!)
    counts := next
  return counts

def requiredContext? (Lam : Array (Array Rat)) (lo hi : Rat) (s : Array IVec) : Option Nat := do
  let den := Lam.foldl (fun a v => v.foldl (fun a q => Nat.lcm a q.den) a) 1
  let minLen := Lam.foldl (fun a v => min a (polyInterval v lo hi).1) (polyInterval Lam[0]! lo hi).1
  if minLen ≤ 0 then none else
  let lower := s.foldl (fun a v => min a (polyInterval (v.map Rat.ofInt) lo hi).1) 0
  let upper := s.foldl (fun a v => max a (polyInterval (v.map Rat.ofInt) lo hi).2) 0
  let bound := (upper-lower)/(den : Rat)/minLen
  some (bound.num.toNat/bound.den+1)

-- Exact boundary upper bound for int ||B_power Q||_F^2. A positive-distance
-- same-colour pair has its second tile among the first K letters. Counting
-- K-block starts adds at most K-1 pairs per root and frequency. Only negative
-- Q-autocorrelation coefficients require an upper-bound correction.
def contextEnergyBound? (imgs : List (List Nat)) (g : Poly) (Lam : Array (Array Rat))
    (lo hi : Rat) (power k : Nat) (s : Array IVec) (q : Array Rat) : Option Rat := Id.run do
  let some required := requiredContext? Lam lo hi s | return none
  if k < required then return none
  let some model := wordContextModel? imgs k | return none
  let counts := contextCounts model power
  let (_,tiles) := wordFourierSupports imgs Lam 0
  let mut weights : Std.HashMap String Rat := {}
  for i in [0:s.size] do
    for j in [i+1:s.size] do
      if q[i]! != 0 && q[j]! != 0 then
        let v := isub s[j]! s[i]!
        let sign := fieldSign g (v.map Rat.ofInt) lo hi
        if sign == 0 then return none
        let v := if sign > 0 then v else v.map (- ·)
        let key := ikey v
        weights := weights.insert key (weights.getD key 0+2*q[i]!*q[j]!)
  let diagonal := q.foldl (fun a c => a+c*c) 0
  let mut energy : Rat := 0
  for i in [0:model.words.size] do
    let w := model.words[i]!
    let mut p : IVec := Array.replicate (g.size-1) 0
    let mut observable := diagonal
    for j in [0:k] do
      if j > 0 && w[j]! == w[0]! then observable := observable+weights.getD (ikey p) 0
      p := iadd p tiles[w[j]!]!
    energy := energy+(counts[i]! : Rat)*observable
  let negative := weights.toList.foldl (fun a (_,c) => a + if c < 0 then -c else 0) 0
  return some (energy+(imgs.length*(k-1) : Nat)*negative)

-- Independent Parseval replay: multiply every source Fourier entry by Q
-- and sum the squared rational coefficients, rather than trusting a Gram
-- solver's proposed energy.
def filteredEnergy (entries : Array (Array IVec)) (s : Array IVec) (q : Array Rat) : Rat := Id.run do
  let mut energy : Rat := 0
  for entry in entries do
    let mut polynomial : Std.HashMap String Rat := {}
    for p in entry do
      for i in [0:s.size] do
        let key := ikey (iadd p s[i]!)
        polynomial := polynomial.insert key (polynomial.getD key 0 + q[i]!)
    for (_,coefficient) in polynomial.toList do energy := energy+coefficient*coefficient
  return energy

def verifySpectralGap (imgs : List (List Nat)) (g : Poly) (Lam : Array (Array Rat))
    (lo hi : Rat) (w : SpectralGapWitness) : Bool := Id.run do
  let n := imgs.length
  let d := g.size-1
  if n == 0 || w.power == 0 || !irreducibleSmall g || lo ≤ 1 || peval g lo*peval g hi > 0 then return false
  if !(imgs.all fun word => !word.isEmpty && word.all (· < n)) || !primitive (incMat n imgs) then return false
  if lambdaVec g imgs != some Lam || !(Lam.all fun v => (polyInterval v lo hi).1 > 0) then return false
  if w.support.isEmpty || w.coefficients.size != w.support.size || w.coefficients[0]! != 1 then return false
  if w.separatingDirection.size != d || !(w.support.all fun v => v.size == d) ||
      !(w.support[0]!.all (· == 0)) || w.support.toList.eraseDups.length != w.support.size then return false
  if !((List.range w.support.size).drop 1 |>.all fun i => idot w.separatingDirection w.support[i]! > 0) then return false
  if w.energy ≤ 0 then return false
  if w.contextLength == 0 then
    let (entries,_) := wordFourierSupports imgs Lam w.power
    if filteredEnergy entries w.support w.coefficients != w.energy then return false
  else
    match contextEnergyBound? imgs g Lam lo hi w.power w.contextLength w.support w.coefficients with
    | none => return false
    | some bound => if bound > w.energy then return false
  let one := (Array.range d).map fun i => if i == 0 then (1 : Rat) else 0
  let betaPower := (List.range w.power).foldl (fun v _ => mulBeta g v) one
  return fieldSign g (vsub betaPower (one.map (w.energy * ·))) lo hi > 0

-- Q(0)=1 and a positive integer separating direction imply m(Q)>=0 by
-- one-variable Jensen along that circle. Consequently
-- int log ||B_k|| <= (1/2) log int ||B_k Q||_F^2.
-- The certificate checks this last energy < beta^k exactly. Equidistribution
-- of almost every physical PF line follows from lacunary Weyl sums; the
-- resulting strict cocycle bound excludes AC for that particular roof:
-- Bufetov--Solomyak, arXiv:2003.11287, equation (2.10) and its discussion.
def searchSpectralGap (imgs : List (List Nat)) (g : Poly) (Lam : Array (Array Rat))
    (lo hi : Rat) (maxPower : Nat := 4) (maxSupport : Nat := 16) :
    Option SpectralGapWitness × Array (Nat × Nat × Rat) := Id.run do
  let d := g.size-1
  let mut trials : Array (Nat × Nat × Rat) := #[]
  if !irreducibleSmall g then return (none,trials)
  for power in [1:maxPower+1] do
    let (entries,_) := wordFourierSupports imgs Lam power
    let mut covariance : Std.HashMap String Nat := {}
    let mut positiveReturns : Std.HashMap String IVec := {}
    for entry in entries do
      for i in [0:entry.size] do
        for j in [0:entry.size] do
          let v := isub entry[i]! entry[j]!
          let key := ikey v
          covariance := covariance.insert key (covariance.getD key 0+1)
          if i > j then positiveReturns := positiveReturns.insert key v
    let vectors := positiveReturns.toList.map (·.2)
    let ordered := vectors.mergeSort (fun a b =>
      let ca := covariance.getD (ikey a) 0
      let cb := covariance.getD (ikey b) 0
      if ca == cb then a.foldl (fun s x => s+x.natAbs) 0 ≤ b.foldl (fun s x => s+x.natAbs) 0
      else ca > cb)
    let support := (Array.replicate d 0) :: ordered.take maxSupport |>.toArray
    let size := support.size-1
    if size == 0 then continue
    let gram := (List.range size).map fun i => (List.range size).map fun j =>
      (covariance.getD (ikey (isub support[i+1]! support[j+1]!)) 0 : Rat)
    let rhs := (List.range size).map fun i =>
      -(covariance.getD (ikey support[i+1]!) 0 : Rat)
    let some solution := solveLinQ gram rhs size | continue
    let coefficients := #[1] ++ solution.toArray
    let mut energy : Rat := 0
    for i in [0:support.size] do
      for j in [0:support.size] do
        energy := energy+coefficients[i]!*coefficients[j]! *
          (covariance.getD (ikey (isub support[i]! support[j]!)) 0 : Rat)
    trials := trials.push (power,size,energy)
    let one := (Array.range d).map fun i => if i == 0 then (1 : Rat) else 0
    let betaPower := (List.range power).foldl (fun v _ => mulBeta g v) one
    if energy ≤ 0 || fieldSign g (vsub betaPower (one.map (energy * ·))) lo hi ≤ 0 then continue
    let mut a := lo
    let mut b := hi
    let mut separating : IVec := #[]
    while true do
      let r := (a+b)/2
      let powers : Array Rat := (Array.range d).map fun i => r^i
      let den := powers.foldl (fun s q => Nat.lcm s q.den) 1
      separating := powers.map fun q => (q*(den : Rat)).num
      if ordered.take maxSupport |>.all (fun v => idot separating v > 0) then break
      let bounds := refineBracket g a b
      a := bounds.1
      b := bounds.2
    let witness : SpectralGapWitness := ⟨power,support,coefficients,separating,energy,0⟩
    if verifySpectralGap imgs g Lam lo hi witness then return (some witness,trials)
  return (none,trials)

def findSpectralGap? (imgs : List (List Nat)) (g : Poly) (Lam : Array (Array Rat))
    (lo hi : Rat) (maxPower : Nat := 4) (maxSupport : Nat := 16) : Option SpectralGapWitness :=
  (searchSpectralGap imgs g Lam lo hi maxPower maxSupport).1

def thousandText (n : Nat) : String :=
  let f := toString (n%1000)
  s!"{n/1000}." ++ "".pushn '0' (3-f.length) ++ f

def gapTrialText (lo hi : Rat) (trial : Nat × Nat × Rat) : String :=
  let (power,size,energy) := trial
  let lower := energy/(hi^power)
  let upper := energy/(lo^power)
  let a := lower.num.toNat*1000/lower.den
  let b := (upper.num.toNat*1000+upper.den-1)/upper.den
  s!"k={power}, support={size}, E/beta^k in [{thousandText a},{thousandText b}]"

def spectralGapText (w : SpectralGapWitness) : String :=
  s!"exact spectral-gap certificate: power={w.power}; Q support={w.support.toList.map Array.toList}; Q coefficients={w.coefficients.toList}; positive separating direction={w.separatingDirection.toList}; {if w.contextLength == 0 then "Parseval energy" else s!"word-context energy upper bound (K={w.contextLength})"} int ||B_power Q||_F^2<={ratS w.energy} < beta^{w.power}; independent source replay PASS; no absolutely continuous component"

-- Dyadic coordinate descent avoids a dense rational solve with a guessed
-- fixed support. Its residual adds new source-correlation frequencies as
-- needed. All updates and the final independent replay are exact integers.
def greedySpectralGap (imgs : List (List Nat)) (g : Poly) (Lam : Array (Array Rat))
    (lo hi : Rat) (power updates : Nat) : Option SpectralGapWitness × (Nat × Nat × Rat) := Id.run do
  let d := g.size-1
  let (entries,_) := wordFourierSupports imgs Lam power
  let zero : IVec := Array.replicate d 0
  let zeroKey := ikey zero
  let mut cov : Std.HashMap String (IVec × Int) := {}
  for entry in entries do
    for p in entry do
      for q in entry do
        let v := isub p q
        let key := ikey v
        cov := cov.insert key (v, (cov.getD key (v,0)).2+1)
  let polys := cov.toList.map (·.2)
  let p0 := (cov.getD zeroKey (zero,0)).2
  if p0 ≤ 0 || !irreducibleSmall g then return (none,(power,0,0))
  let r := (lo+hi)/2
  let powers : Array Rat := (Array.range d).map fun i => r^i
  let denominator := powers.foldl (fun s q => Nat.lcm s q.den) 1
  let direction := powers.map fun q => (q*(denominator : Rat)).num
  let scale : Int := 16777216
  let mut coefficients : Std.HashMap String (IVec × Int) :=
    ({} : Std.HashMap String (IVec × Int)).insert zeroKey (zero,scale)
  let mut residual : Std.HashMap String (IVec × Int) := {}
  for (v,c) in polys do
    if idot direction v > 0 then residual := residual.insert (ikey v) (v,scale*c)
  let mut energy := p0*scale*scale
  let lowerPower := lo^power
  for _ in [0:updates] do
    let mut best : Option (IVec × Int) := none
    for (_, (v,c)) in residual.toList do
      if c != 0 then
        match best with
        | none => best := some (v,c)
        | some (_,old) => if c.natAbs > old.natAbs then best := some (v,c)
    let some (v,gradient) := best | break
    let amount := (gradient.natAbs+p0.toNat/2)/p0.toNat
    if amount == 0 then break
    let delta : Int := if gradient > 0 then -(amount : Int) else (amount : Int)
    energy := energy+2*delta*gradient+delta*delta*p0
    let key := ikey v
    let coefficient := (coefficients.getD key (v,0)).2+delta
    coefficients := if coefficient == 0 then coefficients.erase key
      else coefficients.insert key (v,coefficient)
    for (u,c) in polys do
      let target := iadd u v
      let targetKey := ikey target
      if residual.contains targetKey then
        let value := (residual.getD targetKey (target,0)).2+delta*c
        residual := residual.insert targetKey (target,value)
    if energy > 0 && energy*(lowerPower.den : Int) < lowerPower.num*scale*scale then
      let tail := (coefficients.toList.filter fun (key,_) => key != zeroKey).map (·.2)
      let support := #[zero] ++ (tail.map (·.1)).toArray
      let qs := #[1] ++ (tail.map fun (_,c) => (c : Rat)/(scale : Rat)).toArray
      let e : Rat := (energy : Rat)/((scale*scale : Int) : Rat)
      let witness : SpectralGapWitness := ⟨power,support,qs,direction,e,0⟩
      if verifySpectralGap imgs g Lam lo hi witness then return (some witness,(power,support.size-1,e))
  return (none,(power,coefficients.size-1,(energy : Rat)/((scale*scale : Int) : Rat)))

-- Long powers are counted through a fixed finite context substitution, not
-- expanded into exponentially long words. The diagonal shift bounds every
-- possible boundary error of the selected Gram matrix. Exact dyadic descent
-- proposes Q; the separate context-observable replay verifies its upper bound.
def roundIntegerRatio (a : Int) (b : Nat) : Int :=
  let n := (a.natAbs+b/2)/b
  if a < 0 then -(n : Int) else (n : Int)

def predictionWarmStart? (gram : Array (Array Int)) (scale : Int) : Option (Array Int) := do
  let size := gram.size
  let p0 := gram[0]![0]!.toNat
  if size < 2 || p0 == 0 then none else
  let h := (Array.range size).map fun i => (Array.range size).map fun j =>
    roundIntegerRatio (gram[i]![j]!*16777216) p0 + if i == j then (size : Int) else 0
  let rows := (List.range (size-1)).map fun i => (List.range (size-1)).map fun j =>
    ((h[i+1]![j+1]! : Int) : Rat)
  let rhs := (List.range (size-1)).map fun i => -((h[i+1]![0]! : Int) : Rat)
  let q ← solveLinQ rows rhs (size-1)
  return #[scale] ++ (q.map fun c => roundIntegerRatio (c.num*scale) c.den).toArray

def contextSpectralGap (imgs : List (List Nat)) (g : Poly) (Lam : Array (Array Rat))
    (lo hi : Rat) (seedLength maxFeatures power updates : Nat) :
    Option SpectralGapWitness × (Nat × Nat × Rat) := Id.run do
  let d := g.size-1
  if !irreducibleSmall g || !primitive (incMat imgs.length imgs) then return (none,(power,0,0))
  let mut words := imgs
  let mut seedPower := 1
  while words.all (fun w => w.length < seedLength) do
    words := words.map fun w => w.flatMap fun a => imgs[a]!
    seedPower := seedPower+1
  let (entries,tiles) := wordFourierSupports imgs Lam seedPower
  let mut returns : Std.HashMap String (IVec × Nat) := {}
  for entry in entries do
    for i in [0:entry.size] do
      for j in [0:i] do
        let v := isub entry[i]! entry[j]!
        let key := ikey v
        returns := returns.insert key (v,(returns.getD key (v,0)).2+1)
  let selected := (returns.toList.map (·.2)).mergeSort (fun (_,a) (_,b) => a ≥ b)
    |>.take maxFeatures |>.map (·.1)
  if selected.isEmpty then return (none,(power,0,0))
  let ordered := selected.mergeSort fun a b => fieldSign g ((isub b a).map Rat.ofInt) lo hi ≥ 0
  let zero : IVec := Array.replicate d 0
  let support := (zero :: ordered).toArray
  let size := support.size
  let some k := requiredContext? Lam lo hi support | return (none,(power,0,0))
  let some model := wordContextModel? imgs k | return (none,(power,0,0))
  let counts := contextCounts model power
  let keys := (Array.range size).map fun i => (Array.range size).map fun j =>
    if i < j then ikey (isub support[j]! support[i]!) else ikey (isub support[i]! support[j]!)
  let needed : Std.HashSet String := keys.foldl (fun s row => row.foldl (fun s key => s.insert key) s) {}
  let mut covariance : Std.HashMap String Nat := {}
  for i in [0:model.words.size] do
    let w := model.words[i]!
    let mut p : IVec := zero
    for j in [0:k] do
      if j > 0 && w[j]! == w[0]! then
        let key := ikey p
        if needed.contains key then covariance := covariance.insert key (covariance.getD key 0+counts[i]!)
      p := iadd p tiles[w[j]!]!
  let total := counts.foldl (· + ·) 0
  let shift := imgs.length*(k-1)*(size-1)
  let gram : Array (Array Int) := (Array.range size).map fun i => (Array.range size).map fun j =>
    if i == j then (total+shift : Nat) else covariance.getD keys[i]![j]! 0
  let r := (lo+hi)/2
  let powers : Array Rat := (Array.range d).map fun i => r^i
  let den := powers.foldl (fun s q => Nat.lcm s q.den) 1
  let direction := powers.map fun q => (q*(den : Rat)).num
  if !(ordered.all fun v => idot direction v > 0) then return (none,(power,0,0))
  let scale : Int := 16777216
  let mut qs : Array Int := (Array.range size).map fun i => if i == 0 then scale else 0
  let mut residual := gram.map fun row => row[0]!*scale
  let p0 := gram[0]![0]!
  let mut energy := p0*scale*scale
  match predictionWarmStart? gram scale with
  | none => pure ()
  | some warm =>
    let r := gram.map fun row => (List.range size).foldl (fun s j => s+row[j]!*warm[j]!) 0
    let e := (List.range size).foldl (fun s i => s+warm[i]!*r[i]!) 0
    if e < energy then
      qs := warm
      residual := r
      energy := e
  let lowerPower := lo^power
  let threshold := lowerPower.num*scale*scale/(lowerPower.den : Int)
  let candidate (qs : Array Int) (energy : Int) : Option SpectralGapWitness := Id.run do
    let indices := (Array.range size).filter fun i => qs[i]! != 0
    let s := indices.map fun i => support[i]!
    let q := indices.map fun i => ((qs[i]! : Int) : Rat)/(scale : Rat)
    let e : Rat := (energy : Rat)/((scale*scale : Int) : Rat)
    let witness : SpectralGapWitness := ⟨power,s,q,direction,e,k⟩
    return if verifySpectralGap imgs g Lam lo hi witness then some witness else none
  if energy > 0 && energy < threshold then
    match candidate qs energy with
    | some witness => return (some witness,(power,witness.support.size-1,witness.energy))
    | none => pure ()
  for _ in [0:updates] do
    let mut best := 1
    for i in [1:size] do if residual[i]!.natAbs > residual[best]!.natAbs then best := i
    let gradient := residual[best]!
    let amount := (gradient.natAbs+p0.toNat/2)/p0.toNat
    if amount == 0 then break
    let delta : Int := if gradient > 0 then -(amount : Int) else (amount : Int)
    qs := qs.set! best (qs[best]!+delta)
    energy := energy+2*delta*gradient+delta*delta*p0
    residual := (Array.range size).map fun j => residual[j]!+delta*gram[j]![best]!
    if energy > 0 && energy < threshold then
      match candidate qs energy with
      | some witness => return (some witness,(power,witness.support.size-1,witness.energy))
      | none => pure ()
  return (none,(power,(qs.filter (· != 0)).size-1,(energy : Rat)/((scale*scale : Int) : Rat)))

def containsText (text needle : String) : Bool := (text.splitOn needle).length > 1

def checkAnswer (imgsL : List (List Nat)) (reported : String) (record : String := "") : Array AnswerCheck := Id.run do
  let n := imgsL.length
  let imgs := imgsL.toArray.map List.toArray
  if !(n > 0 && imgs.all fun w => w.size > 0 && w.all (· < n)) then
    return #[check "source alphabet" false "empty image or out-of-range letter"]
  let M := incMat n imgsL
  let (cp, facts) := factorize M
  let mut checks : Array AnswerCheck := #[]
  let mut fibreDecided := false
  checks := checks.push (check "source alphabet" (n > 0 && imgs.all fun w => w.size > 0 && w.all (· < n)))
  checks := checks.push (check "primitive source" (primitive M))
  let reconstructed := facts.foldl (fun p (f,m) => (List.range m).foldl (fun p _ => pmul p f) p) #[1]
  checks := checks.push (check "factor product" (trim reconstructed == trim cp))
  checks := checks.push (check "Cayley-Hamilton" ((evalMat cp M).all fun r => r.all (· == 0)))
  checks := checks.push (check "determinant coefficient" (detQ M == detM M))
  checks := checks.push (check "trace coefficient" (cp.getD (n-1) 0 == -mtrace M))
  if record != "" then
    checks := checks.push (check "rendered incidence matrix" (containsText record s!"M={matRowsS M}"))
    checks := checks.push (check "rendered incidence determinant"
      (containsText record s!"M={matRowsS M}, det {ratS (detQ M)};"))
    checks := checks.push (check "rendered characteristic factors" (containsText record s!"charpoly {factorsS facts}"))
  let constant := n > 0 && imgs.all (fun w => w.size == imgs[0]!.size)
  if constant then
    checks := checks.push (check "rendered Fourier digit matrix"
      (containsText record (cocycleConst imgs)))
    let height := constantHeight imgs
    let column := columnNumber imgs
    checks := checks.push (check "height-column pure-point classification"
      ((column == height) == reported.endsWith "-PP")
      s!"complete column semigroup: column number={column}; complete legal-return height={height}")
    if containsText record "Fibre over the Kronecker factor: " then
      match columnFibre? imgs with
      | some f =>
        checks := checks ++ fibreChecks record f
        fibreDecided := true
      | none => checks := checks.push (unchecked "fibre degree and holonomy" "column groupoid construction failed")
    if containsText record "no atoms" && containsText record "d the node vector of the seed" &&
        containsText record "entry e(o" then
      let (bad, closed) := constantBadPairs imgs
      if !bad.isEmpty && closed then
        if containsText record "d=e_seed (unprojected)" then
          checks := checks.push (check "continuous-measure centering" false
            s!"the explicitly unprojected unit seed has column sum D_(L^n); the normalized squared norm dominates the Fejer kernel / {bad.size}, so every weak limit has a nonzero zero-frequency atom")
        else
          checks := checks.push (unchecked "continuous-measure centering"
            s!"the record invokes a nontrivial submodule but supplies no projected seed coordinates or norm. The literal unprojected formula would retain an atom at least 1/{bad.size}; that interpretation cannot be silently assumed")
    match chainBFS imgs with
    | some (path, letter) =>
      let image := path.foldl (fun mask j => stepMask imgs mask j) ((1 <<< n)-1)
      checks := checks.push (check "synchronising witness replay" (image == (1 <<< letter)))
      checks := checks.push (check "pure-point compatibility" (reported.endsWith "-PP")
        "a source-replayed synchronising column forces pure point spectrum")
    | none => pure ()
  match findFlatBlock? imgs with
  | some w =>
    checks := checks.push (check "absolutely-continuous compatibility"
      (reported == "CONST-AC" || reported == "AC-PRESENT") (flatBlockText w))
  | none =>
    if reported.endsWith "-PP" then pure ()
    else if constant && sqrtLengthEigenvalue? facts imgs[0]!.size == some false then
      checks := checks.push (check "continuous spectral type"
        (reported.endsWith "-PP" || reported == "CONST-NC")
        "no incidence eigenvalue has modulus sqrt(L): Berlinkov-Solomyak Theorem 1.1, https://arxiv.org/abs/1705.00899; exact factor calculation")
    else
      match (if constant then (twoRaySingularity? imgs).orElse (fun _ => commutingPowerSingularity? imgs) else none) with
      | some witness => checks := checks.push (check "continuous spectral type"
          (reported == "CONST-NC") witness)
      | none => checks := checks.push (unchecked "continuous spectral type"
          "absence of an exact flat-block witness does not exclude absolutely continuous spectrum")
  -- Verify the eigenlength equations from the actual word counts, not
  -- from rounded beta, rounded lengths, or printed offsets.
  let selected := facts.find? fun (f,_) =>
    let g := f.map (· / f.back!)
    containsText record s!"C=companion of ({pstr g})"
  match selected with
  | none => checks := checks.push (check "Perron field data" false "no factor")
  | some (f,_) =>
    let g := f.map (· / f.back!)
    checks := checks.push (check "Perron factor irreducibility" (irreducibleSmall g))
    match exactPisot? g with
    | some pisot =>
      checks := checks.push (check "exact Pisot classification"
        (pisot == (reported != "NONPISOT")))
    | none => checks := checks.push (unchecked "exact Pisot classification"
        "Schur matrix degeneracy requires a separate exact unit-circle calculation")
    match lambdaVec g imgsL with
    | none => checks := checks.push (check "Perron field data" false "no eigenlength vector")
    | some Lam =>
      let d := g.size-1
      let companionDet := if d%2 == 0 then g[0]! else -g[0]!
      let companionText := s!"C=companion of ({pstr g}) (det {ratS companionDet}, " ++
        (if ratAbs g[0]! == 1 then "automorphism" else "endomorphism") ++ s!" of T^{d}"
      checks := checks.push (check "rendered companion and length rank"
        (rank Lam == d && containsText record s!"length lattice rank {d}," &&
          containsText record companionText))
      let identities := (Array.range n).all fun b =>
        mulBeta g Lam[b]! == imgs[b]!.foldl (fun s a => vadd s Lam[a]!) (vzero d)
      checks := checks.push (check "exact eigenlength and tile-offset equations" identities)
      checks := checks.push (check "rendered exact eigenlength vector"
        (containsText record ("Lambda=" ++ listS (Lam.toList.map vecS))))
      if !constant && g.size == 2 && g[0]!.den == 1 then
        match uniformRefinement? imgsL Lam (-g[0]!).num.toNat with
        | none => checks := checks.push (check "equal-unit refinement" false)
        | some u =>
          checks := checks.push (check "equal-unit refinement" u.characteristicIdentity (uniformRefinementText u))
          let a := u.images.toArray.map List.toArray
          let point := columnNumber a == constantHeight a
          checks := checks.push (check "equal-unit flow classification"
            (point == reported.endsWith "-PP")
            "equal-unit subdivision preserves the original flow with the explicitly displayed time scale")
          if containsText record "Fibre over the Kronecker factor: " then
            match columnFibre? a with
            | some f =>
              checks := checks ++ fibreChecks record f
              fibreDecided := true
            | none => checks := checks.push (unchecked "equal-unit fibre and holonomy" "column groupoid construction failed")
          if !point && sqrtLengthEigenvalue? facts (-g[0]!).num.toNat == some false then
            checks := checks.push (check "equal-unit singular continuous type" (reported == "INTBETA-NC")
              "source and unit-refinement spectra differ only by zero/unit-circle incidence roots; the exact constant-length no-AC criterion applies")
      let parsedBeta := do
        let tail ← (record.splitOn "beta=")[1]?
        decimal? (tail.splitOn " ")[0]!
      let beta := parsedBeta.getD 0
      let lo := beta - (1 : Rat)/200000
      let hi := beta + (1 : Rat)/200000
      let rootBracket := peval g lo * peval g hi ≤ 0
      let positive := Lam.all fun v => (polyInterval v lo hi).1 > 0
      checks := checks.push (check "Perron root and positive lengths" (lo > 1 && rootBracket && positive)
        "exact rational root bracket and strictly positive eigenlength intervals")
      if rootBracket then
        let (a,b) := refineBracket g lo hi
        checks := checks ++ checkRenderedGeometry imgs g Lam M a b record
      let generators := exactReturnGenerators imgs Lam d
      let ret := hnfBasis generators d
      checks := checks.push (check "return module generator containment"
        (generators.all (latticeContains ret)))
      match printedReturnBasis? record with
      | some printed =>
        checks := checks.push (check "rendered complete return lattice"
          (generators.all (latticeContains printed) && printed.all (latticeContains ret))
          ("complete legal-adjacency generators=" ++ listS (generators.toList.map vecS)))
      | none =>
        if reported.endsWith "-PP" then
          checks := checks.push (check "rendered complete return lattice" false
            "the pure-point answer does not render its return basis")
        else
          checks := checks.push (unchecked "rendered complete return lattice"
            "the saved answer does not render its return basis")
  checks := checks.push (unchecked "overlap realisation and graph completeness"
    "all length-lattice nodes are not automatically realised overlaps")
  if !fibreDecided && reported != "NONPISOT" && !reported.endsWith "-PP" then
    checks := checks.push (unchecked "fibre degree and holonomy completeness"
      "the saved nonconstant fibre model still needs a complete source-derived calculation")
  if checks.any (fun c => c.name == "equal-unit singular continuous type" && c.status == "PASS") then
    checks := checks.filter (fun c => !(c.name == "continuous spectral type" && c.status == "UNCHECKED"))
  checks := checks.push (unchecked "complete flow spectrum"
    "local PASS checks do not certify all eigenvalues, continuous type, or spectral multiplicity")
  return checks

-- ======== one pipeline for every row ========
-- Every substitution is treated the same way: left Perron vector Lambda in Q(beta), the length
-- lattice and its return lattice, the overlap graph on lattice points, its closed classes
-- without coincidence (fibre degree and holonomy), and the spectrum these determine.
-- Constant length is d = 1 with Lambda = (1,..,1); integer beta with unequal lengths is d = 1
-- with rational Lambda; a quadratic or cubic Pisot beta is d = 2, 3. Non-Pisot rows have no
-- finite window, hence no Kronecker part beyond the trivial eigenvalue.
def unifiedRecord (imgsL : List (List Nat)) : String × String := Id.run do
  let n := imgsL.length
  let imgs : Array (Array Nat) := imgsL.toArray.map (·.toArray)
  let M := incMat n imgsL
  let (_, facts) := factorize M
  let lens := imgsL.map List.length
  let isConst := lens.all (· == lens[0]!)
  let mut best : Option (Poly × Rat) := none
  for (f, _) in facts do
    let r := radiusHi f
    match best with
    | none => best := some (f, r)
    | some (_, rb) => if r > rb then best := some (f, r)
  match best with
  | none => return ("ERR", "no factor")
  | some (f0, _) =>
    let d := f0.size - 1
    let lead := f0[d]!
    let g : Poly := f0.map (· / lead)
    let (blo, bhi) := (perronBracket g).getD ((1 : Rat), (2 : Rat))
    let pisot := exactPisot? g == some true
    match lambdaVec g imgsL with
    | none => return ("ERR", "left Perron vector not found in Q(beta)")
    | some Lam =>
      let basis := hnfBasis Lam d
      let dec (v : Array Rat) : String := realDec g blo bhi v 5
      let frQ : Array (Array Rat) := (exactFrequencies? g M).getD (Lam.map fun _ => vzero d)
      let meanLenQ := (List.range n).foldl (fun s a => vadd s (fieldMul g frQ[a]! Lam[a]!)) (vzero d)
      let betaVec : Array Rat := (Array.range d).map fun i => if i == 1 then (1 : Rat) else 0
      let det := detM M
      let lamS := "Lambda=" ++ listS (Lam.toList.map vecS) ++ s!" (coordinates in 1,beta,..,beta^{d-1}) = (" ++ ",".intercalate (Lam.toList.map dec) ++ ")"
      let offS := "offsets " ++ "; ".intercalate (imgsL.zipIdx.map fun (w, b) =>
        Id.run do
          let mut pos : Array Rat := vzero d
          let mut parts : List String := []
          for a in w do
            parts := parts ++ [s!"({a}@{dec pos})"]
            pos := vadd pos Lam[a]!
          return s!"sigma{b}=" ++ "".intercalate parts ++ s!" ends {dec pos}=beta*Lambda{b}")
      let cocS := "B(theta)_(a,b)=sum over positions i with sigma(b)_i=a of e(o_{b,i} theta), o_{b,i}=sum_{j<i}Lambda_{sigma(b)_j}; B(0)=M; F_1=1^T B, column b = sum_i e(o_{b,i} theta)"
      let unit := ratAbs g[0]! == 1
      let compS := "C=companion of (" ++ pstr g ++ s!") (det {ratS ((if d % 2 == 0 then g[0]! else - g[0]!))}, " ++ (if unit then "automorphism of T^" else "endomorphism of T^") ++ s!"{basis.size}{if unit then "" else ", contracting p-adic place at the primes dividing the norm"})"
      let head := s!"sigma: {sigmaS imgsL}; M={matRowsS M}, det {ratS det}; charpoly {factorsS facts}; beta={dec betaVec} (degree {d}); {lamS}; f=({",".intercalate (frQ.toList.map dec)}); mean tile length {dec meanLenQ}; {offS}; length lattice rank {basis.size}, torus theta=(k,k beta,..,k beta^{d-1}), {compS}; {cocS}"
      let kind := if isConst then "CONST" else if d == 1 then "INTBETA" else "PISOT"
      -- generator data for constant length: position maps, forcing chain, letter cocycle
      let letterGen : String :=
        if isConst then
          let l := lens[0]!
          let pm := ", ".intercalate ((List.range l).map fun j => s!"f{j}=(" ++ ",".intercalate ((List.range n).map fun a => s!"{a}->{imgs[a]![j]!}") ++ ")")
          let chain :=
            match chainBFS imgs with
            | some (path, letter) => s!"forcing chain (digits applied high to low) {path} gives letter {letter} for every seed, so u_n=f_d0(f_d1(...f_d(m-1)(s))) is determined by the digits below the highest occurrence of this block"
            | none => "no digit string forces a letter (column number > 1)"
          s!"; letter generator: length {l}, position maps {pm}, {chain}, {cocycleConst imgs}"
        else ""
      if !pisot then
        return ("NONPISOT", s!"{head}{letterGen}. beta is not Pisot. The previous blanket strict-Jensen argument does not determine the continuous spectral subtype. A complete continuous-spectrum classification is not yet produced for this row.")
      else
        let radius := radiusHi g
        let (lo,hi) := refineBracket g (radius-(1 : Rat)/1000000) (radius+(1 : Rat)/1000000)
        if exactPisot? g != some true || lo ≤ 1 ||
            peval g lo * peval g hi > 0 || !(Lam.all fun v => (polyInterval v lo hi).1 > 0) then
          return (kind ++ "-FAIL", s!"{head}{letterGen}. Exact positive Pisot field check failed.")
        let actual := actualOverlaps imgsL g Lam lo hi
        if !actual.complete then
          return (kind ++ "-FAIL", s!"{head}{letterGen}. Actual-overlap completeness check failed.")
        let bad := actual.reachesCoincidence.filter (! ·) |>.size
        let ret := hnfBasis (exactReturnGenerators imgs Lam d) d
        let fibre := if isConst then (columnFibre? imgs).map fibreText |>.getD "Fibre groupoid not determined." else ""
        let ov := s!"{if bad == 0 then "OVL-PP" else "OVL-NC"} actual return translations={listS (actual.translations.toList.map vecS)} span the complete return module; complete legal factors of length {actual.languageLength}: {actual.languageFactors}; forward-closed actual overlap graph {actual.nodes.size} nodes, {bad} nodes never reaching coincidence. All geometric signs use rational root intervals. Length module basis {listS (basis.toList.map vecS)}, return lattice basis {listS (ret.toList.map vecS)}; {dualInfo g ret}; eigenvalue group is the return dual with beta inverted when its norm is not a unit. {fibre}"
        let tag3 := (ov.splitOn " ")[0]!
        if tag3 == "OVL-PP" then
          return (kind ++ "-PP", s!"{head}{letterGen}. beta {if d == 1 then "integer" else "Pisot"} ({if unit then "unit" else "non-unit, norm " ++ ratS g[0]!}). {ov}. SPECTRUM: pure point (Solomyak: overlap coincidence); no continuous part.")
        else if tag3 == "OVL-NC" then
          match findFlatBlock? imgs with
          | some w =>
            -- Check the whole symmetric/antisymmetric split from the words.
            -- The normalized antisymmetric cocycle is unitary at every
            -- frequency, not merely at sampled frequencies.
            match chainBFS (involutionQuotient imgs w) with
            | some (path, letter) =>
              return (kind ++ "-AC", s!"{head}{letterGen}. {ov}. {flatBlockText w}; involution quotient images={(involutionQuotient imgs w).toList.map Array.toList}; quotient synchronising digits={path}, terminal letter={letter}. SPECTRUM: pure point (constant-length odometer and height factor) + absolutely continuous (antisymmetric part); no singular continuous part.")
            | none =>
              return ("AC-PRESENT", s!"{head}{letterGen}. {ov}. {flatBlockText w}. The other spectral components still require determination.")
          | none => pure ()
          if isConst && sqrtLengthEigenvalue? facts lens[0]! == some false then
            return (kind ++ "-NC", s!"{head}{letterGen}. {ov}. Height={constantHeight imgs}, column number={columnNumber imgs}; flow eigenvalue group=(1/height)*Z[1/{lens[0]!}]. Exact factors show no incidence eigenvalue has modulus sqrt({lens[0]!}); Berlinkov-Solomyak Theorem 1.1 (https://arxiv.org/abs/1705.00899) excludes an absolutely continuous part. SPECTRUM: pure point + singular continuous.")
          if isConst then
            match (twoRaySingularity? imgs).orElse (fun _ => commutingPowerSingularity? imgs) with
            | some witness =>
              return (kind ++ "-NC", s!"{head}{letterGen}. {ov}. {witness}. SPECTRUM: pure point + singular continuous; no absolutely continuous component.")
            | none => pure ()
          return (kind ++ "-NC", s!"{head}{letterGen}. {ov}. The continuous subtype is not determined: NC alone does not exclude an absolutely continuous part.")
        else
          return (kind ++ "-FAIL", s!"{head}{letterGen}. {ov}. FAIL: overlap analysis undecided.")

def analyzeRow (imgsL : List (List Nat)) (_seedStr : String) : String :=
  let (tag, txt) := unifiedRecord imgsL
  s!"{tag}\t{txt}"

def allWords (N maxL : Nat) : List (List Nat) :=
  (List.range maxL).foldl (fun acc _ => acc ++ (acc.flatMap fun w => (List.range N).map fun a => w ++ [a])) [[]] |>.filter (·.length > 0) |>.eraseDups
partial def tuples (ws : List (List Nat)) : Nat → List (List (List Nat))
  | 0 => [[]]
  | k+1 => ws.flatMap fun w => (tuples ws k).map (w :: ·)
def keyOf (imgs : List (List Nat)) : String :=
  "|".intercalate (imgs.map fun w => ",".intercalate (w.map toString))

def applyWords (imgs : List (List Nat)) (w : List Nat) : List Nat :=
  w.flatMap fun a => imgs[a]!

structure ReturnPresentation where
  root : Nat
  power : Nat
  words : List (List Nat)
  substitution : List (List Nat)
  deriving Inhabited, Repr

-- Construct a return presentation from an actual prolongable fixed-point
-- prefix. Acceptance requires exact closure and exact word intertwining;
-- hitting a search limit returns none, never a mathematical NC verdict.
def returnPresentation? (imgs : List (List Nat)) : Option ReturnPresentation := Id.run do
  for root in List.range imgs.length do
    let mut tau := imgs
    for power in [1:imgs.length+1] do
      if tau[root]!.head? == some root && tau[root]!.length > 1 then
        let mut sample := [root]
        for _ in [0:14] do
          sample := applyWords tau sample
          if sample.length > 50000 then break
          let mut ws : List (List Nat) := []
          let mut segment : List Nat := []
          for a in sample do
            if a == root && !segment.isEmpty then
              if !ws.contains segment then ws := ws ++ [segment]
              segment := []
            segment := segment ++ [a]
          if ws.length > 0 && ws.length ≤ 24 then
            let mut derived : List (List Nat) := []
            let mut valid := true
            for w in ws do
              let image := applyWords tau w
              let mut parts : List (List Nat) := []
              let mut piece : List Nat := []
              for a in image do
                if a == root && !piece.isEmpty then
                  parts := parts ++ [piece]
                  piece := []
                piece := piece ++ [a]
              if !piece.isEmpty then parts := parts ++ [piece]
              let mut encoded : List Nat := []
              for p in parts do
                match (ws.zipIdx.find? fun (v,_) => v == p) with
                | none => valid := false
                | some (_,i) => encoded := encoded ++ [i]
              if encoded.flatMap (fun i => ws[i]!) != image then valid := false
              derived := derived ++ [encoded]
            if valid && derived[0]!.head? == some 0 && primitive (incMat ws.length derived) then
              return some ⟨root, power, ws, derived⟩
      tau := tau.map (applyWords imgs)
  return none

def inspectReturn (s : String) : IO Unit := do
  let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
  let out ← IO.getStdout
  match returnPresentation? imgs with
  | none => out.putStrLn "No closed return presentation found within the search budget."
  | some r =>
    out.putStrLn s!"root={r.root}; power={r.power}; actual return words={keyOf r.words}"
    out.putStrLn s!"return substitution={keyOf r.substitution}; exact intertwining=PASS"
    out.putStrLn (analyzeRow r.substitution "")

-- Rational roofs are refined to equal units from the actual Perron vector.
-- This is the same construction as constant length when every q_a=1.
def refinedRecord (imgs : List (List Nat)) : String × String := Id.run do
  let (tag, text) := unifiedRecord imgs
  if imgs.all (fun w => w.length == imgs[0]!.length) then return (tag,text)
  match perronData? imgs with
  | none => return (tag,text)
  | some (g,Lam,_,_) =>
    if g.size != 2 || g[0]!.den != 1 then return (tag,text)
    let l := (-g[0]!).num.toNat
    match uniformRefinement? imgs Lam l with
    | none => return ("INTBETA-FAIL", text ++ ". Equal-unit refinement failed its exact source checks.")
    | some u =>
      let a := u.images.toArray.map List.toArray
      let pure := columnNumber a == constantHeight a
      if pure != tag.endsWith "-PP" then
        return ("INTBETA-FAIL", text ++ ". Source and equal-unit flow classifications disagree. " ++ uniformRefinementText u)
      if pure then return (tag, text ++ ". " ++ uniformRefinementText u)
      let (_, facts) := factorize (incMat imgs.length imgs)
      if sqrtLengthEigenvalue? facts l == some false then
        let prefixText := (text.splitOn ". The continuous subtype is not determined")[0]!
        let fibre := (columnFibre? a).map fibreText |>.getD "Fibre groupoid not determined."
        return ("INTBETA-NC", prefixText ++ ". " ++ uniformRefinementText u ++
          ". " ++ fibre ++ ". The original incidence roots exclude modulus sqrt(L); the verified cut-map factor only adds zero or unit-circle roots, so Berlinkov-Solomyak Theorem 1.1 applies to the equal-unit refinement. The original flow is the same suspension with the displayed unit length. SPECTRUM: pure point + singular continuous; no absolutely continuous component.")
      return (tag,text)

def analyzeRefined (imgs : List (List Nat)) : String :=
  let (tag, text) := refinedRecord imgs
  s!"{tag}\t{text}"

def inspectActual (s : String) : IO Unit := do
  let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
  let out ← IO.getStdout
  match perronData? imgs with
  | none => throw (IO.userError "positive Perron field not established")
  | some (g,Lam,lo,hi) =>
    if exactPisot? g != some true then throw (IO.userError "exact Pisot check did not pass")
    let r := actualOverlaps imgs g Lam lo hi
    if !r.complete then throw (IO.userError "actual-overlap completeness check failed")
    let bad := r.reachesCoincidence.filter (! ·)
    out.putStrLn s!"sigma={s}; minimal polynomial={pstr g}; exact eigenlengths={listS (Lam.toList.map vecS)}"
    out.putStrLn s!"actual translations={listS (r.translations.toList.map vecS)}; complete legal factors: length={r.languageLength}, count={r.languageFactors}"
    out.putStrLn s!"actual overlap graph: nodes={r.nodes.size}; noncoincident={bad.size}; closed under every child transition"
    out.putStrLn (if bad.isEmpty then "PURE POINT" else "NOT PURE POINT")

def inspectGap (args : List String) : IO Unit := do
  let imgs := (args[0]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
  let maxPower := (args[1]?.bind String.toNat?).getD 4
  let maxSupport := (args[2]?.bind String.toNat?).getD 16
  match perronData? imgs with
  | none => throw (IO.userError "positive Perron field not established")
  | some (g,Lam,lo,hi) =>
    let (witness,trials) := searchSpectralGap imgs g Lam lo hi maxPower maxSupport
    for trial in trials do (← IO.getStdout).putStrLn (gapTrialText lo hi trial)
    match witness with
    | none => (← IO.getStdout).putStrLn "NO CERTIFICATE at these settings; no spectral verdict follows"
    | some w => (← IO.getStdout).putStrLn (spectralGapText w)

def inspectGreedyGap (args : List String) : IO Unit := do
  let imgs := (args[0]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
  let power := (args[1]?.bind String.toNat?).getD 8
  let updates := (args[2]?.bind String.toNat?).getD 512
  match perronData? imgs with
  | none => throw (IO.userError "positive Perron field not established")
  | some (g,Lam,lo,hi) =>
    let (witness,trial) := greedySpectralGap imgs g Lam lo hi power updates
    let out ← IO.getStdout
    out.putStrLn (gapTrialText lo hi trial)
    match witness with
    | none => out.putStrLn "NO CERTIFICATE at these settings; no spectral verdict follows"
    | some w => out.putStrLn (spectralGapText w)

def inspectContextGap (args : List String) : IO Unit := do
  let imgs := (args[0]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
  let seedLength := (args[1]?.bind String.toNat?).getD 32
  let features := (args[2]?.bind String.toNat?).getD 32
  let power := (args[3]?.bind String.toNat?).getD 128
  let updates := (args[4]?.bind String.toNat?).getD 2048
  match perronData? imgs with
  | none => throw (IO.userError "positive Perron field not established")
  | some (g,Lam,lo,hi) =>
    let (witness,trial) := contextSpectralGap imgs g Lam lo hi seedLength features power updates
    let out ← IO.getStdout
    out.putStrLn ("word-context upper bound: " ++ gapTrialText lo hi trial)
    match witness with
    | none => out.putStrLn "NO CERTIFICATE at these settings; no spectral verdict follows"
    | some w => out.putStrLn (spectralGapText w)

-- Search the remaining candidate rows, but derive and replay every
-- certificate from its actual words. A saved tag only selects work.
def gapBatch (args : List String) : IO Unit := do
  let table ← IO.FS.readFile args[0]!
  let lo := (args[1]?.bind String.toNat?).getD 1
  let hi := (args[2]?.bind String.toNat?).getD 1000000
  let maxPower := (args[3]?.bind String.toNat?).getD 4
  let maxSupport := (args[4]?.bind String.toNat?).getD 16
  let out ← IO.getStdout
  for line in table.splitOn "\n" do
    let cols := line.splitOn "\t"
    if cols.length ≥ 5 then
      let row := cols[0]!.toNat!
      if row ≥ lo && row < hi && (cols[3]! == "NONPISOT" || cols[3]! == "PISOT-NC") then
        let imgs := (cols[2]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
        match perronData? imgs with
        | none => out.putStrLn s!"{row}\tFAIL\tpositive Perron field not established"
        | some (g,Lam,a,b) =>
          let (witness,trials) := searchSpectralGap imgs g Lam a b maxPower maxSupport
          match witness with
          | none => out.putStrLn s!"{row}\tNO-CERTIFICATE\t{"; ".intercalate (trials.toList.map (gapTrialText a b))}; no verdict"
          | some w => out.putStrLn s!"{row}\tNO-AC\t{spectralGapText w}"
        out.flush

-- Exercise the answer checker with deliberately corrupted, otherwise valid
-- records. Each mutation must be rejected by its own named obligation.
def selfTest : IO Unit := do
  let out ← IO.getStdout
  let imgs := [[0,1],[0,0]]
  let (tag, text) := refinedRecord imgs
  let controls := checkAnswer imgs tag text
  if controls.any (fun c => c.status == "FAIL") then
    throw (IO.userError s!"valid control rejected: {repr controls}")
  let mutations : List (String × String × String) :=
    [("rendered incidence matrix", "M=rows", "M=BADrows"),
     ("rendered incidence determinant", "det -2", "det 999"),
     ("rendered characteristic factors", "charpoly ", "charpoly BAD"),
     ("rendered exact eigenlength vector", "Lambda=", "Lambda=BAD"),
     ("rendered real eigenlengths", ") = (1.00000,1.00000)", ") = (2.00000,1.00000)"),
     ("rendered companion and length rank", "endomorphism of T^1", "automorphism of T^1"),
     ("Perron root and positive lengths", "beta=2.00000", "beta=3.00000"),
     ("rendered child offsets", "@0.00000", "@1.00000"),
     ("rendered supertile endpoints", " ends ", " ends BAD"),
     ("rendered invariant frequencies", "; f=(", "; frequencies=("),
     ("rendered mean tile length", "mean tile length ", "mean tile length BAD"),
     ("rendered Fourier digit matrix", "B(theta)=rows", "B(theta)=BADrows"),
     ("rendered complete return lattice", "return lattice basis [", "return lattice BAD [")]
  for (name, old, replacement) in mutations do
    let changed := text.replace old replacement
    if changed == text then throw (IO.userError s!"mutation did not change control: {name}")
    let cs := checkAnswer imgs tag changed
    if !(cs.any fun c => c.name == name && c.status == "FAIL") then
      throw (IO.userError s!"corruption escaped its check: {name}")
    out.putStrLn s!"PASS: rejected corrupted {name}"
  for (words, badTag) in [([[0,1],[0,0]], "CONST-NC"),
      ([[0,1],[1,0]], "CONST-PP"),
      ([[0,1],[0,2],[3,1],[3,2]], "CONST-NC")] do
    let (_, valid) := refinedRecord words
    let cs := checkAnswer words badTag valid
    if !(cs.any fun c => c.status == "FAIL") then
      throw (IO.userError s!"incorrect spectral type escaped: {words}")
    out.putStrLn s!"PASS: rejected incorrect spectral type for {words}"
  let (returnTag, _) := refinedRecord [[3],[0],[0,1],[0,2]]
  if returnTag != "PISOT-PP" then throw (IO.userError "return-flow contradiction was not repaired")
  out.putStrLn "PASS: return-flow refinement recovered pure point spectrum"
  if (twoRaySingularity? #[#[0,1],#[1,0]]).isNone then
    throw (IO.userError "spectral-hull singularity control failed")
  if (twoRaySingularity? #[#[0,1],#[0,2],#[3,1],#[3,2]]).isSome then
    throw (IO.userError "spectral hull incorrectly called the flat component singular")
  out.putStrLn "PASS: exact spectral hull separates singular and flat controls"
  if (commutingPowerSingularity? #[#[1,0],#[0,3],#[3,2],#[2,1]]).isNone then
    throw (IO.userError "commuting power singularity control failed")
  out.putStrLn "PASS: finite column-permutation powers certify singularity"
  let contaminated := "entry e(o theta) per edge; d the node vector of the seed; d=e_seed (unprojected); no atoms"
  if !(checkAnswer [[0,1],[1,0]] "CONST-NC" contaminated).any
      (fun c => c.name == "continuous-measure centering" && c.status == "FAIL") then
    throw (IO.userError "uncentered continuous-measure error escaped")
  out.putStrLn "PASS: rejected the uncentered continuous-measure formula"
  let unequal := [[2],[0,2,1],[1,0]]
  let (_, oldModel) := unifiedRecord unequal
  let corruptedFibre := oldModel ++ ". Fibre over the Kronecker factor: 4 sheets; holonomy group of order 24."
  let fibreAudit := checkAnswer unequal "INTBETA-NC" corruptedFibre
  for name in ["fibre degree", "holonomy order"] do
    if !(fibreAudit.any fun c => c.name == name && c.status == "FAIL") then
      throw (IO.userError s!"incorrect unequal-length {name} escaped")
  let (unequalTag, unequalText) := refinedRecord unequal
  if unequalTag != "INTBETA-NC" || !(containsText unequalText "6 sheets") ||
      !(containsText unequalText "holonomy group of order 720") then
    throw (IO.userError "equal-unit six-sheet flow control failed")
  if (checkAnswer unequal unequalTag unequalText).any (fun c => c.status == "FAIL") then
    throw (IO.userError "corrected equal-unit flow was rejected")
  out.putStrLn "PASS: equal-unit flow rejects four sheets/order24 and recovers six sheets/order720"
  let identityRefinement := uniformRefinement? [[0,1],[0,0]] #[#[1],#[1]] 2
  if !(identityRefinement.any fun u => u.images == [[0,1],[0,0]] && u.cutMap.isEmpty) then
    throw (IO.userError "constant length is not the identity case of unit refinement")
  out.putStrLn "PASS: constant length is the identity equal-unit refinement"
  match perronData? [[0,0]] with
  | none => throw (IO.userError "spectral-gap control Perron data failed")
  | some (g,Lam,lo,hi) =>
    let explicit : SpectralGapWitness := ⟨2,#[#[0],#[1]],#[1,-1],#[1],2,0⟩
    if !verifySpectralGap [[0,0]] g Lam lo hi explicit then
      throw (IO.userError "exact spectral-gap Parseval control failed")
    if !verifySpectralGap [[0,0]] g Lam lo hi {explicit with contextLength := 2} ||
        verifySpectralGap [[0,0]] g Lam lo hi {explicit with contextLength := 1} then
      throw (IO.userError "word-context spectral-gap control failed")
    if verifySpectralGap [[0,0]] g Lam lo hi {explicit with energy := 1} ||
        verifySpectralGap [[0,0]] g Lam lo hi {explicit with separatingDirection := #[-1]} then
      throw (IO.userError "corrupted spectral-gap certificate escaped")
    if (findSpectralGap? [[0,0]] g Lam lo hi 2 4).isNone then
      throw (IO.userError "spectral-gap search control failed")
    if (greedySpectralGap [[0,0]] g Lam lo hi 1 8).1.isNone ||
        (contextSpectralGap [[0,0]] g Lam lo hi 4 4 8 32).1.isNone then
      throw (IO.userError "early spectral-gap search exit missed a valid certificate")
  out.putStrLn "PASS: Parseval replay checks the spectral gap, energy, and Jensen direction"
  for words in [[[0,1],[0]], [[0,1],[1,0]], [[2],[0,2,1],[1,0]]] do
    match perronData? words with
    | none => throw (IO.userError "word-context control Perron data failed")
    | some (g,Lam,lo,hi) =>
      let (_,tiles) := wordFourierSupports words Lam 0
      let s : Array IVec := #[(Array.replicate (g.size-1) (0 : Int)),tiles[0]!]
      let some k := requiredContext? Lam lo hi s | throw (IO.userError "context length failed")
      for power in [1:5] do
        let some bound := contextEnergyBound? words g Lam lo hi power k s #[1,-1]
          | throw (IO.userError "context energy construction failed")
        let (entries,_) := wordFourierSupports words Lam power
        if bound < filteredEnergy entries s #[1,-1] then
          throw (IO.userError s!"context upper bound failed for {words} at power {power}")
  out.putStrLn "PASS: word-context energy bounds agree with direct expansion controls"
  let flat := [[0,1],[0,2],[3,1],[3,2]]
  match perronData? flat with
  | none => throw (IO.userError "flat spectral-gap negative control Perron data failed")
  | some (g,Lam,lo,hi) =>
    let fake : SpectralGapWitness := ⟨3,#[#[0]],#[1],#[1],7,1⟩
    if verifySpectralGap flat g Lam lo hi fake ||
        (contextSpectralGap flat g Lam lo hi 8 8 16 128).1.isSome then
      throw (IO.userError "a spectral-gap test falsely excluded the known AC component")
  out.putStrLn "PASS: spectral-gap replay and context search preserve the known AC component"
  for (words, pure) in [([[0,1],[0]], true),
      ([[0,1],[0,0]], true), ([[3],[0],[0,1],[0,2]], true),
      ([[0,1],[1,0]], false), ([[0,1],[0,2],[3,1],[3,2]], false)] do
    match perronData? words with
    | none => throw (IO.userError "control Perron data failed")
    | some (g,Lam,lo,hi) =>
      if exactPisot? g != some true then throw (IO.userError "control exact Pisot check failed")
      let actual := actualOverlaps words g Lam lo hi
      if !actual.complete || actual.reachesCoincidence.all id != pure then
        throw (IO.userError s!"actual-overlap control failed: {words}")
      out.putStrLn s!"PASS: exact actual-overlap classification for {words}"

structure RenderedAnswer where
  images : String
  tag : String
  body : String
  deriving Inhabited

-- Select a reproducible random sample of the current mathematical gaps.
-- IDs keep their original source meaning; only presentation order changes.
-- The complete row multiset is verified before the table is rewritten.
def prepareRound (args : List String) : IO Unit := do
  let candidate ← IO.FS.readFile args[0]!
  let path := args[1]!
  let saved ← IO.FS.readFile path
  let mut state := args[2]!.toNat!
  let mut pool : Array Nat := #[]
  for line in candidate.splitOn "\n" do
    let cols := line.splitOn "\t"
    if cols.length ≥ 5 && (cols[3]! == "NONPISOT" || cols[3]! == "PISOT-NC") then
      pool := pool.push cols[0]!.toNat!
  for i in [0:pool.size] do
    state := (state*6364136223846793005+1442695040888963407) % 18446744073709551616
    let j := i+state%(pool.size-i)
    let x := pool[i]!
    pool := (pool.set! i pool[j]!).set! j x
  let selected := pool.extract 0 (min 30 pool.size)
  let rowID (line : String) : Option Nat :=
    let cols := line.splitOn " | "
    if cols.length ≥ 3 then ((cols[0]!.replace "|" "").trimAscii.toString).toNat? else none
  let lines := saved.splitOn "\n"
  let rows := (lines.filterMap fun line => (rowID line).map fun id => (id,line)).toArray
  let mut unique : Std.HashSet Nat := {}
  for (id,_) in rows do
    if unique.contains id then throw (IO.userError s!"duplicate table ID {id}")
    unique := unique.insert id
  if rows.size != 13368 || !(selected.all unique.contains) then
    throw (IO.userError "round selection does not match the complete source table")
  let first := selected.map fun id => (rows.find? fun row => row.1 == id).get!
  let rest := rows.filter fun row => !selected.contains row.1
  let reordered := first ++ rest
  if reordered.size != rows.size || !(rows.all fun row => reordered.contains row) then
    throw (IO.userError "round reordering failed row-preservation check")
  let mut next := 0
  let mut output : Array String := #[]
  for line in lines do
    match rowID line with
    | none => output := output.push line
    | some _ =>
      output := output.push reordered[next]!.2
      next := next+1
  -- Keep a byte-for-byte pre-round copy outside the deliverable directory.
  IO.FS.writeFile args[3]! saved
  IO.FS.writeFile path ("\n".intercalate output.toList)
  let out ← IO.getStdout
  out.putStrLn s!"seed={args[2]!}; unresolved={pool.size}; preserved={rows.size}"
  for i in [0:min 60 reordered.size] do
    let id := reordered[i]!.1
    let source := (candidate.splitOn "\n").find? fun line =>
      (line.splitOn "\t")[0]?.bind String.toNat? == some id
    out.putStrLn s!"{i+1}\t{(source.getD s!"{id}\tMISSING")}"

-- Audit the saved answers against their source words. A successful necessary
-- property is deliberately distinct from a complete spectral classification.
def audit (args : List String) : IO Unit := do
  let source ← IO.FS.readFile args[0]!
  let saved ← IO.FS.readFile args[1]!
  let out ← IO.getStdout
  let err ← IO.getStderr
  let legend3 := ((saved.splitOn "L3 (X-NC): ")[1]?.map fun s =>
    (s.splitOn " L4:")[0]!).getD "[L3]"
  let mut answers : Std.HashMap Nat RenderedAnswer := {}
  let mut duplicates := 0
  for line in saved.splitOn "\n" do
    let cols := line.splitOn " | "
    if cols.length ≥ 3 then
      match ((cols[0]!.replace "|" "").trimAscii.toString).toNat? with
      | none => pure ()
      | some row =>
        if answers.contains row then duplicates := duplicates + 1
        let body := ((cols[2]!.splitOn "MACHINE ").getLast!).replace "[L3]" legend3
        let tag := (body.splitOn ":")[0]!.trimAscii.toString
        answers := answers.insert row ⟨cols[1]!.replace "\\" "", tag, body⟩
  let mut rows : Array (List (List Nat)) := #[]
  let mut byKey : Std.HashMap String Nat := {}
  for line in source.splitOn "\n" do
    let cols := line.splitOn "\t"
    if cols.length ≥ 4 then
      let imgs := (cols[2]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      byKey := byKey.insert (keyOf imgs) (rows.size+1)
      rows := rows.push imgs
  let mut failed := 0
  let mut passed := 0
  let mut unresolved := 0
  let mut failedRows := 0
  let mut flat := 0
  let mut conjugacy := 0
  let mut conflicts := 0
  let mut returnChecks := 0
  let mut returnConflicts := 0
  let mut actualChecks := 0
  let mut actualConflicts := 0
  out.putStrLn "row\tproperty\tstatus\tdetail"
  for idx in [0:rows.size] do
    let row := idx+1
    let imgs := rows[idx]!
    let mut bad := false
    match answers[row]? with
    | none =>
      out.putStrLn s!"{row}\tcoverage\tFAIL\tmissing answer"
      failed := failed+1
      bad := true
    | some a =>
      let checks := (checkAnswer imgs a.tag a.body).push
        (check "source word transcription" (a.images == keyOf imgs))
      for c in checks do
        out.putStrLn s!"{row}\t{c.name}\t{c.status}\t{c.detail}"
        if c.status == "FAIL" then
          failed := failed+1
          bad := true
        else if c.status == "PASS" then passed := passed+1
        else unresolved := unresolved+1
        if c.name == "absolutely-continuous compatibility" then flat := flat+1
      if a.tag != "NONPISOT" && !(imgs.all fun w => w.length == imgs[0]!.length) then
        match perronData? imgs with
        | none => pure ()
        | some (g,Lam,lo,hi) =>
          if exactPisot? g == some true then
            let actual := actualOverlaps imgs g Lam lo hi
            let pure := actual.reachesCoincidence.all id
            let ok := actual.complete && pure == a.tag.endsWith "-PP"
            actualChecks := actualChecks+1
            if ok then passed := passed+1
            else
              actualConflicts := actualConflicts+1
              failed := failed+1
              bad := true
            out.putStrLn s!"{row}\tactual-overlap pure-point classification\t{if ok then "PASS" else "FAIL"}\tactual translations={listS (actual.translations.toList.map vecS)}; full legal factors: length={actual.languageLength}, count={actual.languageFactors}; closed graph nodes={actual.nodes.size}; bad={actual.reachesCoincidence.filter (! ·) |>.size}; actual flow={if pure then "PP" else "NC"}"
      -- Actual source overlaps already decide this obligation on every row.
      -- The alternate return presentation is an optional independent replay.
      if args.contains "--with-return" && (a.tag == "PISOT-NC" || a.tag == "INTBETA-NC") then
        match returnPresentation? imgs with
        | none => pure ()
        | some r =>
          if r.words.length ≤ 4 then
            returnChecks := returnChecks+1
            let (tag, _) := unifiedRecord r.substitution
            if tag.endsWith "-PP" then
              returnConflicts := returnConflicts+1
              failed := failed+1
              bad := true
              out.putStrLn s!"{row}\treturn-flow consistency\tFAIL\troot={r.root}; power={r.power}; actual return words={keyOf r.words}; derived substitution={keyOf r.substitution}; derived flow={tag}; exact word intertwining=PASS"
      -- Relabelling and reflection preserve spectral type. Test all available
      -- conjugate records, including unequal-length substitutions.
      for p in permutationsLex imgs.length do
        if p.toList.eraseDups.length == imgs.length then
          for reflect in [false, true] do
            let mut transformed := Array.replicate imgs.length ([] : List Nat)
            for i in [0:imgs.length] do
              let w := imgs[i]!.map fun x => p[x]!
              transformed := transformed.set! p[i]! (if reflect then w.reverse else w)
            match byKey[keyOf transformed.toList]? with
            | none => pure ()
            | some other =>
              conjugacy := conjugacy+1
              match answers[other]? with
              | some b =>
                if a.tag != b.tag then
                  conflicts := conflicts+1
                  bad := true
                  out.putStrLn s!"{row}\tconjugacy\tFAIL\trow {other}: {a.tag} versus {b.tag}"
              | none => pure ()
    if bad then failedRows := failedRows+1
  err.putStrLn s!"rows={rows.size} answers={answers.size} duplicate_ids={duplicates}"
  err.putStrLn s!"PASS={passed} FAIL={failed} UNCHECKED={unresolved} failed_rows={failedRows}"
  err.putStrLn s!"flat_block_witnesses={flat} conjugacy_checks={conjugacy} conjugacy_conflicts={conflicts}"
  err.putStrLn s!"return_presentations_checked={returnChecks} return_flow_conflicts={returnConflicts}"
  err.putStrLn s!"actual_overlap_checks={actualChecks} actual_overlap_conflicts={actualConflicts}"
  err.putStrLn "Complete correctness is not established while any spectral obligation remains UNCHECKED."

-- usage: machine ORDER.tsv [from to]   (rows i in [from,to) of the order file)
def run (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let lo := (args[1]?.bind String.toNat?).getD 1
  let hi := (args[2]?.bind String.toNat?).getD 1000000
  let out ← IO.getStdout
  let mut order : Array (Nat × String) := #[]
  let mut want : Std.HashMap String Nat := {}
  for line in txt.splitOn "\n" do
    let cols := line.splitOn "\t"
    if cols.length ≥ 4 then
      let nN := (cols[0]!.drop 2).toNat!
      want := want.insert s!"{nN}#{cols[2]!}" order.size
      order := order.push (nN, cols[2]!)
  let mut res : Array String := Array.replicate order.size "MISSING\tnot produced by the enumerator"
  for (nN, maxL) in [(2,5),(3,3),(4,2)] do
    let ws := allWords nN maxL
    for imgs in tuples ws nN do
      match want[s!"{nN}#{keyOf imgs}"]? with
      | none => pure ()
      | some idx =>
        if idx + 1 ≥ lo && idx + 1 < hi then
          if primitive (incMat nN imgs) then res := res.set! idx (analyzeRefined imgs)
  let mut i := 0
  for r in res do
    i := i + 1
    if i ≥ lo && i < hi then
      out.putStrLn s!"{i}\t{order[i-1]!.1}\t{order[i-1]!.2}\t{r}"
      out.flush


/-! ## One complete answer per row: exact arithmetic only (no floating point)

Runtime memoisation (`MemoM`): Perron data, Fourier supports, Pisot classification, factorisations,
factor classifications and machine records are computed once per argument and re-used.
Letter relabelling does not change the flow, so each conjugacy class is answered once.
A row is COMPLETE only when exact checks settle it; everything else is OPEN with the reason. -/
structure Memo where
  perron : Std.HashMap String (Option (Poly × Array (Array Rat) × Rat × Rat)) := {}
  supports : Std.HashMap String (Array (Array IVec) × Array IVec) := {}
  pisot : Std.HashMap String (Option Bool) := {}
  facts : Std.HashMap String (Poly × List (Poly × Nat)) := {}
  classes : Std.HashMap String String := {}
  records : Std.HashMap String (String × String) := {}
  signs : Std.HashMap String Int := {}
  powb : Std.HashMap String (Array Int × Array Int) := {}
  kExtra : Nat := 0
  kShrink : Nat := 0
  gaps : Std.HashMap String (Option SpectralGapWitness) := {}
  hits : Nat := 0
  misses : Nat := 0

abbrev MemoM := StateM Memo

def memoLookup {α : Type} (sel : Memo → Std.HashMap String α)
    (upd : Memo → Std.HashMap String α → Memo) (k : String) (compute : Unit → α) : MemoM α := do
  match (sel (← get))[k]? with
  | some v =>
    modify fun m => { m with hits := m.hits + 1 }
    pure v
  | none =>
    let v := compute ()
    modify fun m => { upd m ((sel m).insert k v) with misses := m.misses + 1 }
    pure v

def mPerron (imgs : List (List Nat)) : MemoM (Option (Poly × Array (Array Rat) × Rat × Rat)) :=
  memoLookup (·.perron) (fun m h => { m with perron := h }) (keyOf imgs) fun _ => perronData? imgs

def mSupports (imgs : List (List Nat)) (Lam : Array (Array Rat)) (power : Nat) :
    MemoM (Array (Array IVec) × Array IVec) :=
  memoLookup (·.supports) (fun m h => { m with supports := h }) s!"{keyOf imgs}#{power}" fun _ =>
    wordFourierSupports imgs Lam power

def mPisot (g : Poly) : MemoM (Option Bool) :=
  memoLookup (·.pisot) (fun m h => { m with pisot := h }) (reprStr g.toList) fun _ => exactPisot? g

def mFacts (imgs : List (List Nat)) : MemoM (Poly × List (Poly × Nat)) :=
  memoLookup (·.facts) (fun m h => { m with facts := h }) (keyOf imgs) fun _ =>
    factorize (incMat imgs.length imgs)

def mClassify (f : Poly) : MemoM String :=
  memoLookup (·.classes) (fun m h => { m with classes := h }) (reprStr f.toList) fun _ => classify f

def mRecord (imgs : List (List Nat)) : MemoM (String × String) :=
  memoLookup (·.records) (fun m h => { m with records := h }) (keyOf imgs) fun _ => refinedRecord imgs
-- Exact sign of a Q(beta) vector at the Perron root by outward-rounded integer interval arithmetic:
-- floor/ceiling of lo^i, hi^i at 2^128; a decided sign is exact, an undecided one falls back to the
-- exact bisection of `fieldSign`.
def powBounds (lo hi : Rat) (d : Nat) : Array Int × Array Int :=
  let S : Nat := 128
  let one : Rat := 1
  let (l, h) := (List.range d).foldl (fun (acc : Array Int × Array Int × Rat × Rat) _ =>
      let (ls, hs, pl, ph) := acc
      let fl : Int := (pl * ((2 ^ S : Nat) : Rat)).floor
      let ch : Int := (ph * ((2 ^ S : Nat) : Rat)).ceil
      (ls.push fl, hs.push ch, pl * lo, ph * hi)) (#[], #[], one, one)
  |> fun (ls, hs, _, _) => (ls, hs)
  (l, h)

def fastSign? (pb : Array Int × Array Int) (v : Poly) : Option Int := Id.run do
  let D : Nat := v.foldl (fun a q => Nat.lcm a q.den) 1
  let mut lower : Int := 0
  let mut upper : Int := 0
  for i in [0:v.size] do
    let w : Int := (v[i]! * (D : Rat)).num
    if w > 0 then
      lower := lower + w * pb.1[i]!
      upper := upper + w * pb.2[i]!
    else if w < 0 then
      lower := lower + w * pb.2[i]!
      upper := upper + w * pb.1[i]!
  -- bounds are in units of 2^-128, widened by the floor/ceil slack of at most 2 per term
  let slack : Int := 2 * (v.size : Int) * (v.foldl (fun a q => a + (q * (D : Rat)).num.natAbs) 0 : Nat)
  if lower - slack > 0 then return some 1
  if upper + slack < 0 then return some (-1)
  return none

-- cached exact sign of a Q(beta) vector at the Perron root, keyed by (polynomial, vector)
def mSignK (gk : String) (g v : Poly) (lo hi : Rat) : MemoM Int := do
  let pb ← memoLookup (·.powb) (fun m h => { m with powb := h }) gk fun _ => powBounds lo hi (g.size + 2)
  match fastSign? pb v with
  | some s => return s
  | none =>
    memoLookup (·.signs) (fun m h => { m with signs := h }) (gk ++ vecS v) fun _ => fieldSign g v lo hi

def mSign (g v : Poly) (lo hi : Rat) : MemoM Int := mSignK (reprStr g.toList ++ "#" ++ ratS lo) g v lo hi

/-- Backward reachability: mark every node that has an edge path into a marked node, moving
only through `allowed` nodes.  Reverse-edge BFS, linear in nodes + edges (replaces the
quadratic "repeat until nothing changes" sweeps). -/
def reachClosure (edges : Array (Array Nat)) (init : Array Bool)
    (allowed : Nat → Bool := fun _ => true) : Array Bool := Id.run do
  let nn := init.size
  let mut rev : Array (Array Nat) := Array.replicate nn #[]
  for i in [0:edges.size] do
    for j in edges[i]! do
      if j < nn then rev := rev.modify j (·.push i)
  let mut mark := init
  let mut queue : Array Nat := #[]
  for i in [0:nn] do
    if mark[i]! then queue := queue.push i
  let mut h := 0
  while h < queue.size do
    let j := queue[h]!
    h := h + 1
    for i in rev[j]! do
      if !mark[i]! && allowed i then
        mark := mark.set! i true
        queue := queue.push i
  return mark

def seedLetter (imgs : List (List Nat)) : Nat := Id.run do
  let n := imgs.length
  for a in [0:n] do
    let mut c := a
    for _ in [0:n] do
      c := (imgs[c]!)[0]!
      if c == a then return a
  return 0

-- length-k factors by closure from the windows of a long iterate: every length-k window of
-- sigma(w) (|w| = k) is again a factor, and every factor arises this way from the iterate's windows
def langClosure (imgs : List (List Nat)) (k : Nat) : Array (List Nat) := Id.run do
  let imgsA := imgs.toArray.map List.toArray
  let mut w : Array Nat := #[seedLetter imgs]
  let mut it := 0
  -- one window is enough: by primitivity every length-k factor is a window of sigma^m(u) for any factor u,
  -- and the closure below reaches the windows of all sigma^m(u) (a window of sigma^m(u) lies in sigma(v) for a
  -- window v of sigma^(m-1)(u))
  while w.size < k && it < 60 do
    w := w.flatMap fun a => imgsA[a]!
    it := it + 1
  let mut seen : Std.HashSet (List Nat) := {}
  let mut queue : Array (List Nat) := #[]
  if w.size ≥ k then
    for i in [0:w.size - k + 1] do
      let x := (w.extract i (i + k)).toList
      if !seen.contains x then
        seen := seen.insert x
        queue := queue.push x
  let mut head := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    let image := u.toArray.flatMap fun a => imgsA[a]!
    if image.size ≥ k then
      for i in [0:image.size - k + 1] do
        let x := (image.extract i (i + k)).toList
        if !seen.contains x then
          seen := seen.insert x
          queue := queue.push x
  return queue

partial def langExact (imgs : List (List Nat)) (k : Nat) : Array (List Nat) :=
  let minLen := imgs.foldl (fun m w => min m w.length) 1000
  if k ≤ 1 then (List.range imgs.length).toArray.map fun a => [a]
  else if minLen ≤ 1 then langClosure imgs k
  else if k == 2 then ((legalFactors imgs k).filter fun w => w.length == k)
  else
    let j := (k - 1) / minLen + 2
    if j ≥ k then langClosure imgs k else
    let prev := langExact imgs j
    let imgsA := imgs.toArray.map List.toArray
    let seen : Std.HashSet (List Nat) := Id.run do
      let mut s : Std.HashSet (List Nat) := {}
      for u in prev do
        let image := (u.toArray.flatMap fun a => imgsA[a]!)
        if image.size ≥ k then
          for i in [0:image.size - k + 1] do
            s := s.insert (image.extract i (i + k)).toList
      return s
    seen.toArray

def actualOverlapsM (imgsL : List (List Nat)) (g : Poly) (Lam : Array (Array Rat))
    (lo hi : Rat) (extra : Nat := 0) (stop : Nat := 9) : MemoM ActualOverlapResult := do
  let imgs := imgsL.toArray.map List.toArray
  let d := g.size-1
  let n := imgs.size
  let legal := legalPairs imgs
  let completeRet := exactReturnGenerators imgs Lam d
  let mut sample := #[0]
  let mut pairCoverage := false
  while !pairCoverage do
    sample := (sample.toList.flatMap fun a => imgsL[a]!).toArray
    pairCoverage := legal.all fun e => (List.range (sample.size-1)).any fun i =>
      (sample[i]!, sample[i+1]!) == e
  if stop == 1 then return ⟨#[], sample.size, 0, #[], #[], #[], false⟩
  let mut last : Array (Option (Array Rat)) := Array.replicate n none
  let mut pos := vzero d
  let mut translations : Array (Array Rat) := #[]
  let mut basis : Array (Array Rat) := #[]
  for a in sample do
    match last[a]! with
    | none => pure ()
    | some p =>
      let v := vsub pos p
      if !latticeContains basis v then
        translations := translations.push v
        basis := hnfBasis translations d
    last := last.set! a (some pos)
    pos := vadd pos Lam[a]!
  -- The complete edge relations must be in the span of these actual
  -- returns; pair coverage supplies every relation, rather than a cutoff.
  if stop == 2 then return ⟨translations, sample.size, 0, #[], #[], #[], false⟩
  if !(completeRet.all (latticeContains basis)) then
    return ⟨translations, 0, 0, #[], #[], #[], false⟩
  let minLen := Lam.foldl (fun s v => min s (polyInterval v lo hi).1) (polyInterval Lam[0]! lo hi).1
  let maxLen := Lam.foldl (fun s v => max s (polyInterval v lo hi).2) 0
  let maxReturn := translations.foldl (fun s v => max s (polyInterval v lo hi).2) 0
  let bound := (maxReturn+2*maxLen)/minLen
  let kx := (← get).kExtra
  let ks := (← get).kShrink
  let k := max 2 (bound.num.toNat / bound.den + 3 + extra + kx - ks)
  let language := langExact imgsL k
  if stop == 3 then return ⟨translations, k, language.size, #[], #[], #[], false⟩
  let gk := reprStr g.toList ++ "#" ++ ratS lo
  let valid (a b : Nat) (t : Poly) : MemoM Bool := do
    let s1 ← mSignK gk g (vsub Lam[a]! t) lo hi
    if s1 > 0 then return (← mSignK gk g (vadd Lam[b]! t) lo hi) > 0 else return false
  let key (a b : Nat) (t : Poly) := s!"{a},{b},{vecS t}"
  let mut ids : Std.HashMap String Nat := {}
  let mut rejected : Std.HashSet String := {}
  let mut nodes : Array (Nat × Nat × Poly) := #[]
  for v in translations do
    for word in language do
      let a := word.head!
      let mut p := vzero d
      for b in word do
        let t := vsub p v
        let kk := key a b t
        if !ids.contains kk && !rejected.contains kk then
          if (← valid a b t) then
            ids := ids.insert kk nodes.size
            nodes := nodes.push (a,b,t)
          else rejected := rejected.insert kk
        p := vadd p Lam[b]!
        if (← mSignK gk g (vsub (vsub p v) Lam[a]!) lo hi) > 0 then break
  if stop == 4 then return ⟨translations, k, language.size, nodes, #[], #[], false⟩
  let offsets : Array (Array Poly) := imgs.map fun w => Id.run do
    let mut p := vzero d
    let mut os := #[]
    for a in w do
      os := os.push p
      p := vadd p Lam[a]!
    return os
  let mut edges : Array (Array Nat) := #[]
  let mut head := 0
  while head < nodes.size do
    let (a,b,t) := nodes[head]!
    head := head+1
    let mut es := #[]
    for i in [0:imgs[a]!.size] do
      for j in [0:imgs[b]!.size] do
        let u := vadd (mulBeta g t) (vsub offsets[b]![j]! offsets[a]![i]!)
        let ai := imgs[a]![i]!
        let bj := imgs[b]![j]!
        if (← valid ai bj u) then
          let target := match ids[key ai bj u]? with
            | some z => z
            | none => nodes.size
          if target == nodes.size then
            ids := ids.insert (key ai bj u) target
            nodes := nodes.push (ai,bj,u)
          if !es.contains target then es := es.push target
    edges := edges.push es
  let mut good := nodes.map fun (a,b,t) => a == b && vIsZero t
  let mut changed := true
  while changed do
    changed := false
    for i in [0:nodes.size] do
      if !good[i]! && edges[i]!.any (fun j => good[j]!) then
        good := good.set! i true
        changed := true
  return ⟨translations, k, language.size, nodes, edges, good,
    !language.isEmpty && !nodes.isEmpty && edges.size == nodes.size⟩



def mGap (imgs : List (List Nat)) (g : Poly) (Lam : Array (Array Rat)) (lo hi : Rat) :
    MemoM (Option SpectralGapWitness) :=
  memoLookup (·.gaps) (fun m h => { m with gaps := h }) (keyOf imgs) fun _ =>
    findSpectralGap? imgs g Lam lo hi 4 16

-- some non-Perron factor of the characteristic polynomial has a root of modulus > 1
def hasExpandingExtraM (imgs : List (List Nat)) (g : Poly) : MemoM Bool := do
  let (_, facts) ← mFacts imgs
  let mut found := false
  for (f,_) in facts do
    let fm := f.map (· / f.back!)
    if fm != g then
      let c ← mClassify fm
      if c == "OUTSIDE" || ((c.startsWith "outside=" || c.startsWith "self-reciprocal") && !(containsText c "outside=0")) then
        found := true
  return found

def spectrumTail (text : String) : String :=
  match text.splitOn "SPECTRUM:" with
  | _ :: rest@(_ :: _) => "SPECTRUM:" ++ "SPECTRUM:".intercalate rest
  | _ => text


/-! ## Constant solutions of the density equation (exact, general lengths)

An absolutely continuous component has a matrix density `H(theta)` with
`H(theta) = beta^-1 B(theta) H(A theta) B(theta)^*` (Bufetov--Solomyak). Writing
`B(theta) = sum_t B_t e(-t theta)` with 0/1 matrices `B_t` grouped by exact offset `t`, a CONSTANT
solution `H_0` satisfies the linear equations
`sum_{t'-t=s} B_t H_0 B_{t'}^T = 0` for every offset difference `s != 0` and
`sum_t B_t H_0 B_t^T = beta H_0`.
These are linear over Q(beta); `constantDensityDim` is the exact dimension of the solution space over
Q(beta). Dimension 0 means no flat block of this kind (the Rudin--Shapiro mechanism is absent). -/
def constantDensityDim (imgs : List (List Nat)) : MemoM (Option Nat) := do
  match ← mPerron imgs with
  | none => return none
  | some (g,Lam,_,_) =>
    let n := imgs.length
    let d := g.size-1
    -- 0/1 matrices B_t grouped by exact offset t (index a*n+b)
    let mut byOff : Std.HashMap String (Array Rat × Array Int) := {}
    for b in [0:n] do
      let mut off := vzero d
      for a in imgs[b]! do
        let k := reprStr off.toList
        let (v, m) := byOff.getD k (off, Array.replicate (n*n) 0)
        byOff := byOff.insert k (v, m.set! (a*n+b) (m[a*n+b]! + 1))
        off := vadd off Lam[a]!
    let terms := byOff.toList.map (·.2)
    -- coefficient tensors per offset difference: C_s[(a,a'),(b,b')] = sum B_t[a][b] B_t'[a'][b']
    let mut coef : Std.HashMap String (Array Int) := {}
    for (t, Bt) in terms do
      for (t', Bt') in terms do
        let k := reprStr (vsub t' t).toList
        let mut c := coef.getD k (Array.replicate (n*n*n*n) 0)
        for a in [0:n] do
          for a' in [0:n] do
            for b in [0:n] do
              for b' in [0:n] do
                let v := Bt[a*n+b]! * Bt'[a'*n+b']!
                if v != 0 then
                  let idx := (a*n+a')*(n*n) + (b*n+b')
                  c := c.set! idx (c[idx]! + v)
        coef := coef.insert k c
    let nv := n*n*d
    let zeroKey := reprStr (vzero d).toList
    let mut rows : List (List Rat) := []
    for (k, c) in coef.toList do
      if k != zeroKey then
        for aa in [0:n*n] do
          for r in [0:d] do
            let mut row : Array Rat := Array.replicate nv 0
            for bb in [0:n*n] do
              row := row.set! (bb*d + r) (c[aa*(n*n)+bb]! : Rat)
            if row.any (· != 0) then rows := rows ++ [row.toList]
    -- sum_t B_t H B_t^T = beta H, coordinate by coordinate
    let c0 := coef.getD zeroKey (Array.replicate (n*n*n*n) 0)
    for aa in [0:n*n] do
      for r in [0:d] do
        let mut row : Array Rat := Array.replicate nv 0
        for bb in [0:n*n] do
          row := row.set! (bb*d + r) (row[bb*d+r]! + (c0[aa*(n*n)+bb]! : Rat))
        -- minus beta * H[aa]: (beta H)_r = sum_k mulBeta(e_k)_r H_k
        for k in [0:d] do
          let ek : Array Rat := (Array.range d).map fun i => if i == k then 1 else 0
          let img := mulBeta g ek
          row := row.set! (aa*d + k) (row[aa*d+k]! - img[r]!)
        rows := rows ++ [row.toList]
    let ns := nullspaceQ rows nv
    return some (ns.length / d)

def inspectFlat (args : List String) : IO Unit := do
  let imgs := (args[0]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
  match ((constantDensityDim imgs).run' {}) with
  | none => (← IO.getStdout).putStrLn "no Perron field"
  | some k => (← IO.getStdout).putStrLn s!"constant-density solution space over Q(beta): dimension {k} ({if k == 0 then "no flat block" else "flat candidate exists"})"

/-! ## Spectral-composition arguments and the rebuild check

`extractArgs` turns a seeded substitution into the exact arguments of its spectral composition:
the field (minimal polynomial of beta), the exact tile lengths, the exact child offsets in Z[beta]
(not decimals), the seed, and the return-lattice basis that carries the eigenvalue group.
`rebuildArgs` uses ONLY those arguments to reconstruct a seeded substitution and verifies every
exact equation it relies on (consecutive offsets differ by the tile length, the last offset plus
the last tile length is beta times the parent length). `roundTrip` requires the rebuilt
substitution and seed to equal the row's. -/
structure SpectralArgs where
  g : Poly
  lam : Array (Array Rat)
  children : Array (Array (Nat × Array Rat))
  seed : Nat
  returnBasis : Array (Array Rat)

def extractArgs (imgs : List (List Nat)) : MemoM (Option SpectralArgs) := do
  match ← mPerron imgs with
  | none => return none
  | some (g,Lam,_,_) =>
    let d := g.size-1
    let mut kids : Array (Array (Nat × Array Rat)) := #[]
    for b in [0:imgs.length] do
      let mut off := vzero d
      let mut row : Array (Nat × Array Rat) := #[]
      for a in imgs[b]! do
        row := row.push (a, off)
        off := vadd off Lam[a]!
      kids := kids.push row
    let gens := exactReturnGenerators (imgs.toArray.map List.toArray) Lam d
    return some ⟨g, Lam, kids, seedLetter imgs, hnfBasis gens d⟩

-- Reconstruct (images, seed) from the arguments alone; none if an exact equation fails.
def rebuildArgs (a : SpectralArgs) : Option (List (List Nat) × Nat) := do
  let d := a.g.size-1
  let mut imgs : Array (List Nat) := #[]
  for b in [0:a.children.size] do
    let row := a.children[b]!
    let mut expect := vzero d
    let mut word : List Nat := []
    for (c, off) in row do
      if off != expect then none else
      word := word ++ [c]
      expect := vadd expect a.lam[c]!
    if expect != mulBeta a.g a.lam[b]! then none else
    imgs := imgs.push word
  some (imgs.toList, a.seed)

def roundTrip (imgs : List (List Nat)) : MemoM (String × String) := do
  match ← extractArgs imgs with
  | none => return ("FAIL", "arguments could not be extracted (no Perron field)")
  | some a =>
    match rebuildArgs a with
    | none => return ("FAIL", "exact offset/eigenlength equation failed on rebuild")
    | some (imgs', seed') =>
      if imgs' == imgs && seed' == seedLetter imgs then
        return ("PASS", s!"rebuilt substitution and seed {seed'} equal the row; field {pstr a.g}; return basis {listS (a.returnBasis.toList.map vecS)}")
      return ("FAIL", s!"rebuilt {keyOf imgs'} seed {seed'} differs from the row")

def inspectArgs (args : List String) : IO Unit := do
  let imgs := (args[0]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
  let (r, _) := ((do
    let a ← extractArgs imgs
    let rt ← roundTrip imgs
    pure (a, rt)) : MemoM _).run {}
  let (oa, (st, msg)) := r
  let out ← IO.getStdout
  match oa with
  | none => out.putStrLn "no arguments (Perron field not established)"
  | some a =>
    out.putStrLn s!"field: minimal polynomial {pstr a.g}; seed letter {a.seed}"
    out.putStrLn s!"exact tile lengths (coefficients of 1,beta,..): {listS (a.lam.toList.map vecS)}"
    for b in [0:a.children.size] do
      out.putStrLn s!"children of {b}: {listS (a.children[b]!.toList.map fun (c,o) => s!"{c}@{vecS o}")}"
    out.putStrLn s!"return-lattice basis: {listS (a.returnBasis.toList.map vecS)}"
  out.putStrLn s!"ROUNDTRIP {st}: {msg}"


/-! ## Twisted sectors of a noncoincident flow

The symmetries of the substitution (letter permutations `p` with `p(sigma(a)) = sigma(p(a))`) act on
`Q^N` and commute with every offset matrix `B_t`. For a cyclic symmetry group generated by `P` of
order `m`, `Q^N` splits into the rational sectors `W_d = ker Phi_d(P)` for `d | m` (`W_1` is the
untwisted sector). On each sector the cocycle restricts to `k x k` matrices `X_t`, with
`B_t U = U X_t`. Checks back to the row: the sector dimensions add up to `N`, the sector bases form
an invertible matrix, and `P` commutes with each `B_t`; the sectors then reassemble the full cocycle.
Per sector: the exact dimension of constant solutions of the density equation (a.c. test) and
whether `rho(sum_t |X_t|) < beta` (then the sector has no atoms at all). The untwisted sector must
agree with the quotient substitution on the blocks (the Kronecker factor), whose overlap graph is
checked for coincidence. -/
def densityDimTerms (g : Poly) (k : Nat) (terms : Array (Array Rat × Array Rat)) : Nat := Id.run do
  let d := g.size-1
  let mut coef : Std.HashMap String (Array Rat) := {}
  for (t, Bt) in terms do
    for (t', Bt') in terms do
      let key := reprStr (vsub t' t).toList
      let mut c := coef.getD key (Array.replicate (k*k*k*k) 0)
      for a in [0:k] do
        for a' in [0:k] do
          for b in [0:k] do
            for b' in [0:k] do
              let v := Bt[a*k+b]! * Bt'[a'*k+b']!
              if v != 0 then
                let idx := (a*k+a')*(k*k) + (b*k+b')
                c := c.set! idx (c[idx]! + v)
      coef := coef.insert key c
  let nv := k*k*d
  let zeroKey := reprStr (vzero d).toList
  let mut rows : List (List Rat) := []
  for (key, c) in coef.toList do
    if key != zeroKey then
      for aa in [0:k*k] do
        for r in [0:d] do
          let mut row : Array Rat := Array.replicate nv 0
          for bb in [0:k*k] do
            row := row.set! (bb*d + r) c[aa*(k*k)+bb]!
          if row.any (· != 0) then rows := rows ++ [row.toList]
  let c0 := coef.getD zeroKey (Array.replicate (k*k*k*k) 0)
  for aa in [0:k*k] do
    for r in [0:d] do
      let mut row : Array Rat := Array.replicate nv 0
      for bb in [0:k*k] do
        row := row.set! (bb*d + r) (row[bb*d+r]! + c0[aa*(k*k)+bb]!)
      for kk in [0:d] do
        let ek : Array Rat := (Array.range d).map fun i => if i == kk then 1 else 0
        let img := mulBeta g ek
        row := row.set! (aa*d + kk) (row[aa*d+kk]! - img[r]!)
      rows := rows ++ [row.toList]
  return (nullspaceQ rows nv).length / d

-- symmetries of the substitution by constraint propagation (no enumeration of all letter maps)
def autExtend (imgs : Array (Array Nat)) (p0 : Array (Option Nat)) (queue0 : List Nat) :
    Option (Array (Option Nat)) := Id.run do
  let mut p := p0
  let mut queue := queue0
  while !queue.isEmpty do
    match queue with
    | [] => pure ()
    | a :: rest =>
      queue := rest
      let b := (p[a]!).getD 0
      if imgs[a]!.size != imgs[b]!.size then return none
      for i in [0:imgs[a]!.size] do
        let c := imgs[a]![i]!
        let e := imgs[b]![i]!
        match p[c]! with
        | some x => if x != e then return none
        | none =>
          p := p.set! c (some e)
          queue := c :: queue
  return some p

partial def autSearch (imgs : Array (Array Nat)) (p : Array (Option Nat)) : List (Array Nat) :=
  match (List.range imgs.size).find? fun a => (p[a]!).isNone with
  | none =>
    let q := p.map fun x => x.getD 0
    if (List.range imgs.size).all (fun a => (List.range imgs.size).all fun b => a == b || q[a]! != q[b]!) then [q] else []
  | some u =>
    (List.range imgs.size).flatMap fun v =>
      if p.any (fun x => x == some v) then [] else
        match autExtend imgs (p.set! u (some v)) [u] with
        | none => []
        | some p' => autSearch imgs p'

def autPerms (imgs : List (List Nat)) : List (Array Nat) :=
  let arr := imgs.toArray.map List.toArray
  autSearch arr (Array.replicate arr.size none)

def permOrder (p : Array Nat) : Nat := Id.run do
  let n := p.size
  let mut q := p
  let mut r := 1
  while !((List.range n).all fun i => q[i]! == i) && r ≤ 64 do
    q := (Array.range n).map fun i => p[q[i]!]!
    r := r + 1
  return r

partial def cycloPoly (d : Nat) : Poly :=
  let xd : Poly := (Array.range (d+1)).map fun i => if i == d then (1 : Rat) else if i == 0 then -1 else 0
  let den := (List.range d).filter (fun e => e ≥ 1 && d % e == 0) |>.foldl (fun acc e => pmul acc (cycloPoly e)) #[(1 : Rat)]
  (pdivmod xd den).1

def matPolyQ (c : Poly) (P : Array (Array Rat)) : Array (Array Rat) := Id.run do
  let n := P.size
  let mut acc : Array (Array Rat) := (Array.range n).map fun _ => Array.replicate n 0
  let mut pw : Array (Array Rat) := (Array.range n).map fun i => (Array.range n).map fun j => if i == j then (1 : Rat) else 0
  for i in [0:c.size] do
    acc := (Array.range n).map fun a => (Array.range n).map fun b => acc[a]![b]! + c[i]! * pw[a]![b]!
    pw := (Array.range n).map fun a => (Array.range n).map fun b => (List.range n).foldl (fun s k => s + pw[a]![k]! * P[k]![b]!) 0
  return acc

def transposeQ (A : Array (Array Rat)) : Array (Array Rat) :=
  if A.size == 0 then #[] else (Array.range A[0]!.size).map fun j => (Array.range A.size).map fun i => A[i]![j]!

def mulQ (A B : Array (Array Rat)) : Array (Array Rat) :=
  (Array.range A.size).map fun i => (Array.range B[0]!.size).map fun j =>
    (List.range B.size).foldl (fun s k => s + A[i]![k]! * B[k]![j]!) 0

-- quotient substitution on blocks of letters with equal length and equal block-image words
def blockPartition (imgs : List (List Nat)) (Lam : Array (Array Rat)) : Array Nat := Id.run do
  let n := imgs.length
  let mut blk : Array Nat := Array.replicate n 0
  let mut ids : Std.HashMap String Nat := {}
  for a in [0:n] do
    let k := reprStr Lam[a]!.toList
    match ids[k]? with
    | some i => blk := blk.set! a i
    | none => ids := ids.insert k ids.size; blk := blk.set! a (ids.size - 1)
  for _ in [0:n+1] do
    let mut ids2 : Std.HashMap String Nat := {}
    let mut nb : Array Nat := Array.replicate n 0
    for a in [0:n] do
      let k := s!"{blk[a]!}|{(imgs[a]!).map fun c => blk[c]!}"
      match ids2[k]? with
      | some i => nb := nb.set! a i
      | none => ids2 := ids2.insert k ids2.size; nb := nb.set! a (ids2.size - 1)
    blk := nb
  return blk

def sectorAnalysis (imgs : List (List Nat)) : MemoM (Bool × String) := do
  match ← mPerron imgs with
  | none => return (false, "sectors: no Perron field")
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let d := g.size-1
    let auts := autPerms imgs
    let m := auts.length
    let some gen := auts.find? (fun p => permOrder p == m)
      | return (false, s!"sectors: symmetry group of order {m} is not cyclic (not handled)")
    -- offset matrices
    let mut byOff : Std.HashMap String (Array Rat × Array Rat) := {}
    for b in [0:n] do
      let mut off := vzero d
      for a in imgs[b]! do
        let k := reprStr off.toList
        let (v, mt) := byOff.getD k (off, Array.replicate (n*n) 0)
        byOff := byOff.insert k (v, mt.set! (a*n+b) (mt[a*n+b]! + 1))
        off := vadd off Lam[a]!
    let terms := byOff.toList.map (·.2)
    let toMat (v : Array Rat) : Array (Array Rat) := (Array.range n).map fun i => (Array.range n).map fun j => v[i*n+j]!
    -- permutation matrix P: e_b -> e_{gen b}
    let P : Array (Array Rat) := (Array.range n).map fun i => (Array.range n).map fun j => if gen[j]! == i then (1 : Rat) else 0
    let commute := terms.all fun (_, v) => mulQ (toMat v) P == mulQ P (toMat v)
    -- sectors
    -- index of the return module in the length module (atoms live at the dual of the return module)
    let retB := hnfBasis (exactReturnGenerators (imgs.toArray.map List.toArray) Lam d) d
    let lenB := hnfBasis Lam d
    let indexOne : Bool :=
      retB.size == d && lenB.size == d &&
        (let a := detM retB
         let b := detM lenB
         b != 0 && (if a / b < 0 then -(a / b) else a / b) == 1)
    let divisors := (List.range (m+1)).filter fun e => e ≥ 1 && m % e == 0
    let mut report : List String := []
    let mut dimSum := 0
    let mut allBasis : List (List Rat) := []
    let mut allDecided := true
    for e in divisors do
      let Phi := matPolyQ (cycloPoly e) P
      let ns := nullspaceQ (Phi.toList.map (·.toList)) n
      if ns.length == 0 then continue
      dimSum := dimSum + ns.length
      allBasis := allBasis ++ ns
      let k := ns.length
      let U : Array (Array Rat) := transposeQ (ns.toArray.map (·.toArray))   -- n x k
      let Ut := transposeQ U
      match invQ (mulQ Ut U) with
      | none => report := report ++ [s!"Phi_{e}: basis not independent"]; allDecided := false
      | some G =>
        let X (v : Array Rat) := mulQ G (mulQ Ut (mulQ (toMat v) U))
        let secTerms : Array (Array Rat × Array Rat) := terms.toArray.map fun (t, v) => (t, (X v).foldl (· ++ ·) #[])
        let dens := if k ≤ 8 then densityDimTerms g k secTerms else 1000
        let MW : Array (Array Rat) := (Array.range k).map fun i => (Array.range k).map fun j =>
          secTerms.foldl (fun s (_, xv) => s + xv[i*k+j]!) 0
        let rhoW := radiusHi (charpoly MW)
        let strict := rhoW + (1 : Rat)/1000000000 < lo
        let triv := e == 1
        if !triv && !(strict && dens == 0 && indexOne) then allDecided := false
        report := report ++ [s!"Phi_{e} (dim {k}): constant-density dim {dens}; rho(M restricted to the sector) {if strict then "< beta: no atoms (atoms can only sit at the dual of the return module, where the cocycle tends to M restricted to the sector)" else "= beta: atoms not excluded"}"]
    let invOk := (invQ (allBasis.toArray.map fun v => v.toArray)).isSome
    let rebuilt := dimSum == n && invOk && commute
    -- Kronecker factor: block quotient must itself have overlap coincidence
    let blk := blockPartition imgs Lam
    let nb := (blk.foldl max 0) + 1
    let reps := (List.range nb).map fun b => ((List.range n).find? fun a => blk[a]! == b).getD 0
    let qimgs : List (List Nat) := reps.map fun a => (imgs[a]!).map fun c => blk[c]!
    let factorOk ← (do
      match ← mPerron qimgs with
      | none => pure false
      | some (qg, qLam, qlo, qhi) =>
        if (← mPisot qg) != some true then pure false
        else
          let r ← actualOverlapsM qimgs qg qLam qlo qhi
          pure (r.complete && r.reachesCoincidence.all id))
    return (rebuilt && factorOk && allDecided,
      s!"symmetry group order {m}, sectors {"; ".intercalate report}; reassembly check (dimensions add to {n}, bases invertible, P commutes with every B_t): {if rebuilt then "PASS" else "FAIL"}; Kronecker factor {listS (qimgs.map fun w => keyOf [w])} overlap coincidence: {if factorOk then "PASS" else "FAIL"}")

/-! ## Fibre sectors from the overlap groupoid (no letter symmetry needed)

The two sheets over the Kronecker factor are the noncoincident overlaps `(a, b, t)`: tile `a` starting
at 0, tile `b` starting at `t`, overlapping, never reaching a coincidence. The recurrent (terminal)
part `T` of these nodes carries the pair substitution: node `s = (a,b,t)` has child nodes
`(a_i, b_j, beta t + o_b(j) - o_a(i))` with the reference point at the MIDPOINT of the two starts, so
the child's phase offset is `(o_a(i) + o_b(j))/2`, symmetric in the two tiles. The swap
`(a,b,t) -> (b,a,-t)` is then an exact symmetry of this pair cocycle. Its odd sector is the cocycle of
the fibre difference `F_w(T) - F_w(T')`, which is the part of the spectrum orthogonal to the
Kronecker factor. The same exact tests are run on it: constant-density dimension (a.c. part) and the
spectral radius of the cocycle at `theta = 0` restricted to the odd sector against `beta` (atoms only
sit at the dual of the return module, which contains every phase offset here iff checked below). -/
def echelonZ (gens : Array (Array Int)) (N : Nat) : Array (Array Int) := Id.run do
  let mut rows := gens
  let mut out : Array (Array Int) := #[]
  for j in [0:N] do
    let mut piv : Option (Array Int) := none
    let mut others : Array (Array Int) := #[]
    for r in rows do
      if r[j]! == 0 then others := others.push r
      else
        match piv with
        | none => piv := some r
        | some p =>
          let mut a := p
          let mut b := r
          while b[j]! != 0 do
            let q := a[j]! / b[j]!
            let t := (Array.range N).map fun c => a[c]! - q * b[c]!
            a := b
            b := t
          piv := some a
          others := others.push b
    match piv with
    | some p => out := out.push (if p[j]! < 0 then p.map (- ·) else p)
    | none => pure ()
    rows := others.filter fun r => r.any (· != 0)
  return out

-- canonical coset representative of `n` modulo the lattice with echelon basis `ech` (pivots ascending)
def reduceMod (ech : Array (Array Int)) (n : Array Int) (N : Nat) : Array Int := Id.run do
  let mut v := n
  for b in ech do
    let mut j := 0
    while j < N && b[j]! == 0 do j := j + 1
    if j < N then
      let q := Int.fdiv v[j]! b[j]!
      if q != 0 then v := (Array.range N).map fun c => v[c]! - q * b[c]!
  return v

/-! ## Atoms at the dual of a return module of index above one

Atoms of the sector can only sit at phases `theta` in the dual of the return module `R`. The cocycle
is periodic in theta modulo the dual of the offset lattice `L2` (here half the length module, because
the pair offsets are midpoints), so the relevant phases form the finite set of characters of
`G = L2 / R`, and the dilation acts on them through multiplication by beta on `G`. Fourier-transforming
over `G` turns the family of twisted cocycles into ONE rational matrix on `k x |G|` states,
`Z[(r, beta g + t), (s, g)] += X_t[r][s]`. If some power satisfies `||Z^m||_inf < lo^m` then
`rho(Z) < beta` and the sector has no atoms at any phase. -/
def coordsIn (basis : Array (Array Rat)) (v : Array Rat) : Option (Array Int) :=
  let d := basis.size
  let rows : List (List Rat) := (List.range v.size).map fun j => (List.range d).map fun i => basis[i]![j]!
  match solveLinQ rows v.toList d with
  | none => none
  | some x =>
    if x.all (fun q => q.den == 1) then some (x.toArray.map fun q => q.num) else none

def contractsOnCover (g : Poly) (lo : Rat) (k : Nat) (secTerms : Array (Array Rat × Array Rat))
    (retB lenB : Array (Array Rat)) : Bool × String := Id.run do
  let d := g.size - 1
  let L2 : Array (Array Rat) := lenB.map fun v => v.map (· / 2)
  let some retC := (retB.map (coordsIn L2)).foldl (fun (acc : Option (Array (Array Int))) o =>
      match acc, o with
      | some a, some c => some (a.push c)
      | _, _ => none) (some #[])
    | return (false, "return module not contained in the half length lattice")
  let ech := echelonZ retC d
  let red (c : Array Int) : Array Int := reduceMod ech c d
  let valueOf (c : Array Int) : Array Rat :=
    (Array.range d).map fun j => (List.range d).foldl (fun (s : Rat) i => s + ((c[i]! : Int) : Rat) * L2[i]![j]!) (0 : Rat)
  -- cosets of R in L2 by closure under the basis vectors
  let mut cosets : Array (Array Int) := #[red (Array.replicate d 0)]
  let mut idx : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert (reprStr cosets[0]!.toList) 0
  let mut head := 0
  while head < cosets.size && cosets.size ≤ 400 do
    let c := cosets[head]!
    head := head + 1
    for i in [0:d] do
      let c2 := red ((Array.range d).map fun j => if j == i then c[j]! + 1 else c[j]!)
      let key := reprStr c2.toList
      if !idx.contains key then
        idx := idx.insert key cosets.size
        cosets := cosets.push c2
  let nG := cosets.size
  if nG > 400 then return (false, s!"cover group too large ({nG})")
  let n := k * nG
  -- beta acting on cosets
  let mut betaMap : Array Nat := Array.replicate nG 0
  for gi in [0:nG] do
    let some c := coordsIn L2 (mulBeta g (valueOf cosets[gi]!))
      | return (false, "beta does not preserve the half length lattice")
    betaMap := betaMap.set! gi (idx.getD (reprStr (red c).toList) 0)
  let mut Z : Array (Array Rat) := Array.replicate n (Array.replicate n 0)
  for (t, xt) in secTerms do
    let some ct := coordsIn L2 t | return (false, "an offset is not in the half length lattice")
    let ctr := red ct
    for gi in [0:nG] do
      let tgt := idx.getD (reprStr (red ((Array.range d).map fun j => cosets[betaMap[gi]!]![j]! + ctr[j]!)).toList) 0
      for r in [0:k] do
        for s in [0:k] do
          let x := xt[r*k+s]!
          if x != 0 then
            Z := Z.set! (r*nG+tgt) (Z[r*nG+tgt]!.set! (s*nG+gi) (Z[r*nG+tgt]![s*nG+gi]! + x))
  -- exact powers by squaring; rho(Z) < lo as soon as ||Z^m||_inf < lo^m
  let mut P : Array (Array Rat) := Z
  let mut m := 1
  for _ in [0:7] do
    let norm := P.foldl (fun mx row => max mx (row.foldl (fun s q => s + ratAbs q) 0)) 0
    if norm < rpow lo m then return (true, s!"cover of {nG} phases, ||Z^{m}||_inf = {ratS norm} < beta^{m}")
    P := (Array.range n).map fun i => (Array.range n).map fun j =>
      (List.range n).foldl (fun (s : Rat) l => let x : Rat := P[i]![l]!; if x == 0 then s else s + x * (P[l]![j]! : Rat)) (0 : Rat)
    m := m * 2
  return (false, s!"cover of {nG} phases: no power up to {m} is below beta^m")

def pairSectorAnalysis (imgs : List (List Nat)) : MemoM (Bool × String) := do
  match ← mPerron imgs with
  | none => return (false, "pair sectors: no Perron field")
  | some (g,Lam,lo,hi) =>
    let ov ← actualOverlapsM imgs g Lam lo hi
    if !ov.complete then return (false, "pair sectors: overlap graph incomplete")
    let d := g.size-1
    let nn := ov.nodes.size
    let bad := (List.range nn).filter fun i => !ov.reachesCoincidence[i]!
    if bad.isEmpty then return (false, "pair sectors: no noncoincident nodes")
    -- reachability among bad nodes, terminal strongly connected components
    let mut reach : Array (Array Bool) := Array.replicate nn (Array.replicate nn false)
    for s in bad do
      let mut seen : Array Bool := Array.replicate nn false
      seen := seen.set! s true
      let mut stack : List Nat := [s]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for v in ov.edges[u]! do
            if !seen[v]! then
              seen := seen.set! v true
              stack := v :: stack
      reach := reach.set! s seen
    let terminal := bad.filter fun s => bad.all fun w => !reach[s]![w]! || reach[w]![s]!
    if terminal.isEmpty then return (false, "pair sectors: no terminal class")
    let keyOf3 (a b : Nat) (t : Array Rat) := s!"{a},{b},{vecS t}"
    -- the graph lists each overlap in ONE orientation (first tile starts first); the fibre difference
    -- changes sign under reorientation, so the node set is closed under the swap (a,b,t) -> (b,a,-t)
    let mut tnodes : Array (Nat × Nat × Array Rat) := #[]
    let mut tidx : Std.HashMap String Nat := {}
    for s in terminal do
      let (a,b,t) := ov.nodes[s]!
      for (x,y,u) in [(a,b,t), (b,a,vneg t)] do
        if !tidx.contains (keyOf3 x y u) then
          tidx := tidx.insert (keyOf3 x y u) tnodes.size
          tnodes := tnodes.push (x,y,u)
    let nt := tnodes.size
    let mut swap : Array Nat := Array.replicate nt 0
    for si in [0:nt] do
      let (a,b,t) := tnodes[si]!
      swap := swap.set! si (tidx.getD (keyOf3 b a (vneg t)) 0)
    -- pair cocycle terms grouped by exact midpoint offset
    let offsets : Array (Array (Array Rat)) := (imgs.toArray.map List.toArray).map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let half (v : Array Rat) : Array Rat := v.map (· / 2)
    let validPair (a b : Nat) (t : Poly) : Bool :=
      fieldSign g (vsub Lam[a]! t) lo hi > 0 && fieldSign g (vadd Lam[b]! t) lo hi > 0
    let mut byOff : Std.HashMap String (Array Rat × Array Rat) := {}
    for si in [0:nt] do
      let (a,b,t) := tnodes[si]!
      for i in [0:(imgs[a]!).length] do
        for j in [0:(imgs[b]!).length] do
          let u := vadd (mulBeta g t) (vsub offsets[b]![j]! offsets[a]![i]!)
          let ai := (imgs[a]!)[i]!
          let bj := (imgs[b]!)[j]!
          if validPair ai bj u then
            match tidx[keyOf3 ai bj u]? with
            | none => pure ()
            | some ri =>
              let o := half (vadd offsets[a]![i]! offsets[b]![j]!)
              let k := reprStr o.toList
              let (v, m) := byOff.getD k (o, Array.replicate (nt*nt) 0)
              byOff := byOff.insert k (v, m.set! (ri*nt+si) (m[ri*nt+si]! + 1))
    let terms := byOff.toList.map (·.2)
    let toMat (v : Array Rat) : Array (Array Rat) := (Array.range nt).map fun i => (Array.range nt).map fun j => v[i*nt+j]!
    let S : Array (Array Rat) := (Array.range nt).map fun i => (Array.range nt).map fun j => if swap[j]! == i then (1 : Rat) else 0
    let commute := terms.all fun (_, v) => mulQ (toMat v) S == mulQ S (toMat v)
    -- every phase offset must lie in the return module (so atoms can only sit where phases tend to 1)
    let retB := hnfBasis (exactReturnGenerators (imgs.toArray.map List.toArray) Lam d) d
    -- the midpoint reference differs from the reference at tile a by the coboundary diag(e(theta t/2)), which
    -- does not change growth; with the reference at tile a every offset lies in the length module L, so atoms
    -- can only sit at the dual of the return module when L = R (index one)
    let lenB := hnfBasis Lam d
    let offsetsInReturn : Bool :=
      retB.size == d && lenB.size == d &&
        (let a := detM retB
         let b := detM lenB
         b != 0 && (if a / b < 0 then -(a / b) else a / b) == 1)
    let mut report : List String := []
    let mut dimSum := 0
    let mut allBasis : List (List Rat) := []
    let mut oddDecided := false
    for e in [1, 2] do
      let Phi := matPolyQ (cycloPoly e) S
      let ns := nullspaceQ (Phi.toList.map (·.toList)) nt
      if ns.length == 0 then continue
      dimSum := dimSum + ns.length
      allBasis := allBasis ++ ns
      let k := ns.length
      let U : Array (Array Rat) := transposeQ (ns.toArray.map (·.toArray))
      let Ut := transposeQ U
      match invQ (mulQ Ut U) with
      | none => report := report ++ [s!"sector {e}: basis not independent"]
      | some G =>
        let X (v : Array Rat) := mulQ G (mulQ Ut (mulQ (toMat v) U))
        let secTerms : Array (Array Rat × Array Rat) := terms.toArray.map fun (t, v) => (t, (X v).foldl (· ++ ·) #[])
        let dens := if k ≤ 16 then densityDimTerms g k secTerms else 1000
        let MW : Array (Array Rat) := (Array.range k).map fun i => (Array.range k).map fun j =>
          secTerms.foldl (fun s (_, xv) => s + xv[i*k+j]!) 0
        let rhoW := radiusHi (charpoly MW)
        let strict := rhoW + (1 : Rat)/1000000000 < lo
        let mut coverMsg := ""
        if e == 2 && strict && dens == 0 && offsetsInReturn then oddDecided := true
        else if e == 2 && strict && dens == 0 then
          let (okc, mc) := contractsOnCover g lo k secTerms retB lenB
          coverMsg := "; " ++ mc
          if okc then oddDecided := true
        report := report ++ [s!"{if e == 1 then "swap-even" else "swap-odd (fibre difference)"} sector (dim {k}): constant-density dim {dens}; rho(M restricted) {if strict then "< beta: no atoms" else "= beta: atoms not excluded"}{coverMsg}"]
    let invOk := (invQ (allBasis.toArray.map fun v => v.toArray)).isSome
    let rebuilt := dimSum == nt && invOk && commute
    return (rebuilt && oddDecided,
      s!"fibre from the overlap groupoid: {nt} recurrent noncoincident nodes; {"; ".intercalate report}; return module equals the length module (index one): {if offsetsInReturn then "yes" else "NO"}; reassembly check (dimensions add to {nt}, bases invertible, swap commutes with the pair cocycle): {if rebuilt then "PASS" else "FAIL"}")

-- Try the substitution itself and its 2- and 3-block presentations (same flow, more letters): the
-- fibre of a noncoincident flow becomes a letter symmetry in some presentation.
def sectorAnalysisAny (imgs : List (List Nat)) : MemoM (Bool × String) := do
  let mut tried : List String := []
  let mut firstMsg := ""
  for k in [1:4] do
    let pres? : Option (List (List Nat)) :=
      if k == 1 then some imgs
      else (wordContextModel? imgs k).map fun mdl => mdl.images.toList.map (·.toList)
    match pres? with
    | none => tried := tried ++ [s!"{k}-block: no presentation"]
    | some im =>
      if im.length > 20 then tried := tried ++ [s!"{k}-block: {im.length} letters (too many)"]
      else if !(primitive (incMat im.length im)) then tried := tried ++ [s!"{k}-block: not primitive"]
      else
        let (ok, msg) ← sectorAnalysis im
        tried := tried ++ [s!"{k}-block: {im.length} letters, symmetry order {(autPerms im).length}"]
        if firstMsg == "" then firstMsg := s!"[{k}-block presentation, {im.length} letters] {msg}"
        if ok then return (true, s!"[{k}-block presentation, {im.length} letters] {msg}")
  let (ok2, msg2) ← pairSectorAnalysis imgs
  if ok2 then return (true, msg2)
  return (false, firstMsg ++ " || tried " ++ "; ".intercalate tried ++ " || pair route: " ++ msg2)


def inspectSectors (args : List String) : IO Unit := do
  let imgs := (args[0]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
  let (ok, s) := (sectorAnalysisAny imgs).run' {}
  (← IO.getStdout).putStrLn s!"{if ok then "DECIDED" else "NOT DECIDED"}: {s}"

-- Legality of a seeded substitution as a flow: the incidence matrix must be primitive and the hull
-- aperiodic. A periodic hull has bounded factor complexity (Morse--Hedlund: p(n) <= n for some n); the
-- witness is that n together with the factor count and the factors themselves.
def illegalWitness? (imgs : List (List Nat)) : Option String := Id.run do
  let n := imgs.length
  if !(imgs.all fun w => !w.isEmpty && w.all (· < n)) then
    return some "ILLEGAL: an image is empty or uses a letter outside the alphabet"
  if !primitive (incMat n imgs) then
    return some "ILLEGAL: the incidence matrix is not primitive (no power of it is positive), so there is no primitive substitution flow"
  -- a primitive aperiodic substitution has bounded powers in its language (finite critical exponent);
  -- a legal word of length L with period q <= L/50 therefore forces a periodic language
  let a := seedLetter imgs
  let mut w : Array Nat := #[a]
  let mut it := 0
  while w.size < 20000 && it < 80 do
    w := w.flatMap fun x => (imgs[x]!).toArray
    it := it + 1
  -- smallest period of w by the failure function (KMP)
  let L := w.size
  let mut fail : Array Nat := Array.replicate L 0
  let mut k := 0
  for i in [1:L] do
    while k > 0 && w[i]! != w[k]! do k := fail[k-1]!
    if w[i]! == w[k]! then k := k + 1
    fail := fail.set! i k
  let q := L - fail[L-1]!
  if q * 50 ≤ L then
    return some s!"ILLEGAL: the language is periodic: the legal word sigma^{it}({a}) of length {L} has period {q} (exponent {L / q} exceeds 50, impossible in a primitive aperiodic substitution), so the hull is a finite set of periodic orbits and the tiling flow is not a minimal aperiodic tiling flow"
  return none

-- Cheap prediction of the verdict family from invariants that cost almost nothing (the exact Pisot
-- test, the factor classes of the characteristic polynomial, equal image lengths). Every run compares
-- the prediction with the expensive answer; a miss is printed with the features, so the cheap rule can
-- be extended until it covers the misses and the expensive stages can be skipped.
def predictFamily (imgs : List (List Nat)) : MemoM (String × String) := do
  match ← mPerron imgs with
  | none => return ("UNKNOWN", "no Perron field")
  | some (g,_,_,_) =>
    let const := imgs.all fun w => w.length == imgs[0]!.length
    let (_, facts) ← mFacts imgs
    let mut neutral := false
    for (f,_) in facts do
      if f.size == 2 && (f[0]! == 0 || ratAbs f[0]! == 1) then neutral := true
      else
        let c ← mClassify (f.map (· / f.back!))
        if containsText c "on-circle=2" || containsText c "ON" || containsText c "contains -1" then neutral := true
    let pis ← mPisot g
    let feat := s!"const={const} pisot={pis} neutralRoot={neutral} degree={g.size-1}"
    if pis == some false then return ("NONPISOT", feat)
    if const then return ("CONST", feat)
    if !neutral then return ("PP", feat)
    return ("NEEDS-GRAPH", feat)

def familyOf (tag : String) : String :=
  if tag == "NONPISOT" then "NONPISOT" else if tag.startsWith "CONST" then "CONST"
  else if tag.endsWith "-PP" then "PP" else if tag.endsWith "-NC" then "NC" else tag

-- the equal-unit refinement of an integer-beta record: refined alphabet size, its constant image length
-- and the column number versus the height, read from the record text
def refinementInfo (text : String) : String :=
  match text.splitOn "refined substitution=" with
  | _ :: rest :: _ =>
    let body := (rest.splitOn "; internal").headD ""
    let letters := (body.splitOn "], [").length
    let colPart := match text.splitOn "column number=" with
      | _ :: r :: _ => (r.splitOn ".").headD ""
      | _ => "?"
    let htPart := match text.splitOn "refined height=" with
      | _ :: r :: _ => (r.splitOn ",").headD ""
      | _ => "?"
    s!"REFINEMENT letters={letters} height={htPart} columnNumber={colPart}"
  | _ => "REFINEMENT n/a"

-- The mechanism of noncoincidence, checked on the row: the terminal strongly connected core of the
-- noncoincident nodes of the actual overlap graph has adjacency spectral radius exactly beta (a positive
-- eigenvector of eigenvalue beta on pairs that never coincide: an invariant self-joining over the
-- Kronecker factor). Returns (holds, description).
def coreRadiusCheck (imgs : List (List Nat)) : MemoM (Bool × String) := do
  match ← mPerron imgs with
  | none => return (false, "no Perron field")
  | some (g,Lam,lo,hi) =>
    let ov ← actualOverlapsM imgs g Lam lo hi
    let nn := ov.nodes.size
    let bad := (List.range nn).filter fun i => !ov.reachesCoincidence[i]!
    if bad.isEmpty then return (false, "no noncoincident node")
    let mut reach : Array (Array Bool) := Array.replicate nn (Array.replicate nn false)
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nn false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for v in ov.edges[u]! do
            if !seen[v]! then
              seen := seen.set! v true
              stack := v :: stack
      reach := reach.set! s0 seen
    let core := bad.filter fun s0 => bad.all fun w => !reach[s0]![w]! || reach[w]![s0]!
    let nc := core.length
    let adj : Array (Array Rat) := (Array.range nc).map fun i => (Array.range nc).map fun j =>
      if (ov.edges[core[i]!]!).contains core[j]! then (1 : Rat) else 0
    let rad := radiusHi (charpoly adj)
    -- beta is a root of the Perron factor g inside (lo, hi): rad equals beta iff g(rad) has the sign pattern of the bracket
    let eq := rad ≥ lo - (1 : Rat)/10^6 && rad ≤ hi + (1 : Rat)/10^6
    -- adjacency with multiplicities: every valid child pair (i, j) is one unit of mass
    let imgsA := imgs.toArray.map List.toArray
    let offs : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero (g.size - 1)
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let mut nodeId : Std.HashMap String Nat := {}
    for i in [0:nn] do
      let (a, b, t) := ov.nodes[i]!
      nodeId := nodeId.insert s!"{a},{b},{vecS t}" i
    let coreIdx : Std.HashMap Nat Nat := core.zipIdx.foldl (fun (m : Std.HashMap Nat Nat) (v, i) => m.insert v i) {}
    let mut multAdj : Array (Array Rat) := Array.replicate nc (Array.replicate nc 0)
    for i in [0:nc] do
      let (a, b, t) := ov.nodes[core[i]!]!
      for x in [0:(imgsA[a]!).size] do
        for y in [0:(imgsA[b]!).size] do
          let u := vadd (mulBeta g t) (vsub offs[b]![y]! offs[a]![x]!)
          let ai := (imgsA[a]!)[x]!
          let bj := (imgsA[b]!)[y]!
          match nodeId[s!"{ai},{bj},{vecS u}"]? with
          | some tgt =>
            match coreIdx[tgt]? with
            | some j => multAdj := multAdj.set! i (multAdj[i]!.set! j (multAdj[i]![j]! + 1))
            | none => pure ()
          | none => pure ()
    let radM := radiusHi (charpoly multAdj)
    let eqM := radM ≥ lo - (1 : Rat)/10^6 && radM ≤ hi + (1 : Rat)/10^6
    let outDegs := (Array.range nc).map fun i => multAdj[i]!.foldl (· + ·) (0 : Rat)
    let minOut := outDegs.foldl (fun m q => min m q) (outDegs[0]!)
    let maxOut := outDegs.foldl (fun m q => max m q) (outDegs[0]!)
    return (eqM, s!"terminal core of {nc} nodes, out-degree with multiplicity {ratS minOut}..{ratS maxOut}, spectral radius {ratDec radM 6} {if eqM then "= beta" else "!= beta"} ({ratDec ((lo+hi)/2) 6}); without multiplicity {ratDec rad 6}")

def answerRowM (imgs : List (List Nat)) : MemoM (String × String × String) := do
  let (tag, text) ← mRecord imgs
  match ← mPerron imgs with
  | none => return (tag, "OPEN", "Perron field not established")
  | some (g,Lam,lo,hi) =>
    let flatDim ← constantDensityDim imgs
    let flatS := match flatDim with
      | some 0 => "no constant solution of the density equation (flat-block free)"
      | some k => s!"constant-density solution space has dimension {k} (flat candidate)"
      | none => "flat test unavailable"
    if tag.startsWith "CONST" then
      return (tag, "COMPLETE", spectrumTail text ++ "; " ++ flatS)
    if tag.startsWith "INTBETA" && tag.endsWith "-PP" then
      return (tag, "COMPLETE", "pure point (equal-unit refinement, exact): " ++ refinementInfo text ++ "; " ++ spectrumTail text ++ "; " ++ flatS)
    if tag == "NONPISOT" then
      match ← mGap imgs g Lam lo hi with
      | some w =>
        return (tag, "COMPLETE", "delta_0 + singular continuous; no other eigenvalue (beta not Pisot); " ++ spectralGapText w ++ "; " ++ flatS)
      | none =>
        if flatDim == some 0 then
          return (tag, "COMPLETE", "delta_0 + singular continuous; no other eigenvalue (beta not Pisot); no absolutely continuous part by the flat-block rule: an a.c. component needs a constant solution of the density equation, and " ++ flatS)
        return (tag, "OPEN", "non-Pisot: no nonzero eigenvalue; a flat block is possible: " ++ flatS)
    if tag.startsWith "INTBETA" && tag.endsWith "-NC" then
      return (tag, "COMPLETE", "mixed (equal-unit refinement, exact fibre and Berlinkov-Solomyak test): " ++ refinementInfo text ++ "; " ++ spectrumTail text ++ "; " ++ flatS)
    let extra ← hasExpandingExtraM imgs g
    if tag.endsWith "-PP" then
      if (← mPisot g) != some true then return (tag, "OPEN", "exact Pisot check failed")
      let r ← actualOverlapsM imgs g Lam lo hi
      if r.complete && r.reachesCoincidence.all id then
        return (tag, "COMPLETE", "pure point; overlap coincidence from the actual-overlap graph (" ++ s!"{r.nodes.size}" ++ " nodes, complete)" ++ (if extra then "; M has an extra expanding root" else "") ++ "; " ++ spectrumTail text ++ "; " ++ flatS)
      -- the record said pure point but the actual overlap graph has noncoincident nodes: the graph is the
      -- authority (it is built from the actual return translations), so the flow is noncoincident
      if r.complete then
        let (secOk, rep) ← sectorAnalysisAny imgs
        if secOk then
          return ("PISOT-NC", "COMPLETE", s!"mixed: pure point (Kronecker factor) + singular continuous (twisted sectors: no atoms, no a.c. part); the record claimed pure point but the actual overlap graph has {(r.reachesCoincidence.filter (! ·)).size} noncoincident nodes, which is authoritative; " ++ rep ++ "; " ++ spectrumTail text)
        return ("PISOT-NC", "OPEN", s!"record claimed pure point; actual overlap graph has {(r.reachesCoincidence.filter (! ·)).size} noncoincident nodes; sectors not all decided: " ++ rep)
      return (tag, "OPEN", "actual-overlap graph incomplete")
    let (secOk, rep) ← sectorAnalysisAny imgs
    if secOk then
      return (tag, "COMPLETE", "mixed: pure point (Kronecker factor) + singular continuous (twisted sectors: no atoms, no a.c. part); " ++ rep ++ "; " ++ spectrumTail text)
    return (tag, "OPEN", "noncoincident, sectors not all decided: " ++ rep ++ "; " ++ spectrumTail text)

-- The renderer of a result checks it back against the row: the exact arguments of the answer must
-- rebuild the row's substitution and seed, otherwise the row is FAIL, whatever the answer says.
def completeRowM (imgs : List (List Nat)) : MemoM (String × String × String) := do
  if let some w := illegalWitness? imgs then return ("ILLEGAL", "ILLEGAL", w)
  let (tag, status, text) ← answerRowM imgs
  if status == "COMPLETE" then
    let (rt, msg) ← roundTrip imgs
    if rt == "PASS" then return (tag, status, text ++ "; ROUNDTRIP PASS")
    return (tag, "FAIL", text ++ "; ROUNDTRIP FAIL: " ++ msg)
  return (tag, status, text)

-- Letter relabelling does not change the flow: one canonical representative per class.
def canonImgs (imgs : List (List Nat)) : List (List Nat) := Id.run do
  let n := imgs.length
  let perms := permutationsLex n
  let mut best : Option (String × List (List Nat)) := none
  for p in perms do
    let mut arr : Array (List Nat) := Array.replicate n []
    for a in [0:n] do
      arr := arr.set! p[a]! ((imgs[a]!).map fun c => p[c]!)
    let cand := arr.toList
    let k := keyOf cand
    match best with
    | none => best := some (k, cand)
    | some (bk, _) => if k < bk then best := some (k, cand)
  return (best.map (·.2)).getD imgs

-- usage: --complete ORDER.tsv from to
def completeAll (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let lo := (args[1]?.bind String.toNat?).getD 1
  let hi := (args[2]?.bind String.toNat?).getD 1000000
  let out ← IO.getStdout
  let mut cache : Std.HashMap String (String × String × String) := {}
  let mut memo : Memo := {}
  let mut order : Array (Nat × String) := #[]
  let mut want : Std.HashMap String Nat := {}
  for line in txt.splitOn "\n" do
    let cols := line.splitOn "\t"
    if cols.length ≥ 4 then
      let nN := (cols[0]!.drop 2).toNat!
      want := want.insert s!"{nN}#{cols[2]!}" order.size
      order := order.push (nN, cols[2]!)
  let mut sel : Array (Nat × List (List Nat)) := #[]
  for (nN, maxL) in [(2,5),(3,3),(4,2)] do
    let ws := allWords nN maxL
    for imgs in tuples ws nN do
      match want[s!"{nN}#{keyOf imgs}"]? with
      | none => pure ()
      | some idx =>
        if idx + 1 ≥ lo && idx + 1 < hi then
          if primitive (incMat nN imgs) then sel := sel.push (idx+1, imgs)
  let sorted := sel.qsort (fun a b => a.1 < b.1)
  let mut firstRow : Std.HashMap String Nat := {}
  for (i, imgs) in sorted do
    let key := keyOf (canonImgs imgs)
    let cached := cache[key]?
    let (rr, memo2) := (match cached with
      | some r => (r, memo)
      | none => (completeRowM (canonImgs imgs)).run memo)
    memo := memo2
    if cached.isNone then cache := cache.insert key rr
    let (tag, status, text) := rr
    let rep := firstRow.getD key i
    firstRow := firstRow.insert key rep
    out.putStrLn s!"{i}\t{order[i-1]!.1}\t{order[i-1]!.2}\t{tag}\t{status}\t[class {key}, first row {rep}] {text}"
    out.flush
  (← IO.getStderr).putStrLn s!"memo hits={memo.hits} misses={memo.misses}"

-- usage: --flat-file FILE   (one substitution per line, e.g. 0,0,1|0,2|1,3,1|0): flat dimension, class tag
def inspectFlatFile (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  let mut seen : Std.HashSet String := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let key := keyOf (canonImgs imgs)
      if !seen.contains key then
        seen := seen.insert key
        let ((dim, tag), m') := ((do
          let d ← constantDensityDim imgs
          let t := "-"
          pure (d, t) : MemoM _).run memo)
        memo := m'
        out.putStrLn s!"{key}\t{tag}\tflat-dim={dim}"
        out.flush


-- usage: --sweep N MAXL COUNT SEED : COUNT random primitive substitutions on N letters with image
-- lengths 1..MAXL (all of them if fewer exist), each answered once per conjugacy class
def sweepAll (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 4
  let maxL := (args[1]?.bind String.toNat?).getD 3
  let count := (args[2]?.bind String.toNat?).getD 100000
  let seed := (args[3]?.bind String.toNat?).getD 1
  let out ← IO.getStdout
  let ws := (allWords nN maxL).toArray
  let mut s : UInt64 := UInt64.ofNat seed * 6364136223846793005 + 1442695040888963407
  let mut cache : Std.HashMap String (String × String × String) := {}
  let mut memo : Memo := {}
  let mut done := 0
  let mut tried := 0
  while done < count && tried < 40 * count do
    tried := tried + 1
    let mut imgs : List (List Nat) := []
    for _ in [0:nN] do
      s := s * 6364136223846793005 + 1442695040888963407
      imgs := imgs ++ [ws[((s >>> 33).toNat) % ws.size]!]
    if primitive (incMat nN imgs) then
      let canon := canonImgs imgs
      let key := keyOf canon
      if !cache.contains key then
        let (rr, m2) := (completeRowM canon).run memo
        memo := m2
        cache := cache.insert key rr
        done := done + 1
        out.putStrLn s!"{nN}\t{maxL}\t{key}\t{rr.1}\t{rr.2.1}\t{rr.2.2}"
        out.flush
  (← IO.getStderr).putStrLn s!"sweep N={nN} L<={maxL}: classes answered={done}, draws={tried}, memo hits={memo.hits} misses={memo.misses}"


-- usage: --gen N MAXL COUNT SEED : print COUNT distinct (up to letter relabelling) random primitive
-- substitutions on N letters with image lengths 1..MAXL, one per line, in the order they will be run
def genList (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 4
  let maxL := (args[1]?.bind String.toNat?).getD 3
  let count := (args[2]?.bind String.toNat?).getD 100000
  let seed := (args[3]?.bind String.toNat?).getD 1
  let out ← IO.getStdout
  let ws := (allWords nN maxL).toArray
  let mut s : UInt64 := UInt64.ofNat seed * 6364136223846793005 + 1442695040888963407
  let mut seen : Std.HashSet String := {}
  -- continue an interrupted list: its lines count as already generated (new seed => new draws)
  let mut preDone := 0
  match args[4]? with
  | some path =>
    if ← System.FilePath.pathExists (System.FilePath.mk path) then
      for line in (← IO.FS.readFile (System.FilePath.mk path)).splitOn "\n" do
        if line.trimAscii.toString != "" then
          seen := seen.insert line.trimAscii.toString
          preDone := preDone + 1
  | none => pure ()
  let mut done := preDone
  let mut tried := 0
  while done < count && tried < 100 * count do
    tried := tried + 1
    let mut imgs : List (List Nat) := []
    for _ in [0:nN] do
      s := s * 6364136223846793005 + 1442695040888963407
      imgs := imgs ++ [ws[((s >>> 33).toNat) % ws.size]!]
    if primitive (incMat nN imgs) then
      let key := keyOf (canonImgs imgs)
      if !seen.contains key then
        seen := seen.insert key
        done := done + 1
        out.putStrLn key
        out.flush
  (← IO.getStderr).putStrLn s!"gen N={nN} L<={maxL}: {done} classes, {tried} draws"

-- 64-bit FNV-1a checksum of a string, printed in hex
def fnv64 (s : String) : String :=
  let h := s.toUTF8.foldl (fun (h : UInt64) b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037
  let digits := Nat.toDigits 16 h.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

-- usage: --run-list FILE FROM TO [STATE]
-- With STATE, every answered row is appended to STATE as "<row>\t<images>\t...\t#<checksum>"; on start the
-- rows whose line checksum verifies are skipped (and a damaged or truncated line is recomputed), so an
-- interrupted run, or a later run over a larger list that starts with the same rows, continues from there.
def runList (args : List String) (modelHook : Option (String → String → IO String) := none) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let lo := (args[1]?.bind String.toNat?).getD 1
  let hi := (args[2]?.bind String.toNat?).getD 100000000
  let statePath : Option String := (match args[3]? with | some "-" => none | o => o)
  let kExtra := (args[4]?.bind String.toNat?).getD 0
  let modelDir := (args[5]?).getD (args[0]! ++ ".models")
  if modelHook.isSome then IO.FS.createDirAll (System.FilePath.mk modelDir)
  let out ← IO.getStdout
  let mut doneImgs : Std.HashSet String := {}
  let mut verified := 0
  let mut damaged := 0
  match statePath with
  | some p =>
    if ← System.FilePath.pathExists (System.FilePath.mk p) then
      for line in (← IO.FS.readFile (System.FilePath.mk p)).splitOn "\n" do
        if line.trimAscii.toString != "" then
          match line.splitOn "\t#" with
          | [body, sum] =>
            if fnv64 body == sum.trimAscii.toString then
              verified := verified + 1
              let cols := body.splitOn "\t"
              if cols.length > 1 then doneImgs := doneImgs.insert cols[1]!
            else damaged := damaged + 1
          | _ => damaged := damaged + 1
  | none => pure ()
  if statePath.isSome then
    (← IO.getStderr).putStrLn s!"state: {verified} verified rows, {damaged} damaged lines dropped"
  let mut memo : Memo := { kExtra := kExtra }
  let mut i := 0
  for line in txt.splitOn "\n" do
    if line.trimAscii.toString != "" then
      i := i + 1
      let source := line.trimAscii.toString
      let modelPath := (System.FilePath.mk modelDir / (fnv64 source ++ ".json")).toString
      let mut modelReady := modelHook.isNone
      if modelHook.isSome && (← System.FilePath.pathExists (System.FilePath.mk modelPath)) &&
          (← System.FilePath.pathExists (System.FilePath.mk (modelPath ++ ".checksum"))) then
        let saved ← IO.FS.readFile (System.FilePath.mk modelPath)
        let checksum ← IO.FS.readFile (System.FilePath.mk (modelPath ++ ".checksum"))
        modelReady := fnv64 saved == checksum.trimAscii.toString && containsText saved "\"model_schema\":4"
      if i ≥ lo && i < hi && (!doneImgs.contains source || !modelReady) then
        let imgs := (source.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
        let ((pred, feat), m1) := (predictFamily imgs).run memo
        let (rr, m2) := (completeRowM imgs).run m1
        let polyKey := (imgs.length, reprStr (charpoly (incMat imgs.length imgs)).toList)
        let (_, polyShown) := polyKey
        memo := m2
        let act := familyOf rr.1
        let verdict := if rr.2.1 == "ILLEGAL" then "predict=n/a" else if pred == act || (pred == "NEEDS-GRAPH" && (act == "PP" || act == "NC")) then s!"predict={pred} ok" else s!"predict={pred} MISS actual={act} [{feat}]"
        let modelReference ← match modelHook with
          | none => pure ""
          | some produce => do
            let report ← produce source (modelPath ++ ".history.jsonl")
            IO.FS.writeFile (System.FilePath.mk modelPath) report
            IO.FS.writeFile (System.FilePath.mk (modelPath ++ ".checksum")) (fnv64 report)
            pure s!"\tphysical_model={modelPath}"
        let body := s!"{i}\t{line.trimAscii.toString}\t{rr.1}\t{rr.2.1}\t{verdict}\t{polyShown}\t{rr.2.2}{modelReference}"
        match statePath with
        | some p =>
          let h ← IO.FS.Handle.mk (System.FilePath.mk p) IO.FS.Mode.append
          h.putStrLn s!"{body}\t#{fnv64 body}"
          h.flush
        | none => pure ()
        out.putStrLn body
        out.flush

-- usage: --profile-list FILE FROM TO : per-row milliseconds spent in each stage (for finding what is slow)
def timeStage {α : Type} (f : Unit → α) (sink : α → Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoMsNow
  let v ← IO.lazyPure f
  let k := sink v
  let t1 ← IO.monoMsNow
  return (t1 - t0, k)

def profileList (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let lo := (args[1]?.bind String.toNat?).getD 1
  let hi := (args[2]?.bind String.toNat?).getD 100000000
  let out ← IO.getStdout
  let mut i := 0
  for line in txt.splitOn "\n" do
    if line.trimAscii.toString != "" then
      i := i + 1
      if i ≥ lo && i < hi then
        let imgs := (line.trimAscii.toString.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
        out.putStr s!"{i}\t{line.trimAscii.toString}"
        out.flush
        let (t1, ill) ← timeStage (fun _ => illegalWitness? imgs) (fun o => if o.isSome then 1 else 0)
        out.putStr s!"\tlegal={t1}{if ill == 1 then "(ILLEGAL)" else ""}"; out.flush
        if ill == 0 then
          let rec0 := refinedRecord imgs
          let (t2, _) ← timeStage (fun _ => refinedRecord imgs) (fun r => r.1.length + r.2.length)
          out.putStr s!"\trecord={t2}[{rec0.1}]"; out.flush
          let pd := perronData? imgs
          let (t3, _) ← timeStage (fun _ => ((constantDensityDim imgs).run' {})) (fun o => o.getD 99)
          out.putStr s!"\tflat={t3}"; out.flush
          if rec0.1 == "NONPISOT" then
            let (t4, _) ← timeStage (fun _ => (match pd with
              | some (g,Lam,lo',hi') => findSpectralGap? imgs g Lam lo' hi' 4 16
              | none => none)) (fun o => if o.isSome then 1 else 0)
            out.putStr s!"\tgap={t4}"; out.flush
          else if rec0.1.endsWith "-PP" && !rec0.1.startsWith "CONST" then
            let (t5, nOvl) ← timeStage (fun _ => (match pd with
              | some (g,Lam,lo',hi') => (actualOverlaps imgs g Lam lo' hi').nodes.size
              | none => 0)) (fun k => k)
            out.putStr s!"\toverlap={t5}({nOvl} nodes)"; out.flush
            match pd with
            | some (g,Lam,lo',hi') =>
              let ov := actualOverlaps imgs g Lam lo' hi'
              let k := ov.languageLength
              let (tA, _) ← timeStage (fun _ => legalPairs (imgs.toArray.map List.toArray)) (fun x => x.size)
              let (tB, _) ← timeStage (fun _ => exactReturnGenerators (imgs.toArray.map List.toArray) Lam (g.size-1)) (fun x => x.size)
              let (tC, nC) ← timeStage (fun _ => legalFactors imgs k) (fun x => x.size)
              out.putStr s!"\tpairs={tA} retgens={tB} factors(k={k})={tC}({nC})"; out.flush
            | none => pure ()
          else if rec0.1.endsWith "-NC" && !rec0.1.startsWith "CONST" then
            let (t6, _) ← timeStage (fun _ => ((sectorAnalysisAny imgs).run' {})) (fun r => if r.1 then 1 else 0)
            out.putStr s!"\tsectors={t6}"; out.flush
        out.putStrLn ""
        out.flush


-- usage: --features FILE : cheap invariants of each substitution in FILE (one per line)
def featureLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "noperron"
  | some (g,Lam,_,_) =>
    let n := imgs.length
    let d := g.size - 1
    let (_, facts) ← mFacts imgs
    let mut neutral := 0
    let mut zeroRoots := 0
    for (f,m) in facts do
      if f.size == 2 && f[0]! == 0 then zeroRoots := zeroRoots + m
      else if f.size == 2 && ratAbs f[0]! == 1 then neutral := neutral + m
      else
        let c ← mClassify (f.map (· / f.back!))
        if containsText c "on-circle=2" then neutral := neutral + 2 * m
    let det := detM (incMat n imgs)
    let imgsA := imgs.toArray.map List.toArray
    let ret := hnfBasis (exactReturnGenerators imgsA Lam d) d
    let len := hnfBasis Lam d
    let idx : Rat := if ret.size == d && len.size == d && detM len != 0 then ratAbs (detM ret / detM len) else 0
    let lamDen := Lam.foldl (fun a v => v.foldl (fun a q => Nat.lcm a q.den) a) 1
    let minLen := imgs.foldl (fun m w => min m w.length) 1000
    let maxLen := imgs.foldl (fun m w => max m w.length) 0
    let sig := (facts.map fun (f,m) => s!"{f.size-1}^{m}").toString
    let pis ← mPisot g
    return s!"n={n}\td={d}\tdet={ratS det}\tneutral={neutral}\tzeroRoots={zeroRoots}\tretIndex={ratS idx}\tlamDen={lamDen}\tminLen={minLen}\tmaxLen={maxLen}\tnFactors={facts.length}\tfactorDegs={sig}\tpisot={pis}\tbetaNorm={ratS (ratAbs g[0]!)}"

def featuresMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (f, m2) := (featureLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{f}"
      out.flush


-- usage: --gen-reducible N MAXL CAP : every primitive incidence matrix M on N letters with column sums
-- <= MAXL whose characteristic polynomial is reducible with a Pisot Perron factor; for each, every
-- arrangement of the letters inside the images (up to CAP, the first CAP in a fixed order), one per
-- line, deduplicated up to letter relabelling. Matrices are printed as comment lines starting with '#'.
def multisetPerms (counts : List Nat) : List (List Nat) :=
  let total := counts.foldl (· + ·) 0
  let rec go (fuel : Nat) (cs : List Nat) (acc : List (List Nat)) : List (List Nat) :=
    match fuel with
    | 0 => acc
    | f+1 =>
      if cs.foldl (· + ·) 0 == 0 then [[]] else
      (List.range cs.length).flatMap fun a =>
        if cs[a]! == 0 then [] else
        (go f (cs.set a (cs[a]! - 1)) acc).map fun rest => a :: rest
  go (total + 1) counts []

def genReducible (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 3
  let maxL := (args[1]?.bind String.toNat?).getD 4
  let cap := (args[2]?.bind String.toNat?).getD 5000
  let onlyNew := (args[3]?) == some "new"
  let out ← IO.getStdout
  -- all count vectors with sum 1..maxL
  let rec vecs (k : Nat) (budget : Nat) : List (List Nat) :=
    match k with
    | 0 => [[]]
    | k+1 => (List.range (budget+1)).flatMap fun c => (vecs k (budget - c)).map fun r => c :: r
  let cols := (vecs nN maxL).filter fun v => v.foldl (· + ·) 0 ≥ 1
  let mut memo : Memo := {}
  let mut seenM : Std.HashSet String := {}
  let mut seenS : Std.HashSet String := {}
  let mut nM := 0
  let rec matrices (k : Nat) : List (List (List Nat)) :=
    match k with
    | 0 => [[]]
    | k+1 => cols.flatMap fun c => (matrices k).map fun r => c :: r
  for colsM in matrices nN do
    -- canonical form of the matrix under relabelling
    let key := keyOf (canonImgs (colsM.map fun cs => (List.range nN).flatMap fun a => List.replicate cs[a]! a))
    let maxCol := colsM.foldl (fun m cs => max m (cs.foldl (· + ·) 0)) 0
    if !seenM.contains key && (!onlyNew || maxCol == maxL) then
      seenM := seenM.insert key
      let imgsSorted : List (List Nat) := colsM.map fun cs => (List.range nN).flatMap fun a => List.replicate cs[a]! a
      if primitive (incMat nN imgsSorted) then
        let (info, m2) := ((do
          let (_, facts) ← mFacts imgsSorted
          match ← mPerron imgsSorted with
          | none => pure false
          | some (g,_,_,_) =>
            let p ← mPisot g
            pure (p == some true && facts.length ≥ 2)) : MemoM Bool).run memo
        memo := m2
        if info then
          nM := nM + 1
          out.putStrLn s!"# M columns {colsM}"
          let arrangements := colsM.map multisetPerms
          let mut produced := 0
          let rec cart (ls : List (List (List Nat))) : List (List (List Nat)) :=
            match ls with
            | [] => [[]]
            | l :: rest => l.flatMap fun w => (cart rest).map fun r => w :: r
          for imgs in cart arrangements do
            if produced < cap then
              let k := keyOf (canonImgs imgs)
              if !seenS.contains k && primitive (incMat nN imgs) then
                seenS := seenS.insert k
                produced := produced + 1
                out.putStrLn k
          out.flush
  (← IO.getStderr).putStrLn s!"gen-reducible N={nN} L<={maxL}: reducible Pisot matrices={nM}, substitutions={seenS.size}"

-- usage: --gen-irred N MAXL : every primitive incidence matrix on N letters with column sums <= MAXL whose
-- characteristic polynomial is irreducible and Pisot, up to letter relabelling, one per line as a
-- matrix spec `r0;r1;...` (row j = occurrences of letter j in each image), the input of `--game`.
def genIrred (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 3
  let maxL := (args[1]?.bind String.toNat?).getD 4
  let out ← IO.getStdout
  let rec vecs (k : Nat) (budget : Nat) : List (List Nat) :=
    match k with
    | 0 => [[]]
    | k+1 => (List.range (budget+1)).flatMap fun c => (vecs k (budget - c)).map fun r => c :: r
  let cols := (vecs nN maxL).filter fun v => v.foldl (· + ·) 0 ≥ 1
  let mut memo : Memo := {}
  let mut seenM : Std.HashSet String := {}
  let mut nM := 0
  let rec matrices (k : Nat) : List (List (List Nat)) :=
    match k with
    | 0 => [[]]
    | k+1 => cols.flatMap fun c => (matrices k).map fun r => c :: r
  for colsM in matrices nN do
    let imgsSorted : List (List Nat) := colsM.map fun cs => (List.range nN).flatMap fun a => List.replicate cs[a]! a
    if primitive (incMat nN imgsSorted) then
      -- matrix canonical form: relabel, re-sort each image, take the least key
      let key := (permutationsLex nN).foldl (fun best p =>
        let arr := (List.range nN).foldl (fun (arr : Array (List Nat)) a =>
          arr.set! p[a]! (((imgsSorted[a]!).map fun c => p[c]!).mergeSort (· ≤ ·))) (Array.replicate nN [])
        let k := keyOf arr.toList
        if best == "" || k < best then k else best) ""
      if !seenM.contains key then
        seenM := seenM.insert key
        let (info, m2) := ((do
          let (_, facts) ← mFacts imgsSorted
          match ← mPerron imgsSorted with
          | none => pure false
          | some (g,_,_,_) =>
            let p ← mPisot g
            pure (p == some true && g.size == nN + 1 && facts.length == 1)) : MemoM Bool).run memo
        memo := m2
        if info then
          nM := nM + 1
          out.putStrLn (";".intercalate ((List.range nN).map fun j => ",".intercalate (colsM.map fun cs => toString cs[j]!)))
          out.flush
  (← IO.getStderr).putStrLn s!"gen-irred N={nN} L<={maxL}: irreducible Pisot matrices={nM}"


-- usage: --disc FILE : growth of the part of the prefix count vectors that the polynomial reduction leaves
-- after removing the Perron factor and every stable factor of the characteristic polynomial
def stableFactor (c : String) : Bool :=
  c == "inside" || containsText c "outside=0 inside"

def discLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "noperron"
  | some (g,_,_,_) =>
    let n := imgs.length
    let M := incMat n imgs
    let (_, facts) ← mFacts imgs
    let mut E : Array (Array Rat) := (Array.range n).map fun i => (Array.range n).map fun j => if i == j then (1 : Rat) else 0
    let mut kept := 0
    for (f,m) in facts do
      let fm := f.map (· / f.back!)
      let c ← mClassify fm
      let isPerron := fm == g
      if isPerron || stableFactor c then
        let fM := evalMat f M
        for _ in [0:m] do
          E := (Array.range n).map fun i => (Array.range n).map fun j =>
            (List.range n).foldl (fun s l => s + E[i]![l]! * fM[l]![j]!) (0 : Rat)
      else kept := kept + (f.size - 1) * m
    -- prefix of the fixed point
    let a := seedLetter imgs
    let mut w : Array Nat := #[a]
    let mut it := 0
    while w.size < 200000 && it < 80 do
      w := w.flatMap fun x => (imgs[x]!).toArray
      it := it + 1
    let mut cv : Array Int := Array.replicate n 0
    let mut mx : Int := 0
    let mut marks : List Int := []
    let marksAt : List Nat := [1000, 10000, 100000]
    -- integer image of E
    let den : Nat := E.foldl (fun l row => row.foldl (fun l q => Nat.lcm l q.den) l) 1
    let Ei : Array (Array Int) := E.map fun row => row.map fun q => (q * (den : Rat)).num
    for i in [0:w.size] do
      cv := cv.set! w[i]! (cv[w[i]!]! + 1)
      let y := (Array.range n).map fun r => (List.range n).foldl (fun s l => s + Ei[r]![l]! * cv[l]!) (0 : Int)
      let nm := y.foldl (fun m v => max m v.natAbs) 0
      if (nm : Int) > mx then mx := nm
      if marksAt.contains (i+1) then marks := marks ++ [mx]
    return s!"keptDim={kept}\tmax|y|@1e3,1e4,1e5={marks}\tden={den}"

def discMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (f, m2) := (discLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{f}"
      out.flush


-- usage: --lang-check FILE : the fast language computation against the original closure, for k = 2..14
def langCheckMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut bad := 0
  let mut total := 0
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      for k in [2:15] do
        let slow := (legalFactors imgs k).filter fun w => w.length == k
        let fast := langExact imgs k
        let ss : Std.HashSet (List Nat) := slow.foldl (fun h w => h.insert w) {}
        let fs : Std.HashSet (List Nat) := fast.foldl (fun h w => h.insert w) {}
        total := total + 1
        if ss.size != fs.size || !(slow.all fun w => fs.contains w) then
          bad := bad + 1
          out.putStrLn s!"MISMATCH {s} k={k} slow={ss.size} fast={fs.size}"
  out.putStrLn s!"checked {total} (substitution,k) pairs, mismatches {bad}"


-- usage: --depth-test FILE EXTRA : for each (pure point) substitution in FILE, rebuild the actual overlap
-- graph with the factor length k raised by EXTRA and report any row whose graph now has a node that
-- never reaches coincidence ("expresses later"), with the node counts at both depths
def depthTestMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let extra := (args[1]?.bind String.toNat?).getD 1
  let out ← IO.getStdout
  let mut memo : Memo := {}
  let mut flips := 0
  let mut total := 0
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let ((res : Option (Nat × Nat × Nat × Nat × Bool)), m2) := ((do
        match ← mPerron imgs with
        | none => pure none
        | some (g,Lam,lo,hi) =>
          let r0 ← actualOverlapsM imgs g Lam lo hi 0
          let r1 ← actualOverlapsM imgs g Lam lo hi extra
          let bad0 := (r0.reachesCoincidence.filter (! ·)).size
          let bad1 := (r1.reachesCoincidence.filter (! ·)).size
          pure (some (r0.nodes.size, bad0, r1.nodes.size, bad1, r0.complete && r1.complete))) : MemoM _).run memo
      memo := m2
      total := total + 1
      match res with
      | none => pure ()
      | some (n0, b0, n1, b1, comp) =>
        if b0 != b1 || !comp then
          flips := flips + 1
          out.putStrLn s!"CHANGE\t{s}\tnodes {n0}->{n1}\tnoncoincident {b0}->{b1}\tcomplete={comp}"
          out.flush
  out.putStrLn s!"depth +{extra}: {total} rows, {flips} changed"


-- usage: --predict-nc FILE : for integer-beta substitutions, build the equal-unit refinement and report
-- whether every position map is a permutation of the refined letters (then no word of position maps
-- collapses, the column number equals the alphabet size and the row is noncoincident)
def predictNcMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := ((do
        match ← mPerron imgs with
        | none => pure "n/a"
        | some (g,Lam,_,_) =>
          if g.size != 2 || g[0]!.den != 1 then pure "n/a" else
          let l := (-g[0]!).num.toNat
          match uniformRefinement? imgs Lam l with
          | none => pure "n/a"
          | some u =>
            let a := u.images.toArray.map List.toArray
            let n := a.size
            let perms := (List.range l).all fun j =>
              let col := (List.range n).map fun x => a[x]![j]!
              col.eraseDups.length == n
            let firstLast := s!"letters={n} beta={l}"
            pure (s!"{if perms then "PREDICT-NC (all position maps are permutations)" else "predict-PP"} {firstLast}")) : MemoM String).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --trap FILE : the shape of the terminal noncoincident core of the actual overlap graph of each
-- substitution: node counts and the in-/out-degree histograms inside the strongly connected core
def trapMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := ((do
        match ← mPerron imgs with
        | none => pure "n/a"
        | some (g,Lam,lo,hi) =>
          let ov ← actualOverlapsM imgs g Lam lo hi
          let nn := ov.nodes.size
          let bad := (List.range nn).filter fun i => !ov.reachesCoincidence[i]!
          if bad.isEmpty then pure s!"graph {nn} nodes, no noncoincident node" else
          let mut reach : Array (Array Bool) := Array.replicate nn (Array.replicate nn false)
          for s0 in bad do
            let mut seen : Array Bool := Array.replicate nn false
            seen := seen.set! s0 true
            let mut stack : List Nat := [s0]
            while !stack.isEmpty do
              match stack with
              | [] => pure ()
              | u :: rest =>
                stack := rest
                for v in ov.edges[u]! do
                  if !seen[v]! then
                    seen := seen.set! v true
                    stack := v :: stack
            reach := reach.set! s0 seen
          let core := bad.filter fun s0 => bad.all fun w => !reach[s0]![w]! || reach[w]![s0]!
          let inC : Array Bool := (Array.range nn).map fun i => core.contains i
          let mut cin : Array Nat := Array.replicate nn 0
          let mut cout : Array Nat := Array.replicate nn 0
          for u in core do
            for v in ov.edges[u]! do
              if inC[v]! then
                cin := cin.set! v (cin[v]! + 1)
                cout := cout.set! u (cout[u]! + 1)
          let cinH := core.foldl (fun (m : Std.HashMap Nat Nat) v => m.insert cin[v]! (m.getD cin[v]! 0 + 1)) {}
          let coutH := core.foldl (fun (m : Std.HashMap Nat Nat) v => m.insert cout[v]! (m.getD cout[v]! 0 + 1)) {}
          let cidx : Std.HashMap Nat Nat := core.zipIdx.foldl (fun (m : Std.HashMap Nat Nat) (v, i) => m.insert v i) {}
          let nc := core.length
          let adj : Array (Array Rat) := (Array.range nc).map fun i => (Array.range nc).map fun j =>
            let u := core[i]!
            let v := core[j]!
            if (ov.edges[u]!).contains v then (1 : Rat) else 0
          let rad := radiusHi (charpoly adj)
          let betaMid := (lo + hi) / 2
          pure s!"graph {nn} nodes, noncoincident {bad.length}, terminal core {core.length}, core in-degree {cinH.toList}, core out-degree {coutH.toList}, core spectral radius {ratDec rad 6} versus beta {ratDec betaMid 6}") : MemoM String).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --kscan FILE : for each substitution, the default factor length k of the actual overlap graph and
-- the smallest k (scanning down) at which the graph still contains a node that never reaches coincidence
def kscanMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let mut report := ""
      let mut kdef := 0
      let mut kmin := 0
      let mut kfull := 0
      let mut badDef := 0
      let mut shrink := 0
      let mut go := true
      while go && shrink < 40 do
        let ((res : Option (Nat × Nat × Nat)), m2) := ((do
          match ← mPerron imgs with
          | none => pure none
          | some (g,Lam,lo,hi) =>
            modify fun m => { m with kShrink := shrink }
            let r ← actualOverlapsM imgs g Lam lo hi
            modify fun m => { m with kShrink := 0 }
            pure (some (r.languageLength, (r.reachesCoincidence.filter (! ·)).size, r.nodes.size))) : MemoM _).run memo
        memo := m2
        match res with
        | none => go := false
        | some (k, bad, nodes) =>
          if shrink == 0 then
            kdef := k
            badDef := bad
          if bad > 0 then kmin := k
          if bad == badDef then kfull := k
          if k ≤ 2 || bad == 0 then go := false
          if bad == 0 && shrink == 0 then go := false
          shrink := shrink + 1
          report := report ++ s!" k={k}:{bad}/{nodes}"
      out.putStrLn s!"{s}\tkdefault={kdef}\tbad@default={badDef}\tkfull={kfull}\tkany={kmin}\tscan:{report}"
      out.flush


-- usage: --ksource FILE : for the actual overlap graph of each substitution, the largest |displacement| among
-- the noncoincident nodes with no incoming edge (the nodes that must be seeds), divided by the shortest tile
def ksourceMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := ((do
        match ← mPerron imgs with
        | none => pure "n/a"
        | some (g,Lam,lo,hi) =>
          let ov ← actualOverlapsM imgs g Lam lo hi
          let nn := ov.nodes.size
          let mid (v : Array Rat) : Rat := let (l, u) := polyInterval v lo hi; (l + u) / 2
          let absR (q : Rat) : Rat := if q < 0 then -q else q
          let minTile := Lam.foldl (fun m v => min m (mid v)) ((mid Lam[0]!) + 1000)
          let bad := (List.range nn).filter fun i => !ov.reachesCoincidence[i]!
          let mut indeg : Array Nat := Array.replicate nn 0
          for u in [0:nn] do
            for v in ov.edges[u]! do indeg := indeg.set! v (indeg[v]! + 1)
          let sources := bad.filter fun i => indeg[i]! == 0
          let maxSrc := sources.foldl (fun m i => max m (absR (mid (ov.nodes[i]!).2.2))) 0
          let maxBad := bad.foldl (fun m i => max m (absR (mid (ov.nodes[i]!).2.2))) 0
          pure s!"sources={sources.length} maxSourceDisp/minTile={ratDec (maxSrc / minTile) 3} maxBadDisp/minTile={ratDec (maxBad / minTile) 3} maxReturn={ratDec (ov.translations.foldl (fun m v => max m (absR (mid v))) 0 / minTile) 3}") : MemoM String).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --qroots FILE : number of non-Perron roots (with multiplicity) of the characteristic polynomial
-- that are not strictly inside the unit circle, split into neutral (modulus 1, or 0 treated as contracting)
-- and expanding; plus the number that are strictly contracting
def digitsAfter (s key : String) : Nat :=
  match s.splitOn key with
  | _ :: r :: _ => (String.ofList (r.toList.takeWhile Char.isDigit)).toNat?.getD 0
  | _ => 0

def qrootsLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "noperron"
  | some (g,_,_,_) =>
    let n := imgs.length
    let (_, facts) ← mFacts imgs
    let mut contracting := 0
    let mut neutral := 0
    let mut expanding := 0
    for (f,m) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        if f.size == 2 then
          let r := ratAbs f[0]!
          if f[0]! == 0 || r < 1 then contracting := contracting + m
          else if r == 1 then neutral := neutral + m
          else expanding := expanding + m
        else
          let c ← mClassify fm
          if containsText c "contains -1" then neutral := neutral + m
          else
            let outs := digitsAfter c "outside="
            let ins := digitsAfter c "inside="
            let onc := digitsAfter c "on-circle="
            neutral := neutral + onc * m
            expanding := expanding + outs * m
            contracting := contracting + ins * m
    return s!"n={n} contracting={contracting} neutral={neutral} expanding={expanding}"

def qrootsMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (qrootsLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --coredump FILE : for each substitution, which tile pairs sit in the terminal noncoincident core,
-- going back to the seed: for the pairs at displacement 0 (different tiles at the same place) whether the two
-- images are anagrams (equal count vectors), and whether the two tiles have equal length
def coredumpMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := ((do
        match ← mPerron imgs with
        | none => pure "n/a"
        | some (g,Lam,lo,hi) =>
          let ov ← actualOverlapsM imgs g Lam lo hi
          let nn := ov.nodes.size
          let bad := (List.range nn).filter fun i => !ov.reachesCoincidence[i]!
          let mut reach : Array (Array Bool) := Array.replicate nn (Array.replicate nn false)
          for s0 in bad do
            let mut seen : Array Bool := Array.replicate nn false
            seen := seen.set! s0 true
            let mut stack : List Nat := [s0]
            while !stack.isEmpty do
              match stack with
              | [] => pure ()
              | u :: rest =>
                stack := rest
                for v in ov.edges[u]! do
                  if !seen[v]! then
                    seen := seen.set! v true
                    stack := v :: stack
            reach := reach.set! s0 seen
          let core := bad.filter fun s0 => bad.all fun w => !reach[s0]![w]! || reach[w]![s0]!
          let coreNodes := core.map fun i => ov.nodes[i]!
          let zero := coreNodes.filter fun (a, b, t) => vIsZero t && a != b
          let anagram (a b : Nat) : Bool :=
            let ca := (List.range imgs.length).map fun x => (imgs[a]!).count x
            let cb := (List.range imgs.length).map fun x => (imgs[b]!).count x
            ca == cb
          let sameLen (a b : Nat) : Bool := Lam[a]! == Lam[b]!
          let zeroInfo := zero.map fun (a, b, _) => s!"({a},{b}) anagram={anagram a b} sameLength={sameLen a b}"
          let letters := (coreNodes.flatMap fun (a, b, _) => [a, b]).eraseDups
          pure s!"core {core.length} nodes, letters in core {letters}, core nodes at displacement 0 with different tiles: {zero.length} {zeroInfo.take 6}") : MemoM String).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --collision FILE : the closed collision set at displacement 0, a tiny graph on ordered pairs of
-- distinct letters. Pair (a,b) has an aligned child pair (a_i,b_j) whenever the offset of position i in
-- sigma(a) equals the offset of position j in sigma(b). The greatest set S of pairs such that every
-- member has at least one aligned child pair, no aligned child pair has equal letters, and every aligned
-- child pair lies in S. A nonempty S is a family of tilings that never coincide: predicted NC.
def collisionSet (imgs : List (List Nat)) (Lam : Array (Array Rat)) : List (Nat × Nat) :=
  let n := imgs.length
  let imgsA := imgs.toArray.map List.toArray
  let d := (Lam[0]!).size
  let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
    let mut p := vzero d
    let mut os := #[]
    for a in w do
      os := os.push p
      p := vadd p Lam[a]!
    return os
  let children (a b : Nat) : List (Nat × Nat) := Id.run do
    let mut out : List (Nat × Nat) := []
    for i in [0:(imgsA[a]!).size] do
      for j in [0:(imgsA[b]!).size] do
        if offsets[a]![i]! == offsets[b]![j]! then out := out ++ [((imgsA[a]!)[i]!, (imgsA[b]!)[j]!)]
    return out
  let pairs := (List.range n).flatMap fun a => (List.range n).filterMap fun b => if a != b then some (a, b) else none
  let rec go (fuel : Nat) (s : List (Nat × Nat)) : List (Nat × Nat) :=
    match fuel with
    | 0 => s
    | f+1 =>
      let s' := s.filter fun (a, b) =>
        let ch := children a b
        !ch.isEmpty && ch.all fun (x, y) => x != y && s.contains (x, y)
      if s'.length == s.length then s else go f s'
  go (pairs.length + 2) pairs

def collisionMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := ((do
        match ← mPerron imgs with
        | none => pure "n/a"
        | some (_, Lam, _, _) =>
          let sset := collisionSet imgs Lam
          pure (if sset.isEmpty then "no-collision-set" else s!"COLLISION-SET {sset}")) : MemoM String).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --zeropairs FILE : the cheap predictor. Reaching a coincidence is a property of the overlap node
-- alone (its children depend only on the node), so for each ordered pair of distinct letters (a,b) the node
-- (a,b,0) is explored forward by itself, with no language and no return translations. A pair that cannot reach
-- any (c,c,0) is a trapped pair. Rows with no trapped pair are predicted PP; rows with one are PP only if no
-- trapped node is realised by the language.
def zeroPairsLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    -- coset witness: every occurrence of a tile of type a starts in one coset c(a) of the return module R in the
    -- length module, so (a,b,0) can only be realised if c(a) = c(b), i.e. pos(b) - pos(a) lies in R
    let retB := hnfBasis (exactReturnGenerators imgsA Lam d) d
    let seed := seedLetter imgs
    let mut w : Array Nat := #[seed]
    let mut itw := 0
    while w.size < 3000 && itw < 60 do
      w := w.flatMap fun x => imgsA[x]!
      itw := itw + 1
    let mut firstPos : Array (Option (Array Rat)) := Array.replicate n none
    let mut pp := vzero d
    for x in w do
      if (firstPos[x]!).isNone then firstPos := firstPos.set! x (some pp)
      pp := vadd pp Lam[x]!
    let sameCoset (a b : Nat) : Bool :=
      match firstPos[a]!, firstPos[b]! with
      | some pa, some pb => latticeContains retB (vsub pb pa)
      | _, _ => true
    -- seeds: distinct letters at displacement 0; when the length module has rank 1, every valid displacement
    -- that is a multiple of the unit length (the rare noncoincident rows with no trapped pair at displacement 0)
    let denL := Lam.foldl (fun l v => v.foldl (fun l q => Nat.lcm l q.den) l) 1
    let maxK : Int := if d == 1 then (Lam.foldl (fun m v => max m (v[0]!.num.natAbs * denL / v[0]!.den)) 0 : Nat) else 0
    let tsList : List Poly := if d == 1 then (List.range (2 * maxK.toNat + 1)).map (fun (k : Nat) => #[(((k : Int) - maxK : Int) : Rat) / (denL : Rat)]) else [vzero d]
    -- left-aligned seeds (common start) and right-aligned seeds (common end, t = Lambda_a - Lambda_b): reflection exchanges them
    let seeds : List (Nat × Nat × Poly) := (List.range n).flatMap fun a => (List.range n).flatMap fun b => (tsList.map fun t0 => (a, b, t0)) ++ [(a, b, vsub Lam[a]! Lam[b]!)]
    let mut trapped : List (Nat × Nat × Poly) := []
    let mut trappedSizes : List Nat := []
    let mut unresolved : List (Nat × Nat × Poly) := []
    let mut realTrapped : List (Nat × Nat × Poly) := []
    let capBig := 16000
    for (a, b, t0) in seeds do
      if (a != b || !vIsZero t0) && (← valid a b t0) then
        let mut resolved := false
        for cap in [4000, capBig] do
          if !resolved then
            let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
            let mut ids : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert (key a b t0) 0
            let mut nodes : Array (Nat × Nat × Poly) := #[(a, b, t0)]
            let mut edges : Array (Array Nat) := #[]
            let mut head := 0
            let mut found := false
            while head < nodes.size && nodes.size ≤ cap && !found do
              let (x, y, t) := nodes[head]!
              head := head + 1
              let mut es : Array Nat := #[]
              for i in [0:imgsA[x]!.size] do
                for j in [0:imgsA[y]!.size] do
                  let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
                  let xi := (imgsA[x]!)[i]!
                  let yj := (imgsA[y]!)[j]!
                  if (← valid xi yj u) then
                    let k := key xi yj u
                    let existing := ids[k]?
                    let tgt := existing.getD nodes.size
                    if existing.isNone then
                      ids := ids.insert k nodes.size
                      nodes := nodes.push (xi, yj, u)
                      if xi == yj && vIsZero u then found := true
                    if !es.contains tgt then es := es.push tgt
              edges := edges.push es
            if found then
              resolved := true
            else if nodes.size > cap then
              -- the forward set is larger than the cap: undecided, never counted as trapped
              if cap == capBig then unresolved := unresolved ++ [(a, b, t0)]
            else
              resolved := true
              let mut good := nodes.map fun (x, y, t) => x == y && vIsZero t
              let mut changed := true
              while changed do
                changed := false
                for i in [0:nodes.size] do
                  if !good[i]! && (edges[i]!).any (fun j => good[j]!) then
                    good := good.set! i true
                    changed := true
              if !good[0]! then
                trapped := trapped ++ [(a, b, t0)]
                trappedSizes := trappedSizes ++ [nodes.size]
                -- every node of a trapped class is trapped, so the class is realised if ANY of its nodes
                -- passes the coset witness t = pos(y) - pos(x) mod R
                let hit := nodes.any fun (x, y, t) => match firstPos[x]!, firstPos[y]! with
                  | some px, some py => latticeContains retB (vsub (vsub py px) t)
                  | _, _ => true
                if hit then realTrapped := realTrapped ++ [(a, b, t0)]
    let showT (l : List (Nat × Nat × Poly)) := l.map fun (a, b, t) => s!"({a},{b},{vecS t})"
    return s!"trapped pairs: {trapped.length} {showT (trapped.take 8)} sizes {trappedSizes.take 8}; realisable by the coset witness: {realTrapped.length} {showT (realTrapped.take 8)}; unresolved (forward set > {capBig} nodes, cap too small): {unresolved.length} {showT (unresolved.take 4)}"

def zeroPairsMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (zeroPairsLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --vdepth FILE : for each substitution, the whole virtual overlap graph generated from all displacement-0
-- seeds (no language), its size, and the largest number of steps from any node to a coincidence node (c,c,0)
def vdepthLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    let nSeeds := nodes.size
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 20000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"nodes>{cap}: virtual graph too large for the cap"
    -- distance to a coincidence node, by relaxation
    let inf := 1000000
    let mut dist : Array Nat := nodes.map fun (x, y, t) => if x == y && vIsZero t then 0 else inf
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nodes.size] do
        for j in edges[i]! do
          if dist[j]! + 1 < dist[i]! then
            dist := dist.set! i (dist[j]! + 1)
            changed := true
    let unreach := (dist.toList.filter (· == inf)).length
    let mx := dist.foldl (fun m x => if x == inf then m else max m x) 0
    let mxSeed := (List.range nSeeds).foldl (fun m i => if dist[i]! == inf then m else max m dist[i]!) 0
    return s!"seeds {nSeeds} nodes {nodes.size} unreachable {unreach} maxdepth {mx} maxseeddepth {mxSeed}"

def vdepthMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (vdepthLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --vbox R FILE : the strong test on the WHOLE virtual graph. Seeds: every (a,b,t) with t = sum c_k beta^k/D,
-- |c_k| <= R*D, valid (the two tiles overlap). Forward-close the union; every node must reach a coincidence (c,c,0).
-- A node that cannot reach one is a trapped node; its forward set contains a closed class with no diagonal node.
def vboxLine (R : Nat) (cap : Nat) (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    -- seeds: t = Lambda . Delta for every count-difference vector Delta in [-R,R]^n (the virtual nodes)
    let mut coeffs : List Poly := [vzero d]
    for i in [0:n] do
      coeffs := coeffs.flatMap fun pre => (List.range (2 * R + 1)).map fun (k : Nat) => vadd pre (Lam[i]!.map (fun q => q * ((((k : Int) - (R : Int) : Int)) : Rat)))
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for t in coeffs do
      for a in [0:n] do
        for b in [0:n] do
          if (← valid a b t) && !(ids.contains (key a b t)) then
            ids := ids.insert (key a b t) nodes.size
            nodes := nodes.push (a, b, t)
    let nSeeds := nodes.size
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"seeds {nSeeds} nodes>{cap}: cap too small"
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && vIsZero t
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nodes.size] do
        if !good[i]! && (edges[i]!).any (fun j => good[j]!) then
          good := good.set! i true
          changed := true
    let bad := (List.range nodes.size).filter fun i => !good[i]!
    let showN (i : Nat) := let (x, y, t) := nodes[i]!; s!"({x},{y},{vecS t})"
    return s!"seeds {nSeeds} nodes {nodes.size} trapped {bad.length} {(bad.take 3).map showN}"

def vboxMain (args : List String) : IO Unit := do
  let R := args[0]!.toNat!
  let cap := (args[2]?.bind String.toNat?).getD 60000
  let txt ← IO.FS.readFile args[1]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (vboxLine R cap imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- Claude, 2026-11-13. usage: --formal FILE [CAP] : the pair graph on FORMAL offsets. A state is (x, y, D) with D in Z^n the
-- formal letter-count difference between the left ends of the two tiles (no field element is stored; the state key is the
-- integer vector). Seeds: both seams of every ordered pair of distinct letters, (a,b,0) and (a,b,e_a-e_b). Action, from the
-- images alone: child (x_i, y_j, M D + prefixcount_y(j) - prefixcount_x(i)). The only use of lengths is the overlap test, by
-- the exact sign of Lambda.D with Lambda derived from the row itself. FORMAL coincidence: x = y and D = 0. GEOMETRIC
-- coincidence: x = y and Lambda.D = 0. A geometric coincidence with D != 0 is a GHOST. Reported: nodes; geomTrapped = nodes
-- that reach no geometric coincidence; formalTrapped = nodes that reach no formal coincidence; ghosts = geometric
-- coincidences with D != 0 among the nodes. Children of every node are expanded (ghosts included), up to CAP nodes.
def formalLine (cap : Nat) (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let lam (D : Array Int) : Poly := Id.run do
      let mut t := vzero d
      for i in [0:n] do
        if D[i]! != 0 then t := vadd t (Lam[i]!.map (fun q => q * ((D[i]! : Int) : Rat)))
      return t
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let zeroD : Array Int := Array.replicate n 0
    let unitD (a : Nat) : Array Int := zeroD.set! a 1
    let addD (u v : Array Int) : Array Int := (Array.range n).map fun i => u[i]! + v[i]!
    let subD (u v : Array Int) : Array Int := (Array.range n).map fun i => u[i]! - v[i]!
    -- prefix counts inside each image, and the column action M D = sum_i D_i * count(image i)
    let prefixes : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut p := zeroD
      let mut os := #[]
      for a in w do
        os := os.push p
        p := addD p (unitD a)
      return os
    let full : Array (Array Int) := imgsA.map fun w => w.foldl (fun p a => addD p (unitD a)) zeroD
    let act (D : Array Int) : Array Int := Id.run do
      let mut r := zeroD
      for i in [0:n] do
        if D[i]! != 0 then r := addD r (full[i]!.map (· * D[i]!))
      return r
    let mut ids : Std.HashMap (Nat × Nat × Array Int) Nat := {}
    let mut nodes : Array (Nat × Nat × Array Int) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          for D in #[zeroD, subD (unitD a) (unitD b)] do
            if (← valid a b (lam D)) && !(ids.contains (a,b,D)) then
              ids := ids.insert (a,b,D) nodes.size
              nodes := nodes.push (a,b,D)
    let nSeeds := nodes.size
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, D) := nodes[head]!
      head := head + 1
      let MD := act D
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let D2 := subD (addD MD prefixes[y]![j]!) prefixes[x]![i]!
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj (lam D2)) then
            let existing := ids[(xi,yj,D2)]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert (xi,yj,D2) nodes.size
              nodes := nodes.push (xi,yj,D2)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"seeds {nSeeds} nodes>{cap}: cap"
    let geomCo : Array Bool := nodes.map fun (x, y, D) => x == y && vIsZero (lam D)
    let formCo : Array Bool := nodes.map fun (x, y, D) => x == y && D.all (· == 0)
    let reach (start : Array Bool) : Array Bool := Id.run do
      let mut good := start
      let mut changed := true
      while changed do
        changed := false
        for i in [0:nodes.size] do
          if !good[i]! && (edges[i]!).any (fun j => good[j]!) then
            good := good.set! i true
            changed := true
      return good
    let gGood := reach geomCo
    let fGood := reach formCo
    let geomTrapped := (gGood.filter (!·)).size
    let formalTrapped := (fGood.filter (!·)).size
    let ghosts := ((Array.range nodes.size).filter fun i => geomCo[i]! && !formCo[i]!).size
    return s!"seeds {nSeeds} nodes {nodes.size} geomTrapped {geomTrapped} formalTrapped {formalTrapped} ghosts {ghosts}"

def formalMain (args : List String) : IO Unit := do
  let cap := (args[1]?.bind String.toNat?).getD 20000
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (formalLine cap imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --realgap FILE : how much of the virtual overlap graph (all displacement-0 seeds, no language) is realised
-- by the language: virtual nodes, actual-overlap nodes, virtual nodes missing from the actual graph.
def realgapLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 20000 do
      let (x, y, t) := nodes[head]!
      head := head + 1
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            if (ids[k]?).isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
    let ov ← actualOverlapsM imgs g Lam lo hi
    let mut act : Std.HashSet String := {}
    for (x, y, t) in ov.nodes do act := act.insert (key x y t)
    let missing := nodes.filter fun (x, y, t) => !act.contains (key x y t)
    let offDiag := nodes.filter fun (x, y, t) => !(x == y && vIsZero t)
    let missingOff := missing.filter fun (x, y, t) => !(x == y && vIsZero t)
    return s!"virtual {nodes.size} actual {ov.nodes.size} virtual-not-realised {missing.size} (off-diagonal {missingOff.size} of {offDiag.size})"

def realgapMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (realgapLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --tradius FILE : spectral radius of the non-diagonal part T of the virtual overlap graph (all
-- displacement-0 seeds), by exact integer walk counts: ratio of total walk counts of length 80 and 79 inside T,
-- printed next to the Perron root bracket. The strong form (diagonal is the only closed class) holds iff rho_T < beta.
def tradiusLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 20000 do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            es := es.push tgt
      edges := edges.push es
    if nodes.size > 20000 then return "graph too large"
    let isT : Array Bool := nodes.map fun (x, y, t) => !(x == y && vIsZero t)
    let nn := nodes.size
    let mut vec : Array Nat := (Array.range nn).map fun i => if isT[i]! then 1 else 0
    let mut prevS : Nat := 0
    let mut curS : Nat := vec.foldl (· + ·) 0
    for _ in [0:80] do
      let mut nv : Array Nat := Array.replicate nn 0
      for i in [0:nn] do
        if isT[i]! then
          let mut s : Nat := 0
          for j in edges[i]! do
            if isT[j]! then s := s + vec[j]!
          nv := nv.set! i s
      vec := nv
      prevS := curS
      curS := vec.foldl (· + ·) 0
    let ratio : Rat := if prevS == 0 then 0 else (curS : Rat) / (prevS : Rat)
    -- exact structure of the recurrent part of T: a node is recurrent if it reaches itself inside T; it is a
    -- branching node if two (counted with multiplicity) of its T-children lie in its own strongly connected class
    let mut reach : Array (Array Bool) := Array.replicate nn #[]
    for s0 in [0:nn] do
      if isT[s0]! then
        let mut seen : Array Bool := Array.replicate nn false
        let mut stack : List Nat := []
        for j in edges[s0]! do
          if isT[j]! && !seen[j]! then
            seen := seen.set! j true
            stack := j :: stack
        while !stack.isEmpty do
          match stack with
          | [] => pure ()
          | u :: rest =>
            stack := rest
            for j in edges[u]! do
              if isT[j]! && !seen[j]! then
                seen := seen.set! j true
                stack := j :: stack
        reach := reach.set! s0 seen
    let mut recurrent := 0
    let mut branching := 0
    for i in [0:nn] do
      if isT[i]! && (reach[i]!)[i]! then
        recurrent := recurrent + 1
        let own := (edges[i]!).filter fun j => isT[j]! && (reach[j]!)[i]!
        if own.size ≥ 2 then branching := branching + 1
    return s!"T-nodes {isT.toList.filter id |>.length} rho_T~{ratDec ratio 6} recurrent {recurrent} branching {branching} beta in [{ratDec lo 6},{ratDec hi 6}]"

def tradiusMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (tradiusLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --trapshape FILE : the closed classes of the virtual overlap graph (displacement-0 seeds) that avoid the
-- diagonal, and for each: its size, its displacement-0 nodes (x,y,0) with x != y, and how many of those have
-- equal tile lengths Lambda_x = Lambda_y.
def trapshapeLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    -- right-aligned seeds (common end, t = Lambda_a - Lambda_b); reflection exchanges them with the left-aligned ones
    for a in [0:n] do
      for b in [0:n] do
        let tr := vsub Lam[a]! Lam[b]!
        if a != b && !(ids.contains (key a b tr)) && (← valid a b tr) then
          ids := ids.insert (key a b tr) nodes.size
          nodes := nodes.push (a, b, tr)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 20000 do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > 20000 then return "graph too large"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && vIsZero t
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    if bad.isEmpty then return "no trapped node"
    -- reachability among bad nodes (bad nodes only have bad children)
    let mut reach : Array (Array Bool) := Array.replicate nn #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nn false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in edges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    -- terminal classes: s0 whose every reachable node reaches back
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let mut done : Array Bool := Array.replicate nn false
    let mut report : List String := []
    for s0 in terminal do
      if !done[s0]! then
        let cls := terminal.filter fun w => (reach[s0]!)[w]! && (reach[w]!)[s0]!
        for w in cls do done := done.set! w true
        let zeroNodes := cls.filter fun w => let (x, y, t) := nodes[w]!; x != y && vIsZero t
        let mut endNodes := 0
        for w in cls do
          let (x, y, t) := nodes[w]!
          if x != y && (← mSign g (vsub (vsub Lam[x]! Lam[y]!) t) lo hi) == 0 then endNodes := endNodes + 1
        let eqLen := zeroNodes.filter fun w => let (x, y, _) := nodes[w]!; Lam[x]! == Lam[y]!
        report := report ++ [s!"[size {cls.length} t0 {zeroNodes.length} t0-equal-length {eqLen.length} end-aligned {endNodes}]"]
    return s!"closed classes {report.length} {report}"

def trapshapeMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (trapshapeLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --leftchain FILE : for every node of the virtual overlap graph (displacement-0 seeds), follow the
-- end-chain: the child whose pair contains the later tile's starting point. Its displacement is the
-- Dumont-Thomas expansion of the offset; it reaches displacement 0 (a shared cut) iff the expansion is finite.
-- Reports how many nodes have a finite end-chain and how many cycle without a shared cut.
def leftchainLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 20000 do
      let (x, y, t) := nodes[head]!
      head := head + 1
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            if (ids[k]?).isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
    if nodes.size > 20000 then return "graph too large"
    -- end-chain step: if t > 0 the b-tile starts inside a; take the a-subtile containing beta*t and b's first
    -- subtile. If t < 0 symmetric. If t = 0 the chain has reached a shared cut.
    let step (x y : Nat) (t : Poly) : MemoM (Option (Nat × Nat × Poly)) := do
      let st ← mSign g t lo hi
      if st == 0 then return none
      let bt := mulBeta g t
      if st > 0 then
        for i in [0:imgsA[x]!.size] do
          let r := vsub bt offsets[x]![i]!
          if (← mSign g r lo hi) ≥ 0 && (← mSign g (vsub Lam[(imgsA[x]!)[i]!]! r) lo hi) > 0 then
            return some ((imgsA[x]!)[i]!, (imgsA[y]!)[0]!, r)
        return none
      else
        let mt := vsub (vzero d) bt
        for j in [0:imgsA[y]!.size] do
          let r := vsub mt offsets[y]![j]!
          if (← mSign g r lo hi) ≥ 0 && (← mSign g (vsub Lam[(imgsA[y]!)[j]!]! r) lo hi) > 0 then
            return some ((imgsA[x]!)[0]!, (imgsA[y]!)[j]!, vsub (vzero d) r)
        return none
    let mut finite := 0
    let mut cyclic := 0
    let mut cycEx : List String := []
    for (x0, y0, t0) in nodes do
      if !vIsZero t0 then
        let mut cur := (x0, y0, t0)
        let mut seen : Std.HashSet String := {}
        let mut res := 0
        let mut it := 0
        while res == 0 && it < 500 do
          it := it + 1
          let (x, y, t) := cur
          if vIsZero t then res := 1
          else if seen.contains (key x y t) then res := 2
          else
            seen := seen.insert (key x y t)
            match ← step x y t with
            | some nx => cur := nx
            | none => res := 3
        if res == 1 then finite := finite + 1
        else
          cyclic := cyclic + 1
          if cycEx.length < 2 then cycEx := cycEx ++ [s!"({x0},{y0},{vecS t0}) res {res}"]
    return s!"nonzero-t nodes {finite + cyclic} end-chain finite {finite} cycling {cyclic} {cycEx}"

def leftchainMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (leftchainLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --svals FILE : for K = 0 every node (a,b,t) has a unique count lift Delta (Lambda.Delta = t) and its overlap
-- length is Lambda.w with w in {e_a - Delta, e_b, e_a, e_b + Delta}. Reports the formal tile count s = 1.w over the
-- virtual graph (displacement-0 seeds): its minimum and how many nodes have s <= 0.
def svalsLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    if d != n then return "reducible (K != 0)"
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 20000 do
      let (x, y, t) := nodes[head]!
      head := head + 1
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            if (ids[k]?).isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
    if nodes.size > 20000 then return "graph too large"
    let A : List (List Rat) := (List.range d).map fun r => (List.range n).map fun x => Lam[x]![r]!
    let mut minS : Int := 1000000
    let mut nonpos := 0
    let mut hist : Std.HashMap Int Nat := {}
    let mut ex : List String := []
    for (a, b, t) in nodes do
      match solveLinQ A ((List.range d).map fun r => t[r]!) n with
      | none => return "lift failed"
      | some dl =>
        let sumD : Rat := dl.foldl (· + ·) 0
        if sumD.den != 1 then return "non-integral lift"
        let sD : Int := sumD.num
        let st ← mSign g t lo hi
        let aEndsFirst := (← mSign g (vsub (vadd t Lam[b]!) Lam[a]!) lo hi) ≥ 0
        let s : Int := if st ≥ 0 then (if aEndsFirst then 1 - sD else 1) else (if aEndsFirst then 1 else 1 + sD)
        hist := hist.insert s ((hist[s]?.getD 0) + 1)
        if s < minS then minS := s
        if s ≤ 0 then
          nonpos := nonpos + 1
          if ex.length < 2 then ex := ex ++ [s!"({a},{b},{vecS t}) Delta {dl} s {s}"]
    let hs := (hist.toList.map fun (k, v) => s!"{k}:{v}")
    return s!"nodes {nodes.size} min s {minS} nonpositive {nonpos} hist {hs} {ex}"

def svalsMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (svalsLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --lifttrap FILE : the Parikh lift of the virtual overlap graph. Nodes (a,b,Delta), Delta in Z^n the
-- prefix-count difference (t = Lambda.Delta); children Delta' = M Delta + cnt_b(j) - cnt_a(i). Seeds (a,b,0), a != b.
-- A Parikh coincidence is (c,c,0) with Delta = 0. For each closed class that avoids Parikh coincidences, its
-- displacement-0 nodes are split into: genuine (Delta = 0, a != b, Lambda_a != Lambda_b), equal length
-- (Delta = 0, Lambda_a = Lambda_b), kernel (Delta != 0 in K, i.e. t = 0 with different prefix counts).
def lifttrapLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let M : Array (Array Int) := (incMat n imgs).map fun r => r.map fun q => q.num
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (dl : Array Int) := s!"{x},{y},{dl.toList}"
    let zeroD : Array Int := Array.replicate n 0
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly × Array Int) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b zeroD) nodes.size
          nodes := nodes.push (a, b, vzero d, zeroD)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 20000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t, dl) := nodes[head]!
      head := head + 1
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let dl' := (Array.range n).map fun r => Md[r]! + cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let k := key xi yj dl'
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u, dl')
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"lift > {cap} nodes (infinite cover or too large)"
    let nn := nodes.size
    let isZ (dl : Array Int) : Bool := dl.all (· == 0)
    let mut good : Array Bool := nodes.map fun (x, y, _, dl) => x == y && isZ dl
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    if bad.isEmpty then return s!"lift {nn} nodes, no Parikh trap"
    let mut reach : Array (Array Bool) := Array.replicate nn #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nn false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in edges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let mut done : Array Bool := Array.replicate nn false
    let mut report : List String := []
    for s0 in terminal do
      if !done[s0]! then
        let cls := terminal.filter fun w => (reach[s0]!)[w]! && (reach[w]!)[s0]!
        for w in cls do done := done.set! w true
        let z := cls.filter fun w => let (_, _, t, _) := nodes[w]!; vIsZero t
        let genuine := z.filter fun w => let (x, y, _, dl) := nodes[w]!; isZ dl && x != y && Lam[x]! != Lam[y]!
        let eqlen := z.filter fun w => let (x, y, _, dl) := nodes[w]!; isZ dl && x != y && Lam[x]! == Lam[y]!
        let kern := z.filter fun w => let (_, _, _, dl) := nodes[w]!; !isZ dl
        let kernDiag := kern.filter fun w => let (x, y, _, _) := nodes[w]!; x == y
        -- end degeneracy: the two tiles end at the same real point (Lambda_x = t + Lambda_y) but the Parikh end
        -- positions differ (e_x != Delta + e_y); genuine end alignment when they agree
        let mut endKern := 0
        let mut endGen := 0
        for w in cls do
          let (x, y, t, dl) := nodes[w]!
          if (← mSign g (vsub (vsub Lam[x]! Lam[y]!) t) lo hi) == 0 then
            let pe := (Array.range n).map fun r => (if r == x then (1 : Int) else 0) - (if r == y then 1 else 0) - dl[r]!
            if isZ pe then endGen := endGen + 1 else endKern := endKern + 1
        -- overlap vectors w_v (Lambda.w_v = overlap length): e_x - Delta, e_y, e_x, e_y + Delta by case; their span is
        -- M-invariant (sum of children's w = M w_v), so it is all of Q^n when the characteristic polynomial is irreducible
        let mut ws : Array (Array Rat) := #[]
        for w in cls do
          let (x, y, t, dl) := nodes[w]!
          let st ← mSign g t lo hi
          let aEndsFirst := (← mSign g (vsub (vadd t Lam[y]!) Lam[x]!) lo hi) ≥ 0
          let ex : Array Int := (Array.range n).map fun r => if r == x then 1 else 0
          let ey : Array Int := (Array.range n).map fun r => if r == y then 1 else 0
          let wv : Array Int := if st ≥ 0 then (if aEndsFirst then (Array.range n).map (fun r => ex[r]! - dl[r]!) else ey)
            else (if aEndsFirst then ex else (Array.range n).map (fun r => ey[r]! + dl[r]!))
          let wq : Array Rat := wv.map (fun (z : Int) => ((z : Int) : Rat))
          ws := ws.push wq
        let wr := rank ws
        -- neutral potentials: for lambda = +1 and -1, every rational left eigenvector eta (eta M = lambda eta) gives
        -- h_s = eta(Delta) (start difference) and h_e = eta(e_x - e_y - Delta) (end difference); a diagonal node has both 0.
        -- Count class nodes where some eta has (h_s, h_e) != (0, 0).
        let Mq := incMat n imgs
        let (_, factsE) ← mFacts imgs
        let mut etas : List (List Rat) := []
        for (f, m) in factsE do
          let fm := f.map (· / f.back!)
          if fm != g then
            let c ← mClassify fm
            let nonContr := (f.size == 2 && (f[0]! == 0 || ratAbs f[0]! == 1)) || (containsText c "on-circle=" && !containsText c "on-circle=0") || containsText c "ON" || containsText c "contains -1" || (cyc.any fun (_, p) => p == fm)
            if nonContr then
              let Fm := powM (evalMat f Mq) m
              let rowsT : List (List Rat) := (List.range n).map fun col => (List.range n).map fun r => Fm[r]![col]!
              etas := etas ++ nullspaceQ rowsT n
        let mut blocked := 0
        for w in cls do
          let (x, y, _, dl) := nodes[w]!
          let nz := etas.any fun e =>
            let hs := (List.range n).foldl (fun (s : Rat) (r : Nat) => s + e[r]! * (((dl[r]! : Int)) : Rat)) (0 : Rat)
            let he := e[x]! - e[y]! - hs
            hs != 0 || he != 0
          if nz then blocked := blocked + 1
        -- conserved charge: for zeta = +1, -1 and the rational left eigenspace eta M = zeta eta (basis eta_m), solve for
        -- (c, h) with Q(a,b,Delta) = sum_m c_m eta_m(Delta) + h(a) - h(b) and Q(child) = zeta Q(parent) on every class edge
        -- (edge constraint: eta(q) + h(a') - h(b') - zeta (h(a) - h(b)) = 0, q = Delta' - M Delta). Report, per zeta, the
        -- dimension of nontrivial solutions and the number of class nodes where some solution has Q != 0.
        let inCls : Std.HashSet Nat := cls.foldl (fun s w => s.insert w) {}
        let mut chargeRep : List String := []
        for zeta in [(1 : Int), -1] do
          let rowsZ : List (List Rat) := (List.range n).map fun col => (List.range n).map fun r =>
            ((M[r]![col]! : Int) : Rat) - (if r == col then ((zeta : Int) : Rat) else 0)
          let basis := nullspaceQ rowsZ n
          let k := basis.length
          let ev (e : List Rat) (v : Array Int) : Rat :=
            (List.range n).foldl (fun s r => s + e[r]! * (((v[r]! : Int)) : Rat)) 0
          let mut cons : List (List Rat) := []
          for w in cls do
            let (x, y, _, dl) := nodes[w]!
            let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
            for c in edges[w]! do
              if inCls.contains c then
                let (x', y', _, dl') := nodes[c]!
                let q : Array Int := (Array.range n).map fun r => dl'[r]! - Md[r]!
                let hpart : List Rat := (List.range n).map fun r =>
                  (if r == x' then (1 : Rat) else 0) - (if r == y' then 1 else 0)
                    - ((zeta : Int) : Rat) * ((if r == x then (1 : Rat) else 0) - (if r == y then 1 else 0))
                cons := cons ++ [(basis.map fun e => ev e q) ++ hpart]
          let sols := nullspaceQ cons (k + n)
          -- discard the trivial solution (c = 0, h constant): it gives Q = 0 everywhere
          let mut charged := 0
          let mut nontriv := 0
          for sol in sols do
            let qv : List Rat := cls.map fun w =>
              let (x, y, _, dl) := nodes[w]!
              (List.range k).foldl (fun s m => s + sol[m]! * ev basis[m]! dl) 0 + sol[k + x]! - sol[k + y]!
            if qv.any (· != 0) then nontriv := nontriv + 1
          for w in cls do
            let (x, y, _, dl) := nodes[w]!
            let nz := sols.any fun sol =>
              (List.range k).foldl (fun s m => s + sol[m]! * ev basis[m]! dl) 0 + sol[k + x]! - sol[k + y]! != 0
            if nz then charged := charged + 1
          -- distinct values of a generic charge (sum of the nontrivial solutions with distinct weights)
          let mut vals : List Rat := []
          if charged == cls.length && sols.length > 0 then
            for w in cls do
              let (x, y, _, dl) := nodes[w]!
              let qv := (List.range sols.length).foldl (fun acc si =>
                let sol := sols[si]!
                acc + ((si + 1 : Nat) : Rat) * ((List.range k).foldl (fun s m => s + sol[m]! * ev basis[m]! dl) 0 + sol[k + x]! - sol[k + y]!)) 0
              if !vals.contains qv then vals := qv :: vals
          chargeRep := chargeRep ++ [s!"zeta={zeta}: eigvecs {k} charges {nontriv} charged {charged}/{cls.length} values {vals.length}"]
        -- rotating charges: for r in 2,3,4,6, the r-step class graph with M^r and eigenvalue 1 of M^r (covers every
        -- root of unity of order dividing r); report the smallest r whose charge is nonzero on every class node.
        let mut rFull : Nat := 0
        for r in [2, 3, 4, 6] do
          if rFull == 0 then
            let Mr : Array (Array Int) := (List.range (r - 1)).foldl (fun A _ =>
              (Array.range n).map fun i => (Array.range n).map fun j =>
                (List.range n).foldl (fun s l => s + A[i]![l]! * M[l]![j]!) 0) M
            -- r-step successors inside the class
            let mut succ : Array (List Nat) := Array.replicate nn []
            for w in cls do
              let mut cur : List Nat := [w]
              for _ in [0:r] do
                cur := (cur.flatMap fun u => (edges[u]!).toList.filter (inCls.contains ·)).eraseDups
              succ := succ.set! w cur
            let rowsZ : List (List Rat) := (List.range n).map fun col => (List.range n).map fun i =>
              ((Mr[i]![col]! : Int) : Rat) - (if i == col then (1 : Rat) else 0)
            let basis := nullspaceQ rowsZ n
            let k := basis.length
            let ev (e : List Rat) (v : Array Int) : Rat :=
              (List.range n).foldl (fun s i => s + e[i]! * (((v[i]! : Int)) : Rat)) 0
            let mut cons : List (List Rat) := []
            for w in cls do
              let (x, y, _, dl) := nodes[w]!
              let Md : Array Int := (Array.range n).map fun i => (List.range n).foldl (fun s c => s + Mr[i]![c]! * dl[c]!) 0
              for c in succ[w]! do
                let (x', y', _, dl') := nodes[c]!
                let q : Array Int := (Array.range n).map fun i => dl'[i]! - Md[i]!
                let hpart : List Rat := (List.range n).map fun i =>
                  (if i == x' then (1 : Rat) else 0) - (if i == y' then 1 else 0)
                    - ((if i == x then (1 : Rat) else 0) - (if i == y then 1 else 0))
                cons := cons ++ [(basis.map fun e => ev e q) ++ hpart]
            let sols := nullspaceQ cons (k + n)
            let full := cls.all fun w =>
              let (x, y, _, dl) := nodes[w]!
              sols.any fun sol =>
                (List.range k).foldl (fun s m => s + sol[m]! * ev basis[m]! dl) 0 + sol[k + x]! - sol[k + y]! != 0
            if full then rFull := r
        chargeRep := chargeRep ++ [s!"rotating full at r={rFull}"]
        -- swap closure: (a,b,Delta) -> (b,a,-Delta)
        let mut swapIn := 0
        for w in cls do
          let (x, y, _, dl) := nodes[w]!
          match ids[key y x (dl.map (fun z => -z))]? with
          | some j => if inCls.contains j then swapIn := swapIn + 1
          | none => pure ()
        chargeRep := chargeRep ++ [s!"swapInClass {swapIn}/{cls.length}"]
        report := report ++ [s!"[size {cls.length} t0 {z.length}: genuine {genuine.length} equal-length {eqlen.length} kernel {kern.length} (same letter {kernDiag.length}); ends aligned: genuine {endGen} kernel {endKern}; span of overlap vectors rank {wr} of {n}; neutral eigenvectors {etas.length}, nodes with a nonzero neutral potential {blocked} of {cls.length}; CHARGE {"; ".intercalate chargeRep}]"]
    return s!"lift {nn} nodes, closed Parikh classes {report.length} {report}"


structure CF where
  re : Float
  im : Float
deriving Inhabited
def cfAdd (a b : CF) : CF := ⟨a.re + b.re, a.im + b.im⟩
def cfSub (a b : CF) : CF := ⟨a.re - b.re, a.im - b.im⟩
def cfMul (a b : CF) : CF := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def cfDiv (a b : CF) : CF :=
  let d := b.re * b.re + b.im * b.im
  ⟨(a.re * b.re + a.im * b.im) / d, (a.im * b.re - a.re * b.im) / d⟩
def cfAbs (a : CF) : Float := Float.sqrt (a.re * a.re + a.im * a.im)
/-- Durand–Kerner roots of a nonzero rational polynomial (floating point, diagnostic only). -/
def floatRoots (f : Poly) : Array CF := Id.run do
  let f := trim f
  let deg := f.size - 1
  if deg ≤ 0 then return #[]
  let lc : Float := Float.ofScientific f.back!.num.natAbs false 0 * (if f.back!.num < 0 then -1 else 1) / Float.ofNat f.back!.den
  let cf : Array Float := f.map fun c => (Float.ofScientific c.num.natAbs false 0 * (if c.num < 0 then -1 else 1) / Float.ofNat c.den) / lc
  let ev (z : CF) : CF := Id.run do
    let mut r : CF := ⟨0, 0⟩
    for i in (List.range cf.size).reverse do
      r := cfAdd (cfMul r z) ⟨cf[i]!, 0⟩
    return r
  let mut zs : Array CF := (Array.range deg).map fun k =>
    let t := 0.4 + 2.0 * 3.141592653589793 * (Float.ofNat k) / (Float.ofNat deg)
    let rad := 1.0 + (Float.ofNat k) * 0.01
    ⟨rad * Float.cos t, rad * Float.sin t⟩
  for _ in [0:3000] do
    let mut nz := zs
    for i in [0:deg] do
      let mut den : CF := ⟨1, 0⟩
      for j in [0:deg] do
        if i != j then den := cfMul den (cfSub zs[i]! zs[j]!)
      nz := nz.set! i (cfSub zs[i]! (cfDiv (ev zs[i]!) den))
    zs := nz
  return zs

/-- Integer Hermite-style basis of the ℤ-span of integer vectors (rows), by gcd elimination. -/
partial def intRowBasis (rows : Array (Array Int)) (d : Nat) : Array (Array Int) := Id.run do
  let mut R := rows.filter (fun r => r.any (· != 0))
  let mut basis : Array (Array Int) := #[]
  for col in [0:d] do
    -- eliminate column `col` among the remaining rows by repeated Euclid
    let mut go := true
    while go do
      let nz := (List.range R.size).filter fun i => R[i]![col]! != 0
      match nz with
      | [] => go := false
      | [i] =>
        basis := basis.push R[i]!
        R := (List.range R.size).filter (· != i) |>.toArray.map (R[·]!)
        go := false
      | _ =>
        let piv := nz.foldl (fun b i => if R[i]![col]!.natAbs < R[b]![col]!.natAbs then i else b) nz.head!
        let pr := R[piv]!
        R := (List.range R.size).toArray.map fun i =>
          if i == piv || R[i]![col]! == 0 then R[i]! else
            let q := R[i]![col]! / pr[col]!
            (List.range d).toArray.map fun c => R[i]![c]! - q * pr[c]!
        R := R.filter (fun r => r.any (· != 0))
  return basis


/-- Product in `ℚ(β)` (power basis mod the monic minimal polynomial `g`). -/
def mulQB (g : Poly) (v w : Array Rat) : Array Rat := Id.run do
  let d := g.size - 1
  let mut acc := vzero d
  let mut pw := v
  for k in [0:w.size] do
    acc := vadd acc (pw.map (· * w[k]!))
    pw := mulBeta g pw
  return acc

/-- `β⁻¹` in the power basis: `β · h(β) = -g₀` with `h(x) = Σ_{k≥1} gₖ x^{k-1}`. -/
def betaInv (g : Poly) : Array Rat :=
  let d := g.size - 1
  let g0 := g[0]!
  (Array.range d).map fun k => -(g[k+1]!) / g0

/-- **Cylinder seeds** (proven superset of the real overlaps): every lattice offset `u` of the
length module with physical value in the overlap window and every conjugate coordinate within
twice the window radius.  Returns (letter-pair candidates are tested exactly by the caller). -/
-- Gram–Schmidt (float): orthogonal vectors and μ coefficients
def gsFloat (B : Array (Array Float)) : Array (Array Float) × Array (Array Float) := Id.run do
  let m := B.size
  let dot (u v : Array Float) : Float := (List.range u.size).foldl (fun a i => a + u[i]! * v[i]!) 0
  let mut bs : Array (Array Float) := #[]
  let mut mu : Array (Array Float) := Array.replicate m (Array.replicate m 0)
  for i in [0:m] do
    let mut v := B[i]!
    for j in [0:i] do
      let q := dot B[i]! bs[j]! / dot bs[j]! bs[j]!
      mu := mu.set! i (mu[i]!.set! j q)
      v := (Array.range v.size).map fun k => v[k]! - q * bs[j]![k]!
    bs := bs.push v
  return (bs, mu)

-- LLL (δ = 3/4) on float rows; returns reduced rows and the unimodular integer transform U (reduced = U · B)
partial def lllFloat (B0 : Array (Array Float)) : Array (Array Float) × Array (Array Int) := Id.run do
  let m := B0.size
  let dot (u v : Array Float) : Float := (List.range u.size).foldl (fun a i => a + u[i]! * v[i]!) 0
  let mut B := B0
  let mut U : Array (Array Int) := (Array.range m).map fun r => (Array.range m).map fun c => if r == c then 1 else 0
  let mut k := 1
  let mut guard := 0
  while k < m && guard < 100000 do
    guard := guard + 1
    for jj in [0:k] do
      let j := k - 1 - jj
      let (_, mu) := gsFloat B
      let q := mu[k]![j]!.round
      if q != 0 then
        let qi : Int := if q < 0 then -((-q).toUInt64.toNat : Int) else (q.toUInt64.toNat : Int)
        B := B.set! k ((Array.range B[k]!.size).map fun c => B[k]![c]! - q * B[j]![c]!)
        U := U.set! k ((Array.range m).map fun c => U[k]![c]! - qi * U[j]![c]!)
    let (bs, mu) := gsFloat B
    if dot bs[k]! bs[k]! ≥ (0.75 - mu[k]![k-1]! ^ 2) * dot bs[k-1]! bs[k-1]! then
      k := k + 1
    else
      let tB := B[k]!; B := B.set! k B[k-1]!; B := B.set! (k-1) tB
      let tU := U[k]!; U := U.set! k U[k-1]!; U := U.set! (k-1) tU
      k := max 1 (k - 1)
  return (B, U)

-- Fincke–Pohst: all integer vectors c with ‖Σ c_i B_i‖² ≤ R2 (complete enumeration of the ball)
partial def ballEnum (B : Array (Array Float)) (R2 : Float) : Array (Array Int) := Id.run do
  let m := B.size
  let dot (u v : Array Float) : Float := (List.range u.size).foldl (fun a i => a + u[i]! * v[i]!) 0
  let (bs, mu) := gsFloat B
  let nrm : Array Float := bs.map fun v => dot v v
  -- iterative depth-first search from the last coordinate down
  let mut out : Array (Array Int) := #[]
  let mut c : Array Int := Array.replicate m 0
  let mut rem : Array Float := Array.replicate (m + 1) 0   -- rem[i] = budget left for coords < i
  let mut hi : Array Int := Array.replicate m 0
  rem := rem.set! m R2
  -- set range for coordinate i given c_{>i}
  let center (c : Array Int) (i : Nat) : Float :=
    -((List.range m).foldl (fun a j => if j > i then a + mu[j]![i]! * Float.ofInt c[j]! else a) 0)
  let toI (x : Float) : Int := if x < 0 then -(((-x).toUInt64.toNat : Nat) : Int) else ((x.toUInt64.toNat : Nat) : Int)
  let range (c : Array Int) (rem : Array Float) (i : Nat) : Int × Int :=
    let ctr := center c i
    let r := Float.sqrt (max 0 (rem[i+1]! / nrm[i]!)) + 1e-9
    (toI (ctr - r).ceil, toI (ctr + r).floor)
  let mut i := m - 1
  let (l0, h0) := range c rem i
  c := c.set! i l0; hi := hi.set! i h0
  let mut fin := false
  while !fin do
    if c[i]! > hi[i]! then
      -- exhausted this level: go up
      if i + 1 ≥ m then fin := true
      else
        i := i + 1
        c := c.set! i (c[i]! + 1)
    else
      let ctr := center c i
      let dlt := Float.ofInt c[i]! - ctr
      let used := nrm[i]! * dlt * dlt
      let r := rem[i+1]! - used
      if r < -1e-9 then
        c := c.set! i (c[i]! + 1)
      else
        rem := rem.set! i r
        if i == 0 then
          out := out.push c
          c := c.set! 0 (c[0]! + 1)
        else
          i := i - 1
          let (l, h) := range c rem i
          c := c.set! i l; hi := hi.set! i h
  return out

def cylinderOffsets (g : Poly) (Lam : Array (Array Rat)) (imgsA : Array (Array Nat))
    (physHalf? : Option Float := none) :
    Array (Array Rat) × String := Id.run do
  let n := Lam.size
  let d := g.size - 1
  let rts := floatRoots g
  let bi := (List.range rts.size).foldl (fun b i => if rts[i]!.re > rts[b]!.re then i else b) 0
  let beta := rts[bi]!
  -- non-Perron places: real roots, and one of each complex pair
  let places := (List.range rts.size).filter fun i =>
    i != bi && rts[i]!.im ≥ -1e-12
  let ratF (q : Rat) : Float := Float.ofScientific q.num.natAbs false 0 *
    (if q.num < 0 then -1 else 1) / Float.ofNat q.den
  let embed (v : Array Rat) (z : CF) : CF := Id.run do
    let mut acc : CF := ⟨0, 0⟩
    let mut pw : CF := ⟨1, 0⟩
    for k in [0:v.size] do
      acc := cfAdd acc (cfMul ⟨ratF v[k]!, 0⟩ pw)
      pw := cfMul pw z
    return acc
  let lenP : Array Float := Lam.map fun v => (embed v beta).re
  let lmax := lenP.foldl max 0
  -- window radius per place: max |σ_i(prefix length)| / (1 - |r_i|), doubled for differences
  let radius : Array Float := places.toArray.map fun i => Id.run do
    let z := rts[i]!
    let mut m : Float := 0
    for w in imgsA do
      let mut acc : CF := ⟨0, 0⟩
      for c in w do
        m := max m (cfAbs acc)
        acc := cfAdd acc (embed Lam[c]! z)
      m := max m (cfAbs acc)
    return 2.0 * m / (1.0 - cfAbs z) + 1e-6
  -- integer basis of the module (scale by common denominator)
  let den := Lam.foldl (fun acc v => v.foldl (fun a q => Nat.lcm a q.den) acc) 1
  let rowsZ : Array (Array Int) := Lam.map fun v => v.map fun q => (q * (den : Rat)).num
  let B := intRowBasis rowsZ d
  if B.size != d then return (#[], s!"basisRank {B.size} != {d}")
  -- real coordinate map: [physical, then re/im per place]
  let coords (v : Array Rat) : Array Float := Id.run do
    let mut out : Array Float := #[(embed v beta).re]
    for i in places do
      let e := embed v rts[i]!
      out := out.push e.re
      if rts[i]!.im > 1e-12 then out := out.push e.im
    return out
  let half : Array Float := Id.run do
    let mut out : Array Float := #[physHalf?.getD lmax]
    for k in [0:places.length] do
      let i := places[k]!
      out := out.push radius[k]!
      if rts[i]!.im > 1e-12 then out := out.push radius[k]!
    return out
  let Bq : Array (Array Rat) := B.map fun r => r.map fun (z : Int) => ((z : Rat) / (den : Rat))
  let Em : Array (Array Float) := Bq.map coords   -- d × d, row k = coords of basis k
  -- scaled embedding: the cylinder is the unit box |y_j| ≤ 1, contained in the ball ‖y‖² ≤ m
  let m := d
  let Es : Array (Array Float) := Em.map fun r => (Array.range m).map fun j => r[j]! / half[j]!
  -- LLL-reduce (integer transform U tracked exactly) so the ball enumeration is tight
  let (Rs, U) := lllFloat Es
  -- Fincke–Pohst: every integer combination of Rs inside the ball (complete; ball ⊇ box)
  let cands := ballEnum Rs ((m.toFloat) * (1.0 + 1e-9) + 1e-9)
  let mut out : Array (Array Rat) := #[]
  for cv in cands do
    let ys : Array Float := (Array.range m).map fun j =>
      (List.range m).foldl (fun acc k => acc + Float.ofInt cv[k]! * Rs[k]![j]!) 0
    if ys.all (fun y => y.abs ≤ 1.0 + 1e-9) then
      -- original coefficients: cv · U, then exact point in Q(β)
      let co : Array Int := (Array.range m).map fun j =>
        (List.range m).foldl (fun acc k => acc + cv[k]! * U[k]![j]!) 0
      let u : Array Rat := (Array.range d).map fun c =>
        (List.range m).foldl (fun (acc : Rat) k => acc + ((co[k]! : Int) : Rat) * Bq[k]![c]!) 0
      out := out.push u
  return (out, s!"cylinderPoints {out.size} box {cands.size}")

-- usage: --cutfree FILE : u-level overlap graph seeded by ALL real overlaps (supertile sigma^K(a), |word| <= 60,
-- same-letter return r1 != r2, positive overlap). Exact Q(beta). Reports trap nodes (never reach coincidence), how many
-- are left-aligned (t = 0) or right-aligned (t + l_y = l_x), and how many trap nodes have NO aligned node among their
-- descendants (cut-free traps).
def cutfreeLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    -- Pisot pre-filter on the Perron factor: otherwise the overlap graph is infinite
    let gr := floatRoots g
    if (gr.filter (fun z => cfAbs z ≥ 1.0 - 1e-9)).size > 1 then return "nonPisotPerron" else
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    -- one memo key for g per system (mSign rebuilt it on every call)
    let gk := reprStr g.toList ++ "#" ++ ratS lo
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSignK gk g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSignK gk g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{reprStr t.toList}"
    -- float model of lengths (filter only; every acceptance is decided exactly)
    let betaF : Float := gr.foldl (fun m z => if z.re > m then z.re else m) 0
    let ratF (q : Rat) : Float := Float.ofScientific q.num.natAbs false 0 *
      (if q.num < 0 then -1 else 1) / Float.ofNat q.den
    let lenF : Array Float := Lam.map fun v =>
      (List.range v.size).foldl (fun acc k => acc + ratF v[k]! * betaF ^ (Float.ofNat k)) 0
    let physF (D : Array Int) : Float :=
      (List.range n).foldl (fun acc c => acc + Float.ofInt D[c]! * lenF[c]!) 0
    let lamOf (D : Array Int) : Poly :=
      (List.range n).foldl (fun acc c => vadd acc ((Lam[c]!).map (fun q => q * (D[c]! : Rat)))) (vzero d)
    let eps : Float := 1e-6
    -- seeds: real overlaps (x, y, Δ − s), Δ = pair displacement, s = same-letter return,
    -- enumerated as deduplicated integer Parikh vectors with a sorted window query on s
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    let mut tried : Std.HashSet String := {}
    let mut nExact := 0
    let mut nFloatCut := 0
    let mut seedLev : Array Nat := #[]
    -- adaptive depth: stop a root once two consecutive levels add no new seed (saturation);
    -- otherwise report the miss (cap reached before saturation)
    let wCap := 1500
    let mut unsaturated := 0
    for a in [0:n] do
      let mut w : Array Nat := #[a]
      let mut k := 0
      let mut stale := 0
      while k < 60 && w.size ≤ wCap && stale < 2 do
        let before := nodes.size
        let P : Array (Array Int) := Id.run do
          let mut v : Array Int := Array.replicate n 0
          let mut ps := #[]
          for c in w do
            ps := ps.push v
            v := v.set! c (v[c]! + 1)
          return ps
        let mut sSeen : Std.HashSet String := {}
        let mut S : Array (Float × Array Int) := #[]
        for r1 in [0:w.size] do
          for r2 in [0:w.size] do
            if r1 != r2 && w[r1]! == w[r2]! then
              let sv := (List.range n).toArray.map fun c => P[r1]![c]! - P[r2]![c]!
              let sk := toString sv.toList
              if !sSeen.contains sk then
                sSeen := sSeen.insert sk
                S := S.push (physF sv, sv)
        let Ss := S.qsort (fun p q => p.1 < q.1)
        let mut pSeen : Std.HashSet String := {}
        for i in [0:w.size] do
          for j in [0:w.size] do
            let x := w[i]!
            let y := w[j]!
            let dv := (List.range n).toArray.map fun c => P[j]![c]! - P[i]![c]!
            let pk := s!"{x},{y},{dv.toList}"
            if !pSeen.contains pk then
              pSeen := pSeen.insert pk
              let dF := physF dv
              -- need -len y < dF - sF < len x, i.e. sF in (dF - len x, dF + len y)
              let loS := dF - lenF[x]! - eps
              let hiS := dF + lenF[y]! + eps
              -- binary search for the first s with sF > loS
              let mut lo' := 0
              let mut hi' := Ss.size
              while lo' < hi' do
                let mid := (lo' + hi') / 2
                if Ss[mid]!.1 ≤ loS then lo' := mid + 1 else hi' := mid
              let mut q := lo'
              nFloatCut := nFloatCut + (Ss.size - (Ss.size - lo'))
              while q < Ss.size && Ss[q]!.1 < hiS do
                let sv := Ss[q]!.2
                let uv := (List.range n).toArray.map fun c => dv[c]! - sv[c]!
                let ck := s!"{x},{y},{uv.toList}"
                if !tried.contains ck then
                  tried := tried.insert ck
                  let t := lamOf uv
                  if !(x == y && t.all (· == 0)) then
                    if ids[key x y t]?.isNone then
                      nExact := nExact + 1
                      if (← valid x y t) then
                        ids := ids.insert (key x y t) nodes.size
                        nodes := nodes.push (x, y, t)
                        seedLev := seedLev.push k
                q := q + 1
        stale := if nodes.size == before && k ≥ 4 then stale + 1 else (if nodes.size == before then stale else 0)
        w := w.foldl (fun acc c => acc ++ imgsA[c]!) #[]
        k := k + 1
      if stale < 2 then unsaturated := unsaturated + 1
    let nSeeds := nodes.size
    -- closure
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 40000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"seeds {nSeeds}; closure > {cap} nodes"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && t.all (· == 0)
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    let isAl (i : Nat) : Bool := let (_, _, t) := nodes[i]!; t.all (· == 0)
    let mut isRA : Array Bool := Array.replicate nn false
    for i in bad do
      let (x, y, t) := nodes[i]!
      isRA := isRA.set! i ((vsub (vadd t Lam[y]!) Lam[x]!).all (· == 0))
    -- bad nodes that reach an aligned (left or right) bad node
    let mut reachAl : Array Bool := (Array.range nn).map fun i => !good[i]! && (isAl i || isRA[i]!)
    reachAl := reachClosure edges reachAl (fun i => !good[i]!)
    let nAl := (bad.filter isAl).length
    let nRA := (bad.filter fun i => isRA[i]!).length
    let nCF := (bad.filter fun i => !reachAl[i]!).length
    let ncSeeds := (bad.filter (· < nSeeds)).length
    -- seed-depth audit: for each level L, seeds at level L not reachable from lower-level seeds
    let maxLev := seedLev.foldl max 0
    let mut needLev := 0
    let mut newPerLev : Array Nat := #[]
    for L in [0:maxLev+1] do
      let mut reach : Array Bool := Array.replicate nn false
      let mut queue : Array Nat := #[]
      for i in [0:nSeeds] do
        if seedLev[i]! < L then
          reach := reach.set! i true
          queue := queue.push i
      let mut h := 0
      while h < queue.size do
        let j := queue[h]!
        h := h + 1
        for c in edges[j]! do
          if !reach[c]! then
            reach := reach.set! c true
            queue := queue.push c
      let fresh := ((List.range nSeeds).filter fun i => seedLev[i]! == L && !reach[i]!).length
      newPerLev := newPerLev.push fresh
      if fresh > 0 then needLev := L
    return s!"seeds {nSeeds} nodes {nn} trap {bad.length} leftAligned {nAl} rightAligned {nRA} cutFreeTrapNodes {nCF} ncSeeds {ncSeeds} degPerron {d} seedExactChecks {nExact} seedLevelNeeded {needLev} unsaturatedRoots {unsaturated} freshPerLevel {newPerLev.toList}"

/-- Integer vector sum with the result preallocated at its final size (no repeated array expansion). -/
@[inline] def vaddZ (a b : Array Int) : Array Int := Id.run do
  let mut r : Array Int := Array.mkEmpty a.size
  for i in [0:a.size] do r := r.push (a[i]! + b[i]!)
  return r

/-- `β·t` on integer power-basis coordinates (`pc` = the monic polynomial's lower coefficients). -/
def mulBetaZ0 (pc t : Array Int) : Array Int :=
  let d := t.size
  let top := t[d - 1]!
  (Array.range d).map fun j => (if j == 0 then (0 : Int) else t[j - 1]!) - top * pc[j]!

/-- ACTUAL TRAPS, BACKWARD. Same literal-return seeding and exact closure as `cutfreeLine` (seeds are pairs of
overlapping occurrences in one actual supertile σ^k(a), less a same-label return; every acceptance decided in exact
Q(β)). Then: the trap (states that never reach coincidence), its RECURRENT CORE (trap states with a predecessor in the
core, peeled to the fixed point — the trapped state), the OPENINGS (edges from outside the core into it, with the parent
letters and the image positions i, j they use), and the seeds whose forward reach enters the core. Units: the
Euclidean carrier is the adelic one; nonunits additionally need the β-adic window and are flagged. -/
def actualCoreLine (imgs : List (List Nat)) (four : Bool := false) (cap : Nat := 40000) (dump : Bool := false)
    (seam : Bool := false) (cycleOnly : Bool := false) (sccs : Bool := false) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    -- Pisot pre-filter on the Perron factor: otherwise the overlap graph is infinite
    let gr := floatRoots g
    if (gr.filter (fun z => cfAbs z ≥ 1.0 - 1e-9)).size > 1 then return "nonPisotPerron" else
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    -- one memo key for g per system (mSign rebuilt it on every call)
    let gk := reprStr g.toList ++ "#" ++ ratS lo
    let Dz : Nat := Lam.foldl (fun acc v => v.foldl (fun a q => Nat.lcm a q.den) acc) 1
    let toZ (v : Poly) : Array Int := v.map fun q => (q * (Dz : Rat)).num
    if !(g[d]! == 1 && g.all (·.den == 1)) then return "four: Perron factor not monic integral"
    let pcZ : Array Int := (g.extract 0 d).map (·.num)
    -- certified fixed-point bounds on β^j at the bracket's own scale; machine words under the guard wlim
    let scZ : Nat := let w := hi - lo; if w ≤ 0 then 128 else (Nat.log2 (w.den / w.num.natAbs + 1)) + 4
    let pbZ : Array Int × Array Int := Id.run do
      let mut ls : Array Int := #[]
      let mut hs : Array Int := #[]
      let mut pl : Rat := 1
      let mut ph : Rat := 1
      for _ in [0:d + 2] do
        ls := ls.push (pl * ((2 ^ scZ : Nat) : Rat)).floor
        hs := hs.push (ph * ((2 ^ scZ : Nat) : Rat)).ceil
        pl := pl * lo
        ph := ph * hi
      return (ls, hs)
    let pbL : Array Int64 := pbZ.1.map Int64.ofInt
    let pbH : Array Int64 := pbZ.2.map Int64.ofInt
    -- d ≤ 8 terms of |w|·pb plus slack stay below 2^62
    let wlimZ : Int := (2 : Int) ^ (57 - (Nat.log2 ((pbZ.2.foldl (fun m x => max m x) 1).toNat) + 1))
    let signZ (w : Array Int) : Int := Id.run do
      if w.all (· == 0) then return 0
      if w.all (fun x => x ≤ wlimZ && -wlimZ ≤ x) then
        let mut lower : Int64 := 0
        let mut upper : Int64 := 0
        let mut sabs : Int64 := 0
        for i in [0:w.size] do
          let x := w[i]!
          if x != 0 then
            let x64 := Int64.ofInt x
            if x > 0 then
              sabs := sabs + x64
              lower := lower + x64 * pbL[i]!
              upper := upper + x64 * pbH[i]!
            else
              sabs := sabs - x64
              lower := lower + x64 * pbH[i]!
              upper := upper + x64 * pbL[i]!
        let slack : Int64 := 2 * (Int64.ofNat w.size) * sabs
        if lower - slack > 0 then return 1
        if upper + slack < 0 then return -1
      else
        let mut lower : Int := 0
        let mut upper : Int := 0
        let mut l1 : Nat := 0
        for i in [0:w.size] do
          let x := w[i]!
          l1 := l1 + x.natAbs
          if x > 0 then
            lower := lower + x * pbZ.1[i]!
            upper := upper + x * pbZ.2[i]!
          else if x < 0 then
            lower := lower + x * pbZ.2[i]!
            upper := upper + x * pbZ.1[i]!
        let slack : Int := 2 * (w.size : Int) * (l1 : Int)
        if lower - slack > 0 then return 1
        if upper + slack < 0 then return -1
      return fieldSign g (w.map fun (x : Int) => ((x : Int) : Rat)) lo hi
    -- integer coordinates (δ·Dz in the power basis): hashed keys and the certified interval sign test replace the string
    -- keys and the rational memoised sign of the closure; every decision is still exact (signZ falls back to fieldSign)
    let LamZ : Array (Array Int) := Lam.map toZ
    let offZ : Array (Array (Array Int)) := offsets.map fun os => os.map toZ
    let fromZ (v : Array Int) : Poly := v.map fun (x : Int) => ((x : Int) : Rat) / ((Dz : Nat) : Rat)
    -- sign of a + sb·b without materialising the sum: machine-word interval first, exact (signZ) otherwise
    let signZab (a b : Array Int) (sb : Int) : Int := Id.run do
      let mut allSmall := true
      let mut zero := true
      for i in [0:a.size] do
        let x := a[i]! + sb * b[i]!
        if x != 0 then zero := false
        if x > wlimZ || x < -wlimZ then allSmall := false
      if zero then return 0
      if allSmall then
        let mut lower : Int64 := 0
        let mut upper : Int64 := 0
        let mut sabs : Int64 := 0
        for i in [0:a.size] do
          let x := a[i]! + sb * b[i]!
          if x != 0 then
            let x64 := Int64.ofInt x
            if x > 0 then
              sabs := sabs + x64
              lower := lower + x64 * pbL[i]!
              upper := upper + x64 * pbH[i]!
            else
              sabs := sabs - x64
              lower := lower + x64 * pbH[i]!
              upper := upper + x64 * pbL[i]!
        let slack : Int64 := 2 * (Int64.ofNat a.size) * sabs
        if lower - slack > 0 then return 1
        if upper + slack < 0 then return -1
      return signZ (Array.zipWith (fun (x y : Int) => x + sb * y) a b)
    -- offset differences offZ[y][j] − offZ[x][i] depend only on (x, y, i, j): computed once
    let dOff : Array (Array (Array (Array (Array Int)))) := (Array.range n).map fun x => (Array.range n).map fun y =>
      (Array.range imgsA[x]!.size).map fun i => (Array.range imgsA[y]!.size).map fun j =>
        Array.zipWith (· - ·) offZ[y]![j]! offZ[x]![i]!
    let validZ (a b : Nat) (tz : Array Int) : Bool :=
      signZab LamZ[a]! tz (-1) > 0 && signZab LamZ[b]! tz 1 > 0
    let valid (a b : Nat) (t : Poly) : MemoM Bool := pure (validZ a b (toZ t))
    let key (x y : Nat) (t : Poly) : Nat × Array Int := (x * n + y, toZ t)
    -- float model of lengths (filter only; every acceptance is decided exactly)
    let betaF : Float := gr.foldl (fun m z => if z.re > m then z.re else m) 0
    let ratF (q : Rat) : Float := Float.ofScientific q.num.natAbs false 0 *
      (if q.num < 0 then -1 else 1) / Float.ofNat q.den
    let lenF : Array Float := Lam.map fun v =>
      (List.range v.size).foldl (fun acc k => acc + ratF v[k]! * betaF ^ (Float.ofNat k)) 0
    let physF (D : Array Int) : Float :=
      (List.range n).foldl (fun acc c => acc + Float.ofInt D[c]! * lenF[c]!) 0
    let lamOf (D : Array Int) : Poly :=
      (List.range n).foldl (fun acc c => vadd acc ((Lam[c]!).map (fun q => q * (D[c]! : Rat)))) (vzero d)
    let eps : Float := 1e-6
    -- seeds: real overlaps (x, y, Δ − s), Δ = pair displacement, s = same-letter return,
    -- enumerated as deduplicated integer Parikh vectors with a sorted window query on s
    let mut ids : Std.HashMap (Nat × Array Int) Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    let mut tried : Std.HashSet String := {}
    let mut nExact := 0
    let mut nFloatCut := 0
    let mut seedLev : Array Nat := #[]
    -- adaptive depth: stop a root once two consecutive levels add no new seed (saturation);
    -- otherwise report the miss (cap reached before saturation)
    let mut nFour := 0
    if seam then
      -- DESIGN seeds (no realization): left seams (x, y, 0) and right seams (x, y, Λ_x − Λ_y), x ≠ y,
      -- exactly the seeds of the census (every trap holds a seam); traps found here are design traps
      for x in [0:n] do
        for y in [0:n] do
          if x != y then
            for t in [vzero d, vsub Lam[x]! Lam[y]!] do
              if ids[key x y t]?.isNone then
                if (← valid x y t) then
                  ids := ids.insert (key x y t) nodes.size
                  nodes := nodes.push (x, y, t)
    if four && !seam then
      -- exact four-occurrence automaton (Codex, 2026-11-05), replacing the depth-saturated seed loop:
      -- state (a+, a-, aL, aR, δ), δ = x₋ − x₊ − r_L + r_R in Q(β), root (a,a,a,a,0),
      -- δ' = βδ + d₋ − d₊ − d_L + d_R. Solving backward from an overlap, every state on an accepting
      -- path has |δ| ≤ max(B, 2·Pm/(β−1)) (B ≥ every letter length, Pm ≥ every prefix digit); the
      -- contracting places stay bounded on the forward run from 0 and δ ∈ Λ: finite and complete.
      let mut bL := Lam[0]!
      for c in [1:n] do
        if (← mSignK gk g (vsub Lam[c]! bL) lo hi) > 0 then bL := Lam[c]!
      let mut pm := vzero d
      for os in offsets do
        for o in os do
          if (← mSignK gk g (vsub o pm) lo hi) > 0 then pm := o
      let pm2 := vadd pm pm
      let useP := (← mSignK gk g (vsub pm2 (vsub (mulBeta g bL) bL)) lo hi) ≥ 0
      let bound := if useP then pm2 else bL
      -- integer coordinates: δ·Dz in the power basis (Dz = common denominator of Λ), β· by the companion
      -- matrix, keys hashed as Array Int; signs from certified fixed-point bounds, exact fallback
      let boundZ := toZ bound
      let inBoxZ (t : Array Int) : Bool :=
        let z := if useP then (Array.zipWith (· - ·) (mulBetaZ0 pcZ t) t) else t
        signZ (Array.zipWith (· - ·) boundZ z) ≥ 0 && signZ (Array.zipWith (· + ·) boundZ z) ≥ 0
      let zero : Array Int := Array.replicate d 0
      let code (p m l r : Nat) : Nat := ((p * n + m) * n + l) * n + r
      let mut seen : Std.HashSet (Nat × Array Int) := {}
      let mut st4 : Array (Nat × Nat × Nat × Nat × Array Int) := #[]
      for a in [0:n] do
        seen := seen.insert (code a a a a, zero)
        st4 := st4.push (a, a, a, a, zero)
      let cap4 := 20000000
      let mut h4 := 0
      while h4 < st4.size do
        if st4.size > cap4 then return s!"four-automaton > {cap4} states"
        let (ap, am, al, ar, tz) := st4[h4]!
        h4 := h4 + 1
        if al == ar && !(ap == am && tz.all (· == 0)) then
          -- explored states are mirror representatives: accept the state and its mirror (am, ap, −t)
          let t : Poly := tz.map fun (x : Int) => ((x : Int) : Rat) / (Dz : Rat)
          for (x, y, tt) in [(ap, am, t), (am, ap, t.map (- ·))] do
            if ids[key x y tt]?.isNone then
              if (← valid x y tt) then
                ids := ids.insert (key x y tt) nodes.size
                nodes := nodes.push (x, y, tt)
        let bt := mulBetaZ0 pcZ tz
        for i in [0:imgsA[ap]!.size] do
          for j in [0:imgsA[am]!.size] do
            let u2 := Array.zipWith (· + ·) bt (Array.zipWith (· - ·) offZ[am]![j]! offZ[ap]![i]!)
            for l in [0:imgsA[al]!.size] do
              for r in [0:imgsA[ar]!.size] do
                let u := Array.zipWith (· + ·) u2 (Array.zipWith (· - ·) offZ[ar]![r]! offZ[al]![l]!)
                let (p', m', l', r') := ((imgsA[ap]!)[i]!, (imgsA[am]!)[j]!, (imgsA[al]!)[l]!, (imgsA[ar]!)[r]!)
                -- mirror (p,m,l,r,δ) ~ (m,p,r,l,−δ): the transition system and the roots are mirror-closed,
                -- so one representative per orbit suffices (the box is symmetric)
                let k1 := (code p' m' l' r', u)
                let un := u.map (- ·)
                let k2 := (code m' p' r' l', un)
                let useFirst := k1.1 < k2.1 || (k1.1 == k2.1 && (u.find? (· != 0)).getD 0 ≤ 0)
                let k := if useFirst then k1 else k2
                -- only in-box states are stored (the box test is repeated for rejected ones instead)
                if !seen.contains k then
                  if inBoxZ u then
                    seen := seen.insert k
                    st4 := st4.push (if useFirst then (p', m', l', r', u) else (m', p', r', l', un))
      nFour := st4.size
    if !four && !seam then
      let wCap := 1500
      let mut unsaturated := 0
      for a in [0:n] do
        let mut w : Array Nat := #[a]
        let mut k := 0
        let mut stale := 0
        while k < 60 && w.size ≤ wCap && stale < 2 do
          let before := nodes.size
          let P : Array (Array Int) := Id.run do
            let mut v : Array Int := Array.replicate n 0
            let mut ps := #[]
            for c in w do
              ps := ps.push v
              v := v.set! c (v[c]! + 1)
            return ps
          let mut sSeen : Std.HashSet String := {}
          let mut S : Array (Float × Array Int) := #[]
          for r1 in [0:w.size] do
            for r2 in [0:w.size] do
              if r1 != r2 && w[r1]! == w[r2]! then
                let sv := (List.range n).toArray.map fun c => P[r1]![c]! - P[r2]![c]!
                let sk := toString sv.toList
                if !sSeen.contains sk then
                  sSeen := sSeen.insert sk
                  S := S.push (physF sv, sv)
          let Ss := S.qsort (fun p q => p.1 < q.1)
          let mut pSeen : Std.HashSet String := {}
          for i in [0:w.size] do
            for j in [0:w.size] do
              let x := w[i]!
              let y := w[j]!
              let dv := (List.range n).toArray.map fun c => P[j]![c]! - P[i]![c]!
              let pk := s!"{x},{y},{dv.toList}"
              if !pSeen.contains pk then
                pSeen := pSeen.insert pk
                let dF := physF dv
                -- need -len y < dF - sF < len x, i.e. sF in (dF - len x, dF + len y)
                let loS := dF - lenF[x]! - eps
                let hiS := dF + lenF[y]! + eps
                -- binary search for the first s with sF > loS
                let mut lo' := 0
                let mut hi' := Ss.size
                while lo' < hi' do
                  let mid := (lo' + hi') / 2
                  if Ss[mid]!.1 ≤ loS then lo' := mid + 1 else hi' := mid
                let mut q := lo'
                nFloatCut := nFloatCut + (Ss.size - (Ss.size - lo'))
                while q < Ss.size && Ss[q]!.1 < hiS do
                  let sv := Ss[q]!.2
                  let uv := (List.range n).toArray.map fun c => dv[c]! - sv[c]!
                  let ck := s!"{x},{y},{uv.toList}"
                  if !tried.contains ck then
                    tried := tried.insert ck
                    let t := lamOf uv
                    if !(x == y && t.all (· == 0)) then
                      if ids[key x y t]?.isNone then
                        nExact := nExact + 1
                        if (← valid x y t) then
                          ids := ids.insert (key x y t) nodes.size
                          nodes := nodes.push (x, y, t)
                          seedLev := seedLev.push k
                  q := q + 1
          stale := if nodes.size == before && k ≥ 4 then stale + 1 else (if nodes.size == before then stale else 0)
          w := w.foldl (fun acc c => acc ++ imgsA[c]!) #[]
          k := k + 1
        if stale < 2 then unsaturated := unsaturated + 1
    let nSeeds := nodes.size
    -- closure
    let mut edges : Array (Array Nat) := #[]
    let mut edgeIJ : Array (Array (Nat × Nat × Nat)) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t) := nodes[head]!
      head := head + 1
      -- integer closure: one toZ per popped node, one fromZ per NEW node; the β-step, the offset sum, the key and the
      -- validity test of every child are integer vector operations (exactly the rational ones scaled by Dz)
      let btz := mulBetaZ0 pcZ (toZ t)
      let mut es : Array Nat := #[]
      let mut eij : Array (Nat × Nat × Nat) := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let uz := vaddZ btz dOff[x]![y]![i]![j]!
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if validZ xi yj uz then
            let k : Nat × Array Int := (xi * n + yj, uz)
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, fromZ uz)
            if !es.contains tgt then es := es.push tgt
            eij := eij.push (tgt, i, j)
      edges := edges.push es
      edgeIJ := edgeIJ.push eij
    if nodes.size > cap then return s!"seeds {nSeeds}; closure > {cap} nodes"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && t.all (· == 0)
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    let isAl (i : Nat) : Bool := let (_, _, t) := nodes[i]!; t.all (· == 0)
    let mut isRA : Array Bool := Array.replicate nn false
    for i in bad do
      let (x, y, t) := nodes[i]!
      isRA := isRA.set! i ((vsub (vadd t Lam[y]!) Lam[x]!).all (· == 0))
    -- bad nodes that reach an aligned (left or right) bad node
    let mut reachAl : Array Bool := (Array.range nn).map fun i => !good[i]! && (isAl i || isRA[i]!)
    reachAl := reachClosure edges reachAl (fun i => !good[i]!)
    let nAl := (bad.filter isAl).length
    let nRA := (bad.filter fun i => isRA[i]!).length
    let nCF := (bad.filter fun i => !reachAl[i]!).length
    let ncSeeds := (bad.filter (· < nSeeds)).length
    -- recurrent core: peel trap states without a predecessor inside the current core, to the fixed point
    let isBad : Array Bool := (Array.range nn).map fun i => !good[i]!
    let mut inCore : Array Bool := isBad
    let mut changed := true
    while changed do
      changed := false
      let mut hasPred : Array Bool := Array.replicate nn false
      for u in [0:nn] do
        if inCore[u]! then
          for v in edges[u]! do
            if inCore[v]! then hasPred := hasPred.set! v true
      for v in [0:nn] do
        if inCore[v]! && !hasPred[v]! then
          inCore := inCore.set! v false
          changed := true
    let core := (List.range nn).filter fun i => inCore[i]!
    -- openings: edges u → v with v in the core and u outside it, with the image positions (i, j) they use
    let mut nOpen := 0
    let mut openTypes : Std.HashMap String Nat := {}
    for u in [0:nn] do
      if !inCore[u]! then
        for (v, i, j) in edgeIJ[u]?.getD #[] do
          if inCore[v]! then
            nOpen := nOpen + 1
            let (x, y, _) := nodes[u]!
            let k := s!"{x}@{i}|{y}@{j}"
            openTypes := openTypes.insert k ((openTypes[k]?.getD 0) + 1)
    -- seeds whose forward reach enters the core (backward from the core over reversed edges)
    let mut rev : Array (Array Nat) := Array.replicate nn #[]
    for u in [0:nn] do
      for v in edges[u]! do rev := rev.modify v (·.push u)
    let mut back : Array Bool := inCore
    let mut queue : Array Nat := (Array.range nn).filter fun i => inCore[i]!
    let mut h := 0
    while h < queue.size do
      let v := queue[h]!
      h := h + 1
      for u in rev[v]! do
        if !back[u]! then
          back := back.set! u true
          queue := queue.push u
    let seedsIn := ((List.range nSeeds).filter fun i => inCore[i]!).length
    let seedsToCore := ((List.range nSeeds).filter fun i => back[i]!).length
    let unit := (g[0]!).num.natAbs == (g[0]!).den
    let types := openTypes.toList.map (fun (k, c) => s!"{k}:{c}") |>.toArray.qsort (· < ·)
    -- optional template for --branch-count: the recurrent core with every indexed core edge and the original matrix
    -- SCC export (for the dominance catalogue): every cyclic strongly connected component among NON-coincident
    -- states, as an edge-multiplicity matrix (one row/column per state); coincident states form the core (= Mᵀ)
    if sccs then
      let coin : Array Bool := nodes.map fun ((x, y, t) : Nat × Nat × Poly) => x == y && t.all (· == 0)
      -- iterative Tarjan
      let mut index : Array Int := Array.replicate nn (-1)
      let mut low : Array Nat := Array.replicate nn 0
      let mut onSt : Array Bool := Array.replicate nn false
      let mut st : Array Nat := #[]
      let mut comp : Array Nat := Array.replicate nn 0
      let mut nComp := 0
      let mut counter : Nat := 0
      for r in [0:nn] do
        if !coin[r]! && index[r]! < 0 then
          let mut work : Array (Nat × Nat) := #[(r, 0)]
          index := index.set! r (counter : Int)
          low := low.set! r counter
          counter := counter + 1
          st := st.push r
          onSt := onSt.set! r true
          while !work.isEmpty do
            let (v, k) := work.back!
            let succ := (edges[v]?.getD #[]).filter fun w => !coin[w]!
            if k < succ.size then
              work := work.set! (work.size - 1) (v, k + 1)
              let w := succ[k]!
              if index[w]! < 0 then
                index := index.set! w (counter : Int)
                low := low.set! w counter
                counter := counter + 1
                st := st.push w
                onSt := onSt.set! w true
                work := work.push (w, 0)
              else if onSt[w]! then
                low := low.set! v (min low[v]! index[w]!.toNat)
            else
              work := work.pop
              if let some (u, _) := work.back? then low := low.set! u (min low[u]! low[v]!)
              if low[v]! == index[v]!.toNat then
                let mut go := true
                while go do
                  let w := st.back!
                  st := st.pop
                  onSt := onSt.set! w false
                  comp := comp.set! w nComp
                  if w == v then go := false
                nComp := nComp + 1
      let mut members : Array (Array Nat) := Array.replicate nComp #[]
      for v in [0:nn] do
        if !coin[v]! then members := members.modify comp[v]! (·.push v)
      -- SPARSE export: per cyclic SCC its size, edge count and (only up to 3000 states) the edge list
      -- (i, j, multiplicity); never a dense size × size matrix
      let mut mats : Array String := #[]
      for c in [0:nComp] do
        let ms := members[c]!
        let pos : Std.HashMap Nat Nat := (ms.toList.zipIdx).foldl (fun m (v, k) => m.insert v k) {}
        let mut edgeCount := 0
        let mut closedC := true
        let mut listing : Array String := #[]
        for v in ms do
          let mut mult : Std.HashMap Nat Nat := {}
          for (w, _, _) in edgeIJ[v]?.getD #[] do
            if pos.contains w then
              mult := mult.insert (pos[w]!) ((mult[pos[w]!]?.getD 0) + 1)
              edgeCount := edgeCount + 1
            else closedC := false
          if ms.size ≤ 3000 then
            for (j, m) in mult.toList do listing := listing.push s!"({pos[v]!},{j},{m})"
        -- period of the strongly connected component: gcd over internal edges u→v of dist[u] + 1 − dist[v]
        let mut dist : Array Int := Array.replicate ms.size (-1)
        dist := dist.set! 0 0
        let mut q : Array Nat := #[0]
        let mut hq := 0
        while hq < q.size do
          let u := q[hq]!
          hq := hq + 1
          for (w, _, _) in edgeIJ[ms[u]!]?.getD #[] do
            if let some kw := pos[w]? then
              if dist[kw]! < 0 then
                dist := dist.set! kw (dist[u]! + 1)
                q := q.push kw
        let mut per : Nat := 0
        for u in [0:ms.size] do
          for (w, _, _) in edgeIJ[ms[u]!]?.getD #[] do
            if let some kw := pos[w]? then
              per := Nat.gcd per (dist[u]! + 1 - dist[kw]!).natAbs
        if edgeCount > 0 then
          mats := mats.push s!"\{\"size\":{ms.size},\"edges\":{edgeCount},\"period\":{per},\"closed\":{if closedC then 1 else 0},\"list\":[{",".intercalate listing.toList}]}"
      let coreM := (List.range n).map fun a => (List.range n).map fun b => (imgsA[a]!.toList.filter (· == b)).length
      return s!"CORE {coreM} SCCS {mats.size} [{",".intercalate mats.toList}]"
    -- cycle mode (dump = "cycle"): one shortest cycle through the first core vertex; a sub-template, so
    -- integral incompatibility of the cycle already excludes the whole core
    let core : List Nat := if !(dump && cycleOnly) || core.isEmpty then core else Id.run do
      let s0 := core.head!
      let mut parent : Std.HashMap Nat Nat := {}
      let mut q : Array Nat := #[s0]
      let mut h := 0
      let mut found := false
      while h < q.size && !found do
        let u := q[h]!
        h := h + 1
        for v in edges[u]! do
          if !found && inCore[v]! then
            if v == s0 then
              parent := parent.insert s0 u
              found := true
            else if !parent.contains v then
              parent := parent.insert v u
              q := q.push v
      if !found then return core
      let mut cyc : List Nat := []
      let mut c := parent[s0]!
      while c != s0 do
        cyc := c :: cyc
        c := parent[c]!
      return s0 :: cyc
    let tmpl : String := if !dump || core.isEmpty then "" else Id.run do
      let idx : Std.HashMap Nat Nat := (core.zipIdx).foldl (fun m (v, k) => m.insert v k) {}
      let mat := (List.range n).map fun b => (List.range n).map fun a => (imgsA[a]!.toList.filter (· == b)).length
      let labels := core.map fun v => let (x, y, _) := nodes[v]!; s!"[{x},{y}]"
      let mut es : Array String := #[]
      for u in core do
        for (v, i, j) in edgeIJ[u]?.getD #[] do
          if let some kv := idx[v]? then
            es := es.push s!"\{\"source\":{idx[u]!},\"target\":{kv},\"plusIndex\":{i},\"minusIndex\":{j}}"
      let name := "|".intercalate (imgs.map fun w => ",".intercalate (w.map toString))
      let Dz : Nat := Lam.foldl (fun acc v => v.foldl (fun a q => Nat.lcm a q.den) acc) 1
      let pcS := (g.toList.map fun q => q.num)
      let lamS := Lam.toList.map fun v => v.toList.map fun q => (q * (Dz : Rat)).num
      return s!"\t\{\"name\":\"{name}\",\"matrix\":{mat},\"labels\":[{",".intercalate labels}],\"edges\":[{",".intercalate es.toList}],\"pc\":{pcS},\"lam\":{lamS}}"
    return s!"four {nFour} seeds {nSeeds} nodes {nn} trap {bad.length} core {core.length} openings {nOpen} openingTypes {types.size} seedsInCore {seedsIn} seedsReachingCore {seedsToCore} unit {unit} types {types.toList}" ++ tmpl

def registerLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{reprStr t.toList}"
    -- seeds
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      let mut w : Array Nat := #[a]
      let mut k := 0
      while k < 12 && w.size ≤ 60 do
        let pos : Array (Array Rat) := Id.run do
          let mut p := vzero d
          let mut ps := #[]
          for c in w do
            ps := ps.push p
            p := vadd p Lam[c]!
          return ps
        for r1 in [0:w.size] do
          for r2 in [0:w.size] do
            if r1 != r2 && w[r1]! == w[r2]! then
              let sft := vsub pos[r1]! pos[r2]!
              for i in [0:w.size] do
                for j in [0:w.size] do
                  let t := vsub (vsub pos[j]! sft) pos[i]!
                  let x := w[i]!
                  let y := w[j]!
                  if !(x == y && t.all (· == 0)) then
                    if ids[key x y t]?.isNone then
                      if (← valid x y t) then
                        ids := ids.insert (key x y t) nodes.size
                        nodes := nodes.push (x, y, t)
        w := w.foldl (fun acc c => acc ++ imgsA[c]!) #[]
        k := k + 1
    let nSeeds := nodes.size
    -- closure
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 40000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"seeds {nSeeds}; closure > {cap} nodes"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && t.all (· == 0)
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    -- ordered children (left to right) of trap nodes; first/last child maps
    let mut firstC : Array Nat := Array.replicate nn 0
    let mut lastC : Array Nat := Array.replicate nn 0
    let mut Ld : Array String := Array.replicate nn ""
    let mut Rd : Array String := Array.replicate nn ""
    for i in bad do
      let (x, y, t) := nodes[i]!
      let st ← mSign g t lo hi
      let l := if t.all (· == 0) then "C" else if st > 0 then s!"S{x}:{reprStr t.toList}"
        else s!"T{y}:{reprStr (vsub (vzero d) t).toList}"
      let r0 := vsub (vadd t Lam[y]!) Lam[x]!
      let sr ← mSign g r0 lo hi
      let r := if r0.all (· == 0) then "C" else if sr > 0 then s!"T{y}:{reprStr (vsub Lam[x]! t).toList}"
        else s!"S{x}:{reprStr (vadd t Lam[y]!).toList}"
      Ld := Ld.set! i l
      Rd := Rd.set! i r
    let mut viol := 0
    let mut chs : Array (Array Nat) := Array.replicate nn #[]
    for i in bad do
      let (x, y, t) := nodes[i]!
      let mut ch : Array Nat := #[]
      for a in [0:imgsA[x]!.size] do
        for b in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![b]! offsets[x]![a]!)
          let xi := (imgsA[x]!)[a]!
          let yj := (imgsA[y]!)[b]!
          if (← valid xi yj u) then
            ch := ch.push (ids[key xi yj u]?.getD 0)
      chs := chs.set! i ch
      firstC := firstC.set! i ch[0]!
      lastC := lastC.set! i ch[ch.size - 1]!
      for k in [1:ch.size] do
        if Rd[ch[k-1]!]! != Ld[ch[k]!]! then viol := viol + 1
    -- case test: smallest depth m with L(F^m o) = R(G^m o) on every trap node
    let mut Fm : Array Nat := Array.range nn
    let mut Gm : Array Nat := Array.range nn
    let mut depthN : Option Nat := none
    let mut hist : Array (Array Nat × Array Nat) := #[]
    let mut per : Option (Nat × Nat) := none
    for m in [0:80] do
      if depthN.isNone && bad.all (fun i => Ld[Fm[i]!]! == Rd[Gm[i]!]!) then depthN := some m
      let snap := (bad.toArray.map (fun i => Fm[i]!), bad.toArray.map (fun i => Gm[i]!))
      if per.isNone then
        match hist.findIdx? (· == snap) with
        | some j => per := some (j, m - j)
        | none => hist := hist.push snap
      Fm := Fm.map (fun j => firstC[j]!)
      Gm := Gm.map (fun j => lastC[j]!)
    let nAl := (bad.filter fun i => let (_, _, t) := nodes[i]!; t.all (· == 0)).length
    let nT := (bad.filter fun i => (Ld[i]!.startsWith "T")).length
    let nS := (bad.filter fun i => (Ld[i]!.startsWith "S")).length
    -- readability: letters x carrying more than one left reading (y, -t) with t < 0
    let mut multi := 0
    for xx in [0:n] do
      let rs := (bad.filter fun i => let (x, _, _) := nodes[i]!; x == xx && Ld[i]!.startsWith "T").map (fun i => Ld[i]!)
      if rs.eraseDups.length > 1 then multi := multi + 1
    -- spectral comparison: zero and cyclotomic multiplicities of charpoly(A) (trap transfer) and charpoly(M)
    let badA := bad.toArray
    let mut pos : Std.HashMap Nat Nat := {}
    for k in [0:badA.size] do pos := pos.insert badA[k]! k
    let A : Mat := (Array.range badA.size).map fun r => (Array.range badA.size).map fun c =>
      (((chs[badA[c]!]!).filter (fun j => pos[j]? == some r)).size : Rat)
    let Mm : Mat := (Array.range n).map fun r => (Array.range n).map fun c =>
      (((imgsA[c]!).filter (· == r)).size : Rat)
    let spec (f : Poly) : String := Id.run do
      let mut z := 0
      while z < f.size && f[z]! == 0 do z := z + 1
      let mut g : Poly := (Array.range (f.size - z)).map fun i => f[i + z]!
      let mut parts : Array String := if z > 0 then #[s!"0^{z}"] else #[]
      for dd in [1:31] do
        let c := cycloPoly dd
        let mut m := 0
        let mut go := true
        while go do
          match pdiv? g c with
          | some q => g := q; m := m + 1
          | none => go := false
        if m > 0 then parts := parts.push s!"Phi{dd}^{m}"
      return "{" ++ ",".intercalate parts.toList ++ "}"
    -- strip zero and cyclotomic factors, return the remaining polynomial
    let strip (f : Poly) : Poly := Id.run do
      let mut z := 0
      while z < f.size && f[z]! == 0 do z := z + 1
      let mut g : Poly := (Array.range (f.size - z)).map fun i => f[i + z]!
      for dd in [1:31] do
        let c := cycloPoly dd
        let mut go := true
        while go do
          match pdiv? g c with
          | some q => g := q
          | none => go := false
      return g
    let lamM := floatRoots (charpoly Mm)
    let bet := lamM.foldl (fun m z => if cfAbs z > cfAbs m then z else m) ⟨0, 0⟩
    let mut cands : Array (CF × String) := #[]
    for i in [0:lamM.size] do
      cands := cands.push (lamM[i]!, s!"l{i}")
      for j in [i:lamM.size] do
        cands := cands.push (cfDiv (cfMul lamM[i]! lamM[j]!) bet, s!"l{i}l{j}/b")
        cands := cands.push (cfSub ⟨0, 0⟩ (cfDiv (cfMul lamM[i]! lamM[j]!) bet), s!"-l{i}l{j}/b")
    let stripZero (f : Poly) : Poly := Id.run do
      let mut z := 0
      while z < f.size && f[z]! == 0 do z := z + 1
      return (Array.range (f.size - z)).map fun i => f[i + z]!
    let restA := floatRoots (stripZero (charpoly A))
    let mut unmatched : Array String := #[]
    let mut matched : Array String := #[]
    for z in restA do
      match cands.find? (fun (c, _) => cfAbs (cfSub c z) < 2e-3 * (1 + cfAbs z)) with
      | some (_, nm) => matched := matched.push nm
      | none => unmatched := unmatched.push s!"({z.re.toString.take 7},{z.im.toString.take 7}|{(cfAbs z).toString.take 6})"
    let lamStr := ",".intercalate (lamM.toList.map fun z => s!"({z.re.toString.take 7},{z.im.toString.take 7})")
    let specA := spec (charpoly A) ++ s!" rest {restA.size} matched [{",".intercalate matched.toList}] UNMATCHED [{" ".intercalate unmatched.toList}] lamM [{lamStr}]"
    let specM := spec (charpoly Mm)
    let caseStr := match depthN with | some m => s!"N depth {m}" | none => "P"
    let perStr := match per with | some (i0, p) => s!"preperiod {i0} period {p}" | none => "period ?"
    return s!"trap {bad.length} aligned {nAl} Lcuts T{nT}/S{nS} edgeViol {viol} case {caseStr} {perStr} lettersMultiRead {multi} A{specA} M{specM}"

def registerMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (registerLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


/-- Distinct permutations of a list (multiset permutations), capped. -/
partial def msPerms (l : List Nat) (cap : Nat) : List (List Nat) :=
  match l with
  | [] => [[]]
  | _ =>
    let ds := l.eraseDups
    (ds.foldl (fun acc d =>
      if acc.length ≥ cap then acc else
      acc ++ ((msPerms (l.erase d) cap).map (d :: ·))) []).take cap

-- usage: --anagram FILE : for irreducible Pisot sources, every anagram w (distinct reordering) of
-- sigma^i(x) (i = 1, 2, |word| <= 8) placed aligned against sigma^i(x); seeds = all overlapping
-- tile pairs; closure under children; reports anagram pairs whose seeds reach a trap
-- (never coincide), separately for legal anagrams (occurring in the language).
def anagramLine (imgs : List (List Nat)) : MemoM String := do
  let n := imgs.length
  let imgsA := imgs.toArray.map List.toArray
  let Mm : Mat := (Array.range n).map fun r => (Array.range n).map fun c =>
    (((imgsA[c]!).filter (· == r)).size : Rat)
  let cp := charpoly Mm
  if cp[0]! == 0 then return "skip det0"
  -- rational roots (n ≤ 3: none means irreducible)
  let c0 := cp[0]!.num.natAbs
  let mut ratRoot := false
  for dv in [1:c0+1] do
    if c0 % dv == 0 then
      for sg in [1, -1] do
        let r : Rat := (sg : Rat) * (dv : Rat)
        let v := (List.range cp.size).foldl (fun acc i => acc + cp[i]! * r ^ i) 0
        if v == 0 then ratRoot := true
  if ratRoot || n > 3 then return "skip reducible"
  let rts := floatRoots cp
  let big := (rts.filter fun z => cfAbs z > 1.0 + 1e-9).size
  let small := (rts.filter fun z => cfAbs z < 1.0 - 1e-9).size
  if big != 1 || small != n - 1 then return "skip nonPisot"
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{reprStr t.toList}"
    let iterW (k : Nat) (a : Nat) : Array Nat := Id.run do
      let mut w : Array Nat := #[a]
      for _ in [0:k] do w := w.foldl (fun acc c => acc ++ imgsA[c]!) #[]
      return w
    -- language: all factors of length ≤ 8 of long supertiles
    let mut lang : Std.HashSet String := {}
    for a in [0:n] do
      let mut k := 0
      let mut w : Array Nat := #[a]
      while w.size < 4000 && k < 16 do
        w := w.foldl (fun acc c => acc ++ imgsA[c]!) #[]
        k := k + 1
      for st in [0:w.size] do
        for len in [1:9] do
          if st + len ≤ w.size then
            lang := lang.insert (reprStr (w.extract st (st + len)).toList)
    let posOf (w : Array Nat) : Array (Array Rat) := Id.run do
      let mut p := vzero d
      let mut ps := #[]
      for c in w do
        ps := ps.push p
        p := vadd p Lam[c]!
      return ps
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    let mut pairs : Array (Bool × Array Nat × String) := #[]
    for i in [1:3] do
      for x in [0:n] do
        let X := iterW i x
        if X.size ≤ 8 then
          let px := posOf X
          for wl in msPerms X.toList 5000 do
            let w := wl.toArray
            if w != X then
              let legal := lang.contains (reprStr w.toList)
              let pw := posOf w
              let mut sd : Array Nat := #[]
              for j in [0:X.size] do
                for k in [0:w.size] do
                  let t := vsub pw[k]! px[j]!
                  if !(X[j]! == w[k]! && t.all (· == 0)) then
                    if (← valid X[j]! w[k]! t) then
                      let kk := key X[j]! w[k]! t
                      match ids[kk]? with
                      | some id => sd := sd.push id
                      | none =>
                        ids := ids.insert kk nodes.size
                        sd := sd.push nodes.size
                        nodes := nodes.push (X[j]!, w[k]!, t)
              pairs := pairs.push (legal, sd, s!"{reprStr X.toList}~{reprStr w.toList}")
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 40000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"closure > {cap}"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && t.all (· == 0)
    good := reachClosure edges good
    let trapped := pairs.filter fun (_, sd, _) => sd.any (fun j => !good[j]!)
    let legalN := (pairs.filter (·.1)).size
    let trappedLegal := trapped.filter (·.1)
    let ex := (trappedLegal.toList.take 3).map (·.2.2)
    let exAll := (trapped.toList.take 2).map (·.2.2)
    return s!"anagrams {pairs.size} legal {legalN} trapped {trapped.size} trappedLegal {trappedLegal.size} exLegal {ex} exAll {exAll}"

def anagramMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (anagramLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

def fakeseedLine (imgs : List (List Nat)) : MemoM String := do
  let n := imgs.length
  let imgsA := imgs.toArray.map List.toArray
  let Mm : Mat := (Array.range n).map fun r => (Array.range n).map fun c =>
    (((imgsA[c]!).filter (· == r)).size : Rat)
  let cp := charpoly Mm
  if cp[0]! == 0 then return "skip det0"
  -- rational roots (n ≤ 3: none means irreducible)
  let c0 := cp[0]!.num.natAbs
  let mut ratRoot := false
  for dv in [1:c0+1] do
    if c0 % dv == 0 then
      for sg in [1, -1] do
        let r : Rat := (sg : Rat) * (dv : Rat)
        let v := (List.range cp.size).foldl (fun acc i => acc + cp[i]! * r ^ i) 0
        if v == 0 then ratRoot := true
  if ratRoot || n > 3 then return "skip reducible"
  let rts := floatRoots cp
  let big := (rts.filter fun z => cfAbs z > 1.0 + 1e-9).size
  let small := (rts.filter fun z => cfAbs z < 1.0 - 1e-9).size
  if big != 1 || small != n - 1 then return "skip nonPisot"
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{reprStr t.toList}"
    -- seeds: every lattice offset t = sum D_a Lam[a] with |D_a| ≤ 3, every letter pair, positive overlap
    let R : Int := 3
    let mut boxes : Array (Array Int) := #[#[]]
    for _ in [0:n] do
      boxes := boxes.foldl (fun acc v => acc ++ ((List.range (2*R.toNat+1)).map (fun i => v.push ((i : Int) - R))).toArray) #[]
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for D in boxes do
      let t : Poly := (List.range n).foldl (fun acc a => vadd acc ((Lam[a]!).map (fun c => c * (D[a]! : Rat)))) (vzero d)
      for x in [0:n] do
        for y in [0:n] do
          if !(x == y && t.all (· == 0)) then
            if ids[key x y t]?.isNone then
              if (← valid x y t) then
                ids := ids.insert (key x y t) nodes.size
                nodes := nodes.push (x, y, t)
    let nSeeds := nodes.size
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 60000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"seeds {nSeeds}; closure > {cap}"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && t.all (· == 0)
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    let ex := (bad.take 3).map fun i => let (x, y, t) := nodes[i]!; s!"({x},{y},{reprStr t.toList})"
    return s!"seeds {nSeeds} nodes {nn} trap {bad.length} ex {ex}"

def fakeseedMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (fakeseedLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --dtrack FILE : real-overlap seeds tracked with their INTEGER Parikh discrepancy D
-- (u = Lam . D). Closure in (x, y, D); coincidence = same letter at the same position (u = 0).
-- Reports trap nodes in (x,y,D) and the number of distinct positions u among them: more D than u
-- means the trap uses zero-length directions (Lam . delta = 0) -- a hidden count channel.
def dtrackLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let lamOf (D : Array Int) : Poly :=
      (List.range n).foldl (fun acc a => vadd acc ((Lam[a]!).map (fun c => c * (D[a]! : Rat)))) (vzero d)
    let parikh (w : Array Nat) (len : Nat) : Array Int := Id.run do
      let mut v : Array Int := Array.replicate n 0
      for i in [0:len] do v := v.set! w[i]! (v[w[i]!]! + 1)
      return v
    let imgParikh : Array (Array Int) := imgsA.map fun w => parikh w w.size
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (D : Array Int) := s!"{x},{y},{D.toList}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Array Int) := #[]
    for a in [0:n] do
      let mut w : Array Nat := #[a]
      let mut k := 0
      while k < 12 && w.size ≤ 60 do
        for r1 in [0:w.size] do
          for r2 in [0:w.size] do
            if r1 != r2 && w[r1]! == w[r2]! then
              for i in [0:w.size] do
                for j in [0:w.size] do
                  let D := (List.range n).toArray.map fun c =>
                    (parikh w j)[c]! - (parikh w r1)[c]! + (parikh w r2)[c]! - (parikh w i)[c]!
                  let x := w[i]!
                  let y := w[j]!
                  let t := lamOf D
                  if !(x == y && t.all (· == 0)) then
                    if ids[key x y D]?.isNone then
                      if (← valid x y t) then
                        ids := ids.insert (key x y D) nodes.size
                        nodes := nodes.push (x, y, D)
        w := w.foldl (fun acc c => acc ++ imgsA[c]!) #[]
        k := k + 1
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 30000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, D) := nodes[head]!
      head := head + 1
      let MD : Array Int := (List.range n).toArray.map fun c =>
        (List.range n).foldl (fun s a => s + D[a]! * (imgParikh[a]!)[c]!) 0
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let px := parikh imgsA[x]! i
          let py := parikh imgsA[y]! j
          let D' := (List.range n).toArray.map fun c => MD[c]! + py[c]! - px[c]!
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj (lamOf D')) then
            let kk := key xi yj D'
            let existing := ids[kk]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert kk nodes.size
              nodes := nodes.push (xi, yj, D')
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then
      return s!"D-closure > {cap} nodes (unbounded count discrepancy)"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, D) => x == y && (lamOf D).all (· == 0)
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    let ukeys := bad.map fun i => let (x, y, D) := nodes[i]!; s!"{x},{y},{reprStr (lamOf D).toList}"
    let us := ukeys.eraseDups
    let mults := us.map fun k => (ukeys.filter (· == k)).length
    let minM := mults.foldl min 1000000
    let single := (mults.filter (· == 1)).length
    let maxD := bad.foldl (fun m i => let (_, _, D) := nodes[i]!; max m (D.foldl (fun mm v => max mm v.natAbs) 0)) 0
    return s!"nodes {nn} trapD {bad.length} trapU {us.length} maxAbsD {maxD} minLiftsPerSlot {if us.isEmpty then 0 else minM} singleLiftSlots {single} mults {mults}"

def dtrackMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (dtrackLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

def cylinderLine (imgs : List (List Nat)) (assemble : Bool := false) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    -- Pisot pre-filter on the Perron factor: otherwise the overlap graph is infinite
    let gr := floatRoots g
    if (gr.filter (fun z => cfAbs z ≥ 1.0 - 1e-9)).size > 1 then return "nonPisotPerron" else
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    -- one memo key for g per system (mSign rebuilt it on every call)
    let gk := reprStr g.toList ++ "#" ++ ratS lo
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSignK gk g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSignK gk g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{reprStr t.toList}"
    -- float model of lengths (filter only; every acceptance is decided exactly)
    let betaF : Float := gr.foldl (fun m z => if z.re > m then z.re else m) 0
    let ratF (q : Rat) : Float := Float.ofScientific q.num.natAbs false 0 *
      (if q.num < 0 then -1 else 1) / Float.ofNat q.den
    let lenF : Array Float := Lam.map fun v =>
      (List.range v.size).foldl (fun acc k => acc + ratF v[k]! * betaF ^ (Float.ofNat k)) 0
    let physF (D : Array Int) : Float :=
      (List.range n).foldl (fun acc c => acc + Float.ofInt D[c]! * lenF[c]!) 0
    let lamOf (D : Array Int) : Poly :=
      (List.range n).foldl (fun acc c => vadd acc ((Lam[c]!).map (fun q => q * (D[c]! : Rat)))) (vzero d)
    let eps : Float := 1e-6
    -- seeds: the cylinder (proven superset of all real overlaps, any depth)
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    let mut nExact := 0
    let mut seedLev : Array Nat := #[]
    let unsaturated := 0
    -- candidates: cylinder with physical half-width closed under the parent step
    let maxPrefF : Float := imgsA.foldl (fun m w => max m (w.foldl (fun acc c => acc + lenF[c]!) 0)) 0
    let lmaxF := lenF.foldl max 0
    let physHalf := max lmaxF (maxPrefF / (betaF - 1.0)) + 1e-6
    let (cyl, cylInfo) := cylinderOffsets g Lam imgsA (some physHalf)
    if cyl.isEmpty && !(cylInfo.startsWith "cylinderPoints") then return s!"cylinder failed: {cylInfo}" else
    let bInv := betaInv g
    -- integer keys: denC · t ∈ ℤᵈ for every cylinder point and every offset difference
    let denOf (v : Array Rat) : Nat := v.foldl (fun acc q => Nat.lcm acc q.den) 1
    let denC : Nat := offsets.foldl (fun acc os => os.foldl (fun a v => Nat.lcm a (denOf v)) acc)
      (cyl.foldl (fun acc v => Nat.lcm acc (denOf v)) 1)
    let toK (v : Array Rat) : Array Int := v.map fun q => (q * (denC : Rat)).num
    -- β⁻¹ as an integer matrix over a common denominator: K' = (A·K) / mD
    let cols : Array (Array Rat) := (Array.range d).map fun j =>
      mulQB g ((Array.range d).map fun i => if i == j then (1 : Rat) else 0) bInv
    let mD : Nat := cols.foldl (fun acc v => Nat.lcm acc (denOf v)) 1
    let Aint : Array (Array Int) := (Array.range d).map fun i => (Array.range d).map fun j =>
      (cols[j]![i]! * (mD : Rat)).num
    let ptK : Array (Array Int) := cyl.map toK
    let mut pid : Std.HashMap (Array Int) Nat := {}
    for i in [0:ptK.size] do pid := pid.insert ptK[i]! i
    let offK : Array (Array (Array Int)) := offsets.map (·.map toK)
    -- candidate index = point · n² + x · n + y (all letter pairs; contact needs no physical overlap);
    -- not materialized: memory is one parent count per candidate
    let nn2 := n * n
    let nC := ptK.size * nn2
    let candAt (i : Nat) : Nat × Nat × Poly := ((i % nn2) / n, i % n, cyl[i / nn2]!)
    -- β as an integer matrix over a common denominator (forward step K ↦ (Bint·K)/mB + Δ)
    let colsB : Array (Array Rat) := (Array.range d).map fun j =>
      mulBeta g ((Array.range d).map fun i => if i == j then (1 : Rat) else 0)
    let mB : Nat := colsB.foldl (fun acc v => Nat.lcm acc (denOf v)) 1
    let Bint : Array (Array Int) := (Array.range d).map fun i => (Array.range d).map fun j =>
      (colsB[j]![i]! * (mB : Rat)).num
    let applyDiv (A : Array (Array Int)) (m : Nat) (w : Array Int) : Option (Array Int) :=
      let num : Array Int := A.map fun row => (List.range d).foldl (fun acc j => acc + row[j]! * w[j]!) 0
      if num.all (fun z => z % (m : Int) == 0) then some (num.map (· / (m : Int))) else none
    -- parent pairs: b = σ(c)[k], b' = σ(c')[k'], t = β t' + pos(σ c', k') - pos(σ c, k)
    let occ : Array (Array (Nat × Nat)) := (Array.range n).map fun b => Id.run do
      let mut o := #[]
      for c in [0:n] do
        for k in [0:imgsA[c]!.size] do
          if (imgsA[c]!)[k]! == b then o := o.push (c, k)
      return o
    let mut cnt : Array Nat := Array.replicate nC 0
    for pi in [0:ptK.size] do
      let K := ptK[pi]!
      for b in [0:n] do
        for b' in [0:n] do
          let mut np := 0
          for (c, k) in occ[b]! do
            for (c', k') in occ[b']! do
              let o1 := offK[c']![k']!
              let o2 := offK[c]![k]!
              let w : Array Int := (Array.range d).map fun j => K[j]! - o1[j]! + o2[j]!
              match applyDiv Aint mD w with
              | some kp => if pid.contains kp then np := np + 1
              | none => pure ()
          cnt := cnt.set! (pi * nn2 + b * n + b') np
    -- children of candidate j = its forward substitution children that are candidates
    let childrenOf (j : Nat) : Array Nat := Id.run do
      let pj := j / nn2
      let c := (j % nn2) / n
      let c' := j % n
      let mut out := #[]
      match applyDiv Bint mB ptK[pj]! with
      | none => pure ()
      | some bK =>
        for k in [0:imgsA[c]!.size] do
          for k' in [0:imgsA[c']!.size] do
            let o1 := offK[c']![k']!
            let o2 := offK[c]![k]!
            let u : Array Int := (Array.range d).map fun i => bK[i]! + o1[i]! - o2[i]!
            match pid[u]? with
            | some pu => out := out.push (pu * nn2 + (imgsA[c]!)[k]! * n + (imgsA[c']!)[k']!)
            | none => pure ()
      return out
    -- greatest fixed point: drop candidates with no surviving parent
    let mut alive : Array Bool := Array.replicate nC true
    let mut cq : Array Nat := (Array.range nC).filter (fun i => cnt[i]! == 0)
    for i in cq do alive := alive.set! i false
    let mut ch := 0
    while ch < cq.size do
      let j := cq[ch]!
      ch := ch + 1
      for i in childrenOf j do
        if alive[i]! then
          cnt := cnt.set! i (cnt[i]! - 1)
          if cnt[i]! == 0 then
            alive := alive.set! i false
            cq := cq.push i
    let nAlive := (alive.filter id).size
    -- seeds: surviving contacts that overlap physically
    for i in [0:nC] do
      if alive[i]! then
        let (x, y, t) := candAt i
        if !(x == y && t.all (· == 0)) then
          nExact := nExact + 1
          if (← valid x y t) then
            ids := ids.insert (key x y t) nodes.size
            nodes := nodes.push (x, y, t)
            seedLev := seedLev.push 0
    let cylInfo := s!"{cylInfo} candidates {nC} contactSurvivors {nAlive}"
    let nSeeds := nodes.size
    -- closure
    let mut edges : Array (Array Nat) := #[]
    let mut eLab : Array (Array (Nat × Nat)) := #[]
    let mut eMul : Array (Array Nat) := #[]
    let mut head := 0
    -- survivors are forward-closed (cylinder invariance), so the closure is bounded by the candidates
    let cap := nC + n + 1
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      let mut ls : Array (Nat × Nat) := #[]
      let mut ms : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            match es.idxOf? tgt with
            | some q => ms := ms.set! q (ms[q]! + 1)
            | none =>
              es := es.push tgt
              ls := ls.push (i, j)
              ms := ms.push 1
      edges := edges.push es
      eLab := eLab.push ls
      eMul := eMul.push ms
    if nodes.size > cap then return s!"seeds {nSeeds}; closure > {cap} nodes"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && t.all (· == 0)
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    -- ASSEMBLY (trap built from below): S_k = nodes with no coincidence within k steps.
    -- dist = shortest number of substitution steps to a coincident node (none = would-be trap)
    let meanLen : Float := Id.run do
      let mut v : Array Float := Array.replicate n 1.0
      for _ in [0:200] do
        let w : Array Float := (Array.range n).map fun a =>
          (List.range n).foldl (fun acc b => acc + Float.ofNat ((imgsA[b]!).toList.count a) * v[b]!) 0
        let sm := w.foldl (· + ·) 0
        v := w.map (· / sm)
      return (List.range n).foldl (fun acc a => acc + v[a]! * lenF[a]!) 0
    let assembleStr : String := Id.run do
      if !assemble then return ""
      let isCo (i : Nat) : Bool := let (x, y, t) := nodes[i]!; x == y && t.all (· == 0)
      let inf := nn + 1
      let mut rev : Array (Array Nat) := Array.replicate nn #[]
      for i in [0:nn] do
        for j in edges[i]! do rev := rev.set! j (rev[j]!.push i)
      let mut dist : Array Nat := Array.replicate nn inf
      let mut q : Array Nat := #[]
      for i in [0:nn] do
        if isCo i then dist := dist.set! i 0; q := q.push i
      let mut h := 0
      while h < q.size do
        let j := q[h]!
        h := h + 1
        for i in rev[j]! do
          if dist[i]! == inf then
            dist := dist.set! i (dist[j]! + 1); q := q.push i
      let nc := (List.range nn).filter fun i => !isCo i
      let finite := nc.filter fun i => dist[i]! < inf
      let maxD := finite.foldl (fun m i => max m dist[i]!) 0
      let nInf := nc.length - finite.length
      -- level profile |S_k| (k = 0 .. maxD), S_k = {dist > k} among non-coincident nodes
      let prof := (List.range (maxD + 1)).map fun k => (nc.filter fun i => dist[i]! > k).length
      let showN (i : Nat) : String := let (x, y, t) := nodes[i]!; s!"({x},{y},{reprStr (t.toList.map ratS)})"
      -- deepest nodes: forced descendant structure per level, and the wall (shortest escape)
      let deep := (finite.filter fun i => dist[i]! == maxD).take 3
      let mut parts : Array String := #[]
      for o in deep do
        let mut lev : Array Nat := #[o]
        let mut sizes : Array String := #[]
        for _ in [0:maxD+1] do
          let nC := (lev.filter fun i => !isCo i).size
          sizes := sizes.push s!"{lev.size}/{nC}"
          let mut nxt : Array Nat := #[]
          for i in lev do
            for j in edges[i]! do
              if !nxt.contains j then nxt := nxt.push j
          lev := nxt
        -- wall path: follow a child with dist - 1
        let mut cur := o
        let mut path : Array String := #[showN o]
        while dist[cur]! > 0 do
          let es := edges[cur]!
          let ls := eLab[cur]!
          let mut nxt := cur
          let mut lab := (0, 0)
          for k in [0:es.size] do
            if nxt == cur && dist[es[k]!]! + 1 == dist[cur]! then nxt := es[k]!; lab := ls[k]!
          path := path.push s!"-{lab}->{showN nxt}"
          cur := nxt
        -- FRONTIER (forward, multiplicities): pieces N_k, total length vs the proved law β^k·ovLen(o),
        -- and the density prediction 2·L_k/ℓ̄ + 1 for the piece count
        let ovF (i : Nat) : Float := let (x, y, t) := nodes[i]!
          let tf := (List.range t.size).foldl (fun acc k => acc + ratF t[k]! * betaF ^ (Float.ofNat k)) 0
          min lenF[x]! (tf + lenF[y]!) - max 0 tf
        let mut fr : Array (Nat × Nat) := #[(o, 1)]
        let mut frs : Array String := #[]
        for k in [0:dist[o]!+1] do
          let pieces := fr.foldl (fun acc (_, m) => acc + m) 0
          let Lk := fr.foldl (fun acc (i, m) => acc + Float.ofNat m * ovF i) 0
          let law := betaF ^ (Float.ofNat k) * ovF o
          let pred := 2.0 * law / meanLen + 1.0
          let nCo := (fr.filter fun (i, _) => isCo i).size
          frs := frs.push s!"k{k}:pieces={pieces},distinct={fr.size},coinc={nCo},L/law={(Lk / law * 1000.0).round / 1000.0},pred={(pred * 10.0).round / 10.0}"
          let mut nx : Std.HashMap Nat Nat := {}
          for (i, m) in fr do
            if !isCo i then
              for qq in [0:edges[i]!.size] do
                let j := edges[i]![qq]!
                nx := nx.insert j (nx.getD j 0 + m * eMul[i]![qq]!)
          fr := nx.toArray
        parts := parts.push s!"deep {showN o} levels(distinct/NC) {sizes.toList} frontier {frs.toList} wall {String.join path.toList}"
      -- SLOT KINDS: L = common left cut (t = 0), R = common right cut, LR = both, G = glued (neither)
      let kindOf (i : Nat) : Nat := let (x, y, t) := nodes[i]!
        let l := t.all (· == 0)
        let r := (vsub (vadd t Lam[y]!) Lam[x]!).all (· == 0)
        if l && r then 3 else if l then 0 else if r then 1 else 2
      let kname := #["L", "R", "G", "LR"]
      -- per level: |S_k ∩ kind| and bites (nodes with dist = k+1) per kind
      let mut perLev : Array String := #[]
      for k in [0:maxD+1] do
        let mut c : Array Nat := #[0, 0, 0, 0]
        let mut b : Array Nat := #[0, 0, 0, 0]
        for i in nc do
          let kd := kindOf i
          if dist[i]! > k then c := c.set! kd (c[kd]! + 1)
          if dist[i]! == k + 1 then b := b.set! kd (b[kd]! + 1)
        perLev := perLev.push s!"k{k}:S={c.toList},bite={b.toList}"
      -- closed form for seams: f = first-letter map, g = last-letter map; merge time of (x, y)
      let fL : Nat → Nat := fun a => (imgsA[a]!)[0]!
      let gL : Nat → Nat := fun a => (imgsA[a]!).back!
      let mergeT (h : Nat → Nat) (x y : Nat) : Nat := Id.run do
        let mut a := x
        let mut b := y
        for j in [0:n*n+1] do
          if a == b then return j
          a := h a; b := h b
        return inf
      let mut seamCmp : Array Nat := #[0, 0, 0, 0, 0, 0]   -- L: dist=merge, dist<merge, merge=inf ; R likewise
      for i in nc do
        let (x, y, _) := nodes[i]!
        let kd := kindOf i
        if kd == 0 || kd == 1 then
          let m := if kd == 0 then mergeT fL x y else mergeT gL x y
          let base := if kd == 0 then 0 else 3
          if m == inf then seamCmp := seamCmp.set! (base + 2) (seamCmp[base + 2]! + 1)
          else if dist[i]! == m then seamCmp := seamCmp.set! base (seamCmp[base]! + 1)
          else seamCmp := seamCmp.set! (base + 1) (seamCmp[base + 1]! + 1)
      -- trap composition by kind (would-be trap nodes)
      let mut tk : Array Nat := #[0, 0, 0, 0]
      for i in nc do
        if dist[i]! == inf then tk := tk.set! (kindOf i) (tk[kindOf i]! + 1)
      let _ := kname
      -- RATES: non-coincident transfer (multiplicities) — spectral radius ρ_NC and Perron kind proportions
      let isNC (i : Nat) : Bool := !isCo i
      let mut v : Array Float := (Array.range nn).map fun i => if isNC i then 1.0 else 0.0
      let mut rho : Float := 0
      for _ in [0:400] do
        let mut w : Array Float := Array.replicate nn 0
        for i in [0:nn] do
          if isNC i && v[i]! != 0 then
            for qq in [0:edges[i]!.size] do
              let j := edges[i]![qq]!
              if isNC j then w := w.set! j (w[j]! + v[i]! * Float.ofNat eMul[i]![qq]!)
        let sw := w.foldl (· + ·) 0
        let sv := v.foldl (· + ·) 0
        rho := if sv > 0 then sw / sv else 0
        v := if sw > 0 then w.map (· / sw) else w
      let prop : Array Float := (Array.range 4).map fun kd =>
        (List.range nn).foldl (fun acc i => if isNC i && kindOf i == kd then acc + v[i]! else acc) 0
      let r3 (x : Float) : Float := (x * 1000.0).round / 1000.0
      -- level filling from the deepest node: counts by kind (L,R,G,LR) + C, run past the wall
      let fillStr : String := Id.run do
        match deep[0]? with
        | none => return ""
        | some o =>
          let ovF (i : Nat) : Float := let (x, y, t) := nodes[i]!
            let tf := (List.range t.size).foldl (fun acc k => acc + ratF t[k]! * betaF ^ (Float.ofNat k)) 0
            min lenF[x]! (tf + lenF[y]!) - max 0 tf
          let K := dist[o]! + 12
          let mut fr : Array (Nat × Nat) := #[(o, 1)]
          let mut rowsS : Array String := #[]
          for k in [0:K+1] do
            let mut c : Array Nat := #[0, 0, 0, 0, 0]
            for (i, m) in fr do
              let kd := if isCo i then 4 else kindOf i
              c := c.set! kd (c[kd]! + m)
            let tot := c.foldl (· + ·) 0
            let ncTot := tot - c[4]!
            -- left-end types: x-vertex (t < 0), y-vertex (t > 0), shared (t = 0)
            let mut xl := 0
            let mut yl := 0
            let mut sh := 0
            for (i, m) in fr do
              let (_, _, t) := nodes[i]!
              if t.all (· == 0) then sh := sh + m
              else
                let tf := (List.range t.size).foldl (fun acc q => acc + ratF t[q]! * betaF ^ (Float.ofNat q)) 0
                if tf < 0 then xl := xl + m else yl := yl + m
            let predX := betaF ^ (Float.ofNat k) * ovF o / meanLen
            rowsS := rowsS.push s!"k{k}:L{c[0]!},R{c[1]!},G{c[2]!},LR{c[3]!},C{c[4]!},N{tot},NCfrac{r3 (Float.ofNat ncTot / Float.ofNat tot)},xLeft{xl},yLeft{yl},sharedLeft{sh},predX{r3 predX}"
            let mut nx : Std.HashMap Nat Nat := {}
            for (i, m) in fr do
              for qq in [0:edges[i]!.size] do
                let j := edges[i]![qq]!
                nx := nx.insert j (nx.getD j 0 + m * eMul[i]![qq]!)
            fr := nx.toArray
          return s!" fill {rowsS.toList}"
      let rateStr := s!" RATES beta {r3 betaF} rhoNC {r3 rho} ratio {r3 (rho / betaF)} NCprop[L,R,G,LR] {(prop.map r3).toList}{fillStr}"
      return s!" ASSEMBLY nc {nc.length} wouldBeTrap {nInf} maxDepth {maxD} profile {prof} KINDS[L,R,G,LR] trapKinds {tk.toList} seamClosedForm[L:eq,lt,inf;R:eq,lt,inf] {seamCmp.toList} perLevel {perLev.toList} {rateStr} {" | ".intercalate parts.toList}"
    let isAl (i : Nat) : Bool := let (_, _, t) := nodes[i]!; t.all (· == 0)
    let mut isRA : Array Bool := Array.replicate nn false
    for i in bad do
      let (x, y, t) := nodes[i]!
      isRA := isRA.set! i ((vsub (vadd t Lam[y]!) Lam[x]!).all (· == 0))
    -- bad nodes that reach an aligned (left or right) bad node
    let mut reachAl : Array Bool := (Array.range nn).map fun i => !good[i]! && (isAl i || isRA[i]!)
    reachAl := reachClosure edges reachAl (fun i => !good[i]!)
    let nAl := (bad.filter isAl).length
    let nRA := (bad.filter fun i => isRA[i]!).length
    let nCF := (bad.filter fun i => !reachAl[i]!).length
    let ncSeeds := (bad.filter (· < nSeeds)).length
    -- seed-depth audit: for each level L, seeds at level L not reachable from lower-level seeds
    let maxLev := seedLev.foldl max 0
    let mut needLev := 0
    let mut newPerLev : Array Nat := #[]
    for L in [0:maxLev+1] do
      let mut reach : Array Bool := Array.replicate nn false
      let mut queue : Array Nat := #[]
      for i in [0:nSeeds] do
        if seedLev[i]! < L then
          reach := reach.set! i true
          queue := queue.push i
      let mut h := 0
      while h < queue.size do
        let j := queue[h]!
        h := h + 1
        for c in edges[j]! do
          if !reach[c]! then
            reach := reach.set! c true
            queue := queue.push c
      let fresh := ((List.range nSeeds).filter fun i => seedLev[i]! == L && !reach[i]!).length
      newPerLev := newPerLev.push fresh
      if fresh > 0 then needLev := L
    -- miss evidence: the trap nodes themselves (first 40)
    let trapList := (bad.take 40).map fun i => let (x, y, t) := nodes[i]!; s!"({x},{y},{reprStr (t.toList.map ratS)})"
    let trapStr := if bad.isEmpty then "" else s!" trapNodes {trapList}"
    return s!"seeds {nSeeds} nodes {nn} trap {bad.length} leftAligned {nAl} rightAligned {nRA} cutFreeTrapNodes {nCF} ncSeeds {ncSeeds} degPerron {d} seedExactChecks {nExact} {cylInfo} seedLevelNeeded {needLev} unsaturatedRoots {unsaturated} freshPerLevel {newPerLev.toList}{trapStr}{assembleStr}"


def designPermsAux : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, l => if l.isEmpty then [[]] else l.flatMap fun x => (designPermsAux k (l.erase x)).map (x :: ·)

/-- `M` (given by its columns) is the lexicographically least matrix of its relabelling orbit among the
relabellings that keep the column sums non-decreasing (Burnside/orbit reduction). -/
def isCanonMatrix (cols : Array (Array Nat)) (perms : Array (Array Nat)) : Bool := Id.run do
  let n := cols.size
  let lens : Array Nat := cols.map fun c => c.foldl (· + ·) 0
  for i in [0:n-1] do
    if lens[i]! > lens[i+1]! then return false
  let flat (M : Array (Array Nat)) : List Nat := (M.toList.map Array.toList).flatten
  let f0 := flat cols
  for p in perms do
    -- relabelled matrix: column p b, row p a  =  cols[b][a]
    let mut M' : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
    for b in [0:n] do
      for a in [0:n] do
        M' := M'.set! p[b]! (M'[p[b]!]!.set! p[a]! ((cols[b]!)[a]!))
    let lens' : Array Nat := M'.map fun c => c.foldl (· + ·) 0
    if (List.range (n - 1)).all fun i => lens'[i]! ≤ lens'[i+1]! then
      if decide (flat M' < f0) then return false
  return true

-- DESIGN (trap construction per level): for a fixed incidence matrix, build the images position by position
-- (all letters' position p before position p+1). After each completed position, grow the descendant set of every
-- left seam (x, y, 0), x ≠ y, using only the subtiles already decided; a coincidence found from decided letters is
-- permanent, so a branch is cut as soon as every seam has met one. Leaves = arrangements with a trapped left seam.
-- Right seams = left seams of the reversed substitution (same matrix), so NC = S_L ∪ rev(S_L).
structure DesignCtx where
  n : Nat
  g : Poly
  Lam : Array (Array Rat)
  lo : Rat
  hi : Rat
  gk : String
  lens : Array Nat

-- Build one guarded FAMILY from a fixed original matrix and an exact carrier.
-- Each variable chooses an entire image with that matrix column's Parikh counts.
-- Only individual images and pairs of images are enumerated, never their full
-- Cartesian product of substitutions. Real seed guards remain supplied source
-- data; all-nodes seeds instead count geometric capacity. Carrier coverage is a
-- separate obligation. An overlapping child outside the carrier is an explicit
-- exit, not a discarded edge. No Float operations or per-family adapters occur.
def sourceImageCapacityFamily (C : DesignCtx) (cols : Array (Array Nat))
    (carrier : Array (Nat × Nat × Poly))
    (seeds : Array (Nat × Implementation.Substitutions.SymbolicTrapCapacity.Guard)) :
    MemoM Implementation.Substitutions.SymbolicTrapCapacity.Family := do
  let d := C.g.size - 1
  let choices := cols.map fun col => (multisetPerms col.toList).toArray.map List.toArray
  let offsets := choices.map fun ws => ws.map fun w => Id.run do
    let mut p := vzero d
    let mut os := #[]
    for a in w do
      os := os.push p
      p := vadd p C.Lam[a]!
    return os
  let key (a b : Nat) (t : Poly) := s!"{a},{b},{reprStr t.toList}"
  let mut ids : Std.HashMap String Nat := {}
  for v in [0:carrier.size] do
    let (a, b, t) := carrier[v]!
    ids := ids.insert (key a b t) v
  let mut edges := #[]
  for v in [0:carrier.size] do
    let (a, b, t) := carrier[v]!
    for x in [0:choices[a]!.size] do
      for y in [0:choices[b]!.size] do
        -- One source letter has one chosen image even when it occurs on both sheets.
        if a != b || x == y then
          let w := choices[a]![x]!
          let z := choices[b]![y]!
          let clause := if a == b then #[(a, x)] else #[(a, x), (b, y)]
          for j in [0:w.size] do
            for k in [0:z.size] do
              let u := vadd (mulBeta C.g t) (vsub offsets[b]![y]![k]! offsets[a]![x]![j]!)
              let c := w[j]!
              let e := z[k]!
              let left ← mSignK C.gk C.g (vsub C.Lam[c]! u) C.lo C.hi
              if left > 0 then
                let right ← mSignK C.gk C.g (vadd C.Lam[e]! u) C.lo C.hi
                if right > 0 then
                  edges := edges.push ⟨v, ids[key c e u]?, j, k, #[clause]⟩
  return {
    domains := choices.map Array.size
    coincidence := carrier.map fun (a, b, t) => a == b && t.all (· == 0)
    seeds := seeds
    edges := edges }

-- Exact coefficient envelope from the companion stable projection. Entries are
-- elements of Q(beta); all norm bounds are certified rational upper bounds.
abbrev CapacityFieldMatrix := Array (Array Poly)

def capacityCompanionStep (g : Poly) (A : CapacityFieldMatrix) : CapacityFieldMatrix :=
  let d := g.size - 1
  (Array.range d).map fun i => (Array.range d).map fun j =>
    vsub (if i == 0 then vzero d else A[i-1]![j]!) (A[d-1]![j]!.map (g[i]! * ·))

def capacityNormUpper (A : CapacityFieldMatrix) (lo hi : Rat) : Rat :=
  A.foldl (fun largest row => max largest (row.foldl (fun total x =>
    let (a, b) := polyInterval x lo hi
    total + max (ratAbs a) (ratAbs b)) 0)) 0

structure CapacityEnvelopeResult where
  denominator : Nat
  blockLength : Nat
  contraction : Rat
  digitBound : Rat
  stableRadius : Rat
  physicalRadius : Rat
  coefficientBound : Nat
  deriving Repr

def sourceCapacityEnvelope (C : DesignCtx) (cols : Array (Array Nat)) :
    MemoM (Except String CapacityEnvelopeResult) := do
  let d := C.g.size - 1
  if d == 0 || C.g.back! != 1 || C.g[0]! == 0 || C.g.any (fun q => q.den != 1) then
    return .error "a monic integral nonzero-constant Perron minimal polynomial is required"
  if peval C.g 1 ≥ 0 then
    return .error "polynomial failed the exact Pisot test"
  -- At radius 1 the Schur form can be singular for reciprocal pairs even
  -- without a unit-circle root. Certify inside a rational radius <1 instead.
  match schurIn C.g with
  | some inside =>
    if inside != d - 1 then return .error "polynomial failed the exact Pisot test"
  | none => pure ()
  let mut radius : Rat := 1 / 2
  while schurIn (scalePoly C.g radius) != some (d - 1) do
    radius := (1 + radius) / 2
  if C.lo < 1 || C.lo ≥ C.hi || peval C.g C.lo > 0 || peval C.g C.hi < 0 then
    return .error "invalid positive root bracket"
  if cols.size != C.n || C.Lam.size != C.n || C.n == 0 ||
      cols.any (fun c => c.size != C.n || c.all (· == 0)) ||
      C.Lam.any (fun v => v.size != d) then return .error "invalid original source dimensions"
  for b in [0:C.n] do
    let sum := (Array.range C.n).foldl (fun s a =>
      vadd s (C.Lam[a]!.map (fun x => (cols[b]![a]! : Rat) * x))) (vzero d)
    if sum != mulBeta C.g C.Lam[b]! then return .error "source lengths do not intertwine the original matrix"
    if (← mSignK C.gk C.g C.Lam[b]! C.lo C.hi) ≤ 0 then return .error "nonpositive source length"
  let unit (i : Nat) := (Array.range d).map fun j => if i == j then (1 : Rat) else 0
  let deriv := (Array.range d).map fun i => ((i + 1 : Nat) : Rat) * C.g[i+1]!
  let some inverse := fieldInv? C.g deriv | return .error "inseparable field polynomial"
  -- q(x)=g(x)/(x-beta); q(beta)=g'(beta). q/g' is the right eigenvector
  -- normalized against the physical evaluation row (1,beta,...).
  let right := (Array.range d).map fun i =>
    fieldMul C.g inverse ((Array.range d).map fun k => if i+k+1 ≤ d then C.g[i+k+1]! else 0)
  let P := (Array.range d).map fun i => (Array.range d).map fun j => fieldMul C.g right[i]! (unit j)
  let B := (Array.range d).map fun i => (Array.range d).map fun j =>
    vsub (if i == j then unit 0 else vzero d) P[i]![j]!
  let den := C.Lam.foldl (fun a v => v.foldl (fun b q => Nat.lcm b q.den) a) 1
  let lamZ := C.Lam.map fun v => v.map (fun x => (den : Rat) * x)
  let letterBounds := lamZ.map fun v => v.foldl (fun b x => max b (ratAbs x)) 0
  let digit := 2 * (cols.foldl (fun b col => max b
    ((Array.range C.n).foldl (fun s a => s + ((col[a]! : Nat) : Rat) * letterBounds[a]!) 0)) 0)
  let mut powers := #[B]
  let mut current := capacityCompanionStep C.g B
  let mut block := 1
  -- Pisot contraction makes this search terminate. No fixed power cutoff.
  while true do
    let mut contract := true
    for row in current do
      let mut rowNorm := vzero d
      for x in row do
        let sign ← mSignK C.gk C.g x C.lo C.hi
        rowNorm := vadd rowNorm (if sign < 0 then vneg x else x)
      if (← mSignK C.gk C.g (vsub (unit 0) rowNorm) C.lo C.hi) ≤ 0 then contract := false
    if contract then break
    powers := powers.push current
    current := capacityCompanionStep C.g current
    block := block + 1
  let mut lo := C.lo
  let mut hi := C.hi
  let mut q := capacityNormUpper current lo hi
  while q ≥ 1 do
    let refined := refineBracket C.g lo hi
    lo := refined.1
    hi := refined.2
    q := capacityNormUpper current lo hi
  let forcing := digit * (powers.foldl (fun s A => s + capacityNormUpper A lo hi) 0)
  let stable := forcing / (1 - q)
  let physicalLength := lamZ.foldl (fun s v => max s (polyInterval v lo hi).2) 0
  let rightNorm := right.foldl (fun s v =>
    let (a,b) := polyInterval v lo hi
    max s (max (ratAbs a) (ratAbs b))) 0
  let physical := physicalLength * rightNorm
  return .ok ⟨den, block, q, digit, stable, physical, (stable + physical).ceil.toNat⟩

structure CapacitySourceInput where
  name : String
  polynomial : Array Int
  columns : Array (Array Nat)
  deriving Lean.FromJson

def capacityCarrier (C : DesignCtx) (E : CapacityEnvelopeResult) : MemoM (Array (Nat × Nat × Poly)) := do
  let d := C.g.size - 1
  let lattice := (intRowBasis (C.Lam.map fun w => w.map fun x =>
    (x * (E.denominator : Rat)).num) d).map fun w =>
      w.map fun (x : Int) => (x : Rat) / (E.denominator : Rat)
  let R : Int := E.coefficientBound
  let mut v := Array.replicate d (-R)
  let mut nodes := #[]
  let mut done := false
  while !done do
    let t := v.map fun (x : Int) => (x : Rat) / (E.denominator : Rat)
    if (coordsIn lattice t).isSome then
      for a in [0:C.n] do
        if (← mSignK C.gk C.g (vsub C.Lam[a]! t) C.lo C.hi) > 0 then
          for b in [0:C.n] do
            if (← mSignK C.gk C.g (vadd C.Lam[b]! t) C.lo C.hi) > 0 then
              nodes := nodes.push (a, b, t)
    let mut i := 0
    while i < d && v[i]! == R do
      v := v.set! i (-R)
      i := i + 1
    if i == d then done := true else v := v.set! i (v[i]! + 1)
  return nodes

-- Inputs are matrix columns plus their known Perron polynomial. No factorization
-- and no NC classification is used to construct this common family.
def capacitySourcesMain (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: --capacity-sources FILE.json [count]")
  let parsed := Lean.Json.parse (← IO.FS.readFile path) >>= Lean.fromJson? (α := Array CapacitySourceInput)
  let inputs ← match parsed with | .ok xs => pure xs | .error e => throw (IO.userError e)
  let out ← IO.getStdout
  for input in inputs do
    let g := input.polynomial.map fun (x : Int) => (x : Rat)
    let n := input.columns.size
    if n == 0 || g.size < 2 || input.columns.any (fun c => c.size != n) then
      throw (IO.userError s!"{input.name}: invalid source dimensions")
    let imgs := input.columns.toList.map fun col =>
      (List.range n).flatMap fun a => List.replicate col[a]! a
    let some Lam := lambdaVec g imgs | throw (IO.userError s!"{input.name}: no field length vector")
    let some (lo, hi) := perronBracket g | throw (IO.userError s!"{input.name}: no Perron bracket")
    let C : DesignCtx := ⟨n, g, Lam, lo, hi, reprStr g.toList ++ "#" ++ ratS lo,
      input.columns.map fun c => c.foldl (· + ·) 0⟩
    let (result, memo) := (sourceCapacityEnvelope C input.columns).run {}
    let E ← match result with | .ok e => pure e | .error e => throw (IO.userError s!"{input.name}: {e}")
    out.putStrLn s!"{input.name}\tENVELOPE {repr E}"
    out.flush
    if args.contains "count" then
      let action : MemoM _ := do
        let nodes ← capacityCarrier C E
        let seeds := (Array.range nodes.size).map fun v => (v, #[#[]])
        let family ← sourceImageCapacityFamily C input.columns nodes seeds
        return (nodes.size, Implementation.Substitutions.SymbolicTrapCapacity.count family)
      let ((size, count), _) := action.run memo
      match count with
      | .error e => throw (IO.userError e)
      | .ok r => out.putStrLn s!"{input.name}\tGEOMETRIC_CAPACITY nodes {size} {repr r}"

def designAlive (C : DesignCtx) (pre : Array (Array Nat)) : MemoM (Array Bool) := do
  let n := C.n
  let d := C.g.size - 1
  let offs : Array (Array (Array Rat)) := pre.map fun w => Id.run do
    let mut p := vzero d
    let mut os := #[]
    for a in w do
      os := os.push p
      p := vadd p C.Lam[a]!
    return os
  let valid (a b : Nat) (t : Poly) : MemoM Bool := do
    let s1 ← mSignK C.gk C.g (vsub C.Lam[a]! t) C.lo C.hi
    if s1 > 0 then return (← mSignK C.gk C.g (vadd C.Lam[b]! t) C.lo C.hi) > 0 else return false
  let key (x y : Nat) (t : Poly) := s!"{x},{y},{reprStr t.toList}"
  let mut ids : Std.HashMap String Nat := {}
  let mut nodes : Array (Nat × Nat × Poly) := #[]
  let mut seeds : Array Nat := #[]
  -- start at the target: a left seam (x, y, 0) whose first-letter orbits merge dies exactly at the merge time
  -- (seam_orbit), so only pairs with never-merging f-orbits are seeded; none ⇒ no left-seam trap (closed form)
  let fOK := pre.all fun w => w.size ≥ 1
  let fL (a : Nat) : Nat := if fOK then (pre[a]!)[0]! else a
  let merges (x y : Nat) : Bool := Id.run do
    let mut a := x
    let mut b := y
    for _ in [0:n * n + 1] do
      if a == b then return true
      a := fL a
      b := fL b
    return a == b
  for x in [0:n] do
    for y in [0:n] do
      if x != y && !(fOK && merges x y) then
        ids := ids.insert (key x y (vzero d)) nodes.size
        seeds := seeds.push nodes.size
        nodes := nodes.push (x, y, vzero d)
  let mut edges : Array (Array Nat) := #[]
  let mut head := 0
  while head < nodes.size && nodes.size < 200000 do
    let (x, y, t) := nodes[head]!
    head := head + 1
    let mut es : Array Nat := #[]
    if !(x == y && t.all (· == 0)) then
      for i in [0:pre[x]!.size] do
        for j in [0:pre[y]!.size] do
          let u := vadd (mulBeta C.g t) (vsub offs[y]![j]! offs[x]![i]!)
          let xi := pre[x]![i]!
          let yj := pre[y]![j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let tgt := (ids[k]?).getD nodes.size
            if (ids[k]?).isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
    edges := edges.push es
  while edges.size < nodes.size do edges := edges.push #[]
  let good0 : Array Bool := nodes.map fun (x, y, t) => x == y && t.all (· == 0)
  let good := reachClosure edges good0
  return seeds.map fun s => !good[s]!

partial def designDFS (C : DesignCtx) (slots : Array (Nat × Nat)) (k : Nat) (pre : Array (Array Nat))
    (rem : Array (Array Nat)) (acc : Array String) (nodesVisited : Nat) (stop1 : Bool := false) :
    MemoM (Array String × Nat) := do
  if stop1 && acc.size > 0 then return (acc, nodesVisited)
  -- checkpoint after a completed position row (or at the leaf)
  let atRowEnd := k == slots.size || (k > 0 && slots[k-1]!.2 != slots[k]!.2)
  if atRowEnd && k > 0 then
    let alive ← designAlive C pre
    if !(alive.any id) then return (acc, nodesVisited + 1)
  if k == slots.size then
    let s := "|".intercalate (pre.toList.map fun w => ",".intercalate (w.toList.map toString))
    return (acc.push s, nodesVisited + 1)
  let (c, _) := slots[k]!
  let mut acc := acc
  let mut nv := nodesVisited + 1
  for a in [0:C.n] do
    if rem[c]![a]! > 0 then
      let pre' := pre.set! c (pre[c]!.push a)
      let rem' := rem.set! c (rem[c]!.set! a (rem[c]![a]! - 1))
      let (acc', nv') ← designDFS C slots (k + 1) pre' rem' acc nv stop1
      acc := acc'
      nv := nv'
  return (acc, nv)

-- EXACT SEAM GRAPH IN Z^d (d = deg of the cell's Perron factor P). An offset t = Λ·(Parikh vector) lies in Z[β]/(1/D):
-- D = common denominator of all Λ_a, so D·t ∈ Z[x]/(P) = Z^d (P monic). β·t is the integer companion step, node equality is
-- vector equality, and the sign of Σ_j c_j β^j depends only on c ∈ Z^d and the cell's β: one table per cell, shared by every
-- matrix and arrangement of the cell (interval-certified, exact fallback). Mirror nodes (x,y,t) ~ (y,x,−t) are identified.
structure ZCtx3 where
  C : DesignCtx
  d : Nat
  pc : Array Int                 -- P, monic, low → high, size d + 1
  lamD : Array (Array Int)       -- D·Λ_a ∈ Z^d
  pb : Array Int × Array Int     -- certified fixed-point bounds on β^j, in units of 2^-sc
  sc : Nat                       -- scale, derived from the width of the β bracket
  pbL : Array Int64              -- the same bounds as machine words
  pbH : Array Int64
  wlim : Int                     -- coordinates up to wlim cannot overflow a machine-word sum (7·wlim·max pb < 2^62)

def mulBetaZ (pc t : Array Int) : Array Int :=
  let d := t.size
  let top := t[d - 1]!
  (Array.range d).map fun j => (if j == 0 then (0 : Int) else t[j - 1]!) - top * pc[j]!

-- Certified bounds floor(lo^j·2^sc), ceil(hi^j·2^sc), j < d, at a scale chosen from the data: sc = (bits needed to
-- resolve the bracket width hi − lo) + 3. Finer bounds cannot decide more signs than the bracket allows, and at this
-- scale every product in the sign test stays in machine words.
def scaleOfBracket (lo hi : Rat) : Nat :=
  let w := hi - lo
  if w ≤ 0 then 128 else (Nat.log2 (w.den / w.num.natAbs + 1)) + 4

def powBoundsS (sc : Nat) (lo hi : Rat) (d : Nat) : Array Int × Array Int := Id.run do
  let mut ls : Array Int := #[]
  let mut hs : Array Int := #[]
  let mut pl : Rat := 1
  let mut ph : Rat := 1
  for _ in [0:d] do
    ls := ls.push (pl * ((2 ^ sc : Nat) : Rat)).floor
    hs := hs.push (ph * ((2 ^ sc : Nat) : Rat)).ceil
    pl := pl * lo
    ph := ph * hi
  return (ls, hs)

-- Sign of Σ_j c_j β^j: certified interval first (pure integer arithmetic, no table: for wide windows a table of boxed
-- vectors costs more memory than the six multiply-adds it saves); the exact Q(β) sign (mSignK, cached) only when the
-- interval straddles 0.
-- wide path (arbitrary-precision Int), used when a coordinate exceeds the machine-word guard
def signWide3 (Z : ZCtx3) (a b : Array Int) (sb : Int) : Option Int := Id.run do
  let mut lower : Int := 0
  let mut upper : Int := 0
  let mut sabs : Int := 0
  let mut zero := true
  for j in [0:Z.d] do
    let w := a[j]! + sb * b[j]!
    if w != 0 then zero := false
    sabs := sabs + (if w < 0 then -w else w)
    if w > 0 then
      lower := lower + w * Z.pb.1[j]!
      upper := upper + w * Z.pb.2[j]!
    else if w < 0 then
      lower := lower + w * Z.pb.2[j]!
      upper := upper + w * Z.pb.1[j]!
  if zero then return some 0
  let slack : Int := 2 * (Z.d : Int) * sabs
  if lower - slack > 0 then return some 1
  if upper + slack < 0 then return some (-1)
  return none

-- machine-word path: every coordinate is checked against wlim first, so no Int64 sum can wrap; otherwise the wide path
def signFast3 (Z : ZCtx3) (a b : Array Int) (sb : Int) : Option Int := Id.run do
  let mut lower : Int64 := 0
  let mut upper : Int64 := 0
  let mut sabs : Int64 := 0
  let mut zero := true
  for j in [0:Z.d] do
    let w : Int := a[j]! + sb * b[j]!
    if w > Z.wlim || w < -Z.wlim then return signWide3 Z a b sb
    if w != 0 then
      zero := false
      let w64 := Int64.ofInt w
      if w > 0 then
        sabs := sabs + w64
        lower := lower + w64 * Z.pbL[j]!
        upper := upper + w64 * Z.pbH[j]!
      else
        sabs := sabs - w64
        lower := lower + w64 * Z.pbH[j]!
        upper := upper + w64 * Z.pbL[j]!
  if zero then return some 0
  let slack : Int64 := 2 * (Z.d.toUInt64.toInt64) * sabs
  if lower - slack > 0 then return some 1
  if upper + slack < 0 then return some (-1)
  return none

def signZ3 (Z : ZCtx3) (a b : Array Int) (sb : Int) : MemoM Int := do
  match signFast3 Z a b sb with
  | some s => return s
  | none =>
    -- undecided at this scale: the exact Q(β) sign (wide interval, then algebraic), cached
    let c : Array Int := (Array.range Z.d).map fun r => a[r]! + sb * b[r]!
    mSignK Z.C.gk Z.C.g (c.map fun (x : Int) => ((x : Int) : Rat)) Z.C.lo Z.C.hi

-- Is some seam seed (x < y, never-merging first-letter orbits) trapped? Lazy breadth-first search per seed that stops at
-- the first coincidence node (x = y, offset 0); every node on a found path is remembered as good for later seeds. Only a
-- seed whose whole reachable graph holds no coincidence node (a real trap) is searched exhaustively. Mirror nodes
-- (x,y,t) ~ (y,x,−t) are identified.
def anyAliveZ3 (Z : ZCtx3) (pre : Array (Array Nat)) (good0 : Std.HashSet (Nat × Nat × Array Int) := {}) :
    MemoM (Bool × Std.HashSet (Nat × Nat × Array Int)) := do
  let n := Z.C.n
  let d := Z.d
  let tp : Array (Array (Array Int)) := pre.map fun w => Id.run do
    let mut p : Array Int := Array.replicate d 0
    let mut os := #[]
    for a in w do
      os := os.push p
      let la := Z.lamD[a]!
      p := (Array.range d).map fun j => p[j]! + la[j]!
    return os
  let canon (x y : Nat) (u : Array Int) : Nat × Nat × Array Int :=
    let lead := (u.find? (· != 0)).getD 0
    if x > y || (x == y && lead < 0) then (y, x, u.map (- ·)) else (x, y, u)
  let nodeKey (x y : Nat) (u : Array Int) : Nat × Nat × Array Int := (x, y, u)
  let fL (a : Nat) : Nat := (pre[a]!)[0]!
  if !(pre.all fun w => w.size ≥ 1) then return (true, good0)
  let merges (x y : Nat) : Bool := Id.run do
    let mut a := x
    let mut b := y
    for _ in [0:n * n + 1] do
      if a == b then return true
      a := fL a
      b := fL b
    return a == b
  let z0 : Array Int := Array.replicate d 0
  -- goodness is permanent as more letters get decided (the edges used stay), so the set is inherited from the parent node
  let mut good : Std.HashSet (Nat × Nat × Array Int) := good0
  for x in [0:n] do
    for y in [x+1:n] do
      if !merges x y then
        -- BFS from (x, y, 0)
        let mut qx : Array Nat := #[x]
        let mut qy : Array Nat := #[y]
        let mut qu : Array (Array Int) := #[z0]
        let mut par : Array Nat := #[0]
        let mut seen : Std.HashSet (Nat × Nat × Array Int) := {}
        seen := seen.insert (nodeKey x y z0)
        let mut head := 0
        let mut found := false
        while head < qx.size && !found do
          let cx := qx[head]!
          let cy := qy[head]!
          let cu := qu[head]!
          let isGood := (cx == cy && cu.all (· == 0)) || good.contains (nodeKey cx cy cu)
          if isGood then
            found := true
            -- every node on the path back to the seed reaches a coincidence node
            let mut h := head
            let mut go := true
            while go do
              good := good.insert (nodeKey qx[h]! qy[h]! qu[h]!)
              if h == 0 then go := false else h := par[h]!
          else
            let bu := mulBetaZ Z.pc cu
            for i in [0:pre[cx]!.size] do
              for j in [0:pre[cy]!.size] do
                let txi := (tp[cx]!)[i]!
                let tyj := (tp[cy]!)[j]!
                let w : Array Int := Id.run do
                  let mut r : Array Int := Array.mkEmpty d
                  for q in [0:d] do r := r.push (bu[q]! + tyj[q]! - txi[q]!)
                  return r
                let xi := pre[cx]![i]!
                let yj := pre[cy]![j]!
                let lx := Z.lamD[xi]!
                let ly := Z.lamD[yj]!
                if (← signZ3 Z lx w (-1)) > 0 then
                  if (← signZ3 Z ly w 1) > 0 then
                    let (nx, ny, nu) := canon xi yj w
                    let k := nodeKey nx ny nu
                    if !seen.contains k then
                      seen := seen.insert k
                      qx := qx.push nx
                      qy := qy.push ny
                      qu := qu.push nu
                      par := par.push head
          head := head + 1
        if !found then return (true, good)
  return (false, good)

partial def designDFSZ3 (Z : ZCtx3) (slots : Array (Nat × Nat)) (k : Nat) (pre : Array (Array Nat))
    (rem : Array (Array Nat)) (good0 : Std.HashSet (Nat × Nat × Array Int)) (acc : Array String) : MemoM (Array String) := do
  let atRowEnd := k == slots.size || (k > 0 && slots[k-1]!.2 != slots[k]!.2)
  let mut good := good0
  if atRowEnd && k > 0 then
    let (alive, g2) ← anyAliveZ3 Z pre good
    if !alive then return acc
    good := g2
  if k == slots.size then
    return acc.push ("|".intercalate (pre.toList.map fun w => ",".intercalate (w.toList.map toString)))
  let (c, _) := slots[k]!
  let mut acc := acc
  for a in [0:Z.C.n] do
    if rem[c]![a]! > 0 then
      acc ← designDFSZ3 Z slots (k + 1) (pre.set! c (pre[c]!.push a)) (rem.set! c (rem[c]!.set! a (rem[c]![a]! - 1))) good acc
  return acc

def multinom (v : Array Nat) : Nat := Id.run do
  let mut num : Nat := 1
  let mut tot : Nat := 0
  for x in v do
    for i in [1:x+1] do
      tot := tot + 1
      num := num * tot / i
  return num

-- usage: --design N L [skipIrr] : every primitive N×N incidence matrix with column sums 1..L (labelled), grouped by the
-- level = max column sum; per level: total arrangements, irreducible Pisot (f), reducible (g), irreducible non-Pisot,
-- and the NC arrangements BUILT by the trap-design DFS (left seams + reversal), split irreducible / reducible,
-- with the DFS node count (work done) next to the arrangement count it replaces.
def designMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 2
  let maxL := (args[1]?.bind String.toNat?).getD 4
  let skipIrr := args.contains "skipIrr" || args.contains "hosts"
  -- hosts: reducible matrices only, stop at the first trap of each matrix, print its characteristic polynomial
  let hosts := args.contains "hosts"
  -- perMatrix: print every NC-hosting matrix's level, characteristic-polynomial key and NC count
  let perMatrix := args.contains "perMatrix"
  let perRow := args.contains "perRow"
  -- canonM: one representative matrix per relabelling orbit (rows are compared up to relabelling downstream)
  let canonM := args.contains "canonM"
  let irrOnly := args.contains "irrOnly"
  let dperms : Array (Array Nat) := ((designPermsAux nN (List.range nN)).map List.toArray).toArray
  -- activeOnly: skip the inert cell types predicted by the small NC set (keep integer β, or a root ±1)
  let activeOnly := args.contains "activeOnly"
  -- known=FILE: characteristic polynomials already known to host a trap (lines "HOST\tL\tkey"); skipped
  let knownFile : Option String := (args.find? (·.startsWith "known=")).map fun a => (a.drop 6).toString
  let mut known : Std.HashSet String := {}
  match knownFile with
  | some f =>
    let txt ← IO.FS.readFile f
    for ln in txt.splitOn "\n" do
      match ln.splitOn "\t" with
      | [_, _, k] => known := known.insert k
      | _ => pure ()
  | none => pure ()
  let minL := ((args.find? (·.startsWith "minL=")).bind fun a => (a.drop 5).toString.toNat?).getD 0
  let mut skippedInert := 0
  let mut skippedKnown := 0
  -- sharding: shard=i/m processes the matrices whose first column index ≡ i (mod m)
  let (shI, shM) : Nat × Nat := match args.find? (·.startsWith "shard=") with
    | some a => match ((a.drop 6).toString.splitOn "/").map String.toNat! with
      | [i, m] => (i, m)
      | _ => (0, 1)
    | none => (0, 1)
  let out ← IO.getStdout
  -- all columns (compositions of s into nN parts, 1 ≤ s ≤ maxL)
  let mut colsL : Array (Array Nat) := #[]
  let rec comps (k s : Nat) : List (List Nat) :=
    match k with
    | 0 => if s == 0 then [[]] else []
    | k + 1 => (List.range (s + 1)).flatMap fun x => (comps k (s - x)).map (x :: ·)
  for s in [1:maxL+1] do
    for c in comps nN s do colsL := colsL.push c.toArray
  let nc := colsL.size
  let mut memo : Memo := {}
  -- per level accumulators: total f g nonP ncIrr ncRed dfsNodes
  let mut acc : Array (Array Nat) := Array.replicate (maxL + 1) (Array.replicate 8 0)
  let mut idx : Array Nat := Array.replicate nN 0
  let mut done := false
  while !done do
    let cols : Array (Array Nat) := idx.map fun i => colsL[i]!
    let lens := cols.map fun c => c.foldl (· + ·) 0
    let L := lens.foldl max 0
    let M : Mat := (Array.range nN).map fun a => (Array.range nN).map fun b => (((cols[b]!)[a]! : Nat) : Rat)
    if idx[0]! % shM == shI && L ≥ minL && (!canonM || isCanonMatrix cols dperms) && primitive M then
      memo := {}
      let arr := cols.foldl (fun p c => p * multinom c) 1
      -- a representative arrangement for the Perron data (depends on the matrix only)
      let rep : List (List Nat) := cols.toList.map fun c =>
        (List.range nN).flatMap fun a => List.replicate (c[a]!) a
      let (pd, m1) := (mPerron rep).run memo
      memo := m1
      let mut row := acc[L]!
      row := row.set! 0 (row[0]! + arr)
      match pd with
      | none => row := row.set! 3 (row[3]! + arr)
      | some (g, Lam, lo, hi) =>
        let gr := floatRoots g
        let irr := g.size - 1 == nN
        let pis := (gr.filter (fun z => cfAbs z ≥ 1.0 - 1e-9)).size ≤ 1
        if irr && !pis then row := row.set! 3 (row[3]! + arr)
        else
          if irr then row := row.set! 1 (row[1]! + arr) else row := row.set! 2 (row[2]! + arr)
          let cpKey := reprStr ((charpoly M).toList.map ratS)
          let cp := charpoly M
          let isActive := g.size - 1 == 1 || peval cp 1 == 0 || peval cp (-1) == 0
          if activeOnly && !isActive then skippedInert := skippedInert + 1
          if known.contains cpKey then skippedKnown := skippedKnown + 1
          if pis && !(irr && skipIrr) && !(irrOnly && !irr) && !(activeOnly && !isActive) && !(known.contains cpKey) then
            let gkey := reprStr g.toList ++ "#" ++ ratS lo
            let C : DesignCtx := ⟨nN, g, Lam, lo, hi, gkey, lens⟩
            let maxLen := lens.foldl max 0
            let mut slots : Array (Nat × Nat) := #[]
            for p in [0:maxLen] do
              for c in [0:nN] do
                if p < lens[c]! then slots := slots.push (c, p)
            let pre0 : Array (Array Nat) := Array.replicate nN #[]
            let ((sl, nv), m2) := (designDFS C slots 0 pre0 cols #[] 0 hosts).run memo
            memo := m2
            -- NC = S_L ∪ rev(S_L)
            let revS (s : String) : String :=
              "|".intercalate ((s.splitOn "|").map fun w => ",".intercalate (w.splitOn ",").reverse)
            let mut set : Std.HashSet String := {}
            for s in sl do
              set := set.insert s
              set := set.insert (revS s)
            if irr then row := row.set! 4 (row[4]! + set.size) else row := row.set! 5 (row[5]! + set.size)
            row := row.set! 6 (row[6]! + nv)
            if lens.all (· == lens[0]!) then row := row.set! 7 (row[7]! + set.size)
            if perRow then
              for r in set.toList do out.putStrLn s!"NCROW\t{r}"
            if perMatrix && set.size > 0 then
              out.putStrLn s!"NCM\t{L}\t{cpKey}\t{set.size}"
            if hosts && set.size > 0 then
              out.putStrLn s!"HOST\t{L}\t{cpKey}"
              known := known.insert cpKey
            if irr && set.size > 0 then
              out.putStrLn s!"IRREDUCIBLE NC FOUND: {set.toList.take 3}"
      acc := acc.set! L row
    -- next matrix
    let mut k := 0
    let mut carry := true
    while carry && k < nN do
      if idx[k]! + 1 < nc then idx := idx.set! k (idx[k]! + 1); carry := false
      else idx := idx.set! k 0; k := k + 1
    if carry then done := true
  out.putStrLn s!"skipped matrices: inert {skippedInert}, already-hosting {skippedKnown}"
  out.putStrLn "L\ttotal\tf_irrPisot\tg_reducible\tirrNonPisot\tNC_irr\tNC_red\tdfsNodes\tNC_constLen"
  for L in [1:maxL+1] do
    let r := acc[L]!
    out.putStrLn s!"{L}\t{r[0]!}\t{r[1]!}\t{r[2]!}\t{r[3]!}\t{r[4]!}\t{r[5]!}\t{r[6]!}\t{r[7]!}"

-- usage: --templates N LMAX : constant-length NC substitutions counted from TRAP TEMPLATES only (no substitution is
-- enumerated). A substitution of constant length L = a word of L columns (maps Fin N → Fin N). NC ⇔ some nonempty set P
-- of letter pairs is invariant (every column maps each pair of P injectively onto a pair of P). Primitivity fails ⇔ all
-- columns keep a proper letter set S inside S, or all columns map the classes of a cyclic partition one step on.
-- Every condition is "all columns lie in K"; with the intersection lattice of these column sets,
-- exact(K) = |K|^L − Σ_{K' ⊊ K} exact(K'), and NC_prim(L) = Σ exact(K) over K inside some Pres(P) and inside no
-- non-primitivity set. Result: an exact sum of exponentials Σ a_K |K|^L.
def templatesMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 3
  let lmax := (args[1]?.bind String.toNat?).getD 6
  let out ← IO.getStdout
  let nc := nN ^ nN
  let colOf (c : Nat) : Array Nat := (Array.range nN).map fun a => (c / nN ^ a) % nN
  let cols : Array (Array Nat) := (Array.range nc).map colOf
  let pairs : Array (Nat × Nat) := Id.run do
    let mut ps := #[]
    for a in [0:nN] do
      for b in [a+1:nN] do ps := ps.push (a, b)
    return ps
  let np := pairs.size
  let pidx (a b : Nat) : Option Nat := pairs.findIdx? fun (x, y) => (x == min a b && y == max a b)
  let maskOf (pred : Array Nat → Bool) : Nat := Id.run do
    let mut m := 0
    for c in [0:nc] do
      if pred cols[c]! then m := m ||| (1 <<< c)
    return m
  -- generators: Pres(P), Inv(S), Per(cyclic ordered partition)
  let mut pres : Array Nat := #[]
  for P in [1:2 ^ np] do
    let inP (i : Nat) : Bool := (P >>> i) % 2 == 1
    pres := pres.push (maskOf fun col => (List.range np).all fun i =>
      if !inP i then true else
        let (a, b) := pairs[i]!
        col[a]! != col[b]! && (match pidx col[a]! col[b]! with | some j => inP j | none => false))
  let mut bad : Array Nat := #[]
  for S in [1:2 ^ nN - 1] do
    let inS (a : Nat) : Bool := (S >>> a) % 2 == 1
    bad := bad.push (maskOf fun col => (List.range nN).all fun a => !inS a || inS col[a]!)
  -- cyclic partitions: label each letter with a class 0..k-1 (k ≥ 2, all classes used); columns send class i to i+1
  for k in [2:nN+1] do
    for lab in [0:k ^ nN] do
      let cls : Array Nat := (Array.range nN).map fun a => (lab / k ^ a) % k
      if (List.range k).all fun i => cls.contains i then
        bad := bad.push (maskOf fun col => (List.range nN).all fun a => cls[col[a]!]! == (cls[a]! + 1) % k)
  let gens := pres ++ bad
  -- intersection closure (intersect with generators until stable)
  let mut latt : Std.HashSet Nat := {}
  let mut queue : Array Nat := #[]
  for g in gens do
    if !latt.contains g then latt := latt.insert g; queue := queue.push g
  let mut h := 0
  while h < queue.size do
    let x := queue[h]!
    h := h + 1
    for g in gens do
      let y := x &&& g
      if !latt.contains y then latt := latt.insert y; queue := queue.push y
  let elems := queue
  let pop (m : Nat) : Nat := Id.run do
    let mut c := 0
    let mut x := m
    while x > 0 do
      c := c + x % 2
      x := x / 2
    return c
  let sizes := elems.map pop
  -- order by size so subsets come first
  let order := (Array.range elems.size).qsort fun i j => sizes[i]! < sizes[j]!
  let isSub (x y : Nat) : Bool := x &&& y == x
  let good := elems.map fun K => pres.any (isSub K ·) && !(bad.any (isSub K ·))
  out.putStrLn s!"N {nN} columns {nc} templates {pres.size} nonPrimitivitySets {bad.size} lattice {elems.size}"
  -- coefficients: NC_prim(L) = Σ_K coef_K |K|^L, coef from Möbius: exact(K) = Σ_{K' ⊆ K} μ(K',K) |K'|^L
  -- compute exact counts numerically per L (exact naturals)
  -- closed form: coefficient vector over |K| (exact(K) as a combination of c^L)
  let mut exv : Array (Array Int) := Array.replicate elems.size (Array.replicate (nc + 1) 0)
  for oi in [0:order.size] do
    let i := order[oi]!
    let mut v : Array Int := (Array.replicate (nc + 1) 0).set! sizes[i]! 1
    for oj in [0:oi] do
      let j := order[oj]!
      if elems[j]! != elems[i]! && isSub elems[j]! elems[i]! then
        v := (Array.range (nc + 1)).map fun c => v[c]! - exv[j]![c]!
    exv := exv.set! i v
  let coef : Array Int := (Array.range (nc + 1)).map fun c =>
    (List.range elems.size).foldl (fun acc i => if good[i]! then acc + exv[i]![c]! else acc) (0 : Int)
  let terms := ((List.range (nc + 1)).filter fun c => coef[c]! != 0 && c > 0).map fun c => s!"{coef[c]!}*{c}^L"
  out.putStrLn s!"CLOSED FORM NC_constLen_primitive(L) = {" + ".intercalate terms}"
  for L in [1:lmax+1] do
    let mut ex : Array Int := Array.replicate elems.size 0
    for oi in [0:order.size] do
      let i := order[oi]!
      let mut v : Int := (sizes[i]! : Int) ^ L
      for oj in [0:oi] do
        let j := order[oj]!
        if elems[j]! != elems[i]! && isSub elems[j]! elems[i]! then v := v - ex[j]!
      ex := ex.set! i v
    let tot := (List.range elems.size).foldl (fun acc i => if good[i]! then acc + ex[i]! else acc) (0 : Int)
    out.putStrLn s!"L {L} NC_constLen_primitive {tot}"

-- usage: --ledger FILE : per row, the Perron factor degree and the NON-PERRON factors of the characteristic
-- polynomial (exact, monic, with multiplicity): linear factors as x-r, cyclotomic by name, others by coefficients.
def ledgerMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let M := incMat imgs.length imgs
      let (_, facts) := factorize M
      let perron := facts.foldl (fun best (f, _) =>
        match best with
        | none => some f
        | some b => if radiusHi f > radiusHi b then some f else best) none
      let nameOf (f : Poly) : String :=
        let g := f.map (· / f.back!)
        if g.size == 2 then s!"x-({ratS (-g[0]!)})"
        else match cyc.find? (fun x => x.2 == g) with
          | some (nm, _) => nm
          | none => s!"[{",".intercalate (g.toList.map ratS)}]"
      let mut parts : Array String := #[]
      let mut removed := false
      for (f, m) in facts do
        let isP := !removed && (match perron with | some b => b == f | none => false)
        let m' := if isP then m - 1 else m
        if isP then removed := true
        if m' > 0 then parts := parts.push s!"{nameOf f}^{m'}"
      let pdeg := match perron with | some b => b.size - 1 | none => 0
      let np := if parts.isEmpty then "none" else " ".intercalate (parts.toList.mergeSort (· ≤ ·))
      out.putStrLn s!"{s}\tdegP{pdeg}\t{np}"

-- usage: --roots N LMAX : matrix level only (no arrangements, no traps). For every primitive N×N matrix with column
-- sums ≤ L, factor χ_M; record the Perron factor P (degree d, Pisot or not) and the non-Perron factors. Per level L
-- (max column sum): number of distinct Perron polynomials, how many are NEW at this level, how many are Pisot, the new
-- non-Perron factor types, and a check of the Perron–Frobenius/Kronecker structure (genuinely Pisot χ_M ⇒ non-Perron
-- part is a power of x).
def rootsMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 3
  let maxL := (args[1]?.bind String.toNat?).getD 3
  let out ← IO.getStdout
  let rec comps (k s : Nat) : List (List Nat) :=
    match k with
    | 0 => if s == 0 then [[]] else []
    | k + 1 => (List.range (s + 1)).flatMap fun x => (comps k (s - x)).map (x :: ·)
  let mut colsL : Array (Array Nat) := #[]
  for s in [1:maxL+1] do
    for c in comps nN s do colsL := colsL.push c.toArray
  let nc := colsL.size
  let pS (f : Poly) : String := ",".intercalate ((f.map (· / f.back!)).toList.map ratS)
  let mut seenP : Std.HashSet String := {}
  let mut seenX : Std.HashSet String := {}
  -- per level: distinct P, new P, new Pisot P (by degree), new extra types, violations of the Pisot structure
  let mut perP : Array (Std.HashSet String) := Array.replicate (maxL + 1) {}
  let mut newP : Array (Array String) := Array.replicate (maxL + 1) #[]
  let mut newX : Array (Array String) := Array.replicate (maxL + 1) #[]
  let mut viol : Array Nat := Array.replicate (maxL + 1) 0
  let mut pisotCls : Array (Std.HashMap String Nat) := Array.replicate (maxL + 1) {}
  let mut idx : Array Nat := Array.replicate nN 0
  let mut done := false
  -- process matrices in increasing level so "new" is well defined: two passes over L
  for Lc in [1:maxL+1] do
    idx := Array.replicate nN 0
    done := false
    while !done do
      let cols : Array (Array Nat) := idx.map fun i => colsL[i]!
      let lens := cols.map fun c => c.foldl (· + ·) 0
      let L := lens.foldl max 0
      if L == Lc then
        let M : Mat := (Array.range nN).map fun a => (Array.range nN).map fun b => (((cols[b]!)[a]! : Nat) : Rat)
        if primitive M then
          let (_, facts) := factorize M
          let perron := facts.foldl (fun best (f, _) =>
            match best with
            | none => some f
            | some b => if radiusHi f > radiusHi b then some f else best) none
          match perron with
          | none => pure ()
          | some P =>
            let ps := pS P
            perP := perP.set! L (perP[L]!.insert ps)
            let rts := floatRoots P
            let pisotP := (rts.filter fun z => cfAbs z ≥ 1.0 - 1e-9).size == 1
            if !seenP.contains ps then
              seenP := seenP.insert ps
              newP := newP.set! L (newP[L]!.push s!"{ps}{if pisotP then "" else "(nonPisot)"}")
            -- other factors
            let mut removed := false
            let mut bigOther := 0
            let mut extras : Array String := #[]
            for (f, m) in facts do
              let isP := !removed && f == P
              if isP then removed := true
              let m' := if isP then m - 1 else m
              if m' > 0 then
                let fs := pS f
                extras := extras.push fs
                bigOther := bigOther + m' * ((floatRoots f).filter fun z => cfAbs z ≥ 1.0 - 1e-9).size
                if !seenX.contains fs then
                  seenX := seenX.insert fs
                  newX := newX.set! L (newX[L]!.push fs)
            -- genuinely Pisot χ_M: P Pisot and no other root of modulus ≥ 1
            if pisotP && bigOther == 0 then
              let onlyX := extras.all (· == "0,1")
              if !onlyX then viol := viol.set! L (viol[L]! + 1)
              let key := s!"d{P.size - 1}{if extras.isEmpty then "" else "*x^k"}"
              pisotCls := pisotCls.set! L (pisotCls[L]!.insert key (pisotCls[L]!.getD key 0 + 1))
      let mut k := 0
      let mut carry := true
      while carry && k < nN do
        if idx[k]! + 1 < nc then idx := idx.set! k (idx[k]! + 1); carry := false
        else idx := idx.set! k 0; k := k + 1
      if carry then done := true
    let npis := (newP[Lc]!.filter fun s => !(s.endsWith "(nonPisot)")).size
    out.putStrLn s!"N {nN} L {Lc}: distinct Perron polys {perP[Lc]!.size}, NEW {newP[Lc]!.size} (Pisot {npis}); NEW non-Perron factor types {newX[Lc]!.size}; genuinely-Pisot matrices by class {pisotCls[Lc]!.toList}; Kronecker/PF violations {viol[Lc]!}"
    out.putStrLn s!"   new Pisot Perron polys: {(newP[Lc]!.filter fun s => !(s.endsWith "(nonPisot)")).toList.take 12}"
    out.putStrLn s!"   new non-Perron types: {newX[Lc]!.toList.take 16}"

-- ===== generative NC construction for N letters (--build) =====
/-- One-dimensional rational nullspace of `A` (n columns), if it is one-dimensional. -/
def nullVec1 (A : Array (Array Rat)) (n : Nat) : Option (Array Rat) := Id.run do
  let aug := A.map fun r => r.push 0
  let (B, piv) := rrefAug aug n
  let free := (List.range n).filter fun j => !piv.contains j
  match free with
  | [f] =>
    let mut x : Array Rat := Array.replicate n 0
    x := x.set! f 1
    for (pc, i) in piv.zipIdx do
      x := x.set! pc (-(B[i]![f]!))
    return some x
  | _ => return none

/-- Unit refinement (integer β, integer lengths ℓ) has a nonempty set of unit pairs that every column maps
injectively onto pairs of the set (the constant-length NC criterion). -/
def unitTemplateOK (imgs : Array (Array Nat)) (ell : Array Nat) (beta : Nat) : Bool := Id.run do
  let n := imgs.size
  let base : Array Nat := (Array.range n).map fun c => (List.range c).foldl (fun s e => s + ell[e]!) 0
  let N := ell.foldl (· + ·) 0
  let ref : Array (Array Nat) := imgs.map fun w =>
    w.foldl (fun acc e => acc ++ (Array.range ell[e]!).map (base[e]! + ·)) #[]
  for c in [0:n] do
    if ref[c]!.size != beta * ell[c]! then return false
  -- unit u = base[c] + o ; column j sends u to ref[c][o*beta + j]
  let mut owner : Array (Nat × Nat) := Array.replicate N (0, 0)
  for c in [0:n] do
    for o in [0:ell[c]!] do owner := owner.set! (base[c]! + o) (c, o)
  let col (j u : Nat) : Nat := let (c, o) := owner[u]!; ref[c]![o * beta + j]!
  let mut alive : Array Bool := Array.replicate (N * N) false
  for u in [0:N] do
    for v in [u+1:N] do alive := alive.set! (u * N + v) true
  let mut ch := true
  while ch do
    ch := false
    for u in [0:N] do
      for v in [u+1:N] do
        if alive[u * N + v]! then
          let mut kill := false
          for j in [0:beta] do
            if !kill then
              let x := col j u
              let y := col j v
              if x == y then kill := true
              else
                let lo := min x y
                let hi := max x y
                if !alive[lo * N + hi]! then kill := true
          if kill then
            alive := alive.set! (u * N + v) false
            ch := true
  return alive.any id

def permsAux : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, l => if l.isEmpty then [[]] else l.flatMap fun x => (permsAux k (l.erase x)).map (x :: ·)

def permsOf (l : List Nat) : List (List Nat) := permsAux l.length l

def rowStr (imgs : Array (Array Nat)) : String :=
  "|".intercalate (imgs.toList.map fun w => ",".intercalate (w.toList.map toString))

def relabel (imgs : Array (Array Nat)) (p : Array Nat) : Array (Array Nat) := Id.run do
  -- letter a becomes p[a]: new image of p[a] = p applied to old image of a
  let mut out : Array (Array Nat) := Array.replicate imgs.size #[]
  for a in [0:imgs.size] do
    out := out.set! p[a]! (imgs[a]!.map (p[·]!))
  return out

def primitiveImgs (imgs : Array (Array Nat)) : Bool :=
  primitive (incMat imgs.size (imgs.toList.map Array.toList))

-- usage: --build N L [base=FILE] : all NC substitutions on N letters (images of length 1..L) produced by the three
-- generative constructions — LIFT (split a letter of an NC substitution on N−1 letters from FILE), SYMMETRY (a
-- fixed-point-free permutation τ with σ∘τ = τ∘σ), TEMPLATE (integer Perron root, integer lengths, unit refinement
-- with an invariant unit-pair set). Prints "row<TAB>source" (labelled, primitive, images ≤ L).
def buildMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 3
  let maxL := (args[1]?.bind String.toNat?).getD 3
  let out ← IO.getStdout
  let baseFile : Option String := (args.find? (·.startsWith "base=")).map fun a => (a.drop 5).toString
  let perms : Array (Array Nat) := ((permsOf (List.range nN)).map List.toArray).toArray
  -- noperm: lifts without relabelling (compare up to relabelling downstream); shard=i/m splits lifts and templates
  let noperm := args.contains "noperm"
  let (shI, shM) : Nat × Nat := match args.find? (·.startsWith "shard=") with
    | some a => match ((a.drop 6).toString.splitOn "/").map String.toNat! with
      | [i, m] => (i, m)
      | _ => (0, 1)
    | none => (0, 1)
  let onlyT := args.contains "templateOnly"
  let noT := args.contains "noTemplate"
  let emit (imgs : Array (Array Nat)) (src : String) : IO Unit := do
    if imgs.all (fun w => w.size ≥ 1 && w.size ≤ maxL) && primitiveImgs imgs then
      out.putStrLn s!"{rowStr imgs}\t{src}"
  -- LIFT
  match baseFile with
  | some f =>
    let txt ← IO.FS.readFile f
    for (ln, li) in (txt.splitOn "\n").zipIdx do
      let ln := ln.trimAscii.toString
      if ln != "" && li % shM == shI && !onlyT then
        let base : Array (Array Nat) := ((ln.splitOn "|").map fun w => ((w.splitOn ",").map String.toNat!).toArray).toArray
        let m := base.size
        if m + 1 == nN then
          for c in [0:m] do
            -- images over letters 0..m (letter m = the new copy of c, π m = c)
            let srcImg : Array (Array Nat) := (Array.range nN).map fun a => if a < m then base[a]! else base[c]!
            -- every occurrence of c in every image chooses c or m
            let occ : Array Nat := srcImg.map fun w => (w.filter (· == c)).size
            let tot := occ.foldl (· + ·) 0
            if tot ≤ 16 then
              for mask in [0:2 ^ tot] do
                let mut bit := 0
                let mut imgs : Array (Array Nat) := #[]
                for a in [0:nN] do
                  let mut w : Array Nat := #[]
                  for e in srcImg[a]! do
                    if e == c then
                      w := w.push (if (mask >>> bit) % 2 == 1 then m else c)
                      bit := bit + 1
                    else w := w.push e
                  imgs := imgs.push w
                if noperm then emit imgs "lift" else
                  for p in perms do emit (relabel imgs p) "lift"
  | none => pure ()
  -- SYMMETRY: derangements τ; one free image per τ-orbit, propagated, consistency τ^k(w) = w
  let words : Array (Array Nat) := Id.run do
    let mut ws : Array (Array Nat) := #[]
    for l in [1:maxL+1] do
      for code in [0:nN ^ l] do
        ws := ws.push ((Array.range l).map fun i => (code / nN ^ i) % nN)
    return ws
  -- noSym: skip SYMMETRY; symShard=i/m: SYMMETRY only, over the permutations of index ≡ i (mod m)
  let noSym := args.contains "noSym"
  let symSh : Option (Nat × Nat) := (args.find? (·.startsWith "symShard=")).bind fun a =>
    match ((a.drop 9).toString.splitOn "/").map String.toNat? with
    | [some i, some m] => some (i, m)
    | _ => none
  for (tau, ti) in perms.zipIdx do
    let symOK := match symSh with
      | some (i, m) => ti % m == i
      | none => shI == 0
    if symOK && !noSym && !onlyT && (List.range nN).all fun a => tau[a]! != a then
      -- orbits
      let mut seen : Array Bool := Array.replicate nN false
      let mut reps : Array (Nat × Nat) := #[]   -- (rep, orbit length)
      for a in [0:nN] do
        if !seen[a]! then
          let mut x := a
          let mut k := 0
          while !seen[x]! do
            seen := seen.set! x true
            x := tau[x]!
            k := k + 1
          reps := reps.push (a, k)
      -- choose a word per rep (all combinations)
      let nr := reps.size
      let mut idx : Array Nat := Array.replicate nr 0
      let mut done := false
      while !done do
        let mut imgs : Array (Array Nat) := Array.replicate nN #[]
        let mut ok := true
        for r in [0:nr] do
          let (a, k) := reps[r]!
          let w := words[idx[r]!]!
          let mut x := a
          let mut wx := w
          for _ in [0:k] do
            imgs := imgs.set! x wx
            x := tau[x]!
            wx := wx.map (tau[·]!)
          if wx != w then ok := false
        if ok then emit imgs "symmetry"
        let mut j := 0
        let mut carry := true
        while carry && j < nr do
          if idx[j]! + 1 < words.size then idx := idx.set! j (idx[j]! + 1); carry := false
          else idx := idx.set! j 0; j := j + 1
        if carry then done := true
  -- TEMPLATE: matrices with an integer Perron root; integer lengths; arrangements with a unit template
  let rec comps (k s : Nat) : List (List Nat) :=
    match k with
    | 0 => if s == 0 then [[]] else []
    | k + 1 => (List.range (s + 1)).flatMap fun x => (comps k (s - x)).map (x :: ·)
  let mut colsL : Array (Array Nat) := #[]
  for s0 in [1:maxL+1] do
    for c in comps nN s0 do colsL := colsL.push c.toArray
  let nc := colsL.size
  let mut cidx : Array Nat := Array.replicate nN 0
  let mut cdone := noT   -- noTemplate: skip the column-vector sweep entirely
  while !cdone do
    let cols : Array (Array Nat) := cidx.map fun i => colsL[i]!
    let M : Mat := (Array.range nN).map fun a => (Array.range nN).map fun b => (((cols[b]!)[a]! : Nat) : Rat)
    if !noT && cidx[0]! % shM == shI && primitive M then
      let cp := charpoly M
      let rts := floatRoots cp
      let rho := rts.foldl (fun mx z => max mx (cfAbs z)) 0
      let bN : Nat := (rho + 0.5).floor.toUInt64.toNat
      if bN ≥ 1 && (rho - bN.toFloat).abs < 1e-6 && peval cp (bN : Rat) == 0 then
        -- left eigenvector: (Mᵀ − β I) ℓ = 0
        let A : Array (Array Rat) := (Array.range nN).map fun i => (Array.range nN).map fun j =>
          M[j]![i]! - (if i == j then (bN : Rat) else 0)
        match nullVec1 A nN with
        | none => pure ()
        | some v =>
          let ints := primitiveInt v.toList
          let ints := if ints.all (· ≤ 0) then ints.map (- ·) else ints
          if ints.all (· > 0) then
            let ell : Array Nat := (ints.map Int.toNat).toArray
            let wordsPer : Array (List (List Nat)) := cols.map fun c => multisetPerms c.toList
            -- all arrangements
            let mut aidx : Array Nat := Array.replicate nN 0
            let mut adone := false
            while !adone do
              let imgs : Array (Array Nat) := (Array.range nN).map fun a => (wordsPer[a]!)[aidx[a]!]!.toArray
              if unitTemplateOK imgs ell bN then emit imgs "template"
              let mut j := 0
              let mut carry := true
              while carry && j < nN do
                if aidx[j]! + 1 < (wordsPer[j]!).length then aidx := aidx.set! j (aidx[j]! + 1); carry := false
                else aidx := aidx.set! j 0; j := j + 1
              if carry then adone := true
    let mut j := 0
    let mut carry := true
    while carry && j < nN do
      if cidx[j]! + 1 < nc then cidx := cidx.set! j (cidx[j]! + 1); carry := false
      else cidx := cidx.set! j 0; j := j + 1
    if carry then cdone := true

-- usage: --slots N L [shard=i/m] : the NC slots at alphabet size N, image length ≤ L, efficiently.
-- Matrices are enumerated with nondecreasing column sums only (every relabelling orbit meets this set); cheap
-- filters first — primitivity, then the Faddeev characteristic polynomial and its numerical roots — and the
-- predicted-INERT types are skipped (genuinely Pisot with a non-integer Perron root: irreducible Pisot and P·x^k,
-- deg P ≥ 2); the orbit-canonical check runs only on the survivors; then the trap-design construction.
-- Output: "NCROW<TAB>row" for every NC arrangement built, and per-level counters.
def slotsMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 6
  let maxL := (args[1]?.bind String.toNat?).getD 2
  let out ← IO.getStdout
  let (shI, shM) : Nat × Nat := match args.find? (·.startsWith "shard=") with
    | some a => match ((a.drop 6).toString.splitOn "/").map String.toNat! with
      | [i, m] => (i, m)
      | _ => (0, 1)
    | none => (0, 1)
  let rec comps (k s : Nat) : List (List Nat) :=
    match k with
    | 0 => if s == 0 then [[]] else []
    | k + 1 => (List.range (s + 1)).flatMap fun x => (comps k (s - x)).map (x :: ·)
  -- columns grouped by length
  let byLen : Array (Array (Array Nat)) := (Array.range (maxL + 1)).map fun s0 =>
    if s0 == 0 then #[] else ((comps nN s0).map List.toArray).toArray
  let dperms : Array (Array Nat) := ((designPermsAux nN (List.range nN)).map List.toArray).toArray
  let mut memo : Memo := {}
  let mut nMat := 0
  let mut nPrim := 0
  let mut nActive := 0
  let mut nCanon := 0
  let mut nNC := 0
  let mut counter := 0
  -- length patterns: nondecreasing sequences of lengths = counts per length summing to N
  for pat in comps maxL nN do
    -- pat[l-1] = number of columns of length l
    let lensSeq : Array Nat := Id.run do
      let mut v := #[]
      for l in [1:maxL+1] do
        for _ in [0:pat[l-1]!] do v := v.push l
      return v
    if lensSeq.size == nN then
      let sizes := lensSeq.map fun l => (byLen[l]!).size
      let mut idx : Array Nat := Array.replicate nN 0
      let mut done := sizes.any (· == 0)
      while !done do
        counter := counter + 1
        if counter % shM == shI then
          let cols : Array (Array Nat) := (Array.range nN).map fun b => (byLen[lensSeq[b]!]!)[idx[b]!]!
          nMat := nMat + 1
          let M : Mat := (Array.range nN).map fun r => (Array.range nN).map fun b => (((cols[b]!)[r]! : Nat) : Rat)
          if primitive M then
            nPrim := nPrim + 1
            let cp := charpoly M
            let rts := floatRoots cp
            let rho := rts.foldl (fun mx z => max mx (cfAbs z)) 0
            let big := (rts.filter fun z => cfAbs z ≥ 1.0 - 1e-9).size
            let bN : Nat := (rho + 0.5).floor.toUInt64.toNat
            let intBeta := bN ≥ 1 && (rho - bN.toFloat).abs < 1e-6 && peval cp (bN : Rat) == 0
            -- inert: genuinely Pisot (one root of modulus ≥ 1) with a non-integer Perron root
            let inert := big == 1 && !intBeta
            if !inert then
              nActive := nActive + 1
              if isCanonMatrix cols dperms then
                nCanon := nCanon + 1
                let rep : List (List Nat) := cols.toList.map fun c =>
                  (List.range nN).flatMap fun a => List.replicate (c[a]!) a
                let (pd, m1) := (mPerron rep).run memo
                memo := m1
                match pd with
                | none => pure ()
                | some (g, Lam, lo, hi) =>
                  let gr := floatRoots g
                  if (gr.filter (fun z => cfAbs z ≥ 1.0 - 1e-9)).size ≤ 1 then
                    let gkey := reprStr g.toList ++ "#" ++ ratS lo
                    let C : DesignCtx := ⟨nN, g, Lam, lo, hi, gkey, lensSeq⟩
                    let maxLen := lensSeq.foldl max 0
                    let mut slots : Array (Nat × Nat) := #[]
                    for p in [0:maxLen] do
                      for c in [0:nN] do
                        if p < lensSeq[c]! then slots := slots.push (c, p)
                    let ((sl, _), m2) := (designDFS C slots 0 (Array.replicate nN #[]) cols #[] 0).run memo
                    memo := m2
                    let revS (s : String) : String :=
                      "|".intercalate ((s.splitOn "|").map fun w => ",".intercalate (w.splitOn ",").reverse)
                    let mut set : Std.HashSet String := {}
                    for s in sl do
                      set := set.insert s
                      set := set.insert (revS s)
                    for r in set.toList do out.putStrLn s!"NCROW\t{r}"
                    nNC := nNC + set.size
                memo := {}
        -- odometer
        let mut j := 0
        let mut carry := true
        while carry && j < nN do
          if idx[j]! + 1 < sizes[j]! then idx := idx.set! j (idx[j]! + 1); carry := false
          else idx := idx.set! j 0; j := j + 1
        if carry then done := true
  out.putStrLn s!"SLOTS N {nN} L≤{maxL}: matrices {nMat} primitive {nPrim} active (non-inert) {nActive} canonical {nCanon} NCrows {nNC}"

-- usage: --pisotpolys N L : every monic integer polynomial of degree N with nonzero constant term that is Pisot
-- with Perron root in (1, L] (hence irreducible, irreducible_of_pisot). Coefficients enumerated inside the bounds
-- |e_k| ≤ C(N−1,k) + L·C(N−1,k−1) forced by β ≤ L and |other roots| < 1; e_1 ≥ 0 (trace of a nonnegative matrix).
-- Output: the key (low→high coefficients, as `charpoly` prints them) and the Perron root.
def binomPP (n k : Nat) : Nat := Id.run do
  if k > n then return 0
  let mut r := 1
  for i in [0:k] do r := r * (n - i) / (i + 1)
  return r

def pisotPolysMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 3
  let maxL := (args[1]?.bind String.toNat?).getD 2
  let out ← IO.getStdout
  let bound0 : Array Int := (Array.range (nN + 1)).map fun k =>
    if k == 0 then 1 else ((binomPP (nN - 1) k + maxL * binomPP (nN - 1) (k - 1) : Nat) : Int)
  -- |e_N| = |p(0)| < β ≤ L
  let bound : Array Int := bound0.set! nN (((maxL - 1 : Nat) : Int))
  let (shI, shM) : Nat × Nat := match args.find? (·.startsWith "shard=") with
    | some a => match ((a.drop 6).toString.splitOn "/").map String.toNat! with
      | [i, m] => (i, m)
      | _ => (0, 1)
    | none => (0, 1)
  -- e = (e_1, …, e_N); polynomial x^N − e_1 x^{N−1} + e_2 x^{N−2} − … ; coefficient of x^{N−k} is (−1)^k e_k
  let mut e : Array Int := (Array.range (nN + 1)).map fun k => if k == 0 then 1 else -bound[k]!
  e := e.set! 1 0
  let mut done := false
  let mut count := 0
  while !done do
    -- exact necessary conditions (integers only): |p(0)| < β ≤ L forces |e_N| < L; p(1) < 0; (−1)^N p(−1) > 0;
    -- p(L) ≥ 0 (β ≤ L)
    let pv (x : Int) : Int := (List.range (nN + 1)).foldl (fun acc i =>
      let k := nN - i
      let sgn : Int := if k % 2 == 0 then 1 else -1
      acc + sgn * e[k]! * x ^ i) 0
    let pre := (if nN ≥ 2 then ((e[2]! + bound[2]!).toNat % shM == shI) else shI == 0) && e[nN]! != 0 && e[nN]!.natAbs < maxL && pv 1 < 0 &&
      (if nN % 2 == 0 then pv (-1) > 0 else pv (-1) < 0) && pv (maxL : Int) ≥ 0
    if pre then
      let p : Poly := (Array.range (nN + 1)).map fun i =>
        -- coefficient of x^i, i = N − k
        let k := nN - i
        let sgn : Int := if k % 2 == 0 then 1 else -1
        ((sgn * e[k]! : Int) : Rat)
      let rts := floatRoots p
      let big := rts.filter fun z => cfAbs z ≥ 1.0 - 1e-9
      if big.size == 1 then
        let z := big[0]!
        if z.im.abs < 1e-9 && z.re > 1.0 + 1e-9 && z.re ≤ maxL.toFloat + 1e-9 then
          count := count + 1
          out.putStrLn s!"{reprStr (p.toList.map ratS)}\t{z.re}"
    -- odometer over e_1..e_N within [−b, b] (e_1 in [1, b])
    let mut k := 1
    let mut carry := true
    while carry && k ≤ nN do
      if e[k]! < bound[k]! then e := e.set! k (e[k]! + 1); carry := false
      else
        e := e.set! k (if k == 1 then 0 else -bound[k]!)
        k := k + 1
    if carry then done := true
  out.putStrLn s!"# {count} Pisot polynomials, degree {nN}, Perron root ≤ {maxL}"

-- usage: --polymats N L targets=FILE [shard=i/m] : for the target polynomials (keys from --pisotpolys), the primitive
-- matrices with column sums ≤ L having that characteristic polynomial (one per relabelling orbit), then the NC
-- check on exactly those matrices, with the Perron factor = the target polynomial (no factoring) and lengths by a
-- linear solve. Output per polynomial: orbit matrices, arrangements, NC arrangements.
/-- Characteristic polynomial of an integer matrix, exact in `Int` (Faddeev–LeVerrier: every division by `k` is
exact), low → high coefficients, monic. -/
def charpolyInt (A : Array (Array Int)) : Array Int := Id.run do
  let n := A.size
  let mut c : Array Int := Array.replicate (n + 1) 0
  c := c.set! n 1
  let mut Mk : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j => if i == j then 1 else 0
  for k in [1:n+1] do
    let AM : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j =>
      (List.range n).foldl (fun acc l => acc + A[i]![l]! * Mk[l]![j]!) 0
    let tr := (List.range n).foldl (fun acc i => acc + AM[i]![i]!) 0
    let ck := -(tr / (k : Int))
    c := c.set! (n - k) ck
    Mk := (Array.range n).map fun i => (Array.range n).map fun j => AM[i]![j]! + (if i == j then ck else 0)
  return c

def polyMatsMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 3
  let maxL := (args[1]?.bind String.toNat?).getD 2
  let out ← IO.getStdout
  let (shI, shM) : Nat × Nat := match args.find? (·.startsWith "shard=") with
    | some a => match ((a.drop 6).toString.splitOn "/").map String.toNat! with
      | [i, m] => (i, m)
      | _ => (0, 1)
    | none => (0, 1)
  let tf := ((args.find? (·.startsWith "targets=")).map fun a => (a.drop 8).toString).getD ""
  let txt ← IO.FS.readFile tf
  let mut targets : Std.HashSet String := {}
  -- (e_1, e_2) of each target, for an integer prefilter: e_1 = trace, e_2 = Σ principal 2-minors
  let mut e12 : Std.HashSet (Int × Int) := {}
  for ln in txt.splitOn "\n" do
    if !ln.startsWith "#" && ln != "" then
      match ln.splitOn "\t" with
      | k :: _ =>
        targets := targets.insert k
        let cs := ((k.drop 1).dropRight 1).toString.splitOn ", "
        let cs := cs.map fun c => (((c.replace "\"" "").toInt?).getD 0)
        if cs.length == nN + 1 then
          e12 := e12.insert (-(cs[nN - 1]!), cs[nN - 2]!)
      | _ => pure ()
  let rec comps (k s : Nat) : List (List Nat) :=
    match k with
    | 0 => if s == 0 then [[]] else []
    | k + 1 => (List.range (s + 1)).flatMap fun x => (comps k (s - x)).map (x :: ·)
  let byLen : Array (Array (Array Nat)) := (Array.range (maxL + 1)).map fun s0 =>
    if s0 == 0 then #[] else ((comps nN s0).map List.toArray).toArray
  let dperms : Array (Array Nat) := ((designPermsAux nN (List.range nN)).map List.toArray).toArray
  let mut per : Std.HashMap String (Nat × Nat × Nat) := {}
  let mut counter := 0
  let mut nPass := 0
  let mut nKey := 0
  let mut memo : Memo := {}
  for pat in comps maxL nN do
    let lensSeq : Array Nat := Id.run do
      let mut v := #[]
      for l in [1:maxL+1] do
        for _ in [0:pat[l-1]!] do v := v.push l
      return v
    if lensSeq.size == nN then
      let sizes := lensSeq.map fun l => (byLen[l]!).size
      let mut idx : Array Nat := Array.replicate nN 0
      let mut done := sizes.any (· == 0)
      while !done do
        counter := counter + 1
        if counter % shM == shI then
          -- integer prefilter straight from the column table (no allocation)
          let colAt (b : Nat) : Array Nat := (byLen[lensSeq[b]!]!)[idx[b]!]!
          let tr : Int := (List.range nN).foldl (fun acc i => acc + (((colAt i)[i]! : Nat) : Int)) 0
          let e2 : Int := (List.range nN).foldl (fun acc i => (List.range nN).foldl (fun acc2 j =>
            if i < j then acc2 + (((colAt i)[i]! * (colAt j)[j]! : Nat) : Int) - (((colAt j)[i]! * (colAt i)[j]! : Nat) : Int)
            else acc2) acc) 0
          let pass := e12.contains (tr, e2)
          let cols : Array (Array Nat) := if pass then (Array.range nN).map colAt else #[]
          let M : Mat := if pass then (Array.range nN).map fun r => (Array.range nN).map fun b => (((cols[b]!)[r]! : Nat) : Rat) else #[]
          let Mi : Array (Array Int) := if pass then (Array.range nN).map fun r => (Array.range nN).map fun b => (((cols[b]!)[r]! : Nat) : Int) else #[]
          let key := if pass then reprStr ((charpolyInt Mi).toList.map toString) else ""
          if pass then nPass := nPass + 1
          if pass && targets.contains key then nKey := nKey + 1
          if pass && targets.contains key && primitive M && isCanonMatrix cols dperms then
            let cp := charpoly M
            let arr := cols.foldl (fun acc c => acc * multinom c) 1
            let g : Poly := cp.map (· / cp.back!)
            let rep : List (List Nat) := cols.toList.map fun c =>
              (List.range nN).flatMap fun a => List.replicate (c[a]!) a
            let mut nc := 0
            match lambdaVec g rep with
            | none => pure ()
            | some Lam =>
              let h := radiusHi g
              let lo0 := h - (1 : Rat) / 1000000
              let hi0 := h + (1 : Rat) / 1000000
              let (lo, hi) := refineBracket g lo0 hi0
              let gkey := reprStr g.toList ++ "#" ++ ratS lo
              let C : DesignCtx := ⟨nN, g, Lam, lo, hi, gkey, lensSeq⟩
              let maxLen := lensSeq.foldl max 0
              let mut slots : Array (Nat × Nat) := #[]
              for p in [0:maxLen] do
                for c in [0:nN] do
                  if p < lensSeq[c]! then slots := slots.push (c, p)
              let ((sl, _), m2) := (designDFS C slots 0 (Array.replicate nN #[]) cols #[] 0).run memo
              memo := {}
              let _ := m2
              let revS (s : String) : String :=
                "|".intercalate ((s.splitOn "|").map fun w => ",".intercalate (w.splitOn ",").reverse)
              let mut set : Std.HashSet String := {}
              for s in sl do
                set := set.insert s
                set := set.insert (revS s)
              for r in set.toList do out.putStrLn s!"NCROW\t{key}\t{r}"
              nc := set.size
            let (a0, b0, c0) := per.getD key (0, 0, 0)
            per := per.insert key (a0 + 1, b0 + arr, c0 + nc)
        let mut j := 0
        let mut carry := true
        while carry && j < nN do
          if idx[j]! + 1 < sizes[j]! then idx := idx.set! j (idx[j]! + 1); carry := false
          else idx := idx.set! j 0; j := j + 1
        if carry then done := true
  out.putStrLn s!"COUNTERS tuples {counter} passE1E2 {nPass} keyMatch {nKey}"
  for (k, (a0, b0, c0)) in per.toList do
    out.putStrLn s!"POLY\t{k}\torbitMatrices {a0}\tarrangements {b0}\tNC {c0}"

-- usage: --polybuild N L targets=FILE : build, for each target polynomial, the primitive matrices with column sums ≤ L
-- having it as characteristic polynomial — no characteristic polynomial is computed and nothing is factored.
-- The target fixes the power sums p_k = tr(M^k) (Newton). Columns are chosen in nondecreasing-length order; with
-- the unassigned columns zero, tr(P^k) counts closed walks of the partial matrix and only grows as entries are
-- added, so a branch is cut when tr(P^k) > p_k for some k. A complete matrix with tr(M^k) = p_k (k = 1..N) has the
-- target as characteristic polynomial; it is kept if primitive and orbit-canonical, and then checked for NC.
def powerSumsInt (c : Array Int) : Array Int := Id.run do
  -- c low → high, monic of degree n; returns p[0..n] with p[k] = Σ roots^k
  let n := c.size - 1
  let a (i : Nat) : Int := c[i]!
  let mut p : Array Int := Array.replicate (n + 1) 0
  p := p.set! 0 (n : Int)
  for k in [1:n+1] do
    let mut s : Int := -((k : Int) * a (n - k))
    for i in [1:k] do s := s - a (n - i) * p[k - i]!
    p := p.set! k s
  return p

/-- tr(P^k) ≤ pk[k] for k = 1..n (all) — array loops, stops at the first overshoot. `exact` asks for equality. -/
def powsWithin (A : Array (Array Int)) (pk : Array Int) (exact : Bool) : Bool := Id.run do
  let n := A.size
  let mut P := A
  for k in [1:n+1] do
    let mut tr : Int := 0
    for i in [0:n] do tr := tr + P[i]![i]!
    if tr > pk[k]! then return false
    if exact && tr != pk[k]! then return false
    if k < n then
      let mut Q : Array (Array Int) := Array.replicate n (Array.replicate n 0)
      for i in [0:n] do
        let Pi := P[i]!
        let mut row : Array Int := Array.replicate n 0
        for l in [0:n] do
          let x := Pi[l]!
          if x != 0 then
            let Al := A[l]!
            for j in [0:n] do
              row := row.set! j (row[j]! + x * Al[j]!)
        Q := Q.set! i row
      P := Q
  return true

def tracePowsInt (A : Array (Array Int)) (kmax : Nat) : Array Int := Id.run do
  let n := A.size
  let mut P := A
  let mut out : Array Int := #[0]
  for k in [1:kmax+1] do
    out := out.push ((List.range n).foldl (fun acc i => acc + P[i]![i]!) 0)
    if k < kmax then
      P := (Array.range n).map fun i => (Array.range n).map fun j =>
        (List.range n).foldl (fun acc l => acc + P[i]![l]! * A[l]![j]!) 0
  return out

partial def polyBuildDFS (nN : Nat) (cands : Array (Array Nat)) (pk : Array Int) (b : Nat) (minLen : Nat)
    (cols : Array (Array Nat)) (acc : Array (Array (Array Nat))) : Array (Array (Array Nat)) := Id.run do
  if b == nN then
    let A : Array (Array Int) := (Array.range nN).map fun r => (Array.range nN).map fun c => (((cols[c]!)[r]! : Nat) : Int)
    let tp := tracePowsInt A nN
    if (List.range nN).all fun k => tp[k+1]! == pk[k+1]! then return acc.push cols else return acc
  let mut acc := acc
  for col in cands do
    let len := col.foldl (· + ·) 0
    if len ≥ minLen then
      let cols' := cols.push col
      -- partial matrix: assigned columns 0..b, the rest zero
      let A : Array (Array Int) := (Array.range nN).map fun r => (Array.range nN).map fun c =>
        if c ≤ b then (((cols'[c]!)[r]! : Nat) : Int) else 0
      let tp := tracePowsInt A nN
      if (List.range nN).all fun k => tp[k+1]! ≤ pk[k+1]! then
        acc := polyBuildDFS nN cands pk (b + 1) len cols' acc
  return acc

/-- All multisets of size `m` over the list `rows`, as count vectors of length `n`. -/
partial def multisetsOver (n : Nat) (rows : List Nat) (m : Nat) : List (Array Nat) :=
  match rows with
  | [] => if m == 0 then [Array.replicate n 0] else []
  | r :: rest => (List.range (m + 1)).flatMap fun c =>
      (multisetsOver n rest (m - c)).map fun v => v.set! r (v[r]! + c)

/-- Faster DFS: column b has fixed length and diagonal; only its off-diagonal part is chosen. -/
partial def polyBuild2DFS (nN : Nat) (opts : Array (Array (Array Nat))) (pk : Array Int) (b : Nat)
    (cols : Array (Array Nat)) (acc : Array (Array (Array Nat))) : Array (Array (Array Nat)) := Id.run do
  if b == nN then
    let A : Array (Array Int) := (Array.range nN).map fun r => (Array.range nN).map fun c => (((cols[c]!)[r]! : Nat) : Int)
    if powsWithin A pk true then return acc.push cols else return acc
  let mut acc := acc
  for col in opts[b]! do
    let cols' := cols.push col
    let A : Array (Array Int) := (Array.range nN).map fun r => (Array.range nN).map fun c =>
      if c ≤ b then (((cols'[c]!)[r]! : Nat) : Int) else 0
    if powsWithin A pk false then
      acc := polyBuild2DFS nN opts pk (b + 1) cols' acc
  return acc

/-- Sequences of (length, diagonal) pairs, lexicographically nondecreasing, d ≤ len ≤ L, Σ d = e1. -/
partial def ldPatterns (nN maxL : Nat) (e1 : Nat) (k : Nat) (last : Nat × Nat) (acc : List (Nat × Nat)) :
    List (List (Nat × Nat)) :=
  if k == nN then (if (acc.foldl (fun s (_, d) => s + d) 0) == e1 then [acc.reverse] else [])
  else
    let used := acc.foldl (fun s (_, d) => s + d) 0
    (List.range (maxL + 1)).flatMap fun len => if len == 0 then [] else
      (List.range (len + 1)).flatMap fun d =>
        if (len < last.1 || (len == last.1 && d < last.2)) || used + d > e1 then [] else ldPatterns nN maxL e1 (k + 1) (len, d) ((len, d) :: acc)

/-- Canonical among relabellings that keep the (column sum, diagonal) pairs lexicographically sorted (the
generation rule of polyBuild2DFS): exactly one representative per orbit satisfies it. -/
def isCanonLD (cols : Array (Array Nat)) (perms : Array (Array Nat)) : Bool := Id.run do
  let n := cols.size
  let key (M : Array (Array Nat)) (i : Nat) : Nat × Nat := ((M[i]!).foldl (· + ·) 0, (M[i]!)[i]!)
  let sorted (M : Array (Array Nat)) : Bool := (List.range (n - 1)).all fun i =>
    let (l1, d1) := key M i
    let (l2, d2) := key M (i + 1)
    l1 < l2 || (l1 == l2 && d1 ≤ d2)
  if !sorted cols then return false
  let flat (M : Array (Array Nat)) : List Nat := (M.toList.map Array.toList).flatten
  let f0 := flat cols
  for p in perms do
    let mut M' : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
    for b in [0:n] do
      for a in [0:n] do
        M' := M'.set! p[b]! (M'[p[b]!]!.set! p[a]! ((cols[b]!)[a]!))
    if sorted M' && decide (flat M' < f0) then return false
  return true

/-- Same test as isCanonLD, but over the only relabellings that can keep the sorted (column sum, diagonal) pairs
sorted: the permutations inside each block of equal pairs (product of block factorials, not n!). -/
def isCanonLDfast (cols : Array (Array Nat)) : Bool := Id.run do
  let n := cols.size
  let key (i : Nat) : Nat × Nat := ((cols[i]!).foldl (· + ·) 0, (cols[i]!)[i]!)
  for i in [0:n-1] do
    let (l1, d1) := key i
    let (l2, d2) := key (i + 1)
    if !(l1 < l2 || (l1 == l2 && d1 ≤ d2)) then return false
  -- blocks of equal keys
  let mut blocks : Array (Array Nat) := #[]
  let mut cur : Array Nat := #[0]
  for i in [1:n] do
    if key i == key (i - 1) then cur := cur.push i
    else
      blocks := blocks.push cur
      cur := #[i]
  blocks := blocks.push cur
  -- all permutations that permute inside blocks
  let mut perms : Array (Array Nat) := #[(Array.range n)]
  for blk in blocks do
    if blk.size > 1 then
      let bperms := designPermsAux blk.size (List.range blk.size)
      let mut next : Array (Array Nat) := #[]
      for p in perms do
        for bp in bperms do
          let mut q := p
          for t in [0:blk.size] do
            q := q.set! blk[t]! blk[bp[t]!]!
          next := next.push q
      perms := next
  let flat (M : Array (Array Nat)) : List Nat := (M.toList.map Array.toList).flatten
  let f0 := flat cols
  for p in perms do
    let mut M' : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
    for b in [0:n] do
      for a in [0:n] do
        M' := M'.set! p[b]! (M'[p[b]!]!.set! p[a]! ((cols[b]!)[a]!))
    if decide (flat M' < f0) then return false
  return true

/-- Necklace (Dold) test on a monic integer polynomial (coefficients low → high): the power sums p_k of a non-negative
integer matrix count closed walks, so N_k = Σ_{d ∣ k} μ(k/d) p_d (closed walks of exact period k) is ≥ 0 and ≡ 0 mod k;
also p_k ≤ n·L^k. A failing polynomial is the characteristic polynomial of no matrix in the search. -/
def necklaceOK (cI : Array Int) (K L : Nat) : Bool := Id.run do
  let n := cI.size - 1
  let mu (m : Nat) : Int := Id.run do
    let mut m := m
    let mut r : Int := 1
    let mut q := 2
    while q * q ≤ m do
      if m % q == 0 then
        m := m / q
        if m % q == 0 then return 0
        r := -r
      q := q + 1
    if m > 1 then r := -r
    return r
  let mut p : Array Int := Array.replicate (K + 1) 0
  for k in [1:K+1] do
    let mut s : Int := if k ≤ n then (k : Int) * cI[n - k]! else 0
    for i in [1:k] do
      if i ≤ n then s := s + cI[n - i]! * p[k - i]!
    p := p.set! k (-s)
  for k in [1:K+1] do
    if p[k]! > (n : Int) * (L : Int) ^ k then return false
    let mut N : Int := 0
    for d in [1:k+1] do
      if k % d == 0 then N := N + mu (k / d) * p[d]!
    if N < 0 || N % (k : Int) != 0 then return false
  return true

/-- Primitivity of the column-encoded matrix (cols[c][r] = occurrences of r in the image of c), bitmask reachability. -/
def primitiveCols (n : Nat) (cols : Array (Array Nat)) : Bool := Id.run do
  let full : Nat := 2 ^ n - 1
  let step : Array Nat := (Array.range n).map fun c => Id.run do
    let mut m := 0
    for r in [0:n] do
      if (cols[c]!)[r]! > 0 then m := m ||| (1 <<< r)
    return m
  let mut R : Array Nat := step
  for _ in [0:(n - 1) * (n - 1) + 2] do
    if R.all (· == full) then return true
    R := R.map fun m => Id.run do
      let mut acc := 0
      for a in [0:n] do
        if (m >>> a) % 2 == 1 then acc := acc ||| step[a]!
      return acc
  return R.all (· == full)

def polyBuildMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 3
  let maxL := (args[1]?.bind String.toNat?).getD 2
  let out ← IO.getStdout
  let tf := ((args.find? (·.startsWith "targets=")).map fun a => (a.drop 8).toString).getD ""
  let txt ← IO.FS.readFile tf
  let rec comps (k s : Nat) : List (List Nat) :=
    match k with
    | 0 => if s == 0 then [[]] else []
    | k + 1 => (List.range (s + 1)).flatMap fun x => (comps k (s - x)).map (x :: ·)
  let mut cands : Array (Array Nat) := #[]
  for s0 in [1:maxL+1] do
    for c in comps nN s0 do cands := cands.push c.toArray
  let dperms : Array (Array Nat) := ((designPermsAux nN (List.range nN)).map List.toArray).toArray
  let mut memo : Memo := {}
  let noNC := args.contains "noNC"
  let mut totM := 0
  let mut totNC := 0
  for ln in txt.splitOn "\n" do
    if !ln.startsWith "#" && ln != "" then
      let fields := ln.splitOn "\t"
      -- optional second field: the Perron factor of a reducible cell (used for the NC check, no factoring)
      let perronI : Option (Array Int) := match fields with
        | _ :: pk :: _ =>
          if pk.startsWith "[" then
            some ((((pk.drop 1).dropRight 1).toString.splitOn ", ").map fun c => (((c.replace "\"" "").toInt?).getD 0)).toArray
          else none
        | _ => none
      memo := {}
      match fields with
      | key :: _ =>
        let cs := ((key.drop 1).dropRight 1).toString.splitOn ", "
        let cI : Array Int := (cs.map fun c => (((c.replace "\"" "").toInt?).getD 0)).toArray
        if cI.size == nN + 1 then
          let pk := powerSumsInt cI
          let e1 : Nat := (-(cI[nN - 1]!)).toNat
          let mut mats : Array (Array (Array Nat)) := #[]
          let neck := necklaceOK cI 24 maxL
          for pat in (if neck then ldPatterns nN maxL e1 0 (0, 0) [] else []) do
            let opts : Array (Array (Array Nat)) := (Array.range nN).map fun b =>
              let (len, d) := pat[b]!
              let others := (List.range nN).filter (· != b)
              ((multisetsOver nN others (len - d)).map fun v => v.set! b d).toArray
            mats := polyBuild2DFS nN opts pk 0 #[] mats
          let mut nm := 0
          let mut narr := 0
          let mut bracket : Option (Rat × Rat) := none
          let mut nnc := 0
          for cols in mats do
            -- cheap integer tests first: canonical form, then bitmask primitivity
            if isCanonLDfast cols && primitiveCols nN cols then
              nm := nm + 1
              narr := narr + cols.foldl (fun a c => a * multinom c) 1
              out.putStrLn s!"MAT\t{key}\t{reprStr (cols.toList.map Array.toList)}"
              let g : Poly := (perronI.getD cI).map fun x => ((x : Int) : Rat)
              let rep : List (List Nat) := cols.toList.map fun c =>
                (List.range nN).flatMap fun a => List.replicate (c[a]!) a
              let lensSeq := cols.map fun c => c.foldl (· + ·) 0
              match (if noNC then none else lambdaVec g rep) with
              | none => pure ()
              | some Lam =>
                -- Perron bracket depends only on the cell's Perron factor: computed once per cell
                let (lo, hi) ← match bracket with
                  | some b => pure b
                  | none =>
                    let h := radiusHi g
                    let b := refineBracket g (h - (1 : Rat) / 1000000) (h + (1 : Rat) / 1000000)
                    bracket := some b
                    pure b
                let C : DesignCtx := ⟨nN, g, Lam, lo, hi, reprStr g.toList ++ "#" ++ ratS lo, lensSeq⟩
                let maxLen := lensSeq.foldl max 0
                let mut slots : Array (Nat × Nat) := #[]
                for p in [0:maxLen] do
                  for c in [0:nN] do
                    if p < lensSeq[c]! then slots := slots.push (c, p)
                let ((sl, _), m2) := (designDFS C slots 0 (Array.replicate nN #[]) cols #[] 0).run memo
                -- keep exact-sign results across the matrices of this cell (same Perron factor)
                memo := m2
                let revS (s : String) : String :=
                  "|".intercalate ((s.splitOn "|").map fun w => ",".intercalate (w.splitOn ",").reverse)
                let mut set : Std.HashSet String := {}
                for s in sl do
                  set := set.insert s
                  set := set.insert (revS s)
                for r in set.toList do out.putStrLn s!"NCROW\t{key}\t{r}"
                nnc := nnc + set.size
          totM := totM + nm
          totNC := totNC + nnc
          out.putStrLn s!"POLY\t{key}\tbuiltMatrices {mats.size}\torbitMatrices {nm}\tarrangements {narr}\tNC {nnc}{if neck then "" else "\tnecklace-empty"}"
          out.flush
      | _ => pure ()
  out.putStrLn s!"TOTAL orbitMatrices {totM} NC {totNC}"

-- usage: --cl2 N : constant-length-2 substitutions σ(a) = (c₁ a, c₂ a) on N letters (the β = 2 cell at image length ≤ 2).
-- NC ⇔ the pair automaton (c₁, c₂) is not synchronizing: some letter pair never reaches the diagonal under the pair maps.
-- Labelled count over conjugacy-class representatives of c₁ (weighted by class size) × all c₂; relabelling classes by
-- Burnside (identity term = labelled count; other permutations: pairs of maps commuting with them).
def clNC (n : Nat) (c1 c2 : Array Nat) : Bool := Id.run do
  -- dead[u*n+v]: pair {u,v} reaches the diagonal; iterate to a fixed point
  let mut dead : Array Bool := Array.replicate (n * n) false
  let mut ch := true
  while ch do
    ch := false
    for u in [0:n] do
      for v in [u+1:n] do
        if !dead[u * n + v]! then
          let mut kill := false
          for c in [c1, c2] do
            let x := c[u]!
            let y := c[v]!
            if x == y then kill := true
            else if dead[(min x y) * n + (max x y)]! then kill := true
          if kill then
            dead := dead.set! (u * n + v) true
            ch := true
  let mut any := false
  for u in [0:n] do
    for v in [u+1:n] do
      if !dead[u * n + v]! then any := true
  return any

def clPrimitive (n : Nat) (c1 c2 : Array Nat) : Bool := Id.run do
  -- boolean reachability with bitmasks: step b → {c1 b, c2 b}; primitive ⇔ all-pairs reachable in exactly k steps
  let full : Nat := 2 ^ n - 1
  let step : Array Nat := (Array.range n).map fun b => (1 <<< c1[b]!) ||| (1 <<< c2[b]!)
  let mut R : Array Nat := step
  for _ in [0:(n - 1) * (n - 1) + 2] do
    if R.all (· == full) then return true
    R := R.map fun m => Id.run do
      let mut acc := 0
      for a in [0:n] do
        if (m >>> a) % 2 == 1 then acc := acc ||| step[a]!
      return acc
  return R.all (· == full)

def cl2Main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 3
  let out ← IO.getStdout
  let nm := n ^ n
  let mapOf (code : Nat) : Array Nat := (Array.range n).map fun a => (code / n ^ a) % n
  let codeOf (m : Array Nat) : Nat := (List.range n).foldl (fun acc a => acc + m[a]! * n ^ a) 0
  let maps : Array (Array Nat) := (Array.range nm).map mapOf
  let perms : Array (Array Nat) := ((designPermsAux n (List.range n)).map List.toArray).toArray
  let inv (p : Array Nat) : Array Nat := Id.run do
    let mut q := Array.replicate n 0
    for a in [0:n] do q := q.set! p[a]! a
    return q
  -- conjugate g c g⁻¹ : a ↦ g (c (g⁻¹ a))
  let conj (g gi c : Array Nat) : Array Nat := (Array.range n).map fun a => g[c[gi[a]!]!]!
  -- conjugacy classes of maps: canonical = least code over conjugates
  let mut rep : Array Nat := Array.replicate nm 0
  let mut seen : Array Bool := Array.replicate nm false
  let mut reps : Array (Nat × Nat) := #[]   -- (code, class size)
  for code in [0:nm] do
    if !seen[code]! then
      let mut cls : Array Nat := #[]
      for g in perms do
        let k := codeOf (conj g (inv g) maps[code]!)
        if !seen[k]! then
          seen := seen.set! k true
          cls := cls.push k
      reps := reps.push (code, cls.size)
  -- labelled NC count (primitive)
  let mut labelled : Nat := 0
  let mut prim : Nat := 0
  for (code, sz) in reps do
    let c1 := maps[code]!
    let mut nnc := 0
    let mut np := 0
    for c2 in maps do
      if clNC n c1 c2 && clPrimitive n c1 c2 then nnc := nnc + 1
    labelled := labelled + sz * nnc
    prim := prim + sz * np
  -- Burnside: Σ over non-identity permutations of NC primitive pairs fixed by them
  let mut fixSum : Nat := 0
  let mut fixPrim : Nat := 0
  for g in perms do
    if (List.range n).any fun a => g[a]! != a then
      let gi := inv g
      let comm : Array (Array Nat) := maps.filter fun c => conj g gi c == c
      for c1 in comm do
        for c2 in comm do
          if clNC n c1 c2 && clPrimitive n c1 c2 then fixSum := fixSum + 1
  let classes := (labelled + fixSum) / perms.size
  let primClasses := (prim + fixPrim) / perms.size
  let _ := primClasses
  out.putStrLn s!"N {n} constant length 2: NC labelled {labelled} (classes {classes}); conjugacy classes of maps {reps.size}"

-- usage: --cl2list N : one row per relabelling class of constant-length-2 NC primitive substitutions (c₁ a, c₂ a):
-- c₁ runs over conjugacy-class representatives, c₂ is reduced to its least code under the centralizer of c₁.
def cl2ListMain (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 3
  -- shard=i/m: representatives sorted by centralizer size (most expensive first), dealt round-robin
  let (shI, shM) : Nat × Nat := match args.find? (·.startsWith "shard=") with
    | some a => match ((a.drop 6).toString.splitOn "/").map String.toNat? with
      | [some i, some m] => (i, m)
      | _ => (0, 1)
    | none => (0, 1)
  let countOnly := args.contains "countOnly"
  let out ← IO.getStdout
  let nm := n ^ n
  let mapOf (code : Nat) : Array Nat := (Array.range n).map fun a => (code / n ^ a) % n
  let codeOf (m : Array Nat) : Nat := (List.range n).foldl (fun acc a => acc + m[a]! * n ^ a) 0
  let maps : Array (Array Nat) := (Array.range nm).map mapOf
  let perms : Array (Array Nat) := ((designPermsAux n (List.range n)).map List.toArray).toArray
  let inv (p : Array Nat) : Array Nat := Id.run do
    let mut q := Array.replicate n 0
    for a in [0:n] do q := q.set! p[a]! a
    return q
  let conj (g gi c : Array Nat) : Array Nat := (Array.range n).map fun a => g[c[gi[a]!]!]!
  -- conjugacy representatives with their centralizers
  let mut seen : Array Bool := Array.replicate nm false
  let mut reps : Array (Nat × Array (Array Nat × Array Nat)) := #[]
  for code in [0:nm] do
    if !seen[code]! then
      let c1 := maps[code]!
      let mut cent : Array (Array Nat × Array Nat) := #[]
      for g in perms do
        let gi := inv g
        let k := codeOf (conj g gi c1)
        if !seen[k]! then seen := seen.set! k true
        if k == code then cent := cent.push (g, gi)
      reps := reps.push (code, cent)
  let sorted := reps.qsort fun x y => x.2.size > y.2.size
  let mut count := 0
  for (code, cent) in sorted, ri in [0:sorted.size] do
    if ri % shM == shI then
      let c1 := maps[code]!
      -- the identity is always in the centralizer; skip it in the least-code test
      let centNI := cent.filter fun (g, _) => (List.range n).any fun a => g[a]! != a
      for c2code in [0:nm] do
        let c2 := maps[c2code]!
        -- cheap tests first: NC, then primitivity, then the centralizer least-code test
        if clNC n c1 c2 && clPrimitive n c1 c2 &&
            centNI.all (fun (g, gi) => codeOf (conj g gi c2) ≥ c2code) then
          count := count + 1
          if !countOnly then
            out.putStrLn (String.intercalate "|" ((List.range n).map fun a => s!"{c1[a]!},{c2[a]!}"))
  IO.eprintln s!"N {n} cl2list shard {shI}/{shM} classes {count}"

-- usage: --canon FILE : canonical form of each row "img|img|…" (letters 0..9) up to letter relabelling, byte-identical to
-- the awk reference (least relabelled string over all permutations, bytewise order). Rows are encoded as byte arrays;
-- the comparison stops at the first differing byte.
def canonRowBytes (perms : Array (Array Nat)) (imgs : Array (Array Nat)) : String := Id.run do
  let n := imgs.size
  let mut best : Array UInt8 := #[]
  for pm in perms do
    -- new label pm[a] for old letter a; position of new label b holds the image of old letter pinv[b]
    let mut pinv : Array Nat := Array.replicate n 0
    for a in [0:n] do pinv := pinv.set! pm[a]! a
    let mut buf : Array UInt8 := Array.mkEmpty 32
    for b in [0:n] do
      if b > 0 then buf := buf.push 124   -- '|'
      let w := imgs[pinv[b]!]!
      for i in [0:w.size] do
        if i > 0 then buf := buf.push 44  -- ','
        buf := buf.push (48 + (pm[w[i]!]!).toUInt8)
    let less : Bool := Id.run do
      if best.isEmpty then return true
      let m := min buf.size best.size
      for i in [0:m] do
        if buf[i]! < best[i]! then return true
        if buf[i]! > best[i]! then return false
      return buf.size < best.size
    if less then best := buf
  return String.mk (best.toList.map fun c => Char.ofNat c.toNat)

def canonMain (args : List String) : IO Unit := do
  let f := args[0]!
  let out ← IO.getStdout
  let txt ← IO.FS.readFile f
  let mut cache : Std.HashMap Nat (Array (Array Nat)) := {}
  for ln in txt.splitOn "\n" do
    if ln != "" then
      let fields := ln.splitOn "\t"
      let row := fields.head!
      let imgs : Array (Array Nat) := ((row.splitOn "|").map fun w =>
        if w == "" then #[] else ((w.splitOn ",").map fun c => c.toNat!).toArray).toArray
      let n := imgs.size
      let perms ← match cache.get? n with
        | some ps => pure ps
        | none =>
          let ps : Array (Array Nat) := ((designPermsAux n (List.range n)).map List.toArray).toArray
          cache := cache.insert n ps
          pure ps
      let c := canonRowBytes perms imgs
      out.putStrLn (if fields.length > 1 then c ++ "\t" ++ fields[1]! else c)

-- usage: --callers BASEFILE HOLESFILE : RECOGNITION of the callers of every hole (canonical rows of level n) against the
-- canonical classes of level n−1 in BASEFILE — no generation. LIFT (letter-merging factor): merging letters x < y must send
-- σ(x) and σ(y) to one word, and the quotient on n−1 letters must be a class of BASEFILE; SYMMETRY: a fixed-point-free
-- permutation τ with σ(τ a) = τ̂(σ a) for all a. Output "row<TAB>lifts=k sym=0|1"; a row with lifts=0 sym=0 is an entrant.
def callersMain (args : List String) : IO Unit := do
  let baseTxt ← IO.FS.readFile args[0]!
  let holesTxt ← IO.FS.readFile args[1]!
  let out ← IO.getStdout
  let base : Std.HashSet String := (baseTxt.splitOn "\n").foldl (fun h l =>
    let l := (l.splitOn "\t").head!.trimAscii.toString
    if l == "" then h else h.insert l) {}
  let mut cache : Std.HashMap Nat (Array (Array Nat)) := {}
  let mut nHoles := 0
  let mut nLift := 0
  let mut nSym := 0
  let mut nNone := 0
  for ln in holesTxt.splitOn "\n" do
    let row := (ln.splitOn "\t").head!.trimAscii.toString
    if row != "" then
      let imgs : Array (Array Nat) := ((row.splitOn "|").map fun w =>
        if w == "" then #[] else ((w.splitOn ",").map fun c => c.toNat!).toArray).toArray
      let n := imgs.size
      for k in [n - 1, n] do
        if !cache.contains k then
          cache := cache.insert k (((designPermsAux k (List.range k)).map List.toArray).toArray)
      -- LIFT
      let mut lifts := 0
      let mut merges := 0
      for y in [1:n] do
        for x in [0:y] do
          let pi (a : Nat) : Nat := if a == y then x else if a > y then a - 1 else a
          let pw := imgs.map fun w => w.map pi
          if pw[x]! == pw[y]! then
            merges := merges + 1
            let quo : Array (Array Nat) := (Array.range (n - 1)).map fun b =>
              let a := if b < y then b else b + 1
              pw[a]!
            if base.contains (canonRowBytes cache[n - 1]! quo) then lifts := lifts + 1
      -- SYMMETRY
      let mut sym := false
      let mut aut := false
      for tau in cache[n]! do
        if !sym && (List.range n).all (fun a => tau[a]! != a) then
          if (List.range n).all fun a => imgs[tau[a]!]! == imgs[a]!.map (tau[·]!) then sym := true
      for tau in cache[n]! do
        if !aut && (List.range n).any (fun a => tau[a]! != a) then
          if (List.range n).all fun a => imgs[tau[a]!]! == imgs[a]!.map (tau[·]!) then aut := true
      nHoles := nHoles + 1
      if lifts > 0 then nLift := nLift + 1
      if sym then nSym := nSym + 1
      if lifts == 0 && !sym then nNone := nNone + 1
      out.putStrLn s!"{row}\tlifts={lifts} sym={if sym then 1 else 0} merges={merges} aut={if aut then 1 else 0}"
  IO.eprintln s!"callers: holes {nHoles} withLift {nLift} withSymmetry {nSym} ENTRANTS(no lift, no symmetry) {nNone}"

-- usage: --matkeys FILE : canonical key of the INCIDENCE MATRIX of each row (least flattened matrix over all relabellings);
-- --mmerge FILE : per row, the canonical keys of every MATRIX-LEVEL letter-merge quotient (merge letters x < y when the merged
-- rows of their two columns agree; word order ignored), "row<TAB>count<TAB>key;key;…".
def incidenceOf (imgs : Array (Array Nat)) : Array (Array Nat) :=
  let n := imgs.size
  (Array.range n).map fun b => (Array.range n).map fun a => (imgs[a]!.filter (· == b)).size

def matKeyOf (perms : Array (Array Nat)) (M : Array (Array Nat)) : String := Id.run do
  let n := M.size
  let mut best : String := ""
  let mut first := true
  for p in perms do
    let mut R : Array (Array Nat) := Array.replicate n (Array.replicate n 0)
    for b in [0:n] do
      for a in [0:n] do
        R := R.modify p[b]! (·.set! p[a]! M[b]![a]!)
    let k := ",".intercalate (R.toList.flatMap fun r => r.toList.map toString)
    if first || k < best then
      best := k
      first := false
  return best

def mmergeMain (keysOnly : Bool) (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut cache : Std.HashMap Nat (Array (Array Nat)) := {}
  for ln in txt.splitOn "\n" do
    let row := (ln.splitOn "\t").head!.trimAscii.toString
    if row != "" then
      let imgs : Array (Array Nat) := ((row.splitOn "|").map fun w =>
        if w == "" then #[] else ((w.splitOn ",").map fun c => c.toNat!).toArray).toArray
      let n := imgs.size
      for k in [n - 1, n] do
        if !cache.contains k then
          cache := cache.insert k (((designPermsAux k (List.range k)).map List.toArray).toArray)
      let M := incidenceOf imgs
      if keysOnly then
        out.putStrLn s!"{row}\t{matKeyOf cache[n]! M}"
      else
        let mut keys : Array String := #[]
        for y in [1:n] do
          for x in [0:y] do
            let pi (c : Nat) : Nat := if c == y then x else if c > y then c - 1 else c
            -- merged-row sums of a column
            let colSum (a : Nat) (r : Nat) : Nat := (List.range n).foldl (fun t c => if pi c == r then t + M[c]![a]! else t) 0
            if (List.range (n - 1)).all fun r => colSum x r == colSum y r then
              let Q : Array (Array Nat) := (Array.range (n - 1)).map fun r => (Array.range (n - 1)).map fun b =>
                let a := if b < y then b else b + 1
                colSum a r
              keys := keys.push (matKeyOf cache[n - 1]! Q)
        out.putStrLn s!"{row}\t{keys.size}\t{";".intercalate keys.toList}"

-- usage: --redpolys N P1 P2 … : every reducible cell P·Q of degree N with P an irrational Pisot Perron factor (key + root,
-- from --pisotpolys files) and Q monic of degree N − deg P with all roots of modulus < β (strict Perron dominance).
-- Coefficient bounds |e_j(Q)| ≤ C(m, j)·β^j. Output "productKey<TAB>perronKey".
def redPolysMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 6
  let out ← IO.getStdout
  let mut count := 0
  for f in args.drop 1 do
    let txt ← IO.FS.readFile f
    for ln in txt.splitOn "\n" do
      if !ln.startsWith "#" && ln != "" then
        match ln.splitOn "\t" with
        | key :: bs :: _ =>
          let cs := ((key.drop 1).dropRight 1).toString.splitOn ", "
          let P : Array Int := (cs.map fun c => (((c.replace "\"" "").toInt?).getD 0)).toArray
          let d := P.size - 1
          let beta : Float := match bs.splitOn "." with
            | [i, fr] => (i.toNat!).toFloat + (fr.toNat!).toFloat / (10.0 ^ fr.length.toFloat)
            | _ => 2.0
          if d ≥ 2 && d < nN then
            let m := nN - d
            -- bounds on e_j(Q), j = 1..m
            let bnd : Array Int := (Array.range (m + 1)).map fun j =>
              ((binomPP m j).toFloat * beta ^ j.toFloat).floor.toInt64.toInt
            let mut e : Array Int := (Array.range (m + 1)).map fun j => if j == 0 then 1 else -bnd[j]!
            let mut done := false
            while !done do
              -- Q = Σ_i coeff x^i with coeff of x^{m−j} = (−1)^j e_j
              let Q : Array Int := (Array.range (m + 1)).map fun i =>
                let j := m - i
                (if j % 2 == 0 then 1 else -1) * e[j]!
              let rts := floatRoots (Q.map fun x => ((x : Int) : Rat))
              if rts.all (fun z => cfAbs z < beta - 1e-7) then
                -- product P·Q
                let prod : Array Int := (Array.range (nN + 1)).map fun k =>
                  (List.range (d + 1)).foldl (fun acc i => if k ≥ i && k - i ≤ m then acc + P[i]! * Q[k - i]! else acc) 0
                out.putStrLn s!"{reprStr (prod.toList.map toString)}\t{key}"
                count := count + 1
              let mut k := 1
              let mut carry := true
              while carry && k ≤ m do
                if e[k]! < bnd[k]! then e := e.set! k (e[k]! + 1); carry := false
                else e := e.set! k (-bnd[k]!); k := k + 1
              if carry then done := true
        | _ => pure ()
  out.putStrLn s!"# {count} reducible cells"

-- usage: --redpolys2 N L P1 P2 … : every monic integer cofactor Q of degree N − deg P whose product P·Q can be the
-- characteristic polynomial of a non-negative integer matrix with column sums ≤ L, built from the power sums of Q, all
-- exact: q_k in the residue class mod k forced by integrality of Q, 0 ≤ p_k(P) + q_k ≤ N·L^k (closed walks of the
-- product), necklace count of the product ≥ 0 and ≡ 0 mod k at each depth, necklaceOK on the product, and at each leaf
-- the exact Schur–Cohn test that every root of Q lies below a rational upper bound of β (cells with a larger cofactor
-- root have another Perron factor and are not this cell).
partial def redQDFS (m nN L : Nat) (pP : Array Int) (tight : Bool) (keep : Array Int → Bool) (shI shM : Nat) (k : Nat) (q e : Array Int)
    (acc : Array (Array Int)) : Array (Array Int) := Id.run do
  if k > m then return (if keep e then acc.push e else acc)
  let mu (t : Nat) : Int := Id.run do
    let mut t := t
    let mut r : Int := 1
    let mut z := 2
    while z * z ≤ t do
      if t % z == 0 then
        t := t / z
        if t % z == 0 then return 0
        r := -r
      z := z + 1
    if t > 1 then r := -r
    return r
  -- Newton: k e_k = Σ_{i=1}^{k} (−1)^{i−1} e_{k−i} q_i ; the i = k term is (−1)^{k−1} q_k
  let mut part : Int := 0
  for i in [1:k] do
    part := part + (if (i - 1) % 2 == 0 then 1 else -1) * e[k - i]! * q[i]!
  let sg : Int := if (k - 1) % 2 == 0 then 1 else -1
  let lo : Int := -(pP[k]!)
  -- closed walks: p_k ≤ N·L^k. `tight` (Pisot, P = 1): the other N−1 roots lie strictly inside the unit circle, so
  -- |p_k − β^k| < N−1 and β ≤ L give p_k ≤ L^k + N − 2.
  let hi : Int := (if tight then (L : Int) ^ k + (nN : Int) - 2 else (nN : Int) * (L : Int) ^ k) - pP[k]!
  let mut acc := acc
  let kk : Int := (k : Int)
  -- closed-form start (necklace): N_k = (p_k(P) + x) + S ≥ 0 with S = Σ_{d|k, d<k} μ(k/d)(p_d(P) + q_d), so the
  -- search starts at x = −S − p_k(P); N_k ≡ 0 (mod k) holds automatically for an integer product
  let mut S : Int := 0
  for d in [1:k] do
    if k % d == 0 then S := S + mu (k / d) * (pP[d]! + q[d]!)
  let lo' : Int := max lo (-S - pP[k]!)
  -- integrality: k e_k = part + sg·x ∈ kZ ⇔ x ≡ −sg·part (mod k): step through that residue class only
  let r : Int := ((-sg * part) % kk + kk) % kk
  let mut x := lo' + (((r - lo') % kk) + kk) % kk
  while x ≤ hi do
    -- shard i/m splits the search at the first power sum (same shard of the whole tree, disjoint union over i)
    -- shards: shM ≥ 1 splits at k = 1 on the first power sum; a shard count above 1000000 (encoded by the caller)
    -- splits at depth 3 on a hash of (q_1, q_2, q_3), which spreads heavy first-power-sum subtrees
    let deep := shM > 1000000
    let shCount := if deep then shM - 1000000 else shM
    let keyOK : Bool :=
      if deep then (k != 3 || (((q.push x).foldl (fun a v => (a * 1000003 + (v + 100000).toNat) % 1000000007) 7) % shCount == shI))
      else (k != 1 || ((x - lo).toNat % shCount == shI))
    if keyOK then
      acc := redQDFS m nN L pP tight keep shI shM (k + 1) (q.push x) (e.push ((part + sg * x) / kk)) acc
    x := x + kk
  return acc

def redPolys2Main (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 7
  let L := (args[1]?.bind String.toNat?).getD 2
  let out ← IO.getStdout
  let mut count := 0
  for f in args.drop 2 do
    let txt ← IO.FS.readFile f
    for ln in txt.splitOn "\n" do
      if !ln.startsWith "#" && ln != "" then
        match ln.splitOn "\t" with
        | key :: bs :: _ =>
          let cs := ((key.drop 1).dropRight 1).toString.splitOn ", "
          let P : Array Int := (cs.map fun c => (((c.replace "\"" "").toInt?).getD 0)).toArray
          let d := P.size - 1
          let _ := bs
          if d ≥ 2 && d < nN then
            let m := nN - d
            -- power sums of P, k = 0..m (index 0 unused)
            let mut pP : Array Int := #[0]
            for k in [1:m+1] do
              let mut sAcc : Int := if k ≤ d then (k : Int) * P[d - k]! else 0
              for i in [1:k] do
                if i ≤ d then sAcc := sAcc + P[d - i]! * pP[k - i]!
              pP := pP.push (-sAcc)
            -- exact: the cell is only meaningful if the cofactor Q has all its roots below β; with bHi ≥ β a rational
            -- upper bound (radiusHi: Schur–Cohn bisection), Q passes iff the exact Schur–Cohn count of Q(bHi·z) is m
            let bHi := radiusHi (P.map fun (x : Int) => ((x : Int) : Rat))
            let keep (e : Array Int) : Bool :=
              let Q : Array Int := (Array.range (m + 1)).map fun i =>
                let j := m - i
                (if j % 2 == 0 then 1 else -1) * e[j]!
              -- reject only when the exact count proves a root is not strictly inside; `none` (a degenerate polynomial:
              -- repeated or mirrored roots) is undecided, so the cell is kept — a superset is always safe
              match schurIn (scalePoly (Q.map fun (x : Int) => ((x : Int) : Rat)) bHi) with
              | some k => k == m
              | none => true
            let es := redQDFS m nN L pP false keep 0 1 1 #[0] #[1] #[]
            for e in es do
              let Q : Array Int := (Array.range (m + 1)).map fun i =>
                let j := m - i
                (if j % 2 == 0 then 1 else -1) * e[j]!
              do
                let prod : Array Int := (Array.range (nN + 1)).map fun k =>
                  (List.range (d + 1)).foldl (fun acc i => if k ≥ i && k - i ≤ m then acc + P[i]! * Q[k - i]! else acc) 0
                if necklaceOK prod 24 L then
                  out.putStrLn s!"{reprStr (prod.toList.map toString)}\t{key}"
                  count := count + 1
        | _ => pure ()
  out.putStrLn s!"# {count} reducible cells"

partial def gcdRatPoly (a b : Poly) : Poly :=
  if b.size == 0 then a else gcdRatPoly b (pdivmod a b).2

/-- Exact Pisot test for a monic integer R with R(0) ≠ 0, R(1) < 0 (all other roots strictly inside the unit circle).
If gcd(R, R*) ≠ 1 (R* reciprocal), R has a root on the circle or a reciprocal pair: in degree ≥ 3 this is never Pisot,
in degree 2 it is Pisot exactly when R(0) = 1 (β·β' = 1, β > 1). Otherwise no root lies on the circle, and radii
1 ∓ 2^-k are searched together: N − 1 roots certified inside some r < 1 accepts; at most N − 2 inside some r' > 1 with
R(r') < 0 (so a root above r' exists) rejects. One of the two happens for some k, so the search terminates. -/
partial def pisotExact (R : Array Int) : Bool := Id.run do
  let N := R.size - 1
  let Rq : Poly := R.map fun (x : Int) => ((x : Int) : Rat)
  -- fast path: a decided Schur–Cohn count at radius 1 is exact (no root on the circle); only `none` needs the search
  match schurIn Rq with
  | some c => return c + 1 == N
  | none => pure ()
  let g := gcdRatPoly Rq Rq.reverse
  if g.size > 1 then return (N == 2 && R[0]! == 1)
  let mut k : Nat := 1
  while true do
    let e : Rat := 1 / ((2 : Rat) ^ k)
    match schurIn (scalePoly Rq (1 - e)) with
    | some c => if c + 1 == N then return true
    | none => pure ()
    if peval Rq (1 + e) < 0 then
      match schurIn (scalePoly Rq (1 + e)) with
      | some c => if c + 2 ≤ N then return false
      | none => pure ()
    k := k + 1
  return false

/-- floor of the k-th root of v (v ≥ 0), by bisection on exact naturals. -/
def iroot (v k : Nat) : Nat := Id.run do
  if v == 0 then return 0
  let mut lo := 0
  let mut hi := 2 ^ (Nat.log2 v / k + 2)
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if mid ^ k ≤ v then lo := mid else hi := mid
  return lo

/-- Certified rational bounds on v^{1/k}: lower ≤ v^{1/k} ≤ upper, within 2^-48. -/
def rootLower (v k : Nat) : Rat := ((iroot (v * 2 ^ (48 * k)) k : Nat) : Rat) / ((2 ^ 48 : Nat) : Rat)
def rootUpper (v k : Nat) : Rat := ((iroot (v * 2 ^ (48 * k)) k + 1 : Nat) : Rat) / ((2 ^ 48 : Nat) : Rat)

/-- Power-sum DFS for irreducible Pisot polynomials with the β-INTERVAL prune. Pisot: the other N−1 roots lie strictly
inside the unit circle, so |p_k − β^k| < N−1 for every k. Each chosen p_k therefore confines β to (p_k − (N−1))^{1/k}
… (p_k + (N−1))^{1/k} (certified rational root bounds, intersected over k), and every later p_{k+1} must lie strictly in
(bLo^{k+1} − (N−1), bHi^{k+1} + (N−1)): a window of width ~2(N−1) that does not grow with k, instead of the 2^k range.
Everything else is as in `redQDFS` with P = 1 (closed walks p_k ≥ 0, necklace closed-form start, integrality residue). -/
partial def pisotDFS (m nN L : Nat) (keep : Array Int → Bool) (shI shM : Nat) (k : Nat) (q e : Array Int)
    (bLo bHi : Rat) (acc : Array (Array Int)) : Array (Array Int) := Id.run do
  if k > m then return (if keep e then acc.push e else acc)
  let mu (t : Nat) : Int := Id.run do
    let mut t := t
    let mut r : Int := 1
    let mut z := 2
    while z * z ≤ t do
      if t % z == 0 then
        t := t / z
        if t % z == 0 then return 0
        r := -r
      z := z + 1
    if t > 1 then r := -r
    return r
  let mut part : Int := 0
  for i in [1:k] do
    part := part + (if (i - 1) % 2 == 0 then 1 else -1) * e[k - i]! * q[i]!
  let sg : Int := if (k - 1) % 2 == 0 then 1 else -1
  let spread : Int := (nN : Int) - 1
  let loB : Int := ((bLo ^ k - (spread : Rat)).floor) + 1
  let hiB : Int := ((bHi ^ k + (spread : Rat)).ceil) - 1
  let hi : Int := min ((L : Int) ^ k + (nN : Int) - 2) hiB
  let mut acc := acc
  let kk : Int := (k : Int)
  let mut S : Int := 0
  for d in [1:k] do
    if k % d == 0 then S := S + mu (k / d) * q[d]!
  let lo' : Int := max (max 0 (-S)) loB
  let r : Int := ((-sg * part) % kk + kk) % kk
  let mut x := lo' + (((r - lo') % kk) + kk) % kk
  while x ≤ hi do
    let deep := shM > 1000000
    let shCount := if deep then shM - 1000000 else shM
    let keyOK : Bool :=
      if deep then (k != 3 || (((q.push x).foldl (fun a v => (a * 1000003 + (v + 100000).toNat) % 1000000007) 7) % shCount == shI))
      else (k != 1 || (x.toNat % shCount == shI))
    if keyOK then
      let up : Int := x + spread
      if up > 0 then
        let bHi' := min bHi (rootUpper up.toNat k)
        let lw : Int := x - spread
        let bLo' := if lw > 0 then max bLo (rootLower lw.toNat k) else bLo
        if bLo' ≤ bHi' then
          acc := pisotDFS m nN L keep shI shM (k + 1) (q.push x) (e.push ((part + sg * x) / kk)) bLo' bHi' acc
    x := x + kk
  return acc

-- usage: --pisotpolys2 N L : the irreducible Pisot polynomials of degree N with Perron root ≤ L that can be the characteristic
-- polynomial of a non-negative integer matrix with column sums ≤ L — exact, no floats, no factoring. The power-sum DFS of
-- --redpolys2 (integrality residue classes, 0 ≤ p_k ≤ N·L^k, necklace counts ≥ 0) with P = 1; leaf tests are integers:
-- R(0) ≠ 0, R(1) < 0 (a root above 1), R(L) ≥ 0 (and, with the root count, it is β ≤ L), and the exact Schur–Cohn count of
-- roots strictly inside the unit circle equal to N − 1. Irreducibility needs no factoring: any factor of R not containing β
-- has all its roots strictly inside the unit circle, which a monic integer polynomial with nonzero constant cannot have
-- (|constant| would be a nonzero integer below 1). Output "key<TAB>key" (the cell file format: product, Perron factor).
def pisotPolys2Main (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 7
  let L := (args[1]?.bind String.toNat?).getD 2
  let out ← IO.getStdout
  let (shI, shM) : Nat × Nat := match args.find? (·.startsWith "shard=") with
    | some a => match ((a.drop 6).toString.splitOn "/").map String.toNat? with
      | [some i, some m] => (i, if args.contains "deep" then m + 1000000 else m)
      | _ => (0, 1)
    | none => (0, 1)
  let pP : Array Int := Array.replicate (nN + 1) 0
  let polyOf (e : Array Int) : Array Int := (Array.range (nN + 1)).map fun i =>
    let j := nN - i
    (if j % 2 == 0 then 1 else -1) * e[j]!
  -- all tests exact; integer ones first, the Schur–Cohn count last; applied at each leaf inside the DFS
  let keep (e : Array Int) : Bool :=
    let R := polyOf e
    let pv (x : Int) : Int := (List.range (nN + 1)).foldl (fun acc i => acc + R[i]! * x ^ i) 0
    R[0]! != 0 && pv 1 < 0 && pv (L : Int) ≥ 0 && pisotExact R
  let es := if args.contains "fast" then pisotDFS nN nN L keep shI shM 1 #[0] #[1] (1 : Rat) (L : Rat) #[]
    else redQDFS nN nN L pP true keep shI shM 1 #[0] #[1] #[]
  for e in es do
    let key := reprStr ((polyOf e).toList.map toString)
    out.putStrLn s!"{key}\t{key}"
  out.putStrLn s!"# {es.size} irreducible Pisot polynomials, degree {nN}, Perron root ≤ {L}"

/-- tr(A^k) for k = 1..n of an integer matrix (array loops). -/
def tracesInt (A : Array (Array Int)) : Array Int := Id.run do
  let n := A.size
  let mut P := A
  let mut tr : Array Int := #[0]
  for k in [1:n+1] do
    let mut t : Int := 0
    for i in [0:n] do t := t + P[i]![i]!
    tr := tr.push t
    if k < n then
      let mut Q : Array (Array Int) := Array.replicate n (Array.replicate n 0)
      for i in [0:n] do
        let Pi := P[i]!
        let mut row : Array Int := Array.replicate n 0
        for l in [0:n] do
          let x := Pi[l]!
          if x != 0 then
            let Al := A[l]!
            for j in [0:n] do row := row.set! j (row[j]! + x * Al[j]!)
        Q := Q.set! i row
      P := Q
  return tr

-- Least column that a block-preserving relabelling σ with σ(c) = 0 can put in position 0 (column c relabelled):
-- the value at new row 0 is col[c]; the other values of each block are sorted ascending into that block's rows.
def minColAt0 (blk : Array Nat) (col : Array Nat) (c : Nat) : Array Nat := Id.run do
  let n := blk.size
  let mut res : Array Nat := Array.replicate n 0
  let mut done : Array Bool := Array.replicate n false
  for r in [0:n] do
    if !done[r]! then
      let b := blk[r]!
      let rows := (Array.range n).filter fun t => blk[t]! == b
      let vals := (rows.filter fun t => !(b == blk[0]! && t == c)).map fun t => col[t]!
      let sorted := vals.qsort (· < ·)
      let targets := if b == blk[0]! then rows.filter (· != 0) else rows
      for i in [0:targets.size] do res := res.set! targets[i]! sorted[i]!
      if b == blk[0]! then res := res.set! 0 col[c]!
      for t in rows do done := done.set! t true
  return res

def lexLt (a b : Array Nat) : Bool := Id.run do
  for i in [0:a.size] do
    if a[i]! < b[i]! then return true
    if a[i]! > b[i]! then return false
  return false

/-- Insert v into an echelon basis over F_p (basis vectors are normalized at their pivot and reduced against earlier
ones). Returns none when v lies in the span. -/
def insertModP (p : Nat) (basis : Array (Array Nat)) (v0 : Array Nat) : Option (Array (Array Nat)) := Id.run do
  let n := v0.size
  let mut v : Array Nat := v0.map (· % p)
  for w in basis do
    let mut j := 0
    while j < n && w[j]! == 0 do j := j + 1
    let c := v[j]!
    if c != 0 then
      v := (Array.range n).map fun i => (v[i]! + (p - c) * w[i]!) % p
  let mut j := 0
  while j < n && v[j]! == 0 do j := j + 1
  if j == n then return none
  let c := v[j]!
  let mut inv := 1
  while (c * inv) % p != 1 do inv := inv + 1
  return some (basis.push (v.map fun x => (x * inv) % p))

/-- Prefix traces through the principal submatrix: with only columns < m decided, every later vertex has no outgoing
edge, so closed walks stay among vertices < m and tr(A^k) is the trace of the m×m principal block. Flat array,
early exit at the first k exceeding its bound. -/
def subTracesWithin (cols : Array (Array Nat)) (m K : Nat) (bound : Array Int) : Bool := Id.run do
  let mut A : Array Int := Array.mkEmpty (m * m)
  for r in [0:m] do
    for c in [0:m] do A := A.push (((cols[c]!)[r]! : Nat) : Int)
  let mut P := A
  for k in [1:K+1] do
    let mut tr : Int := 0
    for i in [0:m] do tr := tr + P[i * m + i]!
    if tr > bound[k]! then return false
    if k < K then
      let mut Q : Array Int := Array.replicate (m * m) 0
      for i in [0:m] do
        for l in [0:m] do
          let x := P[i * m + l]!
          if x != 0 then
            for j in [0:m] do
              let y := A[l * m + j]!
              if y != 0 then Q := Q.set! (i * m + j) (Q[i * m + j]! + x * y)
      P := Q
  return true

/-- One DFS for all cells of a trace: prune against the largest power sums of any cell with this trace; at a leaf
look the exact power sums up in the cell table. -/
partial def sweepDFS (nN : Nat) (opts : Array (Array (Array Nat))) (pmax : Array Int)
    (table : Std.HashMap (List Int) (Array Nat)) (b : Nat) (cols : Array (Array Nat))
    (acc : Array (Nat × Array (Array Nat))) (blk : Array Nat := #[]) (pAdj : Array (Array Int) := #[])
    (primes : Array Nat := #[]) (bases : Array (Array (Array Nat)) := #[])
    (allow2 : Array Int := #[]) (dm : Array (Nat × Nat) := #[]) (sh : Nat × Nat := (0, 0)) (traceFrom : Nat := 0) :
    Array (Nat × Array (Array Nat)) := Id.run do
  if b == nN then
    let A : Array (Array Int) := (Array.range nN).map fun r => (Array.range nN).map fun c => (((cols[c]!)[r]! : Nat) : Int)
    match table.get? (tracesInt A).toList with
    | some cis =>
      if isCanonLDfast cols && primitiveCols nN cols then return cis.foldl (fun a ci => a.push (ci, cols)) acc else return acc
    | none => return acc
  let mut acc := acc
  for col in opts[b]! do
    let cols' := cols.push col
    -- canonical-prefix prune: a block-preserving relabelling moving column b (same block as column 0) to position 0
    -- must not produce a column below column 0
    let pruned0 := blk.size == nN && blk[b]! == blk[0]! && lexLt (minColAt0 blk col b) cols'[0]!
    -- every block: the transposition (s b) with s the first position of b's block is an allowed relabelling; if all
    -- decided columns before s agree in rows s and b they are unchanged, so column s becomes col b with rows s, b
    -- swapped; lexicographically below col s ⇒ every leaf below is non-canonical
    let prunedT : Bool := Id.run do
      if blk.size != nN then return false
      let mut st := b
      while st > 0 && blk[st - 1]! == blk[b]! do st := st - 1
      if st == b then return false
      for c in [0:st] do
        if (cols'[c]!)[st]! != (cols'[c]!)[b]! then return false
      let sw : Array Nat := (Array.range nN).map fun r => if r == st then col[b]! else if r == b then col[st]! else col[r]!
      return lexLt sw cols'[st]!
    let pruned := pruned0 || prunedT
    -- pAdj[b][k] = pmax[k] − Σ_{c>b} d_c^k (every future column keeps its fixed diagonal), precomputed per pattern
    -- tr(A²) = Σ_{i,j} a_ij a_ji must equal one of the cells' second power sums (allow2). Interval test on the partial
    -- matrix: LOWER = decided pairs + future diagonals² (all entries ≥ 0); UPPER = LOWER + for each future column i its
    -- off-diagonal mass m_i spread on the best row, weight 2·a_ij (known, decided j) or ≤ m_r (future r). Sound: only
    -- entries of future columns are unknown, they are ≥ 0 and sum to m_i. No allowed value in [LOWER, UPPER] ⇒ prune.
    let feasible2 : Bool := Id.run do
      if allow2.isEmpty || dm.size != nN then return true
      let nb := b + 1
      let mut lowerB : Int := 0
      for i in [0:nb] do
        for j in [0:nb] do
          lowerB := lowerB + (((cols'[j]!)[i]! : Nat) : Int) * (((cols'[i]!)[j]! : Nat) : Int)
      for i in [nb:nN] do lowerB := lowerB + (((dm[i]!).1 : Nat) : Int) ^ 2
      let mut upperB := lowerB
      for i in [nb:nN] do
        let mi : Int := (((dm[i]!).2 : Nat) : Int)
        let mut best : Int := 0
        for j in [0:nb] do best := max best (2 * (((cols'[j]!)[i]! : Nat) : Int))
        for r in [nb:nN] do
          if r != i then best := max best (((dm[r]!).2 : Nat) : Int)
        upperB := upperB + mi * best
      return allow2.any fun v => lowerB ≤ v && v ≤ upperB
    -- DEEP SHARDING (sh = (i, m), m > 0): the subtree below the first three columns is owned by exactly one shard,
    -- chosen by a hash of those columns, so every heavy pattern is split over all shards (disjoint union over i)
    let shardOK : Bool := sh.2 == 0 || b != 2 ||
      (cols'.foldl (fun h c => c.foldl (fun h2 v => (h2 * 1000003 + v + 7) % 1000000007) h) 11) % sh.2 == sh.1
    if !pruned && feasible2 && shardOK then
      -- every target has χ(0) ≢ 0 mod p ⇒ det M ≢ 0 mod p ⇒ the columns are independent mod p (incremental)
      let mut bases' := bases
      let mut indep := true
      for t in [0:primes.size] do
        if indep then
          match insertModP primes[t]! (bases[t]!) col with
          | some nb => bases' := bases'.set! t nb
          | none => indep := false
      if indep && (b + 1 < traceFrom || subTracesWithin cols' (b + 1) nN pAdj[b]!) then
        acc := sweepDFS nN opts pmax table (b + 1) cols' acc blk pAdj primes bases' allow2 dm sh traceFrom
  return acc

partial def sweepDFSProf (nN : Nat) (opts : Array (Array (Array Nat))) (pmax : Array Int)
    (table : Std.HashMap (List Int) (Array Nat)) (b : Nat) (cols : Array (Array Nat))
    (acc : Array (Nat × Array (Array Nat))) (blk : Array Nat := #[]) (pAdj : Array (Array Int) := #[])
    (primes : Array Nat := #[]) (bases : Array (Array (Array Nat)) := #[]) (cnt : Array Nat := #[]) (budget : Nat := 0) :
    (Array (Nat × Array (Array Nat))) × Array Nat := Id.run do
  if b == nN then
    let A : Array (Array Int) := (Array.range nN).map fun r => (Array.range nN).map fun c => (((cols[c]!)[r]! : Nat) : Int)
    match table.get? (tracesInt A).toList with
    | some cis =>
      if isCanonLDfast cols && primitiveCols nN cols then return (cis.foldl (fun a ci => a.push (ci, cols)) acc, cnt.modify (nN * 5) (· + 1)) else return (acc, cnt.modify (nN * 5 + 1) (· + 1))
    | none => return (acc, cnt.modify (nN * 5 + 2) (· + 1))
  let mut acc := acc
  let mut cnt := cnt
  for col in opts[b]! do
    if budget > 0 && cnt[nN * 5 + 3]! > budget then break
    cnt := cnt.modify (b * 5) (· + 1)
    let cols' := cols.push col
    -- canonical-prefix prune: a block-preserving relabelling moving column b (same block as column 0) to position 0
    -- must not produce a column below column 0
    let pruned0 := blk.size == nN && blk[b]! == blk[0]! && lexLt (minColAt0 blk col b) cols'[0]!
    -- every block: the transposition (s b) with s the first position of b's block is an allowed relabelling; if all
    -- decided columns before s agree in rows s and b they are unchanged, so column s becomes col b with rows s, b
    -- swapped; lexicographically below col s ⇒ every leaf below is non-canonical
    let prunedT : Bool := Id.run do
      if blk.size != nN then return false
      let mut st := b
      while st > 0 && blk[st - 1]! == blk[b]! do st := st - 1
      if st == b then return false
      for c in [0:st] do
        if (cols'[c]!)[st]! != (cols'[c]!)[b]! then return false
      let sw : Array Nat := (Array.range nN).map fun r => if r == st then col[b]! else if r == b then col[st]! else col[r]!
      return lexLt sw cols'[st]!
    let pruned := pruned0 || prunedT
    if pruned then cnt := cnt.modify (b * 5 + 1) (· + 1)
    -- pAdj[b][k] = pmax[k] − Σ_{c>b} d_c^k (every future column keeps its fixed diagonal), precomputed per pattern
    if !pruned then
      -- every target has χ(0) ≢ 0 mod p ⇒ det M ≢ 0 mod p ⇒ the columns are independent mod p (incremental)
      let mut bases' := bases
      let mut indep := true
      for t in [0:primes.size] do
        if indep then
          match insertModP primes[t]! (bases[t]!) col with
          | some nb => bases' := bases'.set! t nb
          | none => indep := false
      if !indep then cnt := cnt.modify (b * 5 + 2) (· + 1)
      else if !(subTracesWithin cols' (b + 1) nN pAdj[b]!) then cnt := cnt.modify (b * 5 + 3) (· + 1)
      else
        cnt := cnt.modify (b * 5 + 4) (· + 1)
        cnt := cnt.modify (nN * 5 + 3) (· + 1)
        let (acc', cnt') := sweepDFSProf nN opts pmax table (b + 1) cols' acc blk pAdj primes bases' cnt budget
        acc := acc'
        cnt := cnt'
  return (acc, cnt)

-- usage: --polysweep N L cells=FILE [shard=i/m] : every primitive canonical matrix (column sums ≤ L, sorted (length,
-- diagonal) pattern) whose characteristic polynomial is one of the cells in FILE ("key<TAB>perron" lines), by ONE DFS
-- per pattern instead of one per cell. Prints "MAT<TAB>key<TAB>perron<TAB>cols" and per-cell totals "SWEEP<TAB>key<TAB>n".
def polySweepMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 7
  let maxL := (args[1]?.bind String.toNat?).getD 2
  let out ← IO.getStdout
  let cf := ((args.find? (·.startsWith "cells=")).map fun a => (a.drop 6).toString).getD ""
  let (shI, shM) : Nat × Nat := match args.find? (·.startsWith "shard=") with
    | some a => match ((a.drop 6).toString.splitOn "/").map String.toNat? with
      | [some i, some m] => (i, m)
      | _ => (0, 1)
    | none => (0, 1)
  let txt ← IO.FS.readFile cf
  let mut keys : Array (String × String) := #[]
  let mut table : Std.HashMap (List Int) (Array Nat) := {}
  let mut byTrace : Std.HashMap Nat (Array Int) := {}
  let mut allow2By : Std.HashMap Nat (Array Int) := {}
  for ln in txt.splitOn "\n" do
    if !ln.startsWith "#" && ln != "" then
      match ln.splitOn "\t" with
      | key :: per :: _ =>
        let cs := ((key.drop 1).dropRight 1).toString.splitOn ", "
        let cI : Array Int := (cs.map fun c => (((c.replace "\"" "").toInt?).getD 0)).toArray
        if cI.size == nN + 1 then
          let pk := powerSumsInt cI
          let pl : List Int := (pk.set! 0 0).toList
          table := table.insert pl (((table.get? pl).getD #[]).push keys.size)
          keys := keys.push (key, per)
          let e1 := (pk[1]!).toNat
          let cur := (byTrace.get? e1).getD (Array.replicate (nN + 1) (-1))
          byTrace := byTrace.insert e1 ((Array.range (nN + 1)).map fun k => max cur[k]! pk[k]!)
          let a2 := (allow2By.get? e1).getD #[]
          if !a2.contains pk[2]! then allow2By := allow2By.insert e1 (a2.push pk[2]!)
      | _ => pure ()
  -- det M = (−1)^N χ(0): if every target has χ(0) ≢ 0 mod p, every matrix sought is invertible mod p
  let consts : Array Int := keys.map fun (key, _) =>
    let cs := ((key.drop 1).dropRight 1).toString.splitOn ", "
    (((cs.head!).replace "\"" "").toInt?).getD 0
  let primes : Array Nat := #[2, 3].filter fun q => consts.all fun c => c % (q : Int) != 0
  let tfrom : Nat := ((args.find? (·.startsWith "tracefrom=")).map fun a => (a.drop 10).toString.toNat!).getD 0
  let mut found : Array Nat := Array.replicate keys.size 0
  let mut pidx := 0
  for (e1, pmax) in byTrace.toList do
    for pat in ldPatterns nN maxL e1 0 (0, 0) [] do
      if args.contains "deep" || pidx % shM == shI then
        let opts : Array (Array (Array Nat)) := (Array.range nN).map fun b =>
          let (len, d) := pat[b]!
          let others := (List.range nN).filter (· != b)
          ((multisetsOver nN others (len - d)).map fun v => v.set! b d).toArray
        -- block id per position: equal (length, diagonal) keys
        let mut blk : Array Nat := #[0]
        for t in [1:nN] do
          blk := blk.push (if pat[t]! == pat[t - 1]! then blk[t - 1]! else blk[t - 1]! + 1)
        -- future fixed diagonals, per depth b: pAdj[b][k] = pmax[k] − Σ_{c>b} d_c^k
        let pAdj : Array (Array Int) := (Array.range nN).map fun b => (Array.range pmax.size).map fun k => Id.run do
          let mut s : Int := 0
          if k > 0 then
            for c in [b+1:nN] do s := s + ((pat[c]!).2 : Int) ^ k
          return pmax[k]! - s
        if let some pk := (args.find? (·.startsWith "profile=")).map (fun a => (a.drop 8).toString.toNat!) then
          if pk == pidx then
            let bud := ((args.find? (·.startsWith "budget=")).map (fun a => (a.drop 7).toString.toNat!)).getD 0
            let t0 ← IO.monoMsNow
            let (res, cc) := sweepDFSProf nN opts pmax table 0 #[] #[] blk pAdj primes (primes.map fun _ => #[]) (Array.replicate (nN * 5 + 5) 0) bud
            let t1 ← IO.monoMsNow
            IO.eprintln s!"PROFILE pattern {pidx} e1={e1} pat={reprStr pat} opts={opts.toList.map (·.size)} ms={t1 - t0} matches={res.size} leaves[ok,noncanon,notable]={[cc[nN*5]!, cc[nN*5+1]!, cc[nN*5+2]!]} passedNodes={cc[nN*5+3]!}"
            for d in [0:nN] do
              IO.eprintln s!"  depth {d}: considered {cc[d*5]!} canonPruned {cc[d*5+1]!} dependentModP {cc[d*5+2]!} traceFail {cc[d*5+3]!} passed {cc[d*5+4]!}"
        let t0 ← IO.monoMsNow
        let mut cnt := 0
        let dm : Array (Nat × Nat) := pat.toArray.map fun (len, d) => (d, len - d)
        for (ci, cols) in sweepDFS nN opts pmax table 0 #[] #[] blk pAdj primes (primes.map fun _ => #[]) (if args.contains "prune2" then (allow2By.get? e1).getD #[] else #[]) dm (if args.contains "deep" then (shI, shM) else (0, 0)) tfrom do
          found := found.set! ci (found[ci]! + 1)
          cnt := cnt + 1
          let (key, per) := keys[ci]!
          out.putStrLn s!"MAT\t{key}\t{per}\t{reprStr (cols.toList.map Array.toList)}"
        if args.contains "progress" then
          let t1 ← IO.monoMsNow
          let space : Nat := opts.foldl (fun a o => a * o.size) 1
          IO.eprintln s!"pattern {pidx} e1={e1} pat={reprStr pat} matches={cnt} ms={t1 - t0} optSpace={space}"
      pidx := pidx + 1
  for i in [0:keys.size] do
    out.putStrLn s!"SWEEP\t{(keys[i]!).1}\t{found[i]!}"

-- usage: --polync N FILE : the NC stage of --polybuild on the matrices of a --polysweep file ("MAT<TAB>key<TAB>perron<TAB>
-- cols"), cell by cell (memo and Perron bracket per cell). Prints "NCROW<TAB>key<TAB>row" and
-- "POLY<TAB>key<TAB>orbitMatrices m<TAB>arrangements a<TAB>NC c".
def polyNCMain (args : List String) : IO Unit := do
  let nN := (args[0]?.bind String.toNat?).getD 7
  let out ← IO.getStdout
  let txt ← IO.FS.readFile args[1]!
  let zfast := args.contains "zfast"
  let parseInts (str : String) : Array Int :=
    (((str.drop 1).dropRight 1).toString.splitOn ", ").toArray.map fun c => (((c.replace "\"" "").toInt?).getD 0)
  let parseCols (str : String) : Array (Array Nat) :=
    let inner := ((str.drop 2).dropRight 2).toString
    ((inner.splitOn "], [").map fun r => ((r.splitOn ", ").map String.toNat!).toArray).toArray
  -- group by cell, keeping file order
  -- a product can occur with several Perron factors: one group per (product, Perron factor)
  let mut order : Array (String × String) := #[]
  let mut groups : Std.HashMap (String × String) (Array (Array (Array Nat))) := {}
  for ln in txt.splitOn "\n" do
    match ln.splitOn "\t" with
    | "MAT" :: key :: per :: cs :: _ =>
      match groups.get? (key, per) with
      | some ms => groups := groups.insert (key, per) (ms.push (parseCols cs))
      | none =>
        order := order.push (key, per)
        groups := groups.insert (key, per) #[parseCols cs]
    | _ => pure ()
  let timing := args.contains "timing"
  let mut msSetup : Nat := 0
  let mut msDFS : Nat := 0
  let mut msRest : Nat := 0
  for (key, per) in order do
    let mats := groups.get! (key, per)
    let g : Poly := (parseInts per).map fun x => ((x : Int) : Rat)
    let mut memo : Memo := {}
    let mut bracket : Option (Rat × Rat) := none
    let mut narr := 0
    let mut nnc := 0
    for cols in mats do
      let tA ← IO.monoMsNow
      narr := narr + cols.foldl (fun a c => a * multinom c) 1
      let rep : List (List Nat) := cols.toList.map fun c => (List.range nN).flatMap fun a => List.replicate (c[a]!) a
      let lensSeq := cols.map fun c => c.foldl (· + ·) 0
      match lambdaVec g rep with
      | none => out.putStrLn s!"NOLAMBDA\t{key}\t{per}\t{reprStr (cols.toList.map Array.toList)}"
      | some Lam =>
        let (lo, hi) ← match bracket with
          | some b => pure b
          | none =>
            let h := radiusHi g
            let b := refineBracket g (h - (1 : Rat) / 1000000) (h + (1 : Rat) / 1000000)
            bracket := some b
            pure b
        let C : DesignCtx := ⟨nN, g, Lam, lo, hi, reprStr g.toList ++ "#" ++ ratS lo, lensSeq⟩
        -- Perron–Frobenius: β is the dominant root of M iff its left eigenvector Λ is strictly positive; a matrix whose
        -- characteristic polynomial has a larger root than this cell's Perron factor belongs to another cell
        let mut dominant := true
        for i in [0:nN] do
          if (← (mSignK C.gk C.g Lam[i]! lo hi).run' memo) ≤ 0 then dominant := false
        if !dominant then
          out.putStrLn s!"MISLABELLED\t{key}\t{per}\t{reprStr (cols.toList.map Array.toList)}"
        let maxLen := lensSeq.foldl max 0
        let mut slots : Array (Nat × Nat) := #[]
        for p in [0:maxLen] do
          for c in [0:nN] do
            if p < lensSeq[c]! then slots := slots.push (c, p)
        let tB ← IO.monoMsNow
        let (sl, m2) ← if !dominant then pure ((#[] : Array String), memo) else if zfast then do
            -- D = common denominator of every Λ_a; D·Λ_a ∈ Z^d
            let D : Nat := Lam.foldl (fun a v => v.foldl (fun a q => Nat.lcm a q.den) a) 1
            let lamD : Array (Array Int) := Lam.map fun v => v.map fun q => (q * (D : Rat)).num
            let sc := scaleOfBracket lo hi
            let pbI := powBoundsS sc lo hi (g.size + 2)
            -- machine-word guard: 7 terms of |w|·pb < 2^62 requires |w| ≤ 2^(59 − bits(max pb))
            let maxpb : Int := pbI.2.foldl (fun m x => max m x) 1
            let bits := Nat.log2 maxpb.toNat + 1
            let wlim : Int := (2 : Int) ^ (59 - bits)
            let Z : ZCtx3 := ⟨C, g.size - 1, parseInts per, lamD, pbI, sc, pbI.1.map Int64.ofInt, pbI.2.map Int64.ofInt, wlim⟩
            let (sl, m2) := (designDFSZ3 Z slots 0 (Array.replicate nN #[]) (cols.map fun c => c) {} #[]).run memo
            pure (sl, m2)
          else do
            let ((sl, _), m2) := (designDFS C slots 0 (Array.replicate nN #[]) cols #[] 0).run memo
            pure (sl, m2)
        memo := m2
        let tC ← IO.monoMsNow
        msSetup := msSetup + (tB - tA)
        msDFS := msDFS + (tC - tB)
        let revS (s : String) : String :=
          "|".intercalate ((s.splitOn "|").map fun w => ",".intercalate (w.splitOn ",").reverse)
        let mut set : Std.HashSet String := {}
        for s in sl do
          set := set.insert s
          set := set.insert (revS s)
        for r in set.toList do out.putStrLn s!"NCROW\t{key}\t{r}"
        nnc := nnc + set.size
        let tD ← IO.monoMsNow
        msRest := msRest + (tD - tC)
    out.putStrLn s!"POLY\t{key}\t{per}\torbitMatrices {mats.size}\tarrangements {narr}\tNC {nnc}"
    if timing then IO.eprintln s!"timing cell so far: setup(lambda+bracket+dominance) {msSetup} ms, arrangement DFS {msDFS} ms, output {msRest} ms"
    out.flush

-- usage: --sig FILE : factored characteristic polynomial of the incidence matrix per row
def sigMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let M := incMat imgs.length imgs
      let (_, facts) := factorize M
      out.putStrLn s!"{s}\t{sigOf M facts}"

def cylinderMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      -- memo keys are per system: reset per row (carrying it leaked memory across rows)
      let (r, _) := (cylinderLine imgs (args.contains "--assemble")).run memo
      out.putStrLn s!"{s}\t{r}"
      out.flush

def cutfreeMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      -- memo keys are per system: reset per row (carrying it leaked memory across rows)
      let (r, _) := (cutfreeLine imgs).run memo
      out.putStrLn s!"{s}\t{r}"
      out.flush

def actualCoreMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      -- memo keys are per system: reset per row (carrying it leaked memory across rows)
      let (r, _) := (actualCoreLine imgs (args.getD 1 "" == "four") ((args.getD 2 "40000").toNat!) (args.getD 3 "" == "dump" || args.getD 3 "" == "cycle") (args.getD 1 "" == "seam") (args.getD 3 "" == "cycle") (args.getD 3 "" == "sccs")).run memo
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --liftfibre FILE [CAP] : for each row, the smallest closed non-coincident class over the INTEGER Parikh lift.
-- State (x, y, D), D ∈ Z^n the Parikh difference of the two prefixes; every pair of image positions (i, j) is a
-- transition D' = M·D + Ψ(y_{<j}) − Ψ(x_{<i}), kept iff the tiles overlap: −ℓ_{y_j} < Λ·D' < ℓ_{x_i}, decided EXACTLY in Q(β)
-- (mSign).  A seed (x, y, 0), x ≠ y, is trapped iff its class never reaches (c, c, 0).  Output per row: lift size,
-- quotient size (distinct (x, y, Λ·D)), largest fibre (lifts over one quotient state), and the multiset of fibre sizes.
def liftFibreLine (imgs : List (List Nat)) (cap : Nat := 3000) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, lo, hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let lamOf (D : Array Int) : Poly :=
      (List.range n).foldl (fun acc c => vadd acc ((Lam[c]!).map (fun q => q * (D[c]! : Rat)))) (vzero d)
    let prefixPsi : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut out : Array (Array Int) := #[]
      let mut cur : Array Int := Array.replicate n 0
      for a in w do
        out := out.push cur
        cur := cur.modify a (· + 1)
      return out
    let mut best : Option (Array (Nat × Nat × Array Int)) := none
    for sx in [0:n] do
      for sy in [0:n] do
        if sx != sy then
          let s0 : Nat × Nat × Array Int := (sx, sy, Array.replicate n 0)
          let mut seen : Std.HashSet (Nat × Nat × Array Int) := {}
          seen := seen.insert s0
          let mut order : Array (Nat × Nat × Array Int) := #[s0]
          let mut head := 0
          let mut ok := true
          while ok && head < order.size do
            let (x, y, D) := order[head]!
            head := head + 1
            if x == y && D.all (· == 0) then
              ok := false
            else
              let mut MD : Array Int := Array.replicate n 0
              for a in [0:n] do
                if D[a]! != 0 then
                  for c in imgsA[a]! do
                    MD := MD.modify c (· + D[a]!)
              for i in [0:imgsA[x]!.size] do
                for j in [0:imgsA[y]!.size] do
                  let D2 : Array Int := (Array.range n).toList.toArray.map fun k =>
                    MD[k]! + prefixPsi[y]![j]![k]! - prefixPsi[x]![i]![k]!
                  let t := lamOf D2
                  let xi := imgsA[x]![i]!
                  let yj := imgsA[y]![j]!
                  let s1 ← mSign g (vsub Lam[xi]! t) lo hi
                  let s2 ← mSign g (vadd t Lam[yj]!) lo hi
                  if s1 > 0 && s2 > 0 then
                    let st := (xi, yj, D2)
                    if !seen.contains st then
                      seen := seen.insert st
                      order := order.push st
              if order.size > cap then ok := false
          if ok then
            match best with
            | none => best := some order
            | some b => if order.size < b.size then best := some order
    match best with
    | none => return "no closed class within cap (lift infinite or reaches coincidence)"
    | some T =>
      let mut fib : Std.HashMap (Nat × Nat × Array Int) Nat := {}
      let Dz : Nat := Lam.foldl (fun acc v => v.foldl (fun a q => Nat.lcm a q.den) acc) 1
      for (x, y, D) in T do
        let key := (x, y, (lamOf D).map fun q => (q * (Dz : Rat)).num)
        fib := fib.insert key (fib.getD key 0 + 1)
      let sizes := fib.toList.map (·.2)
      let mx := sizes.foldl max 0
      let hist := (List.range (mx + 1)).filterMap fun k =>
        let c := (sizes.filter (· == k)).length
        if k > 0 && c > 0 then some s!"{k}x{c}" else none
      return s!"lift={T.size} quotient={fib.size} maxfibre={mx} fibres={String.intercalate "," hist}"

-- usage: --describe FILE [CAP] : for each row, the smallest closed non-coincident class of the Q(beta) pair graph reached
-- from a left seam (x,y,0), written as one Codex `Description` JSON object per line (roles = letters, images = the row,
-- states = (plus letter, minus letter, zero displacement) with every overlapping indexed child and its target state).
def describeLine (imgs : List (List Nat)) (cap : Nat := 3000) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, lo, hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offs : Array (Array Poly) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os : Array Poly := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let Dz : Nat := Lam.foldl (fun acc v => v.foldl (fun a q => Nat.lcm a q.den) acc) 1
    let toZ (v : Poly) : Array Int := v.map fun q => (q * (Dz : Rat)).num
    let mut best : Option (Array (Nat × Nat × Poly)) := none
    for sx in [0:n] do
      for sy in [0:n] do
        if sx != sy then
          let s0 : Nat × Nat × Poly := (sx, sy, vzero d)
          let mut seen : Std.HashSet (Nat × Nat × Array Int) := {}
          seen := seen.insert (sx, sy, toZ (vzero d))
          let mut order : Array (Nat × Nat × Poly) := #[s0]
          let mut head := 0
          let mut ok := true
          while ok && head < order.size do
            let (x, y, t) := order[head]!
            head := head + 1
            if x == y && t.all (· == 0) then
              ok := false
            else
              for i in [0:imgsA[x]!.size] do
                for j in [0:imgsA[y]!.size] do
                  let u := vadd (mulBeta g t) (vsub offs[y]![j]! offs[x]![i]!)
                  let xi := imgsA[x]![i]!
                  let yj := imgsA[y]![j]!
                  let s1 ← mSign g (vsub Lam[xi]! u) lo hi
                  let s2 ← mSign g (vadd u Lam[yj]!) lo hi
                  if s1 > 0 && s2 > 0 then
                    let k := (xi, yj, toZ u)
                    if !seen.contains k then
                      seen := seen.insert k
                      order := order.push (xi, yj, u)
              if order.size > cap then ok := false
          if ok then
            match best with
            | none => best := some order
            | some b => if order.size < b.size then best := some order
    match best with
    | none => return "no closed class within cap"
    | some T =>
      let mut ids : Std.HashMap (Nat × Nat × Array Int) Nat := {}
      for k in [0:T.size] do
        let (x, y, t) := T[k]!
        ids := ids.insert (x, y, toZ t) k
      let mut states : Array String := #[]
      for (x, y, t) in T do
        let mut kids : Array String := #[]
        for i in [0:imgsA[x]!.size] do
          for j in [0:imgsA[y]!.size] do
            let u := vadd (mulBeta g t) (vsub offs[y]![j]! offs[x]![i]!)
            let xi := imgsA[x]![i]!
            let yj := imgsA[y]![j]!
            let s1 ← mSign g (vsub Lam[xi]! u) lo hi
            let s2 ← mSign g (vadd u Lam[yj]!) lo hi
            if s1 > 0 && s2 > 0 then
              let tgt := ids.getD (xi, yj, toZ u) 0
              kids := kids.push s!"\{\"plusIndex\":{i},\"minusIndex\":{j},\"target\":{tgt}}"
        states := states.push s!"\{\"plusImage\":{x},\"minusImage\":{y},\"zeroDisplacement\":{t.all (· == 0)},\"children\":[{String.intercalate "," kids.toList}]}"
      let images := (List.range n).map fun a =>
        s!"\{\"parent\":{a},\"children\":[{String.intercalate "," (imgsA[a]!.toList.map toString)}]}"
      let name := String.intercalate "|" (imgs.map fun w => String.intercalate "," (w.map toString))
      return s!"\{\"name\":\"{name}\",\"roles\":{n},\"images\":[{String.intercalate "," images}],\"states\":[{String.intercalate "," states.toList}]}"

def describeMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, _) := (describeLine imgs ((args.getD 1 "3000").toNat!)).run {}
      out.putStrLn r
      out.flush

def liftFibreMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, _) := (liftFibreLine imgs ((args.getD 1 "3000").toNat!)).run {}
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --twins FILE : for each row and each d | n, 1 < d < n, whether the letters split into blocks of size d such that
-- the images of the letters of a block have equal length, and at every position the d letters are DISTINCT and lie in ONE
-- block (a fibre cover of the quotient substitution on the blocks).  Output: the list of such d, empty if none.
partial def blockPartitions (d : Nat) (rem : List Nat) : List (List (List Nat)) :=
  match rem with
  | [] => [[]]
  | a :: rest =>
    let rec choose (k : Nat) (pool : List Nat) : List (List Nat × List Nat) :=
      match k, pool with
      | 0, _ => [([], pool)]
      | _, [] => []
      | k + 1, x :: xs =>
        (choose k xs).map (fun (c, r) => (x :: c, r)) ++ (choose (k + 1) xs).map (fun (c, r) => (c, x :: r))
    (choose (d - 1) rest).flatMap fun (c, r) =>
      (blockPartitions d r).map fun tail => (a :: c) :: tail

def twinsLine (imgs : List (List Nat)) : String := Id.run do
  let n := imgs.length
  let imgsA := imgs.toArray.map List.toArray
  let mut found : List Nat := []
  for d in [2:n] do
    if n % d == 0 then
      let mut ok := false
      for P in blockPartitions d (List.range n) do
        if !ok then
          let blockOf : Nat → Nat := fun a => (P.findIdx? (·.contains a)).getD 0
          let good := P.all fun b =>
            let L := imgsA[b.head!]!.size
            b.all (fun a => imgsA[a]!.size == L) &&
            (List.range L).all fun pos =>
              let ims := b.map fun a => imgsA[a]![pos]!
              (ims.map blockOf).all (· == blockOf ims.head!) && ims.eraseDups.length == d
          if good then ok := true
      if ok then found := found ++ [d]
  return s!"{found}"

def twinsMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      out.putStrLn s!"{s}\t{twinsLine imgs}"
      out.flush

-- usage: --covers M D [LIST] : twin-fibre covers BY CONSTRUCTION.  For every primitive NON-constant-length substitution tau
-- on M letters with image length <= 2 (up to relabelling), and every assignment of a permutation of S_D to each
-- (letter, position) of tau, build the substitution on M*D letters  (c,k) -> (t, perm_{c,p}(k))_p, keep the primitive ones,
-- and count the distinct classes up to relabelling.  If LIST is given (rows of the machine's NC list), also count how many of
-- the constructed classes occur in it.  No search over images of the big alphabet: the only choices are tau and the voltages.
def relabelFlat (s : Array (Array Nat)) (p : Array Nat) : Array Nat := Id.run do
  let n := s.size
  let mut out : Array (Array Nat) := Array.replicate n #[]
  for a in [0:n] do
    out := out.set! p[a]! (s[a]!.map fun c => p[c]!)
  let mut flat : Array Nat := #[]
  for w in out do
    flat := (flat.push 99) ++ w
  return flat

def lexLtA (a b : Array Nat) : Bool := Id.run do
  let k := min a.size b.size
  for i in [0:k] do
    if a[i]! < b[i]! then return true
    if a[i]! > b[i]! then return false
  return a.size < b.size

def canonFlatA (s : Array (Array Nat)) (perms : Array (Array Nat)) : Array Nat :=
  perms.foldl (fun best p => let f := relabelFlat s p; if lexLtA f best then f else best) (relabelFlat s perms[0]!)

def coversMain (args : List String) : IO Unit := do
  let m := (args[0]?.bind String.toNat?).getD 2
  let d := (args[1]?.bind String.toNat?).getD 2
  let out ← IO.getStdout
  let n := m * d
  let permsN : Array (Array Nat) := ((designPermsAux n (List.range n)).map List.toArray).toArray
  let permsM : Array (Array Nat) := ((designPermsAux m (List.range m)).map List.toArray).toArray
  let permsD : Array (Array Nat) := ((designPermsAux d (List.range d)).map List.toArray).toArray
  -- optional list of NC rows, canonicalised
  let mut listSet : Std.HashSet (Array Nat) := {}
  let hasList := args.length > 2
  if hasList then
    let txt ← IO.FS.readFile args[2]!
    for line in txt.splitOn "\n" do
      let s := line.trimAscii.toString
      if s != "" then
        let imgs := ((s.splitOn "|").map fun w => ((w.splitOn ",").map String.toNat!).toArray).toArray
        listSet := listSet.insert (canonFlatA imgs permsN)
  -- all tau: each letter an image of length 1 or 2
  let words : Array (Array Nat) :=
    ((List.range m).map fun c => #[c]).toArray ++
    ((List.range m).flatMap fun a => (List.range m).map fun b => #[a, b]).toArray
  let mut taus : Array (Array (Array Nat)) := #[#[]]
  for _ in [0:m] do
    taus := taus.flatMap fun t => words.map fun w => t.push w
  let mut nTau := 0
  let mut nLift := 0
  let mut seenSigma : Std.HashSet (Array Nat) := {}
  let mut classes : Std.HashSet (Array Nat) := {}
  for tau in taus do
    let lens := tau.map (·.size)
    let nonConst := !(lens.all (· == lens[0]!))
    if nonConst && primitiveImgs tau then
      -- tau canonical under relabelling of the M letters
      let tf := relabelFlat tau permsM[0]!
      let isCanon := permsM.all fun p => !(lexLtA (relabelFlat tau p) tf)
      if isCanon then
        nTau := nTau + 1
        -- positions
        let mut posIdx : Array (Array Nat) := #[]
        let mut np := 0
        for c in [0:m] do
          posIdx := posIdx.push ((List.range tau[c]!.size).map (fun q => np + q)).toArray
          np := np + tau[c]!.size
        let base := permsD.size
        let mut idx : Array Nat := Array.replicate np 0
        let mut done := false
        while !done do
          -- build sigma
          let mut sigma : Array (Array Nat) := Array.replicate n #[]
          for c in [0:m] do
            for k in [0:d] do
              let w : Array Nat := (List.range tau[c]!.size).toArray.map fun q =>
                tau[c]![q]! * d + (permsD[idx[posIdx[c]![q]!]!]!)[k]!
              sigma := sigma.set! (c * d + k) w
          if primitiveImgs sigma then
            nLift := nLift + 1
            let raw := relabelFlat sigma (Array.range n)
            if !seenSigma.contains raw then
              seenSigma := seenSigma.insert raw
              classes := classes.insert (canonFlatA sigma permsN)
          -- odometer
          let mut j := 0
          let mut carry := true
          while carry && j < np do
            if idx[j]! + 1 < base then
              idx := idx.set! j (idx[j]! + 1)
              carry := false
            else
              idx := idx.set! j 0
              j := j + 1
          if carry then done := true
  let inList := if hasList then (classes.toList.filter fun c => listSet.contains c).length else 0
  out.putStrLn (s!"M={m} D={d} n={n}: canonical non-constant primitive tau {nTau}, primitive lifts {nLift}, distinct classes {classes.size}" ++
    (if hasList then s!", in the NC list: {inList}, list members total {listSet.size}" else ""))

-- usage: --wordcovers M N W [LIST] : WORD covers by construction.  A quotient substitution tau on M letters (image length
-- <= 2, up to relabelling) and a recoding pi of the N letters of sigma to nonempty words of length <= W over the M quotient
-- letters; sigma(a) is any factorisation of tau(pi(a)) into at most two words pi(b), b a letter of sigma (so pi o sigma = tau o pi).
-- Keeps the primitive, non-constant-length sigma, counts distinct classes up to relabelling and how many are in LIST.
def wordcoversMain (args : List String) : IO Unit := do
  let m := (args[0]?.bind String.toNat?).getD 2
  let n := (args[1]?.bind String.toNat?).getD 4
  let wmax := (args[2]?.bind String.toNat?).getD 2
  let out ← IO.getStdout
  let permsN : Array (Array Nat) := ((designPermsAux n (List.range n)).map List.toArray).toArray
  let permsM : Array (Array Nat) := ((designPermsAux m (List.range m)).map List.toArray).toArray
  let mut listSet : Std.HashSet (Array Nat) := {}
  let hasList := args.length > 3
  if hasList then
    let txt ← IO.FS.readFile args[3]!
    for line in txt.splitOn "\n" do
      let s := line.trimAscii.toString
      if s != "" then
        let imgs := ((s.splitOn "|").map fun w => ((w.splitOn ",").map String.toNat!).toArray).toArray
        listSet := listSet.insert (canonFlatA imgs permsN)
  -- tau
  let tw : Array (Array Nat) :=
    ((List.range m).map fun c => #[c]).toArray ++
    ((List.range m).flatMap fun a => (List.range m).map fun b => #[a, b]).toArray
  let mut taus : Array (Array (Array Nat)) := #[#[]]
  for _ in [0:m] do
    taus := taus.flatMap fun t => tw.map fun w => t.push w
  -- all pi-words of length 1..wmax over M letters
  let mut pw : Array (Array Nat) := #[]
  let mut layer : Array (Array Nat) := #[#[]]
  for _ in [0:wmax] do
    layer := layer.flatMap fun w => (Array.range m).map fun c => w.push c
    pw := pw ++ layer
  let mut nTau := 0
  let mut seen : Std.HashSet (Array Nat) := {}
  let mut classes : Std.HashSet (Array Nat) := {}
  let mut nSigma := 0
  for tau in taus do
    if primitiveImgs tau then
      let tf := relabelFlat tau permsM[0]!
      if permsM.all (fun p => !(lexLtA (relabelFlat tau p) tf)) then
        nTau := nTau + 1
        let tauWord (w : Array Nat) : Array Nat := w.foldl (fun acc c => acc ++ tau[c]!) #[]
        -- enumerate pi: Array of n words
        -- pi up to relabelling of sigma's letters: words in NONDECREASING index order (every class has such a representative)
        let mut pisIdx : Array (Array Nat) := #[#[]]
        for _ in [0:n] do
          pisIdx := pisIdx.flatMap fun p =>
            let lo := if p.isEmpty then 0 else p.back!
            ((List.range (pw.size - lo)).map fun t => p.push (lo + t)).toArray
        let pis : Array (Array (Array Nat)) := pisIdx.map fun p => p.map fun i => pw[i]!
        for pi in pis do
          -- factorisations of tau(pi(a)) into one or two pi-words
          let mut facs : Array (Array (Array Nat)) := #[]
          let mut ok := true
          for a in [0:n] do
            if ok then
              let target := tauWord pi[a]!
              let mut fs : Array (Array Nat) := #[]
              for b in [0:n] do
                if pi[b]! == target then fs := fs.push #[b]
              for b1 in [0:n] do
                for b2 in [0:n] do
                  if pi[b1]! ++ pi[b2]! == target then fs := fs.push #[b1, b2]
              if fs.isEmpty then ok := false
              facs := facs.push fs
          if ok then
            -- all choices (product), expanded by an odometer
            let sizes := facs.map (·.size)
            let mut idx : Array Nat := Array.replicate n 0
            let mut done := false
            while !done do
              let sigma : Array (Array Nat) := (Array.range n).map fun a => facs[a]![idx[a]!]!
              let lens := sigma.map (·.size)
              if !(lens.all (· == lens[0]!)) && primitiveImgs sigma then
                nSigma := nSigma + 1
                let raw := relabelFlat sigma (Array.range n)
                if !seen.contains raw then
                  seen := seen.insert raw
                  classes := classes.insert (canonFlatA sigma permsN)
              let mut j := 0
              let mut carry := true
              while carry && j < n do
                if idx[j]! + 1 < sizes[j]! then
                  idx := idx.set! j (idx[j]! + 1)
                  carry := false
                else
                  idx := idx.set! j 0
                  j := j + 1
              if carry then done := true
  if args.length > 4 then
    let mut txt := ""
    for f in classes.toList do
      let mut words : Array (Array Nat) := #[]
      for x in f do
        if x == 99 then words := words.push #[] else words := words.modify (words.size - 1) (·.push x)
      txt := txt ++ ("|".intercalate (words.toList.map fun w => ",".intercalate (w.toList.map toString))) ++ "\n"
    IO.FS.writeFile args[4]! txt
  let inList := if hasList then (classes.toList.filter fun c => listSet.contains c).length else 0
  out.putStrLn (s!"M={m} N={n} W={wmax}: canonical primitive tau {nTau}, primitive non-constant sigma {nSigma}, distinct classes {classes.size}" ++
    (if hasList then s!", in the NC list: {inList}, list size {listSet.size}" else ""))

def lifttrapMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (lifttrapLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --potiff FILE : neutral potentials versus traps on the Parikh lift. For every non-Perron factor f of the
-- characteristic polynomial whose roots are 0 or on the unit circle, the rational left kernel of f(M) gives
-- potentials eta; a node (x,y,Delta) has potential (eta(Delta), eta(e_x - e_y - Delta)), zero on the diagonal.
-- Cross-tab over all lifted nodes: trapped (never reaches a Parikh coincidence) versus nonzero potential.
def potiffLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    let mut etas : List (List Rat) := []
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        let c ← mClassify fm
        let nonContr := (f.size == 2 && (f[0]! == 0 || ratAbs f[0]! == 1)) || containsText c "on-circle=" && !containsText c "on-circle=0" || containsText c "ON" || containsText c "contains -1" || (cyc.any fun (_, p) => p == fm)
        if nonContr then
          let F := powM (evalMat f Mq) m
          let rowsT : List (List Rat) := (List.range n).map fun col => (List.range n).map fun r => F[r]![col]!
          etas := etas ++ nullspaceQ rowsT n
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (dl : Array Int) := s!"{x},{y},{dl.toList}"
    let zeroD : Array Int := Array.replicate n 0
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly × Array Int) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b zeroD) nodes.size
          nodes := nodes.push (a, b, vzero d, zeroD)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 20000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t, dl) := nodes[head]!
      head := head + 1
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let dl' := (Array.range n).map fun r => Md[r]! + cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let k := key xi yj dl'
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u, dl')
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"lift > {cap} nodes; potentials {etas.length}"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, _, dl) => x == y && dl.all (· == 0)
    good := reachClosure edges good
    let pot (x y : Nat) (dl : Array Int) : Bool := etas.any fun e =>
      let hs := (List.range n).foldl (fun (s : Rat) (r : Nat) => s + e[r]! * (((dl[r]! : Int)) : Rat)) (0 : Rat)
      hs != 0 || e[x]! - e[y]! - hs != 0
    let mut tp := 0
    let mut tz := 0
    let mut gp := 0
    let mut gz := 0
    for i in [0:nn] do
      let (x, y, _, dl) := nodes[i]!
      let p := pot x y dl
      if good[i]! then
        if p then gp := gp + 1 else gz := gz + 1
      else
        if p then tp := tp + 1 else tz := tz + 1
    return s!"potentials {etas.length}; lift {nn} nodes: trapped&potential {tp}, trapped&zero {tz}, reaching&potential {gp}, reaching&zero {gz}"

def potiffMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (potiffLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --pcover FILE : conjecture P on every trapped class of the (finite) virtual t-graph. Potentials: for EVERY
-- non-Perron factor f of charpoly(M) (multiplicity m), the rational left kernel of f(M)^m; their joint kernel is the
-- Perron invariant subspace, on which Lambda is injective, so every nonzero kernel vector is seen by some eta.
-- A lifted node (x,y,t,Delta) has potential (eta(Delta), eta(e_x - e_y - Delta)), zero on the diagonal. The Parikh
-- lift from the displacement-0 seeds is explored (capped); for each terminal trapped class of the t-graph we report
-- whether some lifted node over it has nonzero potential, and whether some t-node of it has two different lifts.
def pcoverLine (R : Nat) (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    let mut etas : List (List Rat) := []
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        let Fm := powM (evalMat f Mq) m
        let rowsT : List (List Rat) := (List.range n).map fun col => (List.range n).map fun r => Fm[r]![col]!
        etas := etas ++ nullspaceQ rowsT n
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    -- t-graph seeds: every count difference Delta in [-R,R]^n, t = Lambda.Delta (R = 0: displacement 0 only)
    let keyT (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut deltas : List (Array Int) := [Array.replicate n 0]
    for i in [0:n] do
      deltas := deltas.flatMap fun pre => (List.range (2 * R + 1)).map fun (k : Nat) => pre.set! i ((k : Int) - (R : Int))
    let mut tids : Std.HashMap String Nat := {}
    let mut tnodes : Array (Nat × Nat × Poly) := #[]
    let mut seedL : Array (Nat × Nat × Poly × Array Int) := #[]
    for dl in deltas do
      let t := (Array.range n).foldl (fun s r => vadd s (Lam[r]!.map (· * ((dl[r]! : Int) : Rat)))) (vzero d)
      for a in [0:n] do
        for b in [0:n] do
          if !(a == b && dl.all (· == 0)) && (← valid a b t) then
            seedL := seedL.push (a, b, t, dl)
            if !tids.contains (keyT a b t) then
              tids := tids.insert (keyT a b t) tnodes.size
              tnodes := tnodes.push (a, b, t)
    let mut tedges : Array (Array Nat) := #[]
    let mut head := 0
    while head < tnodes.size && tnodes.size ≤ 20000 do
      let (x, y, t) := tnodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := keyT xi yj u
            let existing := tids[k]?
            let tgt := existing.getD tnodes.size
            if existing.isNone then
              tids := tids.insert k tnodes.size
              tnodes := tnodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      tedges := tedges.push es
    if tnodes.size > 20000 then return "t-graph too large"
    let nt := tnodes.size
    let mut good : Array Bool := tnodes.map fun (x, y, t) => x == y && vIsZero t
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nt] do
        if !good[i]! && (tedges[i]!).any (fun j => good[j]!) then
          good := good.set! i true
          changed := true
    let bad := (List.range nt).filter fun i => !good[i]!
    if bad.isEmpty then return "no trapped t-node"
    let mut reach : Array (Array Bool) := Array.replicate nt #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nt false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in tedges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let mut classOf : Array Nat := Array.replicate nt 1000000
    let mut nClasses := 0
    for s0 in terminal do
      if classOf[s0]! == 1000000 then
        for w in terminal do
          if (reach[s0]!)[w]! && (reach[w]!)[s0]! then classOf := classOf.set! w nClasses
        nClasses := nClasses + 1
    -- Parikh lift from the seeds, capped
    let keyL (x y : Nat) (dl : Array Int) := s!"{x},{y},{dl.toList}"
    let zeroD : Array Int := Array.replicate n 0
    let mut lids : Std.HashSet String := {}
    let mut queue : Array (Nat × Nat × Poly × Array Int) := #[]
    for (a, b, t, dl0) in seedL do
      if !lids.contains (keyL a b dl0) then
        lids := lids.insert (keyL a b dl0)
        queue := queue.push (a, b, t, dl0)
    let mut firstLift : Array (Option (Array Int)) := Array.replicate nt none
    let mut potFound : Array Bool := Array.replicate nClasses false
    let mut holo : Array Bool := Array.replicate nClasses false
    let pot (x y : Nat) (dl : Array Int) : Bool := etas.any fun e =>
      let hs := (List.range n).foldl (fun (s : Rat) (r : Nat) => s + e[r]! * (((dl[r]! : Int)) : Rat)) (0 : Rat)
      hs != 0 || e[x]! - e[y]! - hs != 0
    let cap := 100000
    let mut lhead := 0
    while lhead < queue.size && queue.size ≤ cap && !(potFound.all id) do
      let (x, y, t, dl) := queue[lhead]!
      lhead := lhead + 1
      match tids[keyT x y t]? with
      | none => pure ()
      | some ti =>
        let c := classOf[ti]!
        if c != 1000000 then
          if pot x y dl then potFound := potFound.set! c true
          match firstLift[ti]! with
          | none => firstLift := firstLift.set! ti (some dl)
          | some d0 => if d0 != dl then holo := holo.set! c true
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let dl' := (Array.range n).map fun r => Md[r]! + cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let k := keyL xi yj dl'
            if !lids.contains k then
              lids := lids.insert k
              queue := queue.push (xi, yj, u, dl')
    let closed := lhead ≥ queue.size
    let covered := (potFound.toList.filter id).length
    return s!"potentials {etas.length}; trapped t-classes {nClasses}; with a nonzero-potential lifted node {covered}; with holonomy {(holo.toList.filter id).length}; lift {if closed then "closed" else "capped"} at {queue.size}"

def pcoverMain (args : List String) : IO Unit := do
  let R := args[0]!.toNat!
  let txt ← IO.FS.readFile args[1]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (pcoverLine R imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --syms FILE : order of the letter-symmetry group (permutations commuting with sigma) of the substitution
-- and of its 2- and 3-block presentations
def symsMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let mut parts : List String := []
      for k in [1:4] do
        let pres? : Option (List (List Nat)) :=
          if k == 1 then some imgs else (wordContextModel? imgs k).map fun mdl => mdl.images.toList.map (·.toList)
        match pres? with
        | none => parts := parts ++ [s!"{k}-block: none"]
        | some im =>
          if im.length > 24 then parts := parts ++ [s!"{k}-block: {im.length} letters (skipped)"]
          else parts := parts ++ [s!"{k}-block: {im.length} letters, symmetry order {(autPerms im).length}"]
      out.putStrLn s!"{s}\t{"; ".intercalate parts}"
      out.flush

-- usage: --modp FILE : does the Perron polynomial g, reduced mod a prime p, divide the product E of the other
-- factors of the characteristic polynomial mod p? Only primes dividing the resultant Res(g, E) can work; we test
-- every prime up to |Res| (and report the primes that work).
def polyModP (f : Poly) (p : Nat) : Array Int :=
  let r := f.map fun c => (((c.num % (p : Int)) + (p : Int)) % (p : Int))
  Id.run do
    let mut a := r
    while a.size > 0 && a.back! == 0 do a := a.pop
    return a

def modInv (a p : Nat) : Nat := Id.run do
  for x in [1:p] do
    if (a * x) % p == 1 then return x
  return 0

-- remainder of a by b over F_p (b nonzero)
def remModP (a b : Array Int) (p : Nat) : Array Int := Id.run do
  let P : Int := p
  let mut r := a
  let lc := b.back!
  let inv : Int := modInv (lc.toNat) p
  while r.size ≥ b.size && r.size > 0 do
    let k := r.size - b.size
    let c := (r.back! * inv) % P
    r := (Array.range r.size).map fun i =>
      if i ≥ k then (((r[i]! - c * b[i-k]!) % P) + P) % P else r[i]!
    while r.size > 0 && r.back! == 0 do r := r.pop
  return r

def modpLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, _, _, _) =>
    let (cp, facts) ← mFacts imgs
    -- integer monic Perron factor and the product of the others
    let mut gi : Poly := #[]
    let mut E : Poly := #[1]
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      if fm == g && gi.size == 0 then
        gi := fm
        for _ in [1:m] do E := pmul E fm
      else
        for _ in [0:m] do E := pmul E fm
    if E.size ≤ 1 then return "irreducible (no other factor)"
    let _ := cp
    -- resultant up to sign via the norm of E at the roots of g: det of E(C_g), C_g companion of g
    let d := gi.size - 1
    let C : Mat := (Array.range d).map fun i => (Array.range d).map fun j =>
      if j == d - 1 then -(gi[i]!) else if i == j + 1 then 1 else 0
    let res := ratAbs (detQ (evalMat E C))
    let R := res.num.natAbs
    if R == 0 then return "common factor over Q (resultant 0)"
    let disc := ratAbs (detQ (evalMat (pderiv gi) C))
    let D := disc.num.natAbs
    let mut primes : List Nat := []
    let mut rr := R
    let mut q := 2
    while rr > 1 && q * q ≤ rr do
      if rr % q == 0 then
        primes := primes ++ [q]
        while rr % q == 0 do rr := rr / q
      q := q + 1
    if rr > 1 then primes := primes ++ [rr]
    let unram := primes.filter fun p => D % p != 0
    let mut full : List Nat := []
    for p in primes do
      let gp := polyModP gi p
      let ep := polyModP E p
      if gp.size == gi.size && (remModP ep gp p).size == 0 then
        let mut k := 1
        let mut gk : Poly := gi
        let mut go := true
        while go && k < 6 do
          gk := pmul gk gi
          let gkp := polyModP gk p
          if (remModP ep gkp p).size == 0 then k := k + 1 else go := false
        full := full ++ [p * 100 + k]
    return s!"resultant {R}; disc {D}; primes {primes}; unramified shared primes {unram}; full-division primes (p*100+multiplicity) {full}"

def modpMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (modpLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --polymats L FILE : every primitive 4-letter incidence matrix with column sums 1..L whose characteristic
-- polynomial (coefficient list, low to high, as printed by --run-list) is in FILE; printed as the substitution
-- with each image's letters in increasing order, followed by the polynomial
def polymatsMain (args : List String) : IO Unit := do
  let L := args[0]!.toNat!
  let txt ← IO.FS.readFile args[1]!
  let targets : List String := (txt.splitOn "\n").filterMap fun l => let s := l.trimAscii.toString; if s == "" then none else some s
  let n := 4
  let mut cols : Array (Array Nat) := #[]
  for a in [0:L+1] do
    for b in [0:L+1] do
      for c in [0:L+1] do
        for d in [0:L+1] do
          if a + b + c + d ≥ 1 && a + b + c + d ≤ L then cols := cols.push #[a, b, c, d]
  -- trace target per polynomial: coefficient of x^3 is -trace
  let traces : List Int := targets.map fun t => -(((t.replace "[" "").replace "]" "").splitOn ",")[3]!.trimAscii.toString.toInt!
  let out ← IO.getStdout
  let mut found := 0
  for c0 in cols do
    for c1 in cols do
      let t01 : Int := c0[0]! + c1[1]!
      if traces.any (fun t => t01 ≤ t) then
        for c2 in cols do
          let t012 : Int := t01 + c2[2]!
          if traces.any (fun t => t012 ≤ t) then
            for c3 in cols do
              let tr : Int := t012 + c3[3]!
              if traces.contains tr then
                let cs := #[c0, c1, c2, c3]
                let M : Mat := (Array.range n).map fun i => (Array.range n).map fun j => (((cs[j]!)[i]! : Nat) : Rat)
                let cp := charpoly M
                let key := reprStr (cp.toList.map fun q => q.num)
                let keyS := "[" ++ ", ".intercalate (cp.toList.map fun q => toString q.num) ++ "]"
                let _ := key
                if targets.contains keyS && primitive M then
                  let imgs := (Array.range n).map fun j => ((List.range n).flatMap fun a => List.replicate (cs[j]!)[a]! a)
                  out.putStrLn s!"{keyOf imgs.toList}\t{keyS}"
                  found := found + 1
  (← IO.getStderr).putStrLn s!"polymats L<={L}: {found} matrices"

-- usage: --trapsource FILE : classify every closed trapped class of the virtual t-graph (left- and right-aligned
-- seeds) by its SOURCE and REALISATION. For each non-Perron factor f of charpoly(M) (multiplicity m) the left kernel
-- of f(M)^m gives potentials; a class is attributed to the factors whose potential is nonzero on some lifted node of
-- the class. Each factor's relation to the Perron polynomial g: FULL (g | f mod some prime), PARTIAL (a common root
-- mod some prime only), UNIT (resultant +-1). A class is realised if one of its nodes is a node of the actual
-- (language) overlap graph.
def factorRelation (g f : Poly) : String :=
  let d := g.size - 1
  let C : Mat := (Array.range d).map fun i => (Array.range d).map fun j =>
    if j == d - 1 then -(g[i]!) else if i == j + 1 then 1 else 0
  let R := (ratAbs (detQ (evalMat f C))).num.natAbs
  if R == 0 then "COMMON" else if R == 1 then "UNIT" else Id.run do
    let mut rr := R
    let mut primes : List Nat := []
    let mut q := 2
    while rr > 1 && q * q ≤ rr do
      if rr % q == 0 then
        primes := primes ++ [q]
        while rr % q == 0 do rr := rr / q
      q := q + 1
    if rr > 1 then primes := primes ++ [rr]
    let full := primes.filter fun p =>
      let gp := polyModP g p
      gp.size == g.size && (remModP (polyModP f p) gp p).size == 0
    return if full.isEmpty then s!"PARTIAL{primes}" else s!"FULL{full}"

def trapsourceLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    -- integer Perron polynomial (monic)
    let gi : Poly := g
    let mut fdata : Array (String × List (List Rat)) := #[]
    let mut fpows : Array Poly := #[]
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        let Fm := powM (evalMat f Mq) m
        let rowsT : List (List Rat) := (List.range n).map fun col => (List.range n).map fun r => Fm[r]![col]!
        fdata := fdata.push (s!"({pstr fm})^{m}:{factorRelation gi ((List.range m).foldl (fun acc _ => pmul acc fm) #[1])}", nullspaceQ rowsT n)
        fpows := fpows.push ((List.range m).foldl (fun acc _ => pmul acc fm) #[1])
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let keyT (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    -- t-graph from left- and right-aligned seeds, with the Parikh lift of each seed
    let mut tids : Std.HashMap String Nat := {}
    let mut tnodes : Array (Nat × Nat × Poly) := #[]
    let mut seedL : Array (Nat × Nat × Poly × Array Int) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          for (t, dl) in [(vzero d, Array.replicate n (0 : Int)),
                          (vsub Lam[a]! Lam[b]!, (Array.range n).map fun r => (if r == a then (1 : Int) else 0) - (if r == b then 1 else 0))] do
            if (← valid a b t) then
              seedL := seedL.push (a, b, t, dl)
              if !tids.contains (keyT a b t) then
                tids := tids.insert (keyT a b t) tnodes.size
                tnodes := tnodes.push (a, b, t)
    let mut tedges : Array (Array Nat) := #[]
    let mut head := 0
    while head < tnodes.size && tnodes.size ≤ 20000 do
      let (x, y, t) := tnodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := keyT xi yj u
            let existing := tids[k]?
            let tgt := existing.getD tnodes.size
            if existing.isNone then
              tids := tids.insert k tnodes.size
              tnodes := tnodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      tedges := tedges.push es
    if tnodes.size > 20000 then return "t-graph too large"
    let nt := tnodes.size
    let mut good : Array Bool := tnodes.map fun (x, y, t) => x == y && vIsZero t
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nt] do
        if !good[i]! && (tedges[i]!).any (fun j => good[j]!) then
          good := good.set! i true
          changed := true
    let bad := (List.range nt).filter fun i => !good[i]!
    if bad.isEmpty then return "no trapped node"
    let mut reach : Array (Array Bool) := Array.replicate nt #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nt false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in tedges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let mut classOf : Array Nat := Array.replicate nt 1000000
    let mut nClasses := 0
    for s0 in terminal do
      if classOf[s0]! == 1000000 then
        for w in terminal do
          if (reach[s0]!)[w]! && (reach[w]!)[s0]! then classOf := classOf.set! w nClasses
        nClasses := nClasses + 1
    -- realisation: class meets the actual overlap graph
    let ov ← actualOverlapsM imgs g Lam lo hi
    let mut act : Std.HashSet String := {}
    for (x, y, t) in ov.nodes do act := act.insert (keyT x y t)
    let mut realised : Array Bool := Array.replicate nClasses false
    for i in [0:nt] do
      let c := classOf[i]!
      if c != 1000000 then
        let (x, y, t) := tnodes[i]!
        if act.contains (keyT x y t) then realised := realised.set! c true
    -- Parikh lift, potentials per factor per class
    let keyL (x y : Nat) (dl : Array Int) := s!"{x},{y},{dl.toList}"
    let mut lids : Std.HashSet String := {}
    let mut queue : Array (Nat × Nat × Poly × Array Int) := #[]
    for (a, b, t, dl0) in seedL do
      if !lids.contains (keyL a b dl0) then
        lids := lids.insert (keyL a b dl0)
        queue := queue.push (a, b, t, dl0)
    let nf := fdata.size
    let mut carry : Array (Array Bool) := Array.replicate nClasses (Array.replicate nf false)
    let mut lhead := 0
    while lhead < queue.size && queue.size ≤ 60000 do
      let (x, y, t, dl) := queue[lhead]!
      lhead := lhead + 1
      match tids[keyT x y t]? with
      | none => pure ()
      | some ti =>
        let c := classOf[ti]!
        if c != 1000000 then
          for fi in [0:nf] do
            let nz := (fdata[fi]!).2.any fun e =>
              let hs := (List.range n).foldl (fun (s : Rat) (r : Nat) => s + e[r]! * (((dl[r]! : Int)) : Rat)) (0 : Rat)
              hs != 0 || e[x]! - e[y]! - hs != 0
            if nz then carry := carry.set! c ((carry[c]!).set! fi true)
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let dl' := (Array.range n).map fun r => Md[r]! + cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let k := keyL xi yj dl'
            if !lids.contains k then
              lids := lids.insert k
              queue := queue.push (xi, yj, u, dl')
    let mut report : List String := []
    for c in [0:nClasses] do
      let size := (List.range nt).filter (fun i => classOf[i]! == c) |>.length
      let srcs := (List.range nf).filter (fun fi => (carry[c]!)[fi]!) |>.map fun fi => (fdata[fi]!).1
      let carrying := (List.range nf).filter (fun fi => (carry[c]!)[fi]!)
      let prodAll : Poly := carrying.foldl (fun acc fi => pmul acc fpows[fi]!) #[1]
      let relMix := if carrying.isEmpty then "NONE" else factorRelation gi prodAll
      -- smallest number of carrying channels whose product contains a full copy
      let subsets : List (List Nat) := (List.range (1 <<< carrying.length)).map fun mask =>
        (List.range carrying.length).filter (fun i => (mask >>> i) &&& 1 == 1) |>.map fun i => carrying[i]!
      let fullSizes := subsets.filter (fun sub => !sub.isEmpty && (factorRelation gi (sub.foldl (fun acc fi => pmul acc fpows[fi]!) #[1])).startsWith "FULL") |>.map List.length
      let minFull := fullSizes.foldl min 1000
      let mix := if carrying.isEmpty then "no-colour" else if minFull == 1 then "FULL-primary" else if minFull < 1000 then s!"FULL-mix{minFull}" else (if relMix.startsWith "UNIT" then "UNIT-mix" else "PARTIAL-mix")
      let kind := if srcs.any (fun s => containsText s ":FULL") then "BADROOT" else if srcs.isEmpty then "NOPOTENTIAL" else "OTHER"
      report := report ++ [s!"[{mix} {if realised[c]! then "REALISED" else "virtual"} channels {carrying.length} size {size} sources {srcs}]"]
    return s!"classes {nClasses} {report}"

def trapsourceMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (trapsourceLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

/-! ## The machine in action coordinates (factor-resolved overlap graph)

`chi_M = prod f_k^(m_k)` (Perron factor g among them). `Q^n` splits into the M-invariant pieces
`V_k = ker f_k(M)^(m_k)`; the integer lattices `L_k = V_k ∩ Z^n` are computed exactly by integer column reduction.
`G = Z^n / ⊕ L_k` is the finite gluing group. A lifted node `(x, y, Delta)` has action coordinates `y` with
`S y = Delta` (S = the L_k bases side by side): the Perron block drives the geometry (validity depends only on
`t = Lambda . Delta`, and Lambda kills every other block), the other blocks are passengers, and `y mod 1` is the
node's element of G. A Parikh coincidence has `y = 0`. -/

-- integer kernel lattice {x in Z^n : F x = 0} by column operations on [F ; I]
def intKernel (F : Array (Array Int)) (n : Nat) : Array (Array Int) := Id.run do
  let m := F.size
  let mut cols : Array (Array Int) := (Array.range n).map fun j =>
    ((Array.range m).map fun i => F[i]![j]!) ++ (Array.range n).map fun r => if r == j then (1 : Int) else 0
  let mut k := 0
  for i in [0:m] do
    let mut go := true
    while go do
      let nz := (List.range n).filter fun c => c ≥ k && (cols[c]!)[i]! != 0
      if nz.length ≤ 1 then
        go := false
        match nz with
        | [c] =>
          let tmp := cols[k]!
          cols := cols.set! k cols[c]!
          cols := cols.set! c tmp
          k := k + 1
        | _ => pure ()
      else
        let p := nz.foldl (fun b c => if ((cols[c]!)[i]!).natAbs < ((cols[b]!)[i]!).natAbs then c else b) nz.head!
        for c in nz do
          if c != p then
            let q := (cols[c]!)[i]! / (cols[p]!)[i]!
            cols := cols.set! c ((Array.range (m + n)).map fun r => (cols[c]!)[r]! - q * (cols[p]!)[r]!)
  return (cols.extract k n).map fun col => col.extract m (m + n)

def actionLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    -- factor blocks: name, relation to g, integer lattice basis
    let mut blocks : Array (String × String × Array (Array Int)) := #[]
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      let Fm := powM (evalMat f Mq) m
      let FI : Array (Array Int) := Fm.map fun r => r.map fun q => q.num
      let basis := intKernel FI n
      let rel := if fm == g then "PERRON" else factorRelation g ((List.range m).foldl (fun acc _ => pmul acc fm) #[1])
      blocks := blocks.push (s!"({pstr fm})^{m}", rel, basis)
    let Scols : Array (Array Int) := blocks.foldl (fun acc (_, _, b) => acc ++ b) #[]
    if Scols.size != n then return s!"decomposition rank {Scols.size} != {n}"
    let S : Mat := (Array.range n).map fun i => (Array.range n).map fun j => (((Scols[j]!)[i]! : Int) : Rat)
    let Gord := (ratAbs (detQ S)).num.natAbs
    let some Sinv := invQ S | return "S not invertible"
    let blockStart : Array Nat := Id.run do
      let mut acc := #[]
      let mut s := 0
      for (_, _, b) in blocks do
        acc := acc.push s
        s := s + b.size
      return acc
    let coords (dl : Array Int) : Array Rat := (Array.range n).map fun i =>
      (List.range n).foldl (fun (s : Rat) j => s + Sinv[i]![j]! * (((dl[j]! : Int)) : Rat)) (0 : Rat)
    let gKey (y : Array Rat) : String := reprStr (y.toList.map fun q => q - (q.floor : Rat))
    let blockNZ (y : Array Rat) (k : Nat) : Bool :=
      (List.range (blocks[k]!).2.2.size).any fun r => y[blockStart[k]! + r]! != 0
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let keyT (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    -- finite t-graph from left- and right-aligned seeds; its closed trapped classes
    let mut tids : Std.HashMap String Nat := {}
    let mut tnodes : Array (Nat × Nat × Poly) := #[]
    let mut seedL : Array (Nat × Nat × Poly × Array Int) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          for (t, dl) in [(vzero d, Array.replicate n (0 : Int)),
                          (vsub Lam[a]! Lam[b]!, (Array.range n).map fun r => (if r == a then (1 : Int) else 0) - (if r == b then 1 else 0))] do
            if (← valid a b t) then
              seedL := seedL.push (a, b, t, dl)
              if !tids.contains (keyT a b t) then
                tids := tids.insert (keyT a b t) tnodes.size
                tnodes := tnodes.push (a, b, t)
    let mut tedges : Array (Array Nat) := #[]
    let mut head := 0
    while head < tnodes.size && tnodes.size ≤ 20000 do
      let (x, y, t) := tnodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := keyT xi yj u
            let existing := tids[k]?
            let tgt := existing.getD tnodes.size
            if existing.isNone then
              tids := tids.insert k tnodes.size
              tnodes := tnodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      tedges := tedges.push es
    if tnodes.size > 20000 then return "t-graph too large"
    let nt := tnodes.size
    let mut good : Array Bool := tnodes.map fun (x, y, t) => x == y && vIsZero t
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nt] do
        if !good[i]! && (tedges[i]!).any (fun j => good[j]!) then
          good := good.set! i true
          changed := true
    let bad := (List.range nt).filter fun i => !good[i]!
    let blockText := ", ".intercalate (blocks.toList.map fun (nm, rel, b) => s!"{nm}:{rel}:rank{b.size}")
    if bad.isEmpty then return s!"G order {Gord}; blocks [{blockText}]; no trapped node"
    let mut reach : Array (Array Bool) := Array.replicate nt #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nt false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in tedges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let mut classOf : Array Nat := Array.replicate nt 1000000
    let mut nClasses := 0
    for s0 in terminal do
      if classOf[s0]! == 1000000 then
        for w in terminal do
          if (reach[s0]!)[w]! && (reach[w]!)[s0]! then classOf := classOf.set! w nClasses
        nClasses := nClasses + 1
    let ov ← actualOverlapsM imgs g Lam lo hi
    let mut act : Std.HashSet String := {}
    for (x, y, t) in ov.nodes do act := act.insert (keyT x y t)
    let mut realised : Array Bool := Array.replicate nClasses false
    for i in [0:nt] do
      let c := classOf[i]!
      if c != 1000000 then
        let (x, y, t) := tnodes[i]!
        if act.contains (keyT x y t) then realised := realised.set! c true
    -- Parikh lift in action coordinates
    let nb := blocks.size
    let keyL (x y : Nat) (dl : Array Int) := s!"{x},{y},{dl.toList}"
    let mut lids : Std.HashSet String := {}
    let mut queue : Array (Nat × Nat × Poly × Array Int) := #[]
    for (a, b, t, dl0) in seedL do
      if !lids.contains (keyL a b dl0) then
        lids := lids.insert (keyL a b dl0)
        queue := queue.push (a, b, t, dl0)
    let mut gTrace : Array (Std.HashSet String) := Array.replicate nClasses {}
    let mut zeroG : Array Nat := Array.replicate nClasses 0
    let mut passAtZeroG : Array (Array Bool) := Array.replicate nClasses (Array.replicate nb false)
    let mut passAny : Array (Array Bool) := Array.replicate nClasses (Array.replicate nb false)
    let mut edgeAct : Array (Array Nat) := Array.replicate nClasses (Array.replicate nb 0)
    let mut edgeTot : Array Nat := Array.replicate nClasses 0
    let kP : Nat := ((List.range blocks.size).find? fun k => (blocks[k]!).2.1 == "PERRON").getD 0
    let mut wouldBe : Array Nat := Array.replicate nClasses 0
    let mut wbPairs : Array (Std.HashSet String) := Array.replicate nClasses {}
    let mut wbPass : Array (Std.HashSet String) := Array.replicate nClasses {}
    let mut wbEvents : Array (Std.HashSet String) := Array.replicate nClasses {}
    let mut lhead := 0
    let cap := 4000
    while lhead < queue.size && queue.size ≤ cap do
      let (x, y, t, dl) := queue[lhead]!
      lhead := lhead + 1
      let cls := match tids[keyT x y t]? with
        | some ti => classOf[ti]!
        | none => 1000000
      if cls != 1000000 then
        -- start vector Delta and end vector e_x - e_y - Delta, both in action coordinates
        let yv := coords dl
        let ev : Array Int := (Array.range n).map fun r => (if r == x then (1 : Int) else 0) - (if r == y then 1 else 0) - dl[r]!
        let ye := coords ev
        let gk := gKey yv ++ "/" ++ gKey ye
        gTrace := gTrace.set! cls ((gTrace[cls]!).insert gk)
        let isZeroG := yv.all (fun q => q.den == 1) && ye.all (fun q => q.den == 1)
        if isZeroG then zeroG := zeroG.set! cls (zeroG[cls]! + 1)
        for k in [0:nb] do
          if (blocks[k]!).2.1 != "PERRON" && (blockNZ yv k || blockNZ ye k) then
            passAny := passAny.set! cls ((passAny[cls]!).set! k true)
            if isZeroG then passAtZeroG := passAtZeroG.set! cls ((passAtZeroG[cls]!).set! k true)
        -- would-be coincidence: start and end vectors have zero Perron component (only passengers differ)
        if !blockNZ yv kP && !blockNZ ye kP && x != y then
          wouldBe := wouldBe.set! cls (wouldBe[cls]! + 1)
          wbPairs := wbPairs.set! cls ((wbPairs[cls]!).insert s!"({x},{y})")
          let pv := (List.range nb).filter (fun k => k != kP) |>.map fun k =>
            let st := blockStart[k]!
            let sz := (blocks[k]!).2.2.size
            s!"{(blocks[k]!).1}:start{(List.range sz).map fun r => ratS yv[st+r]!}end{(List.range sz).map fun r => ratS ye[st+r]!}"
          if (wbPass[cls]!).size < 4 then wbPass := wbPass.set! cls ((wbPass[cls]!).insert (", ".intercalate pv))
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let inc : Array Int := (Array.range n).map fun r => cnt[y]![j]![r]! - cnt[x]![i]![r]!
            if cls != 1000000 then
              let yi := coords inc
              edgeTot := edgeTot.set! cls (edgeTot[cls]! + 1)
              for k in [0:nb] do
                if blockNZ yi k then edgeAct := edgeAct.set! cls ((edgeAct[cls]!).set! k ((edgeAct[cls]!)[k]! + 1))
            if cls != 1000000 && xi != yj then
              let dlc := (Array.range n).map fun r => Md[r]! + inc[r]!
              let yc := coords dlc
              let evc : Array Int := (Array.range n).map fun r => (if r == xi then (1 : Int) else 0) - (if r == yj then 1 else 0) - dlc[r]!
              let yce := coords evc
              if !blockNZ yc kP && !blockNZ yce kP && (wbEvents[cls]!).size < 6 then
                wbEvents := wbEvents.set! cls ((wbEvents[cls]!).insert s!"({x},{y}) child [{i},{j}] -> ({xi},{yj})")
            let dl' := (Array.range n).map fun r => Md[r]! + inc[r]!
            let k := keyL xi yj dl'
            if !lids.contains k then
              lids := lids.insert k
              queue := queue.push (xi, yj, u, dl')
    let closed := lhead ≥ queue.size
    let mut report : List String := []
    for c in [0:nClasses] do
      let size := (List.range nt).filter (fun i => classOf[i]! == c) |>.length
      let names (sel : Array Bool) : List String := (List.range nb).filter (fun k => sel[k]!) |>.map fun k =>
        s!"{(blocks[k]!).1}:{(blocks[k]!).2.1}"
      let kind :=
        if zeroG[c]! == 0 then "GLUING-OBSTRUCTION"
        else if (passAtZeroG[c]!).any id then "PASSENGER-OBSTRUCTION"
        else "PERRON-ONLY"
      let acts := (List.range nb).map fun k => s!"{(blocks[k]!).1}:{(edgeAct[c]!)[k]!}/{edgeTot[c]!}"
      report := report ++ [s!"[{kind} {if realised[c]! then "REALISED" else "virtual"} size {size} G-classes visited {(gTrace[c]!).size}/{Gord} zero-G nodes {zeroG[c]!}; passengers nonzero {names (passAny[c]!)}; passengers nonzero at zero-G {names (passAtZeroG[c]!)}; edge action {acts}; would-be coincidences {wouldBe[c]!} pairs {(wbPairs[c]!).toList} passengers there {(wbPass[c]!).toList} events {(wbEvents[c]!).toList}]"]
    return s!"G order {Gord}; blocks [{blockText}]; lift {if closed then "closed" else "capped"} {queue.size}; classes {nClasses} {report}"

def actionMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (actionLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- Claude, 2026-11-13. usage: --gcount FILE [CAP] : exact occupancy of the gluing group. G = Z^n / (+) L_k as in --action
-- (L_k the integer lattices of the factors of chi_M, computed from the row's own matrix). Nodes are (x, y, t, gamma) with
-- t = Lambda.D the geometric offset and gamma the class of the formal offset D in G; gamma' = M gamma + class(prefix
-- difference) is well defined, so this graph is finite whenever the geometric one is. Seeds: both seams of every ordered
-- pair of distinct letters. Coincidence: x = y and t = 0 (then gamma = 0 necessarily). Reported, all exact counts:
-- |G|; nodes; elements of G occupied by all nodes; by same-letter nodes; by trapped nodes (reach no coincidence);
-- number of trapped nodes; number of nodes with gamma = 0.
def gcountLine (cap : Nat) (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let (_, facts) ← mFacts imgs
    let mut Scols : Array (Array Int) := #[]
    for (f, m) in facts do
      let Fm := powM (evalMat f Mq) m
      let FI : Array (Array Int) := Fm.map fun r => r.map fun q => q.num
      Scols := Scols ++ intKernel FI n
    if Scols.size != n then return s!"decomposition rank {Scols.size} != {n}"
    let S : Mat := (Array.range n).map fun i => (Array.range n).map fun j => (((Scols[j]!)[i]! : Int) : Rat)
    let Gord := (ratAbs (detQ S)).num.natAbs
    let some Sinv := invQ S | return "S not invertible"
    let gKey (dl : Array Int) : String :=
      reprStr ((List.range n).map fun i =>
        let q := (List.range n).foldl (fun (s : Rat) j => s + Sinv[i]![j]! * (((dl[j]! : Int)) : Rat)) (0 : Rat)
        q - (q.floor : Rat))
    let lam (D : Array Int) : Poly := Id.run do
      let mut t := vzero d
      for i in [0:n] do
        if D[i]! != 0 then t := vadd t (Lam[i]!.map (fun q => q * ((D[i]! : Int) : Rat)))
      return t
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let zeroD : Array Int := Array.replicate n 0
    let unitD (a : Nat) : Array Int := zeroD.set! a 1
    let addD (u v : Array Int) : Array Int := (Array.range n).map fun i => u[i]! + v[i]!
    let subD (u v : Array Int) : Array Int := (Array.range n).map fun i => u[i]! - v[i]!
    let prefixes : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut p := zeroD
      let mut os := #[]
      for a in w do
        os := os.push p
        p := addD p (unitD a)
      return os
    let full : Array (Array Int) := imgsA.map fun w => w.foldl (fun p a => addD p (unitD a)) zeroD
    let act (D : Array Int) : Array Int := Id.run do
      let mut r := zeroD
      for i in [0:n] do
        if D[i]! != 0 then r := addD r (full[i]!.map (· * D[i]!))
      return r
    let zeroG := gKey zeroD
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Array Int × String × Bool) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          for D in #[zeroD, subD (unitD a) (unitD b)] do
            let t := lam D
            if (← valid a b t) then
              let gk := gKey D
              let k := s!"{a},{b},{vecS t},{gk}"
              if !ids.contains k then
                ids := ids.insert k nodes.size
                nodes := nodes.push (a,b,D,gk,false)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, D, _, _) := nodes[head]!
      head := head + 1
      let MD := act D
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let D2 := subD (addD MD prefixes[y]![j]!) prefixes[x]![i]!
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          let t2 := lam D2
          if (← valid xi yj t2) then
            let gk := gKey D2
            let k := s!"{xi},{yj},{vecS t2},{gk}"
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi,yj,D2,gk, xi == yj && vIsZero t2)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"G {Gord} nodes>{cap}: cap"
    let mut good : Array Bool := nodes.map fun (_, _, _, _, co) => co
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nodes.size] do
        if !good[i]! && (edges[i]!).any (fun j => good[j]!) then
          good := good.set! i true
          changed := true
    let distinct (sel : Nat → Bool) : Nat := Id.run do
      let mut seen : Std.HashSet String := {}
      for i in [0:nodes.size] do
        if sel i then seen := seen.insert nodes[i]!.2.2.2.1
      return seen.size
    let trapped := ((Array.range nodes.size).filter fun i => !good[i]!).size
    let zeroNodes := ((Array.range nodes.size).filter fun i => nodes[i]!.2.2.2.1 == zeroG).size
    return s!"G {Gord} nodes {nodes.size} Gall {distinct fun _ => true} Gsame {distinct fun i => nodes[i]!.1 == nodes[i]!.2.1} Gtrapped {distinct fun i => !good[i]!} trapped {trapped} zeroGnodes {zeroNodes}"

def gcountMain (args : List String) : IO Unit := do
  let cap := (args[1]?.bind String.toNat?).getD 60000
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (gcountLine cap imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --shadow FILE : the bad-root vector. For each prime p at which the Perron polynomial g divides another
-- factor mod p, solve H M = C H (mod p) for H : Z^n -> F_p^d (C = companion of g mod p). Shadows are solutions not
-- vanishing on K = ker Lambda (a real position cannot see them). R = Z-span of the Parikh vectors of return words of
-- the language. Prediction: NC iff some shadow is nonzero on R ∩ K.
def nullspaceModP (A : Array (Array Int)) (cols p : Nat) : Array (Array Int) := Id.run do
  let P : Int := p
  let mut B := A.map fun r => r.map fun v => ((v % P) + P) % P
  let rows := B.size
  let mut piv : Array Nat := #[]
  let mut r := 0
  for c in [0:cols] do
    if r < rows then
      let mut pr := rows
      for i in [r:rows] do
        if pr == rows && (B[i]!)[c]! != 0 then pr := i
      if pr < rows then
        let tmp := B[r]!
        B := B.set! r B[pr]!
        B := B.set! pr tmp
        let inv : Int := modInv ((B[r]!)[c]!).toNat p
        B := B.set! r ((B[r]!).map fun v => (v * inv) % P)
        for i in [0:rows] do
          if i != r && (B[i]!)[c]! != 0 then
            let f := (B[i]!)[c]!
            B := B.set! i ((Array.range cols).map fun j => ((((B[i]!)[j]! - f * (B[r]!)[j]!) % P) + P) % P)
        piv := piv.push c
        r := r + 1
  let mut out : Array (Array Int) := #[]
  for j in [0:cols] do
    if !piv.contains j then
      let mut v : Array Int := Array.replicate cols 0
      v := v.set! j 1
      for (pc, i) in piv.toList.zipIdx do
        v := v.set! pc ((P - (B[i]!)[j]!) % P)
      out := out.push v
  return out


-- usage: --pcharge FILE : the adelic (finite-place) linear carrier. Builds the Parikh lift exactly as --lifttrap. For each
-- closed class C and each prime p < 60 with a root lam of the Perron factor g mod p (lam != 0), solve over F_p for
-- Q(a,b,Delta) = sum_m c_m eta_m(Delta) + h(a) - h(b), eta_m a basis of {eta : eta M = lam eta mod p}, with
-- Q(child) = lam Q(parent) on every class edge. A coincidence has Q = 0 and lam is a unit, so Q != 0 on a node keeps
-- every descendant away from coincidence. Reports the (p, lam) whose charge is nonzero on every node of C.
def pchargeLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let M : Array (Array Int) := (incMat n imgs).map fun r => r.map fun q => q.num
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut pp := vzero d
      let mut os := #[]
      for a in w do
        os := os.push pp
        pp := vadd pp Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (dl : Array Int) := s!"{x},{y},{dl.toList}"
    let zeroD : Array Int := Array.replicate n 0
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly × Array Int) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b zeroD) nodes.size
          nodes := nodes.push (a, b, vzero d, zeroD)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 20000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t, dl) := nodes[head]!
      head := head + 1
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let dl' := (Array.range n).map fun r => Md[r]! + cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let k := key xi yj dl'
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u, dl')
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"lift > {cap} nodes"
    let nn := nodes.size
    let isZ (dl : Array Int) : Bool := dl.all (· == 0)
    let mut good : Array Bool := nodes.map fun (x, y, _, dl) => x == y && isZ dl
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    if bad.isEmpty then return s!"lift {nn} nodes, no Parikh trap"
    let mut reach : Array (Array Bool) := Array.replicate nn #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nn false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in edges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let primes : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
    let mut done : Array Bool := Array.replicate nn false
    let mut report : List String := []
    for s0 in terminal do
      if !done[s0]! then
        let cls := terminal.filter fun w => (reach[s0]!)[w]! && (reach[w]!)[s0]!
        for w in cls do done := done.set! w true
        let inCls : Std.HashSet Nat := cls.foldl (fun s w => s.insert w) {}
        let mut hits : List String := []
        let mut tested : Nat := 0
        -- companion matrix of g (rational), to get g_r = charpoly(C^r): roots beta_i^r
        let Cg : Mat := (Array.range d).map fun i => (Array.range d).map fun j =>
          if j == d - 1 then -(g[i]!) else if i == j + 1 then (1 : Rat) else 0
        for r in [1, 2, 3, 4, 6] do
          let Mr : Array (Array Int) := (List.range (r - 1)).foldl (fun A _ =>
            (Array.range n).map fun i => (Array.range n).map fun j =>
              (List.range n).foldl (fun s l => s + A[i]![l]! * M[l]![j]!) 0) M
          let gr : Poly := if r == 1 then g else charpoly (powM Cg r)
          let mut succ : Array (List Nat) := Array.replicate nn []
          for w in cls do
            let mut cur : List Nat := [w]
            for _ in [0:r] do
              cur := (cur.flatMap fun u => (edges[u]!).toList.filter (inCls.contains ·)).eraseDups
            succ := succ.set! w cur
          for p in primes do
            let P : Int := p
            let gp := polyModP gr p
            let roots : List Nat := (List.range p).filter fun (x : Nat) =>
              x != 0 && ((List.range gp.size).foldl (fun (acc : Int) (i : Nat) => (acc + gp[i]! * ((x : Int) ^ i)) % P) 0) % P == 0
            for lam in roots do
              tested := tested + 1
              let L : Int := lam
              let At : Array (Array Int) := (Array.range n).map fun col => (Array.range n).map fun i =>
                Mr[i]![col]! - (if i == col then L else 0)
              let basis := nullspaceModP At n p
              let k := basis.size
              let ev (e : Array Int) (v : Array Int) : Int :=
                ((List.range n).foldl (fun s i => s + e[i]! * v[i]!) 0 % P + P) % P
              let mut rows : Array (Array Int) := #[]
              for w in cls do
                let (x, y, _, dl) := nodes[w]!
                let Md : Array Int := (Array.range n).map fun i => (List.range n).foldl (fun s c => s + Mr[i]![c]! * dl[c]!) 0
                for c in succ[w]! do
                  let (x', y', _, dl') := nodes[c]!
                  let q : Array Int := (Array.range n).map fun i => dl'[i]! - Md[i]!
                  let hpart : Array Int := (Array.range n).map fun i =>
                    (if i == x' then (1 : Int) else 0) - (if i == y' then 1 else 0)
                      - L * ((if i == x then (1 : Int) else 0) - (if i == y then 1 else 0))
                  rows := rows.push ((basis.map fun e => ev e q) ++ hpart)
              let sols := nullspaceModP rows (k + n) p
              let qOf (sol : Array Int) (w : Nat) : Int :=
                let (x, y, _, dl) := nodes[w]!
                (((List.range k).foldl (fun s m => s + sol[m]! * ev basis[m]! dl) 0 + sol[k + x]! - sol[k + y]!) % P + P) % P
              let full := cls.all fun w => sols.any fun sol => qOf sol w != 0
              if full then hits := hits ++ [s!"r{r}p{p}:lam{lam}(eig{k})"]
        report := report ++ [s!"[size {cls.length} tested {tested} charged {hits.length}: {" ".intercalate hits}]"]
    return s!"lift {nn} nodes, closed classes {report.length} {report}"

def pchargeMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (pchargeLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


/-- Nullspace over Q(beta) (elements: coordinate vectors in 1, beta, ..), exact Gaussian elimination. -/
def nullspaceQB (g : Poly) (A : Array (Array Poly)) (cols : Nat) : Array (Array Poly) := Id.run do
  let d := g.size - 1
  let zero : Poly := vzero d
  let one : Poly := (Array.range d).map fun i => if i == 0 then (1 : Rat) else 0
  let mut B := A
  let rows := B.size
  let mut piv : Array Nat := #[]
  let mut r := 0
  for c in [0:cols] do
    if r < rows then
      let mut pr := rows
      for i in [r:rows] do
        if pr == rows && !vIsZero ((B[i]!)[c]!) then pr := i
      if pr < rows then
        let tmp := B[r]!
        B := B.set! r B[pr]!
        B := B.set! pr tmp
        let inv := (fieldInv? g ((B[r]!)[c]!)).getD one
        B := B.set! r ((B[r]!).map fun v => fieldMul g v inv)
        for i in [0:rows] do
          if i != r && !vIsZero ((B[i]!)[c]!) then
            let f := (B[i]!)[c]!
            B := B.set! i ((Array.range cols).map fun j => vsub ((B[i]!)[j]!) (fieldMul g f ((B[r]!)[j]!)))
        piv := piv.push c
        r := r + 1
  let mut out : Array (Array Poly) := #[]
  for j in [0:cols] do
    if !piv.contains j then
      let mut v : Array Poly := Array.replicate cols zero
      v := v.set! j one
      for (pc, i) in piv.toList.zipIdx do
        v := v.set! pc (vsub zero ((B[i]!)[j]!))
      out := out.push v
  return out

-- usage: --qcharge FILE : the adelic linear carrier in exact Q(beta). For each closed class of the Parikh lift, solve
-- over Q(beta) for c, h(0..n-1) with Q(a,b,Delta) = c*t + h(a) - h(b) (t = Lambda.Delta) and Q(child) = beta*Q(parent)
-- on every class edge: c*Lambda(q) + h(a') - h(b') - beta*(h(a) - h(b)) = 0. beta is a unit of Q(beta), so Q != 0 at a
-- node keeps every descendant away from coincidence (Q = 0 there). Reports the solution dimension and the number of
-- class nodes where some solution is nonzero.
def qchargeLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let M : Array (Array Int) := (incMat n imgs).map fun r => r.map fun q => q.num
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut pp := vzero d
      let mut os := #[]
      for a in w do
        os := os.push pp
        pp := vadd pp Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (dl : Array Int) := s!"{x},{y},{dl.toList}"
    let zeroD : Array Int := Array.replicate n 0
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly × Array Int) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b zeroD) nodes.size
          nodes := nodes.push (a, b, vzero d, zeroD)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 20000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t, dl) := nodes[head]!
      head := head + 1
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let dl' := (Array.range n).map fun r => Md[r]! + cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let k := key xi yj dl'
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u, dl')
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if nodes.size > cap then return s!"lift > {cap} nodes"
    let nn := nodes.size
    let isZ (dl : Array Int) : Bool := dl.all (· == 0)
    let mut good : Array Bool := nodes.map fun (x, y, _, dl) => x == y && isZ dl
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    if bad.isEmpty then return s!"lift {nn} nodes, no Parikh trap"
    let mut reach : Array (Array Bool) := Array.replicate nn #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nn false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in edges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let one : Poly := (Array.range d).map fun i => if i == 0 then (1 : Rat) else 0
    let betaE : Poly := mulBeta g one
    let zero : Poly := vzero d
    let mut done : Array Bool := Array.replicate nn false
    let mut report : List String := []
    for s0 in terminal do
      if !done[s0]! then
        let cls := terminal.filter fun w => (reach[s0]!)[w]! && (reach[w]!)[s0]!
        for w in cls do done := done.set! w true
        let inCls : Std.HashSet Nat := cls.foldl (fun s w => s.insert w) {}
        let mut rows : Array (Array Poly) := #[]
        for w in cls do
          let (x, y, _, dl) := nodes[w]!
          let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
          for c in edges[w]! do
            if inCls.contains c then
              let (x', y', _, dl') := nodes[c]!
              let q : Array Int := (Array.range n).map fun r => dl'[r]! - Md[r]!
              let lq : Poly := (List.range n).foldl (fun acc r =>
                vadd acc (Lam[r]!.map fun z => z * (((q[r]! : Int)) : Rat))) zero
              let mut row : Array Poly := Array.replicate (n + 1) zero
              row := row.set! 0 lq
              row := row.set! (1 + x') (vadd row[1 + x']! one)
              row := row.set! (1 + y') (vsub row[1 + y']! one)
              row := row.set! (1 + x) (vsub row[1 + x]! betaE)
              row := row.set! (1 + y) (vadd row[1 + y]! betaE)
              rows := rows.push row
        let sols := nullspaceQB g rows (n + 1)
        let qOf (sol : Array Poly) (w : Nat) : Poly :=
          let (x, y, t, _) := nodes[w]!
          vsub (vadd (fieldMul g sol[0]! t) sol[1 + x]!) sol[1 + y]!
        let nontriv := (sols.filter fun sol => cls.any fun w => !vIsZero (qOf sol w)).size
        let charged := (cls.filter fun w => sols.any fun sol => !vIsZero (qOf sol w)).length
        let cUsed := sols.any fun sol => !vIsZero sol[0]!
        report := report ++ [s!"[size {cls.length} sols {sols.size} nontrivial {nontriv} usesLambda {cUsed} charged {charged}/{cls.length}]"]
    return s!"lift {nn} nodes, closed classes {report.length} {report}"

def qchargeMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (qchargeLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

def shadowLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, _, _) =>
    let n := imgs.length
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    -- primes with a full copy
    let mut primes : List Nat := []
    for (f, mm) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        let rel := factorRelation g ((List.range mm).foldl (fun acc _ => pmul acc fm) #[1])
        if rel.startsWith "FULL" then
          let ps := ((rel.drop 4).toString.replace "[" "" |>.replace "]" "").splitOn ","
          for s in ps do
            match s.trimAscii.toString.toNat? with
            | some p => if !primes.contains p then primes := primes ++ [p]
            | none => pure ()
    if primes.isEmpty then return "no full copy: no shadow"
    -- K = ker Lambda (integer), via the d x n integer matrix of Lambda coordinates
    let den := Lam.foldl (fun a v => v.foldl (fun a q => Nat.lcm a q.den) a) 1
    let LamI : Array (Array Int) := (Array.range d).map fun r => (Array.range n).map fun a => ((Lam[a]!)[r]! * (den : Rat)).num
    let Kb := intKernel LamI n
    -- return-word Parikh vectors from a long fixed-point word
    let imgsA := imgs.toArray.map List.toArray
    let mut w : Array Nat := #[seedLetter imgs]
    let mut it := 0
    while w.size < 4000 && it < 60 do
      w := w.flatMap fun x => imgsA[x]!
      it := it + 1
    let mut last : Array (Option Nat) := Array.replicate n none
    let mut pref : Array (Array Int) := #[Array.replicate n 0]
    for x in w do
      let pv := pref.back!
      pref := pref.push (pv.set! x (pv[x]! + 1))
    let mut gens : Array (Array Rat) := #[]
    let mut seen : Std.HashSet String := {}
    for i in [0:w.size] do
      let x := w[i]!
      match last[x]! with
      | some j =>
        let v : Array Int := (Array.range n).map fun r => (pref[i]!)[r]! - (pref[j]!)[r]!
        let k := reprStr v.toList
        if !seen.contains k then
          seen := seen.insert k
          gens := gens.push (v.map fun z => ((z : Int) : Rat))
      | none => pure ()
      last := last.set! x (some i)
    let Rb := hnfBasis gens n
    -- R ∩ K: integer kernel of (Lambda coordinates) restricted to R
    let RbI : Array (Array Int) := Rb.map fun v => v.map fun q => q.num
    let lamOnR : Array (Array Int) := (Array.range d).map fun r => RbI.map fun b => (List.range n).foldl (fun s a => s + LamI[r]![a]! * b[a]!) 0
    let coef := intKernel lamOnR RbI.size
    let RK : Array (Array Int) := coef.map fun c => (Array.range n).map fun a => (List.range RbI.size).foldl (fun s i => s + c[i]! * (RbI[i]!)[a]!) 0
    let mut verdicts : List String := []
    let mut anyNC := false
    for p in primes do
      let gp := polyModP g p
      -- companion of g mod p acting on F_p^d (coefficient vector convention: column action)
      let Cm : Array (Array Int) := (Array.range d).map fun i => (Array.range d).map fun j =>
        if j == d - 1 then -(gp.getD i 0) else if i == j + 1 then 1 else 0
      -- unknown H (d x n), index i*n + a; equations (H M - C H)[i][b] = 0
      let nv := d * n
      let eqs : Array (Array Int) := (Array.range (d * n)).map fun e =>
        let i := e / n
        let b := e % n
        (Array.range nv).map fun v =>
          let i2 := v / n
          let a := v % n
          (if i2 == i then M[a]![b]! else 0) - (if a == b then Cm[i]![i2]! else 0)
      let sols := nullspaceModP eqs nv p
      let onK (h : Array Int) (vs : Array (Array Int)) : Bool := vs.any fun v =>
        (List.range d).any fun i => ((List.range n).foldl (fun s a => s + h[i*n + a]! * v[a]!) 0) % (p : Int) != 0
      let shadows := sols.filter fun h => onK h Kb
      let bite := shadows.any fun h => onK h RK
      if bite then anyNC := true
      verdicts := verdicts ++ [s!"p={p}: solutions {sols.size}, shadows {shadows.size}, nonzero on R∩K: {bite}"]
    return s!"{if anyNC then "SHADOW-NC" else "SHADOW-PP"}; rank K {Kb.size}, rank R∩K {RK.size}; {verdicts}"

def shadowMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (shadowLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --etas FILE : for each non-Perron factor f (multiplicity m) of charpoly(M): its relation to the Perron
-- polynomial (FULL/PARTIAL/UNIT) and an integer basis of the left kernel of f(M)^m (the passenger functionals eta_f)
def etasMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := ((do
        match ← mPerron imgs with
        | none => pure "n/a"
        | some (g, _, _, _) =>
          let n := imgs.length
          let Mq := incMat n imgs
          let (_, facts) ← mFacts imgs
          let mut parts : List String := []
          for (f, m) in facts do
            let fm := f.map (· / f.back!)
            if fm != g then
              let Fm := powM (evalMat f Mq) m
              let FT : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j => (Fm[j]![i]!).num
              let ker := intKernel FT n
              parts := parts ++ [s!"{pstr fm}^{m}|{factorRelation g ((List.range m).foldl (fun acc _ => pmul acc fm) #[1])}|{ker.toList.map Array.toList}"]
          pure (";;".intercalate parts)) : MemoM String).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --trapgeo FILE : where each closed trapped class sits. For one cycle (length k) in the class the displacement
-- map is t -> beta^k t + q; its fixed point t* = q / (1 - beta^k) in Q(beta) is the relative position of the two
-- sigma^k-fixed tilings the trap produces. Reported: t*, its order modulo the length lattice L and modulo the
-- return lattice R (smallest N with N t* in the lattice), and whether t* lies in R (same Kronecker fibre).
def latOrder (basis : Array (Array Rat)) (v : Array Rat) : Nat :=
  let d := v.size
  match solveLinQ ((List.range d).map fun j => (List.range basis.size).map fun i => (basis[i]!)[j]!) v.toList basis.size with
  | none => 0
  | some c => c.foldl (fun l q => Nat.lcm l q.den) 1

def trapgeoLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let keyT (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut tids : Std.HashMap String Nat := {}
    let mut tnodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          for t in [vzero d, vsub Lam[a]! Lam[b]!] do
            if (← valid a b t) && !tids.contains (keyT a b t) then
              tids := tids.insert (keyT a b t) tnodes.size
              tnodes := tnodes.push (a, b, t)
    -- edges with their offset q_e (child t = beta t + q_e)
    let mut tedges : Array (Array (Nat × Poly)) := #[]
    let mut head := 0
    while head < tnodes.size && tnodes.size ≤ 20000 do
      let (x, y, t) := tnodes[head]!
      head := head + 1
      let mut es : Array (Nat × Poly) := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let q := vsub offsets[y]![j]! offsets[x]![i]!
          let u := vadd (mulBeta g t) q
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := keyT xi yj u
            let existing := tids[k]?
            let tgt := existing.getD tnodes.size
            if existing.isNone then
              tids := tids.insert k tnodes.size
              tnodes := tnodes.push (xi, yj, u)
            es := es.push (tgt, q)
      tedges := tedges.push es
    if tnodes.size > 20000 then return "t-graph too large"
    let nt := tnodes.size
    let mut good : Array Bool := tnodes.map fun (x, y, t) => x == y && vIsZero t
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nt] do
        if !good[i]! && (tedges[i]!).any (fun (j, _) => good[j]!) then
          good := good.set! i true
          changed := true
    let bad := (List.range nt).filter fun i => !good[i]!
    if bad.isEmpty then return "no trapped node"
    let mut reach : Array (Array Bool) := Array.replicate nt #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nt false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for (j, _) in tedges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let lenB := hnfBasis Lam d
    let retB := hnfBasis (exactReturnGenerators imgsA Lam d) d
    let one : Poly := (Array.range d).map fun i => if i == 0 then (1 : Rat) else 0
    let mut done : Array Bool := Array.replicate nt false
    let mut report : List String := []
    for s0 in terminal do
      if !done[s0]! then
        let cls := terminal.filter fun w => (reach[s0]!)[w]! && (reach[w]!)[s0]!
        for w in cls do done := done.set! w true
        -- shortest cycle through s0 inside the class (BFS on class nodes), tracking the composed offset
        let mut prev : Std.HashMap Nat (Nat × Poly) := {}
        let mut queue : Array Nat := #[s0]
        let mut qh := 0
        let mut closing : Option (Nat × Poly) := none
        while qh < queue.size && closing.isNone do
          let u := queue[qh]!
          qh := qh + 1
          for (j, q) in tedges[u]! do
            if closing.isNone && cls.contains j then
              if j == s0 then closing := some (u, q)
              else if !prev.contains j && j != s0 then
                prev := prev.insert j (u, q)
                queue := queue.push j
        match closing with
        | none => report := report ++ ["[no cycle]"]
        | some (last, qlast) =>
          -- path s0 -> ... -> last -> s0; collect offsets in order
          let mut path : List Poly := [qlast]
          let mut cur := last
          let mut guard := 0
          while cur != s0 && guard < 10000 do
            guard := guard + 1
            let (pu, pq) := prev.getD cur (s0, vzero d)
            path := pq :: path
            cur := pu
          -- compose: t_k = beta^k t_0 + Q, Q = sum beta^(k-1-i) q_i
          let k := path.length
          let mut Q : Poly := vzero d
          for q in path do Q := vadd (mulBeta g Q) q
          let bk := (List.range k).foldl (fun v _ => mulBeta g v) one
          let gmon : Poly := g.push 0 |>.pop
          let _ := gmon
          let gfull : Poly := g
          match fieldInv? gfull (vsub one bk) with
          | none => report := report ++ ["[1-beta^k not invertible]"]
          | some inv =>
            let ts := fieldMul gfull Q inv
            let oL := latOrder lenB ts
            let oR := latOrder retB ts
            report := report ++ [s!"[size {cls.length} cycle {k} t*={vecS ts} order mod L {oL} order mod R {oR}]"]
    return s!"index [L:R] {latOrder retB (lenB[0]!)}; classes {report}"

def trapgeoMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (trapgeoLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --colour FILE : the geometry in colour. For a prime p at which the Perron polynomial g divides the other
-- factors mod p, a second mod-p ruler H : Z^n -> F_p^d with H M = C H + sum_k c_k C^k H0 (C companion of g mod p,
-- H0 the mod-p reduction of the length map), H not a combination of the C^k H0. Each overlap node carries the colour
-- offset delta = H Delta; children: delta' = C delta + (sum c_k C^k)(den t mod p) + H inc, so the coloured graph is
-- finite. A coloured coincidence is (c, c, 0, delta = 0). Reported: coloured trapped classes, demon nodes (same
-- letter, same place, different colour) in them, and whether the uncoloured trap classes are explained.
def colourLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, lo, hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    let mut E : Poly := #[1]
    let mut gseen := false
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      if fm == g && !gseen then
        gseen := true
        for _ in [1:m] do E := pmul E fm
      else
        for _ in [0:m] do E := pmul E fm
    if E.size ≤ 1 then return "irreducible: no colour"
    let rel := factorRelation g E
    if !rel.startsWith "FULL" then return s!"no full copy ({rel}): no second ruler"
    let p : Nat := (((rel.drop 4).toString.replace "[" "" |>.replace "]" "").splitOn ",")[0]!.trimAscii.toString.toNat!
    let P : Int := p
    let md (z : Int) : Int := ((z % P) + P) % P
    let den := Lam.foldl (fun a v => v.foldl (fun a q => Nat.lcm a q.den) a) 1
    if den % p == 0 then return s!"p={p} divides the length denominator: skipped"
    let H0 : Array (Array Int) := (Array.range d).map fun r => (Array.range n).map fun a => md (((Lam[a]!)[r]! * (den : Rat)).num)
    let gp := polyModP g p
    let C : Array (Array Int) := (Array.range d).map fun i => (Array.range d).map fun j =>
      if j == d - 1 then md (-(gp.getD i 0)) else if i == j + 1 then 1 else 0
    let matMul (A B : Array (Array Int)) : Array (Array Int) := (Array.range A.size).map fun i =>
      (Array.range (B[0]!.size)).map fun j => md ((List.range B.size).foldl (fun s k => s + (A[i]!)[k]! * (B[k]!)[j]!) 0)
    let Cpow : Array (Array (Array Int)) := Id.run do
      let mut acc : Array (Array (Array Int)) := #[(Array.range d).map fun i => (Array.range d).map fun j => if i == j then 1 else 0]
      for _ in [1:d] do acc := acc.push (matMul C acc.back!)
      return acc
    let CkH0 : Array (Array (Array Int)) := Cpow.map fun Ck => matMul Ck H0
    -- unknowns: H (d*n entries, index i*n+a) then c_0..c_{d-1}; equations (H M - C H - sum c_k C^k H0)[i][b] = 0
    let nv := d * n + d
    let eqs : Array (Array Int) := (Array.range (d * n)).map fun e =>
      let i := e / n
      let b := e % n
      (Array.range nv).map fun v =>
        if v < d * n then
          let i2 := v / n
          let a := v % n
          md ((if i2 == i then M[a]![b]! else 0) - (if a == b then (C[i]!)[i2]! else 0))
        else md (-(((CkH0[v - d * n]!)[i]!)[b]!))
    let sols := nullspaceModP eqs nv p
    -- a solution whose H part is not in the span of the C^k H0
    let spanRows : Array (Array Int) := CkH0.map fun Hk => (Array.range (d * n)).map fun v => (Hk[v / n]!)[v % n]!
    let rankP (rows : Array (Array Int)) : Nat := (rows.size) - (nullspaceModP ((Array.range (d * n)).map fun j => rows.map fun r => r[j]!) rows.size p).size
    let base := rankP spanRows
    let mut Hsel : Option (Array Int × Array Int) := none
    for s in sols do
      if Hsel.isNone then
        let hpart := s.extract 0 (d * n)
        if rankP (spanRows.push hpart) > base then Hsel := some (hpart, s.extract (d * n) nv)
    match Hsel with
    | none => return s!"p={p}: no second ruler found"
    | some (hv, cv) =>
      let Hm : Array (Array Int) := (Array.range d).map fun i => (Array.range n).map fun a => hv[i*n + a]!
      let Cc : Array (Array Int) := (Array.range d).map fun i => (Array.range d).map fun j =>
        md ((List.range d).foldl (fun s k => s + cv[k]! * ((Cpow[k]!)[i]!)[j]!) 0)
      let jordan := cv.any (· != 0)
      let colourOf (v : Array Int) : Array Int := (Array.range d).map fun i => md ((List.range n).foldl (fun s a => s + (Hm[i]!)[a]! * v[a]!) 0)
      let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
        let mut q := vzero d
        let mut os := #[]
        for a in w do
          os := os.push q
          q := vadd q Lam[a]!
        return os
      let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
        let mut c : Array Int := Array.replicate n 0
        let mut os := #[]
        for a in w do
          os := os.push c
          c := c.set! a (c[a]! + 1)
        return os
      let valid (a b : Nat) (t : Poly) : MemoM Bool := do
        let s1 ← mSign g (vsub Lam[a]! t) lo hi
        if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
      let key (x y : Nat) (t : Poly) (dc : Array Int) := s!"{x},{y},{vecS t},{dc.toList}"
      let mut ids : Std.HashMap String Nat := {}
      let mut nodes : Array (Nat × Nat × Poly × Array Int) := #[]
      for a in [0:n] do
        for b in [0:n] do
          if a != b then
            for (t, dl) in [(vzero d, Array.replicate n (0 : Int)),
                            (vsub Lam[a]! Lam[b]!, (Array.range n).map fun r => (if r == a then (1 : Int) else 0) - (if r == b then 1 else 0))] do
              if (← valid a b t) then
                let dc := colourOf dl
                if !ids.contains (key a b t dc) then
                  ids := ids.insert (key a b t dc) nodes.size
                  nodes := nodes.push (a, b, t, dc)
      let mut edges : Array (Array Nat) := #[]
      let mut head := 0
      while head < nodes.size && nodes.size ≤ 40000 do
        let (x, y, t, dc) := nodes[head]!
        head := head + 1
        -- den t mod p as integer coordinates
        let tI : Array Int := t.map fun q => md ((q * (den : Rat)).num)
        let drift := (Array.range d).map fun i => md ((List.range d).foldl (fun s j => s + (Cc[i]!)[j]! * tI[j]!) 0)
        let base := (Array.range d).map fun i => md ((List.range d).foldl (fun s j => s + (C[i]!)[j]! * dc[j]!) 0 + drift[i]!)
        let mut es : Array Nat := #[]
        for i in [0:imgsA[x]!.size] do
          for j in [0:imgsA[y]!.size] do
            let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
            let xi := (imgsA[x]!)[i]!
            let yj := (imgsA[y]!)[j]!
            if (← valid xi yj u) then
              let inc : Array Int := (Array.range n).map fun r => cnt[y]![j]![r]! - cnt[x]![i]![r]!
              let ci := colourOf inc
              let dc' := (Array.range d).map fun r => md (base[r]! + ci[r]!)
              let k := key xi yj u dc'
              let existing := ids[k]?
              let tgt := existing.getD nodes.size
              if existing.isNone then
                ids := ids.insert k nodes.size
                nodes := nodes.push (xi, yj, u, dc')
              if !es.contains tgt then es := es.push tgt
        edges := edges.push es
      if nodes.size > 40000 then return s!"p={p}: coloured graph too large"
      let nn := nodes.size
      let isCoin (i : Nat) : Bool := let (x, y, t, dc) := nodes[i]!; x == y && vIsZero t && dc.all (· == 0)
      let mut good : Array Bool := (Array.range nn).map isCoin
      let mut changed := true
      while changed do
        changed := false
        for i in [0:nn] do
          if !good[i]! && (edges[i]!).any (fun j => good[j]!) then
            good := good.set! i true
            changed := true
      let bad := (List.range nn).filter fun i => !good[i]!
      let demons := bad.filter fun i => let (x, y, t, _) := nodes[i]!; x == y && vIsZero t
      let colour0bad := bad.filter fun i => let (_, _, _, dc) := nodes[i]!; dc.all (· == 0)
      return s!"p={p} ruler {if jordan then "JORDAN-partner" else "independent"} H={Hm.toList.map Array.toList}; coloured graph {nn} nodes, trapped {bad.length}, demon nodes (same letter, same place, different colour) {demons.length}, trapped nodes with colour offset 0: {colour0bad.length}"

def colourMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (colourLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --broken FILE : the geometry with the bad part added as extra dimensions. Each tile a is the step
-- (Lambda_a, eta(e_a)) in R x Z^k, where eta runs over the passenger functionals (integer left kernels of f(M)^m for
-- every non-Perron factor f): a tiling is a broken line. Overlap node (x, y, t, s, s_end): real offset t, vertical
-- offsets s = eta(Delta) at the start and s_end = eta(e_x - e_y - Delta) at the end. Children: Delta' = M Delta + inc,
-- so s' = eta(M Delta) + eta(inc), computed from the lifted Delta. A coincidence: same letter, t = 0, s = 0.
def brokenLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, lo, hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    let mut etas : Array (Array Int) := #[]
    let mut names : Array String := #[]
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        let Fm := powM (evalMat f Mq) m
        let FT : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j => (Fm[j]![i]!).num
        for e in intKernel FT n do
          etas := etas.push e
          names := names.push (pstr fm)
    if etas.isEmpty then return "irreducible: no extra dimension"
    let k := etas.size
    let ev (v : Array Int) : Array Int := etas.map fun e => (List.range n).foldl (fun s a => s + e[a]! * v[a]!) 0
    let tileSteps := (List.range n).map fun a => s!"{a}:({vecS Lam[a]!}|{(ev ((Array.range n).map fun r => if r == a then 1 else 0)).toList})"
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut q := vzero d
      let mut os := #[]
      for a in w do
        os := os.push q
        q := vadd q Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    -- nodes keyed by (x, y, t, s, s_end); Delta is carried along to compute the children
    let key (x y : Nat) (t : Poly) (s se : Array Int) := s!"{x},{y},{vecS t},{s.toList},{se.toList}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly × Array Int) := #[]
    let endOf (x y : Nat) (dl : Array Int) : Array Int := (Array.range n).map fun r => (if r == x then (1 : Int) else 0) - (if r == y then 1 else 0) - dl[r]!
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          for (t, dl) in [(vzero d, Array.replicate n (0 : Int)),
                          (vsub Lam[a]! Lam[b]!, (Array.range n).map fun r => (if r == a then (1 : Int) else 0) - (if r == b then 1 else 0))] do
            if (← valid a b t) then
              let kk := key a b t (ev dl) (ev (endOf a b dl))
              if !ids.contains kk then
                ids := ids.insert kk nodes.size
                nodes := nodes.push (a, b, t, dl)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    let cap := 30000
    while head < nodes.size && nodes.size ≤ cap do
      let (x, y, t, dl) := nodes[head]!
      head := head + 1
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let dl' := (Array.range n).map fun r => Md[r]! + cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let kk := key xi yj u (ev dl') (ev (endOf xi yj dl'))
            let existing := ids[kk]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert kk nodes.size
              nodes := nodes.push (xi, yj, u, dl')
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    let closed := nodes.size ≤ cap
    let nn := edges.size
    let isCoin (i : Nat) : Bool := let (x, y, t, dl) := nodes[i]!; x == y && vIsZero t && (ev dl).all (· == 0)
    let mut good : Array Bool := (Array.range nn).map isCoin
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nn] do
        if !good[i]! && (edges[i]!).any (fun j => j < nn && good[j]!) then
          good := good.set! i true
          changed := true
    -- vertical separations where the shadows coincide: real offset 0, equal lengths
    let mut sepAtZero : Std.HashSet String := {}
    let mut demon := 0
    let mut trapped := 0
    for i in [0:nn] do
      if !good[i]! then
        trapped := trapped + 1
        let (x, y, t, dl) := nodes[i]!
        if vIsZero t && Lam[x]! == Lam[y]! then
          demon := demon + 1
          if sepAtZero.size < 6 then sepAtZero := sepAtZero.insert s!"({x},{y}) height {(ev dl).toList} end {(ev (endOf x y dl)).toList}"
    return s!"steps {tileSteps}; augmented graph {if closed then "closed" else "capped"} {nodes.size}; trapped {trapped} (of {nn} explored); shadow-coincident but vertically separated {demon}: {sepAtZero.toList}"

def brokenMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (brokenLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --fibre FILE : exact sheets (fibre degree) and holonomy order of constant-length and integer-beta rows (the
-- column groupoid, through the equal-unit refinement for integer beta), next to the colour count: letters are coloured
-- by their passenger vector (eta_f(e_a) over all non-Perron factors f); reported is the largest number of distinct
-- colours among letters of one length, and the number of distinct colours overall.
def fibreLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, _, _) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let const := imgs.all fun w => w.length == imgs[0]!.length
    let fib : Option ColumnFibre :=
      if const then columnFibre? imgsA
      else if g.size == 2 && g[0]!.den == 1 then
        match uniformRefinement? imgs Lam (-g[0]!).num.toNat with
        | some u => columnFibre? (u.images.toArray.map List.toArray)
        | none => none
      else none
    let Mq := incMat n imgs
    let (_, facts) ← mFacts imgs
    let mut etas : Array (Array Int) := #[]
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        let Fm := powM (evalMat f Mq) m
        let FT : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j => (Fm[j]![i]!).num
        etas := etas ++ intKernel FT n
    let colourOf (a : Nat) : String := reprStr (etas.toList.map fun e => e[a]!)
    let mut byLen : Std.HashMap String (Std.HashSet String) := {}
    let mut allC : Std.HashSet String := {}
    for a in [0:n] do
      let lk := vecS Lam[a]!
      byLen := byLen.insert lk ((byLen.getD lk {}).insert (colourOf a))
      allC := allC.insert (colourOf a)
    let maxPerLen := byLen.toList.foldl (fun m (_, s) => max m s.size) 0
    match fib with
    | none => return s!"fibre n/a; colours per length class (max) {maxPerLen}; colours overall {allC.size}"
    | some fb => return s!"sheets {fb.degree}; holonomy order {fb.groupOrder}; colours per length class (max) {maxPerLen}; colours overall {allC.size}"

def fibreMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (fibreLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --sheetcolour FILE : for constant-length rows (integer-beta rows through their equal-unit refinement): the
-- graph of trapped aligned letter pairs, its largest clique (letters that can sit on different sheets at one place),
-- the exact sheet count from the column groupoid, and whether the letters of every maximal clique have pairwise
-- distinct colours (passenger vectors over all non-Perron factors of the incidence matrix of that alphabet).
-- all maximum cliques of a graph on 0..n-1 (Bron-Kerbosch with pivoting), exact, no size limit
partial def bkRec (adj : Nat → Nat → Bool) (r p x : List Nat) (acc : Array (List Nat)) : Array (List Nat) :=
  if p.isEmpty && x.isEmpty then acc.push r else
  let pivot := (p ++ x).foldl (fun best u => if (p.filter (adj u ·)).length > (p.filter (adj best ·)).length then u else best) ((p ++ x).head!)
  let cand := p.filter fun v => !adj pivot v
  Id.run do
    let mut acc := acc
    let mut p := p
    let mut x := x
    for v in cand do
      acc := bkRec adj (v :: r) (p.filter (adj v ·)) (x.filter (adj v ·)) acc
      p := p.erase v
      x := v :: x
    return acc

def maxCliques (n : Nat) (adj : Nat → Nat → Bool) : Nat × Array (List Nat) :=
  let all := bkRec adj [] (List.range n) [] #[]
  let best := all.foldl (fun m c => max m c.length) 0
  (best, all.filter fun c => c.length == best)

def sheetColourOf (imgsA : Array (Array Nat)) : MemoM String := do
  let n := imgsA.size
  let imgs := imgsA.toList.map Array.toList
  let fib := columnFibre? imgsA
  let (bad, _) := constantBadPairs imgsA
  let adj (a b : Nat) : Bool := a != b && (bad.contains (a*n+b) || bad.contains (b*n+a))
  -- all maximum cliques, exactly (Bron-Kerbosch)
  let (best, cliques) := maxCliques n adj
  -- colours
  match ← mPerron imgs with
  | none => return "no Perron data"
  | some (g, _, _, _) =>
    let Mq := incMat n imgs
    let (_, facts) ← mFacts imgs
    let mut etas : Array (Array Int) := #[]
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        let Fm := powM (evalMat f Mq) m
        let FT : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j => (Fm[j]![i]!).num
        etas := etas ++ intKernel FT n
    let colourOf (a : Nat) : List Int := etas.toList.map fun e => e[a]!
    let distinct (s : List Nat) : Bool := (s.map colourOf).eraseDups.length == s.length
    let allDistinct := cliques.all distinct
    let nDistinct := (cliques.toList.filter distinct).length
    let sheets := match fib with
      | some fb => s!"{fb.degree} (holonomy {fb.groupOrder})"
      | none => "n/a"
    return s!"letters {n}; sheets {sheets}; max clique {best} ({cliques.size} cliques); colour channels {etas.size}; every max clique colour-distinct {allDistinct} ({nDistinct}/{cliques.size})"

def sheetColourLine (imgs : List (List Nat)) : MemoM String := do
  let const := imgs.all fun w => w.length == imgs[0]!.length
  if const then return ← sheetColourOf (imgs.toArray.map List.toArray)
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, _, _) =>
    if g.size == 2 && g[0]!.den == 1 then
      match uniformRefinement? imgs Lam (-g[0]!).num.toNat with
      | some u => return "refined: " ++ (← sheetColourOf (u.images.toArray.map List.toArray))
      | none => return "refinement failed"
    else return "not constant length or integer beta"

def sheetColourMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (sheetColourLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --virtualsheets FILE : irrational NC rows. Realised trapped nodes (actual overlap graph, swap-closed); for each
-- base tile (a at 0) the candidates (b, t) with (a, b, t) realised and trapped, adjacent when (b, c, u - t) is realised
-- and trapped; all maximum cliques (pairwise-overlapping intervals share a point). Each node's lifted prefix-count
-- differences Delta come from the Parikh lift of the left- and right-aligned seeds (all distinct lifts kept). A pair is
-- virtually separated when every lift has a nonzero virtual length in a non-Perron direction (nonzero passenger
-- potential eta(Delta) or eta(e_x - e_y - Delta)).
def virtualSheetsLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, lo, hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    let mut etas : Array (Array Int) := #[]
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        let Fm := powM (evalMat f Mq) m
        let FT : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j => (Fm[j]![i]!).num
        etas := etas ++ intKernel FT n
    if etas.isEmpty then return "irreducible: no virtual direction"
    let ov ← actualOverlapsM imgs g Lam lo hi
    if !ov.complete then return "actual overlap graph incomplete"
    let keyT (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut T : Std.HashSet String := {}
    let mut byBase : Array (Array (Nat × Poly)) := Array.replicate n #[]
    for i in [0:ov.nodes.size] do
      if !ov.reachesCoincidence[i]! then
        let (a, b, t) := ov.nodes[i]!
        for (x, y, u) in [(a, b, t), (b, a, vneg t)] do
          if !T.contains (keyT x y u) then
            T := T.insert (keyT x y u)
            byBase := byBase.set! x ((byBase[x]!).push (y, u))
    if T.isEmpty then return "no realised trapped node"
    -- Parikh lift: distinct Delta per t-node
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut q := vzero d
      let mut os := #[]
      for a in w do
        os := os.push q
        q := vadd q Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let keyL (x y : Nat) (dl : Array Int) := s!"{x},{y},{dl.toList}"
    let mut lids : Std.HashSet String := {}
    let mut queue : Array (Nat × Nat × Poly × Array Int) := #[]
    -- seeds from the language with their exact prefix-count difference: tile a at 0, tile b at position p of a legal
    -- word, shifted back by a return translation (Lambda-vector v, Parikh vector Pv): t = p - v, Delta = P(prefix) - Pv
    let legal := legalPairs imgsA
    let mut sample : Array Nat := #[0]
    let mut covered := false
    while !covered do
      sample := (sample.toList.flatMap fun a => imgs[a]!).toArray
      covered := legal.all fun e => (List.range (sample.size-1)).any fun i => (sample[i]!, sample[i+1]!) == e
    let mut lastPos : Array (Option (Array Rat × Array Int)) := Array.replicate n none
    let mut pos := vzero d
    let mut par : Array Int := Array.replicate n 0
    let mut rets : Array (Array Rat × Array Int) := #[]
    let mut retKeys : Std.HashSet String := {}
    for a in sample do
      match lastPos[a]! with
      | none => pure ()
      | some (p0, q0) =>
        let v := vsub pos p0
        let pv : Array Int := (Array.range n).map fun r => par[r]! - q0[r]!
        let kk := reprStr pv.toList
        if !retKeys.contains kk && rets.size < 200 then
          retKeys := retKeys.insert kk
          rets := rets.push (v, pv)
      lastPos := lastPos.set! a (some (pos, par))
      pos := vadd pos Lam[a]!
      par := par.set! a (par[a]! + 1)
    let language := langExact imgs ov.languageLength
    for (v, pv) in rets do
      for word in language do
        let a := word.head!
        let mut p := vzero d
        let mut pp : Array Int := Array.replicate n 0
        for b in word do
          let t := vsub p v
          let dl : Array Int := (Array.range n).map fun r => pp[r]! - pv[r]!
          if (← valid a b t) && !lids.contains (keyL a b dl) then
            lids := lids.insert (keyL a b dl)
            queue := queue.push (a, b, t, dl)
          p := vadd p Lam[b]!
          pp := pp.set! b (pp[b]! + 1)
          if (← mSign g (vsub (vsub p v) Lam[a]!) lo hi) > 0 then break
    let mut lifts : Std.HashMap String (Array (Array Int)) := {}
    let mut head := 0
    while head < queue.size && queue.size ≤ 60000 do
      let (x, y, t, dl) := queue[head]!
      head := head + 1
      let kt := keyT x y t
      if T.contains kt then
        let cur := lifts.getD kt #[]
        if cur.size < 6 && !cur.contains dl then lifts := lifts.insert kt (cur.push dl)
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let dl' := (Array.range n).map fun r => Md[r]! + cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let k := keyL xi yj dl'
            if !lids.contains k then
              lids := lids.insert k
              queue := queue.push (xi, yj, u, dl')
    let ev (v : Array Int) : Bool := etas.any fun e => (List.range n).foldl (fun s a => s + e[a]! * v[a]!) 0 != 0
    let separated (x y : Nat) (t : Poly) : Option Bool :=
      let ls := lifts.getD (keyT x y t) #[]
      let lsSw := (lifts.getD (keyT y x (vneg t)) #[]).map fun dl => dl.map (- ·)
      let all := ls ++ lsSw
      if all.isEmpty then none else
      some (all.all fun dl =>
        let endv : Array Int := (Array.range n).map fun r => (if r == x then (1 : Int) else 0) - (if r == y then 1 else 0) - dl[r]!
        ev dl || ev endv)
    -- maximum cliques over all base letters
    let mut best := 0
    let mut bestCl : Array (Nat × List (Nat × Poly)) := #[]
    for a in [0:n] do
      let cands := byBase[a]!
      let nc := cands.size
      if nc > 0 then
        let adj (i j : Nat) : Bool := i != j &&
          (let (b, t) := cands[i]!
           let (c, u) := cands[j]!
           T.contains (keyT b c (vsub u t)))
        let (sz, cls) := maxCliques nc adj
        if sz + 1 > best then
          best := sz + 1
          bestCl := cls.map fun cl => (a, cl.map fun i => cands[i]!)
        else if sz + 1 == best then bestCl := bestCl ++ cls.map fun cl => (a, cl.map fun i => cands[i]!)
    let mut sep := 0
    let mut unsep := 0
    let mut unk := 0
    for (a, members) in bestCl.toList.take 50 do
      let tiles : List (Nat × Poly) := (a, vzero d) :: members
      for i in [0:tiles.length] do
        for j in [i+1:tiles.length] do
          let (b, t) := tiles[i]!
          let (c, u) := tiles[j]!
          match separated b c (vsub u t) with
          | some true => sep := sep + 1
          | some false => unsep := unsep + 1
          | none => unk := unk + 1
    return s!"realised trapped nodes {T.size}; coincidence-rank clique {best} ({bestCl.size} maximum cliques); pairs virtually separated {sep}, not separated {unsep}, undetermined {unk}"

def virtualSheetsMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (virtualSheetsLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --tags FILE : the colour channel as a vector component. Each non-Perron factor block is an inert tag direction:
-- a lifted node (x, y, Delta) carries tag tau, started from the passenger part of the seed's Delta and increased at each
-- step by the passenger components of that step's increment (no matrix applied: tags do not move). The node key keeps
-- the support of tau (which tag directions are nonzero), which keeps the lift finite. At every zero-real node (start-
-- or end-aligned) the tag signature is recorded; per trapped class (t-graph) the set of signatures is its colour
-- composition. Controls: signatures at zero-real nodes that are not trapped, and at coincidence nodes.
def tagsLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    let mut blocks : Array (String × Bool × Array (Array Int)) := #[]
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      let Fm := powM (evalMat f Mq) m
      let FI : Array (Array Int) := Fm.map fun r => r.map fun q => q.num
      blocks := blocks.push (s!"({pstr fm})^{m}", fm == g, intKernel FI n)
    let Scols : Array (Array Int) := blocks.foldl (fun acc (_, _, b) => acc ++ b) #[]
    if Scols.size != n then return s!"decomposition rank {Scols.size} != {n}"
    let S : Mat := (Array.range n).map fun i => (Array.range n).map fun j => (((Scols[j]!)[i]! : Int) : Rat)
    let some Sinv := invQ S | return "S not invertible"
    let blockStart : Array Nat := Id.run do
      let mut acc := #[]
      let mut s := 0
      for (_, _, b) in blocks do
        acc := acc.push s
        s := s + b.size
      return acc
    let coords (v : Array Int) : Array Rat := (Array.range n).map fun i =>
      (List.range n).foldl (fun (s : Rat) j => s + Sinv[i]![j]! * (((v[j]! : Int)) : Rat)) (0 : Rat)
    let nb := blocks.size
    let tagIdx : List Nat := (List.range nb).filter fun k => !(blocks[k]!).2.1
    if tagIdx.isEmpty then return "irreducible: no tag direction"
    let support (tau : Array Rat) : List Nat := tagIdx.filter fun k =>
      (List.range (blocks[k]!).2.2.size).any fun r => tau[blockStart[k]! + r]! != 0
    let sigName (sup : List Nat) : String := if sup.isEmpty then "none" else "+".intercalate (sup.map fun k => (blocks[k]!).1)
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut q := vzero d
      let mut os := #[]
      for a in w do
        os := os.push q
        q := vadd q Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let keyT (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    -- t-graph and its trapped classes
    let mut tids : Std.HashMap String Nat := {}
    let mut tnodes : Array (Nat × Nat × Poly) := #[]
    let mut seedL : Array (Nat × Nat × Poly × Array Int) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          for (t, dl) in [(vzero d, Array.replicate n (0 : Int)),
                          (vsub Lam[a]! Lam[b]!, (Array.range n).map fun r => (if r == a then (1 : Int) else 0) - (if r == b then 1 else 0))] do
            if (← valid a b t) then
              seedL := seedL.push (a, b, t, dl)
              if !tids.contains (keyT a b t) then
                tids := tids.insert (keyT a b t) tnodes.size
                tnodes := tnodes.push (a, b, t)
    let mut tedges : Array (Array Nat) := #[]
    let mut head := 0
    while head < tnodes.size && tnodes.size ≤ 20000 do
      let (x, y, t) := tnodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := keyT xi yj u
            let existing := tids[k]?
            let tgt := existing.getD tnodes.size
            if existing.isNone then
              tids := tids.insert k tnodes.size
              tnodes := tnodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      tedges := tedges.push es
    if tnodes.size > 20000 then return "t-graph too large"
    let nt := tnodes.size
    let mut good : Array Bool := tnodes.map fun (x, y, t) => x == y && vIsZero t
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nt] do
        if !good[i]! && (tedges[i]!).any (fun j => good[j]!) then
          good := good.set! i true
          changed := true
    let bad := (List.range nt).filter fun i => !good[i]!
    let mut reach : Array (Array Bool) := Array.replicate nt #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nt false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in tedges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let mut classOf : Array Nat := Array.replicate nt 1000000
    let mut nClasses := 0
    for s0 in terminal do
      if classOf[s0]! == 1000000 then
        for w in terminal do
          if (reach[s0]!)[w]! && (reach[w]!)[s0]! then classOf := classOf.set! w nClasses
        nClasses := nClasses + 1
    -- lift with inert tags
    let keyL (x y : Nat) (dl : Array Int) (sup : List Nat) := s!"{x},{y},{dl.toList},{sup}"
    let mut lids : Std.HashSet String := {}
    let mut queue : Array (Nat × Nat × Poly × Array Int × Array Rat) := #[]
    for (a, b, t, dl0) in seedL do
      let tau0 := (coords dl0).mapIdx fun i q => if tagIdx.any (fun k => blockStart[k]! ≤ i && i < blockStart[k]! + (blocks[k]!).2.2.size) then q else 0
      let k := keyL a b dl0 (support tau0)
      if !lids.contains k then
        lids := lids.insert k
        queue := queue.push (a, b, t, dl0, tau0)
    let mut clsSig : Array (Std.HashSet String) := Array.replicate nClasses {}
    let mut ctrlSig : Std.HashSet String := {}
    let mut coinSig : Std.HashSet String := {}
    let mut lhead := 0
    while lhead < queue.size && queue.size ≤ 20000 do
      let (x, y, t, dl, tau) := queue[lhead]!
      lhead := lhead + 1
      let st := vIsZero t
      let en := (← mSign g (vsub (vsub Lam[x]! Lam[y]!) t) lo hi) == 0
      if st || en then
        let sg := s!"{if st then "start" else "end"}:{sigName (support tau)}"
        match tids[keyT x y t]? with
        | some ti =>
          let c := classOf[ti]!
          if c != 1000000 then clsSig := clsSig.set! c ((clsSig[c]!).insert sg)
          else if x == y && st then coinSig := coinSig.insert sg
          else ctrlSig := ctrlSig.insert sg
        | none => pure ()
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let inc : Array Int := (Array.range n).map fun r => cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let ci := coords inc
            let tau' := (Array.range n).map fun r =>
              if tagIdx.any (fun k => blockStart[k]! ≤ r && r < blockStart[k]! + (blocks[k]!).2.2.size) then tau[r]! + ci[r]! else 0
            let dl' := (Array.range n).map fun r => Md[r]! + inc[r]!
            let k := keyL xi yj dl' (support tau')
            if !lids.contains k then
              lids := lids.insert k
              queue := queue.push (xi, yj, u, dl', tau')
    let rep := (List.range nClasses).map fun c => s!"[class {c}: {(clsSig[c]!).toList}]"
    return s!"tag directions [{", ".intercalate (tagIdx.map fun k => (blocks[k]!).1)}]; trapped classes {nClasses} {rep}; zero-real coincidence nodes {coinSig.toList}; other zero-real nodes {ctrlSig.toList}"

def tagsMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (tagsLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --block K FILE : the K-block presentation (letters = legal K-words, actual right contexts) of each
-- substitution, printed as a substitution on 0..m-1, next to the source
def blockMain (args : List String) : IO Unit := do
  let k := args[0]!.toNat!
  let txt ← IO.FS.readFile args[1]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      match wordContextModel? imgs k with
      | none => out.putStrLn s!"{s}\tnone"
      | some mdl => out.putStrLn s!"{s}\t{keyOf (mdl.images.toList.map Array.toList)}"
      out.flush

-- usage: --pullback FILE : integer-beta rows. In the equal-unit refinement, colour each unit piece by the ORIGINAL
-- passenger vector of the tile it was cut from (eta_f(e_a) over the original non-Perron factors f), together with its
-- offset inside that tile; then check that the letters of every maximum trapped clique (= sheets) are distinct under
-- (a) the original colour alone and (b) original colour plus offset.
def pullbackLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, _, _) =>
    if !(g.size == 2 && g[0]!.den == 1) then return "not integer beta"
    let n := imgs.length
    let some u := uniformRefinement? imgs Lam (-g[0]!).num.toNat | return "refinement failed"
    let ra := u.images.toArray.map List.toArray
    let m := ra.size
    -- original colours
    let Mq := incMat n imgs
    let (_, facts) ← mFacts imgs
    let mut etas : Array (Array Int) := #[]
    for (f, mm) in facts do
      let fm := f.map (· / f.back!)
      if fm != g then
        let Fm := powM (evalMat f Mq) mm
        let FT : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j => (Fm[j]![i]!).num
        etas := etas ++ intKernel FT n
    -- refined letter -> (original letter, offset)
    let owner : Array (Nat × Nat) := Id.run do
      let mut acc := #[]
      for a in [0:n] do
        for j in [0:u.pieces[a]!] do acc := acc.push (a, j)
      return acc
    let col (i : Nat) : List Int := let (a, _) := owner[i]!; etas.toList.map fun e => e[a]!
    let colOff (i : Nat) : String := let (a, j) := owner[i]!; s!"{(etas.toList.map fun e => e[a]!)}@{j}"
    let (bad, _) := constantBadPairs ra
    let adj (a b : Nat) : Bool := a != b && (bad.contains (a*m+b) || bad.contains (b*m+a))
    let (best, cliques) := maxCliques m adj
    let fib := columnFibre? ra
    let dA := cliques.all fun cl => (cl.map col).eraseDups.length == cl.length
    let dB := cliques.all fun cl => (cl.map colOff).eraseDups.length == cl.length
    let sheets := match fib with | some fb => s!"{fb.degree}" | none => "n/a"
    return s!"refined letters {m}; sheets {sheets}; max clique {best}; original colour alone separates every clique {dA}; original colour + offset separates every clique {dB}"

def pullbackMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (pullbackLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

/-! ## First cohomology of the tiling space (Anderson--Putnam complex with 1-collared tiles)

The complex is a finite directed graph: vertices are the legal 2-letter words `bc` (the point where tile b meets tile c),
edges are the legal 3-letter words `abc` (tile b collared by its neighbours), edge `abc` runs from vertex `ab` to vertex
`bc`. The substitution maps edge `abc` to the path of collared edges inside sigma(b), with left neighbour the last
letter of sigma(a) and right neighbour the first letter of sigma(c). H^1(graph; Q) = Q^E / delta(Q^V) with
delta(v) = sum of edges ending at v minus edges starting at v; sigma acts on cochains by (sigma* f)(e) = sum of f over
the path of e. The rational eigenvalues of H^1 of the tiling space are the nonzero eigenvalues of sigma* on the cokernel
(direct limit); we report the characteristic polynomial of sigma* on the cokernel, factored. -/
def h1Line (imgs : List (List Nat)) : MemoM String := do
  let imgsA := imgs.toArray.map List.toArray
  let words3 := (langExact imgs 3).toList.eraseDups
  let words2 := (langExact imgs 2).toList.eraseDups
  let vIdx : Std.HashMap String Nat := words2.zipIdx.foldl (fun m (w, i) => m.insert (reprStr w) i) {}
  let eIdx : Std.HashMap String Nat := words3.zipIdx.foldl (fun m (w, i) => m.insert (reprStr w) i) {}
  let nV := words2.length
  let nE := words3.length
  -- coboundary matrix D (nE x nV): column v = delta(v)
  let mut D : Array (Array Rat) := Array.replicate nE (Array.replicate nV 0)
  for (w, e) in words3.zipIdx do
    let s := vIdx.getD (reprStr [w[0]!, w[1]!]) 0
    let t := vIdx.getD (reprStr [w[1]!, w[2]!]) 0
    D := D.set! e ((D[e]!).set! t ((D[e]!)[t]! + 1))
    D := D.set! e ((D[e]!).set! s ((D[e]!)[s]! - 1))
  -- sigma* on cochains (nE x nE): row e = edges in the path of e
  let mut S : Array (Array Rat) := Array.replicate nE (Array.replicate nE 0)
  for (w, e) in words3.zipIdx do
    let left := (imgsA[w[0]!]!).back!
    let right := (imgsA[w[2]!]!)[0]!
    let mid := imgsA[w[1]!]!
    let ext := #[left] ++ mid ++ #[right]
    for k in [1:ext.size - 1] do
      let key := reprStr [ext[k-1]!, ext[k]!, ext[k+1]!]
      match eIdx[key]? with
      | some e2 => S := S.set! e ((S[e]!).set! e2 ((S[e]!)[e2]! + 1))
      | none => pure ()
  -- cokernel: Q^E / image(D). Choose a complement basis: extend a basis of image(D) by unit vectors.
  let imgCols : List (List Rat) := (List.range nV).map fun v => (List.range nE).map fun e => (D[e]!)[v]!
  let rkImg := rank (imgCols.toArray.map List.toArray)
  -- basis of image
  let mut basis : Array (Array Rat) := #[]
  for c in imgCols do
    let cand := basis.push c.toArray
    if rank cand > basis.size then basis := cand
  let mut compl : Array (Array Rat) := #[]
  for e in [0:nE] do
    let u : Array Rat := (Array.range nE).map fun i => if i == e then 1 else 0
    let cand := basis ++ compl.push u
    if rank cand > basis.size + compl.size then compl := compl.push u
  let k := compl.size
  if k == 0 then return s!"H^1 trivial (edges {nE}, vertices {nV})"
  -- coordinates: B = [basis | compl] (columns), sigma* acts on f (cochain); induced map on Q^E / image:
  -- action on cochains is f -> S f (column vector convention: (S f)(e) = sum_e2 S[e][e2] f(e2))
  let cols := basis ++ compl
  let B : Mat := (Array.range nE).map fun i => (Array.range nE).map fun j => (cols[j]!)[i]!
  let some Binv := invQ B | return "basis not invertible"
  -- image of D must be S-invariant: S (image) subset image (sigma is a cellular map)
  let SB := mmul S B
  let coordsAll := mmul Binv SB
  let r := basis.size
  let Q : Mat := (Array.range k).map fun i => (Array.range k).map fun j => (coordsAll[r + i]!)[r + j]!
  let invariant := (List.range r).all fun j => (List.range k).all fun i => (coordsAll[r + i]!)[j]! == 0
  let cp := charpoly Q
  let (_, facts) := factorize Q
  let _ := cp
  -- colour classes: for each non-Perron factor f of M (multiplicity m), each integer left-kernel functional eta of
  -- f(M)^m gives the cocycle c(abc) = eta(b). It survives in H^1 of the tiling space iff sigma*^N c is not a coboundary
  -- for large N (N = 3 * #edges suffices: the zero-eigenvalue part dies within #edges steps).
  let n := imgs.length
  let Mq := incMat n imgs
  let (_, mfacts) := factorize Mq
  let gP : Option Poly := match ← mPerron imgs with
    | some (g, _, _, _) => some g
    | none => none
  let inImage (v : Array Rat) : Bool := rank (basis.push v) == basis.size
  let mut surv : List String := []
  for (f, mm) in mfacts do
    let fm := f.map (· / f.back!)
    if some fm != gP then
      let Fm := powM (evalMat f Mq) mm
      let FT : Array (Array Int) := (Array.range n).map fun i => (Array.range n).map fun j => (Fm[j]![i]!).num
      for eta in intKernel FT n do
        let mut c : Array Rat := (Array.range nE).map fun e => ((eta[(words3[e]!)[1]!]! : Int) : Rat)
        for _ in [0:3 * nE] do
          c := (Array.range nE).map fun e => (List.range nE).foldl (fun s e2 => s + (S[e]!)[e2]! * c[e2]!) 0
        surv := surv ++ [s!"{pstr fm}:{if inImage c then "dies" else "SURVIVES"}"]
  return s!"edges {nE}, vertices {nV}, rank H^1 (pre-limit) {k}{if invariant then "" else " [image not invariant!]"}; sigma* on H^1: {factorsS facts}; colour classes {surv}"

def h1Main (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (h1Line imgs).run memo
      memo := m2
      let (_, mf) := factorize (incMat imgs.length imgs)
      out.putStrLn s!"{s}\tM: {factorsS mf}\t{r}"
      out.flush

-- usage: --fixed K FILE : the explicit candidate sheets. All tilings fixed by inflation Phi^K about the origin:
-- interior seeds (a, j) with sigma^K(a)_j = a (origin at offset u = o_j / (beta^K - 1) inside tile a, exact in Q(beta))
-- and vertex seeds a.b (sigma^K(a) ends in a, sigma^K(b) starts with b, ab legal). For every pair the node
-- (a, a', u - u') is followed in the virtual graph: coinciding (reaches (c,c,0)) or never coinciding (a sheet pair).
def fixedLine (k : Nat) (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, lo, hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let wk : Array (Array Nat) := (Array.range n).map fun a => Id.run do
      let mut w : Array Nat := #[a]
      for _ in [0:k] do w := w.flatMap fun x => imgsA[x]!
      return w
    let one : Poly := (Array.range d).map fun i => if i == 0 then (1 : Rat) else 0
    let bk := (List.range k).foldl (fun v _ => mulBeta g v) one
    let some inv := fieldInv? g (vsub bk one) | return "beta^k - 1 not invertible"
    -- fixed tilings: (letter at origin, offset u, label)
    let mut fx : Array (Nat × Poly × String) := #[]
    for a in [0:n] do
      let mut off := vzero d
      for j in [0:(wk[a]!).size] do
        let x := (wk[a]!)[j]!
        if x == a && j > 0 then
          let u := fieldMul g off inv
          fx := fx.push (a, u, s!"int({a},{j})")
        off := vadd off Lam[x]!
    let legal2 := (langExact imgs 2).toList
    for w in legal2 do
      let a := w[0]!
      let b := w[1]!
      if (wk[a]!).back! == a && (wk[b]!)[0]! == b then fx := fx.push (b, vzero d, s!"vtx({a}.{b})")
    -- coincidence test for a node by forward exploration
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut q := vzero d
      let mut os := #[]
      for a in w do
        os := os.push q
        q := vadd q Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let reaches (a b : Nat) (t : Poly) : MemoM (Option Bool) := do
      if a == b && vIsZero t then return some true
      let key (x y : Nat) (u : Poly) := s!"{x},{y},{vecS u}"
      let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert (key a b t)
      let mut q : Array (Nat × Nat × Poly) := #[(a, b, t)]
      let mut h := 0
      while h < q.size && q.size ≤ 20000 do
        let (x, y, u) := q[h]!
        h := h + 1
        for i in [0:imgsA[x]!.size] do
          for j in [0:imgsA[y]!.size] do
            let v := vadd (mulBeta g u) (vsub offsets[y]![j]! offsets[x]![i]!)
            let xi := (imgsA[x]!)[i]!
            let yj := (imgsA[y]!)[j]!
            if (← valid xi yj v) then
              if xi == yj && vIsZero v then return some true
              let kk := key xi yj v
              if !seen.contains kk then
                seen := seen.insert kk
                q := q.push (xi, yj, v)
      if q.size > 20000 then return none else return some false
    let m := fx.size
    let Lb := hnfBasis (Lam.map id) d
    -- torus point classes: u mod L
    let mut cls : Array (Array Nat) := #[]
    for i in [0:m] do
      match cls.findIdx? (fun c => latOrder Lb (vsub fx[i]!.2.1 fx[c[0]!]!.2.1) == 1) with
      | some ci => cls := cls.set! ci (cls[ci]!.push i)
      | none => cls := cls.push #[i]
    let fibres := cls.toList.map fun c => c.size
    let mut sheetPairs : List String := []
    let mut coin := 0
    let mut undec := 0
    for i in [0:m] do
      for j in [i+1:m] do
        let (a, u, la) := fx[i]!
        let (b, v, lb) := fx[j]!
        -- tile a starts at -u, tile b starts at -v: displacement of b relative to a is u - v
        let t := vsub u v
        if latOrder Lb t != 1 then pure ()
        else if (← valid a b t) then
          match ← reaches a b t with
          | some true => coin := coin + 1
          | some false => sheetPairs := sheetPairs ++ [s!"{la}~{lb}"]
          | none => undec := undec + 1
        else
          -- the origin tiles do not overlap (one tiling has the origin at a vertex shared differently): compare the
          -- tiles of b's tiling at the origin side from a's frame is not needed; count as coinciding test not applicable
          pure ()
    return s!"k={k}: fixed tilings {m}; torus points {cls.size} fibre sizes {fibres}; same-point coinciding pairs {coin}; NEVER-coinciding pairs {sheetPairs.length} {sheetPairs.take 12}; undecided {undec}"

def fixedMain (args : List String) : IO Unit := do
  let k := args[0]!.toNat!
  let txt ← IO.FS.readFile args[1]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (fixedLine k imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --stages FILE : run the pipeline of --one stage by stage, flushing a line after each (for locating a blow-up)
def stagesMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let n := imgs.length
      let M := incMat n imgs
      out.putStrLn s!"[1] incMat done"; out.flush
      let (_, facts) := factorize M
      out.putStrLn s!"[2] factorize done: {facts.length} factors"; out.flush
      match perronData? imgs with
      | none => out.putStrLn "[3] perronData? none"
      | some (g, Lam, lo, hi) =>
        out.putStrLn s!"[3] perronData? done: deg {g.size-1}, interval ({ratS lo},{ratS hi})"; out.flush
        let imgsA := imgs.toArray.map List.toArray
        let lp := legalPairs imgsA
        out.putStrLn s!"[4] legalPairs {lp.size}"; out.flush
        let ret := exactReturnGenerators imgsA Lam (g.size-1)
        out.putStrLn s!"[5] exactReturnGenerators {ret.size}"; out.flush
        let fr := exactFrequencies? g M
        out.putStrLn s!"[6] exactFrequencies? {fr.isSome}"; out.flush
        out.putStrLn s!"[7] exactPisot? {exactPisot? g}"; out.flush
        let r := actualOverlaps imgs g Lam lo hi
        out.putStrLn s!"[8] actualOverlaps complete={r.complete} nodes={r.nodes.size}"; out.flush

-- usage: --trapchar FILE : exact characteristic polynomial of every terminal non-coincident class A_T (edge multiplicities kept),
-- factored, and compared with the factors of chi_M. A closed class has A_T l = beta l (children tile the beta-scaled overlap), so
-- g | chi(A_T) for every trap. Output: class size, chi(A_T) factors, factors of chi(A_T) that are neither g nor a factor of chi_M ("NEW"),
-- and the multiplicity of g in chi(A_T).
def monicP (p : Poly) : Poly := if p.size == 0 then p else p.map (· / p.back!)

def factorizePoly (cp : Poly) : List (Poly × Nat) := Id.run do
  let z := (List.range cp.size).takeWhile (fun i => cp[i]! == 0) |>.length
  let mut g : Poly := cp.extract z cp.size
  let mut facts : List (Poly × Nat) := []
  if z > 0 then facts := facts ++ [(#[0,1], z)]
  for d in intDivs g[0]! do
    let f : Poly := #[(-(d:Rat)), 1]
    let (g', m) := stripFactor g f
    if m > 0 then
      g := g'
      facts := facts ++ [(f, m)]
  for (_, f) in cyc do
    let (g', m) := stripFactor g f
    if m > 0 then
      g := g'
      facts := facts ++ [(f, m)]
  for f in irredFactors g do
    let (g', m) := stripFactor g f
    if m > 0 then
      g := g'
      facts := facts ++ [(f, m)]
  if g.size > 1 then facts := facts ++ [(g, 1)]
  return facts

-- characteristic polynomial of a sparse nonnegative integer matrix (rows = (column, count) lists), Faddeev-LeVerrier
def sparseCharpoly (rows : Array (Array (Nat × Nat))) : Poly := Id.run do
  let n := rows.size
  if n == 0 then return #[1]
  let mut Mk : Array (Array Rat) := (Array.range n).map fun i => Id.run do
    let mut r : Array Rat := Array.replicate n 0
    for (j, c) in rows[i]! do r := r.set! j (r[j]! + (c : Rat))
    return r
  let mut ck : Rat := - (Array.range n).foldl (fun s i => s + Mk[i]![i]!) 0
  let mut cs : Array Rat := #[ck]
  for k in [2:n+1] do
    let Y : Array (Array Rat) := (Array.range n).map fun i =>
      (Mk[i]!).zipIdx.map fun (x, j) => if i == j then x + ck else x
    Mk := (Array.range n).map fun i => Id.run do
      let mut r : Array Rat := Array.replicate n 0
      for (j, c) in rows[i]! do
        let yj := Y[j]!
        for l in [0:n] do r := r.set! l (r[l]! + (c : Rat) * yj[l]!)
      return r
    ck := (- (Array.range n).foldl (fun s i => s + Mk[i]![i]!) 0) / (k : Rat)
    cs := cs.push ck
  return (cs.reverse.push 1)

def trapcharLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let (_, mfacts) := factorize (incMat n imgs)
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    for a in [0:n] do
      for b in [0:n] do
        let tr := vsub Lam[a]! Lam[b]!
        if a != b && !(ids.contains (key a b tr)) && (← valid a b tr) then
          ids := ids.insert (key a b tr) nodes.size
          nodes := nodes.push (a, b, tr)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 20000 do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            es := es.push tgt
      edges := edges.push es
    if nodes.size > 20000 then return "graph too large"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && vIsZero t
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    if bad.isEmpty then return "no trapped node"
    let mut reach : Array (Array Bool) := Array.replicate nn #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nn false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in edges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let mut done : Array Bool := Array.replicate nn false
    let mut report : List String := []
    let gm := monicP g
    let mInM (f : Poly) : Bool := mfacts.any fun (h, _) => monicP h == monicP f
    for s0 in terminal do
      if !done[s0]! then
        let cls := terminal.filter fun w => (reach[s0]!)[w]! && (reach[w]!)[s0]!
        for w in cls do done := done.set! w true
        let sz := cls.length
        if sz > 250 then
          report := report ++ [s!"[size {sz}: too large for exact charpoly]"]
        else
          let idx : Std.HashMap Nat Nat := cls.zipIdx.foldl (fun m (w, i) => m.insert w i) {}
          let rows : Array (Array (Nat × Nat)) := cls.toArray.map fun w => Id.run do
            let mut acc : Array (Nat × Nat) := #[]
            for j in edges[w]! do
              let jj := idx[j]!
              match acc.findIdx? (fun p => p.1 == jj) with
              | some q => acc := acc.set! q (jj, acc[q]!.2 + 1)
              | none => acc := acc.push (jj, 1)
            return acc
          let cp := sparseCharpoly rows
          let fs := factorizePoly cp
          let gMult := (fs.find? fun (f, _) => monicP f == gm).map (·.2) |>.getD 0
          let newF := fs.filter fun (f, _) => monicP f != gm && !(mInM f)
          report := report ++ [s!"[size {sz}; g^{gMult}; chi(A_T)={factorsS fs}; NEW={factorsS newF}]"]
    return s!"g={pstr g}; chi_M={factorsS mfacts}; terminal classes {report.length} {report}"

def trapcharMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (trapcharLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --trapell FILE : exact overlap length ell of every node of each terminal non-coincident class; checks the eigen-identity
-- sum over children of ell = beta * ell (so rho(A_T) = beta) and counts the linear regimes (sign of t, sign of end gap) the class occupies.
def trapellLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let (_, mfacts) := factorize (incMat n imgs)
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    for a in [0:n] do
      for b in [0:n] do
        let tr := vsub Lam[a]! Lam[b]!
        if a != b && !(ids.contains (key a b tr)) && (← valid a b tr) then
          ids := ids.insert (key a b tr) nodes.size
          nodes := nodes.push (a, b, tr)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 20000 do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            es := es.push tgt
      edges := edges.push es
    if nodes.size > 20000 then return "graph too large"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && vIsZero t
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    if bad.isEmpty then return "no trapped node"
    let mut reach : Array (Array Bool) := Array.replicate nn #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nn false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in edges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let mut done : Array Bool := Array.replicate nn false
    let mut report : List String := []
    let gm := monicP g
    let mInM (f : Poly) : Bool := mfacts.any fun (h, _) => monicP h == monicP f
    for s0 in terminal do
      if !done[s0]! then
        let cls := terminal.filter fun w => (reach[s0]!)[w]! && (reach[w]!)[s0]!
        for w in cls do done := done.set! w true
        let sz := cls.length
        -- overlap length of node (a,b,t): tile a = [0,L_a], tile b = [t, t+L_b]
        let ellOf (nd : Nat × Nat × Poly) : MemoM Poly := do
          let (x, y, t) := nd
          let s2 ← mSign g (vsub (vsub Lam[x]! Lam[y]!) t) lo hi
          let s1 ← mSign g t lo hi
          let upper := if s2 ≥ 0 then vadd Lam[y]! t else Lam[x]!
          let lower := if s1 ≥ 0 then t else vzero d
          return vsub upper lower
        let mut ells : Std.HashMap Nat Poly := {}
        let mut regimes : Std.HashMap String Nat := {}
        for w in cls do
          let nd := nodes[w]!
          let e ← ellOf nd
          ells := ells.insert w e
          let (x, y, t) := nd
          let s2 ← mSign g (vsub (vsub Lam[x]! Lam[y]!) t) lo hi
          let s1 ← mSign g t lo hi
          let r := s!"t{if s1 > 0 then ">0" else if s1 == 0 then "=0" else "<0"}/endgap{if s2 > 0 then ">0" else if s2 == 0 then "=0" else "<0"}"
          regimes := regimes.insert r ((regimes.getD r 0) + 1)
        let mut eigOk := true
        for w in cls do
          let mut acc := vzero d
          for j in edges[w]! do acc := vadd acc (ells.getD j (vzero d))
          if !(vIsZero (vsub acc (mulBeta g (ells.getD w (vzero d))))) then eigOk := false
        -- are the linear functionals t, end gap E = L_a - L_b - t, L_a, L_b exact beta-eigenfunctions of the class matrix?
        let lin (k : Nat) (nd : Nat × Nat × Poly) : Poly :=
          let (x, y, t) := nd
          if k == 0 then t else if k == 1 then vsub (vsub Lam[x]! Lam[y]!) t else if k == 2 then Lam[x]! else Lam[y]!
        let mut linOk : List Bool := []
        for k in [0:4] do
          let mut ok := true
          for w in cls do
            let mut acc := vzero d
            for j in edges[w]! do acc := vadd acc (lin k nodes[j]!)
            if !(vIsZero (vsub acc (mulBeta g (lin k nodes[w]!)))) then ok := false
          linOk := linOk ++ [ok]
        report := report ++ [s!"[size {sz}; eigen-identity {eigOk}; t-eigen {linOk[0]!} E-eigen {linOk[1]!} La-eigen {linOk[2]!} Lb-eigen {linOk[3]!}; regimes {regimes.toList}]"]
    return s!"g={pstr g}; chi_M={factorsS mfacts}; terminal classes {report.length} {report}"

def trapellMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (trapellLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --phaselock FILE [cap] : Parikh lift of the bad (never-coinciding) virtual region from the left/right-aligned seeds.
-- Finite lift = every non-contracting (unit-circle) colour channel is phase-locked; unbounded = a channel drifts.
def phaseLine (imgs : List (List Nat)) (cap : Nat) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let (_, mfacts) := factorize (incMat n imgs)
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    for a in [0:n] do
      for b in [0:n] do
        let tr := vsub Lam[a]! Lam[b]!
        if a != b && !(ids.contains (key a b tr)) && (← valid a b tr) then
          ids := ids.insert (key a b tr) nodes.size
          nodes := nodes.push (a, b, tr)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 20000 do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            es := es.push tgt
      edges := edges.push es
    if nodes.size > 20000 then return "graph too large"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && vIsZero t
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    if bad.isEmpty then return "no trapped node"
    -- Parikh prefix vectors: pre[b][j] = letter counts of sigma(b)[0:j]
    let pre : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut cnt : Array Int := Array.replicate n 0
      let mut out : Array (Array Int) := #[]
      for x in w do
        out := out.push cnt
        cnt := cnt.set! x (cnt[x]! + 1)
      return out
    let Mi : Array (Array Int) := (Array.range n).map fun x => (Array.range n).map fun c =>
      ((imgsA[c]!.toList.filter (· == x)).length : Int)
    let mulM (v : Array Int) : Array Int := (Array.range n).map fun x =>
      (Array.range n).foldl (fun s c => s + Mi[x]![c]! * v[c]!) 0
    let lkey (id : Nat) (dl : Array Int) := s!"{id}|{",".intercalate (dl.toList.map toString)}"
    -- lift seeds: left-aligned pairs (Delta = 0), right-aligned pairs (Delta = e_a - e_b); only bad nodes
    let mut seen : Std.HashSet String := {}
    let mut queue : Array (Nat × Array Int) := #[]
    let mut seeds := 0
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          let zero : Array Int := Array.replicate n 0
          match ids[key a b (vzero d)]? with
          | some id => if !good[id]! then
              seen := seen.insert (lkey id zero); queue := queue.push (id, zero); seeds := seeds + 1
          | none => pure ()
          let tr := vsub Lam[a]! Lam[b]!
          let eab : Array Int := (Array.range n).map fun x =>
            (if x == a then (1 : Int) else 0) - (if x == b then (1 : Int) else 0)
          match ids[key a b tr]? with
          | some id => if !good[id]! && !seen.contains (lkey id eab) then
              seen := seen.insert (lkey id eab); queue := queue.push (id, eab); seeds := seeds + 1
          | none => pure ()
    let mut hd := 0
    while hd < queue.size && queue.size ≤ cap do
      let (id, dl) := queue[hd]!
      hd := hd + 1
      let (x, y, t) := nodes[id]!
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          match ids[key xi yj u]? with
          | none => pure ()
          | some cid =>
            if !good[cid]! then
              let md := mulM dl
              let nd : Array Int := (Array.range n).map fun c => md[c]! + pre[y]![j]![c]! - pre[x]![i]![c]!
              let k := lkey cid nd
              if !seen.contains k then
                seen := seen.insert k
                queue := queue.push (cid, nd)
    let finite := hd ≥ queue.size
    -- distinct Delta per virtual node, and largest coordinate
    let mut per : Std.HashMap Nat Nat := {}
    let mut maxAbs : Nat := 0
    for (id, dl) in queue do
      per := per.insert id ((per.getD id 0) + 1)
      for c in dl do maxAbs := max maxAbs c.natAbs
    let maxPer := per.fold (fun m _ v => max m v) 0
    -- holonomy generators: differences of lifted Delta over the same virtual node (first 60)
    let mut firstD : Std.HashMap Nat (Array Int) := {}
    let mut hgen : Array (Array Int) := #[]
    for (id, dl) in queue do
      match firstD[id]? with
      | none => firstD := firstD.insert id dl
      | some d0 =>
        if hgen.size < 60 then hgen := hgen.push ((Array.range n).map fun r => dl[r]! - d0[r]!)
    let hs := ";".intercalate (hgen.toList.map fun v => ",".intercalate (v.toList.map toString))
    return s!"chi_M={factorsS mfacts}; bad virtual nodes {bad.length}; seeds {seeds}; lift {if finite then "FINITE" else "CAPPED"} states {queue.size} max-Delta-per-node {maxPer} max|Delta| {maxAbs}; HGEN {hs}"
def phaseMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let cap := (args[1]?.bind String.toNat?).getD 40000
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (phaseLine imgs cap).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --afterlock FILE : what the colour residue does AFTER a locking event. A lock event is a lifted trap state whose gluing-group
-- classes (start and end vectors) are trivial, i.e. the lockable (finite-order) view sees agreement; a ghost is a lock event whose passenger
-- blocks are still nonzero in exact coordinates. Each ghost is followed 12 steps through the lift: release-to-zero, persist-as-ghost, residue grows.
def afterLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let Mq := incMat n imgs
    let M : Array (Array Int) := Mq.map fun r => r.map fun q => q.num
    let (_, facts) ← mFacts imgs
    -- factor blocks: name, relation to g, integer lattice basis
    let mut blocks : Array (String × String × Array (Array Int)) := #[]
    for (f, m) in facts do
      let fm := f.map (· / f.back!)
      let Fm := powM (evalMat f Mq) m
      let FI : Array (Array Int) := Fm.map fun r => r.map fun q => q.num
      let basis := intKernel FI n
      let rel := if fm == g then "PERRON" else factorRelation g ((List.range m).foldl (fun acc _ => pmul acc fm) #[1])
      blocks := blocks.push (s!"({pstr fm})^{m}", rel, basis)
    let Scols : Array (Array Int) := blocks.foldl (fun acc (_, _, b) => acc ++ b) #[]
    if Scols.size != n then return s!"decomposition rank {Scols.size} != {n}"
    let S : Mat := (Array.range n).map fun i => (Array.range n).map fun j => (((Scols[j]!)[i]! : Int) : Rat)
    let Gord := (ratAbs (detQ S)).num.natAbs
    let some Sinv := invQ S | return "S not invertible"
    let blockStart : Array Nat := Id.run do
      let mut acc := #[]
      let mut s := 0
      for (_, _, b) in blocks do
        acc := acc.push s
        s := s + b.size
      return acc
    let coords (dl : Array Int) : Array Rat := (Array.range n).map fun i =>
      (List.range n).foldl (fun (s : Rat) j => s + Sinv[i]![j]! * (((dl[j]! : Int)) : Rat)) (0 : Rat)
    let gKey (y : Array Rat) : String := reprStr (y.toList.map fun q => q - (q.floor : Rat))
    let blockNZ (y : Array Rat) (k : Nat) : Bool :=
      (List.range (blocks[k]!).2.2.size).any fun r => y[blockStart[k]! + r]! != 0
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let keyT (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    -- finite t-graph from left- and right-aligned seeds; its closed trapped classes
    let mut tids : Std.HashMap String Nat := {}
    let mut tnodes : Array (Nat × Nat × Poly) := #[]
    let mut seedL : Array (Nat × Nat × Poly × Array Int) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b then
          for (t, dl) in [(vzero d, Array.replicate n (0 : Int)),
                          (vsub Lam[a]! Lam[b]!, (Array.range n).map fun r => (if r == a then (1 : Int) else 0) - (if r == b then 1 else 0))] do
            if (← valid a b t) then
              seedL := seedL.push (a, b, t, dl)
              if !tids.contains (keyT a b t) then
                tids := tids.insert (keyT a b t) tnodes.size
                tnodes := tnodes.push (a, b, t)
    let mut tedges : Array (Array Nat) := #[]
    let mut head := 0
    while head < tnodes.size && tnodes.size ≤ 20000 do
      let (x, y, t) := tnodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := keyT xi yj u
            let existing := tids[k]?
            let tgt := existing.getD tnodes.size
            if existing.isNone then
              tids := tids.insert k tnodes.size
              tnodes := tnodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      tedges := tedges.push es
    if tnodes.size > 20000 then return "t-graph too large"
    let nt := tnodes.size
    let mut good : Array Bool := tnodes.map fun (x, y, t) => x == y && vIsZero t
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nt] do
        if !good[i]! && (tedges[i]!).any (fun j => good[j]!) then
          good := good.set! i true
          changed := true
    let bad := (List.range nt).filter fun i => !good[i]!
    let blockText := ", ".intercalate (blocks.toList.map fun (nm, rel, b) => s!"{nm}:{rel}:rank{b.size}")
    if bad.isEmpty then return s!"G order {Gord}; blocks [{blockText}]; no trapped node"
    let mut reach : Array (Array Bool) := Array.replicate nt #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nt false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in tedges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let mut classOf : Array Nat := Array.replicate nt 1000000
    let mut nClasses := 0
    for s0 in terminal do
      if classOf[s0]! == 1000000 then
        for w in terminal do
          if (reach[s0]!)[w]! && (reach[w]!)[s0]! then classOf := classOf.set! w nClasses
        nClasses := nClasses + 1
    let ov ← actualOverlapsM imgs g Lam lo hi
    let mut act : Std.HashSet String := {}
    for (x, y, t) in ov.nodes do act := act.insert (keyT x y t)
    let mut realised : Array Bool := Array.replicate nClasses false
    for i in [0:nt] do
      let c := classOf[i]!
      if c != 1000000 then
        let (x, y, t) := tnodes[i]!
        if act.contains (keyT x y t) then realised := realised.set! c true
    -- Parikh lift in action coordinates, trap-class states only
    let nb := blocks.size
    let kP : Nat := ((List.range blocks.size).find? fun k => (blocks[k]!).2.1 == "PERRON").getD 0
    let keyL (x y : Nat) (dl : Array Int) := s!"{x},{y},{dl.toList}"
    let passNorm (yv : Array Rat) : Rat := (List.range nb).foldl (fun s k =>
      if k == kP then s else s + (List.range (blocks[k]!).2.2.size).foldl (fun s2 r => s2 + ratAbs yv[blockStart[k]!+r]!) 0) 0
    let clsOf (x y : Nat) (t : Poly) : Nat := match tids[keyT x y t]? with
      | some ti => classOf[ti]!
      | none => 1000000
    -- hierarchical colour: the root family of a state is the first non-Perron block in which its Delta became nonzero
    -- along its history (inherited by every child); 1000000 = not yet coloured
    let firstNZ (dl : Array Int) : Nat := Id.run do
      let yv := coords dl
      for k in [0:nb] do
        if k != kP && (List.range (blocks[k]!).2.2.size).any (fun r => yv[blockStart[k]! + r]! != 0) then return k
      return 1000000
    let mut sid : Std.HashMap String Nat := {}
    let mut st : Array (Nat × Nat × Poly × Array Int × Nat) := #[]
    let mut rootOf : Array Nat := #[]
    for (a, b, t, dl0) in seedL do
      let c := clsOf a b t
      if c != 1000000 && !sid.contains (keyL a b dl0) then
        sid := sid.insert (keyL a b dl0) st.size
        st := st.push (a, b, t, dl0, c)
        rootOf := rootOf.push (firstNZ dl0)
    let mut kids : Array (Array Nat) := #[]
    let mut lh := 0
    let cap := 4000
    while lh < st.size && st.size ≤ cap do
      let (x, y, t, dl, cls) := st[lh]!
      lh := lh + 1
      let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
      let mut ks : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let inc : Array Int := (Array.range n).map fun r => cnt[y]![j]![r]! - cnt[x]![i]![r]!
            let dlc : Array Int := (Array.range n).map fun r => Md[r]! + inc[r]!
            let k := keyL xi yj dlc
            let id := match sid[k]? with
              | some z => z
              | none => st.size
            if sid[k]?.isNone then
              sid := sid.insert k st.size
              st := st.push (xi, yj, u, dlc, cls)
              let pr := rootOf[lh - 1]!
              rootOf := rootOf.push (if pr != 1000000 then pr else firstNZ dlc)
            ks := ks.push id
      kids := kids.push ks
    let ns := st.size
    -- per state: lockable view (both gluing-group coordinates integral) and exact passenger size
    let info : Array (Bool × Rat) := st.map fun (x, y, _, dl, _) =>
      let yv := coords dl
      let ev : Array Int := (Array.range n).map fun r => (if r == x then (1 : Int) else 0) - (if r == y then 1 else 0) - dl[r]!
      let ye := coords ev
      let zg := yv.all (fun q => q.den == 1) && ye.all (fun q => q.den == 1)
      (zg, passNorm yv + passNorm ye)
    -- Parikh return lattice P_R: spanned by the defects pi(a) + e_a - pi(b) over legal pairs (a,b), pi = Parikh potentials of a spanning tree
    let edgesP := legalPairs imgsA
    let mut pot : Array (Option (Array Rat)) := Array.replicate n none
    pot := pot.set! 0 (some (Array.replicate n 0))
    let mut pq : Array Nat := #[0]
    let mut ph := 0
    while ph < pq.size do
      let a0 := pq[ph]!
      ph := ph + 1
      for (u, b) in edgesP do
        if u == a0 && (pot[b]!).isNone then
          let pa := (pot[a0]!).getD (Array.replicate n 0)
          pot := pot.set! b (some ((Array.range n).map fun r => pa[r]! + (if r == a0 then 1 else 0)))
          pq := pq.push b
    let piP : Array (Array Rat) := pot.map fun o => o.getD (Array.replicate n 0)
    let defects : Array (Array Rat) := edgesP.map fun (a1, b1) =>
      (Array.range n).map fun r => piP[a1]![r]! + (if r == a1 then 1 else 0) - piP[b1]![r]!
    let pbasis := hnfBasis defects n
    let pivCol (b : Array Rat) : Nat := ((List.range n).find? fun i => b[i]! != 0).getD 0
    let reduceP (v : Array Rat) : Array Rat := Id.run do
      let mut r := v
      for b in pbasis do
        let c0 := pivCol b
        let q : Int := (r[c0]! / b[c0]!).floor
        r := (Array.range n).map fun k => r[k]! - (q : Rat) * b[k]!
      return r
    let pIndex : Nat := pbasis.foldl (fun p b => p * (ratAbs b[pivCol b]!).num.natAbs) 1
    let mut report : List String := []
    for c in [0:nClasses] do
      let mem := (List.range ns).filter fun i => (st[i]!).2.2.2.2 == c
      let locks := mem.filter fun i => (info[i]!).1
      let ghosts := locks.filter fun i => (info[i]!).2 != 0
      let mut released := 0
      let mut persistent := 0
      let mut grew := 0
      for gi in ghosts do
        -- forward closure to depth 12 inside the stored lift
        let mut frontier : Array Nat := #[gi]
        let mut seenS : Std.HashSet Nat := {}
        let mut rel := false
        let mut pers := false
        let mut maxP : Rat := (info[gi]!).2
        for depth in [1:13] do
          let mut nxt : Array Nat := #[]
          for u in frontier do
            for v in kids.getD u #[] do
              if !seenS.contains v then
                seenS := seenS.insert v
                nxt := nxt.push v
                if (info[v]!).2 == 0 then rel := true
                if (info[v]!).1 && (info[v]!).2 != 0 && depth ≥ 1 then pers := true
                if (info[v]!).2 > maxP then maxP := (info[v]!).2
          frontier := nxt
        if rel then released := released + 1
        if pers then persistent := persistent + 1
        if maxP > (info[gi]!).2 then grew := grew + 1
      -- span of the colour vectors (start and end) of this class inside each non-Perron factor block
      let mut spans : List String := []
      for k in [0:nb] do
        if k != kP then
          let sz := (blocks[k]!).2.2.size
          let mut rowsK : Array (Array Rat) := #[]
          for i in mem do
            let (x, y, _, dl, _) := st[i]!
            let yv := coords dl
            let ev : Array Int := (Array.range n).map fun r => (if r == x then (1 : Int) else 0) - (if r == y then 1 else 0) - dl[r]!
            let ye := coords ev
            rowsK := rowsK.push ((Array.range sz).map fun r => yv[blockStart[k]! + r]!)
            rowsK := rowsK.push ((Array.range sz).map fun r => ye[blockStart[k]! + r]!)
          spans := spans ++ [s!"{(blocks[k]!).1}:{rank rowsK}/{sz}"]
      let spanS := ", ".intercalate spans
      -- dimension-group colouring: families = non-Perron factors with nonzero roots (the nilpotent x-block dies in lim(Z^n,M));
      -- colour of a state in family k = its exact block coordinates of Delta; sheets per family = distinct colours over one t-node
      let mut fam : List String := []
      let mut allZero := 0
      for i in mem do
        let (_, _, _, dl, _) := st[i]!
        let yv := coords dl
        let z := (List.range nb).all fun k =>
          k == kP ||
            (List.range (blocks[k]!).2.2.size).all fun r => yv[blockStart[k]! + r]! == 0
        if z then allZero := allZero + 1
      for k in [0:nb] do
        if k != kP then
          let sz := (blocks[k]!).2.2.size
          let mut perNode : Std.HashMap String (Std.HashSet String) := {}
          let mut zeroS := 0
          for i in mem do
            let (x, y, t, dl, _) := st[i]!
            let yv := coords dl
            let col := (List.range sz).map fun r => ratS yv[blockStart[k]! + r]!
            if col.all (· == "0") then zeroS := zeroS + 1
            let nk := s!"{x},{y},{vecS t}"
            perNode := perNode.insert nk ((perNode.getD nk {}).insert (", ".intercalate col))
          let maxS := perNode.fold (fun m _ v => max m v.size) 0
          fam := fam ++ [s!"{(blocks[k]!).1}:maxColoursPerNode={maxS},colourless={zeroS}"]
      let spanS := spanS ++ s!"; dimcol [{", ".intercalate fam}] allColourless={allZero}/{mem.length}"
      -- per root family: states, and taint combinations (other families nonzero now)
      let mut roots : Std.HashMap String Nat := {}
      for i in mem do
        let (_, _, _, dl, _) := st[i]!
        let yv := coords dl
        let r := rootOf[i]!
        let rn := if r == 1000000 then "uncoloured" else (blocks[r]!).1
        let taint := (List.range nb).filter (fun k => k != kP && k != r &&
            (List.range (blocks[k]!).2.2.size).any (fun q => yv[blockStart[k]! + q]! != 0)) |>.map (fun k => (blocks[k]!).1)
        let key := s!"{rn}+taint{taint}"
        roots := roots.insert key ((roots.getD key 0) + 1)
      let spanS := spanS ++ s!"; roots {roots.toList}"
      -- subgroup of the gluing group G generated by the G-classes (fractional parts of the block coordinates) of the start and end vectors
      let frac (y : Array Rat) : Array Rat := y.map fun q => q - (q.floor : Rat)
      let fadd (u v : Array Rat) : Array Rat := (Array.range u.size).map fun i => let z := u[i]! + v[i]!; z - (z.floor : Rat)
      let mut gens : Array (Array Rat) := #[]
      let mut gseen : Std.HashSet String := {}
      for i in mem do
        let (x, y, _, dl, _) := st[i]!
        let ev : Array Int := (Array.range n).map fun r => (if r == x then (1 : Int) else 0) - (if r == y then 1 else 0) - dl[r]!
        for v in [frac (coords dl), frac (coords ev)] do
          if !gseen.contains (gKey v) then
            gseen := gseen.insert (gKey v)
            gens := gens.push v
      let zeroG : Array Rat := Array.replicate n 0
      let mut elems : Array (Array Rat) := #[zeroG]
      let mut eseen : Std.HashSet String := ({} : Std.HashSet String).insert (gKey zeroG)
      let mut eh := 0
      while eh < elems.size && elems.size ≤ 5000 do
        let e := elems[eh]!
        eh := eh + 1
        for gv in gens do
          let w := fadd e gv
          if !eseen.contains (gKey w) then
            eseen := eseen.insert (gKey w)
            elems := elems.push w
      let gsub := if eh < elems.size then s!">{elems.size}" else s!"{elems.size}"
      let spanS := spanS ++ s!"; G-trace generates subgroup of order {gsub} of {Gord}; distinct G-classes {gens.size}"
      -- coset of each state's Delta relative to the tree potentials, modulo P_R (0 = the coset every actual overlap lives in)
      let mut kapSeen : Std.HashSet String := {}
      let mut kapZero := 0
      for i in mem do
        let (x, y, _, dl, _) := st[i]!
        let kv := reduceP ((Array.range n).map fun r => ((dl[r]! : Int) : Rat) - piP[y]![r]! + piP[x]![r]!)
        if kv.all (· == 0) then kapZero := kapZero + 1
        kapSeen := kapSeen.insert (gKey kv)
      let spanS := spanS ++ s!"; P_R rank {pbasis.size} index {pIndex}; kappa classes {kapSeen.size} zero {kapZero}/{mem.length}"
      report := report ++ [s!"[class {c} realised={realised[c]!} states {mem.length} lock-events {locks.length} ghosts {ghosts.length} -> release-to-zero {released} persist-as-ghost {persistent} residue-grows {grew} span {spanS}]"]
    return s!"G order {Gord}; blocks [{blockText}]; lift {if lh ≥ st.size then "closed" else "capped"} {ns}; {report}"

def afterMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (afterLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --classdump FILE : terminal non-coincident classes of the virtual graph with every edge's Parikh increment (cnt_y(j) - cnt_x(i)).
def dumpLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let (_, mfacts) := factorize (incMat n imgs)
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for a in [0:n] do
      for b in [0:n] do
        if a != b && (← valid a b (vzero d)) then
          ids := ids.insert (key a b (vzero d)) nodes.size
          nodes := nodes.push (a, b, vzero d)
    for a in [0:n] do
      for b in [0:n] do
        let tr := vsub Lam[a]! Lam[b]!
        if a != b && !(ids.contains (key a b tr)) && (← valid a b tr) then
          ids := ids.insert (key a b tr) nodes.size
          nodes := nodes.push (a, b, tr)
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 20000 do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            es := es.push tgt
      edges := edges.push es
    if nodes.size > 20000 then return "graph too large"
    let nn := nodes.size
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && vIsZero t
    good := reachClosure edges good
    let bad := (List.range nn).filter fun i => !good[i]!
    if bad.isEmpty then return "no trapped node"
    let mut reach : Array (Array Bool) := Array.replicate nn #[]
    for s0 in bad do
      let mut seen : Array Bool := Array.replicate nn false
      seen := seen.set! s0 true
      let mut stack : List Nat := [s0]
      while !stack.isEmpty do
        match stack with
        | [] => pure ()
        | u :: rest =>
          stack := rest
          for j in edges[u]! do
            if !seen[j]! then
              seen := seen.set! j true
              stack := j :: stack
      reach := reach.set! s0 seen
    let terminal := bad.filter fun s0 => bad.all fun w => !(reach[s0]!)[w]! || (reach[w]!)[s0]!
    let pre : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut cnt : Array Int := Array.replicate n 0
      let mut out : Array (Array Int) := #[]
      for x in w do
        out := out.push cnt
        cnt := cnt.set! x (cnt[x]! + 1)
      return out
    let mut done : Array Bool := Array.replicate nn false
    let mut lines : List String := []
    let mut ci := 0
    for s0 in terminal do
      if !done[s0]! then
        let cls := terminal.filter fun w => (reach[s0]!)[w]! && (reach[w]!)[s0]!
        for w in cls do done := done.set! w true
        let idx : Std.HashMap Nat Nat := cls.zipIdx.foldl (fun m (w, i) => m.insert w i) {}
        let nodeS := ";".intercalate (cls.map fun w => let (x, y, t) := nodes[w]!; s!"{x},{y},{vecS t}")
        let mut es : List String := []
        for w in cls do
          let (x, y, t) := nodes[w]!
          for i in [0:imgsA[x]!.size] do
            for j in [0:imgsA[y]!.size] do
              let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
              let xi := (imgsA[x]!)[i]!
              let yj := (imgsA[y]!)[j]!
              match ids[key xi yj u]? with
              | none => pure ()
              | some cid =>
                if idx.contains cid then
                  let inc : List Int := (List.range n).map fun r => pre[y]![j]![r]! - pre[x]![i]![r]!
                  es := es ++ [s!"{idx[w]!}>{idx[cid]!}:{",".intercalate (inc.map toString)}"]
        lines := lines ++ [s!"CLASS{ci} nodes[{nodeS}] edges[{" ".intercalate es}]"]
        ci := ci + 1
    return s!"LAM {listS (Lam.toList.map vecS)} || " ++ " || ".intercalate lines
def dumpMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (dumpLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


-- usage: --wbox FILE [cap] : the WHOLE window graph of an irreducible row, exactly in Q. Every node of a finite closed class is a periodic
-- point of the contractions t -> mu t + c_e, so |t^(i)| <= C/(1-r) with r a certified bound on the conjugate moduli (schurIn on the scaled
-- polynomial) and C = max_e sum_k |c_{e,k}| r^k. Coordinates of t in (1,beta,..) via the trace-dual basis b_k/g'; Delta via Lambda^{-1}.
-- Every Delta in the derived box is a seed; forward closure; every node must reach a coincidence (c,c,0). No chosen box.
def wboxLine (cap : Nat) (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    if d != n then return s!"not irreducible (degree {d}, {n} letters)"
    let mut rlo : Rat := 0
    let mut rhi : Rat := 1
    for _ in [0:24] do
      let mid := (rlo + rhi) / 2
      match schurIn (scalePoly g mid) with
      | some k => if k == d - 1 then rhi := mid else rlo := mid
      | none => rlo := mid
    let r := rhi
    if r ≥ 1 || schurIn (scalePoly g r) != some (d - 1) then return "conjugate radius not certified below 1"
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let conjAbs (c : Array Rat) : Rat := (List.range c.size).foldl (fun s k => s + ratAbs c[k]! * rpow r k) 0
    let mut C : Rat := 0
    for a in [0:n] do
      for b in [0:n] do
        for i in [0:imgsA[a]!.size] do
          for j in [0:imgsA[b]!.size] do
            C := max C (conjAbs (vsub offsets[b]![j]! offsets[a]![i]!))
    let Rt := C / (1 - r)
    let Tmax := Lam.foldl (fun m v => max m (polyInterval v lo hi).2) 0
    -- trace-dual coordinates: t_k = Tr(t * h_k), h_k = b_k / g'(beta); bound |h_k| in every embedding by radiusHi of the
    -- characteristic polynomial of multiplication by h_k (exact, rational)
    let gp := pderiv g
    let some gpInv := fieldInv? g (gp.extract 0 d ++ Array.replicate (d - min d gp.size) 0) | return "g'(beta) not invertible"
    let mulMat (h : Poly) : Mat := Id.run do
      let mut cols : Array (Array Rat) := #[]
      let mut bj : Array Rat := (Array.range d).map fun i => if i == 0 then (1 : Rat) else 0
      for _ in [0:d] do
        cols := cols.push (fieldMul g h bj)
        bj := mulBeta g bj
      return (Array.range d).map fun i => (Array.range d).map fun j => cols[j]![i]!
    let mut B : Array Rat := #[]
    for k in [0:d] do
      let bk : Poly := (Array.range d).map fun m => if k + 1 + m < g.size then g[k+1+m]! else 0
      let hk := fieldMul g bk gpInv
      let (hl, hh) := polyInterval hk lo hi
      let realT := Tmax * max (ratAbs hl) (ratAbs hh)
      let conjT := ((d - 1 : Nat) : Rat) * Rt * radiusHi (charpoly (mulMat hk))
      B := B.push (realT + conjT)
    let Lmat : Array (Array Rat) := (Array.range d).map fun k => (Array.range n).map fun x => Lam[x]![k]!
    let some Linv := invQ Lmat | return "Lambda matrix singular"
    let box : Array Nat := (Array.range n).map fun x =>
      ((List.range d).foldl (fun s k => s + ratAbs Linv[x]![k]! * B[k]!) 0).floor.toNat
    let total := box.foldl (fun p b => p * (2 * b + 1)) 1
    if total > cap then return s!"r {ratS r} R {ratS Rt} box {box.toList} seeds {total} > cap"
    -- integer power bounds computed once per row; exact fallback only when the fast sign is undecided
    let pb := powBounds lo hi (g.size + 2)
    let sgn (v : Poly) : MemoM Int := do
      match fastSign? pb v with
      | some s => return s
      | none => mSign g v lo hi
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← sgn (vsub Lam[a]! t)
      if s1 > 0 then return (← sgn (vadd Lam[b]! t)) > 0 else return false
    let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
    let mut coeffs : List Poly := [vzero d]
    for x in [0:n] do
      let bx := box[x]!
      coeffs := coeffs.flatMap fun pre => (List.range (2 * bx + 1)).map fun (k : Nat) =>
        vadd pre (Lam[x]!.map (fun q => q * (((k : Int) - (bx : Int) : Int) : Rat)))
    let mut ids : Std.HashMap String Nat := {}
    let mut nodes : Array (Nat × Nat × Poly) := #[]
    for t in coeffs do
      for a in [0:n] do
        for b in [0:n] do
          if (← valid a b t) && !(ids.contains (key a b t)) then
            ids := ids.insert (key a b t) nodes.size
            nodes := nodes.push (a, b, t)
    let nSeeds := nodes.size
    let mut edges : Array (Array Nat) := #[]
    let mut head := 0
    while head < nodes.size && nodes.size ≤ 4 * cap do
      let (x, y, t) := nodes[head]!
      head := head + 1
      let mut es : Array Nat := #[]
      for i in [0:imgsA[x]!.size] do
        for j in [0:imgsA[y]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
          let xi := (imgsA[x]!)[i]!
          let yj := (imgsA[y]!)[j]!
          if (← valid xi yj u) then
            let k := key xi yj u
            let existing := ids[k]?
            let tgt := existing.getD nodes.size
            if existing.isNone then
              ids := ids.insert k nodes.size
              nodes := nodes.push (xi, yj, u)
            if !es.contains tgt then es := es.push tgt
      edges := edges.push es
    if head < nodes.size then return s!"box {box.toList} seeds {nSeeds}: closure exceeded {4 * cap}"
    let mut good : Array Bool := nodes.map fun (x, y, t) => x == y && vIsZero t
    let mut changed := true
    while changed do
      changed := false
      for i in [0:nodes.size] do
        if !good[i]! && (edges[i]!).any (fun j => good[j]!) then
          good := good.set! i true
          changed := true
    let bad := (List.range nodes.size).filter fun i => !good[i]!
    -- layers: distance to the diagonal; for layer-1 nodes, where the coincident child sits and how the node is aligned
    let nn := nodes.size
    let mut layer : Array Nat := nodes.map fun (x, y, t) => if x == y && vIsZero t then 0 else 1000000
    let mut rr := 0
    let mut grew := true
    while grew do
      grew := false
      let mut upd : Array Nat := #[]
      for i in [0:nn] do
        if layer[i]! == 1000000 && (edges[i]!).any (fun j => layer[j]! == rr) then upd := upd.push i
      for i in upd do layer := layer.set! i (rr + 1)
      if upd.size > 0 then grew := true
      rr := rr + 1
    let mut pos : Std.HashMap String Nat := {}
    for i in [0:nn] do
      if layer[i]! == 1 then
        let (x, y, t) := nodes[i]!
        let s1 ← mSign g t lo hi
        let s2 ← mSign g (vsub (vsub Lam[x]! Lam[y]!) t) lo hi
        let al := if s1 == 0 then "t=0" else if s2 == 0 then "end=0" else "offset"
        let mut where_ := "none"
        for ii in [0:imgsA[x]!.size] do
          for jj in [0:imgsA[y]!.size] do
            let u := vadd (mulBeta g t) (vsub offsets[y]![jj]! offsets[x]![ii]!)
            if (imgsA[x]!)[ii]! == (imgsA[y]!)[jj]! && vIsZero u then
              where_ := if ii == 0 && jj == 0 then "first-first" else if ii + 1 == imgsA[x]!.size && jj + 1 == imgsA[y]!.size then "last-last" else "interior"
        let k := s!"{al}/{where_}"
        pos := pos.insert k ((pos.getD k 0) + 1)
    let maxLayer := layer.foldl (fun m v => if v == 1000000 then m else max m v) 0
    -- extremal chains: the child holding the parent's left (right) endpoint; deterministic, so it either reaches a
    -- coincidence (c,c,0) or cycles. Counts of nodes whose left / right / both chains never coincide.
    let mut leftNext : Array Nat := Array.replicate nn nn
    let mut rightNext : Array Nat := Array.replicate nn nn
    for i in [0:nn] do
      let (x, y, t) := nodes[i]!
      let bt := mulBeta g t
      let st ← sgn t
      let Lend := if st ≥ 0 then bt else vzero d
      let xEnd := offsets[x]![imgsA[x]!.size - 1]! |> fun o => vadd o Lam[(imgsA[x]!)[imgsA[x]!.size - 1]!]!
      let yEnd := vadd bt (vadd offsets[y]![imgsA[y]!.size - 1]! Lam[(imgsA[y]!)[imgsA[y]!.size - 1]!]!)
      let Rend := if (← sgn (vsub xEnd yEnd)) ≤ 0 then xEnd else yEnd
      for ii in [0:imgsA[x]!.size] do
        for jj in [0:imgsA[y]!.size] do
          let lx := offsets[x]![ii]!
          let ly := vadd bt offsets[y]![jj]!
          let xi := (imgsA[x]!)[ii]!
          let yj := (imgsA[y]!)[jj]!
          let u := vsub ly lx
          if (← valid xi yj u) then
            let left := if (← sgn (vsub lx ly)) ≥ 0 then lx else ly
            let rx := vadd lx Lam[xi]!
            let ry := vadd ly Lam[yj]!
            let right := if (← sgn (vsub rx ry)) ≤ 0 then rx else ry
            match ids[key xi yj u]? with
            | none => pure ()
            | some cid =>
              if vIsZero (vsub left Lend) then leftNext := leftNext.set! i cid
              if vIsZero (vsub right Rend) then rightNext := rightNext.set! i cid
    let chainCoin (nxt : Array Nat) (s : Nat) : Bool := Id.run do
      let mut cur := s
      for _ in [0:nn + 1] do
        if cur ≥ nn then return false
        let (x, y, t) := nodes[cur]!
        if x == y && vIsZero t then return true
        cur := nxt[cur]!
      return false
    let mut lf := 0
    let mut rf := 0
    let mut bf := 0
    for i in [0:nn] do
      let a := chainCoin leftNext i
      let b := chainCoin rightNext i
      if !a then lf := lf + 1
      if !b then rf := rf + 1
      if !a && !b then bf := bf + 1
    return s!"r {ratS r} R {ratS Rt} box {box.toList} seeds {nSeeds} nodes {nodes.size} trapped {bad.length} maxlayer {maxLayer} chains Lfail {lf} Rfail {rf} LRfail {bf} layer1 {pos.toList}"

def wboxMain (args : List String) : IO Unit := do
  let cap := (args[1]?.bind String.toNat?).getD 2000000
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (wboxLine cap imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --reson FILE : classify every non-Perron factor f of chi_M (exactly):
-- zero (f = x), cyclo (roots of unity), norm (two roots mu, mu' of f with mu*mu' = a conjugate of beta; includes |mu|^2 = beta),
-- contracting / expanding (schurIn). norm-resonance test: f shares a root with N(x) = det(sum_j f_j x^(k-j) C_g^j), N by exact interpolation.
def pgcd (p q : Poly) : Poly := Id.run do
  let mut a := trim p
  let mut b := trim q
  for _ in [0:400] do
    if b.size == 0 then break
    let r := (pdivmod a b).2
    a := b
    b := r
  return a

def lagrange (xs ys : Array Rat) : Poly := Id.run do
  let n := xs.size
  let mut res : Poly := #[]
  for i in [0:n] do
    let mut num : Poly := #[1]
    let mut den : Rat := 1
    for j in [0:n] do
      if j != i then
        num := pmul num #[-xs[j]!, 1]
        den := den * (xs[i]! - xs[j]!)
    res := padd res (pscale (ys[i]! / den) num)
  return res

def resonLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, _, _, _) =>
    let d := g.size - 1
    let (_, facts) ← mFacts imgs
    let C : Mat := (Array.range d).map fun i => (Array.range d).map fun j =>
      if j == d - 1 then -(g[i]!) else if i == j + 1 then 1 else 0
    let monic (p : Poly) : Poly := p.map (· / p.back!)
    let mut out : List String := []
    for (f0, m) in facts do
      let f := monic f0
      if f == monic g then continue
      let k := f.size - 1
      let cls :=
        if f == #[0, 1] then "zero"
        else if cyc.any (fun (_, c) => c == f) then ((cyc.find? (fun (_, c) => c == f)).map (·.1)).getD "cyclo"
        else Id.run do
          -- N(x) at x0 = 1..k*d+1
          let mut xs : Array Rat := #[]
          let mut ys : Array Rat := #[]
          let mut powC : Array Mat := #[mid d]
          for _ in [0:k] do powC := powC.push (mmul powC.back! C)
          for t in [1:k*d+2] do
            let x0 : Rat := (t : Rat)
            let mut S : Mat := mscale 0 (mid d)
            for j in [0:k+1] do
              S := madd S (mscale (f[j]! * x0 ^ (k - j)) powC[j]!)
            xs := xs.push x0
            ys := ys.push (detQ S)
          let N := lagrange xs ys
          let h := pgcd f N
          if h.size ≥ 2 then "norm"
          else match schurIn f with
            | some ins => if ins == k then "contracting" else if ins == 0 then "expanding" else "mixed"
            | none => "undecided"
      out := out ++ [s!"{cls}^{m}"]
    return s!"g={pstr g}\t{out}"

def resonMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (resonLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

-- usage: --reorder FILE : uniform hierarchical twins. Candidates sigma'(a) = legal sigma-words with the length and Parikh vector of
-- sigma(a); a twin is a combination sigma' != sigma generating the same language as sigma (all legal words up to length maxImage+2).
-- Such a reordering acts identically on blocks of every depth (sigma'^k vs sigma^k).
def reorderLine (imgs : List (List Nat)) : String := Id.run do
  let n := imgs.length
  let parikh (w : List Nat) : List Nat := (List.range n).map fun a => w.count a
  let maxL := imgs.foldl (fun m w => max m w.length) 0
  let K := maxL + 2
  let mut cands : Array (Array (List Nat)) := #[]
  for w in imgs do
    let pool := (langExact imgs w.length).toList.filter fun u => u.length == w.length && parikh u == parikh w
    cands := cands.push pool.toArray
  let total := cands.foldl (fun p c => p * c.size) 1
  if total > 20000 then return s!"candidates {cands.toList.map (·.size)} total {total} > 20000 (skipped)"
  let target : List (List Nat) := (List.range (K - 1)).flatMap fun k => (langExact imgs (k + 2)).toList
  let tset : Std.HashSet String := target.foldl (fun s w => s.insert (reprStr w)) {}
  let mut twins : List String := []
  let mut idx : Array Nat := Array.replicate n 0
  for _ in [0:total] do
    let sig : List (List Nat) := (List.range n).map fun a => (cands[a]!)[idx[a]!]!
    if sig != imgs && primitive (incMat n sig) then
      let lang : List (List Nat) := (List.range (K - 1)).flatMap fun k => (langExact sig (k + 2)).toList
      if lang.length == target.length && lang.all (fun w => tset.contains (reprStr w)) then
        twins := twins ++ ["|".intercalate (sig.map fun w => ",".intercalate (w.map toString))]
    -- advance the mixed-radix counter
    let mut k := 0
    let mut carry := true
    while carry && k < n do
      if idx[k]! + 1 < (cands[k]!).size then
        idx := idx.set! k (idx[k]! + 1)
        carry := false
      else
        idx := idx.set! k 0
        k := k + 1
  return s!"candidates {cands.toList.map (·.size)} twins {twins.length} {twins.take 3}"

def reorderMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      out.putStrLn s!"{s}\t{reorderLine imgs}"
      out.flush

-- usage: --ovprof FILE : milliseconds spent in each stage of the overlap-graph builder (cumulative stops)
def ovprofMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let pd := perronData? imgs
      match pd with
      | none => pure ()
      | some (g, Lam, lo, hi) =>
        let mut ts : List Nat := []
        let mut nodes := 0
        let mut ksz := 0
        let mut lang := 0
        for stop in [1, 2, 3, 4, 9] do
          let (t, k) ← timeStage (fun _ => ((actualOverlapsM imgs g Lam lo hi 0 stop).run' {} : ActualOverlapResult)) (fun r => r.nodes.size + 1000000 * r.languageLength + 1000000000 * r.languageFactors)
          ts := ts ++ [t]
          if stop == 9 then
            nodes := k % 1000000 
          if stop == 3 then
            ksz := (k / 1000000) % 1000
            lang := k / 1000000000
        let (tl, _) ← timeStage (fun _ => langExact imgs ksz) (fun a => a.size)
        let (tc, _) ← timeStage (fun _ => langClosure imgs ksz) (fun a => a.size)
        let (ti, _) ← timeStage (fun _ => illegalWitness? imgs) (fun o => if o.isSome then 1 else 0)
        out.putStrLn s!"{s}\tlangExact={tl}ms langClosure={tc}ms k={ksz} cumulative stops={ts}"
        out.flush


-- usage: --count : exact numbers of primitive substitutions per alphabet size N and maximum image length L.
-- Primitivity depends only on the supports of the images, so the count is a weighted sum over tuples of
-- supports; the weight of a support of size m is the number of words of length 1..L over the alphabet with
-- exactly that support (surjections). Counts are for LABELLED substitutions (no relabelling quotient).
def binomN : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binomN n k + binomN n (k+1)

def surjections (l m : Nat) : Int :=
  (List.range (m+1)).foldl (fun s k =>
    let c : Int := (binomN m k : Nat)
    let t : Int := ((m - k) ^ l : Nat)
    s + (if k % 2 == 0 then 1 else -1) * c * t) 0

def supportWeight (m L : Nat) : Nat :=
  ((List.range L).foldl (fun s i => s + surjections (i+1) m) (0 : Int)).toNat

def primitiveMasks (n : Nat) (masks : Array Nat) : Bool := Id.run do
  -- boolean closure: reach[i] = set of letters j with some power of the support matrix positive at (j,i) ...
  -- support matrix B[j][i] = letter j occurs in image of i; primitive iff some power is entrywise positive
  let full := (1 <<< n) - 1
  let mut cur : Array Nat := masks      -- cur[i] = support of sigma^k(i)
  for _ in [0:n*n+1] do
    if cur.all (· == full) then return true
    cur := cur.map fun m => (List.range n).foldl (fun acc j => if (m >>> j) &&& 1 == 1 then acc ||| masks[j]! else acc) 0
  return cur.all (· == full)

partial def countTuples (n L : Nat) : Nat := Id.run do
  let sizes := (List.range (min n L)).map (· + 1)
  let allMasks := (List.range (1 <<< n)).filter fun m => m != 0 && sizes.contains (popc m)
  let weight (m : Nat) : Nat := supportWeight (popc m) L
  let ms := allMasks.toArray
  let ws := ms.map weight
  let mut total := 0
  -- iterate over all tuples via a counter in base ms.size
  let base := ms.size
  let tot := base ^ n
  for idx in [0:tot] do
    let mut y := idx
    let mut tup : Array Nat := #[]
    let mut w := 1
    for _ in [0:n] do
      tup := tup.push ms[y % base]!
      w := w * ws[y % base]!
      y := y / base
    if primitiveMasks n tup then total := total + w
  return total

def countMain (_ : List String) : IO Unit := do
  let out ← IO.getStdout
  for n in [2, 3, 4, 5] do
    let mut prev := 0
    for L in [1:7] do
      let words := (List.range L).foldl (fun s i => s + n ^ (i+1)) 0
      let total := words ^ n
      -- the support-weighted enumeration is feasible while masks^n stays moderate
      let masks := ((List.range (min n L)).foldl (fun s i => s + binomN n (i+1)) 0)
      if masks ^ n ≤ 12000000 then
        let c := countTuples n L
        out.putStrLn s!"N={n} L<={L}: all substitutions {total}, primitive {c}, new at L={L}: {c - prev}"
        prev := c
        out.flush
      else
        out.putStrLn s!"N={n} L<={L}: all substitutions {total}, primitive: not computed (support tuples {masks ^ n})"
        out.flush


-- usage: --lift FILE : the count-difference lift of the first trapped (realisable) seed. A lifted node is
-- (a, b, t, Delta) with Delta in Z^n the difference of the prefix count vectors of the two tiles, so
-- Lambda.Delta = t. Children: Delta' = M Delta + cnt_b(j) - cnt_a(i), t' as before. Reported: the number of
-- lifted nodes and t-nodes reachable from the seed (capped), how many distinct Delta occur over the seed's own
-- t-node, and whether Lambda.Delta = t holds on every lifted node (it must).
-- Debugger hook: always false; gdb forces chosen edges closed by overriding the return.
@[noinline, export dbg_block] def dbgBlock (parent child : String) : Bool := parent.length + child.length == 1000000007

def liftLine (imgs : List (List Nat)) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g,Lam,lo,hi) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let M : Array (Array Int) := (incMat n imgs).map fun r => r.map fun q => q.num
    let offsets : Array (Array (Array Rat)) := imgsA.map fun w => Id.run do
      let mut p := vzero d
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let cnt : Array (Array (Array Int)) := imgsA.map fun w => Id.run do
      let mut c : Array Int := Array.replicate n 0
      let mut os := #[]
      for a in w do
        os := os.push c
        c := c.set! a (c[a]! + 1)
      return os
    let valid (a b : Nat) (t : Poly) : MemoM Bool := do
      let s1 ← mSign g (vsub Lam[a]! t) lo hi
      if s1 > 0 then return (← mSign g (vadd Lam[b]! t) lo hi) > 0 else return false
    -- first trapped seed: distinct letters at displacement 0
    let mut seedAB : Option (Nat × Nat) := none
    for a in [0:n] do
      for b in [0:n] do
        if seedAB.isNone && a != b then
          let key (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
          let mut ids : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert (key a b (vzero d)) 0
          let mut nodes : Array (Nat × Nat × Poly) := #[(a, b, vzero d)]
          let mut edges : Array (Array Nat) := #[]
          let mut head := 0
          while head < nodes.size && nodes.size ≤ 3000 do
            let (x, y, t) := nodes[head]!
            head := head + 1
            let mut es : Array Nat := #[]
            for i in [0:imgsA[x]!.size] do
              for j in [0:imgsA[y]!.size] do
                let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
                let xi := (imgsA[x]!)[i]!
                let yj := (imgsA[y]!)[j]!
                if (← valid xi yj u) && !(dbgBlock (key x y t) (key xi yj u)) then
                  let k := key xi yj u
                  let existing := ids[k]?
                  let tgt := existing.getD nodes.size
                  if existing.isNone then
                    ids := ids.insert k nodes.size
                    nodes := nodes.push (xi, yj, u)
                  if !es.contains tgt then es := es.push tgt
            edges := edges.push es
          if nodes.size ≤ 3000 then
            let mut good := nodes.map fun (x, y, t) => x == y && vIsZero t
            let mut changed := true
            while changed do
              changed := false
              for i in [0:nodes.size] do
                if !good[i]! && (edges[i]!).any (fun j => good[j]!) then
                  good := good.set! i true
                  changed := true
            if !good[0]! then seedAB := some (a, b)
    match seedAB with
    | none => return "no trapped zero-displacement seed"
    | some (a, b) =>
      let keyL (x y : Nat) (t : Poly) (dl : Array Int) := s!"{x},{y},{vecS t},{dl.toList}"
      let keyT (x y : Nat) (t : Poly) := s!"{x},{y},{vecS t}"
      let zeroD : Array Int := Array.replicate n 0
      let mut idsL : Std.HashSet String := ({} : Std.HashSet String).insert (keyL a b (vzero d) zeroD)
      let mut tset : Std.HashSet String := ({} : Std.HashSet String).insert (keyT a b (vzero d))
      let mut queue : Array (Nat × Nat × Poly × Array Int) := #[(a, b, vzero d, zeroD)]
      let mut head := 0
      let mut atSeed : Std.HashSet String := ({} : Std.HashSet String).insert (toString zeroD.toList)
      let mut lamOk := true
      let mut maxDelta : Int := 0
      while head < queue.size && queue.size ≤ 20000 do
        let (x, y, t, dl) := queue[head]!
        head := head + 1
        let Md : Array Int := (Array.range n).map fun r => (List.range n).foldl (fun s c => s + M[r]![c]! * dl[c]!) 0
        for i in [0:imgsA[x]!.size] do
          for j in [0:imgsA[y]!.size] do
            let u := vadd (mulBeta g t) (vsub offsets[y]![j]! offsets[x]![i]!)
            let xi := (imgsA[x]!)[i]!
            let yj := (imgsA[y]!)[j]!
            if (← valid xi yj u) then
              let dl' := (Array.range n).map fun r => Md[r]! + cnt[y]![j]![r]! - cnt[x]![i]![r]!
              let kk := keyL xi yj u dl'
              if !idsL.contains kk then
                idsL := idsL.insert kk
                queue := queue.push (xi, yj, u, dl')
                tset := tset.insert (keyT xi yj u)
                for v in dl' do
                  if v.natAbs > maxDelta then maxDelta := (v.natAbs : Int)
                -- Lambda . Delta = t ?
                let lamDelta := (Array.range n).foldl (fun s r => vadd s (Lam[r]!.map (· * (dl'[r]! : Rat)))) (vzero d)
                if lamDelta != u then lamOk := false
                if xi == a && yj == b && vIsZero u then atSeed := atSeed.insert (toString dl'.toList)
      let capped := queue.size > 20000
      return s!"seed ({a},{b},0): lifted nodes {queue.size}{if capped then "+ (capped, infinite cover or too large)" else " (closed)"}, t-nodes {tset.size}, distinct Delta over the seed t-node {atSeed.size}, max |Delta| {maxDelta}, Lambda.Delta = t on all lifted nodes: {lamOk}"

def liftMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (liftLine imgs).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush


/-! ## Sheet code: fixed-word sheets over torus point 0
For each letter c periodic under the first-letter map f, the right fixed word
of sigma^m starting with c is a tiling with a vertex at 0, all over the same
torus point. Positions are exact in the Perron field. For each pair of sheets
we report shared vertices, same-letter (coincident) vs differing letters,
equal-length aliases among differing pairs, and crossing edges. -/
def sheetsLine (imgs : List (List Nat)) (maxLen : Nat) : MemoM String := do
  match ← mPerron imgs with
  | none => return "n/a"
  | some (g, Lam, _, _) =>
    let n := imgs.length
    let imgsA := imgs.toArray.map List.toArray
    let d := g.size - 1
    let f : Array Nat := imgsA.map fun w => w[0]!
    -- periodic letters of f and common period
    let mut per : Array Nat := #[]
    let mut period := 1
    for c in [0:n] do
      let mut y := c
      for _ in [0:n+1] do y := f[y]!
      -- y is periodic; find its cycle length
      let mut z := f[y]!
      let mut len := 1
      while z != y do
        z := f[z]!
        len := len + 1
      if !per.contains y then per := per.push y
      period := Nat.lcm period len
    let sig (w : Array Nat) : Array Nat := w.foldl (fun acc a => acc ++ imgsA[a]!) #[]
    let fixedWord (c : Nat) : Array Nat := Id.run do
      let mut w : Array Nat := #[c]
      let mut guard := 0
      while w.size < maxLen && guard < 200 do
        for _ in [0:period] do w := sig w
        guard := guard + 1
      return w.extract 0 maxLen
    let verts (w : Array Nat) : Array (Array Rat × Nat) := Id.run do
      let mut p := vzero d
      let mut out := #[]
      for a in w do
        out := out.push (p, a)
        p := vadd p Lam[a]!
      return out
    let sheets := per.map fun c => (c, verts (fixedWord c))
    let mut rep := s!"f={f.toList} periodic={per.toList} period={period}"
    if per.size < 2 then return rep ++ " ; single sheet start (f eventually constant on periodic part)"
    for i in [0:sheets.size] do
      for j in [i+1:sheets.size] do
        let (ci, vi) := sheets[i]!
        let (cj, vj) := sheets[j]!
        let mut mapJ : Std.HashMap String Nat := {}
        for (p, a) in vj do mapJ := mapJ.insert (vecS p) a
        let half := vi.size / 2
        let mut shared := 0
        let mut same := 0
        let mut firstSame : Int := -1
        let mut pairs : Std.HashMap String Nat := {}
        let mut aliasEq := 0
        let mut crossing := 0
        for k in [0:half] do
          let (p, a) := vi[k]!
          match mapJ[vecS p]? with
          | some b =>
            shared := shared + 1
            if a == b then
              same := same + 1
              if firstSame < 0 then firstSame := (k : Int)
            else
              let key := s!"{a},{b}"
              pairs := pairs.insert key (pairs.getD key 0 + 1)
              if Lam[a]! == Lam[b]! then aliasEq := aliasEq + 1
          | none => pure ()
          for b in [0:n] do
            if b != a && mapJ.contains (vecS (vadd p Lam[b]!)) then crossing := crossing + 1
        let pl := pairs.toList.map (fun (k, v) => s!"({k}):{v}")
        rep := rep ++ s!" | sheets {ci}~{cj}: checked {half}, shared {shared}, same-letter {same} (first at {firstSame}), diff-letter pairs {pl}, equal-length {aliasEq}, crossing-edges {crossing}"
    return rep

def sheetsMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let maxLen := (args[1]?.getD "20000").toNat!
  let out ← IO.getStdout
  let mut memo : Memo := {}
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      let (r, m2) := (sheetsLine imgs maxLen).run memo
      memo := m2
      out.putStrLn s!"{s}\t{r}"
      out.flush

/-! ## Replayable occurrence histories (observational instrumentation)

The finite graph still identifies equal geometric states. Histories are
separate, bounded unfoldings: no history is discarded on a graph merge.
All original indexed children, including coincidence exits, are exported.
A resource/depth limit is reported as a limit, never as an obstruction.
-/
def historyQuote (s : String) : String :=
  "\"" ++ (((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n") ++ "\""
def historyObj (fs : List (String × String)) : String :=
  "{" ++ ",".intercalate (fs.map fun (k,v) => historyQuote k ++ ":" ++ v) ++ "}"
def historyVec (v : Array Rat) : String :=
  "[" ++ ",".intercalate (v.toList.map fun q => historyQuote (ratS q)) ++ "]"
def historyMat (v : Mat) : String :=
  "[" ++ ",".intercalate (v.toList.map historyVec) ++ "]"
def historyNatOpt (v : Option Nat) : String := v.map toString |>.getD "null"

/-- Stable native observation hook. Its only effect is to write the event.
Unlike dbgBlock, this hook does not participate in a geometry guard. -/
@[noinline, export ravel_history_event]
def historyObserve (out : IO.FS.Stream) (flags : UInt32) (eventId : UInt64)
    (payload : String) : IO Unit := do
  out.putStrLn ("{\"event_id\":" ++ toString eventId ++ ",\"flags\":" ++
    toString flags ++ ",\"data\":" ++ payload ++ "}")

/-- Native branch intervention point. GDB may change keep at entry. The
chosen Boolean is logged and returned to the instrumented graph builder.
The baseline graph remains available for explicit before/after comparison. -/
@[noinline, export ravel_history_choose]
def historyChoose (out : IO.FS.Stream) (eventId : UInt64)
    (src dst j k : UInt32) (keep : Bool) : IO Bool := do
  historyObserve out 2 eventId (historyObj [
    ("type",historyQuote "decision"),("src",toString src),("dst",toString dst),
    ("j",toString j),("k",toString k),("keep",toString keep)])
  return keep

structure HistoryWriter where
  out : IO.FS.Stream
  next : IO.Ref Nat

def historyEmit (w : HistoryWriter) (flags : Nat) (fs : List (String × String)) : IO Unit := do
  let id ← w.next.get
  w.next.set (id+1)
  historyObserve w.out (UInt32.ofNat flags) (UInt64.ofNat id) (historyObj fs)

structure HistoryEdge where
  src : Nat
  dst : Nat
  j : Nat
  k : Nat
  deriving Inhabited

structure OccurrenceHistory where
  node : Nat
  plus : Array Int
  minus : Array Int
  ret : Array Int
  seed : Nat
  depth : Nat
  parent : Option Nat := none
  edge : Option Nat := none
  deriving Inhabited

def historyDelta (h : OccurrenceHistory) : Array Int := isub (isub h.minus h.plus) h.ret

def historyKey (a b : Nat) (t : Poly) : String := s!"{a},{b},{vecS t}"
def historyMul (M : Mat) (v : Array Int) : Array Int :=
  M.map fun row => (Array.range v.size).foldl (fun z i => z + row[i]!.num*v[i]!) 0

def historyPositions (patch : Array Nat) (Lam : Mat) : Mat := Id.run do
  let mut ps := #[vzero (Lam[0]!.size)]
  for a in patch do ps := ps.push (vadd ps.back! Lam[a]!)
  return ps

def historyCounts (patch : Array Nat) (n : Nat) : Array (Array Int) := Id.run do
  let mut ps := #[Array.replicate n (0 : Int)]
  for a in patch do
    let p := ps.back!
    ps := ps.push (p.set! a (p[a]!+1))
  return ps

/-- Literal same-label witnesses in this one source patch. -/
def historyReturns (patch : Array Nat) (ps : Mat) (rs : Mat) : Array (Option (Nat × Nat)) := Id.run do
  let mut locations : Std.HashMap String Nat := {}
  for i in [0:patch.size] do locations := locations.insert s!"{patch[i]!}:{vecS ps[i]!}" i
  return rs.map fun r => Id.run do
    for i in [0:patch.size] do
      let target := s!"{patch[i]!}:{vecS (vadd ps[i]! r)}"
      if let some j := locations[target]? then return some (i,j)
    return none

/-! Finite all-depth ORIGINAL memory. This runs on all legal indexed edges
and all literal seeds, independently of the bounded history/debugger queue.
The induction certificate is checked locally on seeds, edge residuals and
transported basis vectors; original histories remain explicit seeded paths. -/
structure NativeMemoryPath where
  seed : Nat
  edges : Array Nat := #[]
  deriving Inhabited

structure NativeMemorySeed where
  node : Nat
  delta : Array Int
  ret : Array Int
  deriving Inhabited

structure NativeMemoryRep where
  value : Array Int
  path : NativeMemoryPath
  deriving Inhabited

structure NativeMemoryBasis where
  value : Array Int
  left : NativeMemoryPath
  right : NativeMemoryPath
  deriving Inhabited

structure NativeMemoryState where
  basis : Array (Array NativeMemoryBasis)
  pending : Array (Nat × Nat) := #[]
  accepted : Nat := 0

def nativeMemoryPathJson (p : NativeMemoryPath) : String :=
  historyObj [("seed",toString p.seed),("edges",toString p.edges.toList)]

/-- Rational coefficients in an independent ORIGINAL count basis. Every
returned coefficient row is checked by recomposition, not just echelon rank. -/
def nativeMemoryCoords (basis : Array (Array Int)) (v : Array Int) : Option Poly := Id.run do
  let k := basis.size
  if k == 0 then return if v.all (· == 0) then some #[] else none
  let rows : Mat := (Array.range v.size).map fun j =>
    ((Array.range k).map fun i => ((basis[i]![j]! : Int) : Rat)).push ((v[j]! : Int) : Rat)
  let (R,piv) := rrefAug rows k
  if piv.length != k then return none
  for row in R do
    if ((Array.range k).all fun j => row[j]! == 0) && row[k]! != 0 then return none
  let mut cs := Array.replicate k (0 : Rat)
  for (col,i) in piv.zipIdx do cs := cs.set! col R[i]![k]!
  for j in [0:v.size] do
    if ((Array.range k).foldl (fun z i => z + cs[i]! * ((basis[i]![j]! : Int) : Rat)) 0) != ((v[j]! : Int) : Rat) then
      return none
  return some cs

def nativeMemoryWeight (Lam : Mat) (v : Array Int) : Poly :=
  (Array.range v.size).foldl (fun z i => vadd z (Lam[i]!.map (· * ((v[i]! : Int) : Rat)))) (vzero Lam[0]!.size)

/-- Stable debugger hook for every proposed generator, including dependent
ones. Changing it cannot turn an omitted legality check into a certificate:
all final seed/edge/transport identities are rechecked independently below. -/
@[noinline, export ravel_memory_candidate]
def nativeMemoryCandidate (writer : HistoryWriter) (node : Nat) (reason : String)
    (v : Array Int) (left right : NativeMemoryPath) (coeff : Option Poly) : IO Unit :=
  historyEmit writer 256 [("type",historyQuote "memory_attempt"),("node",toString node),
    ("reason",historyQuote reason),("vector",toString v.toList),
    ("left",nativeMemoryPathJson left),("right",nativeMemoryPathJson right),
    ("dependent",toString coeff.isSome),("coefficients",coeff.map historyVec |>.getD "null")]

def nativeMemoryInsert (writer : HistoryWriter) (Lam : Mat) (bound : Nat)
    (state : IO.Ref NativeMemoryState) (node : Nat) (reason : String)
    (v : Array Int) (left right : NativeMemoryPath) : IO Unit := do
  if !(vIsZero (nativeMemoryWeight Lam v)) then
    throw (IO.userError "original-memory candidate has nonzero exact length")
  let s ← state.get
  let old := s.basis[node]!.map (·.value)
  let coeff := nativeMemoryCoords old v
  nativeMemoryCandidate writer node reason v left right coeff
  if coeff.isSome then return
  if s.accepted ≥ bound || old.size ≥ v.size then
    throw (IO.userError "original-memory dimension bound violated")
  let index := old.size
  let entry : NativeMemoryBasis := ⟨v,left,right⟩
  state.set {
    basis := s.basis.set! node (s.basis[node]!.push entry)
    pending := s.pending.push (node,index)
    accepted := s.accepted+1 }
  historyEmit writer 512 [("type",historyQuote "memory_generator"),("node",toString node),
    ("index",toString index),("reason",historyQuote reason),("vector",toString v.toList),
    ("left",nativeMemoryPathJson left),("right",nativeMemoryPathJson right)]

def nativeMemoryGlobalBasis (spaces : Array (Array NativeMemoryBasis)) (nodes : Array Nat) :
    Array (Array Int) := Id.run do
  let mut B := #[]
  for v in nodes do
    for b in spaces[v]! do
      if (nativeMemoryCoords B b.value).isNone then B := B.push b.value
  return B

/-- This is the restriction of ORIGINAL M, not an overlap-graph factor. -/
def nativeMemoryActionJson (M : Mat) (B : Array (Array Int)) : Option String := do
  let cs ← (B.map (nativeMemoryCoords B ∘ historyMul M)).toList.mapM id
  let cols := cs.toArray
  let A : Mat := (Array.range B.size).map fun i => cols.map fun col => col[i]!
  let hp := charpoly A
  let quotient ← pdiv? (charpoly M) hp
  return historyObj [("basis",toString (B.toList.map Array.toList)),("matrix",historyMat A),
    ("characteristic_polynomial",historyVec hp),("original_characteristic_quotient",historyVec quotient)]

def historyMemory (writer : HistoryWriter) (M Lam : Mat) (r : ActualOverlapResult)
    (edges : Array HistoryEdge) (digits : Array (Array Int)) (seeds : Array NativeMemorySeed) : IO Nat := do
  let nn := r.nodes.size
  let dim := M.size
  let bound := dim*nn
  let mut allOut : Array (Array Nat) := Array.replicate nn #[]
  for eid in [0:edges.size] do
    let e := edges[eid]!
    allOut := allOut.set! e.src ((allOut[e.src]!).push eid)
  let mut reps : Array (Option NativeMemoryRep) := Array.replicate nn none
  let mut todo : Array Nat := #[]
  for sid in [0:seeds.size] do
    let s := seeds[sid]!
    if nativeMemoryWeight Lam s.delta != (r.nodes[s.node]!).2.2 then
      throw (IO.userError "memory seed is not its exact geometric state")
    if reps[s.node]!.isNone then
      reps := reps.set! s.node (some ⟨s.delta,⟨sid,#[]⟩⟩)
      todo := todo.push s.node
  let mut head := 0
  while head < todo.size do
    let v := todo[head]!
    let rep := reps[v]!.getD default
    for eid in allOut[v]! do
      let e := edges[eid]!
      if reps[e.dst]!.isNone then
        let value := iadd (historyMul M rep.value) digits[eid]!
        if nativeMemoryWeight Lam value != (r.nodes[e.dst]!).2.2 then
          throw (IO.userError "memory representative violates exact source transition")
        reps := reps.set! e.dst (some ⟨value,⟨rep.path.seed,rep.path.edges.push eid⟩⟩)
        todo := todo.push e.dst
    head := head+1
  if reps.any Option.isNone then throw (IO.userError "memory graph node has no literal seeded path")
  let representatives := reps.map (·.getD default)
  for v in [0:nn] do
    let rep := representatives[v]!
    historyEmit writer 0 [("type",historyQuote "memory_representative"),("node",toString v),
      ("path",nativeMemoryPathJson rep.path),("original_defect",toString rep.value.toList)]
  let state ← IO.mkRef ({basis := Array.replicate nn #[]} : NativeMemoryState)
  for sid in [0:seeds.size] do
    let s := seeds[sid]!
    let rep := representatives[s.node]!
    nativeMemoryInsert writer Lam bound state s.node "seed"
      (isub s.delta rep.value) ⟨sid,#[]⟩ rep.path
  for eid in [0:edges.size] do
    let e := edges[eid]!
    let rep := representatives[e.src]!
    nativeMemoryInsert writer Lam bound state e.dst "edge"
      (isub (iadd (historyMul M rep.value) digits[eid]!) representatives[e.dst]!.value)
      ⟨rep.path.seed,rep.path.edges.push eid⟩ representatives[e.dst]!.path
  head := 0
  while head < (← state.get).pending.size do
    let s ← state.get
    let (v,k) := s.pending[head]!
    let b := s.basis[v]![k]!
    for eid in allOut[v]! do
      let e := edges[eid]!
      nativeMemoryInsert writer Lam bound state e.dst "transport" (historyMul M b.value)
        ⟨b.left.seed,b.left.edges.push eid⟩ ⟨b.right.seed,b.right.edges.push eid⟩
    head := head+1
  let s ← state.get
  let spaces := s.basis
  let mut localZero := true
  for sid in [0:seeds.size] do
    let seed := seeds[sid]!
    let error := isub seed.delta representatives[seed.node]!.value
    let some cs := nativeMemoryCoords (spaces[seed.node]!.map (·.value)) error |
      throw (IO.userError "memory final seed check failed")
    if error.any (· != 0) then localZero := false
    historyEmit writer 0 [("type",historyQuote "memory_seed_check"),("seed",toString sid),
      ("node",toString seed.node),("error",toString error.toList),("coefficients",historyVec cs)]
  for eid in [0:edges.size] do
    let e := edges[eid]!
    let error := isub (iadd (historyMul M representatives[e.src]!.value) digits[eid]!) representatives[e.dst]!.value
    let B := spaces[e.dst]!.map (·.value)
    let some cs := nativeMemoryCoords B error | throw (IO.userError "memory final edge check failed")
    let mut transport : Mat := #[]
    for b in spaces[e.src]! do
      let some c := nativeMemoryCoords B (historyMul M b.value) |
        throw (IO.userError "memory final transport check failed")
      transport := transport.push c
    if error.any (· != 0) then localZero := false
    historyEmit writer 0 [("type",historyQuote "memory_edge_check"),("edge",toString eid),
      ("source",toString e.src),("target",toString e.dst),("increment",toString digits[eid]!.toList),
      ("residual",toString error.toList),("coefficients",historyVec cs),("transport",historyMat transport)]
  let B := nativeMemoryGlobalBasis spaces (Array.range nn)
  let some action := nativeMemoryActionJson M B | throw (IO.userError "memory original action does not close")
  if localZero != B.isEmpty then throw (IO.userError "memory zero/finite-residual equivalence failed")
  let bad := (Array.range nn).filter fun v => !r.reachesCoincidence[v]!
  for v in bad do
    if allOut[v]!.isEmpty || allOut[v]!.any (fun eid => r.reachesCoincidence[edges[eid]!.dst]!) then
      throw (IO.userError "memory NC region is not closed under all legal indexed children")
  let badBasis := nativeMemoryGlobalBasis spaces bad
  let some badAction := nativeMemoryActionJson M badBasis |
    throw (IO.userError "closed NC region original memory is not M-invariant")
  let status := if bad.isEmpty then "no_closed_NC_region" else
    if badBasis.isEmpty then "OPEN_zero_memory_closed_NC_candidate" else "original_carrier_witness"
  historyEmit writer 0 [("type",historyQuote "memory_summary"),("complete","true"),
    ("uses_all_legal_edges","true"),("independent_of_history_cap","true"),
    ("source_seed_count",toString seeds.size),("accepted_generators",toString s.accepted),
    ("termination_bound",toString bound),("all_local_errors_zero",toString localZero),
    ("original_memory_rank",toString B.size),("original_action",action),
    ("closed_NC_region",toString bad.toList),("NC_original_memory_rank",toString badBasis.size),
    ("NC_original_action",badAction),("bridge_status",historyQuote status),
    ("scope",historyQuote "all finite paths from literal supplied seeds; geometric-node comparisons retain distinct global returns in their path witnesses")]
  return B.size

-- usage: --history IMAGES OUTPUT.jsonl [DEPTH=3] [HISTORY_CAP=20000] [DROP.csv]
-- Same-source finite witnesses and occurrence addresses make every history
-- replayable without materialising exponentially long substituted words.
def historyMain (args : List String) (quiet : Bool := false) : IO Unit := do
  if args.length < 2 then throw (IO.userError "--history IMAGES OUTPUT.jsonl [DEPTH] [HISTORY_CAP]")
  let imgs := (args[0]!.splitOn "|").map fun word => (word.splitOn ",").map String.toNat!
  let n := imgs.length
  if n == 0 || imgs.any (fun word => word.isEmpty || word.any (· ≥ n)) then
    throw (IO.userError "invalid or erasing substitution")
  let M := incMat n imgs
  if !primitive M then throw (IO.userError "history mode requires a primitive substitution")
  let some (g,Lam,lo,hi) := perronData? imgs | throw (IO.userError "positive Perron field unavailable")
  if exactPisot? g != some true then throw (IO.userError "Perron factor not certified Pisot")
  let r := actualOverlaps imgs g Lam lo hi
  if !r.complete then throw (IO.userError "actual graph incomplete; no history verdict")
  let mut forcedDrops : Array (Nat × Nat × Nat) := #[]
  if let some path := args[4]? then
    for line in (← IO.FS.readFile (System.FilePath.mk path)).splitOn "\n" do
      if line.trimAscii.toString != "" then
        let xs := (line.trimAscii.toString.splitOn ",").map String.toNat!
        if xs.length != 3 then throw (IO.userError "drop file: each line must be src,j,k")
        forcedDrops := forcedDrops.push (xs[0]!,xs[1]!,xs[2]!)
  let maxDepth := (args[2]?.bind String.toNat?).getD 3
  let cap := (args[3]?.bind String.toNat?).getD 20000
  let language := langExact imgs r.languageLength
  if language.size != r.languageFactors then throw (IO.userError "language builders disagree")
  let d := g.size-1
  -- Find ONE literal source patch containing every seed word and every return.
  let mut patch : Array Nat := #[0]
  let mut power := 0
  let mut positions := historyPositions patch Lam
  let mut windows : Std.HashMap String Nat := {}
  let mut returns : Array (Option (Nat × Nat)) := #[]
  let mut covered := false
  for _ in [0:40] do
    positions := historyPositions patch Lam
    windows := {}
    if patch.size ≥ r.languageLength then
      for i in [0:patch.size-r.languageLength+1] do
        let key := reprStr (patch.extract i (i+r.languageLength)).toList
        if !windows.contains key then windows := windows.insert key i
    returns := historyReturns patch positions r.translations
    covered := language.all (fun word => windows.contains (reprStr word)) && returns.all Option.isSome
    if covered then break
    let nextSize : Nat := patch.foldl (fun (z : Nat) a => z + (imgs[a]! : List Nat).length) 0
    if nextSize > 1000000 then break
    patch := (applyWords imgs patch.toList).toArray
    power := power+1
  if !covered then throw (IO.userError "common source-patch limit reached; no admissibility claim")
  let counts := historyCounts patch n
  let imgsA := imgs.toArray.map List.toArray
  let pre := imgsA.map fun word => historyCounts word n
  let offsets := imgsA.map fun word => historyPositions word Lam
  let (_,facts) := factorize M
  let blockBases := facts.map fun (f,m) =>
    intKernel ((powM (evalMat f M) m).map fun row => row.map (·.num)) n
  let basisCols := blockBases.foldl (· ++ ·) #[]
  if basisCols.size != n then throw (IO.userError "original factor decomposition incomplete")
  let basis : Mat := (Array.range n).map fun i => basisCols.map fun col => ((col[i]! : Int) : Rat)
  let some inverse := invQ basis | throw (IO.userError "original factor basis singular")
  let coords (v : Array Int) : Array Rat := inverse.map fun row =>
    (Array.range n).foldl (fun z i => z + row[i]! * ((v[i]! : Int) : Rat)) 0
  let mut blocks : Array (Nat × Nat) := #[]
  let mut start := 0
  for b in blockBases do
    blocks := blocks.push (start,b.size)
    start := start+b.size
  let blockNZ (v : Array Rat) (b : Nat) : Bool :=
    let (s,k) := blocks[b]!
    (List.range k).any fun j => v[s+j]! != 0
  let out ← IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk args[1]! IO.FS.Mode.write
  let writer : HistoryWriter := ⟨out, ← IO.mkRef 0⟩
  historyEmit writer 0 [("type",historyQuote "meta"),("version","1"),("ordered_source_pairs",historyQuote "both orientations, with explicit same-patch return witnesses"),
    ("images",toString imgs),("incidence",historyMat M),("charpoly",historyVec (charpoly M)),
    ("perron_polynomial",historyVec g),("root_interval",historyVec #[lo,hi]),
    ("lengths",historyMat Lam),("factor_polynomials","[" ++ ",".intercalate (facts.map fun (f,_) => historyVec f) ++ "]"),
    ("factor_multiplicities",toString (facts.map (·.2))),
    ("factor_basis",historyMat basis),("factor_inverse",historyMat inverse),
    ("factor_sizes",toString (blockBases.map (·.size))),
    ("depth_limit",toString maxDepth),("history_cap",toString cap),("forced_drop_requests",toString (forcedDrops.toList.map fun (a,b,c) => [a,b,c])),
    ("graph_complete","true"),("language_length",toString r.languageLength),
    ("language_factors",toString language.size),("translations",historyMat r.translations)]
  historyEmit writer 0 [("type",historyQuote "source_patch"),("letter","0"),
    ("power",toString power),("word",toString patch.toList)]
  let mut ids : Std.HashMap String Nat := {}
  for i in [0:r.nodes.size] do
    let (a,b,t) := r.nodes[i]!
    ids := ids.insert (historyKey a b t) i
    historyEmit writer 0 [("type",historyQuote "node"),("id",toString i),
      ("plus_label",toString a),("minus_label",toString b),("displacement",historyVec t),
      ("coincident",toString (a == b && vIsZero t)),("reaches_coincidence",toString r.reachesCoincidence[i]!)]
  let mut edges : Array HistoryEdge := #[]
  let mut memoryDigits : Array (Array Int) := #[]
  let mut outgoing : Array (Array Nat) := Array.replicate r.nodes.size #[]
  let mut rejected := 0
  let mut suppressed : Array Nat := #[]
  for src in [0:r.nodes.size] do
    let (a,b,t) := r.nodes[src]!
    let mut targets : Array Nat := #[]
    for j in [0:imgsA[a]!.size] do
      for k in [0:imgsA[b]!.size] do
        let x := imgsA[a]![j]!
        let y := imgsA[b]![k]!
        let t' := vadd (mulBeta g t) (vsub offsets[b]![k]! offsets[a]![j]!)
        let left := fieldSign g (vsub Lam[x]! t') lo hi
        let right := fieldSign g (vadd Lam[y]! t') lo hi
        let valid := left > 0 && right > 0
        let dst := if valid then ids[historyKey x y t']? else none
        if valid && dst.isNone then throw (IO.userError "indexed child missing from actual graph")
        let q := isub pre[b]![k]! pre[a]![j]!
        let mut kept := valid
        if let some target := dst then
          let eventId ← writer.next.get
          writer.next.set (eventId+1)
          kept ← historyChoose writer.out (UInt64.ofNat eventId) (UInt32.ofNat src)
            (UInt32.ofNat target) (UInt32.ofNat j) (UInt32.ofNat k)
            (!(forcedDrops.contains (src,j,k)))
        historyEmit writer 0 [("type",historyQuote "occurrence"),("src",toString src),
          ("dst",historyNatOpt dst),("edge",if valid then toString edges.size else "null"),
          ("j",toString j),("k",toString k),("plus_label",toString x),("minus_label",toString y),
          ("plus_prefix",historyVec offsets[a]![j]!),("minus_prefix",historyVec offsets[b]![k]!),
          ("parikh_increment",toString q.toList),("displacement",historyVec t'),
          ("left_sign",toString left),("right_sign",toString right),("kept",toString kept)]
        if let some target := dst then
          if kept then outgoing := outgoing.set! src ((outgoing[src]!).push edges.size)
          else suppressed := suppressed.push edges.size
          edges := edges.push ⟨src,target,j,k⟩
          memoryDigits := memoryDigits.push q
          if !targets.contains target then targets := targets.push target
        else rejected := rejected+1
    if !(targets.all (r.edges[src]!.contains ·) && r.edges[src]!.all targets.contains) then
      throw (IO.userError "indexed projection disagrees with original graph")
  -- Reachability in the fork is deliberately allowed to differ. Deleted
  -- children are recorded as interventions, never as legal source changes.
  let mut forkGood := r.nodes.map fun (a,b,t) => a == b && vIsZero t
  let mut forkChanged := true
  while forkChanged do
    forkChanged := false
    for i in [0:r.nodes.size] do
      if !forkGood[i]! && outgoing[i]!.any (fun e => forkGood[edges[e]!.dst]!) then
        forkGood := forkGood.set! i true
        forkChanged := true
  historyEmit writer 0 [("type",historyQuote "fork_graph"),
    ("suppressed_edges",toString suppressed.toList),
    ("reaches_coincidence",toString forkGood.toList),
    ("changed_nodes",toString ((List.range r.nodes.size).filter fun i => forkGood[i]! != r.reachesCoincidence[i]!))]
  let mut queue : Array OccurrenceHistory := #[]
  let mut seedCount := 0
  let mut memorySeeds : Array NativeMemorySeed := #[]
  for ri in [0:r.translations.size] do
    let (rp,rm) := returns[ri]!.getD (0,0)
    let ret := isub counts[rm]! counts[rp]!
    for word in language do
      let patchStart := windows[reprStr word]!
      for i in [0:word.length] do
        let p := patchStart+i
        let a := patch[p]!
        for j in [0:word.length] do
          let m := patchStart+j
          let b := patch[m]!
          let t := vsub (vsub positions[m]! positions[p]!) r.translations[ri]!
          if let some node := ids[historyKey a b t]? then
            memorySeeds := memorySeeds.push ⟨node,isub (isub counts[m]! counts[p]!) ret,ret⟩
            historyEmit writer 0 [("type",historyQuote "seed"),("id",toString seedCount),
              ("node",toString node),("plus_index",toString p),("minus_index",toString m),
              ("return_plus",toString rp),("return_minus",toString rm),("return_id",toString ri),
              ("global_translation",historyVec r.translations[ri]!)]
            if queue.size < cap then queue := queue.push ⟨node,counts[p]!,counts[m]!,ret,seedCount,0,none,none⟩
            seedCount := seedCount+1
  let memoryRank ← historyMemory writer M Lam r edges memoryDigits memorySeeds
  let mut capped : Bool := seedCount > cap
  let mut head := 0
  let mut geomSeen : Std.HashMap Nat Nat := {}
  let mut liftSeen : Std.HashMap String Nat := {}
  let mut aliases := 0
  let mut liftMerges := 0
  let mut coincidences := 0
  let mut cancellations := 0
  let mut linearLosses := 0
  let mut depthFrontier := 0
  while head < queue.size do
    let h := queue[head]!
    let delta := historyDelta h
    let (a,b,t) := r.nodes[h.node]!
    let physical := (Array.range n).foldl (fun z i => vadd z (Lam[i]!.map (· * (delta[i]! : Rat)))) (vzero d)
    if physical != t then throw (IO.userError "history failed Lambda.Delta = local separation")
    let geomPrior := geomSeen[h.node]?
    let alias := geomPrior.any fun id => historyDelta queue[id]! != delta
    let lk := s!"{h.node}:{delta.toList}"
    let liftPrior := liftSeen[lk]?
    let coin := a == b && vIsZero t
    let mut cancel : List Nat := []
    let mut loss : List Nat := []
    if let some parent := h.parent then
      let pd := historyDelta queue[parent]!
      let pc := coords pd
      let mc := coords (historyMul M pd)
      let nc := coords delta
      for bi in [0:blocks.size] do
        if blockNZ mc bi && !(blockNZ nc bi) then cancel := cancel ++ [bi]
        if blockNZ pc bi && !(blockNZ mc bi) then loss := loss ++ [bi]
    if alias then aliases := aliases+1
    if liftPrior.isSome then liftMerges := liftMerges+1
    if coin then coincidences := coincidences+1
    cancellations := cancellations+cancel.length
    linearLosses := linearLosses+loss.length
    let flags := 1 + (if coin then 8 else 0) + (if alias then 16 else 0) +
      (if liftPrior.isSome then 32 else 0) + (if !cancel.isEmpty then 64 else 0) +
      (if !loss.isEmpty then 128 else 0)
    historyEmit writer flags [("type",historyQuote "history"),("id",toString head),
      ("node",toString h.node),("seed",toString h.seed),("depth",toString h.depth),
      ("parent",historyNatOpt h.parent),("edge",historyNatOpt h.edge),
      ("plus_counts",toString h.plus.toList),("minus_counts",toString h.minus.toList),
      ("return_counts",toString h.ret.toList),("delta",toString delta.toList),
      ("factor_coordinates",historyVec (coords delta)),("geometry_prior",historyNatOpt geomPrior),
      ("lift_prior",historyNatOpt liftPrior),("factor_cancellations",toString cancel),("linear_losses",toString loss)]
    if geomPrior.isNone then geomSeen := geomSeen.insert h.node head
    if liftPrior.isNone then liftSeen := liftSeen.insert lk head
    if h.depth < maxDepth then
      for eid in outgoing[h.node]! do
        let e := edges[eid]!
        if queue.size < cap then
          let plus := iadd (historyMul M h.plus) pre[a]![e.j]!
          let minus := iadd (historyMul M h.minus) pre[b]![e.k]!
          queue := queue.push ⟨e.dst,plus,minus,historyMul M h.ret,h.seed,h.depth+1,some head,some eid⟩
        else capped := true
    else depthFrontier := depthFrontier+1
    head := head+1
  historyEmit writer 0 [("type",historyQuote "summary"),("nodes",toString r.nodes.size),
    ("indexed_edges",toString edges.size),("rejected_occurrences",toString rejected),
    ("seeds",toString seedCount),("histories",toString queue.size),("depth_frontier",toString depthFrontier),
    ("history_cap_reached",toString capped),("geometry_alias_events",toString aliases),
    ("all_depth_original_memory_rank",toString memoryRank),
    ("lift_merge_events",toString liftMerges),("coincidence_events",toString coincidences),
    ("factor_cancellation_events",toString cancellations),("linear_loss_events",toString linearLosses),
    ("never_reaches_coincidence",toString ((r.reachesCoincidence.filter (! ·)).size)),
    ("suppressed_edges",toString suppressed.size),
    ("fork_never_reaches_coincidence",toString ((forkGood.filter (! ·)).size))]
  out.flush
  if !quiet then
    (← IO.getStdout).putStrLn s!"history: {r.nodes.size} nodes, {edges.size} indexed edges, {queue.size} histories; cap={capped}; output={args[1]!}"



-- usage: --ncrho FILE : per substitution, the spectral radius rho_NC of the actual-overlap graph
-- restricted to non-coincident overlaps, with child multiplicities (power iteration, Float; analysis
-- only). No real trap <=> rho_NC < beta. Output: images, n, nodes, ncNodes, beta, rho_NC, rho_NC/beta.
def ratF (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

def ncrhoLine (imgsL : List (List Nat)) : String := Id.run do
  match perronData? imgsL with
  | none => return "noperron"
  | some (g, Lam, lo, hi) =>
    let r := actualOverlaps imgsL g Lam lo hi
    if !r.complete then return "incomplete"
    let imgs := imgsL.toArray.map List.toArray
    let key (a b : Nat) (t : Poly) := s!"{a},{b},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    for i in [0:r.nodes.size] do
      let (a,b,t) := r.nodes[i]!
      ids := ids.insert (key a b t) i
    let offsets : Array (Array Poly) := imgs.map fun w => Id.run do
      let mut p := vzero (g.size-1)
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let coin : Array Bool := r.nodes.map fun (a,b,t) => a == b && vIsZero t
    let valid (a b : Nat) (t : Poly) : Bool :=
      fieldSign g (vsub Lam[a]! t) lo hi > 0 && fieldSign g (vadd Lam[b]! t) lo hi > 0
    let mut kids : Array (Array Nat) := #[]
    for (a,b,t) in r.nodes do
      let mut es := #[]
      for i in [0:imgs[a]!.size] do
        for j in [0:imgs[b]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[b]![j]! offsets[a]![i]!)
          let ai := imgs[a]![i]!
          let bj := imgs[b]![j]!
          if valid ai bj u then
            match ids[key ai bj u]? with
            | some z => if !coin[z]! then es := es.push z
            | none => pure ()
      kids := kids.push es
    let nn := r.nodes.size
    let ncCount := (coin.filter (! ·)).size
    let mut x : Array Float := coin.map fun c => if c then 0.0 else 1.0
    let mut rho := 0.0
    for _ in [0:600] do
      let y : Array Float := (Array.range nn).map fun i => if coin[i]! then 0.0 else
        kids[i]!.foldl (fun s c => s + x[c]!) 0.0
      let sx := x.foldl (· + ·) 0.0
      let sy := y.foldl (· + ·) 0.0
      if sy == 0.0 then
        rho := 0.0
        x := y
        break
      rho := sy / sx
      x := y.map (· / sy)
    let beta := ratF ((lo + hi) / 2)
    return s!"{imgsL.length}\t{nn}\t{ncCount}\t{beta}\t{rho}\t{rho / beta}"

def ncrhoMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      out.putStrLn s!"{s}\t{ncrhoLine imgs}"
      out.flush


-- usage: --ncfact FILE [MAXNC] : exact factorisation over Q of the characteristic polynomial of the
-- non-coincident real-overlap matrix A_NC (child multiplicities), for layers with at most MAXNC
-- non-coincident overlaps; alongside the factors of chi(M), chi(M (x) M) and chi(M (x) M^T).
def kronM (A B : Mat) : Mat :=
  let n := A.size; let m := B.size
  (Array.range (n*m)).map fun r => (Array.range (n*m)).map fun c =>
    A[r / m]![c / m]! * B[r % m]![c % m]!

def ncMatrix? (imgsL : List (List Nat)) : Option (Mat × Nat) := Id.run do
  match perronData? imgsL with
  | none => return none
  | some (g, Lam, lo, hi) =>
    let r := actualOverlaps imgsL g Lam lo hi
    if !r.complete then return none
    let imgs := imgsL.toArray.map List.toArray
    let key (a b : Nat) (t : Poly) := s!"{a},{b},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    for i in [0:r.nodes.size] do
      let (a,b,t) := r.nodes[i]!
      ids := ids.insert (key a b t) i
    let offsets : Array (Array Poly) := imgs.map fun w => Id.run do
      let mut p := vzero (g.size-1)
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let coin : Array Bool := r.nodes.map fun (a,b,t) => a == b && vIsZero t
    let nc := (Array.range r.nodes.size).filter fun i => !coin[i]!
    let mut pos : Std.HashMap Nat Nat := {}
    for k in [0:nc.size] do pos := pos.insert nc[k]! k
    let valid (a b : Nat) (t : Poly) : Bool :=
      fieldSign g (vsub Lam[a]! t) lo hi > 0 && fieldSign g (vadd Lam[b]! t) lo hi > 0
    let mut A : Mat := Array.replicate nc.size (Array.replicate nc.size 0)
    for k in [0:nc.size] do
      let (a,b,t) := r.nodes[nc[k]!]!
      for i in [0:imgs[a]!.size] do
        for j in [0:imgs[b]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[b]![j]! offsets[a]![i]!)
          let ai := imgs[a]![i]!
          let bj := imgs[b]![j]!
          if valid ai bj u then
            match ids[key ai bj u]? with
            | some z => match pos[z]? with
              | some c => A := A.set! k (A[k]!.set! c (A[k]![c]! + 1))
              | none => pure ()
            | none => pure ()
    return some (A, nc.size)

-- Integer evaluation filters for the NC diagnostic's factor search.
-- If f divides g in Z[X], f(0), f(1), f(-1) divide the corresponding
-- evaluations of g. Every proposed factor is still checked by pdiv?.
def ncDivisors (n : Nat) : List Nat := Id.run do
  if n == 0 then return []
  let mut small : Array Nat := #[]
  let mut large : List Nat := []
  let mut d := 1
  while d*d ≤ n do
    if n % d == 0 then
      small := small.push d
      if d != n/d then large := (n/d) :: large
    d := d+1
  return small.toList ++ large

def ncIntDivs (c : Rat) : List Int :=
  (ncDivisors c.num.natAbs).flatMap fun d => [Int.ofNat d,-Int.ofNat d]

def ncSplitQuad (g : Poly) : Option (Poly × Poly) := Id.run do
  let gp := peval g 1
  if gp == 0 then
    if let some q := pdiv? g #[-1,1] then return some (#[-1,1],q)
  for c in ncIntDivs g[0]! do
    for u in ncIntDivs gp do
      let a := u-1-c
      let f : Poly := #[(c:Rat),(a:Rat),1]
      if let some q := pdiv? g f then return some (f,q)
  return none

def ncSplitCubic (g : Poly) : Option (Poly × Poly) := Id.run do
  let gp := peval g 1
  let gm := peval g (-1)
  if gm == 0 then
    if let some q := pdiv? g #[1,1] then return some (#[1,1],q)
  for c in ncIntDivs g[0]! do
    for u in ncIntDivs gp do
      for v in ncIntDivs gm do
        let an := u+v-2*c
        let bn := u-v-2
        if an % 2 == 0 && bn % 2 == 0 then
          let f : Poly := #[(c:Rat),((bn/2: Int):Rat),((an/2: Int):Rat),1]
          if let some q := pdiv? g f then return some (f,q)
  return none

partial def ncIrredFactors (g : Poly) : List Poly :=
  if g.size ≤ 2 then (if g.size == 2 then [g] else []) else
  if g.size ≤ 4 then [g] else
  match ncSplitQuad g with
  | some (f,q) => ncIrredFactors f ++ ncIrredFactors q
  | none =>
    if g.size ≥ 7 then
      match ncSplitCubic g with
      | some (f,q) => ncIrredFactors f ++ ncIrredFactors q
      | none => [g]
    else [g]

def ncFactorize (M : Mat) : Poly × List (Poly × Nat) := Id.run do
  let cp := charpoly M
  let z := (List.range cp.size).takeWhile (fun i => cp[i]! == 0) |>.length
  let mut g := cp.extract z cp.size
  let mut facts : List (Poly × Nat) := []
  if z > 0 then facts := facts ++ [(#[0,1],z)]
  for d in ncIntDivs g[0]! do
    let f : Poly := #[(-(d:Rat)),1]
    let (g',m) := stripFactor g f
    if m > 0 then
      g := g'
      facts := facts ++ [(f,m)]
  for (_,f) in cyc do
    let (g',m) := stripFactor g f
    if m > 0 then
      g := g'
      facts := facts ++ [(f,m)]
  for f in ncIrredFactors g do
    let (g',m) := stripFactor g f
    if m > 0 then
      g := g'
      facts := facts ++ [(f,m)]
  if g.size > 1 then facts := facts ++ [(g,1)]
  return (cp,facts)

def ncfactMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let maxNC := (args[1]?.bind String.toNat?).getD 40
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      match ncMatrix? imgs with
      | none => out.putStrLn s!"{s}\tskip"
      | some (A, k) =>
        if k > maxNC then out.putStrLn s!"{s}\tnc={k} too large"
        else
          let M := incMat imgs.length imgs
          let fA := (ncFactorize A).2
          let fM := (ncFactorize M).2
          let fMM := (ncFactorize (kronM M M)).2
          let fMT := (ncFactorize (kronM M (M.map id |> fun X => (Array.range X.size).map fun i => (Array.range X.size).map fun j => X[j]![i]!))).2
          out.putStrLn s!"{s}\tnc={k}\tA_NC: {factorsS fA}\tM: {factorsS fM}\tM(x)M: {factorsS fMM}\tM(x)M^T: {factorsS fMT}"
      out.flush


-- usage: --ncgraph FILE : for each substitution, the real-overlap graph restricted to non-coincident
-- overlaps, as one JSON line: beta, per node (letters, overlap length as Float), sparse child counts
-- to non-coincident nodes, and the total child length that leaves into coincidence. Used to watch
-- class-resolved hole mass (analysis only; Float lengths).
def floatAt (v : Poly) (beta : Float) : Float :=
  (List.range v.size).foldl (fun s i => s + ratF v[i]! * beta ^ i.toFloat) 0.0

def ncGraphLine (imgsL : List (List Nat)) : String := Id.run do
  match perronData? imgsL with
  | none => return "{\"error\":\"no Perron data\"}"
  | some (g, Lam, lo, hi) =>
    let r := actualOverlaps imgsL g Lam lo hi
    if !r.complete then return "{\"error\":\"overlap graph incomplete\"}"
    let beta := ratF ((lo + hi) / 2)
    let imgs := imgsL.toArray.map List.toArray
    let key (a b : Nat) (t : Poly) := s!"{a},{b},{vecS t}"
    let mut ids : Std.HashMap String Nat := {}
    for i in [0:r.nodes.size] do
      let (a,b,t) := r.nodes[i]!
      ids := ids.insert (key a b t) i
    let offsets : Array (Array Poly) := imgs.map fun w => Id.run do
      let mut p := vzero (g.size-1)
      let mut os := #[]
      for a in w do
        os := os.push p
        p := vadd p Lam[a]!
      return os
    let lenF : Array Float := Lam.map fun v => floatAt v beta
    let ovl (a b : Nat) (t : Poly) : Float :=
      let tf := floatAt t beta
      let hiE := if lenF[a]! < tf + lenF[b]! then lenF[a]! else tf + lenF[b]!
      let loE := if tf > 0.0 then tf else 0.0
      hiE - loE
    let coin : Array Bool := r.nodes.map fun (a,b,t) => a == b && vIsZero t
    let nc := (Array.range r.nodes.size).filter fun i => !coin[i]!
    let mut pos : Std.HashMap Nat Nat := {}
    for k in [0:nc.size] do pos := pos.insert nc[k]! k
    let valid (a b : Nat) (t : Poly) : Bool :=
      fieldSign g (vsub Lam[a]! t) lo hi > 0 && fieldSign g (vadd Lam[b]! t) lo hi > 0
    let mut nodesJ : Array String := #[]
    let mut edgesJ : Array String := #[]
    for k in [0:nc.size] do
      let (a,b,t) := r.nodes[nc[k]!]!
      let mut counts : Std.HashMap Nat Nat := {}
      let mut leak := 0.0
      for i in [0:imgs[a]!.size] do
        for j in [0:imgs[b]!.size] do
          let u := vadd (mulBeta g t) (vsub offsets[b]![j]! offsets[a]![i]!)
          let ai := imgs[a]![i]!
          let bj := imgs[b]![j]!
          if valid ai bj u then
            match ids[key ai bj u]? with
            | some z => match pos[z]? with
              | some c => counts := counts.insert c (counts.getD c 0 + 1)
              | none => leak := leak + ovl ai bj u
            | none => pure ()
      nodesJ := nodesJ.push s!"[{a},{b},{ovl a b t},{leak}]"
      for (c, m) in counts.toList do edgesJ := edgesJ.push s!"[{k},{c},{m}]"
    let imgS := "|".intercalate (imgsL.map fun w => ",".intercalate (w.map toString))
    return s!"\{\"images\":\"{imgS}\",\"beta\":{beta},\"nodes\":[{",".intercalate nodesJ.toList}],\"edges\":[{",".intercalate edgesJ.toList}]}"

def ncgraphMain (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  let out ← IO.getStdout
  for line in txt.splitOn "\n" do
    let s := line.trimAscii.toString
    if s != "" then
      let imgs := (s.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
      out.putStrLn (ncGraphLine imgs)
      out.flush

/-! ## State-dependent image-order debugging game

All actions have the SAME original incidence. Allowing a separate action
at each overlap state is a deliberate relaxation, not an ordinary source.
The full indexed graph is retained. The game tests whether coincidence can
be avoided under that relaxation, and compares every fixed constructor.
-/
def orderGameMain (args : List String) : IO Unit := do
  if args.length < 3 then throw (IO.userError "--order-game IMAGES ROOTS.txt OUTPUT.jsonl [CAP]")
  let imgs := (args[0]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
  let n := imgs.length
  if n == 0 || imgs.any (fun w => w.isEmpty || w.any (· ≥ n)) then throw (IO.userError "invalid source")
  let M := incMat n imgs
  if !primitive M then throw (IO.userError "source not primitive")
  let some (g,Lam,lo,hi) := perronData? imgs | throw (IO.userError "no Perron field")
  if exactPisot? g != some true then throw (IO.userError "Perron factor not certified Pisot")
  let mut number := 1
  for w in imgs do
    number := number * (factN w.length / ((List.range n).foldl (fun z a => z * factN (w.count a)) 1))
  if number > 10000 then throw (IO.userError "constructor family exceeds 10000; no conclusion")
  let mut family : List (List (List Nat)) := [[]]
  for w in imgs do
    let pool := multisetPerms ((List.range n).map w.count)
    family := family.flatMap fun pfx => pool.map fun v => pfx ++ [v]
  let variants := family.toArray
  if variants.size != number then throw (IO.userError "constructor enumeration count mismatch")
  let allImgs := variants.map fun ws => ws.toArray.map List.toArray
  let allOffsets := allImgs.map fun ws => ws.map fun w => historyPositions w Lam
  let d := g.size-1
  let cap := (args[3]?.bind String.toNat?).getD 20000
  let mut nodes : Array (Nat × Nat × Poly) := #[]
  let mut ids : Std.HashMap String Nat := {}
  let mut roots : Array Nat := #[]
  for line in (← IO.FS.readFile (System.FilePath.mk args[1]!)).splitOn "\n" do
    if line.trimAscii.toString != "" then
      let parts := line.splitOn "|"
      if parts.length != 3 then throw (IO.userError "root format a|b|q0,q1,...")
      let a := parts[0]!.toNat!
      let b := parts[1]!.toNat!
      let values := (parts[2]!.splitOn ",").map parseRat?
      if a ≥ n || b ≥ n || values.length != d || values.any Option.isNone then throw (IO.userError "invalid root")
      let t := (values.map (·.getD 0)).toArray
      if fieldSign g (vsub Lam[a]! t) lo hi ≤ 0 || fieldSign g (vadd Lam[b]! t) lo hi ≤ 0 then
        throw (IO.userError "root lacks positive interior overlap")
      let key := historyKey a b t
      let id := ids[key]?.getD nodes.size
      if !ids.contains key then
        ids := ids.insert key nodes.size
        nodes := nodes.push (a,b,t)
      roots := roots.push id
  let out ← IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk args[2]! IO.FS.Mode.write
  let writer : HistoryWriter := ⟨out, ← IO.mkRef 0⟩
  historyEmit writer 0 [("type",historyQuote "order_game_meta"),
    ("interpretation",historyQuote "state-dependent word orders; deliberately relaxed source consistency"),
    ("images",toString imgs),("incidence",historyMat M),("charpoly",historyVec (charpoly M)),
    ("perron_polynomial",historyVec g),("root_interval",historyVec #[lo,hi]),
    ("lengths",historyMat Lam),("variants",toString family),("roots",toString roots.toList),("cap",toString cap)]
  let mut children : Array (Array (Array Nat)) := #[]
  let mut head := 0
  let mut edgeCount := 0
  while head < nodes.size && nodes.size ≤ cap do
    let src := head
    let (a,b,t) := nodes[src]!
    let mut byAction : Array (Array Nat) := #[]
    for action in [0:variants.size] do
      let ws := allImgs[action]!
      let os := allOffsets[action]!
      let mut es : Array Nat := #[]
      for j in [0:ws[a]!.size] do
        for k in [0:ws[b]!.size] do
          let x := ws[a]![j]!
          let y := ws[b]![k]!
          let u := vadd (mulBeta g t) (vsub os[b]![k]! os[a]![j]!)
          if fieldSign g (vsub Lam[x]! u) lo hi > 0 && fieldSign g (vadd Lam[y]! u) lo hi > 0 then
            let key := historyKey x y u
            let dst := ids[key]?.getD nodes.size
            if !ids.contains key then
              ids := ids.insert key nodes.size
              nodes := nodes.push (x,y,u)
            es := es.push dst
            historyEmit writer 0 [("type",historyQuote "game_edge"),("id",toString edgeCount),
              ("src",toString src),("action",toString action),("j",toString j),("k",toString k),
              ("dst",toString dst),("plus_prefix",historyVec os[a]![j]!),("minus_prefix",historyVec os[b]![k]!)]
            edgeCount := edgeCount+1
      if es.isEmpty then throw (IO.userError "positive overlap has no child")
      byAction := byAction.push es
    children := children.push byAction
    head := head+1
  for i in [0:nodes.size] do
    let (a,b,t) := nodes[i]!
    historyEmit writer 0 [("type",historyQuote "game_node"),("id",toString i),
      ("plus_label",toString a),("minus_label",toString b),("displacement",historyVec t),
      ("coincident",toString (a == b && vIsZero t))]
  if head < nodes.size then
    historyEmit writer 0 [("type",historyQuote "game_summary"),("complete","false"),
      ("nodes",toString nodes.size),("expanded",toString head),("indexed_edges",toString edgeCount)]
    out.flush
    return
  let mut ranks : Array (Option Nat) := nodes.map fun (a,b,t) => if a == b && vIsZero t then some 0 else none
  let mut changed := true
  while changed do
    changed := false
    for i in [0:nodes.size] do
      if ranks[i]!.isNone then
        let mut every := true
        let mut bound := 0
        for action in [0:variants.size] do
          let known := (children[i]![action]!).toList.filterMap fun j => ranks[j]!
          if known.isEmpty then every := false
          else bound := max bound (known.foldl min known.head!)
        if every then
          ranks := ranks.set! i (some (bound+1))
          changed := true
  let bad := (List.range nodes.size).filter fun i => ranks[i]!.isNone
  let mut policy : List (List Nat) := []
  for i in bad do
    let action := ((List.range variants.size).find? fun a => children[i]![a]!.all fun j => ranks[j]!.isNone).getD variants.size
    if action == variants.size then throw (IO.userError "adaptive fixed point failed")
    policy := policy ++ [[i,action]]
  let mut fixedBad : List Nat := []
  for action in [0:variants.size] do
    let mut good := nodes.map fun (a,b,t) => a == b && vIsZero t
    let mut more := true
    while more do
      more := false
      for i in [0:nodes.size] do
        if !good[i]! && children[i]![action]!.any (fun j => good[j]!) then
          good := good.set! i true
          more := true
    fixedBad := fixedBad ++ [(good.filter (! ·)).size]
  historyEmit writer 0 [("type",historyQuote "game_summary"),("complete","true"),
    ("nodes",toString nodes.size),("indexed_edges",toString edgeCount),
    ("uniform_escape_ranks","[" ++ ",".intercalate (ranks.toList.map historyNatOpt) ++ "]"),
    ("adaptive_bad_nodes",toString bad),("policy",toString policy),("fixed_bad_counts",toString fixedBad)]
  out.flush
  (← IO.getStdout).putStrLn s!"order-game: {nodes.size} nodes; {variants.size} constructors; adaptive bad={bad.length}; fixed bad={fixedBad}"


/-! ## Shared-choice set game, native (`--game SPEC [NODE_CAP] [SET_CAP]`)

SPEC is an incidence matrix `r0;r1;...` (row j = how often letter j occurs in
each image) or an image list `w0|w1|...`. Every word order of every image is an
action, and ONE action is chosen per generation for all simultaneous overlaps.
A state is the set of current noncoincident overlaps; an action whose children
include a coincidence halts the play. Roots: every pair a ≠ b at displacement 0.
A finite game: a play that never halts revisits a set, so `surviving > 0` iff
some composite of rearrangements of M has a trap. `max_bound` is the longest
play from a root; `layers[k]` counts the sets first reached at generation k.
-/
def gameSpecImages (spec : String) : IO (List (List Nat)) := do
  if spec.contains ';' then
    let rows := (spec.splitOn ";").map fun r => (r.splitOn ",").map String.toNat!
    let n := rows.length
    if rows.any (·.length != n) then throw (IO.userError "matrix not square")
    return (List.range n).map fun i => (List.range n).flatMap fun j => List.replicate ((rows[j]!)[i]!) j
  else return (spec.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!

/-- Overlap graph of the order game: coincidence flags, children by (node, action), roots,
number of actions, and whether every node was expanded within `cap`. -/
def gameGraph (imgs : List (List Nat)) (cap : Nat) (rootLines : List String := []) :
    IO (Array Bool × Array (Array (Array Nat)) × Array Nat × Nat × Bool) := do
  let n := imgs.length
  if n == 0 || imgs.any (fun w => w.isEmpty || w.any (· ≥ n)) then throw (IO.userError "invalid source")
  let M := incMat n imgs
  if !primitive M then throw (IO.userError "source not primitive")
  let some (g,Lam,lo,hi) := perronData? imgs | throw (IO.userError "no Perron field")
  if exactPisot? g != some true then throw (IO.userError "Perron factor not certified Pisot")
  let mut number := 1
  for w in imgs do
    number := number * (factN w.length / ((List.range n).foldl (fun z a => z * factN (w.count a)) 1))
  if number > 10000 then throw (IO.userError "constructor family exceeds 10000; no conclusion")
  let mut family : List (List (List Nat)) := [[]]
  for w in imgs do
    let pool := multisetPerms ((List.range n).map w.count)
    family := family.flatMap fun pfx => pool.map fun v => pfx ++ [v]
  let allImgs := family.toArray.map fun ws => ws.toArray.map List.toArray
  let allOffsets := allImgs.map fun ws => ws.map fun w => historyPositions w Lam
  let d := g.size-1
  let mut nodes : Array (Nat × Nat × Poly) := #[]
  let mut ids : Std.HashMap String Nat := {}
  let mut roots : Array Nat := #[]
  let mut given : Array (Nat × Nat × Poly) := #[]
  for line in rootLines do
    let parts := line.splitOn "|"
    if parts.length != 3 then throw (IO.userError "root format a|b|q0,q1,...")
    let values := (parts[2]!.splitOn ",").map parseRat?
    if values.length != d || values.any Option.isNone then throw (IO.userError "invalid root")
    given := given.push (parts[0]!.toNat!, parts[1]!.toNat!, (values.map (·.getD 0)).toArray)
  if rootLines.isEmpty then
    for a in [0:n] do
      for b in [0:n] do
        if a != b then given := given.push (a,b,vzero d)
  for (a,b,t) in given do
    if a ≥ n || b ≥ n || fieldSign g (vsub Lam[a]! t) lo hi ≤ 0 || fieldSign g (vadd Lam[b]! t) lo hi ≤ 0 then
      throw (IO.userError "root lacks positive interior overlap")
    let key := historyKey a b t
    if !ids.contains key then
      ids := ids.insert key nodes.size
      nodes := nodes.push (a,b,t)
    roots := roots.push ids[key]!
  let mut children : Array (Array (Array Nat)) := #[]
  let mut head := 0
  while head < nodes.size && nodes.size ≤ cap do
    let (a,b,t) := nodes[head]!
    let mut byAction : Array (Array Nat) := #[]
    for action in [0:allImgs.size] do
      let ws := allImgs[action]!
      let os := allOffsets[action]!
      let mut es : Array Nat := #[]
      for j in [0:ws[a]!.size] do
        for k in [0:ws[b]!.size] do
          let x := ws[a]![j]!
          let y := ws[b]![k]!
          let u := vadd (mulBeta g t) (vsub os[b]![k]! os[a]![j]!)
          if fieldSign g (vsub Lam[x]! u) lo hi > 0 && fieldSign g (vadd Lam[y]! u) lo hi > 0 then
            let key := historyKey x y u
            let dst := ids[key]?.getD nodes.size
            if !ids.contains key then
              ids := ids.insert key nodes.size
              nodes := nodes.push (x,y,u)
            es := es.push dst
      if es.isEmpty then throw (IO.userError "positive overlap has no child")
      byAction := byAction.push es
    children := children.push byAction
    head := head+1
  let coin := nodes.map fun (a,b,t) => a == b && vIsZero t
  return (coin, children, roots, allImgs.size, head == nodes.size)

/-- Set-level solve. Returns (sets, complete, surviving sets, max root bound, layers). -/
def gameSolve (coin : Array Bool) (children : Array (Array (Array Nat))) (roots : Array Nat)
    (A setCap : Nat) : Nat × Bool × Nat × Nat × Array Nat := Id.run do
  let W := (coin.size + 63) / 64
  let mut ids : Std.HashMap (Array UInt64) Nat := {}
  let mut states : Array (Array UInt64) := #[]
  let mut depth : Array Nat := #[]
  let mut rootIds : Array Nat := #[]
  for r in roots do
    if !coin[r]! then
      let bits := (Array.replicate W (0 : UInt64)).modify (r / 64) (· ||| ((1 : UInt64) <<< (r % 64).toUInt64))
      match ids[bits]? with
      | some i => rootIds := rootIds.push i
      | none =>
        ids := ids.insert bits states.size
        rootIds := rootIds.push states.size
        states := states.push bits
        depth := depth.push 0
  let mut trans : Array Int := #[]
  let mut head := 0
  while head < states.size && states.size ≤ setCap do
    let cur := states[head]!
    let mut members : Array Nat := #[]
    for w in [0:W] do
      let m := cur[w]!
      if m != 0 then
        for bit in [0:64] do
          if (m >>> bit.toUInt64) &&& 1 != 0 then members := members.push (w*64+bit)
    for a in [0:A] do
      let mut nxt := Array.replicate W (0 : UInt64)
      let mut rej := false
      for i in members do
        if rej then break
        for c in children[i]![a]! do
          if coin[c]! then
            rej := true
            break
          nxt := nxt.modify (c / 64) (· ||| ((1 : UInt64) <<< (c % 64).toUInt64))
      if rej then trans := trans.push (-1)
      else
        match ids[nxt]? with
        | some j => trans := trans.push (j : Int)
        | none =>
          ids := ids.insert nxt states.size
          trans := trans.push (states.size : Int)
          states := states.push nxt
          depth := depth.push (depth[head]!+1)
    head := head+1
  let S := states.size
  let mut layers : Array Nat := #[]
  for k in depth do
    while layers.size ≤ k do layers := layers.push 0
    layers := layers.modify k (·+1)
  if head < S then return (S, false, 0, 0, layers)
  -- reverse Kahn: a set is resolved once every non-halting action leads to a resolved set;
  -- the unresolved sets are exactly those with an infinite non-halting play.
  let mut pending : Array Nat := Array.replicate S 0
  let mut preds : Array (Array Nat) := Array.replicate S #[]
  for s in [0:S] do
    for a in [0:A] do
      let c := trans[s*A+a]!
      if c ≥ 0 then
        pending := pending.modify s (·+1)
        preds := preds.modify c.toNat (·.push s)
  let mut queue : Array Nat := (Array.range S).filter fun s => pending[s]! == 0
  let mut rank : Array Nat := Array.replicate S 0
  let mut qh := 0
  while qh < queue.size do
    let s := queue[qh]!
    let mut best := 1
    for a in [0:A] do
      let c := trans[s*A+a]!
      if c ≥ 0 then best := max best (1 + rank[c.toNat]!)
    rank := rank.set! s best
    for p in preds[s]! do
      pending := pending.modify p (· - 1)
      if pending[p]! == 0 then queue := queue.push p
    qh := qh+1
  let surviving := S - queue.size
  let bound := if surviving == 0 then rootIds.foldl (fun z r => max z rank[r]!) 0 else 0
  return (S, true, surviving, bound, layers)

def gameRun (spec : String) (nodeCap setCap : Nat) (rootLines : List String := []) : IO String := do
  let t0 ← IO.monoMsNow
  let imgs ← gameSpecImages spec
  let (coin, children, roots, A, complete) ← gameGraph imgs nodeCap rootLines
  let head := s!"\"spec\": \"{spec}\", \"images\": \"{"|".intercalate (imgs.map fun w => ",".intercalate (w.map toString))}\", \"nodes\": {coin.size}, \"orderings\": {A}"
  if !complete then
    return s!"\{{head}, \"complete\": false, \"stage\": \"nodes\", \"ms\": {(← IO.monoMsNow) - t0}}"
  let (S, done, surv, bound, layers) := gameSolve coin children roots A setCap
  let tail := if done then s!"\"surviving\": {surv}, \"max_bound\": {bound}" else "\"stage\": \"sets\""
  return s!"\{{head}, \"sets\": {S}, \"complete\": {done}, {tail}, \"layers\": {layers.toList}, \"ms\": {(← IO.monoMsNow) - t0}}"

def gameMain (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "--game SPEC|@FILE [NODE_CAP] [SET_CAP] [ROOTS.txt]")
  let nodeCap := (args[1]?.bind String.toNat?).getD 60000
  let setCap := (args[2]?.bind String.toNat?).getD 2000000
  let specs ← if args[0]!.startsWith "@" then
      pure (((← IO.FS.readFile (System.FilePath.mk (args[0]!.drop 1).toString)).splitOn "\n").filter (·.trimAscii.toString != ""))
    else pure [args[0]!]
  let rootLines ← match args[3]? with
    | some f => pure (((← IO.FS.readFile (System.FilePath.mk f)).splitOn "\n").map (·.trimAscii.toString) |>.filter (· != ""))
    | none => pure []
  let out ← IO.getStdout
  for spec in specs do
    let line ← try gameRun spec.trimAscii.toString nodeCap setCap rootLines
      catch e => pure s!"\{\"spec\": \"{spec.trimAscii}\", \"error\": \"{e}\"}"
    out.putStrLn line
    out.flush

/-- One matrix stage of the source-sound memory search. EVERY distinct word
ordering has the same original incidence action, and gets its own actual
return-patch graph and all-depth memory certificate. Bounds are resource
limits, never evidence that an NC candidate is absent. -/
def memoryMatrixMain (args : List String) : IO Unit := do
  if args.length < 2 then throw (IO.userError "--memory-matrix SPEC OUTPUT_DIR [MAX_ORDERS=10000]")
  let imgs ← gameSpecImages args[0]!
  let n := imgs.length
  if n == 0 || imgs.any (fun w => w.isEmpty || w.any (· ≥ n)) then
    throw (IO.userError "invalid matrix-stage source")
  let M := incMat n imgs
  if !primitive M then throw (IO.userError "matrix-stage source is not primitive")
  let limit := (args[2]?.bind String.toNat?).getD 10000
  let mut number := 1
  for w in imgs do
    number := number * (factN w.length / ((List.range n).foldl (fun z a => z*factN (w.count a)) 1))
  let out ← IO.getStdout
  if number > limit then
    out.putStrLn (historyObj [("type",historyQuote "memory_matrix_summary"),("complete","false"),
      ("required_orderings",toString number),("ordering_limit",toString limit),
      ("reason",historyQuote "finite resource limit; no obstruction verdict")])
    return
  let mut family : List (List (List Nat)) := [[]]
  for w in imgs do
    let variants := multisetPerms ((List.range n).map w.count)
    family := family.flatMap fun pre => variants.map fun word => pre++[word]
  if family.length != number then throw (IO.userError "matrix-stage ordering enumeration mismatch")
  IO.FS.createDirAll (System.FilePath.mk args[1]!)
  let mut completed := 0
  let mut errors := 0
  for (words,index) in family.zipIdx do
    if incMat n words != M then throw (IO.userError "matrix-stage constructor changed original incidence")
    let spec := "|".intercalate (words.map fun w => ",".intercalate (w.map toString))
    let path := (System.FilePath.mk args[1]! / s!"ordering-{index}.jsonl").toString
    try
      -- Zero bounded-history records: the certificate itself covers all depths.
      historyMain [spec,path,"0","0"]
      completed := completed+1
      out.putStrLn (historyObj [("type",historyQuote "memory_matrix_case"),("index",toString index),
        ("images",toString words),("trace",historyQuote path),("complete","true")])
    catch err =>
      errors := errors+1
      out.putStrLn (historyObj [("type",historyQuote "memory_matrix_case"),("index",toString index),
        ("images",toString words),("trace",historyQuote path),("complete","false"),
        ("reason",historyQuote (toString err))])
    out.flush
  out.putStrLn (historyObj [("type",historyQuote "memory_matrix_summary"),
    ("complete",toString (completed == number)),("orderings",toString number),
    ("completed",toString completed),("errors",toString errors),("incidence",historyMat M)])


/-! Reconstruction export: historyMain checks every indexed occurrence and
retains coincidence exits. The neutral determinant is computed in the
Perron field; this executable result is not itself a kernel proof. -/
def modelBoundedSign (g v : Poly) (a b : Rat) : Option Int := Id.run do
  if vIsZero v then return some 0
  let mut lo := a
  let mut hi := b
  for _ in [0:24] do
    if peval g lo == 0 then
      let x := peval v lo
      return some (if x > 0 then 1 else if x < 0 then -1 else 0)
    if peval g hi == 0 then
      let x := peval v hi
      return some (if x > 0 then 1 else if x < 0 then -1 else 0)
    let (lower,upper) := polyInterval v lo hi
    if lower > 0 then return some 1
    if upper < 0 then return some (-1)
    (lo,hi) := refineBracket g lo hi
  return none

def modelDetFromCount (g : Poly) (Q : Mat) : Option Poly := do
  let n := Q.size
  let d := g.size-1
  let mut value := vzero d
  for coefficient in (charpoly Q).toList.reverse do
    let mut constant := vzero d
    constant := constant.set! 0 coefficient
    value := vadd (mulBeta g value) constant
  let mut betaPow := vzero d
  betaPow := betaPow.set! 0 1
  for _ in [0:n] do betaPow := mulBeta g betaPow
  let inverse ← fieldInv? g betaPow
  return fieldMul g value inverse

def modelSignText (s : Option Int) : String :=
  match s with
  | none => "unknown"
  | some v => if v > 0 then "positive" else if v < 0 then "negative" else "zero"

def modelIndexedEdges? (images : List (List Nat)) (g : Poly) (Lam : Mat) (lo hi : Rat)
    (r : ActualOverlapResult) : Option (Array HistoryEdge) := Id.run do
  let imgs := images.toArray.map List.toArray
  let mut ids : Std.HashMap String Nat := {}
  for i in [0:r.nodes.size] do
    let (a,b,t) := r.nodes[i]!
    ids := ids.insert (historyKey a b t) i
  let offsets := imgs.map fun word => historyPositions word Lam
  let mut indexed : Array HistoryEdge := #[]
  for src in [0:r.nodes.size] do
    let (a,b,t) := r.nodes[src]!
    for j in [0:imgs[a]!.size] do
      for k in [0:imgs[b]!.size] do
        let aa := imgs[a]![j]!
        let bb := imgs[b]![k]!
        let u := vadd (mulBeta g t) (vsub offsets[b]![k]! offsets[a]![j]!)
        if fieldSign g (vsub Lam[aa]! u) lo hi > 0 && fieldSign g (vadd Lam[bb]! u) lo hi > 0 then
          let some dst := ids[historyKey aa bb u]? | return none
          indexed := indexed.push ⟨src,dst,j,k⟩
  return some indexed

def modelOverlapMass? (g : Poly) (Lam : Mat) (lo hi : Rat) (node : Nat × Nat × Poly) : Option Poly := do
  let (a,b,u) := node
  let right := vadd u Lam[b]!
  let comparison ← modelBoundedSign g (vsub Lam[a]! right) lo hi
  let uSign ← modelBoundedSign g u lo hi
  let upper := if comparison ≤ 0 then Lam[a]! else right
  let lower := if uSign > 0 then u else vzero (g.size-1)
  let mass := vsub upper lower
  let sign ← modelBoundedSign g mass lo hi
  if sign > 0 then return mass else none

def modelRefinementWeights? (images : List (List Nat)) (g : Poly) (Lam : Mat) : Option (Array Mat) := Id.run do
  let d := g.size-1
  let mut one := vzero d
  one := one.set! 0 1
  let mut result : Array Mat := #[]
  for a in [0:images.length] do
    let some inverse := fieldInv? g (mulBeta g Lam[a]!) | return none
    let mut row : Mat := #[]
    let mut sum := vzero d
    for child in images[a]! do
      let weight := fieldMul g Lam[child]! inverse
      sum := vadd sum weight
      row := row.push weight
    if sum != one then return none
    result := result.push row
  return some result

/-- Exact finite-horizon loss, preserving every indexed edge in the full
partition audit. A missing sign or inverse yields unknown, never success. -/
def modelEscape? (g : Poly) (Lam : Mat) (lo hi : Rat) (r : ActualOverlapResult)
    (edges : Array HistoryEdge) (Q : Mat) (h : Nat) : Option String := Id.run do
  if h == 0 || Q.isEmpty then return none
  let d := g.size-1
  let mut masses : Mat := #[]
  for node in r.nodes do
    let some m := modelOverlapMass? g Lam lo hi node | return none
    masses := masses.push m
  let mut childMass : Mat := Array.replicate r.nodes.size (vzero d)
  for e in edges do childMass := childMass.set! e.src (vadd childMass[e.src]! masses[e.dst]!)
  for i in [0:r.nodes.size] do
    if childMass[i]! != mulBeta g masses[i]! then return none
  let nc := (Array.range r.nodes.size).filter fun i =>
    let (a,b,u) := r.nodes[i]!
    !(a == b && vIsZero u)
  if nc.size != Q.size then return none
  let lm : Mat := nc.map fun i => masses[i]!
  let mut current := lm
  let mut betaPow := vzero d
  betaPow := betaPow.set! 0 1
  for _ in [0:h] do
    betaPow := mulBeta g betaPow
    current := (Array.range Q.size).map fun i =>
      (Array.range Q.size).foldl (fun acc j => vadd acc (current[j]!.map (Q[i]![j]! * ·))) (vzero d)
  let mut one := vzero d
  one := one.set! 0 1
  let mut losses : Mat := #[]
  for i in [0:Q.size] do
    let some denominator := fieldInv? g (fieldMul g betaPow lm[i]!) | return none
    losses := losses.push (vsub one (fieldMul g current[i]! denominator))
  let mut minimum := losses[0]!
  for loss in losses do
    let some comparison := modelBoundedSign g (vsub loss minimum) lo hi | return none
    if comparison < 0 then minimum := loss
  let some sign := modelBoundedSign g minimum lo hi | return none
  if sign < 0 then return none
  let scale : Rat := ((Q.size*h*h : Nat) : Rat)
  let lower := (fieldMul g minimum minimum).map (· / scale)
  return some (historyObj [("available","true"),("horizon",toString h),
    ("partition_verified","true"),("epsilon_by_nc_state",historyMat losses),
    ("epsilon_min",historyVec minimum),("strict_loss",toString (decide (sign > 0))),
    ("candidate_eigenvalue_lower_bound",historyVec lower),
    ("bound_status",historyQuote "exact_field_expression; analytic_bound_not_yet_kernel_linked")])

def modelFace? (edges : Array HistoryEdge) (requested : Option String) : Option (Nat × Nat × Nat × Nat) := Id.run do
  if let some spec := requested then
    let values := (spec.splitOn ",").filterMap String.toNat?
    if values.length != 4 then return none
    let a := values[0]!
    let b := values[1]!
    let c := values[2]!
    let d := values[3]!
    if a ≥ edges.size || b ≥ edges.size || c ≥ edges.size || d ≥ edges.size then return none
    let e₁ := edges[a]!
    let e₂ := edges[b]!
    let e₃ := edges[c]!
    let e₄ := edges[d]!
    if e₁.dst != e₂.src || e₃.dst != e₄.src || e₁.src != e₃.src || e₂.dst != e₄.dst || (a == c && b == d) then
      return none
    return some (a,b,c,d)
  let mut seen : Std.HashMap String (Nat × Nat) := {}
  let maxNode := edges.foldl (fun m e => max m (max e.src e.dst)) 0
  let mut outgoing : Array (Array Nat) := Array.replicate (maxNode+1) #[]
  for i in [0:edges.size] do
    let e := edges[i]!
    outgoing := outgoing.set! e.src (outgoing[e.src]!.push i)
  for a in [0:edges.size] do
    let e₁ := edges[a]!
    for b in outgoing[e₁.dst]! do
      let e₂ := edges[b]!
      let key := s!"{e₁.src},{e₂.dst}"
      if let some (c,d) := seen[key]? then
        if a != c || b != d then return some (c,d,a,b)
      else seen := seen.insert key (a,b)
  return none

def modelFaceOutput? (g : Poly) (Lam : Mat) (lo hi : Rat) (r : ActualOverlapResult)
    (edges : Array HistoryEdge) (requested : Option String) : Option String := do
  let (a,b,c,d) ← modelFace? edges requested
  let weight (i : Nat) : Option Poly := do
    let e := edges[i]!
    let source ← modelOverlapMass? g Lam lo hi r.nodes[e.src]!
    let target ← modelOverlapMass? g Lam lo hi r.nodes[e.dst]!
    let denominator ← fieldInv? g (mulBeta g source)
    return fieldMul g target denominator
  let w₁ ← weight a
  let w₂ ← weight b
  let w₃ ← weight d
  let w₄ ← weight c
  return historyObj [("available","true"),("paths",toString [[a,b],[c,d]]),
    ("oriented_edge_ids",toString [a,b,d,c]),("reversed",toString [false,false,true,true]),
    ("edge_coefficients","[" ++ ",".intercalate ([w₁,w₂,w₃,w₄].map historyVec) ++ "]"),
    ("coefficient_rule",historyQuote "child_overlap_length/(beta*parent_overlap_length)")]

/-- Derive parity from the ORIGINAL graph only. Verify the involution and
every indexed edge, including coincidence exits, before forming sectors. -/
def modelParity? (g : Poly) (r : ActualOverlapResult) (Q : Mat)
    (indexed : Array HistoryEdge) : Option (Nat × Poly × Poly) := Id.run do
  let mut ids : Std.HashMap String Nat := {}
  for i in [0:r.nodes.size] do
    let (a,b,t) := r.nodes[i]!
    ids := ids.insert (historyKey a b t) i
  let mut flip : Array Nat := #[]
  for (a,b,t) in r.nodes do
    let some j := ids[historyKey b a (vneg t)]? | return none
    flip := flip.push j
  if !(List.range flip.size).all (fun i => flip[flip[i]!]! == i) then return none
  let coin := r.nodes.map fun (a,b,t) => a == b && vIsZero t
  if !(List.range flip.size).all (fun i => coin[i]! == coin[flip[i]!]!) then return none
  let nc := (Array.range r.nodes.size).filter fun i => !coin[i]!
  if nc.size != Q.size then return none
  let mut ncPosition : Std.HashMap Nat Nat := {}
  for i in [0:nc.size] do ncPosition := ncPosition.insert nc[i]! i
  let mut partner : Array Nat := #[]
  for i in nc do
    let some j := ncPosition[flip[i]!]? | return none
    if nc[j]! == i then return none
    partner := partner.push j
  let mut edgeKeys : Std.HashSet String := {}
  for e in indexed do edgeKeys := edgeKeys.insert s!"{e.src},{e.j},{e.k},{e.dst}"
  for e in indexed do
    if !edgeKeys.contains s!"{flip[e.src]!},{e.k},{e.j},{flip[e.dst]!}" then return none
  let reps := (Array.range nc.size).filter fun i => i < partner[i]!
  if reps.size*2 != nc.size then return none
  let plus : Mat := reps.map fun i => reps.map fun j => Q[i]![j]!+Q[i]![partner[j]!]!
  let minus : Mat := reps.map fun i => reps.map fun j => Q[i]![j]!-Q[i]![partner[j]!]!
  let some dp := modelDetFromCount g plus | return none
  let some dm := modelDetFromCount g minus | return none
  let some full := modelDetFromCount g Q | return none
  if fieldMul g dp dm != full then return none
  return some (reps.size,dp,dm)

/-- Exact information-coordinate data. The velocity is i times the real
commutator exported here. A Frobenius norm is not mislabeled as the operator
norm, and no charge/speed constant is invented from determinant data. -/
def modelInformation? (g : Poly) (Lam : Mat) (lo hi : Rat)
    (r : ActualOverlapResult) (Q : Mat) : Option String := Id.run do
  let d := g.size-1
  let nc := (Array.range r.nodes.size).filter fun i =>
    let (a,b,u) := r.nodes[i]!
    !(a == b && vIsZero u)
  if nc.isEmpty || nc.size != Q.size then return none
  let mut one := vzero d
  one := one.set! 0 1
  let mut masses : Mat := #[]
  let mut inverses : Mat := #[]
  let positions := nc.map fun i => r.nodes[i]!.2.2
  for i in nc do
    let some mass := modelOverlapMass? g Lam lo hi r.nodes[i]! | return none
    let some inverse := fieldInv? g (mulBeta g mass) | return none
    masses := masses.push mass
    inverses := inverses.push inverse
  let boundary : Array Mat := (Array.range nc.size).map fun i =>
    (Array.range nc.size).map fun j =>
      vsub (if i == j then one else vzero d)
        ((fieldMul g inverses[i]! masses[j]!).map (Q[i]![j]! * ·))
  let hamiltonian : Array Mat := (Array.range nc.size).map fun i =>
    (Array.range nc.size).map fun j =>
      (Array.range nc.size).foldl (fun acc k =>
        vadd acc (fieldMul g boundary[k]![i]! boundary[k]![j]!)) (vzero d)
  let commutator : Array Mat := (Array.range nc.size).map fun i =>
    (Array.range nc.size).map fun j =>
      fieldMul g hamiltonian[i]![j]! (vsub positions[j]! positions[i]!)
  let mut squaredFrobenius := vzero d
  for row in commutator do
    for entry in row do squaredFrobenius := vadd squaredFrobenius (fieldMul g entry entry)
  let encoded (matrix : Array Mat) := "[" ++ ",".intercalate (matrix.toList.map historyMat) ++ "]"
  return some (historyObj [("available","true"),("nc_node_ids",toString nc.toList),
    ("signed_positions",historyMat positions),("hamiltonian",encoded hamiltonian),
    ("real_commutator",encoded commutator),
    ("velocity_convention",historyQuote "i times real_commutator; hbar explicit"),
    ("squared_frobenius",historyVec squaredFrobenius),
    ("squared_frobenius_sign",historyQuote (modelSignText (modelBoundedSign g squaredFrobenius lo hi))),
    ("operator_norm",historyQuote "not_computed"),
    ("speed_charge_ratio",historyQuote "not_computed_requires_sector_energies_and_operator_norm")])


/-! Uniform exact model construction. Coefficients stay in Q(beta).
Spectral values outside that field are represented by polynomial root
selectors and exact expression trees, never by floating-point samples. -/
abbrev ModelMatrix := Array Mat

def modelConst (d : Nat) (q : Rat) : Poly := (vzero d).set! 0 q

def modelMatrixJson (A : ModelMatrix) : String :=
  "[" ++ ",".intercalate (A.toList.map historyMat) ++ "]"

def modelIdentity (n d : Nat) : ModelMatrix :=
  (Array.range n).map fun i => (Array.range n).map fun j => modelConst d (if i == j then 1 else 0)

def modelMatrixSub (A B : ModelMatrix) : ModelMatrix :=
  (Array.range A.size).map fun i => (Array.range A.size).map fun j => vsub A[i]![j]! B[i]![j]!

def modelMatrixMul (g : Poly) (A B : ModelMatrix) : ModelMatrix :=
  (Array.range A.size).map fun i => (Array.range B[0]!.size).map fun j =>
    (Array.range B.size).foldl (fun z k => vadd z (fieldMul g A[i]![k]! B[k]![j]!)) (vzero (g.size-1))

def modelMatrixTranspose (A : ModelMatrix) : ModelMatrix :=
  (Array.range A.size).map fun i => (Array.range A.size).map fun j => A[j]![i]!

def modelGram (g : Poly) (B : ModelMatrix) : ModelMatrix :=
  modelMatrixMul g (modelMatrixTranspose B) B

/-- Hessenberg similarity and its determinant recurrence over the exact field.
This one algorithm is used for every operator and every list row. -/
def modelCharacteristic? (g : Poly) (input : ModelMatrix) : Option Mat := Id.run do
  let n := input.size
  let d := g.size-1
  let zero := vzero d
  let one := modelConst d 1
  let mut A := input
  for m in [0:n-1] do
    let mut pivot := m+1
    while pivot < n && vIsZero A[pivot]![m]! do pivot := pivot+1
    if pivot < n then
      if pivot != m+1 then
        let row := A[m+1]!
        A := (A.set! (m+1) A[pivot]!).set! pivot row
        A := A.map fun row => (row.set! (m+1) row[pivot]!).set! pivot row[m+1]!
      let some inverse := fieldInv? g A[m+1]![m]! | return none
      for i in [m+2:n] do
        let factor := fieldMul g A[i]![m]! inverse
        if !vIsZero factor then
          let row := (Array.range n).map fun j => vsub A[i]![j]! (fieldMul g factor A[m+1]![j]!)
          A := A.set! i row
          for j in [0:n] do
            A := A.set! j (A[j]!.set! (m+1) (vadd A[j]![m+1]! (fieldMul g factor A[j]![i]!)))
  let mut polys : Array Mat := #[#[one]]
  for k in [0:n] do
    let previous := polys[k]!
    let mut next : Mat := (Array.range (k+2)).map fun j =>
      vsub (if j == 0 then zero else previous[j-1]!)
        (if j < previous.size then fieldMul g A[k]![k]! previous[j]! else zero)
    let mut chain := one
    for reverse in [0:k] do
      let i := k-1-reverse
      chain := fieldMul g chain A[i+1]![i]!
      let factor := fieldMul g A[i]![k]! chain
      for j in [0:i+1] do
        next := next.set! j (vsub next[j]! (fieldMul g factor polys[i]![j]!))
    polys := polys.push next
  return some polys[n]!

def modelSpectrumJson (g : Poly) (A : ModelMatrix) (psd : Bool) : String :=
  match modelCharacteristic? g A with
  | none => historyObj [("status",historyQuote "exact_field_operation_failed")]
  | some coefficients =>
    if coefficients.size != A.size+1 || !vIsZero (vsub coefficients.back! (modelConst (g.size-1) 1)) then
      historyObj [("status",historyQuote "characteristic_degree_or_monicity_failure")]
    else if A.size > 0 && !vIsZero (vadd coefficients[A.size-1]!
      ((Array.range A.size).foldl (fun acc i => vadd acc A[i]![i]!) (vzero (g.size-1)))) then
      historyObj [("status",historyQuote "characteristic_trace_identity_failure")]
    else Id.run do
      let zeroMultiplicity := (coefficients.toList.takeWhile vIsZero).length
      return historyObj [("coefficient_field",historyQuote "Q(beta)"),
        ("characteristic_polynomial",historyMat coefficients),
        ("coefficient_order",historyQuote "ascending powers of spectral variable E"),
        ("spectrum",historyQuote (if psd then "all real nonnegative roots, with multiplicity" else "all complex roots, with multiplicity")),
        ("eigenspaces",historyQuote "ker(operator-E*I), over the selected algebraic extension"),
        ("operator",modelMatrixJson A),("zero_multiplicity",toString zeroMultiplicity),
        ("ground",if A.isEmpty || !psd then "null" else historyObj [("op",historyQuote "least_real_root"),("polynomial",historyMat coefficients)]),
        ("gap_above_zero",if zeroMultiplicity >= A.size || !psd then "null" else
          historyObj [("op",historyQuote "least_strictly_positive_real_root"),("polynomial",historyMat coefficients)]),
        ("representation",historyQuote "exact algebraic root selectors; no decimal approximation")]

/-- Canonical two-sided legal substitution seed: a cycle of the actual
last/first map on legal adjacent letters. -/
def modelRenderSeed? (images : List (List Nat)) : Option (Nat × Nat × Nat) := Id.run do
  let imgs := images.toArray.map List.toArray
  let pairs := legalPairs imgs
  if pairs.isEmpty then return none
  let mut seen : Std.HashMap (Nat × Nat) Nat := {}
  let mut pair := pairs[0]!
  let mut depth := 0
  while !seen.contains pair do
    seen := seen.insert pair depth
    pair := (imgs[pair.1]!.back!,imgs[pair.2]![0]!)
    depth := depth+1
  return some (pair.1,pair.2,depth-seen[pair]!)

def modelSpectralProgram (images : List (List Nat)) (g : Poly) (Lam : Mat)
    (lo hi : Rat) (pure : Option Bool) : String := Id.run do
  let d := g.size-1
  let imgs := images.toArray.map List.toArray
  let generators := exactReturnGenerators imgs Lam d
  let returns := hnfBasis generators d
  let ps := powerSums g (2*d)
  let traceGram : Mat := (Array.range returns.size).map fun i => (Array.range returns.size).map fun j =>
    (Array.range d).foldl (fun z u => z+(Array.range d).foldl
      (fun z v => z+returns[i]![u]!*returns[j]![v]!*ps[u+v]!) 0) 0
  let dual := (invQ traceGram).map (fun inverse => matmulA inverse returns)
  let occurrences := imgs.map fun word => historyPositions word Lam
  let betaMatrix := transpose ((Array.range d).map fun j => mulBeta g ((vzero d).set! j 1))
  let denominator := Lam.foldl (fun den length => length.foldl (fun den c => Nat.lcm den c.den) den) 1
  let returnAction := (invQ returns).bind fun inverse =>
    let rows := matmulA (returns.map (mulBeta g)) inverse
    if rows.all (fun row => row.all (fun c => c.den == 1)) then some (transpose rows) else none
  let seed := match modelRenderSeed? images with
    | none => "null"
    | some (a,b,p) => historyObj [("left_letter",toString a),("right_letter",toString b),("period",toString p)]
  return historyObj [("field_polynomial",historyVec g),("real_embedding_interval",historyVec #[lo,hi]),
    ("substitution",toString images),("tile_lengths",historyMat Lam),
    ("prefix_offsets","[" ++ ",".intercalate (occurrences.toList.map historyMat) ++ "]"),
    ("return_module",historyMat returns),("trace_gram",historyMat traceGram),
    ("trace_dual",dual.map historyMat |>.getD "null"),
    ("adelic_carrier",historyObj [
      ("archimedean",historyQuote "all conjugate embeddings, with the distinguished physical real embedding separated"),
      ("ambient_beta_action",historyMat betaMatrix),("ambient_coefficient_denominator",toString denominator),
      ("source_return_beta_action",returnAction.map historyMat |>.getD "null"),
      ("source_lattice",historyMat returns),
      ("finite_places",historyQuote "the beta-adic inverse limit of the ACTUAL return module modulo beta^n times that module"),
      ("quotient_order",historyQuote "abs(norm(beta))^n; unit cases have trivial beta-adic quotient"),
      ("beta_norm",historyQuote (ratS (if d%2 == 0 then g[0]! else -g[0]!))),
      ("diagonal_embedding",historyQuote "the SAME Q(beta) displacement in archimedean and finite coordinates"),
      ("admissibility",historyQuote "actual source words and same-letter return witnesses; ambient arithmetic membership is not source realization")]),
    ("frequency_module",historyQuote "physical embedding of union_n beta^(-n)*trace_dual(return_module)"),
    ("pure_point",pure.map toString |>.getD "null"),("classification_basis",historyQuote (if pure.isSome then "complete actual-overlap coincidence calculation" else "not classified by an actual-overlap calculation")),
    ("characters",historyQuote "chi_k(x)=exp(2*pi*i*k*x)"),
    ("fourier_matrix",historyQuote "B(k)[a,b]=sum_{j:word(b)[j]=a} exp(-2*pi*i*k*prefix(b,j))"),
    ("level_n_fourier_matrix",historyQuote "B(k)*B(beta*k)*...*B(beta^(n-1)*k)"),
    ("colour_amplitudes",historyQuote "A_a(k)=lim_n beta^(-n)/length(seed) * [B(k)...B(beta^(n-1)*k)]_(a,seed)"),
    ("diffraction",historyQuote "sum_k A_a(k)*conj(A_b(k))*delta_k; zero-amplitude extinctions are retained"),
    ("amplitude_status",historyQuote "exact limit-defined amplitudes; convergence bounds not yet constructed by this producer"),
    ("two_sided_render_seed",seed),
    ("rendering",historyQuote "exact hierarchical prefix descent in the legal two-sided seed, at arbitrary Q(beta) distance")]

/-- All canonical finite operators come from the SAME full indexed graph. -/
def modelExpression (op : String) (args : List String) : String :=
  historyObj [("op",historyQuote op),("args","[" ++ ",".intercalate args ++ "]")]

def modelSelectedRoot (operator selector : String) : String :=
  historyObj [("op",historyQuote "root"),("operator",historyQuote operator),("selector",historyQuote selector)]

def modelPhysical? (images : List (List Nat)) (g : Poly) (Lam : Mat) (lo hi : Rat)
    (graph : ActualOverlapResult) (indexed : Array HistoryEdge) (Q : Mat) : Option String := Id.run do
  let d := g.size-1
  let nn := graph.nodes.size
  let zero := vzero d
  let mut masses : Mat := #[]
  let mut inverses : Mat := #[]
  for node in graph.nodes do
    let some mass := modelOverlapMass? g Lam lo hi node | return none
    let some inverse := fieldInv? g (mulBeta g mass) | return none
    masses := masses.push mass
    inverses := inverses.push inverse
  let coin := graph.nodes.map fun (a,b,u) => a == b && vIsZero u
  let nc := (Array.range nn).filter fun i => !coin[i]!
  let mut full : ModelMatrix := Array.replicate nn (Array.replicate nn zero)
  let mut laplace := full
  let mut sourceDensity := Array.replicate nn zero
  for e in indexed do
    let weight := fieldMul g masses[e.dst]! inverses[e.src]!
    full := full.set! e.src (full[e.src]!.set! e.dst (vadd full[e.src]![e.dst]! weight))
    laplace := laplace.set! e.src (laplace[e.src]!.set! e.src (vadd laplace[e.src]![e.src]! weight))
    laplace := laplace.set! e.dst (laplace[e.dst]!.set! e.dst (vadd laplace[e.dst]![e.dst]! weight))
    laplace := laplace.set! e.src (laplace[e.src]!.set! e.dst (vsub laplace[e.src]![e.dst]! weight))
    laplace := laplace.set! e.dst (laplace[e.dst]!.set! e.src (vsub laplace[e.dst]![e.src]! weight))
    if !coin[e.src]! && coin[e.dst]! then
      sourceDensity := sourceDensity.set! e.src (vadd sourceDensity[e.src]! weight)
  for i in [0:nn] do
    let total := full[i]!.foldl vadd zero
    if !vIsZero (vsub total (modelConst d 1)) then return none
    if !vIsZero (laplace[i]!.foldl vadd zero) then return none
  let fullHamiltonian := modelGram g (modelMatrixSub (modelIdentity nn d) full)
  let P : ModelMatrix := nc.map fun i => nc.map fun j => full[i]![j]!
  let B := modelMatrixSub (modelIdentity nc.size d) P
  let H := modelGram g B
  let C : ModelMatrix := (Array.range nc.size).map fun i => (Array.range nc.size).map fun j =>
    fieldMul g H[i]![j]! (vsub graph.nodes[nc[j]!]!.2.2 graph.nodes[nc[i]!]!.2.2)
  let speedSquared := modelGram g C
  let energy := modelSpectrumJson g H true
  let speed := modelSpectrumJson g speedSquared true
  let sourcePure := graph.complete && graph.reachesCoincidence.all id
  let velocityZero := C.all fun row => row.all vIsZero
  let mut minimumLength := Lam[0]!
  for length in Lam do
    if fieldSign g (vsub length minimumLength) lo hi < 0 then minimumLength := length
  let speedExpression := if velocityZero then "0" else
    modelExpression "sqrt" [modelSelectedRoot "speed_squared" "greatest_real"]
  let screeningMass := if sourcePure && !nc.isEmpty then
    modelSelectedRoot "information_operator" "least_real" else "0"
  let susceptibility := if sourcePure && !nc.isEmpty then
    modelExpression "inverse" [screeningMass] else
    historyObj [("kind",historyQuote "massless_uniform_mode"),("response",historyQuote "unbounded"),
      ("reason",historyQuote "L*1=0; nonzero uniform source has no static solution at zero screening mass")]
  let parityLicensed := (modelParity? g graph Q indexed).isSome && !nc.isEmpty
  let mut casimirSector := historyObj [("available","false")]
  if parityLicensed then
    if let some (a,b,c,e) := modelFace? indexed none then
      let edges := [a,b,e,c]
      let weights := edges.map fun id =>
        let edge := indexed[id]!
        fieldMul g masses[edge.dst]! inverses[edge.src]!
      let mut minimum := weights.head!
      for weight in weights do
        if fieldSign g (vsub weight minimum) lo hi < 0 then minimum := weight
      let gap := minimum.map (fun value => value*(3:Rat)/4)
      let proxy : ModelMatrix := (Array.range 3).map fun i => (Array.range 3).map fun j =>
        if i == j && i > 0 then gap else zero
      casimirSector := historyObj [("available","true"),("actual_oriented_edge_ids",toString edges),
        ("edge_weights","[" ++ ",".intercalate (weights.map historyVec) ++ "]"),
        ("minimum_edge_weight",historyVec minimum),("fundamental_casimir","3/4"),
        ("proxy_hamiltonian",modelMatrixJson proxy),("exact_proxy_gap",historyVec gap),
        ("proxy_spectrum","[" ++ ",".intercalate [historyVec zero,historyVec gap,historyVec gap] ++ "]"),
        ("normalization",historyQuote "vacuum plus fundamental traceless doublet, generators sigma_j/2"),
        ("scope",historyQuote "finite Casimir kinetic proxy, not the interacting infinite-dimensional Yang-Mills Hamiltonian")]
  let mut parity := historyObj [("available","false"),("reason",historyQuote "original packet has no licensed free NC swap")]
  if parityLicensed then
    let mut ids : Std.HashMap String Nat := {}
    for i in [0:nn] do
      let (a,b,u) := graph.nodes[i]!
      ids := ids.insert (historyKey a b u) i
    let partners := nc.map fun i =>
      let (a,b,u) := graph.nodes[i]!
      ids[historyKey b a (vneg u)]!
    let reps := (Array.range nc.size).filter fun i => nc[i]! < partners[i]!
    let plus : ModelMatrix := reps.map fun i => reps.map fun j => vadd full[nc[i]!]![nc[j]!]! full[nc[i]!]![partners[j]!]!
    let minus : ModelMatrix := reps.map fun i => reps.map fun j => vsub full[nc[i]!]![nc[j]!]! full[nc[i]!]![partners[j]!]!
    let Hp := modelGram g (modelMatrixSub (modelIdentity reps.size d) plus)
    let Hm := modelGram g (modelMatrixSub (modelIdentity reps.size d) minus)
    parity := historyObj [("available","true"),("group",historyQuote "Z/2"),
      ("representative_nodes",toString (reps.map fun i => nc[i]!).toList),
      ("even",modelSpectrumJson g Hp true),("odd",modelSpectrumJson g Hm true),
      ("native_connection_generator","[[[0,0],[1,0]],[[1,0],[0,0]]]"),
      ("native_generator_determinant","-1"),
      ("frame_group",historyQuote "U(2), the orthonormal-frame group of the actual complex doublet"),
      ("hermitian_frame_generators",historyQuote "I, sigma_x, sigma_y, sigma_z; every Hermitian 2x2 observable has a unique real expansion"),
      ("nonabelian_bracket",historyQuote "[sigma_x,sigma_y]=2*i*sigma_z"),
      ("continuous_frame_completion",historyQuote "u(2)=central u(1) plus traceless Pauli directions; frame completion is a model law, native voltage remains Z/2"),
      ("even_transport_spectrum",modelSpectrumJson g plus false),
      ("odd_transport_spectrum",modelSpectrumJson g minus false),
      ("charge_labels",toString [1,(-1:Int)]),
      ("excess",modelExpression "subtract" [modelSelectedRoot "parity.odd" "least_real",modelSelectedRoot "parity.even" "least_real"]),
      ("fine_structure_constant",historyObj [("expression",if velocityZero then historyObj [("kind",historyQuote "undefined"),("reason",historyQuote "zero information velocity")] else
          modelExpression "divide" [modelExpression "multiply" [
            modelExpression "subtract" [modelSelectedRoot "parity.odd" "least_real",modelSelectedRoot "parity.even" "least_real"],
            historyObj [("op",historyQuote "field_element"),("coefficients",historyVec minimumLength)]],speedExpression]),
        ("domain",historyQuote "licensed parity and nonzero information velocity"),
        ("justification",historyQuote "diamagnetic nonnegativity; unitary and common energy/length scale invariance")]),
      ("scale_response",historyQuote "log(rho(even_transport)/rho(odd_transport))/log(beta), when both radii are nonzero")]
  return some (historyObj [("model",historyQuote "quantum metaphysics"),("coefficient_field",historyQuote "Q(beta)"),
    ("units",historyObj [("hbar","1"),("length",historyQuote "the exact exported Perron length normalization")]),
    ("full_source_hamiltonian",modelSpectrumJson g fullHamiltonian true),
    ("vacuum",historyQuote "ker(full_source_hamiltonian), including the constant vector from complete row-mass conservation"),
    ("time_evolution",historyQuote "exp(-i*t*H/hbar); stationary probability norm and energy expectation"),
    ("thermal_state",historyQuote "rho(T)=exp(-H/T)/trace(exp(-H/T)), T>0"),
    ("partition_function",historyQuote "sum_E multiplicity(E)*exp(-E/T), over full_source_hamiltonian roots"),
    ("information_operator",energy),("speed_squared",speed),
    ("information_gap_support",historyQuote (if nc.isEmpty then "no NC sector" else if sourcePure then "strictly positive" else "zero")),
    ("information_speed",speedExpression),
    ("mass_gaps",if velocityZero then historyObj [("kind",historyQuote "undefined"),("reason",historyQuote "zero propagation speed in E=m*cI^2")] else
      historyObj [("information",modelExpression "divide" [screeningMass,modelExpression "square" [speedExpression]]),
        ("law",historyQuote "E=m*cI^2 defines the model's inertial mass normalization")]),
    ("parity",parity),("yang_mills_type_sector",casimirSector),
    ("gravity",historyObj [("laplacian",modelMatrixJson laplace),("coincidence_exposure_density",historyMat sourceDensity),
      ("energy_density_operators",historyQuote "h_i=B_full^* |i><i| B_full; sum_i h_i=H_full and each h_i>=0"),
      ("state_energy_density",historyQuote "<psi,h_i psi>=|(B_full psi)_i|^2; total is the conserved source energy"),
      ("screening_mass",screeningMass),("interaction_strength","1"),
      ("screened_operator",historyQuote "K=laplacian+screening_mass*I"),
      ("field",historyQuote "Phi=K^(-1)*energy_density when screening_mass>0; otherwise mean-zero Poisson equation"),
      ("gravitational_constant",susceptibility),
      ("unit_uniform_source_demonstration",historyObj [
        ("source_density",historyQuote "h_i=1 at every vertex; an explicit external positive test drive"),
        ("field_at_every_vertex",susceptibility),
        ("strictly_positive",toString (sourcePure && !nc.isEmpty)),
        ("exact_equation",historyQuote "(L+mu*I)*(mu^(-1)*1)=1"),
        ("general_theorem",historyQuote "Foundations.Substitutions.Model.geometry_uniform_response")]),
      ("gravitational_definition",historyQuote "uniform static mass-geometry response per unit energy density; G=1/screening_mass follows from L*1=0"),
      ("mass_curvature_constant",historyObj [("value","1"),
        ("law",historyQuote "norm(curvature)<=Poisson mass in the canonical Cauchy kernel normalization"),
        ("foundation",historyQuote "ActualPoissonMass.indicator_curvature_le_mass")]),
      ("cauchy_curvature",historyQuote "sum_{tile endpoints r} weight(label(r))/(x+i*y-r)^2"),
      ("poisson_mass",historyQuote "sum_{tile endpoints r} 1/((x-r)^2+y^2)"),
      ("metric",historyQuote "edge_length=(1+(Phi_source+Phi_target)/2)/edge_weight"),
      ("constitutive_laws",historyQuote "unit source coupling in the canonical Cauchy normalization; scalar screening mass equals the source information gap. These define this coupled model, not a uniqueness theorem for all gravity laws")]),
    ("internal_particle_model",historyObj [("carrier",historyQuote "original NC overlap Hilbert space"),
      ("particles",historyQuote "eigenmodes of the exact exported Hamiltonians"),
      ("charges",historyQuote "characters of the actual licensed source phase group"),
      ("fermionic_extension",historyQuote "exterior Fock space of the source one-particle Hilbert space; occupation numbers 0 or 1; energies are finite sums of source eigenvalues"),
      ("bosonic_extension",historyQuote "symmetric Fock space; nonnegative integer occupation numbers; energies sum occupation*source eigenvalue"),
      ("statistics_law",historyQuote "Fock extensions specify bosonic/fermionic statistics; neither choice is forced by the word substitution alone"),
      ("gauge_extension",historyQuote "native unitary permutation voltages; U(2) frame connection on an actual licensed doublet; Wilson faces require actual pairs of indexed paths"),
      ("standard_model_identification",historyQuote "not established: no derivation of SU(3)xSU(2)xU(1), fermion generations or four-dimensional spacetime")]),
    ("physical_spectrum",modelSpectralProgram images g Lam lo hi (some sourcePure)),
    ("status",historyQuote "exact finite operators and algebraic spectral definitions; unresolved analytic/physical identifications explicitly recorded")])

def modelNeutralReport (args : List String) : IO String := do
  if args.length < 2 then
    throw (IO.userError "--model-neutral IMAGES OUTPUT.jsonl")
  let images := (args[0]!.splitOn "|").map fun word => (word.splitOn ",").map String.toNat!
  historyMain [args[0]!, args[1]!, "0", "0"] true
  let some (g,Lam,lo,hi) := perronData? images | throw (IO.userError "Perron field unavailable")
  let some (Q,n) := ncMatrix? images | throw (IO.userError "incomplete NC graph")
  let cp := charpoly Q
  let some detBoundary := modelDetFromCount g Q | throw (IO.userError "beta power is not invertible")
  let detHamiltonian := fieldMul g detBoundary detBoundary
  let sign := modelBoundedSign g detHamiltonian lo hi
  let verdict := match sign with
    | some 0 => "zero"
    | some 1 => "nonzero_certified"
    | some _ => "invalid_negative_hamiltonian_determinant"
    | none => "unknown_sign"
  let graph := actualOverlaps images g Lam lo hi
  let some indexed := modelIndexedEdges? images g Lam lo hi graph | throw (IO.userError "indexed graph reconstruction failed")
  let requestedFace := args[2]?.bind fun s => if s == "" then none else some s
  let face := (modelFaceOutput? g Lam lo hi graph indexed requestedFace).getD "{\"available\":false}"
  let horizon := (args[3]?.bind String.toNat?).getD 4
  let escape := (modelEscape? g Lam lo hi graph indexed Q horizon).getD "{\"available\":false}"
  let information := (modelInformation? g Lam lo hi graph Q).getD "{\"available\":false}"
  let physical := (modelPhysical? images g Lam lo hi graph indexed Q).getD "{\"status\":\"exact_model_construction_failed\"}"
  let refinement := match modelRefinementWeights? images g Lam with
    | none => "{\"available\":false}"
    | some rows => historyObj [("available","true"),
        ("weights","[" ++ ",".intercalate (rows.toList.map historyMat) ++ "]"),
        ("row_sums_verified","true")]
  let parity := match modelParity? g graph Q indexed with
    | none => "{\"available\":false}"
    | some (orbits,dp,dm) => historyObj [("available","true"),("orbits",toString orbits),
        ("det_plus",historyVec dp),("det_minus",historyVec dm),
        ("plus_sign",historyQuote (modelSignText (modelBoundedSign g dp lo hi))),
        ("minus_sign",historyQuote (modelSignText (modelBoundedSign g dm lo hi)))]
  return (historyObj [("model_schema","4"),("source",historyQuote args[0]!), ("model",historyQuote "quantum metaphysics"),("nc_states",toString n),
    ("charpoly",historyVec cp),("det_boundary",historyVec detBoundary),
    ("det_hamiltonian",historyVec detHamiltonian),
    ("determinant_verdict",historyQuote verdict),("bounded_history_export", "true"),
    ("parity",parity),("face",face),("escape",escape),("refinement",refinement),
    ("information_coordinate",information),("physical_model",physical),
    ("status",historyQuote "machine_exact_arithmetic_not_kernel_certificate")])

def modelNeutralMain (args : List String) : IO Unit := do
  IO.println (← modelNeutralReport args)


def modelReadRat? (s : String) : Option Rat := do
  match s.splitOn "/" with
  | [a,b] =>
    let a ← a.trimAscii.toString.toInt?
    let b ← b.trimAscii.toString.toInt?
    if b == 0 then none else some ((a:Rat)/(b:Rat))
  | [_] => decimal? s
  | _ => none

def modelReadCoordinate? (s : String) (d : Nat) : Option Poly := do
  let pieces := s.splitOn ","
  if pieces.length > d then none else do
    let mut result := vzero d
    for (text,i) in pieces.zipIdx do
      let value ← modelReadRat? text
      result := result.set! i value
    return result

/-- Exact random access in a legal two-sided substitution tiling. The
window can be arbitrarily far from the origin; irrelevant ancestors are
skipped without expanding their words. -/
def modelRenderReport (args : List String) : IO String := do
  if args.length < 3 then throw (IO.userError "--render-at IMAGES X WIDTH; coordinates are Q(beta) coefficient vectors")
  let images ← gameSpecImages args[0]!
  let some (g,Lam,lo,hi) := perronData? images | throw (IO.userError "exact positive Perron field unavailable")
  let d := g.size-1
  let some x := modelReadCoordinate? args[1]! d | throw (IO.userError "invalid Q(beta) window coordinate")
  let some width := modelReadCoordinate? args[2]! d | throw (IO.userError "invalid Q(beta) window width")
  if fieldSign g width lo hi ≤ 0 then throw (IO.userError "window width must be strictly positive")
  let some (leftLetter,rightLetter,period) := modelRenderSeed? images | throw (IO.userError "no legal two-sided seed")
  let right := vadd x width
  let mut powers := #[modelConst d 1]
  let mut depth := 0
  while fieldSign g (vadd x (fieldMul g powers[depth]! Lam[leftLetter]!)) lo hi < 0 ||
      fieldSign g (vsub (fieldMul g powers[depth]! Lam[rightLetter]!) right) lo hi < 0 do
    for _ in [0:period] do powers := powers.push (mulBeta g powers.back!)
    depth := depth+period
  let offsets := images.toArray.map fun word => historyPositions word.toArray Lam
  let mut pending : List (Nat × Nat × Poly) :=
    [(leftLetter,depth,vneg (fieldMul g powers[depth]! Lam[leftLetter]!)),(rightLetter,depth,vzero d)]
  let mut tiles : Array String := #[]
  let mut visited := 0
  while !pending.isEmpty do
    let (label,level,origin) := pending.head!
    pending := pending.tail!
    visited := visited+1
    let endpoint := vadd origin (fieldMul g powers[level]! Lam[label]!)
    if fieldSign g (vsub endpoint x) lo hi > 0 && fieldSign g (vsub right origin) lo hi > 0 then
      if level == 0 then
        tiles := tiles.push (historyObj [("label",toString label),("left",historyVec origin),("right",historyVec endpoint)])
      else
        let children := (images[label]!.zipIdx).map fun (child,j) =>
          (child,level-1,vadd origin (fieldMul g powers[level-1]! offsets[label]![j]!))
        pending := children++pending
  return (historyObj [("coefficient_field",historyQuote "Q(beta)"),
    ("field_polynomial",historyVec g),("real_embedding_interval",historyVec #[lo,hi]),
    ("window_left",historyVec x),("window_right",historyVec right),
    ("seed",toString [leftLetter,rightLetter,period]),("ancestor_depth",toString depth),
    ("visited_ancestors",toString visited),("tiles","[" ++ ",".intercalate tiles.toList ++ "]"),
    ("method",historyQuote "exact hierarchical descent; actual source words, no rounded coordinates")])

def modelRenderMain (args : List String) : IO Unit := do
  IO.println (← modelRenderReport args)


/-- Exact finite Fourier operator at any Q(beta) frequency. Exponentials
are symbolic complex numbers; their exponents remain exact field elements. -/
def modelFourierReport (args : List String) : IO String := do
  if args.length < 3 then throw (IO.userError "--spectrum-at IMAGES K DEPTH")
  let images ← gameSpecImages args[0]!
  let some (g,Lam,lo,hi) := perronData? images | throw (IO.userError "exact positive Perron field unavailable")
  let d := g.size-1
  let some frequency := modelReadCoordinate? args[1]! d | throw (IO.userError "invalid Q(beta) frequency")
  let some depth := args[2]!.toNat? | throw (IO.userError "invalid depth")
  let offsets := images.toArray.map fun word => historyPositions word.toArray Lam
  let mut scaledFrequency := frequency
  let mut betaPower := modelConst d 1
  let mut levels : Array String := #[]
  for _ in [0:depth] do
    let matrix := (List.range images.length).map fun a =>
      "[" ++ ",".intercalate ((List.range images.length).map fun b =>
        let terms := images[b]!.zipIdx |>.filterMap fun (letter,j) =>
          if letter == a then some (fieldMul g scaledFrequency offsets[b]![j]!) else none
        "[" ++ ",".intercalate (terms.map historyVec) ++ "]") ++ "]"
    levels := levels.push ("[" ++ ",".intercalate matrix ++ "]")
    scaledFrequency := mulBeta g scaledFrequency
    betaPower := mulBeta g betaPower
  let mut normalizations : Mat := #[]
  for length in Lam do
    let some inverse := fieldInv? g (fieldMul g betaPower length) | throw (IO.userError "zero Fourier normalization")
    normalizations := normalizations.push inverse
  return (historyObj [("coefficient_field",historyQuote "Q(beta)"),("field_polynomial",historyVec g),
    ("real_embedding_interval",historyVec #[lo,hi]),("frequency",historyVec frequency),("depth",toString depth),
    ("fourier_factors","[" ++ ",".intercalate levels.toList ++ "]"),
    ("entry_semantics",historyQuote "each list is a sum of exp(-2*pi*i*field_element)"),
    ("composition",historyQuote "ordered matrix product of fourier_factors"),
    ("normalization_by_seed",historyMat normalizations),
    ("atomic_amplitudes",historyQuote "depth->infinity limit of each normalized seed column"),
    ("status",historyQuote "exact finite operator; no floating-point phase sampling")])

def modelFourierMain (args : List String) : IO Unit := do
  IO.println (← modelFourierReport args)

def modelRunHook (source historyPath : String) : IO String := do
  try
    let report ← modelNeutralReport [source,historyPath]
    let preview ← modelRenderReport [source,"1000000000000","4"]
    let negativePreview ← modelRenderReport [source,"-1000000000000","4"]
    let fourier ← modelFourierReport [source,"1","3"]
    return historyObj [("model_schema","4"),("source",historyQuote source),
      ("physical_model",report),("distant_patch",preview),("negative_distant_patch",negativePreview),("fourier_query",fourier)]
  catch error =>
    let images := (source.splitOn "|").map fun word => (word.splitOn ",").map String.toNat!
    let sourceData := match perronData? images with
      | none => "null"
      | some (g,Lam,lo,hi) => modelSpectralProgram images g Lam lo hi none
    return historyObj [("model_schema","4"),("source",historyQuote source),
      ("status",historyQuote "finite_model_not_constructed"),("reason",historyQuote (toString error)),
      ("physical_spectrum_program",sourceData)]

/-- Read one active leaf of an actual substitution tree. The address is in the
full L-ary tree; missing children are rejected, not assigned zero length. -/
def blindTreeLeaf (imgs : Array (Array Nat)) (g : Poly) (Lam : Mat)
    (root address depth L : Nat) : Except String (Nat × Poly) := do
  unless root < imgs.size && address < L^depth do throw "invalid source-tree address"
  let mut letter := root
  let mut position := vzero (g.size-1)
  for t in [0:depth] do
    let j := address / L^(depth-1-t) % L
    unless j < imgs[letter]!.size do throw "return witness uses an inactive source occurrence"
    let offset := (List.range j).foldl (fun v k => vadd v Lam[imgs[letter]![k]!]!) (vzero (g.size-1))
    position := vadd (mulBeta g position) offset
    letter := imgs[letter]![j]!
  return (letter,position)

/-- Arithmetic-domain compilation, NOT a source/factor-support census.
Every monic integer Pisot polynomial of degree d with beta<=L lies in this
coefficient box. No positivity-of-traces or necklace condition is imposed on
the minimal polynomial: it need not itself be a matrix characteristic polynomial. -/
-- Claude, 2026-11-13: the same coefficient box and the same final tests as before (constant
-- term nonzero, P(1) < 0, P(L) >= 0, `pisotExact`), but walked depth-first from the LEADING
-- coefficients down, with one exact necessary condition at each level. Materializing the box
-- (1.8e8 tuples at degree 6, L = 2) exhausted memory, and walking all of it to the leaves was
-- too slow. Condition: a Pisot polynomial with 1 < beta <= L has power sums
-- p_k = beta^k + (d-1 conjugates of modulus < 1), so 3-d <= p_k <= L^k + max(d-2,0), and by Newton
-- p_k = -(a_1 p_(k-1) + ... + a_(k-1) p_1) - k a_k depends only on the k leading coefficients
-- a_i = c_(d-i). Nothing passing the old tests is removed; the result is sorted into the old
-- order (lexicographic, constant term first).
partial def blindFieldPolynomialsGo (d L : Nat) (bounds : Array Nat) (k : Nat) (a p : Array Int)
    (acc : Array (Array Int)) : Array (Array Int) := Id.run do
  -- a = #[a_1..a_(k-1)], p = #[p_1..p_(k-1)]; choose a_k = c_(d-k)
  if k == d+1 then
    let poly : Array Int := ((Array.range d).map fun j => a[d-1-j]!).push 1
    let at1 := poly.foldl (· + ·) 0
    let atL := poly.foldr (fun c s => c + (L : Int)*s) 0
    if poly[0]! != 0 && at1 < 0 && atL ≥ 0 && pisotExact poly then return acc.push poly else return acc
  let bound := bounds[d-k]!
  let mut partialSum : Int := 0
  for i in [1:k] do partialSum := partialSum + a[i-1]! * p[k-i-1]!
  let mut out := acc
  for i in [0:2*bound+1] do
    let x := (i : Int)-(bound : Int)
    let pk := -partialSum - (k : Int)*x
    if (3 : Int)-(d : Int) ≤ pk && pk ≤ ((L^k : Nat) : Int) + ((d-2 : Nat) : Int) then
      out := blindFieldPolynomialsGo d L bounds (k+1) (a.push x) (p.push pk) out
  return out

def blindFieldPolynomials (d L : Nat) : Array (Array Int) :=
  let bounds := (Array.range d).map fun j =>
    let k := d-j
    PisotSpec.BlindTrapConstructor.binomial (d-1) k +
      L*PisotSpec.BlindTrapConstructor.binomial (d-1) (k-1)
  let lexLess (u v : Array Int) : Bool := Id.run do
    for i in [0:u.size] do
      if u[i]! < v[i]! then return true
      if u[i]! > v[i]! then return false
    return false
  (blindFieldPolynomialsGo d L bounds 1 #[] #[] #[]).qsort lexLess

/-- If |v_j|<=C and v!=0 in an integral Pisot power basis, the algebraic norm
gives |v(beta)| >= (d*C)^(-(d-1)). With S>2*(d*C)^d, replacing beta^j by
floor(S*beta^j)/S preserves the sign of EVERY vector in the box. Equality is
still coefficientwise. Bisection certifies all floors; no floating-point
approximation is used, and comparison bounds cover even nonoverlapping children.
The norm argument is documented, not yet a kernel theorem here. -/
def blindFieldArithmetic (p : Array Int) (L A B : Nat) :
    PisotSpec.BlindFieldTrapConstructor.Arithmetic := Id.run do
  let d := p.size-1
  let pq := p.map fun (x : Int) => (x : Rat)
  let C := PisotSpec.BlindFieldTrapConstructor.comparisonBound p L A B
  let S := 4*(d*C)^d+1
  let mut lo : Rat := 1
  let mut hi : Rat := (L : Rat)
  if d == 1 then
    lo := -(p[0]! : Rat)
    hi := lo
  let mut weights := #[]
  while weights.size != d do
    weights := #[(S : Int)]
    for j in [1:d] do
      let a := ((S : Rat)*lo^j).floor
      let b := ((S : Rat)*hi^j).floor
      if a == b then weights := weights.push a else break
    if weights.size != d then
      let mid := (lo+hi)/2
      if peval pq mid < 0 then lo := mid else hi := mid
  let sturm := sturmSeq pq
  let realCount := sturmInf sturm false - sturmInf sturm true
  return {
    polynomial := p
    complexPairs := (d-realCount)/2
    lengthCap := A
    offsetCap := B
    comparisonCap := C
    signScale := S
    signWeights := weights
    rootInterval := #[ratS lo,ratS hi] }

def blindFieldMain (args : List String) (finite : Bool := false) (countOnly : Bool := false)
    (bySlots : Bool := false) (massBudget : Bool := false) (histories : Bool := false) : IO Unit := do
  let get (i fallback : Nat) := (args[i]?.bind String.toNat?).getD fallback
  let n := get 0 3
  let L := get 1 2
  let q := get 2 3
  let depth := get 3 0
  let A := get 4 4
  let B := get 5 16
  let some stem := args[6]? | throw (IO.userError
    "usage: --blind-field-trap N L Q RETURN_DEPTH LENGTH_CAP OFFSET_CAP STEM [TIMEOUT] [LIMIT] [PROFILE=all] [PRIOR] [DEGREE=all] [SELF=any]")
  unless n ≥ 2 && L ≥ 2 && A > 0 && B > 0 do throw (IO.userError "invalid arithmetic/source budget")
  let profileArg := args[9]?.getD "all"
  let profiles := if profileArg == "all" then
      (PisotSpec.BlindTrapConstructor.arityProfiles L n 1).filter (! ·.all (· == 1))
    else #[((profileArg.splitOn ",").map String.toNat!).toArray]
  let requested := get 11 0
  unless requested ≤ n do throw (IO.userError "field degree exceeds alphabet size")
  let degrees := if requested == 0 then (Array.range n).map (·+1) else #[requested]
  -- Resume: BLIND_SKIP_DONE names an earlier output of this run; every field/profile it
  -- marks complete (mass_budget_ or history_profile_complete) is skipped.
  let mut skipDone : Std.HashSet String := {}
  if let some path ← IO.getEnv "BLIND_SKIP_DONE" then
    for line in (← IO.FS.readFile path).splitOn "\n" do
      if let .ok j := Lean.Json.parse line then
        if let .ok ev := j.getObjValAs? String "event" then
          if ev.endsWith "_profile_complete" then
            if let (.ok fld, .ok prf) := (j.getObjValAs? (Array Int) "field", j.getObjValAs? (Array Nat) "profile") then
              skipDone := skipDone.insert s!"{fld}|{prf}"
  -- Sharding: BLIND_SHARD="i/N" processes only the field/profile units with ordinal ≡ i (mod N)
  let (shardI, shardN) ← match (← IO.getEnv "BLIND_SHARD") with
    | some spec => match spec.splitOn "/" with
      | [i, k] => pure (i.toNat!, max 1 k.toNat!)
      | _ => throw (IO.userError "BLIND_SHARD must be i/N")
    | none => pure (0, 1)
  let mut unit := 0
  let out ← IO.getStdout
  for d in degrees do
    let fields := blindFieldPolynomials d L
    out.putStrLn (Lean.Json.mkObj [("event",Lean.toJson "complete_arithmetic_domain"),
      ("degree",Lean.toJson d),("imageBound",Lean.toJson L),
      ("polynomials",Lean.toJson fields),
      ("sourceOrFactorSupportInput",Lean.toJson false)]).compress
    out.flush
    for index in [0:fields.size] do
      let p := fields[index]!
      let pq := p.map fun (x : Int) => (x : Rat)
      let arithmetic := blindFieldArithmetic p L A B
      for profile in profiles do
        unless profile.size == n && profile.all (fun k => 1 ≤ k && k ≤ L) do
          throw (IO.userError "invalid arity profile")
        let smallest := profile.foldl min L
        let largest := profile.foldl max 0
        -- Positive eigenlengths and primitivity force min arity < beta < max
        -- for nonuniform sources, beta=arity for uniform ones.
        if smallest == largest then
          if d != 1 || p[0]! != -(smallest : Int) then continue
        else if !(peval pq (smallest : Rat) < 0 && peval pq (largest : Rat) > 0) then continue
        let ord := unit
        unit := unit + 1
        if ord % shardN != shardI then continue
        if skipDone.contains s!"{p}|{profile}" then continue
        let suffix := s!"-field-{d}-{index}-arity-" ++ "_".intercalate (profile.toList.map toString)
        let c : PisotSpec.BlindTrapConstructor.Config := {
          alphabet := n, imageBound := L, stateBudget := q, returnDepth := depth,
          timeoutMs := get 7 30000, modelLimit := get 8 10000,
          outputStem := stem ++ suffix, arityProfile := profile,
          priorCandidates := args[10]?.getD "", fieldDegree := d,
          complexPairs := arithmetic.complexPairs, selfOccurrences := args[12]?.bind String.toNat?,
          lengthNormalization := args[13]?.getD "first_tile",
          geometryMode := args[14]?.getD "palette" }
        if histories then PisotSpec.BlindHistoryFamilies.run c arithmetic
        else if massBudget then PisotSpec.BlindFiniteCounting.runMassBudget c arithmetic
        else if countOnly then PisotSpec.BlindFiniteCounting.runCount c arithmetic bySlots
        else if finite then PisotSpec.BlindFiniteTrapConstructor.runFinite c arithmetic
        else PisotSpec.BlindFieldTrapConstructor.run c arithmetic

/-- Independent exact-interval regression of the bounded integer sign compiler.
Exhaustively checks a small coefficient cube plus the corners of the full box,
for EVERY field generated through the requested degree. Not a kernel proof
or an exhaustive test of the full (usually huge) comparison box. -/
def blindFieldAuditMain (args : List String) : IO Unit := do
  let get (i fallback : Nat) := (args[i]?.bind String.toNat?).getD fallback
  let n := get 0 4
  let L := get 1 2
  let A := get 2 4
  let B := get 3 16
  let radius := get 4 3
  let out ← IO.getStdout
  let mut checked := 0
  let mut fieldCount := 0
  for d in [1:n+1] do
    for p in blindFieldPolynomials d L do
      let f := blindFieldArithmetic p L A B
      let pq := p.map fun (x : Int) => (x : Rat)
      let mut vectors : Array (Array Int) := #[#[]]
      for _ in [0:d] do
        vectors := vectors.flatMap fun v => (Array.range (2*radius+1)).map fun (i : Nat) =>
          v.push ((i : Int)-(radius : Int))
      let mut corners : Array (Array Int) := #[#[]]
      for _ in [0:d] do
        corners := corners.flatMap fun v => #[(v.push (f.comparisonCap : Int)),v.push (-(f.comparisonCap : Int))]
      vectors := vectors ++ corners
      for v in vectors do
        let integerValue := (Array.zip f.signWeights v).foldl (fun s (x,y) => s+x*y) (0 : Int)
        let actual := fieldSign pq (v.map fun (x : Int) => (x : Rat)) 1 (L : Rat)
        unless integerValue.sign == actual do
          throw (IO.userError s!"sign compiler mismatch: {repr p}, {repr v}")
        checked := checked+1
      fieldCount := fieldCount+1
      out.putStrLn (Lean.Json.mkObj [("event",Lean.toJson "sign_compiler_audit"),
        ("arithmetic",Lean.toJson f),("vectorsChecked",Lean.toJson vectors.size),
        ("passed",Lean.toJson true)]).compress
      out.flush
  out.putStrLn (Lean.Json.mkObj [("event",Lean.toJson "audit_finished"),
    ("fields",Lean.toJson fieldCount),("vectorsChecked",Lean.toJson checked)]).compress

/-- Reconstruct and check a blind solver candidate with the machine's exact
Q(beta) arithmetic. Factors are computed ONLY after the source is generated,
to check the Pisot domain and the concrete graph, never as constructor input. -/
partial def checkBlindCandidate (input : Lean.Json) (rayScale : Option (Array Rat) := none) :
    Except String Lean.Json := do
  let imgs ← input.getObjValAs? (Array (Array Nat)) "images"
  let cfg ← input.getObjVal? "config"
  let q ← cfg.getObjValAs? Nat "stateBudget"
  let depth ← cfg.getObjValAs? Nat "returnDepth"
  let L ← cfg.getObjValAs? Nat "imageBound"
  let witness ← input.getObjVal? "discreteWitness"
  unless imgs.size ≥ 2 && imgs.all (fun w => !w.isEmpty && w.size ≤ L && w.all (· < imgs.size)) do
    throw "invalid source words"
  unless primitive (incMat imgs.size (imgs.toList.map Array.toList)) do throw "source is not primitive"
  let some (g,originalLam,lo,hi) := perronData? (imgs.toList.map Array.toList)
    | throw "exact positive Perron data unavailable"
  let normalization := (cfg.getObjValAs? String "lengthNormalization").toOption.getD "first_tile"
  let Lam ← if normalization == "canonical_anchor" then do
      let D : Nat := originalLam.foldl (fun (s : Nat) v => v.foldl (fun (s : Nat) x => Nat.lcm s x.den) s) 1
      let integral := originalLam.map fun v => v.map fun x => (x*(D : Rat)).num
      let some normalized := PisotSpec.BlindAnchorNormalization.best (g.map (·.num)) integral
        | throw "canonical anchor normalization failed"
      pure (normalized.lengths.map fun v => v.map fun (x : Int) => (x : Rat))
    else if normalization == "first_tile" then pure originalLam
    else if normalization == "principal_module" || normalization == "ray_demand" then do
      -- The constructor's lengths are SOME representative of the exact length ray inside the
      -- coefficient box. The checker does not trust which one: it recomputes the exact ray from
      -- the source words and accepts iff some box representative passes every exact test and
      -- both coordinate budgets. Depth 0 only (seam seeds scale with the ray).
      unless depth == 0 do throw "principal_module checking is implemented for depth 0 only"
      let fmulQ (x y : Array Rat) : Array Rat := Id.run do
        let mut acc : Array Rat := vzero (g.size-1)
        let mut cur := y
        for i in [0:x.size] do
          acc := vadd acc (cur.map (· * x[i]!))
          cur := mulBeta g cur
        return acc
      match rayScale with
      | some gamma => pure (originalLam.map fun v => fmulQ gamma v)
      | none =>
        let arithmetic ← input.getObjVal? "arithmetic"
        let A ← arithmetic.getObjValAs? Nat "lengthCap"
        let some i0 := (List.range originalLam.size).find? fun i =>
            originalLam[i]![0]! > 0 && (List.range originalLam[i]!.size).all fun k => k == 0 || originalLam[i]![k]! == 0
          | throw "exact lengths have no rational tile to scale from"
        let c := originalLam[i0]![0]!
        let mut ws : Array (Array Rat) := #[#[]]
        for _ in [0:g.size-1] do
          ws := ws.flatMap fun v => (Array.range (2*A+1)).map fun (i : Nat) => v.push ((((i : Int)-(A : Int)) : Int) : Rat)
        let mut lastError := "no representative of the exact length ray fits the coefficient box"
        for w in ws do
          if fieldSign g w lo hi > 0 then
            let gamma := w.map (· / c)
            let scaled := originalLam.map fun v => fmulQ gamma v
            if scaled.all (fun v => v.all fun x => x.den == 1 && x.num.natAbs ≤ A) then
              match checkBlindCandidate input (some gamma) with
              | .ok j => return j
              | .error e => lastError := e
        throw lastError
    else throw "unknown length normalization"
  let p ← witness.getObjValAs? Nat "plus_0"
  let m ← witness.getObjValAs? Nat "minus_0"
  unless p < imgs.size && m < imgs.size do throw "seed label outside source"
  unless g.back! == 1 && g.all (·.den == 1) && g[0]! != 0 && peval g 1 < 0 do
    throw "Perron factor not in the monic Pisot-test domain"
  if !pisotExact (g.map (·.num)) then
    return Lean.Json.mkObj [("status",Lean.toJson "outside_Pisot_domain"),("candidate",input)]
  let d := g.size-1
  if let .ok arithmetic := input.getObjVal? "arithmetic" then
    if let .ok p := arithmetic.getObjValAs? (Array Int) "polynomial" then
      unless p.map (fun (x : Int) => (x : Rat)) == g do
        throw "constructor field differs from exact source Perron field"
  if let .ok requested := cfg.getObjValAs? Nat "fieldDegree" then
    if requested > 0 then
      unless requested == d do throw "synthesized number-field degree disagrees with exact Perron factor"
      let pairs := (cfg.getObjValAs? Nat "complexPairs").toOption.getD 0
      let sturm := sturmSeq g
      let realRoots := sturmInf sturm false - sturmInf sturm true
      unless realRoots+2*pairs == d do throw "synthesized real/complex root signature disagrees with exact factor"
  for a in [0:imgs.size] do
    unless fieldSign g Lam[a]! lo hi > 0 do throw "normalized tile length is not positive"
    let total := imgs[a]!.foldl (fun v b => vadd v Lam[b]!) (vzero d)
    unless total == mulBeta g Lam[a]! do throw "source length equation failed"
  let mut delta := vzero d
  let mut globalReturn := vzero d
  if depth == 0 then
    let side := (witness.getObjValAs? Nat "seamSide").toOption.getD 0
    if side == 1 then delta := vsub Lam[p]! Lam[m]!
    else unless side == 0 do throw "invalid seam side"
  else
    let root ← witness.getObjValAs? Nat "rootLetter"
    let ra ← witness.getObjValAs? Nat "returnA"
    let rb ← witness.getObjValAs? Nat "returnB"
    let ip ← witness.getObjValAs? Nat "plusOccurrence"
    let im ← witness.getObjValAs? Nat "minusOccurrence"
    let (a,xa) ← blindTreeLeaf imgs g Lam root ra depth L
    let (b,xb) ← blindTreeLeaf imgs g Lam root rb depth L
    let (pp,xp) ← blindTreeLeaf imgs g Lam root ip depth L
    let (mm,xm) ← blindTreeLeaf imgs g Lam root im depth L
    unless a == b && ra != rb && pp == p && mm == m do throw "four-occurrence return witness failed"
    globalReturn := vsub xb xa
    if vIsZero globalReturn then throw "zero global return"
    delta := vsub (vadd xm globalReturn) xp
  unless fieldSign g (vsub Lam[p]! delta) lo hi > 0 &&
      fieldSign g (vadd Lam[m]! delta) lo hi > 0 do throw "seed does not overlap"
  let canon (a b : Nat) (v : Poly) : Nat × Nat × Poly :=
    if a > b || (a == b && (v.find? (· != 0)).getD 0 < 0) then (b,a,vneg v) else (a,b,v)
  let key (a b : Nat) (v : Poly) := s!"{a},{b}:" ++ ",".intercalate (v.toList.map ratS)
  let (sp,sm,sd) := canon p m delta
  let mut nodes : Array (Nat × Nat × Poly) := #[(sp,sm,sd)]
  let mut seen : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert (key sp sm sd) 0
  let mut edges : Array Lean.Json := #[]
  let offsets := imgs.map fun w => Id.run do
    let mut v := vzero d
    let mut result := #[]
    for a in w do
      result := result.push v
      v := vadd v Lam[a]!
    return result
  let mut head := 0
  while head < nodes.size do
    let (a,b,v) := nodes[head]!
    if a == b && vIsZero v then throw "coincidence reached from alleged trap seed"
    let inflated := mulBeta g v
    for j in [0:imgs[a]!.size] do
      for k in [0:imgs[b]!.size] do
        let aa := imgs[a]![j]!
        let bb := imgs[b]![k]!
        let vv := vsub (vadd inflated offsets[b]![k]!) offsets[a]![j]!
        if fieldSign g (vsub Lam[aa]! vv) lo hi > 0 && fieldSign g (vadd Lam[bb]! vv) lo hi > 0 then
          let (aa,bb,vv) := canon aa bb vv
          let nodeKey := key aa bb vv
          let target ← match seen[nodeKey]? with
            | some t => pure t
            | none => do
              if nodes.size ≥ q then throw "exact graph exceeds the solver's state budget"
              let t := nodes.size
              seen := seen.insert nodeKey t
              nodes := nodes.push (aa,bb,vv)
              pure t
          edges := edges.push (Lean.Json.mkObj [("source",Lean.toJson head),("target",Lean.toJson target),
            ("plusIndex",Lean.toJson j),("minusIndex",Lean.toJson k)])
    head := head+1
  let nodeData := nodes.map fun (a,b,v) => Lean.Json.mkObj [
    ("plus",Lean.toJson a),("minus",Lean.toJson b),("offset",Lean.toJson (v.map ratS))]
  let integralScale : Nat := Lam.foldl (fun (s : Nat) v => v.foldl (fun (s : Nat) x => Nat.lcm s x.den) s) 1
  let integralLengthCap := Lam.foldl (fun cap v => v.foldl
    (fun cap x => max cap (x*(integralScale : Rat)).num.natAbs) cap) 0
  let integralOffsetCap := nodes.foldl (fun cap (_,_,v) => v.foldl
    (fun cap x => max cap (x*(integralScale : Rat)).num.natAbs) cap) 0
  if let .ok arithmetic := input.getObjVal? "arithmetic" then
    if let .ok A := arithmetic.getObjValAs? Nat "lengthCap" then
      let B ← arithmetic.getObjValAs? Nat "offsetCap"
      let D := integralScale
      let bounded (cap : Nat) (v : Poly) := v.all fun x =>
        let scaled := x*(D : Rat)
        scaled.den == 1 && scaled.num.natAbs ≤ cap
      unless D ≤ A && Lam.all (bounded A) && nodes.all (fun (_,_,v) => bounded B v) do
        throw "exact reconstructed lengths/closure exceed integer-coordinate budgets"
  if let .ok claimed := witness.getObjValAs? Nat "nodeCount" then
    unless claimed == nodes.size do throw "symbolic BFS count differs from exact Q(beta) closure"
  let seedMirrored := sp != p || sm != m || sd != delta
  return Lean.Json.mkObj [
    ("status",Lean.toJson (if depth == 0 then "validated_seam_NC" else "validated_return_NC")),
    ("candidate",input),("fieldPolynomial",Lean.toJson (g.map ratS)),
    ("perronInterval",Lean.toJson #[ratS lo,ratS hi]),("lengths",Lean.toJson (Lam.map (·.map ratS))),
    ("globalReturn",if depth == 0 then .null else Lean.toJson (globalReturn.map ratS)),
    ("seedCanonicalizedBySheetSwap",Lean.toJson seedMirrored),
    ("canonicalSeedGlobalReturn",if depth == 0 then .null else
      Lean.toJson ((if seedMirrored then vneg globalReturn else globalReturn).map ratS)),
    ("seedDisplacement",Lean.toJson (delta.map ratS)),("nodes",Lean.toJson nodeData),("edges",Lean.toJson edges),
    ("minimalIntegralScale",Lean.toJson integralScale),
    ("integralLengthCap",Lean.toJson integralLengthCap),("integralOffsetCap",Lean.toJson integralOffsetCap),
    ("completeIndexedClosure",Lean.toJson true),
    ("actualReturnChecked",Lean.toJson (decide (depth > 0)))]

def blindCheckMain (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: --blind-trap-check CANDIDATES.jsonl")
  let out ← IO.getStdout
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    let input ← match Lean.Json.parse line with | .ok j => pure j | .error e => throw (IO.userError e)
    if (input.getObjValAs? String "event").toOption != some "candidate" then continue
    let result := match checkBlindCandidate input with
      | .ok r => r
      | .error e => Lean.Json.mkObj [("status",Lean.toJson "rejected_or_unresolved"),
        ("reason",Lean.toJson e),("candidate",input)]
    out.putStrLn result.compress
    out.flush

/-- Post-generation coverage diagnostic. Its reference rows are never supplied
to the blind constructor. Test every seam uniformly and report the smallest
exact mirror closure, rather than assuming directed graphs halve in size. -/
def blindBudgetMain (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: --blind-budget-audit REFERENCE.rows [CAP]")
  let cap := (args[1]?.bind String.toNat?).getD 10000
  let out ← IO.getStdout
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let row := (line.splitOn "\t").head!.trimAscii.toString
    if row == "" || row.startsWith "#" then continue
    let imgs := ((row.splitOn "|").map fun w => ((w.splitOn ",").map String.toNat!).toArray).toArray
    let L := imgs.foldl (fun l w => max l w.size) 0
    let mut minimum : Option Nat := none
    let mut results : Array Lean.Json := #[]
    for a in [0:imgs.size] do
      for b in [a+1:imgs.size] do
        for side in [0:2] do
          let candidate := Lean.Json.mkObj [
            ("event",Lean.toJson "reference_budget_probe"),("images",Lean.toJson imgs),
            ("config",Lean.Json.mkObj [("stateBudget",Lean.toJson cap),
              ("returnDepth",Lean.toJson (0 : Nat)),("imageBound",Lean.toJson L)]),
            ("discreteWitness",Lean.Json.mkObj [("plus_0",Lean.toJson a),
              ("minus_0",Lean.toJson b),("seamSide",Lean.toJson side)])]
          let result := match checkBlindCandidate candidate with
            | .error e => Lean.Json.mkObj [("seed",Lean.toJson #[a,b,side]),("status",Lean.toJson e)]
            | .ok checked => Id.run do
              let status := (checked.getObjValAs? String "status").toOption.getD "unknown"
              if status != "validated_seam_NC" then
                return Lean.Json.mkObj [("seed",Lean.toJson #[a,b,side]),("status",Lean.toJson status)]
              let size := ((checked.getObjValAs? (Array Lean.Json) "nodes").toOption.getD #[]).size
              return Lean.Json.mkObj [("seed",Lean.toJson #[a,b,side]),("status",Lean.toJson status),
                ("mirrorStates",Lean.toJson size)]
          if let .ok size := result.getObjValAs? Nat "mirrorStates" then
            minimum := some (min size (minimum.getD size))
          results := results.push result
    out.putStrLn (Lean.Json.mkObj [("event",Lean.toJson "reference_budget_audit"),
      ("row",Lean.toJson row),("minimumMirrorStates",Lean.toJson minimum),
      ("seeds",Lean.toJson results)]).compress
    out.flush

/-- POST-generation budget diagnosis over a whole reference list. Normalizes
letters by arity and exact eigenlength, exactly as the blind geometry grammar
does. This function is never called by the constructor or symbolic counter. -/
def blindEnvelopeMain (args : List String) : IO Unit := do
  let some path := args.head? | throw (IO.userError "usage: --blind-envelope-audit REFERENCE.rows [CAP]")
  let cap := (args[1]?.bind String.toNat?).getD 5000
  let normalization := args[2]?.getD "first_tile"
  let out ← IO.getStdout
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let row := (line.splitOn "\t").head!.trimAscii.toString
    if row == "" || row.startsWith "#" then continue
    let original := ((row.splitOn "|").map fun w => ((w.splitOn ",").map String.toNat!).toArray).toArray
    let some (g,Lam,lo,hi) := perronData? (original.toList.map Array.toList)
      | throw (IO.userError "reference has no exact Perron data")
    let order := (Array.range original.size).qsort fun a b =>
      if original[a]!.size != original[b]!.size then original[a]!.size < original[b]!.size
      else let sign := fieldSign g (vsub Lam[a]! Lam[b]!) lo hi
           sign < 0 || (sign == 0 && a < b)
    let mut rename := Array.replicate original.size 0
    for i in [0:order.size] do rename := rename.set! order[i]! i
    let imgs := PisotSpec.BlindOutcomeLedger.renameSource rename original
    let L := imgs.foldl (fun l w => max l w.size) 0
    let mut results : Array Lean.Json := #[]
    let mut minimumB : Option Nat := none
    let mut minimumQ : Option Nat := none
    let mut lengthCap : Option Nat := none
    for a in [0:imgs.size] do
      for b in [a+1:imgs.size] do
        for side in [0:2] do
          let candidate := Lean.Json.mkObj [("images",Lean.toJson imgs),
            ("config",Lean.Json.mkObj [("stateBudget",Lean.toJson cap),
              ("returnDepth",Lean.toJson (0 : Nat)),("imageBound",Lean.toJson L),
              ("lengthNormalization",Lean.toJson normalization)]),
            ("discreteWitness",Lean.Json.mkObj [("plus_0",Lean.toJson a),
              ("minus_0",Lean.toJson b),("seamSide",Lean.toJson side)])]
          match checkBlindCandidate candidate with
          | .error _ => pure ()
          | .ok checked =>
              if (checked.getObjValAs? String "status").toOption != some "validated_seam_NC" then continue
              let A := (checked.getObjValAs? Nat "integralLengthCap").toOption.getD 0
              let B := (checked.getObjValAs? Nat "integralOffsetCap").toOption.getD 0
              let Q := ((checked.getObjValAs? (Array Lean.Json) "nodes").toOption.getD #[]).size
              lengthCap := some A
              minimumB := some (min B (minimumB.getD B))
              minimumQ := some (min Q (minimumQ.getD Q))
              results := results.push (Lean.Json.mkObj [("seed",Lean.toJson #[a,b,side]),
                ("A",Lean.toJson A),("B",Lean.toJson B),("states",Lean.toJson Q)])
    out.putStrLn (Lean.Json.mkObj [("event",Lean.toJson "post_generation_envelope_audit"),
      ("canonicalSource",Lean.toJson (PisotSpec.BlindOutcomeLedger.canonicalSource original)),
      ("originalRow",Lean.toJson row),("normalizedImages",Lean.toJson imgs),
      ("lengthCap",Lean.toJson lengthCap),("minimumOffsetCap",Lean.toJson minimumB),
      ("minimumStates",Lean.toJson minimumQ),("successfulSeeds",Lean.toJson results),
      ("stateBudget",Lean.toJson cap)]).compress
    out.flush

end Foundations.Substitutions.Dynamics.SpectralMachine

set_option maxRecDepth 8192 in
def main (args : List String) : IO Unit :=
  if args.head? == some "--blind-envelope-audit" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindEnvelopeMain (args.drop 1)
  else if args.head? == some "--blind-history-families" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindFieldMain (args.drop 1) true false false false true
  else if args.head? == some "--blind-mass-budget" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindFieldMain (args.drop 1) true false false true
  else if args.head? == some "--blind-finite-count-slots" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindFieldMain (args.drop 1) true true true
  else if args.head? == some "--blind-finite-count" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindFieldMain (args.drop 1) true true
  else if args.head? == some "--blind-finite-trap" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindFieldMain (args.drop 1) true
  else if args.head? == some "--blind-field-audit" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindFieldAuditMain (args.drop 1)
  else if args.head? == some "--blind-field-trap" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindFieldMain (args.drop 1)
  else if args.head? == some "--blind-budget-audit" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindBudgetMain (args.drop 1)
  else if args.head? == some "--blind-trap-check" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blindCheckMain (args.drop 1)
  else if args.head? == some "--blind-trap" then
    PisotSpec.BlindTrapConstructor.runBatch (args.drop 1)
  else if args.head? == some "--spectrum-at" then
    Foundations.Substitutions.Dynamics.SpectralMachine.modelFourierMain (args.drop 1)
  else if args.head? == some "--render-at" then
    Foundations.Substitutions.Dynamics.SpectralMachine.modelRenderMain (args.drop 1)
  else if args.head? == some "--model-neutral" then
    Foundations.Substitutions.Dynamics.SpectralMachine.modelNeutralMain (args.drop 1)
  else if args.head? == some "--memory-matrix" then
    Foundations.Substitutions.Dynamics.SpectralMachine.memoryMatrixMain (args.drop 1)
  else if args.head? == some "--order-game" then
    Foundations.Substitutions.Dynamics.SpectralMachine.orderGameMain (args.drop 1)
  else if args.head? == some "--ncgraph" then
    Foundations.Substitutions.Dynamics.SpectralMachine.ncgraphMain (args.drop 1)
  else if args.head? == some "--ncfact" then
    Foundations.Substitutions.Dynamics.SpectralMachine.ncfactMain (args.drop 1)
  else if args.head? == some "--ncrho" then
    Foundations.Substitutions.Dynamics.SpectralMachine.ncrhoMain (args.drop 1)
  else if args.head? == some "--game" then
    Foundations.Substitutions.Dynamics.SpectralMachine.gameMain (args.drop 1)
  else if args.head? == some "--history" then
    Foundations.Substitutions.Dynamics.SpectralMachine.historyMain (args.drop 1)
  else if args.head? == some "--self-test" then
    Foundations.Substitutions.Dynamics.SpectralMachine.selfTest
  else if args.head? == some "--check" then
    Foundations.Substitutions.Dynamics.SpectralMachine.audit (args.drop 1)
  else if args.head? == some "--round" then
    Foundations.Substitutions.Dynamics.SpectralMachine.prepareRound (args.drop 1)
  else if args.head? == some "--return" then
    Foundations.Substitutions.Dynamics.SpectralMachine.inspectReturn args[1]!
  else if args.head? == some "--actual" then
    Foundations.Substitutions.Dynamics.SpectralMachine.inspectActual args[1]!
  else if args.head? == some "--complete" then
    Foundations.Substitutions.Dynamics.SpectralMachine.completeAll (args.drop 1)
  else if args.head? == some "--args" then
    Foundations.Substitutions.Dynamics.SpectralMachine.inspectArgs (args.drop 1)
  else if args.head? == some "--flat" then
    Foundations.Substitutions.Dynamics.SpectralMachine.inspectFlat (args.drop 1)
  else if args.head? == some "--sectors" then
    Foundations.Substitutions.Dynamics.SpectralMachine.inspectSectors (args.drop 1)
  else if args.head? == some "--flat-file" then
    Foundations.Substitutions.Dynamics.SpectralMachine.inspectFlatFile (args.drop 1)
  else if args.head? == some "--sweep" then
    Foundations.Substitutions.Dynamics.SpectralMachine.sweepAll (args.drop 1)
  else if args.head? == some "--gen" then
    Foundations.Substitutions.Dynamics.SpectralMachine.genList (args.drop 1)
  else if args.head? == some "--run-list" then
    Foundations.Substitutions.Dynamics.SpectralMachine.runList (args.drop 1)
      (some Foundations.Substitutions.Dynamics.SpectralMachine.modelRunHook)
  else if args.head? == some "--profile-list" then
    Foundations.Substitutions.Dynamics.SpectralMachine.profileList (args.drop 1)
  else if args.head? == some "--features" then
    Foundations.Substitutions.Dynamics.SpectralMachine.featuresMain (args.drop 1)
  else if args.head? == some "--gen-irred" then
    Foundations.Substitutions.Dynamics.SpectralMachine.genIrred (args.drop 1)
  else if args.head? == some "--gen-reducible" then
    Foundations.Substitutions.Dynamics.SpectralMachine.genReducible (args.drop 1)
  else if args.head? == some "--disc" then
    Foundations.Substitutions.Dynamics.SpectralMachine.discMain (args.drop 1)
  else if args.head? == some "--lang-check" then
    Foundations.Substitutions.Dynamics.SpectralMachine.langCheckMain (args.drop 1)
  else if args.head? == some "--depth-test" then
    Foundations.Substitutions.Dynamics.SpectralMachine.depthTestMain (args.drop 1)
  else if args.head? == some "--predict-nc" then
    Foundations.Substitutions.Dynamics.SpectralMachine.predictNcMain (args.drop 1)
  else if args.head? == some "--trap" then
    Foundations.Substitutions.Dynamics.SpectralMachine.trapMain (args.drop 1)
  else if args.head? == some "--kscan" then
    Foundations.Substitutions.Dynamics.SpectralMachine.kscanMain (args.drop 1)
  else if args.head? == some "--ksource" then
    Foundations.Substitutions.Dynamics.SpectralMachine.ksourceMain (args.drop 1)
  else if args.head? == some "--qroots" then
    Foundations.Substitutions.Dynamics.SpectralMachine.qrootsMain (args.drop 1)
  else if args.head? == some "--coredump" then
    Foundations.Substitutions.Dynamics.SpectralMachine.coredumpMain (args.drop 1)
  else if args.head? == some "--collision" then
    Foundations.Substitutions.Dynamics.SpectralMachine.collisionMain (args.drop 1)
  else if args.head? == some "--zeropairs" then
    Foundations.Substitutions.Dynamics.SpectralMachine.zeroPairsMain (args.drop 1)
  else if args.head? == some "--vdepth" then
    Foundations.Substitutions.Dynamics.SpectralMachine.vdepthMain (args.drop 1)
  else if args.head? == some "--formal" then
    Foundations.Substitutions.Dynamics.SpectralMachine.formalMain (args.drop 1)
  else if args.head? == some "--vbox" then
    Foundations.Substitutions.Dynamics.SpectralMachine.vboxMain (args.drop 1)
  else if args.head? == some "--realgap" then
    Foundations.Substitutions.Dynamics.SpectralMachine.realgapMain (args.drop 1)
  else if args.head? == some "--tradius" then
    Foundations.Substitutions.Dynamics.SpectralMachine.tradiusMain (args.drop 1)
  else if args.head? == some "--trapshape" then
    Foundations.Substitutions.Dynamics.SpectralMachine.trapshapeMain (args.drop 1)
  else if args.head? == some "--leftchain" then
    Foundations.Substitutions.Dynamics.SpectralMachine.leftchainMain (args.drop 1)
  else if args.head? == some "--svals" then
    Foundations.Substitutions.Dynamics.SpectralMachine.svalsMain (args.drop 1)
  else if args.head? == some "--lifttrap" then
    Foundations.Substitutions.Dynamics.SpectralMachine.lifttrapMain (args.drop 1)
  else if args.head? == some "--design" then
    Foundations.Substitutions.Dynamics.SpectralMachine.designMain (args.drop 1)
  else if args.head? == some "--templates" then
    Foundations.Substitutions.Dynamics.SpectralMachine.templatesMain (args.drop 1)
  else if args.head? == some "--capacity-graphs" then
    Implementation.Substitutions.SymbolicTrapCapacity.runBatch (args.drop 1)
  else if args.head? == some "--blind-supports" then
    PisotSpec.BlindDescriptionSupports.runBatch (args.drop 1)
  else if args.head? == some "--blind-ledger" then
    PisotSpec.BlindOutcomeLedger.runBatch (args.drop 1)
  else if args.head? == some "--blind-descent" then
    PisotSpec.BlindNormalizedDescent.runBatch (args.drop 1)
  else if args.head? == some "--phase-reset-spine" then
    PisotSpec.PhaseResetCounting.runBatch (args.drop 1)
  else if args.head? == some "--capacity-sources" then
    Foundations.Substitutions.Dynamics.SpectralMachine.capacitySourcesMain (args.drop 1)
  else if args.head? == some "--ledger" then
    Foundations.Substitutions.Dynamics.SpectralMachine.ledgerMain (args.drop 1)
  else if args.head? == some "--roots" then
    Foundations.Substitutions.Dynamics.SpectralMachine.rootsMain (args.drop 1)
  else if args.head? == some "--build" then
    Foundations.Substitutions.Dynamics.SpectralMachine.buildMain (args.drop 1)
  else if args.head? == some "--slots" then
    Foundations.Substitutions.Dynamics.SpectralMachine.slotsMain (args.drop 1)
  else if args.head? == some "--pisotpolys" then
    Foundations.Substitutions.Dynamics.SpectralMachine.pisotPolysMain (args.drop 1)
  else if args.head? == some "--polymats" then
    Foundations.Substitutions.Dynamics.SpectralMachine.polyMatsMain (args.drop 1)
  else if args.head? == some "--polybuild" then
    Foundations.Substitutions.Dynamics.SpectralMachine.polyBuildMain (args.drop 1)
  else if args.head? == some "--polync" then
    Foundations.Substitutions.Dynamics.SpectralMachine.polyNCMain (args.drop 1)
  else if args.head? == some "--pisotpolys2" then
    Foundations.Substitutions.Dynamics.SpectralMachine.pisotPolys2Main (args.drop 1)
  else if args.head? == some "--matkeys" then
    Foundations.Substitutions.Dynamics.SpectralMachine.mmergeMain true (args.drop 1)
  else if args.head? == some "--mmerge" then
    Foundations.Substitutions.Dynamics.SpectralMachine.mmergeMain false (args.drop 1)
  else if args.head? == some "--callers" then
    Foundations.Substitutions.Dynamics.SpectralMachine.callersMain (args.drop 1)
  else if args.head? == some "--wordcovers" then
    Foundations.Substitutions.Dynamics.SpectralMachine.wordcoversMain (args.drop 1)
  else if args.head? == some "--covers" then
    Foundations.Substitutions.Dynamics.SpectralMachine.coversMain (args.drop 1)
  else if args.head? == some "--twins" then
    Foundations.Substitutions.Dynamics.SpectralMachine.twinsMain (args.drop 1)
  else if args.head? == some "--describe" then
    Foundations.Substitutions.Dynamics.SpectralMachine.describeMain (args.drop 1)
  else if args.head? == some "--liftfibre" then
    Foundations.Substitutions.Dynamics.SpectralMachine.liftFibreMain (args.drop 1)
  else if args.head? == some "--actualcore" then
    Foundations.Substitutions.Dynamics.SpectralMachine.actualCoreMain (args.drop 1)
  else if args.head? == some "--polysweep" then
    Foundations.Substitutions.Dynamics.SpectralMachine.polySweepMain (args.drop 1)
  else if args.head? == some "--redpolys2" then
    Foundations.Substitutions.Dynamics.SpectralMachine.redPolys2Main (args.drop 1)
  else if args.head? == some "--canon" then
    Foundations.Substitutions.Dynamics.SpectralMachine.canonMain (args.drop 1)
  else if args.head? == some "--cl2list" then
    Foundations.Substitutions.Dynamics.SpectralMachine.cl2ListMain (args.drop 1)
  else if args.head? == some "--cl2" then
    Foundations.Substitutions.Dynamics.SpectralMachine.cl2Main (args.drop 1)
  else if args.head? == some "--redpolys" then
    Foundations.Substitutions.Dynamics.SpectralMachine.redPolysMain (args.drop 1)
  else if args.head? == some "--sig" then
    Foundations.Substitutions.Dynamics.SpectralMachine.sigMain (args.drop 1)
  else if args.head? == some "--cylinder" then
    Foundations.Substitutions.Dynamics.SpectralMachine.cylinderMain (args.drop 1)
  else if args.head? == some "--dtrack" then
    Foundations.Substitutions.Dynamics.SpectralMachine.dtrackMain (args.drop 1)
  else if args.head? == some "--fakeseed" then
    Foundations.Substitutions.Dynamics.SpectralMachine.fakeseedMain (args.drop 1)
  else if args.head? == some "--anagram" then
    Foundations.Substitutions.Dynamics.SpectralMachine.anagramMain (args.drop 1)
  else if args.head? == some "--register" then
    Foundations.Substitutions.Dynamics.SpectralMachine.registerMain (args.drop 1)
  else if args.head? == some "--cutfree" then
    Foundations.Substitutions.Dynamics.SpectralMachine.cutfreeMain (args.drop 1)
  else if args.head? == some "--potiff" then
    Foundations.Substitutions.Dynamics.SpectralMachine.potiffMain (args.drop 1)
  else if args.head? == some "--pcover" then
    Foundations.Substitutions.Dynamics.SpectralMachine.pcoverMain (args.drop 1)
  else if args.head? == some "--syms" then
    Foundations.Substitutions.Dynamics.SpectralMachine.symsMain (args.drop 1)
  else if args.head? == some "--modp" then
    Foundations.Substitutions.Dynamics.SpectralMachine.modpMain (args.drop 1)
  else if args.head? == some "--polymats" then
    Foundations.Substitutions.Dynamics.SpectralMachine.polymatsMain (args.drop 1)
  else if args.head? == some "--trapsource" then
    Foundations.Substitutions.Dynamics.SpectralMachine.trapsourceMain (args.drop 1)
  else if args.head? == some "--gcount" then
    Foundations.Substitutions.Dynamics.SpectralMachine.gcountMain (args.drop 1)
  else if args.head? == some "--action" then
    Foundations.Substitutions.Dynamics.SpectralMachine.actionMain (args.drop 1)
  else if args.head? == some "--qcharge" then
    Foundations.Substitutions.Dynamics.SpectralMachine.qchargeMain (args.drop 1)
  else if args.head? == some "--pcharge" then
    Foundations.Substitutions.Dynamics.SpectralMachine.pchargeMain (args.drop 1)
  else if args.head? == some "--shadow" then
    Foundations.Substitutions.Dynamics.SpectralMachine.shadowMain (args.drop 1)
  else if args.head? == some "--etas" then
    Foundations.Substitutions.Dynamics.SpectralMachine.etasMain (args.drop 1)
  else if args.head? == some "--trapgeo" then
    Foundations.Substitutions.Dynamics.SpectralMachine.trapgeoMain (args.drop 1)
  else if args.head? == some "--colour" then
    Foundations.Substitutions.Dynamics.SpectralMachine.colourMain (args.drop 1)
  else if args.head? == some "--broken" then
    Foundations.Substitutions.Dynamics.SpectralMachine.brokenMain (args.drop 1)
  else if args.head? == some "--fibre" then
    Foundations.Substitutions.Dynamics.SpectralMachine.fibreMain (args.drop 1)
  else if args.head? == some "--sheetcolour" then
    Foundations.Substitutions.Dynamics.SpectralMachine.sheetColourMain (args.drop 1)
  else if args.head? == some "--virtualsheets" then
    Foundations.Substitutions.Dynamics.SpectralMachine.virtualSheetsMain (args.drop 1)
  else if args.head? == some "--tags" then
    Foundations.Substitutions.Dynamics.SpectralMachine.tagsMain (args.drop 1)
  else if args.head? == some "--block" then
    Foundations.Substitutions.Dynamics.SpectralMachine.blockMain (args.drop 1)
  else if args.head? == some "--pullback" then
    Foundations.Substitutions.Dynamics.SpectralMachine.pullbackMain (args.drop 1)
  else if args.head? == some "--h1" then
    Foundations.Substitutions.Dynamics.SpectralMachine.h1Main (args.drop 1)
  else if args.head? == some "--fixed" then
    Foundations.Substitutions.Dynamics.SpectralMachine.fixedMain (args.drop 1)
  else if args.head? == some "--stages" then
    Foundations.Substitutions.Dynamics.SpectralMachine.stagesMain (args.drop 1)
  else if args.head? == some "--trapchar" then
    Foundations.Substitutions.Dynamics.SpectralMachine.trapcharMain (args.drop 1)
  else if args.head? == some "--trapell" then
    Foundations.Substitutions.Dynamics.SpectralMachine.trapellMain (args.drop 1)
  else if args.head? == some "--phaselock" then
    Foundations.Substitutions.Dynamics.SpectralMachine.phaseMain (args.drop 1)
  else if args.head? == some "--afterlock" then
    Foundations.Substitutions.Dynamics.SpectralMachine.afterMain (args.drop 1)
  else if args.head? == some "--classdump" then
    Foundations.Substitutions.Dynamics.SpectralMachine.dumpMain (args.drop 1)
  else if args.head? == some "--wbox" then
    Foundations.Substitutions.Dynamics.SpectralMachine.wboxMain (args.drop 1)
  else if args.head? == some "--reson" then
    Foundations.Substitutions.Dynamics.SpectralMachine.resonMain (args.drop 1)
  else if args.head? == some "--reorder" then
    Foundations.Substitutions.Dynamics.SpectralMachine.reorderMain (args.drop 1)
  else if args.head? == some "--ovprof" then
    Foundations.Substitutions.Dynamics.SpectralMachine.ovprofMain (args.drop 1)
  else if args.head? == some "--count" then
    Foundations.Substitutions.Dynamics.SpectralMachine.countMain (args.drop 1)
  else if args.head? == some "--sheets" then
    Foundations.Substitutions.Dynamics.SpectralMachine.sheetsMain (args.drop 1)
  else if args.head? == some "--lift" then
    Foundations.Substitutions.Dynamics.SpectralMachine.liftMain (args.drop 1)
  else if args.head? == some "--gap" then
    Foundations.Substitutions.Dynamics.SpectralMachine.inspectGap (args.drop 1)
  else if args.head? == some "--gap-batch" then
    Foundations.Substitutions.Dynamics.SpectralMachine.gapBatch (args.drop 1)
  else if args.head? == some "--gap-greedy" then
    Foundations.Substitutions.Dynamics.SpectralMachine.inspectGreedyGap (args.drop 1)
  else if args.head? == some "--gap-context" then
    Foundations.Substitutions.Dynamics.SpectralMachine.inspectContextGap (args.drop 1)
  else if args.head? == some "--one" then do
    let imgs := (args[1]!.splitOn "|").map fun w => (w.splitOn ",").map String.toNat!
    (← IO.getStdout).putStrLn
      (Foundations.Substitutions.Dynamics.SpectralMachine.analyzeRefined imgs)
  else Foundations.Substitutions.Dynamics.SpectralMachine.run args
