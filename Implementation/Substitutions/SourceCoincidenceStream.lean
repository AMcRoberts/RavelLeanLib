import Implementation.Substitutions.SourceNeighborExamples
import Implementation.Substitutions.SourcePresentation
import Implementation.Substitutions.SourceNeighborStored
import Implementation.Substitutions.SourceNeighborRecurrence
import Foundations.Substitutions.Dynamics.BalancedPairEnumeration

/-! # Raw coincidence stream for a Parry row

Runs the project's own `BalancedEnumeration.children` (substitute both words, `reducePair`) over
the row's derived substitution and prints every event as it happens: each request (first visit or
skip), each component with its kind (`coin` = a `([a],[a])` child, positions, parent letter and
offset, or `face`), online exact elimination of the content and transition rows (a pivot, or the
dependency relation as witness), the project's rank (`exists a child of smaller rank`) as it
resolves, and a per-seed level replay (births, alive mass, multiplicity).  Nothing is summarised
before printing.  The same row's neighbor graph is built by the project's `nbfsFast` and both
graphs' Perron growth rates are printed for comparison.  Caching rule: nothing computed in one run is reused by another unless that run sets `RAVEL_CACHE=1`
(stored certificates are read as ground truth only then; batch scripts skip finished rows only then).
Untrusted exploration output only. -/
namespace Implementation.Substitutions
open Foundations.Substitutions Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.BalancedEnumeration
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
open Foundations.WordSubstitution Foundations Foundations.FiniteAdelicCarrier.Executable

/-- Print one line and flush immediately: events are emitted at stream time. -/
def say (s : String) : IO Unit := do
  IO.println s!"[{← IO.monoMsNow}] {s}"
  (← IO.getStdout).flush

/-! ## online exact row elimination -/

abbrev SVec := Std.HashMap Nat ℚ

def svecMinKey (v : SVec) : Option Nat := v.fold (fun acc k _ => match acc with
  | none => some k | some m => some (min m k)) none

def svecAxpy (a : ℚ) (x : SVec) (y : SVec) : SVec :=
  x.fold (fun acc k c =>
    let n := acc.getD k 0 - a * c
    if n = 0 then acc.erase k else acc.insert k n) y

structure Elim where
  name : String
  piv : Array (Nat × SVec × SVec) := #[]

def Elim.add (E : Elim) (rid : Nat) (row : SVec) : Elim × String := Id.run do
  let mut v := row
  let mut combo : SVec := ({} : SVec).insert rid 1
  let mut fuel := E.piv.size + 2
  while fuel > 0 do
    fuel := fuel - 1
    match svecMinKey v with
    | none => break
    | some c =>
      match E.piv.find? (·.1 == c) with
      | none => break
      | some (_, pv, pc) =>
        let f := v.getD c 0 / pv.getD c 1
        v := svecAxpy f pv v
        combo := svecAxpy f pc combo
  match svecMinKey v with
  | some c => ({ E with piv := E.piv.push (c, v, combo) }, s!"E {E.name} {rid} pivot col={c} rank={E.piv.size+1}")
  | none =>
    let den := combo.fold (fun a _ x => Nat.lcm a x.den) 1
    let rel := (combo.toList.map fun (k, x) => (k, x * den)).toArray.qsort (fun a b => a.1 < b.1)
    (E, s!"E {E.name} {rid} dependent rank={E.piv.size} rel={rel.toList.map fun (k, x) => s!"{k}:{x}"}")

/-! ## stream over any substitution -/

def parikhVec {N : ℕ} (w : List (Fin N)) : SVec :=
  w.foldl (fun acc a => acc.insert a.val (acc.getD a.val 0 + 1)) {}

/-- Linear-time `reducePair`: the same earliest-cut decomposition into irreducible balanced pairs,
tracking the running Parikh difference with a counter of nonzero coordinates instead of comparing
whole Parikh vectors (and re-appending to the accumulators) at every letter. -/
def reducePairFast {N : ℕ} (U V : List (Fin N)) : List (List (Fin N) × List (Fin N)) := Id.run do
  let mut diff : Array Int := Array.replicate N 0
  let mut nonzero : Nat := 0
  let mut curU : List (Fin N) := []
  let mut curV : List (Fin N) := []
  let mut acc : List (List (Fin N) × List (Fin N)) := []
  let mut us := U
  let mut vs := V
  let mut go := true
  while go do
    match us, vs with
    | a :: us', b :: vs' =>
      -- diff += e_a - e_b
      let da := diff[a.val]!
      diff := diff.set! a.val (da + 1)
      if da == 0 then nonzero := nonzero + 1
      else if da == -1 then nonzero := nonzero - 1
      let db := diff[b.val]!
      diff := diff.set! b.val (db - 1)
      if db == 0 then nonzero := nonzero + 1
      else if db == 1 then nonzero := nonzero - 1
      curU := a :: curU
      curV := b :: curV
      if nonzero == 0 then
        acc := (curU.reverse, curV.reverse) :: acc
        curU := []; curV := []
      us := us'; vs := vs'
    | _, _ => go := false
  return acc.reverse

def childrenFast {N : ℕ} (σ : Substitution (Fin N)) (p : List (Fin N) × List (Fin N)) :
    List (List (Fin N) × List (Fin N)) :=
  reducePairFast (substituteWord σ p.1) (substituteWord σ p.2)

/-- Evaluate the substitution once per letter (the generic schema recomputes each block on every call). -/
@[noinline] def mkTab {N : ℕ} (σ : Substitution (Fin N)) : Array (List (Fin N)) :=
  (List.finRange N).toArray.map σ

@[noinline] def lookupTab {N : ℕ} (t : Array (List (Fin N))) (a : Fin N) : List (Fin N) :=
  t.getD a.val []

structure SubTab (N : ℕ) where
  f : Substitution (Fin N)

/-- A structure result (not a function type) so the compiler cannot eta-expand the definition and
rebuild the table on every application. -/
def tabulateSubS {N : ℕ} (σ : Substitution (Fin N)) : SubTab N :=
  let t := mkTab σ
  ⟨fun a => lookupTab t a⟩

def keyOf {N : ℕ} (s : List (Fin N) × List (Fin N)) : List Nat × List Nat :=
  (s.1.map (·.val), s.2.map (·.val))

def showW {N : ℕ} (w : List (Fin N)) : String := String.intercalate "," (w.map fun a => toString a.val)

/-! ## exact spectral data over ℚ (no floating point) -/
open Foundations.RootIsolation

/-- Characteristic polynomial of a nonnegative integer graph matrix by exact Faddeev–LeVerrier. -/
def graphCharPoly (rows : Array (List Nat)) : PolyQ := Id.run do
  let n := rows.size
  let mat : Array (Array ℚ) := (Array.range n).map fun i =>
    (Array.range n).map fun j => (((rows[i]!).count j : Nat) : ℚ)
  let mul (a b : Array (Array ℚ)) : Array (Array ℚ) :=
    (Array.range n).map fun i => (Array.range n).map fun j =>
      (Array.range n).foldl (fun s k => s + (a[i]!)[k]! * (b[k]!)[j]!) 0
  let mut c : Array ℚ := Array.replicate (n + 1) 0
  c := c.set! n 1
  let mut Mk : Array (Array ℚ) := (Array.range n).map fun _ => Array.replicate n 0
  for k0 in List.range n do
    let k := k0 + 1
    let AM := mul mat Mk
    Mk := (Array.range n).map fun i => (Array.range n).map fun j =>
      (AM[i]!)[j]! + (if i = j then (c.getD (n - k + 1) 0) else 0)
    let AMk := mul mat Mk
    let tr := (Array.range n).foldl (fun s i => s + (AMk[i]!)[i]!) 0
    c := c.set! (n - k) (-tr / (k : ℚ))
  return ⟨c.toList⟩

/-! ## fast exact characteristic polynomial: Hessenberg modulo primes, then CRT

`graphCharPoly` (Faddeev–LeVerrier over ℚ) is quartic with rational blow-up.  This version computes
the characteristic polynomial modulo enough 30-bit primes (Hessenberg reduction, `O(n^3)` word
operations each) and recombines by the Chinese remainder theorem.  The coefficient bound
`|c_k| ≤ C(n,k) r^k ≤ 2^n r^n` (`r` the maximal row sum) makes the result deterministic: enough
primes are used that the product exceeds twice the bound. -/

def isPrimeSmall (m : Nat) : Bool := Id.run do
  if m < 2 then return false
  let mut d := 2
  while d * d ≤ m do
    if m % d == 0 then return false
    d := d + 1
  return true

def primesBelow (start count : Nat) : List Nat := Id.run do
  let mut out : List Nat := []
  let mut m := start
  while out.length < count && m > 2 do
    if isPrimeSmall m then out := out ++ [m]
    m := m - 1
  return out

def powMod (b e m : Nat) : Nat := Id.run do
  let mut r := 1
  let mut x := b % m
  let mut k := e
  while k > 0 do
    if k % 2 == 1 then r := r * x % m
    x := x * x % m
    k := k / 2
  return r

/-- Characteristic polynomial (low→high, monic) of an integer matrix modulo the prime `p`. -/
def charpolyMod (rows : Array (List Nat)) (p : Nat) : Array Nat := Id.run do
  let n := rows.size
  let mut H : Array (Array Nat) := (Array.range n).map fun i =>
    (Array.range n).map fun j => ((rows[i]!).count j) % p
  -- Hessenberg reduction by similarity
  for j in List.range (n - 2) do
    let mut piv := n
    for i in List.range n do
      if i ≥ j + 1 && piv == n && (H[i]!)[j]! != 0 then piv := i
    if piv != n then
      if piv != j + 1 then
        -- swap rows and columns piv, j+1
        let r1 := H[piv]!
        let r2 := H[j + 1]!
        H := H.set! piv r2 |>.set! (j + 1) r1
        H := H.map fun row =>
          let a := row[piv]!
          let b := row[j + 1]!
          row.set! piv b |>.set! (j + 1) a
      let inv := powMod ((H[j + 1]!)[j]!) (p - 2) p
      for i in List.range n do
        if i ≥ j + 2 then
          let f := (H[i]!)[j]! * inv % p
          if f != 0 then
            -- row_i -= f * row_{j+1}
            let rj := H[j + 1]!
            H := H.set! i ((H[i]!).mapIdx fun c x => (x + (p - f) * rj[c]!) % p)
            -- col_{j+1} += f * col_i
            H := H.map fun row => row.set! (j + 1) ((row[j + 1]! + f * row[i]!) % p)
  -- charpoly of an upper Hessenberg matrix: p_0 = 1, p_k = (x - h_kk) p_{k-1} - Σ ...
  let mut polys : Array (Array Nat) := #[#[1]]
  for k in List.range n do
    -- p_{k+1}(x) = (x - h_kk) p_k(x) - Σ_{i<k} h_{i,k} (Π_{j=i+1..k} h_{j,j-1}) p_i(x)
    let pk := polys[k]!
    let mut next : Array Nat := Array.replicate (k + 2) 0
    for d in List.range (k + 1) do
      next := next.set! (d + 1) ((next[d + 1]! + pk[d]!) % p)
      next := next.set! d ((next[d]! + (p - (H[k]!)[k]!) * pk[d]!) % p)
    let mut prod := 1
    for t in List.range k do
      let i := k - 1 - t
      prod := prod * ((H[i + 1]!)[i]!) % p
      let coef := ((H[i]!)[k]!) * prod % p
      if coef != 0 then
        let pi := polys[i]!
        for d in List.range pi.size do
          next := next.set! d ((next[d]! + (p - coef) * pi[d]!) % p)
    polys := polys.push next
  return polys[n]!

/-- Exact integer characteristic polynomial by CRT over enough primes. -/
def graphCharPolyFast (rows : Array (List Nat)) : PolyQ := Id.run do
  let n := rows.size
  if n == 0 then return ⟨[1]⟩
  let r := rows.foldl (fun m row => max m row.length) 1
  let bound : Nat := 2 ^ n * r ^ n
  let primes := primesBelow (2 ^ 30) (((Nat.log2 (2 * bound + 1)) + 1) / 29 + 2)
  let mut modulus : Nat := 1
  let mut acc : Array Int := Array.replicate (n + 1) 0
  for p in primes do
    let cp := charpolyMod rows p
    if modulus == 1 then
      acc := cp.map fun (x : Nat) => (x : Int)
      modulus := p
    else
      -- combine acc (mod modulus) with cp (mod p)
      let invM := powMod (modulus % p) (p - 2) p
      acc := (Array.range (n + 1)).map fun d =>
        let a := acc[d]!
        let am := (((a % (p : Int)) + p) % p).toNat
        let t := ((cp[d]! + p - am) % p) * invM % p
        a + (modulus : Int) * (t : Int)
      modulus := modulus * p
  -- symmetric lift
  let half : Int := (modulus / 2 : Nat)
  let lifted := acc.map fun a =>
    let m : Int := (modulus : Int)
    let x := ((a % m) + m) % m
    if x > half then x - m else x
  return ⟨lifted.toList.map fun a => (a : ℚ)⟩

/-- Exact isolating interval `(lo, hi]` of the largest real root of `p`: Sturm bisection that stops
when the interval holds exactly one distinct root (no width tolerance); `hi0` is any upper bound. -/
def largestRootBracket (p : PolyQ) (hi0 : ℚ) : Option (ℚ × ℚ) := Id.run do
  let chain := sturmChain p
  let var := fun (x : ℚ) => signChanges (chain.map fun q => q.eval x)
  if var (-1) - var hi0 = 0 then return none
  let mut lo : ℚ := -1
  let mut hi : ℚ := hi0
  for _ in List.range 100000 do
    if var lo - var hi ≤ 1 then break
    let mid := (lo + hi) / 2
    if var mid - var hi ≥ 1 then lo := mid else hi := mid
  return some (lo, hi)

def polyGcd (a b : PolyQ) : PolyQ := Id.run do
  let mut x := a.normalize
  let mut y := b.normalize
  for _ in List.range 400 do
    if y.isZero then break
    let r := x.remainder y
    x := y; y := r.normalize
  return x

def showQ (q : ℚ) : String := s!"{q.num}/{q.den}"
def showPoly (p : PolyQ) : String := s!"{p.normalize.coeffs.map showQ}"

/-- Print the exact Perron data of a graph: integer charpoly and a rational root bracket. -/
def exactPerron (label : String) (rows : Array (List Nat)) : IO (Option (PolyQ × ℚ × ℚ)) := do
  let p := graphCharPoly rows
  let rowSum := (rows.foldl (fun m r => max m r.length) 0 : Nat)
  say s!"CHARPOLY {label} n={rows.size} coeffs(low->high)={showPoly p}"
  match largestRootBracket p ((rowSum : ℚ) + 1) with
  | none => say s!"PERRON {label} none"; return none
  | some (lo, hi) =>
    say s!"PERRON {label} root in ({showQ lo}, {showQ hi}]"
    return some (p, lo, hi)
/-- Strongly connected components (iterative Tarjan); each as a list of vertices. -/
def sccs (rows : Array (List Nat)) : Array (Array Nat) := Id.run do
  let n := rows.size
  let mut index : Array Nat := Array.replicate n n   -- n = unvisited
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut comps : Array (Array Nat) := #[]
  let mut counter := 0
  for root in List.range n do
    if index[root]! == n then
      let mut call : Array (Nat × List Nat) := #[(root, rows[root]!)]
      index := index.set! root counter; low := low.set! root counter; counter := counter + 1
      stack := stack.push root; onStack := onStack.set! root true
      while !call.isEmpty do
        let (v, rest) := call.back!
        match rest with
        | w :: tl =>
          call := call.pop.push (v, tl)
          if index[w]! == n then
            index := index.set! w counter; low := low.set! w counter; counter := counter + 1
            stack := stack.push w; onStack := onStack.set! w true
            call := call.push (w, rows[w]!)
          else if onStack[w]! then
            low := low.set! v (min low[v]! index[w]!)
        | [] =>
          call := call.pop
          if low[v]! == index[v]! then
            let mut comp : Array Nat := #[]
            let mut go := true
            while go do
              let w := stack.back!
              stack := stack.pop
              onStack := onStack.set! w false
              comp := comp.push w
              if w == v then go := false
            comps := comps.push comp
          if !call.isEmpty then
            let (u, _) := call.back!
            low := low.set! u (min low[u]! low[v]!)
  return comps

/-- Vertices reachable from `starts`. -/
def reachableFrom (rows : Array (List Nat)) (starts : List Nat) : Array Bool := Id.run do
  let mut seen := Array.replicate rows.size false
  let mut stack := starts
  for s in starts do seen := seen.set! s true
  let mut fuel := rows.size * 4 + 8
  while fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => break
    | v :: rest =>
      stack := rest
      for w in rows[v]! do
        if !seen[w]! then
          seen := seen.set! w true
          stack := w :: stack
  return seen

/-- Coarsest equitable partition by colour refinement, and its quotient matrix as rows of class
ids (with multiplicity).  The Perron root of a strongly connected nonnegative integer matrix equals
that of any equitable quotient, and the quotient is often far smaller. -/
def equitable (sub : Array (List Nat)) : Array Nat × Array (List Nat) := Id.run do
  let n := sub.size
  let mut colors : Array Nat := Array.replicate n 0
  let mut classes := 1
  for _ in List.range (n + 1) do
    let sigs : Array (List Nat) := (Array.range n).map fun i =>
      colors[i]! :: (((sub[i]!).map fun j => colors[j]!).toArray.qsort (· < ·)).toList
    let mut ids : Std.HashMap (List Nat) Nat := {}
    let mut next : Array Nat := Array.replicate n 0
    for i in List.range n do
      match ids[sigs[i]!]? with
      | some c => next := next.set! i c
      | none =>
        ids := ids.insert sigs[i]! ids.size
        next := next.set! i (ids.size - 1)
    let newClasses := ids.size
    colors := next
    if newClasses == classes then break
    classes := newClasses
  let mut reps : Array Nat := Array.replicate classes n
  for i in List.range n do
    if reps[colors[i]!]! == n then reps := reps.set! colors[i]! i
  let q : Array (List Nat) := reps.map fun i =>
    if i == n then [] else (((sub[i]!).map fun j => colors[j]!).toArray.qsort (· < ·)).toList
  return (colors, q)

/-! ## exact algebraic Perron data

The Perron root is reported as an exact algebraic number: a reduced integer polynomial (zero and
cyclotomic factors removed, made squarefree) together with a rational isolating interval that
Sturm's theorem certifies to contain exactly one root; or as an exact integer when the root is one.
No decimal value appears anywhere. -/

def polyDivExact (a b : PolyQ) : Option PolyQ :=
  let (q, r) := a.divMod b
  if r.isZero then some q else none

/-- Cyclotomic polynomials Φ_1 … Φ_m, by exact division. -/
def cyclotomics (m : Nat) : Array PolyQ := Id.run do
  let mut cyc : Array PolyQ := #[⟨[]⟩]   -- index 0 unused
  for k in List.range m do
    let k := k + 1
    let xk1 : PolyQ := ⟨(List.replicate k (0 : ℚ)).set 0 (-1) ++ [1]⟩
    let mut q := xk1
    for d in List.range k do
      if d ≥ 1 && k % d == 0 then
        match polyDivExact q (cyc.getD d ⟨[]⟩) with
        | some q' => q := q'
        | none => pure ()
    cyc := cyc.push q
  return cyc

/-- Remove factors of `x` and of cyclotomic polynomials (roots of unity), then make squarefree. -/
def reducePerronPoly (p : PolyQ) (cycMax : Nat := 60) : PolyQ := Id.run do
  let mut q := p.normalize
  while q.coeffs.head? == some 0 && q.coeffs.length > 1 do q := ⟨q.coeffs.tail⟩
  let cyc := cyclotomics cycMax
  for m in List.range cycMax do
    let m := m + 1
    let mut go := true
    while go do
      match polyDivExact q (cyc.getD m ⟨[]⟩) with
      | some q' => if q'.coeffs.length ≥ 2 then q := q' else go := false
      | none => go := false
  let g := polyGcd q q.derivative
  if g.coeffs.length ≥ 2 then
    match polyDivExact q g with
    | some q' => q := q'
    | none => pure ()
  return q.normalize

def intCoeffs (q : PolyQ) : List ℤ :=
  let den : ℚ := (q.coeffs.foldl (fun a c => Nat.lcm a c.den) 1 : Nat)
  q.coeffs.map fun c => (c * den).num

/-- Exact algebraic description of the largest real root of `p`. -/
def algebraicRoot (p : PolyQ) (hi0 : ℚ) : String := Id.run do
  let q := reducePerronPoly p
  match largestRootBracket q hi0 with
  | none => return "no real root"
  | some (lo, hi) =>
    let r : ℚ := ((lo.floor + 1 : ℤ) : ℚ)
    if q.eval r == 0 && lo < r && r ≤ hi then
      return s!"root = {r.num} (exact integer); reduced polynomial {intCoeffs q}"
    else
      let u := rootCount q lo hi
      return s!"root of reduced integer polynomial (low->high) {intCoeffs q} isolated in ({showQ lo}, {showQ hi}] with {u} root there (Sturm)"

/-! ## exact comparison of Perron roots

A Perron datum is `(p, lo, hi)`: an integer-coefficient polynomial and a rational interval `(lo, hi]`
holding exactly one distinct root of `p`.  Equality of two such roots is decided by a gcd and a
Sturm count; order by refining until the intervals separate.  No width tolerance, no rounding. -/

abbrev PA := PolyQ × ℚ × ℚ

/-- Halve the isolating interval, keeping the half that holds the root. -/
def paRefine (a : PA) : PA :=
  let (p, lo, hi) := a
  let mid := (lo + hi) / 2
  if rootCount p lo mid ≥ 1 then (p, lo, mid) else (p, mid, hi)

/-- Exact three-way comparison of two isolated algebraic numbers. -/
def paCmp (a b : PA) : Ordering := Id.run do
  let mut x := a
  let mut y := b
  for _ in List.range 100000 do
    if x.2.2 ≤ y.2.1 then return .lt
    if y.2.2 ≤ x.2.1 then return .gt
    let g := polyGcd x.1 y.1
    let lo := max x.2.1 y.2.1
    let hi := min x.2.2 y.2.2
    if g.coeffs.length ≥ 2 && rootCount g lo hi ≥ 1 then return .eq
    if x.2.2 - x.2.1 ≥ y.2.2 - y.2.1 then x := paRefine x else y := paRefine y
  return .eq

/-- A rational strictly between `a` and `b` when `a < b`. -/
def paSep (a b : PA) : Option ℚ := Id.run do
  if paCmp a b != .lt then return none
  let mut x := a
  let mut y := b
  for _ in List.range 100000 do
    if x.2.2 < y.2.1 then return some ((x.2.2 + y.2.1) / 2)
    if x.2.2 - x.2.1 ≥ y.2.2 - y.2.1 then x := paRefine x else y := paRefine y
  return none

/-- Exact Perron datum of one strongly connected component (through its equitable quotient). -/
def compPA (sub : Array (List Nat)) : Option PA :=
  let rs := sub.foldl (fun m r => max m r.length) 0
  let (_, quo) := equitable sub
  let p := graphCharPolyFast quo
  (largestRootBracket p ((rs : ℚ) + 1)).map fun (a, b) => (p, a, b)

/-- The component carrying the largest Perron root, with its datum and induced rows. -/
def dominantPA (rows : Array (List Nat)) : Option (PA × Array Nat × Array (List Nat)) := Id.run do
  let mut best : Option (PA × Array Nat × Array (List Nat)) := none
  for comp in sccs rows do
    let ix : Std.HashMap Nat Nat := comp.foldl (fun (m : Std.HashMap Nat Nat) v => m.insert v m.size) {}
    let sub : Array (List Nat) := comp.map fun v => (rows[v]!).filterMap fun w => ix[w]?
    if sub.any (fun r => !r.isEmpty) then
      match compPA sub, best with
      | some a, some (b, _, _) => if paCmp a b == .gt then best := some (a, comp, sub)
      | some a, none => best := some (a, comp, sub)
      | none, _ => pure ()
  return best

def dominantComponent (rows : Array (List Nat)) : Option (Array Nat) :=
  (dominantPA rows).map (·.2.1)

/-- The Perron root `β` of the relation, as an exact isolated algebraic number. -/
def betaPA (rel : List ℤ) : Option PA :=
  let q := quotientRelationPolynomial rel
  (largestRootBracket q ((rel.foldl (fun a c => a + c.natAbs) 1 : Nat) + 1 : ℚ)).map fun (a, b) => (q, a, b)

/-- Exact rational `s` with `ρ < s < β` (the drift level), or `ρ` itself when `ρ ≥ β`
(the drift check then fails the exact `s < β` test). -/
def sBelowBeta (rel : List ℤ) (r : PA) : ℚ :=
  match betaPA rel with
  | some b => (paSep r b).getD r.2.2
  | none => r.2.2

/-- Exact Perron data of the dominant strongly connected component. -/
def dominantPerron (label : String) (rows : Array (List Nat)) :
    IO (Option (PolyQ × ℚ × ℚ)) := do
  let comps := sccs rows
  match dominantPA rows with
  | none => say s!"PERRON {label} none (acyclic)"; return none
  | some ((p, lo, hi), members, sub) =>
    let sz := members.size
    say s!"DOMSCC {label} size={sz} of {comps.size} components; members={members.toList}"
    let (_, quo) := equitable sub
    say s!"QUOTIENT {label} coarsest equitable partition: {quo.size} classes of {sz}; quotient rows (class ids, with multiplicity): {if quo.size ≤ 16 then toString quo.toList else "(omitted)"}"
    if sz ≤ 16 then say s!"MATRIX {label} dominant component (row i = multiplicities of edges i->j, j in member order): {sub.toList.map fun r => (List.range sz).map fun j => r.count j}"
    say s!"CHARPOLY {label} integer coefficients (low->high): {intCoeffs p}"
    say s!"PERRON {label} {algebraicRoot p (hi + 1)}"
    return some (p, lo, hi)


/-- Two-letter factors of the language of `σ` (words occurring in some `σⁿ(a)`), read off long iterates of every letter. -/
def languagePairs {N : ℕ} (σ : Substitution (Fin N)) : Std.HashSet (Nat × Nat) := Id.run do
  let mut s : Std.HashSet (Nat × Nat) := {}
  for a in List.finRange N do
    let mut w : List (Fin N) := [a]
    for _ in List.range 60 do
      if w.length < 20000 then w := substituteWord σ w
    for (x, y) in w.zip w.tail do s := s.insert (x.val, y.val)
  return s

/-- Seeds of the balanced-pair graph: for every pair of DISTINCT LETTERS `a, b`, the swap pair `(ab, ba)`.
This is the carrier of the letter pair `(a, b)` in the strong coincidence condition
(`RauzySubstitutionCombinatorics.strongCoincidence`: for ALL letters `j₁ j₂` there are `k, i` with
`σ^k j₁ = p₁ i s₁`, `σ^k j₂ = p₂ i s₂` and equal prefix or suffix Parikh vectors): a coincidence in the first
block of `(σ^k(ab), σ^k(ba))` is the prefix form for `(a, b)`, a coincidence in the second block is the suffix
form.  It does NOT say that the words `ab`, `ba` occur in the language; restricting seeds to the language
(tried 2026-10-12) answers a different question and was reverted. -/
def swapSeeds {N : ℕ} (_σ : Substitution (Fin N)) : List (List (Fin N) × List (Fin N)) :=
  let letters := List.finRange N
  letters.flatMap fun i => (letters.filter (fun j => i.val < j.val)).map fun j => ([i, j], [j, i])

def runStream {N : ℕ} (σ : Substitution (Fin N)) (maxStates maxLen : Nat) :
    IO (Option (PolyQ × ℚ × ℚ)) := do
  let letters := List.finRange N
  let seeds : List (List (Fin N) × List (Fin N)) :=
    swapSeeds σ
  -- language of the substitution, for legality of seeds
  let lang := Id.run do
    let mut w : List (Fin N) := if h : 0 < N then [⟨0, h⟩] else []
    for _ in List.range 40 do
      if w.length < 4000 then w := substituteWord σ w
    return w
  let pairs : Std.HashSet (List Nat) := (lang.zip lang.tail).foldl (fun s (a, b) => s.insert [a.val, b.val]) {}
  let mut ids : Std.HashMap (List Nat × List Nat) Nat := {}
  let mut states : Array (List (Fin N) × List (Fin N)) := #[]
  let mut depth : Array Nat := #[]
  let mut queue : Array Nat := #[]
  let mut reqCount : Array Nat := #[]
  let mut faceKids : Array (List Nat) := #[]
  let mut coinKinds : Array (List String) := #[]
  let mut faceLens : Array (List Nat) := #[]
  let mut processed : Array Bool := #[]
  let mut rk : Std.HashMap Nat Nat := {}
  let mut parentsOf : Array (List Nat) := #[]
  let mut hasCoin : Array Bool := #[]
  let mut Ec : Elim := { name := "content" }
  let mut Et : Elim := { name := "trans" }
  let mut rid := 0
  let mut seedIds : Array Nat := #[]
  for s in seeds do
    let k := keyOf s
    let id := states.size
    ids := ids.insert k id
    states := states.push s; depth := depth.push 0; queue := queue.push id
    reqCount := reqCount.push 1; faceKids := faceKids.push []; coinKinds := coinKinds.push []; parentsOf := parentsOf.push []
    faceLens := faceLens.push []; processed := processed.push false; hasCoin := hasCoin.push false
    seedIds := seedIds.push id
    let inLang (w : List (Fin N)) := pairs.contains (w.map (·.val))
    say s!"SEED id={id} u={showW s.1} v={showW s.2} legal={inLang s.1 && inLang s.2}"
  let mut qi := 0
  let mut t := 0
  while qi < queue.size do
    let i := queue[qi]!
    qi := qi + 1
    if states.size > maxStates then
      say s!"STOP states>{maxStates}"
      break
    let (u, v) := states[i]!
    let U := substituteWord σ u
    let V := substituteWord σ v
    if U.length > maxLen then
      say s!"CAP state={i} len={U.length}"
      processed := processed.set! i true
      continue
    t := t + 1
    say s!"S t={t} id={i} depth={depth[i]!} u={showW u} v={showW v} |U|={U.length}"
    let kids := children σ (u, v)
    -- offsets of u-letters' images, for coincidence witnesses
    let bu := (u.foldl (fun (acc : List Nat) a => acc ++ [acc.getLast! + (σ a).length]) [0])
    let mut pos := 0
    let mut fk : List Nat := []
    let mut fl : List Nat := []
    let mut ck : List String := []
    let mut trow : SVec := {}
    for ci in List.range kids.length do
      let c := kids[ci]!
      let len := c.1.length
      let isCoin := len == 1 && c.1 == c.2
      let crow := parikhVec c.1
      -- content elimination: Parikh of the u-part
      let (E', msg) := Ec.add rid crow
      Ec := E'
      say s!"{msg} label={i}.{ci}"
      rid := rid + 1
      if isCoin then
        let ku := (bu.zipIdx.filter fun (b, _) => b ≤ pos).length - 1
        let off := pos - bu[ku]!
        let head := ku == 0
        let tail := ku == u.length - 1
        let kind := if head && tail then "headtail" else if head then "head" else if tail then "tail" else "mid"
        ck := ck ++ [kind]
        say s!"C id={i} idx={ci} coin letter={showW c.1} kind={kind} pos={pos} parent={(u[ku]?.map (·.val)).getD 0} off={off}"
      else
        let key := keyOf c
        let (cid, first) :=
          match ids[key]? with
          | some x => (x, false)
          | none => (states.size, true)
        if first then
          ids := ids.insert key cid
          states := states.push c; depth := depth.push (depth[i]! + 1); queue := queue.push cid
          reqCount := reqCount.push 1; faceKids := faceKids.push []; coinKinds := coinKinds.push []; parentsOf := parentsOf.push []
          faceLens := faceLens.push []; processed := processed.push false; hasCoin := hasCoin.push false
        else
          reqCount := reqCount.modify cid (· + 1)
        say s!"C id={i} idx={ci} face len={len} child={cid} first={first} requests={reqCount[cid]!} pos={pos}"
        fk := fk ++ [cid]; fl := fl ++ [len]
        trow := trow.insert cid (trow.getD cid 0 + 1)
      pos := pos + len
    let (E2, msg2) := Et.add i trow
    Et := E2
    say s!"{msg2} state={i}"
    faceKids := faceKids.set! i fk; coinKinds := coinKinds.set! i ck; faceLens := faceLens.set! i fl
    processed := processed.set! i true; hasCoin := hasCoin.set! i (!ck.isEmpty)
    -- project rank: exists a child of smaller rank; resolve to fixpoint over processed states
    for cid in fk do
      parentsOf := parentsOf.modify cid (i :: ·)
    let mut work : List Nat := [i]
    let mut fuel := 1000000
    while fuel > 0 do
      fuel := fuel - 1
      match work with
      | [] => break
      | j :: rest =>
        work := rest
        if processed[j]! && !(rk.contains j) then
          let ks : List Nat := (faceKids[j]!).filterMap (fun x => rk[x]?)
          if hasCoin[j]! then
            rk := rk.insert j 0
            say s!"RANK id={j} 0 via=coincidence at t={t}"
            work := parentsOf[j]! ++ work
          else
            match ks.min? with
            | some m =>
              rk := rk.insert j (m + 1)
              say s!"RANK id={j} {m+1} via=child at t={t}"
              work := parentsOf[j]! ++ work
            | none => pure ()
  -- unresolved states
  for j in List.range states.size do
    if processed[j]! && !(rk.contains j) then say s!"UNRANKED id={j} u={showW states[j]!.1}"
  -- face graph growth
  let rows := (Array.range states.size).map fun j => faceKids[j]!
  let faceRes ← dominantPerron "face" rows
  -- per-seed level replay: births by kind, alive mass vs |sigma^m u|
  for sd in seedIds do
    let mut cur : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert sd 1
    let mut word := states[sd]!.1
    for m in List.range 24 do
      word := if word.length < 200000 then substituteWord σ word else word
      let mut nxt : Std.HashMap Nat Nat := {}
      let mut alive := 0
      let mut births : List (String × Nat) := []
      for (x, mult) in cur.toList do
        for (k, l) in (faceKids[x]!).zip (faceLens[x]!) do
          nxt := nxt.insert k (nxt.getD k 0 + mult)
          alive := alive + mult * l
        for kd in coinKinds[x]! do
          births := match births.find? (·.1 == kd) with
            | some _ => births.map fun (a, b) => if a == kd then (a, b + mult) else (a, b)
            | none => births ++ [(kd, mult)]
      say s!"LV seed={sd} m={m+1} |sigma^m u|={word.length} alive={alive} births={births}"
      cur := nxt
      if cur.isEmpty || word.length ≥ 200000 then break
  return faceRes

/-! ## entry -/

/-- General entry: any substitution given as the image words of its letters. -/
def streamData (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  let _ ← runStream σ maxStates maxLen

/-- Default configuration: the Parry row, plus the project's own neighbor graph for the same row,
compared exactly (characteristic polynomials over ℚ, Sturm-isolated Perron roots). -/
def streamFor (rel : List ℤ) (maxStates maxLen : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC =>
      let p := ParrySourceParam.ofCertified rel inv hi C hC
      say s!"ROW rel={rel} digits={p.scan.digits} N={p.scan.N} wrap={p.scan.wrap}"
      let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
      for a in List.finRange p.scan.N do
        say s!"SIGMA {a.val} -> {showW (σ a)}"
      let faceRes ← runStream σ maxStates maxLen
      let O := proposalOracle p
      let edges := edgesOf p
      match neighborBounds p with
      | none => say "NBR no bounds"
      | some D =>
        say s!"NBR K={D.K} theta={showQ D.θ} rho={showQ D.ρ} B={D.B} Plow={showQ D.Plow} a={D.a.map showQ}"
        let starts := stripStartVerts p D.ρ D.B
        match nbfsFast edges O D.ρ localizedFractionOutside 20000 starts with
        | none => say "NBR graph budget exhausted"
        | some Z =>
          say s!"NBR vertices={Z.length}"
          let index := vertIndexMap Z
          let rows : Array (List Nat) := (Z.map fun v => ((nTargets edges v).map (vertIdx Z index)).filter (· < Z.length)).toArray
          let zeros := (List.range Z.length).filter fun i => match Z[i]? with | some v => decide (v.1 = 0) | none => false
          let reach := reachableFrom rows zeros
          let nReach := (reach.toList.filter id).length
          say s!"WITNESS zero-displacement vertices={zeros.length} reachable-from-them={nReach} of {Z.length}"
          match dominantComponent rows with
          | none => say "WITNESS no cyclic component"
          | some comp =>
            let inReach := (comp.toList.filter fun i => reach[i]!).length
            say s!"WITNESS dominant component size={comp.size} of which reachable from zero-displacement={inReach}"
            for i in comp.toList.take 12 do
              if let some v := Z[i]? then
                say s!"WITNESS comp vertex d={(List.finRange rel.length).map fun k => showQ (v.1 k)} b={v.2.1.val} b'={v.2.2.val}"
          if true then
            let nbrRes ← dominantPerron "neighbor" rows
            match faceRes, nbrRes with
            | some (pf, lo, hi), some (pn, lo2, hi2) =>
              let g := polyGcd pf pn
              say s!"SHARED gcd(charpoly face, charpoly neighbor) degree={g.normalize.coeffs.length - 1} roots in face bracket={rootCount g lo hi} (face roots there={rootCount pf lo hi}, neighbor roots there={rootCount pn lo hi})"
            | _, _ => pure ()
          else say s!"NBR exact charpoly skipped (|Z|={Z.length} > 120)"

/-! ## periodic-point first search

For Parry rows all digit offsets are integer constants, so a cycle of the neighbor graph is a
periodic orbit `d_{i+1} = (d_i + Δ_i)/β` of integer digit differences `Δ_i`, i.e.
`d_0 = (I - β^{-k})^{-1} Σ Δ_i β^{-(k-i)}`.  Enumerate integer words, keep the orbits all of
whose points are non-empty and window-licensed, take the induced subgraph, and compare its
dominant component with the true one (stored certificate, or the full search as fallback). -/

def digitDifferences {N : ℕ} {rel : List ℤ} (edges : List (NEdge rel N)) : Option (List ℚ) := do
  let cs ← edges.mapM fun e =>
    if (List.finRange rel.length).all (fun i => i.val == 0 || e.digit i == 0) then
      some ((List.finRange rel.length).foldl (fun acc i => if i.val == 0 then e.digit i else acc) 0)
    else none
  return (cs.flatMap fun c => cs.map fun c' => c' - c).eraseDups

def allWords (ds : List ℚ) : Nat → List (List ℚ)
  | 0 => [[]]
  | k + 1 => (allWords ds k).flatMap fun w => ds.map fun d => d :: w

/-- Contraction constants of the stage search: `ρ = Σ a_k / (1 - θ)`. -/
def stageRho (p : ParrySourceParam) : Option ℚ := Id.run do
  let O := proposalOracle p
  let edges := edgesOf p
  let mut contraction : Option (ℕ × ℚ) := none
  for k in List.range 40 do
    if contraction.isNone then
      let bnd := matrixDataFn (bndMatrixData O (k+1))
      let theta := ((List.finRange p.rel.length).map fun i =>
        ((List.finRange p.rel.length).map fun j => bnd i j).sum).foldl max 0
      if theta ≤ 1/2 then contraction := some (k+1, theta)
  match contraction with
  | none => return none
  | some (K, θ) => return some (((List.range K).map (digitBound O edges)).sum / (1 - θ))

/-- Quiet exact Perron data of the dominant component: (charpoly or zero for a CW bracket, lo, hi). -/
def domPerronQuiet (rows : Array (List Nat)) : Option (PolyQ × ℚ × ℚ) :=
  (dominantPA rows).map (·.1)

/-- The face (balanced-pair) graph rows, with no event output. -/
def faceRowsQuietF {N : ℕ} (σ : Substitution (Fin N)) (maxStates maxLen : Nat) : Array (List Nat) × Nat := Id.run do
  let letters := List.finRange N
  let seeds : List (List (Fin N) × List (Fin N)) :=
    swapSeeds σ
  let mut ids : Std.HashMap (List Nat × List Nat) Nat := {}
  let mut states : Array (List (Fin N) × List (Fin N)) := #[]
  let mut rows : Array (List Nat) := #[]
  for s in seeds do
    ids := ids.insert (keyOf s) states.size
    states := states.push s; rows := rows.push []
  let mut qi := 0
  while qi < states.size && states.size ≤ maxStates do
    let (u, v) := states[qi]!
    if (substituteWord σ u).length ≤ maxLen then
      let mut r : List Nat := []
      for c in childrenFast σ (u, v) do
        if !(c.1.length == 1 && c.1 == c.2) then
          let key := keyOf c
          match ids[key]? with
          | some x => r := r ++ [x]
          | none =>
            ids := ids.insert key states.size
            r := r ++ [states.size]
            states := states.push c; rows := rows.push []
      rows := rows.set! qi r
    qi := qi + 1
  let mut frontier := states.size - qi
  for j in List.range qi do
    if (substituteWord σ (states[j]!).1).length > maxLen then frontier := frontier + 1
  return (rows, frontier)

def faceRowsQuiet {N : ℕ} (σ : Substitution (Fin N)) (maxStates maxLen : Nat) : Array (List Nat) :=
  (faceRowsQuietF σ maxStates maxLen).1

/-- Process every digit-difference word of length `k`, adding admissible periodic orbits. -/
def firstSearchLevel (p : ParrySourceParam) (ρ : ℚ) (ds : List ℚ) (k : Nat)
    (found : Std.HashMap (List ℤ) (NVert p.rel p.scan.N)) :
    Std.HashMap (List ℤ) (NVert p.rel p.scan.N) × Nat := Id.run do
  let n := p.rel.length
  let O := proposalOracle p
  let wd := cachedWeightData p
  let W := fun b => (wd.down b).down
  let e0 : QV p.rel := fun i => if i.val == 0 then 1 else 0
  let basis : Nat → QV p.rel := fun j i => if i.val == j then 1 else 0
  let mut found := found
  let mut orbitsOK := 0
  let cols : Array (QV p.rel) := (Array.range n).map fun j => (invβ p.rel)^[k] (basis j)
  let us : Array (QV p.rel) := (Array.range (k + 1)).map fun m => (invβ p.rel)^[m] e0
  for w in allWords ds k do
    let cvec : QV p.rel := fun i =>
      (w.zipIdx.map fun (δ, idx) => δ * ((us[k - idx]!) i)).sum
    let rows : Array (Array ℚ) := (List.finRange n).toArray.map fun i =>
      ((List.finRange n).toArray.map fun j => (if i == j then (1 : ℚ) else 0) - (cols[j.val]!) i).push (cvec i)
    match Foundations.Substitutions.CertificateGenerator.solveAug n rows with
    | none => pure ()
    | some d0 =>
     if d0.any (fun x => x.den != 1) then pure () else
      let mut d : QV p.rel := fun i => d0.getD i.val 0
      let mut ok := true
      let mut pts : List (QV p.rel) := []
      for δ in w do
        if ok then
          let dm := (matVert (d, ⟨0, p.scan_pos⟩, ⟨0, p.scan_pos⟩)).1
          if localizedFractionOutside dm || emptyTest O ρ dm then ok := false
          else pts := dm :: pts
          d := invβ p.rel (fun i => dm i + (if i.val == 0 then δ else 0))
      if ok then
        orbitsOK := orbitsOK + 1
        for dm in pts do
          for b in List.finRange p.scan.N do
            for b' in List.finRange p.scan.N do
              if posTest O (W b + dm) && posTest O (W b' - dm) && !(dm = 0 ∧ b = b') then
                let v : NVert p.rel p.scan.N := (dm, b, b')
                found := found.insert (vertKey v) v
  return (found, orbitsOK)

def keysOf {rel : List ℤ} {N : ℕ} (vs : Array (NVert rel N)) (idx : Array Nat) : Std.HashSet (List ℤ) :=
  idx.foldl (fun s i => match vs[i]? with | some v => s.insert (vertKey v) | none => s) {}

/-- Rows of the induced subgraph on `vs`. -/
def inducedRows {rel : List ℤ} {N : ℕ} (edges : List (NEdge rel N)) (vs : Array (NVert rel N)) :
    Array (List Nat) :=
  let m : Std.HashMap (List ℤ) Nat := (vs.toList.zipIdx).foldl (fun m (v, i) => m.insert (vertKey v) i) {}
  vs.map fun v => (nTargets edges v).filterMap fun t => m[vertKey (matVert t)]?

/-- Does the candidate's Perron data agree exactly with the face graph's?  Exact (same largest
root, via Sturm counts) when both characteristic polynomials were computed; bracket overlap
otherwise. -/
def agreesWithFace (face cand : PolyQ × ℚ × ℚ) : Bool :=
  let (pf, flo, fhi) := face
  let (pc, clo, chi) := cand
  rootCount pc flo fhi ≥ 1 && rootCount pc fhi (fhi + 1000) == 0

/-- First search with a check first: the face graph's Perron data is the target; the periodic-word
search stops the moment its candidate component reproduces it, and otherwise spends fuel level by
level (`fuel` bounds the total number of words) before reporting a miss. -/
def firstSearchReport (p : ParrySourceParam) (fuel kcap : Nat) (full : Bool) : IO Unit := do
  let began ← IO.monoMsNow
  let some ρ := stageRho p | say s!"FIRSTRESULT rel={p.rel} stage contraction budget exhausted"
  let edges := edgesOf p
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let faceData := domPerronQuiet (faceRowsQuiet σ 600 400)
  say s!"TARGET rel={p.rel} face Perron bracket={faceData.map fun (_, a, b) => (showQ a, showQ b)} ms={(← IO.monoMsNow) - began}"
  let some face := faceData | say s!"FIRSTRESULT rel={p.rel} face graph acyclic or empty"
  match digitDifferences edges with
  | none => say s!"FIRSTRESULT rel={p.rel} digits not integer constants: not applicable"
  | some ds =>
    let mut found : Std.HashMap (List ℤ) (NVert p.rel p.scan.N) := {}
    let mut used := 0
    let mut passedAt : Option Nat := none
    let mut lastComp : Array Nat := #[]
    let mut lastVerts : Array (NVert p.rel p.scan.N) := #[]
    for k0 in List.range kcap do
      let k := k0 + 1
      if passedAt.isNone && used + ds.length ^ k ≤ fuel then
        let (f', orbits) := firstSearchLevel p ρ ds k found
        found := f'
        used := used + ds.length ^ k
        lastVerts := found.toArray.map (·.2)
        let rows := inducedRows edges lastVerts
        lastComp := (dominantComponent rows).getD #[]
        let cand := domPerronQuiet rows
        let pass := match cand with | some c => agreesWithFace face c | none => false
        say s!"LEVEL k={k} words={ds.length ^ k} used={used}/{fuel} admissibleOrbits={orbits} candidates={lastVerts.size} component={lastComp.size} matchesFace={pass} ms={(← IO.monoMsNow) - began}"
        if pass then passedAt := some k
    match passedAt with
    | some k => say s!"FIRSTRESULT rel={p.rel} CHECK-PASSED k={k} words={used} (candidate Perron data equals the face graph's; no fuel beyond this level spent)"
    | none => say s!"FIRSTRESULT rel={p.rel} CHECK-FAILED within fuel={fuel} (used {used}); falling back"
    -- ground truth, for evidence: stored certificate if there is one; the full search only on request
    -- stored certificates are used only when the run explicitly asks for caching (RAVEL_CACHE=1)
    let useCache := (← IO.getEnv "RAVEL_CACHE") == some "1"
    let truthZ := if useCache then (storedArtifactFor p.rel).bind (·.decode p) |>.map (·.Z) else none
    let (Z, src) ← match truthZ with
      | some Z => pure (some Z, "stored")
      | none =>
        if passedAt.isSome || !full then pure (none, "not-run")
        else do
          let O := proposalOracle p
          match neighborBounds p with
          | none => pure (none, "bounds-failed")
          | some D =>
            let starts := stripStartVerts p D.ρ D.B
            pure ((nbfsFast edges O D.ρ localizedFractionOutside 20000 starts), "searched")
    match Z with
    | none => say s!"TRUTH rel={p.rel} source={src}"
    | some Z =>
      let zs := Z.toArray
      let trows := inducedRows edges zs
      let tcomp := (dominantComponent trows).getD #[]
      let tkeys := keysOf zs tcomp
      let ckeys := keysOf lastVerts lastComp
      let inter := ckeys.toList.filter fun k => tkeys.contains k
      let tied := (sccs trows).any fun c => ckeys.size > 0 && c.size == ckeys.size && (keysOf zs c).toList.all fun k => ckeys.contains k
      let res :=
        if ckeys.size == tkeys.size && inter.length == tkeys.size then "SAME-COMPONENT"
        else if tied && tkeys.size == ckeys.size then "TIE(equal-size true component)"
        else if inter.length == ckeys.size && ckeys.size > 0 then "SUBSET(missing " ++ toString (tkeys.size - ckeys.size) ++ ")"
        else "DIFFERENT"
      say s!"TRUTH rel={p.rel} source={src} |Z|={Z.length} trueDominant={tkeys.size} candidateDominant={ckeys.size} verdict={res}"

def firstFor (rel : List ℤ) (fuel kcap : Nat) (full : Bool) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say s!"FIRSTRESULT rel={rel} inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say s!"FIRSTRESULT rel={rel} outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"FIRSTRESULT rel={rel} certificate budget exhausted: {n}"
    | .certified C hC =>
      let p := ParrySourceParam.ofCertified rel inv hi C hC
      firstSearchReport p fuel kcap full

/-- Falsification test for `ρ_neighbor = ρ_face`: close the zero-displacement seeds under the
neighbor edges with the project's pruning (`nbfsFast`), and compare the Perron data of the result
with the face graph's.  No stored certificate and no box enumeration is needed. -/
def closureCheck (p : ParrySourceParam) (fuel : Nat) : IO Unit := do
  let began ← IO.monoMsNow
  let some ρ := stageRho p | say s!"CLOSURE rel={p.rel} stage contraction budget exhausted"
  let edges := edgesOf p
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let face := domPerronQuiet (faceRowsQuiet σ 600 400)
  let starts : List (NVert p.rel p.scan.N) :=
    (List.finRange p.scan.N).flatMap fun b => (List.finRange p.scan.N).filterMap fun b' =>
      if b == b' then none else some ((fun _ => 0), b, b')
  let O := proposalOracle p
  match nbfsFast edges O ρ localizedFractionOutside fuel starts with
  | none => say s!"CLOSURE rel={p.rel} fuel {fuel} exhausted before closing"
  | some Z =>
    let zs := Z.toArray
    let rows := inducedRows edges zs
    let nbr := domPerronQuiet rows
    let verdict :=
      match face, nbr with
      | some f, some n => if agreesWithFace f n then "EQUAL" else "UNEQUAL"
      | none, none => "BOTH-ACYCLIC"
      | _, _ => "ONE-ACYCLIC"
    let br := fun (x : Option (PolyQ × ℚ × ℚ)) => x.map fun (_, a, b) => s!"({showQ a},{showQ b}]"
    say s!"CLOSURE rel={p.rel} |Z0|={Z.length} face={br face} neighbor={br nbr} verdict={verdict} ms={(← IO.monoMsNow) - began}"

def closureFor (rel : List ℤ) (fuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say s!"CLOSURE rel={rel} inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say s!"CLOSURE rel={rel} outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"CLOSURE rel={rel} certificate budget exhausted: {n}"
    | .certified C hC => closureCheck (ParrySourceParam.ofCertified rel inv hi C hC) fuel

/-- The cheap exact check of a selected answer: `Z` is closed under the neighbor edges (every
target is in `Z` or certified empty) and carries positive weights `u` with `M u ≤ s u`, so
`ρ(Z) ≤ s`.  These are the project's own `closureOK` and `driftOK` conditions, run on the small
seed closure instead of the box. -/
def driftCertified {rel : List ℤ} {N : ℕ} (edges : List (NEdge rel N)) (O : SignOracle rel) (ρ : ℚ)
    (Z : List (NVert rel N)) (s : ℚ) (steps : Nat) : Bool :=
  let u := cachedDriftWeightsFast edges Z s steps
  closureOKWithExtraEmpty edges O ρ localizedFractionOutside Z && driftOK edges Z u s

/-- Select a candidate by periodic words, then CHECK it (closure + drift certificate at
`s = (1 + 1/64) · hi` where `hi` bounds the candidate's Perron root) before any fall-back.  Fuel
is spent only while the check fails.  On exhaustion, reports where the candidate and the true seed
closure disagree. -/
def checkedSearch (p : ParrySourceParam) (fuel kcap zfuel : Nat) : IO Unit := do
  let began ← IO.monoMsNow
  let some ρ := stageRho p | say s!"CHECKED rel={p.rel} stage contraction budget exhausted"
  let edges := edgesOf p
  let O := proposalOracle p
  let starts : List (NVert p.rel p.scan.N) :=
    (List.finRange p.scan.N).flatMap fun b => (List.finRange p.scan.N).filterMap fun b' =>
      if b == b' then none else some ((fun _ => 0), b, b')
  match nbfsFast edges O ρ localizedFractionOutside zfuel starts with
  | none => say s!"CHECKED rel={p.rel} seed closure exceeded fuel {zfuel}: fall back to box search"
  | some Z0 =>
    let z0 := Z0.toArray
    say s!"SEEDS rel={p.rel} |Z0|={Z0.length} ms={(← IO.monoMsNow) - began}"
    match digitDifferences edges with
    | none => say s!"CHECKED rel={p.rel} digits not integer constants: not applicable"
    | some ds =>
      let mut found : Std.HashMap (List ℤ) (NVert p.rel p.scan.N) := {}
      let mut used := 0
      let mut passed := false
      let z0keys : Std.HashSet (List ℤ) := z0.foldl (fun s v => s.insert (vertKey v)) {}
      for k0 in List.range kcap do
        let k := k0 + 1
        if !passed && used + ds.length ^ k ≤ fuel then
          let (f', orbits) := firstSearchLevel p ρ ds k found
          found := f'
          used := used + ds.length ^ k
          let verts := found.toArray.map (·.2)
          let rows := inducedRows edges verts
          let comp := (dominantComponent rows).getD #[]
          let cand := domPerronQuiet rows
          let inSeeds := verts.all fun v => z0keys.contains (vertKey v)
          match cand with
          | none => say s!"LEVEL k={k} words={ds.length ^ k} orbits={orbits} candidates={verts.size} component=0 check=no-cycle ms={(← IO.monoMsNow) - began}"
          | some (pq, lo, hi) =>
            let s := sBelowBeta p.rel (pq, lo, hi)
            let belowBeta := posTest O (mulβ p.rel (qone p.rel) - s • qone p.rel)
            let ok := belowBeta && driftCertified edges O ρ Z0 s 400
            say s!"LEVEL k={k} words={ds.length ^ k} orbits={orbits} candidates={verts.size} component={comp.size} candidateRoot=({showQ lo},{showQ hi}] candidateInSeedClosure={inSeeds} s<beta={belowBeta} CHECK={ok} ms={(← IO.monoMsNow) - began}"
            if ok then
              passed := true
              say s!"CHECKED rel={p.rel} PASS at k={k}: rho(seed closure) in [{showQ lo}, {showQ s}], used {used} words; no fall-back"
      if !passed then
        let rows0 := inducedRows edges z0
        let full := domPerronQuiet rows0
        say s!"CHECKED rel={p.rel} FAIL within fuel {fuel} (used {used}); seed-closure Perron root={full.map fun (_, a, b) => s!"({showQ a},{showQ b}]"}"

def checkedFor (rel : List ℤ) (fuel kcap zfuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say s!"CHECKED rel={rel} inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say s!"CHECKED rel={rel} outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"CHECKED rel={rel} certificate budget exhausted: {n}"
    | .certified C hC => checkedSearch (ParrySourceParam.ofCertified rel inv hi C hC) fuel kcap zfuel

/-! ## face-guided word selection

A transition of the face graph from a pair `(u,v)` to a component of `(σu, σv)` that starts at
position `pos` of the substituted words sits inside the image of a letter of `u` at offset
`off_u = pos - bu[ku]` and of a letter of `v` at `off_v = pos - bv[kv]`.  These are exactly the
(integer) digits of the two incoming edges, so the transition carries the digit difference
`Δ = off_v - off_u`.  A closed walk in the face graph therefore *predicts* a periodic
digit-difference word (read in reverse, deflation order) for the neighbor graph. -/

def faceLabeled {N : ℕ} (σ : Substitution (Fin N)) (maxStates maxLen : Nat) :
    Array (List (Nat × ℚ)) := Id.run do
  let letters := List.finRange N
  let seeds : List (List (Fin N) × List (Fin N)) :=
    swapSeeds σ
  let mut ids : Std.HashMap (List Nat × List Nat) Nat := {}
  let mut states : Array (List (Fin N) × List (Fin N)) := #[]
  let mut rows : Array (List (Nat × ℚ)) := #[]
  for s in seeds do
    ids := ids.insert (keyOf s) states.size
    states := states.push s; rows := rows.push []
  let mut qi := 0
  while qi < states.size && states.size ≤ maxStates do
    let (u, v) := states[qi]!
    if (substituteWord σ u).length ≤ maxLen then
      let offs := fun (w : List (Fin N)) =>
        w.foldl (fun (acc : List Nat) a => acc ++ [acc.getLast! + (σ a).length]) [0]
      let bu := offs u
      let bv := offs v
      let mut r : List (Nat × ℚ) := []
      let mut pos := 0
      for c in childrenFast σ (u, v) do
        if !(c.1.length == 1 && c.1 == c.2) then
          let ku := (bu.filter (· ≤ pos)).length - 1
          let kv := (bv.filter (· ≤ pos)).length - 1
          let offU := pos - bu[ku]!
          let offV := pos - bv[kv]!
          let δ : ℚ := (offV : ℚ) - (offU : ℚ)
          let key := keyOf c
          match ids[key]? with
          | some x => r := r ++ [(x, δ)]
          | none =>
            ids := ids.insert key states.size
            r := r ++ [(states.size, δ)]
            states := states.push c; rows := rows.push []
        pos := pos + c.1.length
      rows := rows.set! qi r
    qi := qi + 1
  return rows

/-- Closed walks of length at most `L` inside the dominant component, as digit-difference words in
deflation order; `fuel` bounds the number of walk extensions explored. -/
def guidedWords (rows : Array (List (Nat × ℚ))) (L fuel : Nat) : List (List ℚ) := Id.run do
  let plain := rows.map fun r => r.map (·.1)
  let some comp := dominantComponent plain | return []
  let inComp : Std.HashSet Nat := comp.foldl (fun s v => s.insert v) {}
  let mut out : Std.HashSet (List ℚ) := {}
  let mut left := fuel
  for s0 in comp.toList do
    -- stack of (current vertex, reversed label list)
    let mut stack : List (Nat × List ℚ) := [(s0, [])]
    while !stack.isEmpty && left > 0 do
      match stack with
      | [] => break
      | (v, labs) :: rest =>
        stack := rest
        left := left - 1
        for (w, δ) in rows[v]! do
          if inComp.contains w then
            let labs' := δ :: labs   -- newest first = deflation order
            if w == s0 then out := out.insert labs'
            if labs'.length < L then stack := (w, labs') :: stack
  return out.toList

/-- Process explicit words (any lengths) with the periodic-point solver. -/
def processWords (p : ParrySourceParam) (ρ : ℚ) (words : List (List ℚ))
    (found : Std.HashMap (List ℤ) (NVert p.rel p.scan.N)) :
    Std.HashMap (List ℤ) (NVert p.rel p.scan.N) × Nat := Id.run do
  let n := p.rel.length
  let O := proposalOracle p
  let wd := cachedWeightData p
  let W := fun b => (wd.down b).down
  let e0 : QV p.rel := fun i => if i.val == 0 then 1 else 0
  let basis : Nat → QV p.rel := fun j i => if i.val == j then 1 else 0
  let mut found := found
  let mut orbitsOK := 0
  let mut cache : Std.HashMap Nat (Array (QV p.rel) × Array (QV p.rel)) := {}
  for w in words do
    let k := w.length
    let (cols, us) ← pure (match cache[k]? with
      | some x => x
      | none => ((Array.range n).map fun j => (invβ p.rel)^[k] (basis j),
                 (Array.range (k + 1)).map fun m => (invβ p.rel)^[m] e0))
    cache := cache.insert k (cols, us)
    let cvec : QV p.rel := fun i =>
      (w.zipIdx.map fun (δ, idx) => δ * ((us[k - idx]!) i)).sum
    let rows : Array (Array ℚ) := (List.finRange n).toArray.map fun i =>
      ((List.finRange n).toArray.map fun j => (if i == j then (1 : ℚ) else 0) - (cols[j.val]!) i).push (cvec i)
    match Foundations.Substitutions.CertificateGenerator.solveAug n rows with
    | none => pure ()
    | some d0 =>
     if d0.any (fun x => x.den != 1) then pure () else
      let mut d : QV p.rel := fun i => d0.getD i.val 0
      let mut ok := true
      let mut pts : List (QV p.rel) := []
      for δ in w do
        if ok then
          let dm := (matVert (d, ⟨0, p.scan_pos⟩, ⟨0, p.scan_pos⟩)).1
          if localizedFractionOutside dm || emptyTest O ρ dm then ok := false
          else pts := dm :: pts
          d := invβ p.rel (fun i => dm i + (if i.val == 0 then δ else 0))
      if ok then
        orbitsOK := orbitsOK + 1
        for dm in pts do
          for b in List.finRange p.scan.N do
            for b' in List.finRange p.scan.N do
              if posTest O (W b + dm) && posTest O (W b' - dm) && !(dm = 0 ∧ b = b') then
                let v : NVert p.rel p.scan.N := (dm, b, b')
                found := found.insert (vertKey v) v
  return (found, orbitsOK)

/-- Face-guided selection, then the same exact check; the unguided all-words search is the
fall-back, and every stage reports what it spent and whether it passed. -/
def guidedSearch (p : ParrySourceParam) (L walkFuel wordFuel zfuel : Nat) : IO Unit := do
  let began ← IO.monoMsNow
  let some ρ := stageRho p | say s!"GUIDED rel={p.rel} stage contraction budget exhausted"
  let edges := edgesOf p
  let O := proposalOracle p
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let starts : List (NVert p.rel p.scan.N) :=
    (List.finRange p.scan.N).flatMap fun b => (List.finRange p.scan.N).filterMap fun b' =>
      if b == b' then none else some ((fun _ => 0), b, b')
  match nbfsFast edges O ρ localizedFractionOutside zfuel starts with
  | none => say s!"GUIDED rel={p.rel} seed closure exceeded fuel {zfuel}"
  | some Z0 =>
    let check := fun (verts : Array (NVert p.rel p.scan.N)) =>
      let rows := inducedRows edges verts
      match domPerronQuiet rows with
      | none => (false, "no-cycle", 0)
      | some (pq, lo, hi) =>
        let s := sBelowBeta p.rel (pq, lo, hi)
        let below := posTest O (mulβ p.rel (qone p.rel) - s • qone p.rel)
        let ok := below && driftCertified edges O ρ Z0 s 400
        (ok, s!"root=({showQ lo},{showQ hi}] s<beta={below}", ((dominantComponent rows).getD #[]).size)
    say s!"SEEDS rel={p.rel} |Z0|={Z0.length} ms={(← IO.monoMsNow) - began}"
    let lab := faceLabeled σ 600 400
    let ws := guidedWords lab L walkFuel
    let byLen := ws.foldl (fun (m : Std.HashMap Nat (List (List ℚ))) w => m.insert w.length (w :: m.getD w.length [])) {}
    let lens := (byLen.toList.map (·.1)).toArray.qsort (· < ·)
    say s!"GUIDED rel={p.rel} closed face walks={ws.length} lengths={lens.toList}"
    let mut found : Std.HashMap (List ℤ) (NVert p.rel p.scan.N) := {}
    let mut passed := false
    let mut used := 0
    for k in lens.toList do
      if !passed then
        let (f', orbits) := processWords p ρ (byLen.getD k []) found
        found := f'
        used := used + (byLen.getD k []).length
        let verts := found.toArray.map (·.2)
        let (ok, info, csize) := check verts
        say s!"GUIDED-LEVEL k={k} words={(byLen.getD k []).length} orbits={orbits} candidates={verts.size} component={csize} {info} CHECK={ok} ms={(← IO.monoMsNow) - began}"
        if ok then
          passed := true
          say s!"GUIDED rel={p.rel} PASS at k={k}, {used} guided words, no fall-back"
    if !passed then
      say s!"GUIDED rel={p.rel} guided words did not pass; falling back to all-words search (fuel {wordFuel})"
      match digitDifferences edges with
      | none => say s!"GUIDED rel={p.rel} digits not integer constants"
      | some ds =>
        let mut used2 := 0
        for k0 in List.range 40 do
          let k := k0 + 1
          if !passed && used2 + ds.length ^ k ≤ wordFuel then
            let (f', orbits) := firstSearchLevel p ρ ds k found
            found := f'
            used2 := used2 + ds.length ^ k
            let verts := found.toArray.map (·.2)
            let (ok, info, csize) := check verts
            say s!"FALLBACK-LEVEL k={k} words={ds.length ^ k} orbits={orbits} candidates={verts.size} component={csize} {info} CHECK={ok} ms={(← IO.monoMsNow) - began}"
            if ok then
              passed := true
              say s!"GUIDED rel={p.rel} MISS of guidance: fall-back passed at k={k} after {used2} words"
        if !passed then say s!"GUIDED rel={p.rel} MISS: both guided and fall-back failed (fuel {wordFuel})"

def guidedFor (rel : List ℤ) (L walkFuel wordFuel zfuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say s!"GUIDED rel={rel} inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say s!"GUIDED rel={rel} outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"GUIDED rel={rel} certificate budget exhausted: {n}"
    | .certified C hC => guidedSearch (ParrySourceParam.ofCertified rel inv hi C hC) L walkFuel wordFuel zfuel

/-- Diagnostic: which orientation convention makes the face-predicted words give admissible orbits?
(variant bit 0 = reverse the word, bit 1 = negate the digit differences.) -/
def guidedTest (p : ParrySourceParam) (L walkFuel : Nat) : IO Unit := do
  let some ρ := stageRho p | say s!"GTEST rel={p.rel} stage contraction budget exhausted"
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let ws := guidedWords (faceLabeled σ 600 400) L walkFuel
  say s!"GTEST rel={p.rel} closed face walks={ws.length}"
  for variant in [0, 1, 2, 3] do
    let tw := ws.map fun w =>
      let w1 := if variant % 2 == 1 then w.reverse else w
      if variant / 2 == 1 then w1.map (fun x => -x) else w1
    let lens := (tw.map (·.length)).eraseDups
    for k in lens do
      let wk := tw.filter (·.length == k)
      let (found, orbits) := processWords p ρ wk {}
      say s!"GTEST rel={p.rel} variant={variant} k={k} words={wk.length} admissibleOrbits={orbits} candidates={found.size}"

def guidedTestFor (rel : List ℤ) (L walkFuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say s!"GTEST rel={rel} inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say s!"GTEST rel={rel} outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"GTEST rel={rel} certificate budget exhausted: {n}"
    | .certified C hC => guidedTest (ParrySourceParam.ofCertified rel inv hi C hC) L walkFuel

/-- Print the face-predicted words of length `k` next to the admissible words found exhaustively. -/
def compareWords (p : ParrySourceParam) (k : Nat) : IO Unit := do
  let some ρ := stageRho p | say s!"CMP rel={p.rel} stage contraction budget exhausted"
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let ws := (guidedWords (faceLabeled σ 600 400) k 200000).filter (·.length == k)
  say s!"CMP rel={p.rel} k={k} face-predicted words={ws.length}"
  for w in ws do say s!"CMP predicted {w.map fun x => (x.num : ℤ)}"
  match digitDifferences (edgesOf p) with
  | none => pure ()
  | some ds =>
    let mut n := 0
    for w in allWords ds k do
      let (_, o) := processWords p ρ [w] {}
      if o > 0 then
        n := n + 1
        if n ≤ 60 then say s!"CMP admissible {w.map fun x => (x.num : ℤ)}"
    say s!"CMP rel={p.rel} k={k} exhaustive admissible words={n}"

def compareFor (rel : List ℤ) (k : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say s!"CMP rel={rel} inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say s!"CMP rel={rel} outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"CMP rel={rel} certificate budget exhausted: {n}"
    | .certified C hC => compareWords (ParrySourceParam.ofCertified rel inv hi C hC) k

/-! ## staircase candidates: neighbor vertices as alignments of face states

A neighbor vertex `(d, b, b')` is a pair of overlapping tiles.  Inside a face state `(u, v)` the
two strands overlap along a staircase of index pairs `(i, j)`; the tile pair there has
displacement `d = P^u_i - P^v_j` (prefix sums of the tile lengths).  Candidate vertices are all
staircase alignments of all face states. -/

def faceStates {N : ℕ} (σ : Substitution (Fin N)) (maxStates maxLen : Nat) :
    Array (List (Fin N) × List (Fin N)) := Id.run do
  let letters := List.finRange N
  let seeds : List (List (Fin N) × List (Fin N)) :=
    swapSeeds σ
  let mut ids : Std.HashMap (List Nat × List Nat) Nat := {}
  let mut states : Array (List (Fin N) × List (Fin N)) := #[]
  for s in seeds do
    ids := ids.insert (keyOf s) states.size
    states := states.push s
  let mut qi := 0
  while qi < states.size && states.size ≤ maxStates do
    let (u, v) := states[qi]!
    if (substituteWord σ u).length ≤ maxLen then
      for c in childrenFast σ (u, v) do
        if !(c.1.length == 1 && c.1 == c.2) then
          let key := keyOf c
          if !(ids.contains key) then
            ids := ids.insert key states.size
            states := states.push c
    qi := qi + 1
  return states

/-- Staircase alignments of one face state. -/
def staircase (p : ParrySourceParam) (u v : List (Fin p.scan.N)) : List (NVert p.rel p.scan.N) := Id.run do
  let O := proposalOracle p
  let wd := cachedWeightData p
  let W : Fin p.scan.N → QV p.rel := fun b => (wd.down b).down
  let prefSums := fun (w : List (Fin p.scan.N)) =>
    (w.foldl (fun (acc : List (QV p.rel)) a => acc ++ [(acc.getLast!) + W a]) [fun _ => 0]).toArray
  let Pu := prefSums u
  let Pv := prefSums v
  let z : Fin p.scan.N := ⟨0, p.scan_pos⟩
  let ua := u.toArray
  let va := v.toArray
  let mut out : List (NVert p.rel p.scan.N) := []
  let mut j0 := 0
  for i in List.range ua.size do
    -- advance j0 past tiles of v that end at or before the start of tile i of u
    while j0 < va.size && !(posTest O (Pv[j0]! + W (va.getD j0 z) - Pu[i]!)) do j0 := j0 + 1
    let mut j := j0
    while j < va.size && posTest O (Pu[i]! + W (ua.getD i z) - Pv[j]!) do
      let v' : NVert p.rel p.scan.N := (Pu[i]! - Pv[j]!, (ua.getD i z), (va.getD j z))
      out := matVert v' :: out
      j := j + 1
  return out

def staircaseCandidates (p : ParrySourceParam) (maxLen : Nat) : Std.HashMap (List ℤ) (NVert p.rel p.scan.N) := Id.run do
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let mut found : Std.HashMap (List ℤ) (NVert p.rel p.scan.N) := {}
  for (u, v) in faceStates σ 2000 maxLen do
    if u.length ≤ maxLen then
      for x in staircase p u v do
        if !(x.1 = 0 ∧ x.2.1 = x.2.2) then found := found.insert (vertKey x) x
        -- the neighbor graph is symmetric under (d,b,b') ↦ (-d,b',b); face states come in one orientation
        let m : NVert p.rel p.scan.N := matVert ((fun i => -(x.1 i)), x.2.2, x.2.1)
        if !(m.1 = 0 ∧ m.2.1 = m.2.2) then found := found.insert (vertKey m) m
  return found

/-- Compare staircase candidates with the true seed closure `Z0`. -/
def staircaseReport (p : ParrySourceParam) (maxLen zfuel : Nat) : IO Unit := do
  let began ← IO.monoMsNow
  let some ρ := stageRho p | say s!"STAIR rel={p.rel} stage contraction budget exhausted"
  let edges := edgesOf p
  let O := proposalOracle p
  let cand := staircaseCandidates p maxLen
  say s!"STAIR rel={p.rel} staircase candidates={cand.size} ms={(← IO.monoMsNow) - began}"
  let candArr := cand.toArray.map (·.2)
  -- candidates that are non-empty (the search prunes the rest) and integral
  let live := candArr.filter fun v => !(emptyTest O ρ v.1 || localizedFractionOutside v.1)
  say s!"STAIR rel={p.rel} candidates surviving emptiness/integrality={live.size}"
  let starts : List (NVert p.rel p.scan.N) :=
    (List.finRange p.scan.N).flatMap fun b => (List.finRange p.scan.N).filterMap fun b' =>
      if b == b' then none else some ((fun _ => 0), b, b')
  match nbfsFast edges O ρ localizedFractionOutside zfuel starts with
  | none => say s!"STAIR rel={p.rel} seed closure exceeded fuel {zfuel}"
  | some Z0 =>
    let zkeys : Std.HashSet (List ℤ) := Z0.foldl (fun s v => s.insert (vertKey v)) {}
    let lkeys : Std.HashSet (List ℤ) := live.foldl (fun s v => s.insert (vertKey v)) {}
    let both := live.filter fun v => zkeys.contains (vertKey v)
    let missing := Z0.filter fun v => !(lkeys.contains (vertKey v))
    say s!"STAIR rel={p.rel} |Z0|={Z0.length} candidates-in-Z0={both.size} candidates-not-in-Z0={live.size - both.size} Z0-not-covered={missing.length} ms={(← IO.monoMsNow) - began}"
    let rowsC := inducedRows edges live
    let rowsZ := inducedRows edges Z0.toArray
    let pc := domPerronQuiet rowsC
    let pz := domPerronQuiet rowsZ
    let br := fun (x : Option (PolyQ × ℚ × ℚ)) => x.map fun (_, a, b) => s!"({showQ a},{showQ b}]"
    let verdict := match pc, pz with
      | some a, some b => if agreesWithFace a b then "SAME-PERRON" else "DIFFERENT-PERRON"
      | _, _ => "NO-CYCLE"
    say s!"STAIR rel={p.rel} candidateRoot={br pc} seedClosureRoot={br pz} verdict={verdict}"
    -- exact check of the staircase set itself: closed under the neighbor edges, drift certificate
    match pc with
    | none => pure ()
    | some (pq, lo, hi) =>
      let s := sBelowBeta p.rel (pq, lo, hi)
      let lv := live.toList
      let closedOK := closureOKWithExtraEmpty edges O ρ localizedFractionOutside lv
      let driftOKb := driftOK edges lv (cachedDriftWeightsFast edges lv s 400) s
      say s!"STAIR rel={p.rel} staircase set: closed={closedOK} drift(s={showQ s})={driftOKb}"
    for v in (missing.take 8) do
      say s!"STAIR missing d={(List.finRange p.rel.length).map fun k => showQ (v.1 k)} b={v.2.1.val} b'={v.2.2.val}"

def staircaseFor (rel : List ℤ) (maxLen zfuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say s!"STAIR rel={rel} inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say s!"STAIR rel={rel} outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"STAIR rel={rel} certificate budget exhausted: {n}"
    | .certified C hC => staircaseReport (ParrySourceParam.ofCertified rel inv hi C hC) maxLen zfuel

/-! ## quotient-cut face graph

When `N > n` the Parikh map and the tile-length map differ (a nonzero kernel of `ℤ^N → ℤ^n`).
The quotient face graph cuts two strands where their *tile-length vectors* agree (equal position in
`ℤ[β]`), not where their Parikh vectors agree.  Seeds are all pairs of distinct short words with
equal length vector. -/

def allShortWords (N : ℕ) (L : Nat) : List (List (Fin N)) :=
  (List.range (L + 1)).flatMap fun k =>
    (List.range k).foldl (fun (ws : List (List (Fin N))) _ =>
      ws.flatMap fun w => (List.finRange N).map fun a => a :: w) [[]]

def faceRowsQuotientF (p : ParrySourceParam) (seedLen maxStates maxLen : Nat) : Array (List Nat) × Nat := Id.run do
  let N := p.scan.N
  let σ : Substitution (Fin N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let wd := cachedWeightData p
  let w : Fin N → List ℚ := fun b => (List.finRange p.rel.length).map fun i => (wd.down b).down i
  let phiPrefix := fun (word : List (Fin N)) =>
    (word.foldl (fun (acc : List (List ℚ)) a => acc ++ [List.zipWith (· + ·) acc.getLast! (w a)])
      [List.replicate p.rel.length 0]).toArray
  let phiOf := fun (word : List (Fin N)) => (phiPrefix word).back!
  let irreducible := fun (a b : List (Fin N)) =>
    let pa := phiPrefix a
    let pb := phiPrefix b
    (List.range pa.size).all fun i => i == 0 || i + 1 == pa.size || !(pb.toList.contains pa[i]!)
  let words := allShortWords N seedLen
  let seeds : List (List (Fin N) × List (Fin N)) :=
    (words.flatMap fun a => words.filterMap fun b =>
      if !a.isEmpty && !b.isEmpty && decide ((a.map (·.val)) < (b.map (·.val))) && phiOf a == phiOf b && irreducible a b then some (a, b) else none)
  let mut ids : Std.HashMap (List Nat × List Nat) Nat := {}
  let mut states : Array (List (Fin N) × List (Fin N)) := #[]
  let mut rows : Array (List Nat) := #[]
  for s in seeds do
    if !(ids.contains (keyOf s)) then
      ids := ids.insert (keyOf s) states.size
      states := states.push s; rows := rows.push []
  let mut qi := 0
  while qi < states.size && states.size ≤ maxStates do
    let (u, v) := states[qi]!
    let U := substituteWord σ u
    let V := substituteWord σ v
    if U.length ≤ maxLen && V.length ≤ maxLen then
      let PU := phiPrefix U
      let PV := phiPrefix V
      let posV : Std.HashMap (List ℚ) (List Nat) :=
        (List.range PV.size).foldl (fun m j => m.insert PV[j]! (m.getD PV[j]! [] ++ [j])) {}
      let mut cuts : List (Nat × Nat) := []
      let mut last : Int := -1
      for i in List.range PU.size do
        match (posV.getD PU[i]! []).find? (fun (j : Nat) => decide ((j : Int) > last)) with
        | some j => cuts := cuts ++ [((i : Nat), (j : Nat))]; last := ((j : Nat) : Int)
        | none => pure ()
      let mut r : List Nat := []
      for t in List.range (cuts.length - 1) do
        let (i0, j0) := cuts[t]!
        let (i1, j1) := cuts[t + 1]!
        let cu := (U.drop i0).take (i1 - i0)
        let cv := (V.drop j0).take (j1 - j0)
        if !(cu.length == 1 && cv.length == 1 && cu == cv) then
          let key := keyOf (cu, cv)
          match ids[key]? with
          | some x => r := r ++ [x]
          | none =>
            ids := ids.insert key states.size
            r := r ++ [states.size]
            states := states.push (cu, cv); rows := rows.push []
      rows := rows.set! qi r
    qi := qi + 1
  let mut frontier := states.size - qi
  for j in List.range qi do
    if (substituteWord σ (states[j]!).1).length > maxLen then frontier := frontier + 1
  return (rows, frontier)

def faceRowsQuotient (p : ParrySourceParam) (seedLen maxStates maxLen : Nat) : Array (List Nat) :=
  (faceRowsQuotientF p seedLen maxStates maxLen).1

/-- Exact raw data for a row, cheaply: the face graph's dominant component and the staircase
(true-contact) graph's dominant component, each with member ids, exact integer matrix, equitable
quotient, integer characteristic polynomial and exact algebraic Perron root; then the exact
polynomial gcd of the two. -/
def exactRow (p : ParrySourceParam) (maxLen : Nat) : IO Unit := do
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  say s!"EXACT rel={p.rel} digits={p.scan.digits} N={p.scan.N} wrap={p.scan.wrap}"
  for a in List.finRange p.scan.N do say s!"SIGMA {a.val} -> {showW (σ a)}"
  let faceRows := faceRowsQuiet σ 2000 (maxLen * 8)
  if faceRows.size ≤ 14 then
    say s!"SELFTEST charpoly fast==slow on face graph (n={faceRows.size}): {(graphCharPoly faceRows).normalize.coeffs == (graphCharPolyFast faceRows).normalize.coeffs}"
  let f ← dominantPerron "face(strict)" faceRows
  let qrows := faceRowsQuotient p 3 2000 (maxLen * 8)
  say s!"QUOTIENT-FACE states={qrows.size} edges={qrows.foldl (fun a r => a + r.length) 0} sample rows={(qrows.toList.take 6)}"
  let fq ← dominantPerron "face(quotient)" qrows
  let edges := edgesOf p
  let cand := (staircaseCandidates p maxLen).toArray.map (·.2)
  let O := proposalOracle p
  let some ρ := stageRho p | say "EXACT stage contraction budget exhausted"
  let live := cand.filter fun v => !(emptyTest O ρ v.1 || localizedFractionOutside v.1)
  say s!"EXACT staircase vertices={live.size}"
  for v in live.toList.take 40 do
    say s!"VERTEX d={(List.finRange p.rel.length).map fun k => showQ (v.1 k)} b={v.2.1.val} b'={v.2.2.val}"
  let s ← dominantPerron "staircase" (inducedRows edges live)
  let red := fun (x : Option (PolyQ × ℚ × ℚ)) => match x with | some (q, _, _) => if q.isZero then "CW" else toString (intCoeffs (reducePerronPoly q)) | none => "acyclic"
  say s!"SUMMARY rel={p.rel} N={p.scan.N} n={p.rel.length} strictFace={red f} quotientFace={red fq} staircase={red s} strict=staircase:{red f == red s} quotient=staircase:{red fq == red s}"
  match f, s with
  | some (pf, lo, hi), some (ps, _, _) =>
    (match fq with
     | some (pq, _, _) => if pq.isZero || ps.isZero then pure () else
         let g := reducePerronPoly (polyGcd pq ps)
         say s!"SHARED-QUOTIENT reduced gcd of quotient-face and staircase characteristic polynomials (low->high) {intCoeffs g}"
     | none => pure ())
    if pf.isZero || ps.isZero then say "SHARED (a characteristic polynomial was not computed exactly)"
    else
      let g := reducePerronPoly (polyGcd pf ps)
      say s!"SHARED reduced gcd of the two characteristic polynomials (low->high) {intCoeffs g}; roots of it in the face Perron bracket={rootCount g lo hi}"
  | _, _ => pure ()

def exactFor (rel : List ℤ) (maxLen : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say s!"EXACT rel={rel} inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say s!"EXACT rel={rel} outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"EXACT rel={rel} certificate budget exhausted: {n}"
    | .certified C hC => exactRow (ParrySourceParam.ofCertified rel inv hi C hC) maxLen

/-! ## fine structure under the radius bound

The closure uses an emptiness radius `2ρ` with `ρ = Σ a_k/(1-θ)`, a sloppy upper bound.  Underneath
it: (1) the vertices that survive forever (can reach a cycle) are the real contacts; the rest die
after a finite depth; (2) the true radius `ρ*` is the largest stable coordinate over the real
contacts.  This mode measures both, and re-closes with the tight radius. -/

/-- Vertices from which a cycle is reachable (infinite futures), and the death depth of the rest. -/
def survivors (rows : Array (List Nat)) : Array Bool × Array Nat := Id.run do
  let n := rows.size
  let comps := sccs rows
  let mut alive := Array.replicate n false
  for c in comps do
    let ix : Std.HashSet Nat := c.foldl (fun s v => s.insert v) {}
    if c.any (fun v => (rows[v]!).any fun w => ix.contains w) then
      for v in c do alive := alive.set! v true
  -- backward closure: anything that reaches an alive vertex is alive
  let mut changed := true
  let mut fuel := n + 2
  while changed && fuel > 0 do
    fuel := fuel - 1
    changed := false
    for v in List.range n do
      if !alive[v]! && (rows[v]!).any (fun w => alive[w]!) then
        alive := alive.set! v true; changed := true
  -- death depth: longest forward path among non-alive vertices
  let mut depth := Array.replicate n 0
  changed := true
  fuel := n + 2
  while changed && fuel > 0 do
    fuel := fuel - 1
    changed := false
    for v in List.range n do
      if !alive[v]! then
        let d := (rows[v]!).foldl (fun m w => if alive[w]! then m else max m (depth[w]! + 1)) 0
        if d > depth[v]! then depth := depth.set! v d; changed := true
  return (alive, depth)

/-- The exact tight radius: the largest stable coordinate `±γ_i(d)` over the core vertices, as an
element of `ℚ(β)` (compared with the certified sign oracle, never approximated).  The emptiness
threshold is `2ρ·P'(β)`, so `ρ* = g / (2 P'(β))`. -/
def exactCoreRadius (p : ParrySourceParam) (O : SignOracle p.rel) (core : Array (NVert p.rel p.scan.N)) :
    Option (QV p.rel) := Id.run do
  let mut best : Option (QV p.rel) := none
  for v in core do
    for i in List.finRange p.rel.length do
      let g := gammaNum p.rel v.1 i
      for cand in [g, fun k => -(g k)] do
        match best with
        | none => best := some cand
        | some b => if posTest O (fun k => cand k - b k) then best := some cand
  return best

def fineReport (p : ParrySourceParam) (maxLen zfuel : Nat) : IO Unit := do
  let began ← IO.monoMsNow
  let some ρ := stageRho p | say s!"FINE rel={p.rel} stage contraction budget exhausted"
  let edges := edgesOf p
  let O := proposalOracle p
  let core := (staircaseCandidates p maxLen).toArray.map (·.2)
  let core := core.filter fun v => !(emptyTest O ρ v.1 || localizedFractionOutside v.1)
  let coreKeys : Std.HashSet (List ℤ) := core.foldl (fun s v => s.insert (vertKey v)) {}
  -- tight radius: least ρ' (bisection) with every core vertex non-empty at radius ρ'
  let mut lo : ℚ := 0
  let mut hi : ℚ := ρ
  for _ in List.range 30 do
    let mid := (lo + hi) / 2
    if core.all fun v => !(emptyTest O mid v.1) then hi := mid else lo := mid
  match exactCoreRadius p O core with
  | some g => say s!"FINE exact 2*rho*·P'(beta) as element of Q(beta) (coordinates in the power basis): {(List.finRange p.rel.length).map fun k => showQ (g k)}; P'(beta) = {(List.finRange p.rel.length).map fun k => showQ (derivq p.rel k)}"
  | none => pure ()
  say s!"FINE rel={p.rel} core={core.size} sloppy rho_cert={showQ ρ} tight radius rho* in ({showQ lo}, {showQ hi}] (ratio sloppy/tight = {showQ (ρ / hi)})"
  let starts : List (NVert p.rel p.scan.N) :=
    (List.finRange p.scan.N).flatMap fun b => (List.finRange p.scan.N).filterMap fun b' =>
      if b == b' then none else some ((fun _ => 0), b, b')
  for (label, r) in [("sloppy", ρ), ("tight", hi)] do
    match nbfsFast edges O r localizedFractionOutside zfuel starts with
    | none => say s!"FINE rel={p.rel} {label}: closure exceeded fuel"
    | some Z =>
      let zs := Z.toArray
      let rows := inducedRows edges zs
      let (alive, depth) := survivors rows
      let nAlive := (alive.toList.filter id).length
      let aliveKeys : Std.HashSet (List ℤ) := (List.range zs.size).foldl (fun s i => match zs[i]? with | some z => if alive[i]! then s.insert (vertKey z) else s | none => s) {}
      let coreInZ := core.filter fun v => (zs.any fun z => vertKey z == vertKey v)
      let aliveNotCore := (aliveKeys.toList.filter fun k => !(coreKeys.contains k)).length
      let coreNotAlive := (core.filter fun v => !(aliveKeys.contains (vertKey v))).size
      let maxDeath := (List.range zs.size).foldl (fun m i => if alive[i]! then m else max m depth[i]!) 0
      let deadCount := zs.size - nAlive
      say s!"FINE rel={p.rel} {label} radius: |Z|={zs.size} survivors(can reach a cycle)={nAlive} dead-end={deadCount} max death depth={maxDeath} core-in-Z={coreInZ.size}/{core.size} survivors-not-core={aliveNotCore} core-not-survivor={coreNotAlive} ms={(← IO.monoMsNow) - began}"

def fineFor (rel : List ℤ) (maxLen zfuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say s!"FINE rel={rel} inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say s!"FINE rel={rel} outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"FINE rel={rel} certificate budget exhausted: {n}"
    | .certified C hC => fineReport (ParrySourceParam.ofCertified rel inv hi C hC) maxLen zfuel

def showV {rel : List ℤ} {N : ℕ} (v : NVert rel N) : String :=
  s!"d={(List.finRange rel.length).map fun k => showQ (v.1 k)} b={v.2.1.val} b'={v.2.2.val}"

def dumpReport (p : ParrySourceParam) (maxLen zfuel : Nat) : IO Unit := do
  let some ρ := stageRho p | say "DUMP stage contraction budget exhausted"
  let edges := edgesOf p
  let O := proposalOracle p
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  for a in List.finRange p.scan.N do say s!"SIGMA {a.val} -> {showW (σ a)}"
  for e in edges do say s!"EDGE letter={e.letter.val} parent={e.parent.val} digit={(List.finRange p.rel.length).map fun k => showQ (e.digit k)}"
  let states := faceStates σ 600 maxLen
  for s in states.toList.take 12 do say s!"FACESTATE u={showW s.1} v={showW s.2}"
  let core := (staircaseCandidates p maxLen).toArray.map (·.2)
  let live := core.filter fun v => !(emptyTest O ρ v.1 || localizedFractionOutside v.1)
  let rowsC := inducedRows edges live
  let (aliveC, _) := survivors rowsC
  for i in List.range live.size do
    match live[i]? with
    | some v => say s!"CORE {showV v} survives={aliveC[i]!} targets={rowsC[i]!}"
    | none => pure ()
  let starts : List (NVert p.rel p.scan.N) :=
    (List.finRange p.scan.N).flatMap fun b => (List.finRange p.scan.N).filterMap fun b' =>
      if b == b' then none else some ((fun _ => 0), b, b')
  match nbfsFast edges O ρ localizedFractionOutside zfuel starts with
  | none => say "DUMP seed closure exceeded fuel"
  | some Z =>
    let zs := Z.toArray
    let rowsZ := inducedRows edges zs
    let (aliveZ, _) := survivors rowsZ
    for i in List.range zs.size do
      match zs[i]? with
      | some v => if aliveZ[i]! then say s!"SEEDSURVIVOR {showV v} targets={rowsZ[i]!.map fun j => (match zs[j]? with | some w => showV w | none => "?")}"
      | none => pure ()

def dumpFor (rel : List ℤ) (maxLen zfuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => dumpReport (ParrySourceParam.ofCertified rel inv hi C hC) maxLen zfuel

/-- How the proved radius bound `ρ(K') = Σ_{k<K'} a_k / (1 - θ_{K'})` behaves as the horizon `K'`
grows, against the tight radius `ρ*` of the real contacts.  Every `θ_{K'} < 1` gives a valid bound
(`Σ a + θρ ≤ ρ`), and the bound decreases toward the true tile radius. -/
def radiusReport (p : ParrySourceParam) (maxLen extra : Nat) : IO Unit := do
  let some ρ0 := stageRho p | say "RADIUS stage contraction budget exhausted"
  let edges := edgesOf p
  let O := proposalOracle p
  let core := (staircaseCandidates p maxLen).toArray.map (·.2)
  let core := core.filter fun v => !(emptyTest O ρ0 v.1 || localizedFractionOutside v.1)
  let mut lo : ℚ := 0
  let mut hi : ℚ := ρ0
  for _ in List.range 40 do
    let mid := (lo + hi) / 2
    if core.all fun v => !(emptyTest O mid v.1) then hi := mid else lo := mid
  say s!"RADIUS rel={p.rel} tight core radius rho* in ({showQ lo}, {showQ hi}]"
  for kk in List.range (40 + extra) do
    let K := kk + 1
    let bnd := matrixDataFn (bndMatrixData O K)
    let theta := ((List.finRange p.rel.length).map fun i =>
      ((List.finRange p.rel.length).map fun j => bnd i j).sum).foldl max 0
    if theta < 1 && (K ≤ 40 || K % 4 == 0) then
      let asum := ((List.range K).map (digitBound O edges)).sum
      let bound := asum / (1 - theta)
      -- does this bound already contain the core?
      let ok := core.all fun v => !(emptyTest O bound v.1)
      say s!"RADIUS rel={p.rel} K'={K} theta={showQ theta} sum_a={showQ asum} bound rho(K')={showQ bound} core non-empty at this radius={ok} bound/rho*={showQ (bound / hi)}"

def radiusFor (rel : List ℤ) (maxLen extra : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => radiusReport (ParrySourceParam.ofCertified rel inv hi C hC) maxLen extra

/-! ## the intertwining identity between the neighbor core graph and the face graph

`R(v, x) = 1` when the neighbor vertex `v` is a staircase alignment of the face state `x`.  The
claim to check, exactly, on the finite objects: `A_N R = R A_F^T`, i.e. for every core vertex `v` and
every face state `x'`,

  #{ neighbor edges v → t with t aligned in x' } = Σ_x R(v,x) · #{ components of σ(x') equal to x }.

If it holds, a positive supersolution `u_F` of `A_F^T` (`A_F^T u_F ≤ s u_F`) transports to the
supersolution `R u_F` of `A_N`, and the neighbor bound follows from the face bound without any
geometry. -/

def intertwineCheck (p : ParrySourceParam) (maxLen : Nat) : IO Unit := do
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let edges := edgesOf p
  let O := proposalOracle p
  let some ρ := stageRho p | say "INTER stage contraction budget exhausted"
  let base := faceStates σ 600 maxLen
  -- close under the swap (u,v) ↦ (v,u)
  let mut ids : Std.HashMap (List Nat × List Nat) Nat := {}
  let mut states : Array (List (Fin p.scan.N) × List (Fin p.scan.N)) := #[]
  for s in base.toList ++ base.toList.map (fun s => (s.2, s.1)) do
    if !(ids.contains (keyOf s)) then
      ids := ids.insert (keyOf s) states.size
      states := states.push s
  -- face adjacency with multiplicity
  let AF : Array (List Nat) := states.map fun s =>
    if (substituteWord σ s.1).length > maxLen then []
    else (childrenFast σ s).filterMap fun c =>
      if c.1.length == 1 && c.1 == c.2 then none else ids[keyOf c]?
  -- membership: vertex keys aligned in each state
  let mem : Array (Std.HashMap (List ℤ) Nat) := states.map fun s =>
    (staircase p s.1 s.2).foldl (fun h x => h.insert (vertKey x) (h.getD (vertKey x) 0 + 1)) {}
  -- the core vertices (live alignments)
  let mut coreMap : Std.HashMap (List ℤ) (NVert p.rel p.scan.N) := {}
  for (u, v) in states.toList do
    if u.length ≤ maxLen then
      for x in staircase p u v do
        if !(x.1 = 0 ∧ x.2.1 = x.2.2) && !(emptyTest O ρ x.1 || localizedFractionOutside x.1) then
          coreMap := coreMap.insert (vertKey x) x
  let core := coreMap.toArray.map (·.2)
  say s!"INTER rel={p.rel} face states(with swaps)={states.size} core vertices={core.size}"
  let mut checked := 0
  let mut bad := 0
  for v in core.toList do
    -- neighbor targets of v inside the core
    let tg := (nTargets edges v).filterMap fun t => coreMap[vertKey (matVert t)]?
    for xp in List.range states.size do
      let lhs := tg.foldl (fun a t => a + (mem[xp]!).getD (vertKey t) 0) 0
      let rhs := (AF[xp]!).foldl (fun a x => a + (mem[x]!).getD (vertKey v) 0) 0
      checked := checked + 1
      if lhs != rhs then
        bad := bad + 1
        if bad ≤ 12 then
          say s!"INTER mismatch v={showV v} state x'={showW states[xp]!.1}|{showW states[xp]!.2} lhs(neighbor edges into x')={lhs} rhs(face edges x'->x with v aligned in x)={rhs}"
  say s!"INTER rel={p.rel} pairs checked={checked} mismatches={bad} {if bad == 0 then "INTERTWINING HOLDS EXACTLY" else "INTERTWINING FAILS"}"

def intertwineFor (rel : List ℤ) (maxLen : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => intertwineCheck (ParrySourceParam.ofCertified rel inv hi C hC) maxLen

/-- Face graph truncated at word length `cap`: size of the dominant component and its exact Perron
bracket, for a doubling sequence of caps.  A root that keeps rising with the cap means the
component is still growing (truncation), not converged. -/
def faceCapSweep (p : ParrySourceParam) (caps : List Nat) : IO Unit := do
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  for cap in caps do
    let (rows, frontier) := faceRowsQuietF σ 20000 cap
    let comps := sccs rows
    let big := comps.foldl (fun m c => max m c.size) 0
    match domPerronQuiet rows with
    | none => say s!"CAP rel={p.rel} cap={cap} states={rows.size} unexpanded frontier={frontier} acyclic"
    | some (q, lo, hi) =>
      say s!"CAP rel={p.rel} cap={cap} states={rows.size} unexpanded frontier={frontier} largest SCC={big} {if q.isZero then "CW" else "charpoly degree " ++ toString (intCoeffs (reducePerronPoly q)).length} root in ({showQ lo}, {showQ hi}]"

def faceCapFor (rel : List ℤ) (caps : List Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => faceCapSweep (ParrySourceParam.ofCertified rel inv hi C hC) caps

/-- Breadth-first generations of the (uncapped up to `maxLen`) strict face graph: per generation the
number of new states and the longest word, so the shape of the depth can be read off. -/
def depthSweep (p : ParrySourceParam) (maxStates maxLen : Nat) : IO Unit := do
  let N := p.scan.N
  let σ : Substitution (Fin N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let letters := List.finRange N
  let seeds : List (List (Fin N) × List (Fin N)) :=
    (letters.flatMap fun i => (letters.filter (fun j => i.val < j.val)).map fun j => ([i, j], [j, i]))
  let mut ids : Std.HashMap (List Nat × List Nat) Nat := {}
  let mut states : Array (List (Fin N) × List (Fin N)) := #[]
  let mut depth : Array Nat := #[]
  for s in seeds do
    ids := ids.insert (keyOf s) states.size
    states := states.push s; depth := depth.push 0
  let mut qi := 0
  let mut frontier := 0
  while qi < states.size && states.size ≤ maxStates do
    let (u, v) := states[qi]!
    if (substituteWord σ u).length ≤ maxLen then
      for c in childrenFast σ (u, v) do
        if !(c.1.length == 1 && c.1 == c.2) then
          let key := keyOf c
          if !(ids.contains key) then
            ids := ids.insert key states.size
            states := states.push c; depth := depth.push (depth[qi]! + 1)
    else frontier := frontier + 1
    qi := qi + 1
  let closed := qi == states.size && frontier == 0
  if !closed then
    say s!"SKIP rel={p.rel} budget (states {maxStates}, word length {maxLen}) reached with {states.size} states, unexpanded {frontier + (states.size - qi)}; not computed"
    return
  let D := depth.foldl max 0
  say s!"DEPTH rel={p.rel} N={p.scan.N} states={states.size} closed={closed} frontier={frontier + (states.size - qi)} generations={D + 1}"
  for g in List.range (D + 1) do
    let idx := (List.range states.size).filter fun i => depth[i]! == g
    let lens := idx.map fun i => (states[i]!).1.length
    say s!"DEPTH rel={p.rel} gen={g} new={idx.length} maxlen={lens.foldl max 0} minlen={lens.foldl min (lens.headD 0)}"

def depthFor (rel : List ℤ) (maxStates maxLen : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => depthSweep (ParrySourceParam.ofCertified rel inv hi C hC) maxStates maxLen

/-- Dimension of the ℚ-span of a list of sparse vectors. -/
def spanDim (vs : List SVec) : Nat :=
  (vs.zipIdx.foldl (fun (E : Elim) (v, i) => (E.add i v).1) { name := "d" }).piv.size

def rankRelCore {N : ℕ} (rel : List ℤ) (σ : Substitution (Fin N)) (maxStates maxLen : Nat) : IO Unit := do
  let states := faceStates σ maxStates maxLen
  let some _ := some states | return
  -- rows: child ids, coincidence letters
  let ids : Std.HashMap (List Nat × List Nat) Nat :=
    states.zipIdx.foldl (fun m (s, i) => m.insert (keyOf s) i) {}
  let mut Et : Elim := { name := "trans" }
  let mut rels : List SVec := []
  let mut Phi : List SVec := []
  let mut Gam : List SVec := []
  let mut complete := true
  let mut rowsInfo : Array (SVec × SVec × SVec) := #[]   -- (P(u), C, trow)
  for i in List.range states.size do
    let (u, v) := states[i]!
    let kids := childrenFast σ (u, v)
    let mut trow : SVec := {}
    let mut cvec : SVec := {}
    for c in kids do
      if c.1.length == 1 && c.1 == c.2 then
        for a in c.1 do cvec := cvec.insert a.val (cvec.getD a.val 0 + 1)
      else match ids[keyOf c]? with
        | some x => trow := trow.insert x (trow.getD x 0 + 1)
        | none => complete := false
    rowsInfo := rowsInfo.push (parikhVec u, cvec, trow)
  for i in List.range states.size do
    let (_, _, trow) := rowsInfo[i]!
    let (E', _) := Et.add i trow
    if E'.piv.size == Et.piv.size then
      -- dependent: recover the relation by re-adding (combo is inside Elim.add's message); recompute
      pure ()
    Et := E'
  -- relations: recompute through a fresh elimination, keeping combos
  let mut E2 : Elim := { name := "trans" }
  for i in List.range states.size do
    let (_, _, trow) := rowsInfo[i]!
    let mut v := trow
    let mut combo : SVec := ({} : SVec).insert i 1
    let mut fuel := E2.piv.size + 2
    while fuel > 0 do
      fuel := fuel - 1
      match svecMinKey v with
      | none => break
      | some c =>
        match E2.piv.find? (·.1 == c) with
        | none => break
        | some (_, pv, pc) =>
          let f := v.getD c 0 / pv.getD c 1
          v := svecAxpy f pv v
          combo := svecAxpy f pc combo
    match svecMinKey v with
    | some c => E2 := { E2 with piv := E2.piv.push (c, v, combo) }
    | none =>
      rels := combo :: rels
      let mut ph : SVec := {}
      let mut gm : SVec := {}
      for (x, a) in combo.toList do
        let (pu, cv, _) := rowsInfo[x]!
        ph := svecAxpy (-a) pu ph
        gm := svecAxpy (-a) cv gm
      Phi := ph :: Phi
      Gam := gm :: Gam
  let dK := rels.length
  let dPhi := spanDim Phi
  let dGam := spanDim Gam
  let dSum := spanDim (Phi ++ Gam)
  let vecsB : List SVec := (rowsInfo.toList.map fun (pu, _, _) => pu) ++ (rowsInfo.toList.map fun (_, cv, _) => cv)
  let dimB := spanDim vecsB
  let dimBst := spanDim (rowsInfo.toList.map fun (pu, _, _) => pu)
  say s!"SPAN rel={rel} N={N} dim of Parikh span of states={dimBst}; with coincidence letters={dimB} (this span is closed under the substitution matrix)"
  say s!"RANKREL rel={rel} N={N} states={states.size} complete={complete} rank(A)={E2.piv.size} dim K={dK} dim Phi(K)={dPhi} dim Gamma(K)={dGam} dim(Phi(K)+Gamma(K))={dSum} invariant={decide (dSum = dPhi)}"
  for (r, ph) in (rels.reverse.zip Phi.reverse).take 6 do
    let den := r.fold (fun a _ x => Nat.lcm a x.den) 1
    say s!"RANKREL rel={rel} relation support={r.size} Phi={(List.range N).map fun k => showQ (ph.getD k 0)}"


def canonCore {N : ℕ} (rel : List ℤ) (mirror : Bool) (σ : Substitution (Fin N)) (maxStates maxLen : Nat) : IO Unit := do
  let states := faceStates σ maxStates maxLen
  let ids : Std.HashMap (List Nat × List Nat) Nat :=
    states.zipIdx.foldl (fun m (s, i) => m.insert (keyOf s) i) {}
  -- per state: ordered children as (some id | none for coincidence, length)
  let kids : Array (List (Option Nat × Nat)) := states.map fun (u, v) =>
    (childrenFast σ (u, v)).map fun c =>
      if c.1.length == 1 && c.1 == c.2 then (none, 1) else (ids[keyOf c]?, c.1.length)
  let mut rk : Array (Option Nat) := Array.replicate states.size none
  for _ in List.range (states.size + 2) do
    for i in List.range states.size do
      let ks := kids[i]!
      if rk[i]!.isNone then
        if ks.any (fun (c, _) => c.isNone) then rk := rk.set! i (some 0)
        else
          let rs : List Nat := ks.filterMap fun (c, _) => c.bind fun x => rk[x]!
          match rs.min? with
          | some m => rk := rk.set! i (some (m + 1))
          | none => pure ()
  let maxR := rk.foldl (fun m r => max m (r.getD 0)) 0
  let unresolved := (rk.toList.filter Option.isNone).length
  -- candidate rules
  let good := fun (i : Nat) (j : Nat) =>   -- is child index j of state i of rank rank(i)-1 (or a coincidence)
    match rk[i]!, (kids[i]!)[j]? with
    | some 0, some (none, _) => true
    | some r, some (some x, _) => r > 0 && rk[x]! == some (r - 1)
    | _, _ => false
  let mut cFirst := 0
  let mut cLast := 0
  let mut cShort := 0
  let mut cLong := 0
  let mut tot := 0
  let mut uniqueChoice := 0
  for i in List.range states.size do
    let ks := kids[i]!
    if ks.length > 0 && rk[i]!.isSome then
      tot := tot + 1
      let idx := List.range ks.length
      let goodIdx := idx.filter (good i)
      if goodIdx.length == 1 then uniqueChoice := uniqueChoice + 1
      if good i 0 then cFirst := cFirst + 1
      else if cFirst + tot < 400 then
        let (u, v) := states[i]!
        say s!"CANONFAIL mirror={mirror} rel={rel} state u={showW u} v={showW v} rank={rk[i]!} children(rank,len)={ks.map fun (c, l) => (c.bind fun x => rk[x]!, l)}"
      if good i (ks.length - 1) then cLast := cLast + 1
      let lens : List Nat := ks.map (·.2)
      let mn := lens.foldl min (lens.headD 0)
      let mx := lens.foldl max 0
      if idx.any (fun j => good i j && lens[j]! == mn) then cShort := cShort + 1
      if idx.any (fun j => good i j && lens[j]! == mx) then cLong := cLong + 1
  let hd := fun (i : Nat) => match (kids[i]!).head? with | some (none, _) => true | _ => false
  let tl := fun (i : Nat) => match (kids[i]!).getLast? with | some (none, _) => true | _ => false
  let nH := ((List.range states.size).filter hd).length
  let nT := ((List.range states.size).filter tl).length
  let nHT := ((List.range states.size).filter fun i => hd i && tl i).length
  let nAny := ((List.range states.size).filter fun i => (kids[i]!).any fun (c, _) => c.isNone).length
  say s!"ENDS mirror={mirror} rel={rel} states={states.size} head-coincidence={nH} tail-coincidence={nT} both={nHT} some-coincidence={nAny}"
  say s!"CANON mirror={mirror} rel={rel} states={states.size} maxRank={maxR} unresolved={unresolved} ranked-with-children={tot}: first-child-ok={cFirst} last-child-ok={cLast} a-shortest-ok={cShort} a-longest-ok={cLong} exactly-one-good-child={uniqueChoice}"


/-- Relations among the face states' child rows, read against the Parikh map.
`Φ(a) = Σ a_x P(u_x)`, `Γ(a) = Σ a_x C_x` (C_x = Parikh of the coincidence letters among x's children);
the substitution gives `M Φ(a) = (a A)Φ + Γ(a)`, so for a left-kernel relation `a A = 0` we get `M Φ(a) = Γ(a)`.
Reports the dimensions of the left kernel K, Φ(K), Γ(K) and Φ(K)+Γ(K): if Γ(K) ⊆ Φ(K) the space Φ(K) is
M-invariant and the irreducibility of M forces it to be 0 or everything. -/
def rankRelFor (rel : List ℤ) (maxStates maxLen : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC =>
      let p := ParrySourceParam.ofCertified rel inv hi C hC
      let N := p.scan.N
      let σ : Substitution (Fin N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
      rankRelCore rel σ maxStates maxLen

/-- Rank of every state of the closed face graph (project rank: 0 if some child is a coincidence,
else 1 + the least rank of a child), computed by iteration to the fixpoint; then which simple rules
always pick a child of rank `rank - 1`. -/
def canonFor (rel : List ℤ) (maxStates maxLen : Nat) (mirror : Bool := false) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC =>
      let p := ParrySourceParam.ofCertified rel inv hi C hC
      let N := p.scan.N
      let σ : Substitution (Fin N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
      let σ : Substitution (Fin N) := if mirror then (fun a => (σ a).reverse) else σ
      canonCore rel mirror σ maxStates maxLen

/-- The same end-of-coincidence / canonical-child test for an arbitrary substitution given by its
images, and for its mirror (every image reversed). -/
def canonSubFor (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  let σt : Substitution (Fin N) := (tabulateSubS σ).f
  let lbl : List ℤ := images.map fun w => (w.length : ℤ)
  canonCore lbl false σt maxStates maxLen
  canonCore lbl true (fun a => (σt a).reverse) maxStates maxLen

/-- The relation/Parikh-image test for an arbitrary substitution given by its images. -/
def rankRelSubFor (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  rankRelCore (images.map fun w => (w.length : ℤ)) (tabulateSubS σ).f maxStates maxLen

def allNatWords (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (allNatWords N k).flatMap fun w => (List.range N).map fun d => d :: w

/-- Integer characteristic polynomial (low→high) of the incidence matrix of the images. -/
def imagesCharPoly (images : List (List Nat)) : List ℤ :=
  intCoeffs (graphCharPolyFast ((images.map id).toArray))

/-- Exact reducibility over ℚ for degree ≤ 3 (monic): none, a rational root, or a square discriminant. -/
def reducibleSmall (c : List ℤ) : Option Bool :=
  match c with
  | [c0, c1, 1] => some (let d := c1 * c1 - 4 * c0; d ≥ 0 && (Int.sqrt d) * (Int.sqrt d) == d)
  | [c0, c1, c2, 1] =>
    if c0 == 0 then some true else
    some (((List.range (c0.natAbs + 1)).filter (fun k => k > 0 && c0.natAbs % k == 0)).any fun k =>
      [(k : ℤ), -(k : ℤ)].any fun r => r ^ 3 + c2 * r ^ 2 + c1 * r + c0 == 0)
  | [c0, 1] => some false
  | _ => none

/-- Exact Pisot test for two letters: monic `x² + c1 x + c0` has one root > 1 and the other in (−1, 1). -/
def pisot2 (c : List ℤ) : Option Bool :=
  match c with
  | [c0, c1, 1] => some (1 + c1 + c0 < 0 && 1 - c1 + c0 > 0)
  | _ => none

/-- All permutations of `0..N-1` as lists. -/
def allPerms (N : Nat) : List (List Nat) :=
  (allNatWords N N).filter fun w => (List.range N).all fun a => w.contains a

/-- Non-identity letter permutations `τ` with `σ ∘ τ = τ ∘ σ` (apply `τ` letterwise to the image). -/
def letterAutomorphisms (images : List (List Nat)) : List (List Nat) :=
  (allPerms images.length).filter fun τ =>
    τ != List.range images.length &&
    (List.range images.length).all fun a =>
      (images[τ[a]!]!) == ((images[a]!).map fun x => τ[x]!)

/-- Face graph of `σ` within a budget: (states, closed?, unresolved states under the existential rank, max rank). -/
def resolveStats {N : ℕ} (σ : Substitution (Fin N)) (maxStates maxLen : Nat) : Nat × Bool × Nat × Nat := Id.run do
  let states := faceStates σ maxStates maxLen
  let ids : Std.HashMap (List Nat × List Nat) Nat :=
    states.zipIdx.foldl (fun m (s, i) => m.insert (keyOf s) i) {}
  let mut closed : Bool := decide (states.size ≤ maxStates)
  let kids : Array (List (Option Nat)) := states.map fun (u, v) =>
    if (substituteWord σ u).length > maxLen then [some states.size] else
    (childrenFast σ (u, v)).map fun c =>
      if c.1.length == 1 && c.1 == c.2 then none else (ids[keyOf c]?)
  for ks in kids do
    if ks.any (fun c => match c with | some x => x ≥ states.size | none => false) then closed := false
  let mut rk : Array (Option Nat) := Array.replicate states.size none
  for _ in List.range (states.size + 2) do
    for i in List.range states.size do
      if rk[i]!.isNone then
        let ks := kids[i]!
        if ks.any Option.isNone then rk := rk.set! i (some 0)
        else
          let rs : List Nat := ks.filterMap fun c => c.bind fun x => (rk[x]?).bind id
          match rs.min? with
          | some m => rk := rk.set! i (some (m + 1))
          | none => pure ()
  let unresolved := (rk.toList.filter Option.isNone).length
  return (states.size, closed, unresolved, rk.foldl (fun m r => max m (r.getD 0)) 0)

/-- Primitive incidence matrix (some power positive). -/
def primitiveImages (images : List (List Nat)) : Bool := Id.run do
  let N := images.length
  let M : Array (Array Nat) := (Array.range N).map fun i => (Array.range N).map fun j =>
    ((images[j]!).filter (fun x => x == i)).length   -- column j = Parikh of image j
  let mut P := M
  for _ in List.range (N * N + 2) do
    if P.all (fun r => r.all (· > 0)) then return true
    P := (Array.range N).map fun i => (Array.range N).map fun j =>
      (List.range N).foldl (fun s k => s + (P[i]!)[k]! * (M[k]!)[j]!) 0
  return P.all (fun r => r.all (· > 0))

/-- All words over `{0..N-1}` of length `1..L`. -/
def wordsUpTo (N L : Nat) : List (List Nat) :=
  (List.range L).flatMap fun l => (allNatWords N (l + 1))

/-- Scan every substitution with the given number of letters and image lengths ≤ L; report those whose
face graph, within the budget, leaves a state without a coincidence. -/
def scanFor (N L maxStates maxLen : Nat) : IO Unit := do
  let ws := wordsUpTo N L
  let mut total := 0
  let mut bad := 0
  let mut open_ := 0
  let mut openPisot := 0
  let mut openNon := 0
  let mut openIrr := 0
  let mut closedPisot := 0
  let mut closedNon := 0
  let tuples : List (List (List Nat)) := (List.range N).foldl (fun acc _ => acc.flatMap fun t => ws.map fun w => t ++ [w]) [[]]
  for images in tuples do
    if primitiveImages images then
      total := total + 1
      let σ : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
        if h : x < N then some ⟨x, h⟩ else none
      let (s, closed, unres, mr) := resolveStats (tabulateSubS σ).f maxStates maxLen
      if !closed then
        open_ := open_ + 1
        let cp := imagesCharPoly images
        if pisot2 cp == some true then openPisot := openPisot + 1
        if pisot2 cp == some false then openNon := openNon + 1
        if reducibleSmall cp == some false then openIrr := openIrr + 1
      else
        let cp := imagesCharPoly images
        if pisot2 cp == some true then closedPisot := closedPisot + 1
        if pisot2 cp == some false then closedNon := closedNon + 1
      if !closed then pure ()
      else if unres > 0 then
        bad := bad + 1
        let cp := imagesCharPoly images
        say s!"SCAN-UNRESOLVED images={images} charpoly={cp} reducible={reducibleSmall cp} pisot2={pisot2 cp} automorphisms={letterAutomorphisms images} states={s} unresolved={unres} maxRank={mr}"
  say s!"SCAN N={N} L={L} primitive={total} unresolved-closed={bad} not-closed-within-budget={open_}"
  if N == 2 then say s!"SCAN2 not-closed: pisot={openPisot} non-pisot={openNon} irreducible={openIrr}; closed: pisot={closedPisot} non-pisot={closedNon}"

/-- Distinct arrangements of a multiset of letters (counts per letter). -/
def multisetPerms (counts : List Nat) : List (List Nat) :=
  let total := counts.foldl (· + ·) 0
  match total with
  | 0 => [[]]
  | _ => Id.run do
    let rec go (fuel : Nat) (cs : List Nat) : List (List Nat) :=
      match fuel with
      | 0 => [[]]
      | fuel + 1 =>
        if cs.all (· == 0) then [[]] else
        (List.range cs.length).flatMap fun a =>
          if cs[a]! > 0 then (go fuel (cs.set a (cs[a]! - 1))).map (a :: ·) else []
    return go (total + 1) counts

/-- For ONE incidence matrix (image Parikh vectors), all arrangements of every image; report which
arrangements leave a state without a coincidence (existential project rank). -/
def arrangementsFor (cols : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := cols.length
  let perms := cols.map multisetPerms
  let tuples : List (List (List Nat)) := perms.foldl (fun acc ps => acc.flatMap fun t => ps.map fun w => t ++ [w]) [[]]
  let mut ok := 0
  let mut bad := 0
  let mut open_ := 0
  for images in tuples do
    let σ : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
      if h : x < N then some ⟨x, h⟩ else none
    if primitiveImages images then
      let (s, closed, unres, mr) := resolveStats (tabulateSubS σ).f maxStates maxLen
      if !closed then open_ := open_ + 1
      else if unres > 0 then
        bad := bad + 1
        say s!"ARR-UNRESOLVED images={images} states={s} unresolved={unres}"
      else
        ok := ok + 1
        say s!"ARR-RESOLVED images={images} states={s} maxRank={mr}"
  say s!"ARR cols={cols} charpoly={imagesCharPoly (cols.map fun c => (c.zipIdx.flatMap fun (k, i) => List.replicate k i))} arrangements={tuples.length} resolved={ok} unresolved={bad} not-closed={open_}"

/-- For a monic integer cubic (low→high): `some d` if it factors as (x - r)(x^2 + p x + q) with the
quadratic irreducible over ℚ, giving the pair (r, quadratic); otherwise none. -/
def cubicLinearTimesQuadratic (c : List ℤ) : Option (ℤ × ℤ × ℤ) :=
  match c with
  | [c0, c1, c2, 1] =>
    let cands : List ℤ := if c0 == 0 then [0] else
      ((List.range (c0.natAbs + 1)).filter (fun k => k > 0 && c0.natAbs % k == 0)).flatMap fun k => [(k : ℤ), -(k : ℤ)]
    (cands.filter fun r => r ^ 3 + c2 * r ^ 2 + c1 * r + c0 == 0).findSome? fun r =>
      -- x^3 + c2 x^2 + c1 x + c0 = (x - r)(x^2 + p x + q): p = c2 + r, q = c1 + r p
      let p := c2 + r
      let q := c1 + r * p
      let d := p * p - 4 * q
      if d < 0 || (Int.sqrt d) * (Int.sqrt d) != d then some (r, p, q) else none
  | _ => none

/-- 3-letter substitutions (image length ≤ L) whose incidence polynomial is linear × irreducible
quadratic: how many are primitive, closed, resolved. -/
def scanQuadFor (L maxStates maxLen : Nat) : IO Unit := do
  let N := 3
  let ws := wordsUpTo N L
  let tuples : List (List (List Nat)) := (List.range N).foldl (fun acc _ => acc.flatMap fun t => ws.map fun w => t ++ [w]) [[]]
  let mut n := 0
  let mut closedN := 0
  let mut bad := 0
  let mut open_ := 0
  for images in tuples do
    let cp := imagesCharPoly images
    if (cubicLinearTimesQuadratic cp).isSome && primitiveImages images then
      n := n + 1
      let σ : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
        if h : x < N then some ⟨x, h⟩ else none
      let (s, closed, unres, _) := resolveStats (tabulateSubS σ).f maxStates maxLen
      if !closed then open_ := open_ + 1
      else
        closedN := closedN + 1
        if unres > 0 then
          bad := bad + 1
          say s!"QUAD-UNRESOLVED images={images} charpoly={cp} factors={cubicLinearTimesQuadratic cp} automorphisms={letterAutomorphisms images} states={s} unresolved={unres}"
  say s!"QUAD N=3 L={L}: linear x irreducible-quadratic primitive={n} closed={closedN} unresolved={bad} not-closed={open_}"

/-- Rank and covolume of the lattice generated by integer vectors (Euclidean row reduction):
`(rank, product of pivot magnitudes)`; the product is the index in `Z^rank` of the saturation only when
the vectors have full rank in the ambient coordinates. -/
def latticeRankIndex (vecs : List (Array Int)) (dim : Nat) : Nat × Nat := Id.run do
  let mut rows : Array (Array Int) := vecs.toArray.filter fun v => v.any (· != 0)
  let mut rank := 0
  let mut prod := 1
  for c in List.range dim do
    -- reduce column c among rows[rank..]
    let mut go := true
    let mut fuel := 100000
    while go && fuel > 0 do
      fuel := fuel - 1
      let cand := ((List.range (rows.size - rank)).map (fun k => k + rank)).filter (fun i => (rows[i]!)[c]! != 0)
      match cand with
      | [] => go := false
      | [i] =>
        -- bring to position `rank`
        let tmp := rows[rank]!
        rows := rows.set! rank rows[i]!
        rows := rows.set! i tmp
        prod := prod * ((rows[rank]!)[c]!).natAbs
        rank := rank + 1
        go := false
      | _ =>
        let i0 := cand.foldl (fun b i => if ((rows[i]!)[c]!).natAbs < ((rows[b]!)[c]!).natAbs then i else b) cand.head!
        for i in cand do
          if i != i0 then
            let q := (rows[i]!)[c]! / (rows[i0]!)[c]!
            rows := rows.set! i (Array.zipWith (fun a b => a - q * b) (rows[i]!) (rows[i0]!))
  return (rank, prod)

/-- Prefix-difference vectors at the interior cuts of a pair, in the first `N-1` coordinates. -/
def cutDeltas {N : ℕ} (u v : List (Fin N)) : List (Array Int) := Id.run do
  let mut d : Array Int := Array.replicate N 0
  let mut out : List (Array Int) := []
  for (a, b) in u.zip v do
    d := d.set! a.val (d[a.val]! + 1)
    d := d.set! b.val (d[b.val]! - 1)
    out := (d.extract 0 (N - 1)) :: out
  return out

/-- Lattices of prefix differences: over all face states, over the states with a route to a coincidence,
and over the unresolved states. -/
def lattFor (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  let σ := (tabulateSubS σ0).f
  let states := faceStates σ maxStates maxLen
  let ids : Std.HashMap (List Nat × List Nat) Nat :=
    states.zipIdx.foldl (fun m (s, i) => m.insert (keyOf s) i) {}
  let kids : Array (List (Option Nat)) := states.map fun (u, v) =>
    (childrenFast σ (u, v)).map fun c =>
      if c.1.length == 1 && c.1 == c.2 then none else (ids[keyOf c]?)
  let mut rk : Array (Option Nat) := Array.replicate states.size none
  for _ in List.range (states.size + 2) do
    for i in List.range states.size do
      if rk[i]!.isNone then
        let ks := kids[i]!
        if ks.any Option.isNone then rk := rk.set! i (some 0)
        else
          let rs : List Nat := ks.filterMap fun c => c.bind fun x => (rk[x]?).bind id
          match rs.min? with
          | some m => rk := rk.set! i (some (m + 1))
          | none => pure ()
  let sel := fun (p : Option Nat → Bool) =>
    (List.range states.size).filter (fun i => p rk[i]!) |>.flatMap fun i => cutDeltas (states[i]!).1 (states[i]!).2
  let dAll := sel (fun _ => true)
  let dRes := sel (fun r => r.isSome)
  let dUn := sel (fun r => r.isNone)
  let nUn := (rk.toList.filter Option.isNone).length
  let (r1, i1) := latticeRankIndex dAll (N - 1)
  let (r2, i2) := latticeRankIndex dRes (N - 1)
  let (r3, i3) := latticeRankIndex dUn (N - 1)
  say s!"LATT images={images} states={states.size} unresolved={nUn} | lattice of prefix differences (first N-1 coords, ambient Z^{N-1}): all rank={r1} index={i1}; resolved rank={r2} index={i2}; unresolved rank={r3} index={i3}"

def dumpUnresolved (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  let σ := (tabulateSubS σ0).f
  say s!"SIGMA images={images}"
  let states := faceStates σ maxStates maxLen
  let ids : Std.HashMap (List Nat × List Nat) Nat :=
    states.zipIdx.foldl (fun m (s, i) => m.insert (keyOf s) i) {}
  for i in List.range states.size do
    let (u, v) := states[i]!
    let U := substituteWord σ u
    let V := substituteWord σ v
    let kids := childrenFast σ (u, v)
    let desc := kids.map fun c =>
      if c.1.length == 1 && c.1 == c.2 then s!"COIN({showW c.1})"
      else s!"#{(ids[keyOf c]?).getD 999}"
    say s!"DUMP id={i} u={showW u} v={showW v} | sigma u={showW U} sigma v={showW V} | children={desc} lens={kids.map (·.1.length)}"

/-- Cut vertices `(delta, a, b)` of a pair: prefix Parikh difference before each aligned letter pair. -/
def cutVertices {N : ℕ} (u v : List (Fin N)) : List (List Int × Nat × Nat) := Id.run do
  let mut d : Array Int := Array.replicate N 0
  let mut out : List (List Int × Nat × Nat) := []
  for (a, b) in u.zip v do
    out := (d.toList, a.val, b.val) :: out
    d := d.set! a.val (d[a.val]! + 1)
    d := d.set! b.val (d[b.val]! - 1)
  return out

/-- Family-free sweep: for every primitive substitution on `N` letters with image lengths in `1..L`
(every `step`-th tuple), if the balanced-pair graph closes within the budget print exact invariants:
state count, longest word, number of distinct nonzero prefix differences, number of distinct cut
vertices, total word length, number of states with a coincidence child, unresolved states, charpoly. -/
def wideFor (N L maxStates maxLen step : Nat) (cpFilter : List ℤ := []) : IO Unit := do
  let ws := wordsUpTo N L
  let tuples : List (List (List Nat)) := (List.range N).foldl (fun acc _ => acc.flatMap fun t => ws.map fun w => t ++ [w]) [[]]
  let mut k := 0
  for images in tuples do
    k := k + 1
    if k % step == 0 && (cpFilter.isEmpty || imagesCharPoly images == cpFilter) && primitiveImages images then
      let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
        if h : x < N then some ⟨x, h⟩ else none
      let σ := (tabulateSubS σ0).f
      let (s, closed, unres, mr) := resolveStats σ maxStates maxLen
      if closed then
        let states := faceStates σ maxStates maxLen
        let cuts := states.toList.flatMap fun (u, v) => cutVertices u v
        let deltas := (cuts.map (·.1)).eraseDups.filter (fun d => d.any (· != 0))
        let verts := (cuts.filter fun c => c.1.any (· != 0)).eraseDups
        let lmax := states.foldl (fun m (u, _) => max m u.length) 0
        let tot := states.foldl (fun m (u, _) => m + u.length) 0
        let rho := match dominantPA (faceRowsQuiet σ maxStates maxLen) with
          | some ((p, _, _), _, _) => intCoeffs (reducePerronPoly p)
          | none => []
        let cp := imagesCharPoly images
        say s!"WIDE N={N} images={images} charpoly={cp} S={s} unres={unres} maxRank={mr} Lmax={lmax} sumLen={tot} Delta={deltas.length}  rho={rho}"

/-- Cut graph of a substitution: vertices are cut data `(delta, next u-letter, next v-letter)` over all
balanced pairs (face states and the coincidence components); an edge follows a strand one aligned
letter pair and is labelled by the unit vector of the consumed `u`-letter; the end of a pair goes to a
single END vertex, and END goes to the start of the next component in each observed list of children.
Return lattice of a class: the span, in `Z^N`, of the labels of the integer cycle space of the class
(fundamental cycles from potentials of an undirected spanning forest). -/
structure CutGraph where
  nV : Nat
  edges : Array (Nat × Nat × Nat)   -- (src, dst, letter of label; N = label 0)

def buildCutGraph {N : ℕ} (σ : Substitution (Fin N)) (maxStates maxLen : Nat) (linkEnds : Bool := true) : CutGraph := Id.run do
  let states := faceStates σ maxStates maxLen
  let mut ids : Std.HashMap (List Int × Nat × Nat) Nat := {}
  let mut nV := 1                                   -- vertex 0 = END
  let mut edges : Array (Nat × Nat × Nat) := #[]
  let vid := fun (ids : Std.HashMap (List Int × Nat × Nat) Nat) (nV : Nat) (k : List Int × Nat × Nat) =>
    match ids[k]? with
    | some i => (ids, nV, i)
    | none => (ids.insert k nV, nV + 1, nV)
  let addPair := fun (u v : List (Fin N)) (st : Std.HashMap (List Int × Nat × Nat) Nat × Nat × Array (Nat × Nat × Nat)) =>
    Id.run do
      let (ids0, nV0, ed0) := st
      let mut ids := ids0
      let mut nV := nV0
      let mut ed := ed0
      let cuts := (cutVertices u v).reverse
      let mut prev : Option Nat := none
      let mut prevLetter := 0
      let ul := u.map (·.val)
      let mut idx := 0
      for c in cuts do
        let (i2, n2, id) := vid ids nV c
        ids := i2; nV := n2
        match prev with
        | some p => ed := ed.push (p, id, prevLetter)
        | none => pure ()
        prev := some id
        prevLetter := ul[idx]!
        idx := idx + 1
      match prev with
      | some p => ed := ed.push (p, 0, prevLetter)
      | none => pure ()
      return (ids, nV, ed, (cuts.head?).map fun c => (c.2.1, c.2.2))
  let mut st : Std.HashMap (List Int × Nat × Nat) Nat × Nat × Array (Nat × Nat × Nat) := ({}, 1, #[])
  let mut chain : List (Nat × Nat) := []
  for (u, v) in states.toList do
    let (a, b, c, _) := addPair u v st
    st := (a, b, c)
    for ch in childrenFast σ (u, v) |>.zip ((childrenFast σ (u, v)).drop 1) do
      let (c1, c2) := ch
      let (a, b, c, _) := addPair c1.1 c1.2 st
      st := (a, b, c)
      let (a2, b2, c3, hd) := addPair c2.1 c2.2 st
      st := (a2, b2, c3)
      -- END -> start of next component
      match (if linkEnds then hd else none) with
      | some (x, y) =>
        let (i3, n3, sid) := vid st.1 st.2.1 (List.replicate N (0 : Int), x, y)
        st := (i3, n3, st.2.2.push (0, sid, N))
      | none => pure ()
  let (_, nVf, edf) := st
  return ⟨nVf, edf⟩

/-- Cut graph with no invented vertices: for every face state `(u, v)` add the cut path of the pair
itself and the cut path of its image strands `(σu, σv)` (whose prefix difference returns to zero at
every component boundary, so consecutive components are joined through the start vertex `(0, a, b)`
of the next one).  No END vertex. -/
def buildCutGraph2 {N : ℕ} (σ : Substitution (Fin N)) (maxStates maxLen : Nat) : CutGraph := Id.run do
  let states := faceStates σ maxStates maxLen
  let mut ids : Std.HashMap (List Int × Nat × Nat) Nat := {}
  let mut edges : Array (Nat × Nat × Nat) := #[]
  let mut pairs : List (List (Fin N) × List (Fin N)) := []
  for (u, v) in states.toList do
    pairs := (u, v) :: (substituteWord σ u, substituteWord σ v) :: pairs
  for (u, v) in pairs do
    let cuts := (cutVertices u v).reverse
    let ul := u.map (·.val)
    let mut prev : Option Nat := none
    let mut prevLetter := 0
    let mut idx := 0
    for c in cuts do
      let id := match ids[c]? with
        | some i => i
        | none => ids.size
      if !ids.contains c then ids := ids.insert c id
      match prev with
      | some p => edges := edges.push (p, id, prevLetter)
      | none => pure ()
      prev := some id
      prevLetter := ul[idx]!
      idx := idx + 1
  return ⟨ids.size, edges⟩

/-- Lattice (rank, index in the saturated span coordinates) generated by the label vectors of the cycle
space of the edges inside `inC`. -/
def classLattice (N : Nat) (g : CutGraph) (inC : Array Bool) : Nat × Nat × Nat × Nat := Id.run do
  let es := g.edges.filter fun (s, t, _) => inC[s]! && inC[t]!
  let verts := (List.range g.nV).filter fun v => inC[v]!
  -- undirected BFS potentials
  let mut pot : Array (Option (Array Int)) := Array.replicate g.nV none
  let unit := fun (l : Nat) => (Array.range N).map fun k => if k == l then (1 : Int) else 0
  let zero : Array Int := Array.replicate N 0
  for r in verts do
    if (pot[r]!).isNone then
      pot := pot.set! r (some zero)
      let mut stack := [r]
      let mut fuel := es.size * 4 + g.nV + 8
      while fuel > 0 do
        fuel := fuel - 1
        match stack with
        | [] => break
        | v :: rest =>
          stack := rest
          let pv := (pot[v]!).getD zero
          for (s, t, l) in es do
            if s == v && (pot[t]!).isNone then
              pot := pot.set! t (some (Array.zipWith (· + ·) pv (unit l)))
              stack := t :: stack
            else if t == v && (pot[s]!).isNone then
              pot := pot.set! s (some (Array.zipWith (· - ·) pv (unit l)))
              stack := s :: stack
  let cyc := es.toList.filterMap fun (s, t, l) =>
    let v := Array.zipWith (· - ·) (Array.zipWith (· + ·) ((pot[s]!).getD zero) (unit l)) ((pot[t]!).getD zero)
    if v.any (· != 0) then some v else none
  let (r, ix) := latticeRankIndex cyc N
  return (verts.length, es.size, r, ix)

def retWeakComponents (g : CutGraph) : Array (Array Bool) := Id.run do
  let mut comp : Array Nat := Array.range g.nV
  let rec find (c : Array Nat) (x : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => x
    | f + 1 => if c.getD x 0 == x then x else find c (c.getD x 0) f
  for (s, t, _) in g.edges do
    let a := find comp s g.nV
    let b := find comp t g.nV
    if a != b then comp := comp.set! a b
  let roots := (List.range g.nV).filter fun v => find comp v g.nV == v
  return roots.toArray.map fun r => (Array.range g.nV).map fun v => find comp v g.nV == r

def retSccs (g : CutGraph) : Array (Array Bool) :=
  let rows : Array (List Nat) := (Array.range g.nV).map fun v => (g.edges.toList.filter fun (s, _, _) => s == v).map (·.2.1)
  (sccs rows).map fun comp => (Array.range g.nV).map fun v => comp.contains v

/-- Return lattices of every weak component and every strongly connected class of the cut graph. -/
def retFor (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  let σ := (tabulateSubS σ0).f
  let (s, closed, unres, _) := resolveStats σ maxStates maxLen
  let g := buildCutGraph σ maxStates maxLen
  say s!"RET images={images} charpoly={imagesCharPoly images} states={s} closed={closed} unresolved={unres} cut-graph |V|={g.nV} |E|={g.edges.size}"
  if g.edges.size < 20 then say s!"RETG edges(src,dst,label)={g.edges.toList}"
  for c in retWeakComponents g do
    let (v, e, r, ix) := classLattice N g c
    if e > 0 then say s!"RETC weak |V|={v} |E|={e} rank={r} index={ix}"
  for c in retSccs g do
    let (v, e, r, ix) := classLattice N g c
    if e > 0 then say s!"RETC scc |V|={v} |E|={e} rank={r} index={ix}"

/-- Forward reachability sets of every vertex of the cut graph (including the vertex itself). -/
def cutReach (g : CutGraph) : Array (Array Bool) := Id.run do
  let adj : Array (List Nat) := (Array.range g.nV).map fun v => (g.edges.toList.filter fun (s, _, _) => s == v).map (·.2.1)
  let mut out : Array (Array Bool) := #[]
  for v in List.range g.nV do
    let mut seen : Array Bool := Array.replicate g.nV false
    seen := seen.set! v true
    let mut stack := [v]
    let mut fuel := g.nV * g.nV + 8
    while fuel > 0 do
      fuel := fuel - 1
      match stack with
      | [] => break
      | x :: rest =>
        stack := rest
        for y in adj[x]! do
          if !seen[y]! then
            seen := seen.set! y true
            stack := y :: stack
    out := out.push seen
  return out

/-- Every class of the reachability preorder: forward cones, backward cones, and every interval
`R+(u) ∩ R-(v)` (the vertices on some walk from `u` to `v`), transient vertices included.
Returns the distinct (|V|, |E|, rank, index) with multiplicity for each kind. -/
def allClassLattices (N : Nat) (g : CutGraph) : List (String × (Nat × Nat × Nat × Nat) × Nat) := Id.run do
  let R := cutReach g
  let mut acc : List (String × (Nat × Nat × Nat × Nat)) := []
  let mut seen : Std.HashSet (List Bool × String) := {}
  for u in List.range g.nV do
    -- forward cone
    let cone := R[u]!
    if !seen.contains (cone.toList, "cone+") then
      seen := seen.insert (cone.toList, "cone+")
      acc := ("cone+", classLattice N g cone) :: acc
    -- backward cone
    let back := (Array.range g.nV).map fun x => (R[x]!)[u]!
    if !seen.contains (back.toList, "cone-") then
      seen := seen.insert (back.toList, "cone-")
      acc := ("cone-", classLattice N g back) :: acc
    for v in List.range g.nV do
      if (R[u]!)[v]! then
        let I := (Array.range g.nV).map fun x => (R[u]!)[x]! && (R[x]!)[v]!
        if !seen.contains (I.toList, "interval") then
          seen := seen.insert (I.toList, "interval")
          acc := ("interval", classLattice N g I) :: acc
  -- tally
  let keys := (acc.map fun (k, c) => (k, c)).eraseDups
  return keys.map fun (k, c) => (k, c, (acc.filter fun (k', c') => k' == k && c' == c).length)

/-- Distinct classes of the reachability preorder with their return lattices. -/
def retClassesFor (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  let σ := (tabulateSubS σ0).f
  let (s, closed, unres, _) := resolveStats σ maxStates maxLen
  let g := buildCutGraph2 σ maxStates maxLen
  let cls := allClassLattices N g
  let nonTop := cls.filter fun (_, (_, e, _, ix), _) => e > 0 && ix != 1
  say s!"RETCLS images={images} states={s} closed={closed} unresolved={unres} |V|={g.nV} |E|={g.edges.size} distinct-classes={(cls.map (·.2.2)).foldl (· + ·) 0} non-top={(nonTop.map (·.2.2)).foldl (· + ·) 0}"
  for (k, (v, e, r, ix), cnt) in cls do
    if e > 0 then say s!"  CLS {k} |V|={v} |E|={e} rank={r} index={ix} x{cnt}"

def retWideFor (N L maxStates maxLen step : Nat) : IO Unit := do
  let ws := wordsUpTo N L
  let tuples : List (List (List Nat)) := (List.range N).foldl (fun acc _ => acc.flatMap fun t => ws.map fun w => t ++ [w]) [[]]
  let mut k := 0
  for images in tuples do
    k := k + 1
    if k % step == 0 && primitiveImages images then
      let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
        if h : x < N then some ⟨x, h⟩ else none
      let σ := (tabulateSubS σ0).f
      let (s, closed, unres, _) := resolveStats σ maxStates maxLen
      if closed then
        let g := buildCutGraph2 σ maxStates maxLen
        let cls := allClassLattices N g
        let ranks := cls.map fun (_, (_, _, r, _), _) => r
        let maxR := ranks.foldl max 0
        let nonTop := (cls.filter fun (_, (_, e, _, ix), _) => e > 0 && ix != 1).length
        let nCls := (cls.map (·.2.2)).foldl (· + ·) 0
        say s!"RETW images={images} charpoly={imagesCharPoly images} states={s} unresolved={unres} V={g.nV} E={g.edges.size} classes={nCls} maxRank={maxR} nonTopKinds={nonTop}"

/-- All permutation-valued substitutions on `N` letters (every image is a permutation of the alphabet,
so the incidence matrix is all ones, char poly x^(N-1)(x-N)); cross-tabulate "images differ at every
position" (Latin square) against "some state is unresolved", over all tuples when `sample = 0`,
else over `sample` LCG-random tuples plus every Latin square. -/
def latinTest (N sample seed maxStates maxLen : Nat) : IO Unit := do
  let perms := allPerms N
  let latin := fun (ims : List (List Nat)) =>
    (List.range N).all fun k => ((ims.map fun w => w[k]!).eraseDups).length == N
  let run := fun (ims : List (List Nat)) =>
    let σ0 : Substitution (Fin N) := fun a => ((ims[a.val]?).getD []).filterMap fun x =>
      if h : x < N then some ⟨x, h⟩ else none
    let (_, closed, unres, _) := resolveStats (tabulateSubS σ0).f maxStates maxLen
    (closed, decide (unres > 0))
  let mut tab : Std.HashMap (Bool × Bool × Bool) Nat := {}
  let tuples : List (List (List Nat)) :=
    if sample == 0 then
      (List.range N).foldl (fun acc _ => acc.flatMap fun t => perms.map fun w => t ++ [w]) [[]]
    else Id.run do
      let mut s := seed
      let mut out : List (List (List Nat)) := []
      for _ in List.range sample do
        let mut t : List (List Nat) := []
        for _ in List.range N do
          s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
          t := t ++ [perms[(s / 65536) % perms.length]!]
        out := t :: out
      -- every Latin square
      let lat := (List.range N).foldl (fun acc _ => acc.flatMap fun t => perms.map fun w => t ++ [w]) [[]]
      return out ++ (if N ≤ 4 then lat.filter latin else [])
  for ims in tuples do
    if primitiveImages ims then
      let (closed, bad) := run ims
      let key := (latin ims, closed, bad)
      tab := tab.insert key (tab.getD key 0 + 1)
  for key in [(true, true, true), (true, true, false), (true, false, false), (false, true, true), (false, true, false), (false, false, false)] do
    say s!"LATIN N={N}: latin={key.1} closed={key.2.1} unresolved={key.2.2} count={tab.getD key 0}"

/-- Non-Latin unresolved permutation-valued substitutions: print them with their letter automorphisms
and whether some automorphism has no fixed letter. -/
def latinOdd (N sample seed maxStates maxLen : Nat) : IO Unit := do
  let perms := allPerms N
  let latin := fun (ims : List (List Nat)) =>
    (List.range N).all fun k => ((ims.map fun w => w[k]!).eraseDups).length == N
  let mut s := seed
  let mut shown := 0
  let mut withFpf := 0
  let mut withAut := 0
  let mut total := 0
  for _ in List.range sample do
    let mut t : List (List Nat) := []
    for _ in List.range N do
      s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
      t := t ++ [perms[(s / 65536) % perms.length]!]
    if !latin t && primitiveImages t then
      let σ0 : Substitution (Fin N) := fun a => ((t[a.val]?).getD []).filterMap fun x =>
        if h : x < N then some ⟨x, h⟩ else none
      let (st, closed, unres, _) := resolveStats (tabulateSubS σ0).f maxStates maxLen
      if closed && unres > 0 then
        total := total + 1
        let auts := letterAutomorphisms t
        let fpf := auts.filter fun τ => (List.range N).all fun a => τ[a]! != a
        if !auts.isEmpty then withAut := withAut + 1
        if !fpf.isEmpty then withFpf := withFpf + 1
        if shown < 6 then
          shown := shown + 1
          say s!"LODD images={t} states={st} unresolved={unres} automorphisms={auts}"
  say s!"LODD N={N}: non-Latin unresolved={total}, with a nontrivial letter automorphism={withAut}, with a fixed-point-free one={withFpf}"

/-- Set partitions of `0..N-1` as class-index lists (restricted growth strings). -/
def setPartitions (N : Nat) : List (List Nat) :=
  let rec go (i : Nat) (cur : List Nat) (mx : Nat) (fuel : Nat) : List (List Nat) :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if i == N then [cur.reverse] else
      (List.range (mx + 1)).flatMap fun c => go (i + 1) (c :: cur) (max mx (c + 1)) fuel
  go 0 [] 0 (N + 1) |>.filter fun p => p.length == N

/-- Letter-merging factors: partitions (as class maps `π`) with `π(σ(a))` depending only on `π(a)`,
returning the quotient images (over class indices). Excludes the trivial partitions. -/
def letterFactors (images : List (List Nat)) : List (List Nat × List (List Nat)) :=
  let N := images.length
  (setPartitions N).filterMap fun p =>
    let k := (p.foldl max 0) + 1
    if k == N || k == 1 then none else
    let img := images.map fun w => w.map fun x => p[x]!
    -- consistency: all letters in one class have the same image word over classes
    let ok := (List.range k).all fun c =>
      let ws := (List.range N).filter (fun a => p[a]! == c) |>.map fun a => img[a]!
      ws.eraseDups.length ≤ 1
    if ok then
      some (p, (List.range k).map fun c => (img[((List.range N).find? (fun a => p[a]! == c)).getD 0]!))
    else none

/-- For non-Latin unresolved permutation-valued substitutions, does a letter-merging factor exist
whose quotient substitution is itself unresolved? -/
def latinFactor (N sample seed maxStates maxLen : Nat) : IO Unit := do
  let perms := allPerms N
  let latin := fun (ims : List (List Nat)) =>
    (List.range N).all fun k => ((ims.map fun w => w[k]!).eraseDups).length == N
  let mut s := seed
  let mut total := 0
  let mut viaAut := 0
  let mut viaFactor := 0
  let mut neither := 0
  for _ in List.range sample do
    let mut t : List (List Nat) := []
    for _ in List.range N do
      s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
      t := t ++ [perms[(s / 65536) % perms.length]!]
    if !latin t && primitiveImages t then
      let σ0 : Substitution (Fin N) := fun a => ((t[a.val]?).getD []).filterMap fun x =>
        if h : x < N then some ⟨x, h⟩ else none
      let (_, closed, unres, _) := resolveStats (tabulateSubS σ0).f maxStates maxLen
      if closed && unres > 0 then
        total := total + 1
        let aut := (letterAutomorphisms t).any fun τ => (List.range N).all fun a => τ[a]! != a
        let facs := letterFactors t
        let facBad := facs.any fun (_, q) =>
          let k := q.length
          let σq : Substitution (Fin k) := fun a => ((q[a.val]?).getD []).filterMap fun x =>
            if h : x < k then some ⟨x, h⟩ else none
          let (_, cl, un, _) := resolveStats (tabulateSubS σq).f maxStates maxLen
          cl && un > 0
        if aut then viaAut := viaAut + 1
        else if facBad then viaFactor := viaFactor + 1
        else
          neither := neither + 1
          say s!"LFAC-NEITHER images={t} factors={facs.map (·.1)}"
  say s!"LFAC N={N}: non-Latin unresolved={total}: via fixed-point-free automorphism={viaAut}, else via an unresolved letter-merging quotient={viaFactor}, neither={neither}"

/-- Why is a given substitution unresolved? Tags: unit-modulus eigenvalue (p(1)=0 or p(-1)=0), fixed-point-free
letter automorphism, letter-merging factor onto an unresolved quotient. -/
def explainUnresolved (images : List (List Nat)) (maxStates maxLen : Nat) : String :=
  let N := images.length
  let cp := imagesCharPoly images
  let p1 : Int := cp.foldl (· + ·) 0
  let pm1 : Int := cp.zipIdx.foldl (fun (s : Int) (c, i) => s + (if i % 2 == 0 then c else -c)) 0
  let unit := p1 == 0 || pm1 == 0
  let aut := (letterAutomorphisms images).any fun τ => (List.range N).all fun a => τ[a]! != a
  let fac := (letterFactors images).any fun (_, q) =>
    let k := q.length
    let σq : Substitution (Fin k) := fun a => ((q[a.val]?).getD []).filterMap fun x =>
      if h : x < k then some ⟨x, h⟩ else none
    let (_, cl, un, _) := resolveStats (tabulateSubS σq).f maxStates maxLen
    cl && un > 0
  s!"unit={unit} symmetry={aut} factor={fac} explained={unit || aut || fac}"

/-- Random primitive substitutions (LCG), image lengths 1..L: same invariants as `wide`. -/
def randWideFor (N L count seed maxStates maxLen : Nat) : IO Unit := do
  let mut s := seed
  let mut found := 0
  let mut tries := 0
  while found < count && tries < count * 400 do
    tries := tries + 1
    let mut images : List (List Nat) := []
    for _ in List.range N do
      s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
      let len := (s / 65536) % L + 1
      let mut w : List Nat := []
      for _ in List.range len do
        s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
        w := ((s / 65536) % N) :: w
      images := images ++ [w]
    if primitiveImages images then
      let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
        if h : x < N then some ⟨x, h⟩ else none
      let σ := (tabulateSubS σ0).f
      let (st, closed, unres, mr) := resolveStats σ maxStates maxLen
      if closed then
        found := found + 1
        let cp := imagesCharPoly images
        let ex := if unres > 0 then explainUnresolved images maxStates maxLen else ""
        let rigid := (letterFactors images).isEmpty && (letterAutomorphisms images).isEmpty
        say s!"WIDE N={N} images={images} charpoly={cp} S={st} unres={unres} maxRank={mr} rigid={rigid} {ex}"

/-- Period of a strongly connected vertex set: gcd over its edges of `level v + 1 - level w`. -/
def sccPeriod (rows : Array (List Nat)) (comp : Array Nat) : Nat := Id.run do
  let r := comp[0]!
  let mut lvl : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert r 0
  let mut queue := [r]
  let mut fuel := comp.size * comp.size + 10
  while fuel > 0 do
    fuel := fuel - 1
    match queue with
    | [] => break
    | v :: rest =>
      queue := rest
      for w in rows[v]! do
        if comp.contains w && !(lvl.contains w) then
          lvl := lvl.insert w (lvl[v]! + 1)
          queue := queue ++ [w]
  let mut g := 0
  for v in comp.toList do
    for w in rows[v]! do
      if comp.contains w then
        let d : Int := (lvl.getD v 0 : Int) + 1 - (lvl.getD w 0 : Int)
        g := Nat.gcd g d.natAbs
  return g

/-- Structure of the unresolved set `U` of the face graph, and word-level relations inside its pairs. -/
def unresStructure {N : ℕ} (label : String) (σ : Substitution (Fin N)) (maxStates maxLen : Nat) : IO Unit := do
  let states := faceStates σ maxStates maxLen
  let ids : Std.HashMap (List Nat × List Nat) Nat :=
    states.zipIdx.foldl (fun m (s, i) => m.insert (keyOf s) i) {}
  let kids : Array (List (Option Nat)) := states.map fun (u, v) =>
    (childrenFast σ (u, v)).map fun c =>
      if c.1.length == 1 && c.1 == c.2 then none else (ids[keyOf c]?)
  let mut rk : Array (Option Nat) := Array.replicate states.size none
  for _ in List.range (states.size + 2) do
    for i in List.range states.size do
      if rk[i]!.isNone then
        let ks := kids[i]!
        if ks.any Option.isNone then rk := rk.set! i (some 0)
        else
          let rs : List Nat := ks.filterMap fun c => c.bind fun x => (rk[x]?).bind id
          match rs.min? with
          | some m => rk := rk.set! i (some (m + 1))
          | none => pure ()
  let U := (List.range states.size).filter fun i => rk[i]!.isNone
  if U.isEmpty then return
  let rows : Array (List Nat) := (Array.range states.size).map fun i =>
    (kids[i]!).filterMap fun c => c.bind fun x => if rk[x]!.isNone then some x else none
  let comps := (sccs rows).filter fun c => c.all (fun v => rk[v]!.isNone) &&
    c.any (fun v => (rows[v]!).any fun w => c.contains w)
  let outdeg : List Nat := U.map fun i => (kids[i]!).length
  let wordsNat := fun (i : Nat) => ((states[i]!).1.map (fun (a : Fin N) => a.val), (states[i]!).2.map (fun (a : Fin N) => a.val))
  let revRel := U.filter fun i => let (u, v) := wordsNat i; u.reverse == v
  let rotRel := U.filter fun i => let (u, v) := wordsNat i; (List.range u.length).any fun k => u.rotate k == v
  let invs := (allPerms N).filter fun τ => (List.range N).all fun a => τ[τ[a]!]! == a
  let invRel := U.filter fun i => let (u, v) := wordsNat i; invs.any fun τ => (u.map fun a => τ[a]!) == v
  let endSwap := U.filter fun i => let (u, v) := wordsNat i
    (decide (u.length ≥ 2) && (u.head? == v.getLast?) && (u.getLast? == v.head?) && ((u.drop 1).dropLast == (v.drop 1).dropLast))
  -- second level: non-rotation states, and whether every parent inside U is a rotation state
  let isRot := fun (i : Nat) => let (u, v) := wordsNat i; (List.range u.length).any fun k => u.rotate k == v
  let nonRot := U.filter fun i => !(isRot i)
  let parentsInU := fun (j : Nat) => U.filter fun i => ((kids[i]!).any fun c => c == some j)
  let allParentsRot := nonRot.filter fun j => let ps := parentsInU j; !ps.isEmpty && ps.all isRot
  let someParentNonRot := nonRot.filter fun j => (parentsInU j).any fun p => !(isRot p)
  let noParents := nonRot.filter fun j => (parentsInU j).isEmpty
  say s!"LEVEL2 {label}: non-rotation states={nonRot.length}: all U-parents are rotation states={allParentsRot.length}, some U-parent is non-rotation={someParentNonRot.length}, no parent in U={noParents.length}"
  say s!"UNRES {label}: states={states.size} |U|={U.length} recurrent-classes={comps.size} sizes={comps.map (·.size)} periods={comps.map (sccPeriod rows)} outdeg(min,max)=({outdeg.foldl min (outdeg.headD 0)},{outdeg.foldl max 0}) | v=reverse u: {revRel.length}, v=rotation u: {rotRel.length}, v=involution(u): {invRel.length}, v=end-swap of u: {endSwap.length}, of {U.length}"

def unresStructureSub (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  unresStructure s!"{images}" (tabulateSubS σ0).f maxStates maxLen

/-- Letter-pair chain (the lattice coordinate `d` is ignored): from `(a,b)` go to `(σ a ! t, σ b ! t)` for every
index `t < min(|σ a|, |σ b|)`.  Returns whether a diagonal pair `(c,c)` is reachable from some swap seed
`(a,b)`, `a ≠ b`, and the number of reachable pairs. -/
def letterChainDiagonal (images : List (List Nat)) : Bool × Nat := Id.run do
  let N := images.length
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut stack : List (Nat × Nat) := []
  for a in List.range N do
    for b in List.range N do
      if a != b then
        seen := seen.insert (a, b)
        stack := (a, b) :: stack
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => break
    | (a, b) :: rest =>
      stack := rest
      let wa := images[a]!
      let wb := images[b]!
      for t in List.range (min wa.length wb.length) do
        let p := (wa[t]!, wb[t]!)
        if !seen.contains p then
          seen := seen.insert p
          stack := p :: stack
  let exact := (seen.toList.filter fun (x, y) => x != y).all fun (x, y) => (images[x]!).length == (images[y]!).length
  return ((seen.toList.any fun (x, y) => x == y), seen.size + (if exact then 1000000 else 0))

def letterChainFor (images : List (List Nat)) : IO Unit := do
  let (d, n) := letterChainDiagonal images
  say s!"LETTERCHAIN {images}: diagonal reachable ignoring d = {d}; reachable pairs = {n % 1000000}; equal-length images on all off-diagonal reachable pairs (chain exact) = {decide (n >= 1000000)}"

/-- For the seed pair `(01 | 10)` (first two letters), the indices of all coincidence components
(length-one equal pairs) of the level-`n` image pair `(σ^n u, σ^n v)`, for `n = 1..L`. -/
def firstCoincidence {N : ℕ} (σ : Substitution (Fin N)) (u v : List (Fin N)) (L maxLen : Nat) : IO Unit := do
  let mut x := u
  let mut y := v
  for n in List.range L do
    x := substituteWord σ x
    y := substituteWord σ y
    if x.length > maxLen then
      say s!"FIRSTCOIN level {n + 1}: length {x.length} exceeds {maxLen}"
      break
    let comps := reducePairFast x y
    let mut pos := 0
    let mut coins : List Nat := []
    for c in comps do
      if c.1.length == 1 && c.1 == c.2 then coins := coins ++ [pos]
      pos := pos + c.1.length
    say s!"FIRSTCOIN level {n + 1}: length {x.length} components {comps.length} coincidences {coins.length} first-index {coins.head?} first-6 {coins.take 6}"

def firstCoincidenceSub (images : List (List Nat)) (L maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  let σ := (tabulateSubS σ0).f
  if h : 2 ≤ N then
    firstCoincidence σ [⟨0, by omega⟩, ⟨1, by omega⟩] [⟨1, by omega⟩, ⟨0, by omega⟩] L maxLen

/-- Span of the prefix-difference vectors at the interior cuts of the unresolved states, against the span over all
states; and whether the unresolved span is invariant under the incidence matrix. -/
def unresSpan {N : ℕ} (label : String) (images : List (List Nat)) (σ : Substitution (Fin N)) (maxStates maxLen : Nat) : IO Unit := do
  let states := faceStates σ maxStates maxLen
  let ids : Std.HashMap (List Nat × List Nat) Nat :=
    states.zipIdx.foldl (fun m (s, i) => m.insert (keyOf s) i) {}
  let kids : Array (List (Option Nat)) := states.map fun (u, v) =>
    (childrenFast σ (u, v)).map fun c =>
      if c.1.length == 1 && c.1 == c.2 then none else (ids[keyOf c]?)
  let mut rk : Array (Option Nat) := Array.replicate states.size none
  for _ in List.range (states.size + 2) do
    for i in List.range states.size do
      if rk[i]!.isNone then
        let ks := kids[i]!
        if ks.any Option.isNone then rk := rk.set! i (some 0)
        else
          let rs : List Nat := ks.filterMap fun c => c.bind fun x => (rk[x]?).bind id
          match rs.min? with
          | some m => rk := rk.set! i (some (m + 1))
          | none => pure ()
  let U := (List.range states.size).filter fun i => rk[i]!.isNone
  if U.isEmpty then return
  let deltaVecs := fun (idx : List Nat) =>
    idx.flatMap fun i => (cutVertices (states[i]!).1 (states[i]!).2).filterMap fun (d, _, _) =>
      if d.any (· != 0) then some ((d.zipIdx.foldl (fun (m : SVec) (x, k) => if x == 0 then m else m.insert k (x : ℚ)) {}) : SVec) else none
  let dU := deltaVecs U
  let dAll := deltaVecs (List.range states.size)
  let applyM := fun (d : SVec) => Id.run do
    let mut out : SVec := {}
    for (b, x) in d.toList do
      for a in (images[b]!) do
        out := out.insert a (out.getD a 0 + x)
    return out
  let rU := spanDim dU
  let rAll := spanDim dAll
  let rUM := spanDim (dU ++ dU.map applyM)
  let rAllM := spanDim (dAll ++ dAll.map applyM)
  say s!"USPAN {label}: N={N} |U|={U.length} dim span(delta in U)={rU}, M-invariant={decide (rUM = rU)}; dim span(delta, all states)={rAll}, M-invariant={decide (rAllM = rAll)}; ambient sum-zero dim {N - 1}"

def unresSpanSub (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  unresSpan s!"{images}" images (tabulateSubS σ0).f maxStates maxLen

/-- Characteristic polynomial (low→high) of a square rational matrix, by Faddeev–LeVerrier. -/
def matCharPolyQ (A : Array (Array ℚ)) : PolyQ := Id.run do
  let n := A.size
  let mulM := fun (X Y : Array (Array ℚ)) =>
    (Array.range n).map fun i => (Array.range n).map fun j =>
      (List.range n).foldl (fun s k => s + (X[i]!)[k]! * (Y[k]!)[j]!) 0
  let mut Mk : Array (Array ℚ) := (Array.range n).map fun _ => Array.replicate n 0
  let mut coeffs : Array ℚ := Array.replicate (n + 1) 0
  coeffs := coeffs.set! n 1
  for k in List.range n do
    -- M_{k+1} = A * M_k + c_{n-k} I
    let cur := coeffs[n - k]!
    let prod := mulM A Mk
    Mk := (Array.range n).map fun i => (Array.range n).map fun j =>
      (prod[i]!)[j]! + (if i == j then cur else 0)
    let AM := mulM A Mk
    let tr := (List.range n).foldl (fun s i => s + (AM[i]!)[i]!) 0
    coeffs := coeffs.set! (n - k - 1) (-tr / ((k + 1 : Nat) : ℚ))
  return ⟨coeffs.toList⟩

/-- Position-twisted face transition matrix.  For the dominant strongly connected class of the (non-coincidence) face graph
we compare the Perron root `ρ` of the unsigned matrix `A` with the matrix `A₋` whose entry `x → c` is the sum, over children
`c` of `x`, of `(-1)^(start index of c in the image strand)`.  Reports whether `ρ` or `-ρ` is an eigenvalue of `A₋`
(coherent twist: no cancellation) and the number of real roots of `A₋`'s characteristic polynomial of modulus ≥ ρ. -/
def twistReport {N : ℕ} (label : String) (σ : Substitution (Fin N)) (maxStates maxLen : Nat) : IO Unit := do
  let states := faceStates σ maxStates maxLen
  let ids : Std.HashMap (List Nat × List Nat) Nat :=
    states.zipIdx.foldl (fun m (s, i) => m.insert (keyOf s) i) {}
  -- children with positions
  let kids : Array (List (Nat × Nat)) := states.map fun (u, v) => Id.run do
    let mut pos := 0
    let mut out : List (Nat × Nat) := []
    for c in childrenFast σ (u, v) do
      if !(c.1.length == 1 && c.1 == c.2) then
        match ids[keyOf c]? with
        | some y => out := out ++ [(y, pos)]
        | none => pure ()
      pos := pos + c.1.length
    return out
  let rows : Array (List Nat) := kids.map fun l => l.map (·.1)
  match dominantPA rows with
  | none => say s!"TWIST {label}: acyclic"
  | some ((pA, lo, hi), members, _) =>
    let ix : Std.HashMap Nat Nat := members.foldl (fun (m : Std.HashMap Nat Nat) v => m.insert v m.size) {}
    let n := members.size
    let mut tw : Array (Array ℚ) := (Array.range n).map fun _ => Array.replicate n 0
    let mut un : Array (Array ℚ) := (Array.range n).map fun _ => Array.replicate n 0
    for v in members.toList do
      for (y, pos) in kids[v]! do
        match ix[v]?, ix[y]? with
        | some i, some j =>
          tw := tw.set! i ((tw[i]!).set! j (((tw[i]!)[j]!) + (if pos % 2 == 0 then 1 else -1)))
          un := un.set! i ((un[i]!).set! j (((un[i]!)[j]!) + 1))
        | _, _ => pure ()
    let qTw := matCharPolyQ tw
    -- eigenvalue test: rho is a root of qTw  iff  gcd(qTw, pA) has a root in (lo, hi]
    let g1 := polyGcd qTw pA
    let hasRho := g1.coeffs.length ≥ 2 && rootCount g1 lo hi ≥ 1
    -- -rho is a root of qTw iff rho is a root of qTw(-x)
    let qNeg : PolyQ := ⟨qTw.coeffs.zipIdx.map fun (c, i) => if i % 2 == 0 then c else -c⟩
    let g2 := polyGcd qNeg pA
    let hasMinusRho := g2.coeffs.length ≥ 2 && rootCount g2 lo hi ≥ 1
    say s!"TWIST {label}: dominant class size {n}; Perron root of A in ({showQ lo},{showQ hi}]; +rho eigenvalue of A(-1)^pos: {hasRho}; -rho eigenvalue: {hasMinusRho}"

def twistSub (images : List (List Nat)) (maxStates maxLen : Nat) : IO Unit := do
  let N := images.length
  let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  twistReport s!"{images}" (tabulateSubS σ0).f maxStates maxLen

/-- Rational irreducibility of a monic integer polynomial (low→high) of degree ≤ 4; `none` above that. -/
def irreducibleSmall (c : List ℤ) : Option Bool :=
  let n := c.length - 1
  if n ≤ 1 then some true else
  if n > 4 then none else
  let ev := fun (r : ℤ) => (c.zipIdx.foldl (fun (s : ℤ) (a, i) => s + a * r ^ i) 0)
  let c0 := c.headD 0
  let roots : List ℤ := if c0 == 0 then [0] else
    ((List.range (c0.natAbs + 1)).filter (fun k => k > 0 && c0.natAbs % k == 0)).flatMap fun k => [(k : ℤ), -(k : ℤ)]
  if roots.any (fun r => ev r == 0) then some false
  else if n ≤ 3 then some true
  else
    -- quartic x^4 + c3 x^3 + c2 x^2 + c1 x + c0 : look for (x^2+a x+b)(x^2+e x+d)
    let c1 := c.getD 1 0
    let c2 := c.getD 2 0
    let c3 := c.getD 3 0
    let divs : List ℤ := roots
    let hasQuad := divs.any fun b =>
      let d := c0 / b
      b * d == c0 && ((List.range 81).any fun ai =>
        let a : ℤ := (ai : ℤ) - 40
        let e := c3 - a
        b + d + a * e == c2 && a * d + b * e == c1)
    some (!hasQuad)

/-- The closed-form predictor.  Returns (verdict, branch) where verdict ∈ {"resolved","unresolved","MISS"}. -/
def predictor (images : List (List Nat)) (maxStates maxLen : Nat) : String × String :=
  let N := images.length
  let heads := images.map (·.head?)
  let lasts := images.map (·.getLast?)
  let commonHead := heads.eraseDups.length == 1
  let commonTail := lasts.eraseDups.length == 1
  if commonHead || commonTail then ("resolved", "H:common head/tail letter") else
  let fpf := (letterAutomorphisms images).any fun τ => (List.range N).all fun a => τ[a]! != a
  if fpf then ("unresolved", "S:fixed-point-free letter symmetry") else
  let facBad := (letterFactors images).any fun (_, q) =>
    let k := q.length
    let σq : Substitution (Fin k) := fun a => ((q[a.val]?).getD []).filterMap fun x =>
      if h : x < k then some ⟨x, h⟩ else none
    let (_, cl, un, _) := resolveStats (tabulateSubS σq).f maxStates maxLen
    cl && un > 0
  if facBad then ("unresolved", "F:letter-merging factor onto an unresolved quotient") else
  let cp := imagesCharPoly images
  let n := cp.length - 1
  let ev : Int → Int := fun r => cp.zipIdx.foldl (fun (s : Int) (a, i) => s + a * r ^ i) 0
  -- cyclotomic factors of orders 3, 4, 6: x^2+x+1, x^2+1, x^2-x+1 divide cp
  let dividesBy := fun (a b : Int) =>
    let r := (List.range cp.length).reverse.foldl (fun (st : List Int) i => st) cp
    let rem := Id.run do
      let mut rr : Array Int := cp.toArray
      let mut i := rr.size
      while i ≥ 3 do
        let q := rr[i - 1]!
        rr := rr.set! (i - 1) 0
        rr := rr.set! (i - 2) (rr[i - 2]! - q * a)
        rr := rr.set! (i - 3) (rr[i - 3]! - q * b)
        i := i - 1
      return (rr[0]!, rr[1]!)
    let _ := r
    rem.1 == 0 && rem.2 == 0
  let unitCircle := ev 1 == 0 || ev (-1) == 0 || dividesBy 1 1 || dividesBy 0 1 || dividesBy (-1) 1
  let zeroRoot := cp.headD 0 == 0
  let rankOne := (List.range (n - 1)).all fun i => cp.getD i 0 == 0
  match irreducibleSmall cp with
  | some true => ("resolved", "I:irreducible incidence polynomial (empirical)")
  | _ =>
    if unitCircle then ("unresolved", "U:unit-circle root of the incidence polynomial (empirical)")
    else if zeroRoot && !rankOne then ("resolved", "Z:zero root, not rank-one (empirical)")
    else ("MISS", "R:rank-one incidence x^(N-1)(x-k) or undecided")

/-- Score the predictor on arbitrary substitutions (given as image lists); only closed graphs are scored. -/
def scorePredictor (cases : List (List (List Nat))) (maxStates maxLen : Nat) : IO Unit := do
  let mut tab : Std.HashMap (String × String) Nat := {}
  let mut skippedOpen := 0
  for images in cases do
    let N := images.length
    let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
      if h : x < N then some ⟨x, h⟩ else none
    let (_, closed, unres, _) := resolveStats (tabulateSubS σ0).f maxStates maxLen
    if !closed then skippedOpen := skippedOpen + 1
    else
      let truth := if unres > 0 then "unresolved" else "resolved"
      let (v, br) := predictor images maxStates maxLen
      let key := (br ++ " => " ++ v, truth)
      tab := tab.insert key (tab.getD key 0 + 1)
      if v == "MISS" then
        say s!"MISS images={images} charpoly={imagesCharPoly images} truth={truth}"
      else if v != truth then
        say s!"WRONG images={images} predicted={v} by {br} truth={truth}"
  for ((kb, truth), n) in tab.toList do
    say s!"SCORE {kb} | truth={truth} : {n}"
  say s!"SCORE non-closed (skipped): {skippedOpen}"

def predictRandomFor (N L count seed maxStates maxLen : Nat) : IO Unit := do
  let mut s := seed
  let mut cases : List (List (List Nat)) := []
  let mut tries := 0
  while cases.length < count && tries < count * 600 do
    tries := tries + 1
    let mut images : List (List Nat) := []
    for _ in List.range N do
      s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
      let len := (s / 65536) % L + 1
      let mut w : List Nat := []
      for _ in List.range len do
        s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
        w := ((s / 65536) % N) :: w
      images := images ++ [w]
    if primitiveImages images then cases := cases ++ [images]
  scorePredictor cases maxStates maxLen

/-- Divide a monic integer polynomial (low→high) by a monic divisor (low→high); `some quotient` if exact. -/
def divMonicZ (p d : List ℤ) : Option (List ℤ) := Id.run do
  let dd := d.length - 1
  let mut r := p.toArray
  let n := p.length - 1
  if n < dd then return none
  let mut q : Array ℤ := Array.replicate (n - dd + 1) 0
  let mut i := n
  while i ≥ dd do
    let c := r[i]!
    q := q.set! (i - dd) c
    for j in List.range (dd + 1) do
      r := r.set! (i - dd + j) (r[i - dd + j]! - c * (d.getD j 0))
    if i == 0 then break
    i := i - 1
  if (r.toList.any (· != 0)) then return none else return some q.toList

/-- Number of roots of an integer polynomial (low→high, degree ≥ 1, no roots on the imaginary axis assumed)
with negative real part, by exact Routh–Hurwitz; `none` if a zero first-column entry occurs. -/
def routhLeftQ (a : List ℚ) : Option Nat := Id.run do
  let co : List ℚ := a.reverse      -- high → low
  let n := co.length - 1
  if n == 0 then return some 0
  let mut row1 : Array ℚ := ((co.zipIdx.filter fun (_, i) => i % 2 == 0).map (·.1)).toArray
  let mut row2 : Array ℚ := ((co.zipIdx.filter fun (_, i) => i % 2 == 1).map (·.1)).toArray
  let mut first : List ℚ := [row1[0]!]
  for _ in List.range n do
    if row2.isEmpty || row2[0]! == 0 then
      first := first ++ [0]
      break
    first := first ++ [row2[0]!]
    let len := row1.size
    let mut nr : Array ℚ := #[]
    for k in List.range (len - 1) do
      let a1 := row1[k + 1]!
      let b1 := row2.getD (k + 1) 0
      nr := nr.push ((row2[0]! * a1 - row1[0]! * b1) / row2[0]!)
    let nr' := (nr.toList.reverse.dropWhile (· == 0)).reverse.toArray
    row1 := row2
    row2 := nr'
  if first.any (· == 0) then return none
  let changes := (first.zip first.tail).filter (fun (x, y) => (x > 0) != (y > 0)) |>.length
  return some (n - changes)

/-- Module type of the incidence polynomial: (S, U, K, E) = contracting, unit-circle, kernel and non-Perron expanding
root multiplicities; the Perron root is the one extra expanding root. `none` if undecided. -/
def moduleType (cp : List ℤ) : Option (Nat × Nat × Nat × Nat) := Id.run do
  let K := (cp.takeWhile (· == 0)).length
  let mut q := cp.drop K
  let mut U := 0
  let cyc : List (List ℤ) := [[-1, 1], [1, 1], [1, 1, 1], [1, 0, 1], [1, -1, 1]]
  for _ in List.range 6 do
    for d in cyc do
      match divMonicZ q d with
      | some q' => if q'.length ≥ 2 || q'.length == 1 then
          if q.length > d.length then
            q := q'; U := U + (d.length - 1)
      | none => pure ()
  let m := q.length - 1
  if m == 0 then return none
  -- Moebius: z = (1+w)/(1-w):  s(w) = sum a_i (1+w)^i (1-w)^(m-i)
  let mulP := fun (x y : List ℤ) => Id.run do
    let mut out : Array ℤ := Array.replicate (x.length + y.length - 1) 0
    for (a, i) in x.zipIdx do
      for (b, j) in y.zipIdx do
        out := out.set! (i + j) (out[i + j]! + a * b)
    return out.toList
  let powP := fun (base : List ℤ) (k : Nat) => (List.range k).foldl (fun acc _ => mulP acc base) [1]
  let mut s : List ℤ := List.replicate (m + 1) 0
  for (a, i) in q.zipIdx do
    let t := mulP (powP [1, 1] i) (powP [1, -1] (m - i))
    s := (List.range (m + 1)).map fun k => s.getD k 0 + a * t.getD k 0
  if m == 1 then return some (0, U, K, 0)
  let sQ : List ℚ := s.map (fun x => (x : ℚ))
  let shift := fun (t : ℚ) => Id.run do
    -- s(w + t) by Horner composition
    let mut acc : List ℚ := [0]
    for c in sQ.reverse do
      -- acc := acc * (w + t) + c
      let mulX := 0 :: acc
      let mulT := acc.map (· * t)
      let sum := (List.range (max mulX.length mulT.length)).map fun k => mulX.getD k 0 + mulT.getD k 0
      acc := (sum.zipIdx.map fun (x, k) => if k == 0 then x + c else x)
    return (acc.reverse.dropWhile (· == 0)).reverse
  let r0 := routhLeftQ sQ
  let tiny : ℚ := 1 / 1048576
  let rp := routhLeftQ (shift tiny)
  let rm := routhLeftQ (shift (-tiny))
  let ins : Option Nat := match r0 with
    | some v => some v
    | none => if rp == rm then rp else none
  match ins with
  | none => return none
  | some inside => return some (inside, U, K, m - inside - 1)

def typeScoreFor (N L count seed maxStates maxLen : Nat) : IO Unit := do
  let mut s := seed
  let mut found := 0
  let mut tries := 0
  while found < count && tries < count * 600 do
    tries := tries + 1
    let mut images : List (List Nat) := []
    for _ in List.range N do
      s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
      let len := (s / 65536) % L + 1
      let mut w : List Nat := []
      for _ in List.range len do
        s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
        w := ((s / 65536) % N) :: w
      images := images ++ [w]
    if primitiveImages images then
      let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
        if h : x < N then some ⟨x, h⟩ else none
      let (_, closed, unres, _) := resolveStats (tabulateSubS σ0).f maxStates maxLen
      if closed then
        found := found + 1
        let truth := if unres > 0 then "unresolved" else "resolved"
        match moduleType (imagesCharPoly images) with
        | some (S, U, K, E) => say s!"TYPE N={N} S={S} U={U} K={K} E={E} truth={truth} images={images}"
        | none => say s!"TYPE N={N} undecided truth={truth} charpoly={imagesCharPoly images} images={images}"

/-- Re-evaluate the truth of every case of a stored `TYPE ... images=[[..],..]` file with the current seed set
(language seeds only), printing old and new truth side by side. -/
def typeFileRecheck (path : String) (maxStates maxLen : Nat) : IO Unit := do
  let txt ← IO.FS.readFile path
  for line in txt.splitOn "\n" do
    match line.splitOn "images=" with
    | [pre, imgs] =>
      let body : String := String.ofList (((imgs.toList.dropWhile (· == '[')).reverse.dropWhile (· == ']')).reverse)
      let images : List (List Nat) := (body.splitOn "], [").map fun w => (w.splitOn ", ").filterMap String.toNat?
      let N := images.length
      if N ≥ 2 && primitiveImages images then
        let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
          if h : x < N then some ⟨x, h⟩ else none
        let (nst, closed, unres, _) := resolveStats (tabulateSubS σ0).f maxStates maxLen
        let truth := if !closed then "open" else if unres > 0 then "unresolved" else "resolved"
        let old := (pre.splitOn "truth=").getD 1 "?" |>.trimAscii.toString
        say s!"RECHECK old={old} new={truth} states={nst} {pre.trimAscii.toString} images={images}"
    | _ => pure ()

/-- Module type of the NON-closed random primitive substitutions (the ones the closed-graph classification dropped). -/
def typeOpenFor (N L count seed maxStates maxLen : Nat) : IO Unit := do
  let mut s := seed
  let mut found := 0
  let mut tries := 0
  while found < count && tries < count * 600 do
    tries := tries + 1
    let mut images : List (List Nat) := []
    for _ in List.range N do
      s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
      let len := (s / 65536) % L + 1
      let mut w : List Nat := []
      for _ in List.range len do
        s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
        w := ((s / 65536) % N) :: w
      images := images ++ [w]
    if primitiveImages images then
      let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
        if h : x < N then some ⟨x, h⟩ else none
      let (_, closed, _, _) := resolveStats (tabulateSubS σ0).f maxStates maxLen
      if !closed then
        found := found + 1
        let heads := images.map (·.head?)
        let lasts := images.map (·.getLast?)
        let ht := heads.eraseDups.length == 1 || lasts.eraseDups.length == 1
        match moduleType (imagesCharPoly images) with
        | some (S, U, K, E) => say s!"OPEN N={N} S={S} U={U} K={K} E={E} head-or-tail={ht} images={images}"
        | none => say s!"OPEN N={N} undecided head-or-tail={ht} charpoly={imagesCharPoly images} images={images}"

/-- Reduced row echelon form over ℚ; returns the matrix and its pivot columns. -/
def rrefQ (A : Array (Array ℚ)) : Array (Array ℚ) × List Nat := Id.run do
  let mut M := A
  let rows := A.size
  let cols := if rows == 0 then 0 else (A[0]!).size
  let mut piv : List Nat := []
  let mut r := 0
  for c in List.range cols do
    if r < rows then
      let mut p : Option Nat := none
      for i in List.range (rows - r) do
        if p.isNone && (M[r + i]!)[c]! != 0 then p := some (r + i)
      match p with
      | none => pure ()
      | some pi =>
        let tmp := M[r]!
        M := M.set! r M[pi]!
        M := M.set! pi tmp
        let pv := (M[r]!)[c]!
        M := M.set! r ((M[r]!).map (· / pv))
        for i in List.range rows do
          if i != r then
            let fct := (M[i]!)[c]!
            if fct != 0 then
              M := M.set! i (Array.zipWith (fun x y => x - fct * y) M[i]! M[r]!)
        piv := piv ++ [c]
        r := r + 1
  return (M, piv)

/-- Basis of the null space `{x | A x = 0}` over ℚ. -/
def nullspaceQ (A : Array (Array ℚ)) (cols : Nat) : List (Array ℚ) :=
  let (R, piv) := rrefQ A
  let free := (List.range cols).filter fun c => !piv.contains c
  free.map fun fc => Id.run do
    let mut x : Array ℚ := Array.replicate cols 0
    x := x.set! fc 1
    for (pc, i) in piv.zipIdx do
      x := x.set! pc (-((R[i]!)[fc]!))
    return x

/-- Incidence matrix `M[a][b] = number of letters a in the image of b`. -/
def incMatrixQ (images : List (List Nat)) : Array (Array ℚ) :=
  let N := images.length
  (Array.range N).map fun a => (Array.range N).map fun b => (((images[b]!).filter (· == a)).length : ℚ)

def matMulQ (X Y : Array (Array ℚ)) : Array (Array ℚ) :=
  let n := X.size
  (Array.range n).map fun i => (Array.range n).map fun j =>
    (List.range n).foldl (fun s k => s + (X[i]!)[k]! * (Y[k]!)[j]!) 0

/-- `c(M)` for an integer polynomial `c` (low→high). -/
def polyOfMatrix (c : List ℤ) (M : Array (Array ℚ)) : Array (Array ℚ) := Id.run do
  let n := M.size
  let I : Array (Array ℚ) := (Array.range n).map fun i => (Array.range n).map fun j => if i == j then 1 else 0
  let mut acc : Array (Array ℚ) := (Array.range n).map fun _ => Array.replicate n 0
  for a in c.reverse do
    let m := matMulQ acc M
    acc := (Array.range n).map fun i => (Array.range n).map fun j => (m[i]!)[j]! + (a : ℚ) * (I[i]!)[j]!
  return acc

/-- Left functionals (rows `f` with `f · c(M) = 0`) for each unit-circle factor of the incidence polynomial. -/
def neutralFunctionals (images : List (List Nat)) : List (Array ℚ) := Id.run do
  let M := incMatrixQ images
  let N := M.size
  let cp := imagesCharPoly images
  let cyc : List (List ℤ) := [[-1, 1], [1, 1], [1, 1, 1], [1, 0, 1], [1, -1, 1]]
  let mut out : List (Array ℚ) := []
  for c in cyc do
    if (divMonicZ (cp.drop (cp.takeWhile (· == 0)).length) c).isSome then
      let C := polyOfMatrix c M
      -- f C = 0  <=>  C^T f^T = 0
      let Ct : Array (Array ℚ) := (Array.range N).map fun i => (Array.range N).map fun j => (C[j]!)[i]!
      out := out ++ nullspaceQ Ct N
  return out

/-- Growth of the neutral-direction discrepancy: for `n = 0..L`, the maximum over letters `a` and prefixes `p` of `σ^n(a)` of
`max |F · parikh p|` over the functionals `F`.  Returns the sequence (stopping when words exceed `cap`). -/
def discrepancySeq (images : List (List Nat)) (Fs : List (Array ℚ)) (cap : Nat) : List ℚ := Id.run do
  let N := images.length
  let mut words : Array (Array Nat) := (Array.range N).map fun a => #[a]
  let mut out : List ℚ := []
  for _ in List.range 30 do
    let mut worst : ℚ := 0
    for w in words do
      let mut acc : Array ℚ := Array.replicate Fs.length 0
      for x in w.toList do
        acc := (Array.range Fs.length).map fun k => acc[k]! + (Fs[k]!)[x]!
        worst := max worst (acc.foldl (fun m v => max m (if v < 0 then -v else v)) 0)
    out := out ++ [worst]
    if (words.foldl (fun m w => max m w.size) 0) * (images.foldl (fun m w => max m w.length) 1) > cap then break
    words := words.map fun w => (w.toList.flatMap fun x => images[x]!).toArray
  return out

def driftFor (images : List (List Nat)) : IO Unit := do
  let Fs := neutralFunctionals images
  if Fs.isEmpty then
    say s!"DRIFT n/a (no unit-circle factor) images={images}"
  else
    let seq := discrepancySeq images Fs 40000
    let last := seq.getLast?.getD 0
    let k := seq.length
    let tailFlat := k ≥ 4 && (seq.drop (k - 3)).all (fun v => v == last)
    let verdict := if tailFlat then "bounded" else "drifting"
    say s!"DRIFT {verdict} levels={k} seq={seq.map fun q => s!"{q.num}/{q.den}"} images={images}"

/-- For every swap seed `(a b | b a)`, the number of components of `(σ^n(ab), σ^n(ba))` for `n = 1..L`
(stopping when the words exceed `cap`).  A seed whose component count stays 1 is a never-splitting pair. -/
def noSplitReport (images : List (List Nat)) (L cap : Nat) : IO Unit := do
  let N := images.length
  let σ0 : Substitution (Fin N) := fun a => ((images[a.val]?).getD []).filterMap fun x =>
    if h : x < N then some ⟨x, h⟩ else none
  let σ := (tabulateSubS σ0).f
  let mut anyStuck := false
  for a in List.range N do
    for b in List.range N do
      if a < b then
        match (if h : a < N then some (⟨a, h⟩ : Fin N) else none), (if h : b < N then some (⟨b, h⟩ : Fin N) else none) with
        | some fa, some fb =>
          let mut x : List (Fin N) := [fa, fb]
          let mut y : List (Fin N) := [fb, fa]
          let mut counts : List Nat := []
          let mut coinSeen := false
          for _ in List.range L do
            if x.length * 3 < cap then
              x := substituteWord σ x
              y := substituteWord σ y
              let comps := reducePairFast x y
              counts := counts ++ [comps.length]
              if comps.any (fun c => c.1.length == 1 && c.1 == c.2) then coinSeen := true
          let stuck := counts.length ≥ 5 && counts.all (· == 1)
          if stuck then anyStuck := true
          say s!"SEED ({a},{b}) components per level {counts} stuck(irreducible every level)={stuck} coincidence-seen={coinSeen}"
        | _, _ => pure ()
  say s!"NOSPLIT {images}: some seed never splits = {anyStuck}"

/-- Rational left functionals for the eigenvalues `+1` and `-1`, with their eigenvalue (`f M = λ f`). -/
def unitFunctionals (images : List (List Nat)) : List (Array ℚ × ℚ) := Id.run do
  let M := incMatrixQ images
  let N := M.size
  let cp := imagesCharPoly images
  let mut out : List (Array ℚ × ℚ) := []
  for (c, lam) in [([-1, 1], (1 : ℚ)), ([1, 1], (-1 : ℚ))] do
    if (divMonicZ (cp.drop (cp.takeWhile (· == 0)).length) c).isSome then
      let C := polyOfMatrix c M
      let Ct : Array (Array ℚ) := (Array.range N).map fun i => (Array.range N).map fun j => (C[j]!)[i]!
      out := out ++ (nullspaceQ Ct N).map fun v => (v, lam)
  return out

/-- Fibre label of the edge `(a,b) -> (σa[i], σb[j])`: Parikh vector of `σa[:i]` minus that of `σb[:j]`. -/
def edgeLabel (images : List (List Nat)) (a b i j : Nat) : Array Int := Id.run do
  let N := images.length
  let mut d : Array Int := Array.replicate N 0
  for x in (images[a]!).take i do d := d.set! x (d[x]! + 1)
  for y in (images[b]!).take j do d := d.set! y (d[y]! - 1)
  return d

/-- Exact sign of `g(β)` for an isolated Perron datum `β`: `0` iff `g` and `β`'s polynomial share the root,
otherwise refine the isolating interval until `g` has no root in it.  `none` only if the refinement budget runs out. -/
def signAtPA (g : PolyQ) (β : PA) : Option Int := Id.run do
  let g := g.normalize
  if g.coeffs.isEmpty then return some 0
  if g.coeffs.length == 1 then
    let c := g.coeffs.head!
    return some (if c > 0 then 1 else -1)
  let mut b := β
  for _ in List.range 5000 do
    let (p, lo, hi) := b
    let gg := polyGcd g p
    if gg.coeffs.length ≥ 2 && rootCount gg lo hi ≥ 1 then return some 0
    if rootCount g lo hi == 0 then
      let v := g.eval hi
      return some (if v > 0 then 1 else -1)
    b := paRefine b
  return none

instance : Inhabited PolyQ := ⟨PolyQ.zero⟩

/-- Determinant of a square matrix of polynomials (Laplace expansion along the first row). -/
def polyDetF : Nat → List (List PolyQ) → PolyQ
  | 0, _ => PolyQ.zero
  | fuel + 1, A =>
  match A with
  | [] => ⟨[1]⟩
  | row :: rest =>
    (row.zipIdx.foldl (fun (acc : PolyQ) (e, c) =>
      let minor := rest.map fun r => (r.zipIdx.filter (fun (_, j) => j != c)).map (·.1)
      let t := e.mul (polyDetF fuel minor)
      if c % 2 == 0 then acc.add t else acc.sub t) PolyQ.zero)

/-- A positive left Perron eigenvector `ℓ` (tile lengths) of the incidence matrix, as polynomials in `β`:
a row of `adj(xI - M)` evaluated at `β`.  `none` if no row has entries of one strict sign. -/
def perronLengthPolys (images : List (List Nat)) (β : PA) : Option (Array PolyQ) := Id.run do
  let N := images.length
  let M := incMatrixQ images
  let A : List (List PolyQ) := (List.range N).map fun i => (List.range N).map fun j =>
    (if i == j then (⟨[0, 1]⟩ : PolyQ) else PolyQ.zero).sub ⟨[(M[i]!)[j]!]⟩
  for r in List.range N do
    -- row r of adj(A): entry c is (-1)^(r+c) * det(A with row c and column r removed)
    let row : Array PolyQ := (Array.range N).map fun c =>
      let minor := ((A.zipIdx.filter (fun (_, i) => i != c)).map (·.1)).map fun rw =>
        (rw.zipIdx.filter (fun (_, j) => j != r)).map (·.1)
      let d := polyDetF (N + 1) minor
      if (r + c) % 2 == 0 then d else d.neg
    let signs := row.toList.map fun g => signAtPA g β
    if signs.all (· == some 1) then return some row
    if signs.all (· == some (-1)) then return some (row.map PolyQ.neg)
  return none

/-- Overlap guard of a base cycle (nodes `v_0..v_{k-1}`, edge `m : v_m -> v_{m+1}` with label `Δ_m`).  Real offset of the two
tiles obeys `x' = β x + ℓ·Δ`; an infinitely repeated cycle forces the periodic offset `x_m`, and every `x_m` must lie in the open
window `(-ℓ_a, ℓ_b)` of its node `(a,b)` (offset `x = s_a - s_b`).  Exact, cleared of the positive factor `β^k - 1`.  `none` = undecided. -/
def cycleGuard (N : Nat) (β : PA) (ℓ : Array PolyQ) (nodes : List Nat) (labels : List (Array Int)) : Option Bool := Id.run do
  let k := labels.length
  let P : PolyQ := (⟨List.replicate k (0 : ℚ) ++ [1]⟩ : PolyQ).sub ⟨[1]⟩
  let D : List PolyQ := labels.map fun d =>
    (List.range N).foldl (fun acc c => acc.add ((ℓ[c]!).scale ((d[c]! : Int) : ℚ))) PolyQ.zero
  let mut ok := true
  for m in List.range k do
    let v := nodes[m]!
    let a := v / N
    let b := v % N
    let S := (List.range k).foldl (fun (acc : PolyQ) t =>
      acc.sub ((⟨List.replicate (k - 1 - t) (0 : ℚ) ++ [1]⟩ : PolyQ).mul (D[(m + t) % k]!))) PolyQ.zero
    let h1 := S.add ((ℓ[a]!).mul P)
    let h2 := ((ℓ[b]!).mul P).sub S
    match signAtPA h1 β, signAtPA h2 β with
    | some s1, some s2 => if !(s1 == 1 && s2 == 1) then ok := false
    | _, _ => return none
  return some ok

/-- Holonomy of the base cycles of the letter-pair graph (every pair of occurrences, no overlap guard): for each simple
cycle `w` of length `k` and each unit functional `f` with eigenvalue `λ`, the neutral translation
`T(w) = Σ_i λ^(k-i) f(Δ_i)`.  Reports the number of simple cycles examined and how many have a nonzero translation. -/
def baseHolonomy (images : List (List Nat)) : IO Unit := do
  let Fs := unitFunctionals images
  let N := images.length
  if Fs.isEmpty then
    say s!"HOL n/a (no ±1 eigenvalue) images={images}"
    return
  -- nodes (a,b) encoded a*N+b; edges with labels
  let nodes := N * N
  let edges : Array (List (Nat × Array Int)) := (Array.range nodes).map fun v =>
    let a := v / N
    let b := v % N
    (List.range (images[a]!).length).flatMap fun i =>
      (List.range (images[b]!).length).map fun j =>
        ((images[a]!)[i]! * N + (images[b]!)[j]!, edgeLabel images a b i j)
  let β? : Option PA :=
    let q := reducePerronPoly ⟨(imagesCharPoly images).map (fun c => (c : ℚ))⟩
    (largestRootBracket q (((images.map (·.length)).foldl max 1 : Nat) + 1 : ℚ)).map fun (a, b) => (q, a, b)
  let ℓ? := β?.bind fun β => (perronLengthPolys images β)
  let mut cycles := 0
  let mut flagged := 0
  let mut nonzero := 0
  let mut undecided := 0
  let mut examples : List (List Nat) := []
  -- simple cycles by DFS from each root (smallest node in the cycle), path stored as node list, labels as list
  for root in List.range nodes do
    let mut stack : List (Nat × List Nat × List (Array Int)) := [(root, [root], [])]
    let mut fuel := 400000
    while fuel > 0 do
      fuel := fuel - 1
      match stack with
      | [] => break
      | (v, path, labs) :: rest =>
        stack := rest
        for (w, lab) in edges[v]! do
          if w == root then
            cycles := cycles + 1
            let ls := (lab :: labs).reverse          -- Δ_1 .. Δ_k
            let k := ls.length
            let bad := Fs.any fun (f, lam) =>
              lam ^ k == 1 &&
              let t := (ls.zipIdx.foldl (fun (s : ℚ) (d, i) =>
                s + lam ^ (k - 1 - i) * ((List.range N).foldl (fun (u : ℚ) (x : Nat) => u + (f[x]!) * (((d[x]!) : Int) : ℚ)) 0)) 0)
              t != 0 && lam ^ k == 1
            if bad then
              flagged := flagged + 1
              match β?, ℓ? with
              | some β, some ℓ =>
                match cycleGuard N β ℓ path.reverse ls with
                | some true =>
                  nonzero := nonzero + 1
                  if examples.length < 2 then examples := examples ++ [path.reverse ++ [w]]
                | some false => pure ()
                | none => undecided := undecided + 1
              | _, _ => undecided := undecided + 1
          else if w > root && !(path.contains w) && path.length < nodes then
            stack := (w, w :: path, lab :: labs) :: stack
  say s!"HOL cycles={cycles} flagged-unguarded={flagged} guarded-nonzero={nonzero} undecided={undecided} verdict={if nonzero > 0 then "drift" else if undecided > 0 then "undecided" else "no-drift"} images={images}"

/-- Ancestry of the frontier: for each unexpanded state, the chain of word lengths back to its seed,
and whether the seed's two words are legal (factors of the language). -/
def frontierReport (p : ParrySourceParam) (cap : Nat) : IO Unit := do
  let N := p.scan.N
  let σ : Substitution (Fin N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let letters := List.finRange N
  let lang := Id.run do
    let mut w : List (Fin N) := [⟨0, p.scan_pos⟩]
    for _ in List.range 40 do
      if w.length < 4000 then w := substituteWord σ w
    return w
  let pairs : Std.HashSet (List Nat) := (lang.zip lang.tail).foldl (fun s (a, b) => s.insert [a.val, b.val]) {}
  let seeds : List (List (Fin N) × List (Fin N)) :=
    (letters.flatMap fun i => (letters.filter (fun j => i.val < j.val)).map fun j => ([i, j], [j, i]))
  let mut ids : Std.HashMap (List Nat × List Nat) Nat := {}
  let mut states : Array (List (Fin N) × List (Fin N)) := #[]
  let mut parent : Array Nat := #[]
  let mut isSeed : Array Bool := #[]
  for s in seeds do
    ids := ids.insert (keyOf s) states.size
    states := states.push s; parent := parent.push 0; isSeed := isSeed.push true
  let mut qi := 0
  let mut tKids := 0
  let mut tKey := 0
  let mut tIns := 0
  while qi < states.size && states.size ≤ 20000 do
    let (u, v) := states[qi]!
    if u.length > 300 && qi == 75 then
      let a0 ← IO.monoMsNow
      let U := substituteWord σ u
      say s!"PROFILE |U|={U.length} t={(← IO.monoMsNow) - a0}"
      let a1 ← IO.monoMsNow
      let V := substituteWord σ v
      say s!"PROFILE |V|={V.length} t={(← IO.monoMsNow) - a1}"
      let a2 ← IO.monoMsNow
      let ks := reducePairFast U V
      say s!"PROFILE components={ks.length} t={(← IO.monoMsNow) - a2}"
      let a3 ← IO.monoMsNow
      let keys := ks.map keyOf
      say s!"PROFILE keys={keys.length} total key length={keys.foldl (fun a k => a + k.1.length) 0} t={(← IO.monoMsNow) - a3}"
      let a4 ← IO.monoMsNow
      let hits := keys.filter fun k => ids.contains k
      say s!"PROFILE hashmap hits={hits.length} t={(← IO.monoMsNow) - a4}"
      let a5 ← IO.monoMsNow
      let eqs := ks.filter fun c => c.1.length == 1 && c.1 == c.2
      say s!"PROFILE coincidences={eqs.length} t={(← IO.monoMsNow) - a5}"
    if u.length > 300 then say s!"MARK0 qi={qi} start"
    let tIter0 ← IO.monoMsNow
    let capOk := (substituteWord σ u).length ≤ cap
    let tIter1 ← IO.monoMsNow
    if capOk then
      let t0 ← IO.monoMsNow
      let kids := childrenFast σ (u, v)
      let nk := kids.length
      if u.length > 300 then say s!"MARK1 qi={qi} kids forced nk={nk}"
      let t1 ← IO.monoMsNow
      tKids := tKids + (t1 - t0)
      for c in kids do
        if !(c.1.length == 1 && c.1 == c.2) then
          let ta ← IO.monoMsNow
          let key := keyOf c
          let seen := ids.contains key
          let tb ← IO.monoMsNow
          tKey := tKey + (tb - ta)
          if !seen then
            ids := ids.insert key states.size
            states := states.push c; parent := parent.push qi; isSeed := isSeed.push false
          let tc ← IO.monoMsNow
          tIns := tIns + (tc - tb)
      if u.length > 300 then say s!"MARK2 qi={qi} loop done"
      let tIterEnd ← IO.monoMsNow
      if u.length > 300 then say s!"STATE qi={qi} |u|={u.length} children={nk} ms: kids={t1 - t0} capcheck={tIter1 - tIter0} whole-iteration={tIterEnd - tIter0} total-so-far kids={tKids} key={tKey} ins={tIns}"
    qi := qi + 1
    if qi % 5 == 0 then say s!"PROGRESS processed={qi} states={states.size} current |u|={u.length}"
  for j in List.range states.size do
    if (substituteWord σ (states[j]!).1).length > cap then
      let mut chain : List Nat := [(states[j]!).1.length]
      let mut cur := j
      let mut fuel := 200
      while !(isSeed[cur]!) && fuel > 0 do
        cur := parent[cur]!
        chain := (states[cur]!).1.length :: chain
        fuel := fuel - 1
      let (su, sv) := states[cur]!
      let legal := pairs.contains (su.map (·.val)) && pairs.contains (sv.map (·.val))
      say s!"FRONTIER state={j} |u|={(states[j]!).1.length} length chain from seed={chain} seed=({showW su}|{showW sv}) seed legal={legal}"
  let maxU := states.foldl (fun m s => max m s.1.length) 0
  say s!"FRONTIER rel={p.rel} cap={cap} states={states.size} processed={qi} queue-emptied={decide (qi == states.size)} max |u|={maxU}"

def frontierFor (rel : List ℤ) (cap : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => frontierReport (ParrySourceParam.ofCertified rel inv hi C hC) cap

/-- Self-test: the linear-time decomposition equals the project's `children` on every face state
(of length ≤ 40) of the row. -/
def fastCheck (p : ParrySourceParam) : IO Unit := do
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let states := faceStates σ 2000 120
  let mut ok := 0
  let mut bad := 0
  for s in states.toList do
    if s.1.length ≤ 40 then
      if children σ s == childrenFast σ s then ok := ok + 1 else bad := bad + 1
  say s!"FASTCHECK rel={p.rel} states compared={ok + bad} equal={ok} different={bad}"

def fastCheckFor (rel : List ℤ) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => fastCheck (ParrySourceParam.ofCertified rel inv hi C hC)

def benchReport (p : ParrySourceParam) : IO Unit := do
  let N := p.scan.N
  let raw : Substitution (Fin N) := derivedSubstitution (parrySchema.at () ()) p
  let σ := (tabulateSubS raw).f
  let time := fun (label : String) (act : Unit → Nat) => do
    let t0 ← IO.monoMsNow
    let mut s := 0
    for _ in List.range 20 do s := s + act ()
    let t1 ← IO.monoMsNow
    say s!"BENCH {label}: {(t1 - t0)} ms for 20 reps (checksum {s})"
  let mut w : List (Fin N) := [⟨0, p.scan_pos⟩, ⟨1 % N, Nat.mod_lt _ p.scan_pos⟩]
  for _ in List.range 6 do w := substituteWord σ w
  say s!"BENCH word length {w.length}"
  time "raw sigma on 200 letters" fun _ => ((w.take 200).flatMap raw).length
  time "tabulated sigma on 200 letters" fun _ => ((w.take 200).flatMap σ).length
  time "substituteWord (tabulated) full word" fun _ => (substituteWord σ w).length
  let v := w.reverse
  time "reducePairFast on U,V (full)" fun _ => (reducePairFast (substituteWord σ w) (substituteWord σ v)).length
  time "keyOf" fun _ => (keyOf (w, v)).1.length
  let hm : Std.HashMap (List Nat × List Nat) Nat := ({} : Std.HashMap _ _).insert (keyOf (w, v)) 1
  time "hashmap contains" fun _ => if hm.contains (keyOf (w, v)) then 1 else 0

def benchFor (rel : List ℤ) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => benchReport (ParrySourceParam.ofCertified rel inv hi C hC)

def quotCapFor (rel : List ℤ) (seedLen cap : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC =>
      let p := ParrySourceParam.ofCertified rel inv hi C hC
      let (rows, frontier) := faceRowsQuotientF p seedLen 20000 cap
      let big := (sccs rows).foldl (fun m c => max m c.size) 0
      match domPerronQuiet rows with
      | none => say s!"QUOTCAP rel={rel} states={rows.size} frontier={frontier} acyclic"
      | some (q, lo, hi) =>
        say s!"QUOTCAP rel={rel} N={p.scan.N} states={rows.size} frontier={frontier} largest SCC={big} {if q.isZero then "CW" else "charpoly degree " ++ toString (intCoeffs (reducePerronPoly q)).length} root in ({showQ lo}, {showQ hi}]"

/-! ## what the multiplicity in the intertwiner is

`R[v,x] > 1` means the same contact class `(d,b,b')` occurs at several alignment positions of one
face state.  Two alignments `(i,j)` and `(i',j')` of the same class have equal displacement
`P^u_i - P^v_j = P^u_{i'} - P^v_{j'}`, i.e. the segments `u[i:i']` and `v[j:j']` have equal tile-length
vector.  This mode lists such repeats and tests whether the two segments are Parikh-equal (a shifted
balanced pair), and reports the distribution of multiplicities. -/

def staircasePos (p : ParrySourceParam) (u v : List (Fin p.scan.N)) :
    List (Nat × Nat × NVert p.rel p.scan.N) := Id.run do
  let O := proposalOracle p
  let wd := cachedWeightData p
  let W : Fin p.scan.N → QV p.rel := fun b => (wd.down b).down
  let prefSums := fun (w : List (Fin p.scan.N)) =>
    (w.foldl (fun (acc : List (QV p.rel)) a => acc ++ [(acc.getLast!) + W a]) [fun _ => 0]).toArray
  let Pu := prefSums u
  let Pv := prefSums v
  let z : Fin p.scan.N := ⟨0, p.scan_pos⟩
  let ua := u.toArray
  let va := v.toArray
  let mut out : List (Nat × Nat × NVert p.rel p.scan.N) := []
  let mut j0 := 0
  for i in List.range ua.size do
    while j0 < va.size && !(posTest O (Pv[j0]! + W (va.getD j0 z) - Pu[i]!)) do j0 := j0 + 1
    let mut j := j0
    while j < va.size && posTest O (Pu[i]! + W (ua.getD i z) - Pv[j]!) do
      out := (i, j, matVert (Pu[i]! - Pv[j]!, ua.getD i z, va.getD j z)) :: out
      j := j + 1
  return out.reverse

def multReport (p : ParrySourceParam) (maxLen : Nat) : IO Unit := do
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let states := faceStates σ 2000 maxLen
  let mut dist : Std.HashMap Nat Nat := {}
  let mut shown := 0
  let mut balancedRepeats := 0
  let mut repeats := 0
  for (u, v) in states.toList do
    if u.length ≤ maxLen then
      let pos := staircasePos p u v
      let mut groups : Std.HashMap (List ℤ) (List (Nat × Nat)) := {}
      for (i, j, x) in pos do
        groups := groups.insert (vertKey x) ((groups.getD (vertKey x) []) ++ [(i, j)])
      for (k, ps) in groups.toList do
        dist := dist.insert ps.length (dist.getD ps.length 0 + 1)
        if ps.length ≥ 2 then
          let (i1, j1) := ps.head!
          let (i2, j2) := ps.getLast!
          let su := (u.drop i1).take (i2 - i1)
          let sv := (v.drop j1).take (j2 - j1)
          let bal := su.length == sv.length && (List.finRange p.scan.N).all fun a => su.count a == sv.count a
          repeats := repeats + 1
          if bal then balancedRepeats := balancedRepeats + 1
          if shown < 6 then
            shown := shown + 1
            say s!"MULT state u={showW u} v={showW v} class={k.length} positions={ps} shift={ps.map fun (i, j) => (i : Int) - j} segments Parikh-equal={bal}"
  say s!"MULT rel={p.rel} multiplicity distribution (value:count)={dist.toList.toArray.qsort (fun a b => a.1 < b.1) |>.toList} repeats={repeats} of which segments Parikh-equal={balancedRepeats}"

def multFor (rel : List ℤ) (maxLen : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => multReport (ParrySourceParam.ofCertified rel inv hi C hC) maxLen

/-! ## data-derived recurrence guess (general version of the project's table)

For the actual proposed graph `A` (the project's adjacency on `Z`), the all-ones vector has a minimal
annihilating polynomial `m(x) = x^L q(x)`, `q(0) ≠ 0`.  Compute it by exact Krylov elimination
(`x_k = A^k 1`, first linear dependency), and feed `(q, L)` to the project's own
`recurrentTailWeights`, which evaluates the weights in closed form and rechecks positivity and the
unit drift residual.  The result is still only a proposal: `neighborCheck` decides. -/

/-- Like `Elim.add` but returns the dependency relation numerically. -/
def Elim.addRel (E : Elim) (rid : Nat) (row : SVec) : Elim × Option (List (Nat × ℚ)) := Id.run do
  let mut v := row
  let mut combo : SVec := ({} : SVec).insert rid 1
  let mut fuel := E.piv.size + 2
  while fuel > 0 do
    fuel := fuel - 1
    match svecMinKey v with
    | none => break
    | some c =>
      match E.piv.find? (·.1 == c) with
      | none => break
      | some (_, pv, pc) =>
        let f := v.getD c 0 / pv.getD c 1
        v := svecAxpy f pv v
        combo := svecAxpy f pc combo
  match svecMinKey v with
  | some c => return ({ E with piv := E.piv.push (c, v, combo) }, none)
  | none => return (E, some combo.toList)

/-- Minimal recurrence of the all-ones path counts: `(coefficients of q, L)`. -/
def krylovRecurrence (rows : Array (List Nat)) (maxDegree : Nat) : Option NeighborPathRecurrence := Id.run do
  let n := rows.size
  let mut x : Array ℚ := Array.replicate n 1
  let mut E : Elim := { name := "krylov" }
  for k in List.range (maxDegree + 1) do
    let sv : SVec := (List.range n).foldl (fun m i => if x[i]! == 0 then m else m.insert i x[i]!) {}
    let (E', rel) := E.addRel k sv
    E := E'
    match rel with
    | some r =>
      -- relation Σ r_i x_i = 0 with r_k ≠ 0
      let rk := (r.find? (·.1 == k)).map (·.2) |>.getD 0
      if rk == 0 then return none
      let coeffs : List ℚ := (List.range (k + 1)).map fun i => ((r.find? (·.1 == i)).map (·.2) |>.getD 0) / rk
      if coeffs.any (fun c => c.den != 1) then return none
      let ints : List ℤ := coeffs.map (·.num)
      let L := (ints.takeWhile (· == 0)).length
      return some ⟨ints.drop L, L⟩
    | none => pure ()
    x := rows.map fun row => row.foldl (fun s j => s + x[j]!) 0
  return none

/-- Build the project's `NeighborData` for a row, with the weights from the data-derived
closed-form recurrence, then run the project's `neighborCheck`. -/
def krylovAccept (p : ParrySourceParam) (s : ℚ) (graphFuel : Nat) : IO Unit := do
  let began ← IO.monoMsNow
  let O := proposalOracle p
  let edges := edgesOf p
  let mut contraction : Option (ℕ × (Fin p.rel.length → Fin p.rel.length → ℚ) × ℚ) := none
  for k in List.range 40 do
    if contraction.isNone then
      let bnd := matrixDataFn (bndMatrixData O (k+1))
      let theta := ((List.finRange p.rel.length).map fun i =>
        ((List.finRange p.rel.length).map fun j => bnd i j).sum).foldl max 0
      if theta ≤ 1/2 then contraction := some (k+1, bnd, theta)
  let some (K, bnd, θ) := contraction | say s!"KRYLOV rel={p.rel} contraction budget exhausted"
  let a := (List.range K).map (digitBound O edges)
  let ρ := a.sum / (1 - θ)
  let Rb := (searchUp (fun r => (List.finRange p.rel.length).all fun i => absLeOne O (rq p.rel i) r) (1/64) 60 12).getD 0
  let Eb := (searchUp (fun r => (List.finRange p.scan.N).all fun b => absLeOne O (wvec p b) r) (1/64) 60 12).getD 0
  let some Plow := derivativeLower p 60 | say s!"KRYLOV rel={p.rel} derivative budget exhausted"
  let B := ⌈2*ρ+Eb*Rb/Plow⌉₊
  let starts := stripStartVerts p ρ B
  say s!"KRYLOV rel={p.rel} K={K} B={B} starts={starts.length} ms={(← IO.monoMsNow) - began}"
  let some Z := nbfsFast edges O ρ localizedFractionOutside graphFuel starts |
    say s!"KRYLOV rel={p.rel} graph exceeded fuel {graphFuel}"
  say s!"KRYLOV rel={p.rel} closed graph |Z|={Z.length} ms={(← IO.monoMsNow) - began}"
  let rows := neighborAdjacency edges Z
  match krylovRecurrence rows 200 with
  | none => say s!"KRYLOV rel={p.rel} MISS: no integral minimal recurrence of degree ≤ 200"
  | some g =>
    say s!"KRYLOV rel={p.rel} recurrence degree={g.coefficients.length - 1} transient L={g.transientDepth} ms={(← IO.monoMsNow) - began}"
    match recurrentTailWeights rows s g with
    | none => say s!"KRYLOV rel={p.rel} MISS: closed-form weights failed positivity or unit drift residual at s={showQ s}"
    | some u =>
      let D : NeighborData p := ⟨K, bnd, a, θ, ρ, Rb, Eb, Plow, B, s, Z, u.toList⟩
      let ok := neighborCheck p D
      say s!"KRYLOV rel={p.rel} closed-form weights; neighborCheck={ok} (=> pmult = 1 by pmult_eq_one_of_neighborCheck when true) ms={(← IO.monoMsNow) - began}"

def krylovFor (rel : List ℤ) (graphFuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => krylovAccept (ParrySourceParam.ofCertified rel inv hi C hC) C.slab.lower graphFuel

/-- Completeness probe: survivors of the project's own closed graph `Z` (box starts, loose radius)
against the core (alignments of face states, with mirrors). -/
def complProbe (p : ParrySourceParam) (maxLen graphFuel : Nat) : IO Unit := do
  let O := proposalOracle p
  let edges := edgesOf p
  let some ρ := stageRho p | say "COMPL stage contraction budget exhausted"
  let mut contraction : Option (ℕ × ℚ) := none
  for k in List.range 40 do
    if contraction.isNone then
      let bnd := matrixDataFn (bndMatrixData O (k+1))
      let theta := ((List.finRange p.rel.length).map fun i =>
        ((List.finRange p.rel.length).map fun j => bnd i j).sum).foldl max 0
      if theta ≤ 1/2 then contraction := some (k+1, theta)
  let Rb := (searchUp (fun r => (List.finRange p.rel.length).all fun i => absLeOne O (rq p.rel i) r) (1/64) 60 12).getD 0
  let Eb := (searchUp (fun r => (List.finRange p.scan.N).all fun b => absLeOne O (wvec p b) r) (1/64) 60 12).getD 0
  let some Plow := derivativeLower p 60 | say "COMPL derivative budget exhausted"
  let B := ⌈2*ρ+Eb*Rb/Plow⌉₊
  let starts := stripStartVerts p ρ B
  let some Z := nbfsFast edges O ρ localizedFractionOutside graphFuel starts | say "COMPL graph exceeded fuel"
  let zs := Z.toArray
  let rows := inducedRows edges zs
  let (alive, _) := survivors rows
  let core := (staircaseCandidates p maxLen).toArray.map (·.2)
  let coreKeys : Std.HashSet (List ℤ) := core.foldl (fun s v => s.insert (vertKey v)) {}
  let survIdx := (List.range zs.size).filter fun i => alive[i]!
  let survNotCore := survIdx.filter fun i => match zs[i]? with | some v => !(coreKeys.contains (vertKey v)) | none => false
  let zKeys : Std.HashSet (List ℤ) := zs.foldl (fun s v => s.insert (vertKey v)) {}
  let coreNotInZ := core.filter fun v => !(zKeys.contains (vertKey v))
  say s!"COMPL rel={p.rel} |Z|={zs.size} survivors={survIdx.length} core={core.size} survivors-not-core={survNotCore.length} core-not-in-Z={coreNotInZ.size}"
  for i in survNotCore.take 8 do
    match zs[i]? with
    | some v => say s!"COMPL survivor-not-core {showV v}"
    | none => pure ()

def complFor (rel : List ℤ) (maxLen graphFuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => complProbe (ParrySourceParam.ofCertified rel inv hi C hC) maxLen graphFuel

/-- All irreducible balanced pairs of words of length `2..L` (distinct, equal Parikh, no proper
balanced prefix), as extra seeds. -/
def richSeeds (N : ℕ) (L : Nat) : List (List (Fin N) × List (Fin N)) :=
  let words := allShortWords N L
  words.flatMap fun u => words.filterMap fun v =>
    if u.length ≥ 2 && u.length == v.length && u != v &&
       (List.finRange N).all (fun a => u.count a == v.count a) &&
       (List.range (u.length - 1)).all (fun k0 =>
         let k := k0 + 1
         !((List.finRange N).all fun a => (u.take k).count a == (v.take k).count a))
    then some (u, v) else none

/-- Same seeds as `richSeeds`, generated by grouping words of each length by Parikh vector. -/
def richSeedsFast (N : ℕ) (L : Nat) : List (List (Fin N) × List (Fin N)) := Id.run do
  let mut out : List (List (Fin N) × List (Fin N)) := []
  for len in List.range (L + 1) do
    if len ≥ 2 then
      let words := (List.range len).foldl (fun (ws : List (List (Fin N))) _ =>
        ws.flatMap fun w => (List.finRange N).map fun a => a :: w) [[]]
      let groups : Std.HashMap (List Nat) (List (List (Fin N))) :=
        words.foldl (fun m w => m.insert ((List.finRange N).map fun a => w.count a)
          (w :: (m.getD ((List.finRange N).map fun a => w.count a) []))) {}
      for (_, ws) in groups.toList do
        for u in ws do
          for v in ws do
            if u != v then
              -- irreducible: no proper prefix with equal Parikh
              let ok := (List.range (len - 1)).all fun k0 =>
                let k := k0 + 1
                !((List.finRange N).all fun a => (u.take k).count a == (v.take k).count a)
              if ok then out := (u, v) :: out
  return out

def faceStatesFrom {N : ℕ} (σ : Substitution (Fin N)) (seeds : List (List (Fin N) × List (Fin N)))
    (maxStates maxLen : Nat) : Array (List (Fin N) × List (Fin N)) := Id.run do
  let mut ids : Std.HashMap (List Nat × List Nat) Nat := {}
  let mut states : Array (List (Fin N) × List (Fin N)) := #[]
  for s in seeds do
    if !(ids.contains (keyOf s)) then
      ids := ids.insert (keyOf s) states.size
      states := states.push s
  let mut qi := 0
  while qi < states.size && states.size ≤ maxStates do
    let (u, v) := states[qi]!
    if (substituteWord σ u).length ≤ maxLen then
      for c in childrenFast σ (u, v) do
        if !(c.1.length == 1 && c.1 == c.2) then
          let key := keyOf c
          if !(ids.contains key) then
            ids := ids.insert key states.size
            states := states.push c
    qi := qi + 1
  return states

/-- All factors of length ≤ `L` of a long prefix of the language of `σ` (letters as `Nat` lists). -/
def legalFactors {N : ℕ} (σ : Substitution (Fin N)) (L : Nat) : Std.HashSet (List Nat) := Id.run do
  let mut w : List (Fin N) := if h : 0 < N then [⟨0, h⟩] else []
  for _ in List.range 60 do
    if w.length < 20000 then w := substituteWord σ w
  let a := (w.map (·.val)).toArray
  let mut s : Std.HashSet (List Nat) := {}
  for i in List.range a.size do
    for l in List.range L do
      if i + l + 1 ≤ a.size then
        s := s.insert ((a.extract i (i + l + 1)).toList)
  return s

def legalSeeds {N : ℕ} (σ : Substitution (Fin N)) (L : Nat) : List (List (Fin N) × List (Fin N)) :=
  let fac := legalFactors σ L
  (richSeeds N L).filter fun s => fac.contains (s.1.map (·.val)) && fac.contains (s.2.map (·.val))

def complRich (p : ParrySourceParam) (L maxLen graphFuel : Nat) : IO Unit := do
  let O := proposalOracle p
  let edges := edgesOf p
  let some ρ := stageRho p | say "COMPL2 stage contraction budget exhausted"
  let Rb := (searchUp (fun r => (List.finRange p.rel.length).all fun i => absLeOne O (rq p.rel i) r) (1/64) 60 12).getD 0
  let Eb := (searchUp (fun r => (List.finRange p.scan.N).all fun b => absLeOne O (wvec p b) r) (1/64) 60 12).getD 0
  let some Plow := derivativeLower p 60 | say "COMPL2 derivative budget exhausted"
  let B := ⌈2*ρ+Eb*Rb/Plow⌉₊
  let some Z := nbfsFast edges O ρ localizedFractionOutside graphFuel (stripStartVerts p ρ B) | say "COMPL2 graph exceeded fuel"
  let zs := Z.toArray
  let (alive, _) := survivors (inducedRows edges zs)
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let N := p.scan.N
  let letters := List.finRange N
  let swaps : List (List (Fin N) × List (Fin N)) :=
    letters.flatMap fun i => (letters.filter (fun j => i.val < j.val)).map fun j => ([i, j], [j, i])
  let seeds := swaps ++ (if (← IO.getEnv "RAVEL_LEGAL") == some "1" then legalSeeds σ L else richSeedsFast N L)
  let states := faceStatesFrom σ seeds 4000 maxLen
  let mut coreMap : Std.HashMap (List ℤ) (NVert p.rel p.scan.N) := {}
  for (u, v) in states.toList do
    if u.length ≤ maxLen then
      for x in staircase p u v do
        if !(x.1 = 0 ∧ x.2.1 = x.2.2) then
          coreMap := coreMap.insert (vertKey x) x
      let m := (u, v)
      let _ := m
  let core := coreMap.toArray.map (·.2)
  let coreKeys : Std.HashSet (List ℤ) := core.foldl (fun s v => s.insert (vertKey v)) {}
  let survIdx := (List.range zs.size).filter fun i => alive[i]!
  let survNotCore := survIdx.filter fun i => match zs[i]? with | some v => !(coreKeys.contains (vertKey v)) | none => false
  say s!"COMPL2 rel={p.rel} seeds={seeds.length} states={states.size} core={core.size} |Z|={zs.size} survivors={survIdx.length} survivors-not-core={survNotCore.length}"

def complRichFor (rel : List ℤ) (L maxLen graphFuel : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => complRich (ParrySourceParam.ofCertified rel inv hi C hC) L maxLen graphFuel

/-- Entry states: irreducible balanced pairs of length ≤ `Lshow` that are not a (non-coincidence)
component of the substitution of any irreducible balanced pair of length ≤ `L`. -/
def entryReport (p : ParrySourceParam) (L Lshow : Nat) : IO Unit := do
  let σ : Substitution (Fin p.scan.N) := (tabulateSubS (derivedSubstitution (parrySchema.at () ()) p)).f
  let N := p.scan.N
  let seeds := richSeeds N L
  let mut childKeys : Std.HashSet (List Nat × List Nat) := {}
  for (u, v) in seeds do
    for c in childrenFast σ (u, v) do
      childKeys := childKeys.insert (keyOf c)
  let entries := seeds.filter fun s => s.1.length ≤ Lshow && !(childKeys.contains (keyOf s))
  say s!"ENTRY rel={p.rel} seeds(L={L})={seeds.length} entry states of length ≤ {Lshow}: {entries.length}"
  -- one orientation per unordered pair
  for (u, v) in entries do
    if decide (u.map (·.val) < v.map (·.val)) then
      say s!"ENTRY u={showW u} v={showW v}"

def entryFor (rel : List ℤ) (L Lshow : Nat) : IO Unit := do
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => say "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => say "outside the irreducible-Pisot law"
    | .budgetExhausted n => say s!"certificate budget exhausted: {n}"
    | .certified C hC => entryReport (ParrySourceParam.ofCertified rel inv hi C hC) L Lshow

end Implementation.Substitutions

/-- Usage: `STATES LEN rel c0 c1 ...` (Parry row) or `STATES LEN sub "0,1;2;0"` (images of each letter). -/
def main (args : List String) : IO Unit := do
  let maxStates := (args[0]?.bind String.toNat?).getD 600
  let maxLen := (args[1]?.bind String.toNat?).getD 400
  match args[2]? with
  | some "entry" =>
    let L := (args[3]?.bind String.toNat?).getD 8
    let Ls := (args[4]?.bind String.toNat?).getD 6
    Implementation.Substitutions.entryFor ((args.drop 5).filterMap String.toInt?) L Ls
  | some "compl2" =>
    let L := (args[3]?.bind String.toNat?).getD 3
    Implementation.Substitutions.complRichFor ((args.drop 4).filterMap String.toInt?) L 80 20000
  | some "compl" =>
    Implementation.Substitutions.complFor ((args.drop 3).filterMap String.toInt?) 60 20000
  | some "krylov" =>
    Implementation.Substitutions.krylovFor ((args.drop 3).filterMap String.toInt?) 20000
  | some "mult" =>
    let maxL := (args[3]?.bind String.toNat?).getD 200
    Implementation.Substitutions.multFor ((args.drop 4).filterMap String.toInt?) maxL
  | some "quotcap" =>
    let seedLen := (args[3]?.bind String.toNat?).getD 3
    let cap := (args[4]?.bind String.toNat?).getD 100000
    Implementation.Substitutions.quotCapFor ((args.drop 5).filterMap String.toInt?) seedLen cap
  | some "bench" =>
    Implementation.Substitutions.benchFor ((args.drop 3).filterMap String.toInt?)
  | some "fastcheck" =>
    Implementation.Substitutions.fastCheckFor ((args.drop 3).filterMap String.toInt?)
  | some "frontier" =>
    let cap := (args[3]?.bind String.toNat?).getD 400
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.frontierFor rel cap
  | some "rankrel" =>
    Implementation.Substitutions.rankRelFor ((args.drop 3).filterMap String.toInt?) 3000 5000
  | some "canon" =>
    Implementation.Substitutions.canonFor ((args.drop 3).filterMap String.toInt?) 3000 5000
    Implementation.Substitutions.canonFor ((args.drop 3).filterMap String.toInt?) 3000 5000 true
  | some "depth" =>
    let rel := (args.drop 3).filterMap String.toInt?
    Implementation.Substitutions.depthFor rel 3000 5000
  | some "facecap" =>
    let caps := ((args[3]?.getD "100,200,400,800").splitOn ",").filterMap String.toNat?
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.faceCapFor rel caps
  | some "inter" =>
    let maxL := (args[3]?.bind String.toNat?).getD 60
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.intertwineFor rel maxL
  | some "radius" =>
    let maxL := (args[3]?.bind String.toNat?).getD 60
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.radiusFor rel maxL 0
  | some "dump" =>
    let maxL := (args[3]?.bind String.toNat?).getD 60
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.dumpFor rel maxL 20000
  | some "fine" =>
    let maxL := (args[3]?.bind String.toNat?).getD 60
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.fineFor rel maxL 20000
  | some "exact" =>
    let maxL := (args[3]?.bind String.toNat?).getD 60
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.exactFor rel maxL
  | some "stair" =>
    let maxL := (args[3]?.bind String.toNat?).getD 60
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.staircaseFor rel maxL 20000
  | some "cmp" =>
    let k := (args[3]?.bind String.toNat?).getD 8
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.compareFor rel k
  | some "gtest" =>
    let L := (args[3]?.bind String.toNat?).getD 12
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.guidedTestFor rel L 200000
  | some "guided" =>
    let L := (args[3]?.bind String.toNat?).getD 12
    let walkFuel := (args[4]?.bind String.toNat?).getD 200000
    let wordFuel := (args[5]?.bind String.toNat?).getD 20000
    let rel := (args.drop 6).filterMap String.toInt?
    Implementation.Substitutions.guidedFor rel L walkFuel wordFuel 20000
  | some "checked" =>
    let fuel := (args[3]?.bind String.toNat?).getD 20000
    let kcap := (args[4]?.bind String.toNat?).getD 30
    let zfuel := (args[5]?.bind String.toNat?).getD 20000
    let rel := (args.drop 6).filterMap String.toInt?
    Implementation.Substitutions.checkedFor rel fuel kcap zfuel
  | some "closure" =>
    let fuel := (args[3]?.bind String.toNat?).getD 20000
    let rel := (args.drop 4).filterMap String.toInt?
    Implementation.Substitutions.closureFor rel fuel
  | some "first" =>
    let fuel := (args[3]?.bind String.toNat?).getD 20000
    let kcap := (args[4]?.bind String.toNat?).getD 30
    let full := (args[5]?.bind String.toNat?).getD 0 != 0
    let rel := (args.drop 6).filterMap String.toInt?
    Implementation.Substitutions.firstFor rel fuel kcap full
  | some "rankrelsub" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.rankRelSubFor images maxStates maxLen
  | some "scan" =>
    Implementation.Substitutions.scanFor ((args[3]?.bind String.toNat?).getD 2) ((args[4]?.bind String.toNat?).getD 3) maxStates maxLen
  | some "arr" =>
    let cols := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.arrangementsFor cols maxStates maxLen
  | some "scanquad" =>
    Implementation.Substitutions.scanQuadFor ((args[3]?.bind String.toNat?).getD 2) maxStates maxLen
  | some "latt" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.lattFor images maxStates maxLen
  | some "dump2" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.dumpUnresolved images maxStates maxLen
  | some "wide" =>
    Implementation.Substitutions.wideFor ((args[3]?.bind String.toNat?).getD 3) ((args[4]?.bind String.toNat?).getD 3) maxStates maxLen ((args[5]?.bind String.toNat?).getD 1) ((args.drop 6).filterMap String.toInt?)
  | some "ret" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.retFor images maxStates maxLen
  | some "retwide" =>
    Implementation.Substitutions.retWideFor ((args[3]?.bind String.toNat?).getD 3) ((args[4]?.bind String.toNat?).getD 2) maxStates maxLen ((args[5]?.bind String.toNat?).getD 1)
  | some "retcls" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.retClassesFor images maxStates maxLen
  | some "randwide" =>
    Implementation.Substitutions.randWideFor ((args[3]?.bind String.toNat?).getD 4) ((args[4]?.bind String.toNat?).getD 3) ((args[5]?.bind String.toNat?).getD 200) ((args[6]?.bind String.toNat?).getD 1) maxStates maxLen
  | some "latintest" =>
    Implementation.Substitutions.latinTest ((args[3]?.bind String.toNat?).getD 3) ((args[4]?.bind String.toNat?).getD 0) ((args[5]?.bind String.toNat?).getD 1) maxStates maxLen
  | some "latinodd" =>
    Implementation.Substitutions.latinOdd ((args[3]?.bind String.toNat?).getD 4) ((args[4]?.bind String.toNat?).getD 6000) ((args[5]?.bind String.toNat?).getD 3) maxStates maxLen
  | some "latinfactor" =>
    Implementation.Substitutions.latinFactor ((args[3]?.bind String.toNat?).getD 4) ((args[4]?.bind String.toNat?).getD 6000) ((args[5]?.bind String.toNat?).getD 3) maxStates maxLen
  | some "rigiddebug" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.say s!"RIGID factors={Implementation.Substitutions.letterFactors images} automorphisms={Implementation.Substitutions.letterAutomorphisms images} partitions={Implementation.Substitutions.setPartitions images.length}"
  | some "unres" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.unresStructureSub images maxStates maxLen
  | some "letterchain" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.letterChainFor images
  | some "firstcoin" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.firstCoincidenceSub images ((args[4]?.bind String.toNat?).getD 6) 200000
  | some "uspan" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.unresSpanSub images maxStates maxLen
  | some "twist" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.twistSub images maxStates maxLen
  | some "predict" =>
    Implementation.Substitutions.predictRandomFor ((args[3]?.bind String.toNat?).getD 3) ((args[4]?.bind String.toNat?).getD 3) ((args[5]?.bind String.toNat?).getD 300) ((args[6]?.bind String.toNat?).getD 11) maxStates maxLen
  | some "typescore" =>
    Implementation.Substitutions.typeScoreFor ((args[3]?.bind String.toNat?).getD 3) ((args[4]?.bind String.toNat?).getD 3) ((args[5]?.bind String.toNat?).getD 300) ((args[6]?.bind String.toNat?).getD 11) maxStates maxLen
  | some "typefile" =>
    Implementation.Substitutions.typeFileRecheck (args[3]?.getD "") maxStates maxLen
  | some "mtdebug" =>
    let cp := (args[3]?.getD "").splitOn "," |>.filterMap String.toInt?
    Implementation.Substitutions.say s!"MTDEBUG cp={cp} moduleType={Implementation.Substitutions.moduleType cp} routh0={Implementation.Substitutions.routhLeftQ [(-4 : ℚ), 8, 0, 4]} routhShiftPlus={Implementation.Substitutions.routhLeftQ [(-4 : ℚ) + 8 * (1/1048576) + 4 * (1/1048576)^3, 8 + 12 * (1/1048576)^2, 12 * (1/1048576), 4]} routhShiftMinus={Implementation.Substitutions.routhLeftQ [(-4 : ℚ) - 8 * (1/1048576) - 4 * (1/1048576)^3, 8 + 12 * (1/1048576)^2, -12 * (1/1048576), 4]}"
  | some "typeopen" =>
    Implementation.Substitutions.typeOpenFor ((args[3]?.bind String.toNat?).getD 3) ((args[4]?.bind String.toNat?).getD 3) ((args[5]?.bind String.toNat?).getD 300) ((args[6]?.bind String.toNat?).getD 11) maxStates maxLen
  | some "drift" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.driftFor images
  | some "nosplit" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.noSplitReport images 12 20000
  | some "hol" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.baseHolonomy images
  | some "canonsub" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s => (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.canonSubFor images maxStates maxLen
  | some "sub" =>
    let images := ((args[3]?.getD "").splitOn ";").map fun s =>
      (s.splitOn ",").filterMap String.toNat?
    Implementation.Substitutions.streamData images maxStates maxLen
  | _ =>
    let rel := (args.drop 2).filterMap String.toInt?
    Implementation.Substitutions.streamFor rel maxStates maxLen
