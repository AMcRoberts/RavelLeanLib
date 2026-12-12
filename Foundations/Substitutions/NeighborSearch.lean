import Foundations.Substitutions.NeighborSup
import Foundations.Substitutions.GreedyCertOracle

/-!
# Executable search and check for the neighbor-graph certificate

All data are exact rationals; every inequality involving `β` is decided by the certified sign
oracle through the exact `ℚ[β]` arithmetic of `NeighborArith`.  The search functions are
untrusted: the checker recomputes every condition.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation

variable {rel : List ℤ} {N : ℕ}

/-- An incoming edge of the Parry substitution: letter, parent letter, prefix digit. -/
structure NEdge (rel : List ℤ) (N : ℕ) where
  letter : Fin N
  parent : Fin N
  digit : QV rel

/-- Vertices of the neighbor graph. -/
abbrev NVert (rel : List ℤ) (N : ℕ) : Type := QV rel × Fin N × Fin N

/-- The vertex reached from `v` along the pair of incoming edges `(e, e')`. -/
def edgeTarget (v : NVert rel N) (e e' : NEdge rel N) : NVert rel N :=
  (invβ rel (v.1 + e'.digit - e.digit), e.parent, e'.parent)

/-- The edge pair applies to `v` when the letters match. -/
def edgeGuard (v : NVert rel N) (e e' : NEdge rel N) : Bool :=
  decide (e.letter = v.2.1) && decide (e'.letter = v.2.2)

/-- Targets of a vertex along all pairs of incoming edges (with multiplicity). -/
def nTargets (edges : List (NEdge rel N)) (v : NVert rel N) : List (NVert rel N) :=
  edges.flatMap fun e => edges.filterMap fun e' =>
    if edgeGuard v e e' then some (edgeTarget v e e') else none

/-- Certified emptiness of a contact: some stable coordinate of `γ d` exceeds `2ρ` in absolute
value, i.e. `±gammaNum d i > 2ρ P`. -/
def emptyTest (O : SignOracle rel) (ρ : ℚ) (d : QV rel) : Bool :=
  (List.finRange rel.length).any fun i =>
    -- `γ d` is built once per coordinate and shared by both sign tests
    let g := (materializeQVBox (gammaNum rel d i)).down
    posTest O (g - (2 * ρ) • derivq rel) || posTest O (-g - (2 * ρ) • derivq rel)

/-- All integer coordinate lists of length `n` with entries in `[-B, B]`. -/
def intBox : ℕ → ℕ → List (List ℤ)
  | 0, _ => [[]]
  | n + 1, B => (intBox n B).flatMap fun l =>
      (List.range (2 * B + 1)).map fun (t : ℕ) => ((t : ℤ) - B) :: l

theorem mem_intBox (B : ℕ) : ∀ (n : ℕ) (l : List ℤ), l.length = n → (∀ x ∈ l, |x| ≤ B) →
    l ∈ intBox n B := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have : l = [] := List.length_eq_zero_iff.1 hl
    subst this; simp [intBox]
  | succ n ih =>
    intro l hl hb
    cases l with
    | nil => simp at hl
    | cons x l =>
      have hl' : l.length = n := by simpa using hl
      have hx := hb x (by simp)
      have hmem := ih l hl' (fun y hy => hb y (by simp [hy]))
      simp only [intBox]
      rw [List.mem_flatMap]
      refine ⟨l, hmem, ?_⟩
      rw [List.mem_map]
      have h1 := (abs_le.1 hx).2
      have h2 := (abs_le.1 hx).1
      have hlt : (x + B).toNat < 2 * B + 1 := by omega
      refine ⟨(x + B).toNat, List.mem_range.2 hlt, ?_⟩
      show ((((x + B).toNat : ℕ) : ℤ) - B) :: l = x :: l
      have : ((((x + B).toNat : ℕ) : ℤ) - B) = x := by omega
      rw [this]

def listToQV (rel : List ℤ) (l : List ℤ) : QV rel := fun i => (l.getD i.val 0 : ℚ)

/-- Starting vertices: all non-certified-empty nondiagonal pairs in the coordinate box. -/
def startVerts (O : SignOracle rel) (ρ : ℚ) (B : ℕ) :
    List (NVert rel N) :=
  (intBox rel.length B).flatMap fun l =>
    let d := listToQV rel l
    if emptyTest O ρ d then []
    else (List.finRange N).flatMap fun b => (List.finRange N).filterMap fun b' =>
      if d = 0 ∧ b = b' then none else some (d, b, b')

/-- Materialize a vertex's coordinates once.  `edgeTarget` returns a lazy function of its parent's
coordinates, so un-materialized vertices nest closures one level per BFS step and every
coordinate read re-evaluates the whole chain. -/
@[noinline] def matVert (v : NVert rel N) : NVert rel N :=
  let b := materializeQVBox v.1
  (b.down, v.2.1, v.2.2)

theorem matVert_eq (v : NVert rel N) : matVert v = v := by
  obtain ⟨x, a, b⟩ := v
  simp [matVert, materializeQVBox_eq]

/-- Breadth-first closure under targets, discarding certified-empty ones. -/
def nbfsWithExtraEmpty (edges : List (NEdge rel N)) (O : SignOracle rel)
    (ρ : ℚ) (extraEmpty : QV rel → Bool) :
    ℕ → List (NVert rel N) → List (NVert rel N) → Option (List (NVert rel N))
  | 0, _, _ => none
  | _ + 1, Z, [] => some Z
  | fuel + 1, Z, v :: rest =>
    -- targets are materialized as soon as they are produced, so a vertex kept in `Z` holds its
    -- coordinates, not the closure chain back to its start vertex
    let new := (((nTargets edges v).map matVert).filter fun t =>
      !(Z.contains t) && !(emptyTest O ρ t.1 || extraEmpty t.1)).eraseDups
    nbfsWithExtraEmpty edges O ρ extraEmpty fuel (Z ++ new) (rest ++ new)

/-- Hash key of a vertex: coordinates (numerator/denominator) and the two letters. -/
def vertKey (v : NVert rel N) : List ℤ :=
  ((List.finRange rel.length).flatMap fun i => [(v.1 i).num, ((v.1 i).den : ℤ)]) ++
    [(v.2.1.val : ℤ), (v.2.2.val : ℤ)]

/-- Search-only fast closure: each target is materialized once, membership and certified
emptiness are memoized in hash sets, and the queue is an array.  Same output contract as
`nbfsWithExtraEmpty` (starts first, then discovery order); `fuel` bounds processed vertices.
Untrusted: `closureOK`/`neighborCheck` recompute the closure. -/
def nbfsFast (edges : List (NEdge rel N)) (O : SignOracle rel) (ρ : ℚ)
    (extraEmpty : QV rel → Bool) (fuel : ℕ) (starts : List (NVert rel N)) :
    Option (List (NVert rel N)) := Id.run do
  let mut visited : Std.HashSet (List ℤ) := {}
  let mut known : Std.HashSet (List ℤ) := {}
  let mut queue : Array (NVert rel N) := #[]
  for v in starts do
    let k := vertKey v
    unless visited.contains k do
      visited := visited.insert k
      queue := queue.push v
  let mut qi := 0
  let mut left := fuel
  while qi < queue.size do
    if left = 0 then return none
    left := left - 1
    let some v := queue[qi]? | return none
    qi := qi + 1
    for t0 in nTargets edges v do
      let t := matVert t0
      let k := vertKey t
      unless visited.contains k || known.contains k do
        if emptyTest O ρ t.1 || extraEmpty t.1 then known := known.insert k
        else
          visited := visited.insert k
          queue := queue.push t
  return some queue.toList

def nbfs (edges : List (NEdge rel N)) (O : SignOracle rel) (ρ : ℚ) :=
  nbfsWithExtraEmpty edges O ρ (fun _ => false)

/-- Closure condition: every target of a vertex of `Z` is in `Z` or certified empty. -/
def closureOKWithExtraEmpty (edges : List (NEdge rel N)) (O : SignOracle rel)
    (ρ : ℚ) (extraEmpty : QV rel → Bool) (Z : List (NVert rel N)) : Bool :=
  Z.all fun v => edges.all fun e => edges.all fun e' =>
    !edgeGuard v e e' ||
      -- materialized once, then shared by the membership and both emptiness tests
      (let t := matVert (edgeTarget v e e')
       Z.contains t || (emptyTest O ρ t.1 || extraEmpty t.1))

def closureOK (edges : List (NEdge rel N)) (O : SignOracle rel)
    (ρ : ℚ) (Z : List (NVert rel N)) : Bool :=
  closureOKWithExtraEmpty edges O ρ (fun _ => false) Z

/-- Weighted out-degree into `Z`. -/
def outSum (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (u : List ℚ)
    (v : NVert rel N) : ℚ :=
  (edges.map fun e => (edges.map fun e' =>
    if edgeGuard v e e' then
      -- materialized once: the lazy target would otherwise be re-evaluated by every comparison
      (let t := matVert (edgeTarget v e e')
       if Z.contains t then u.getD (Z.idxOf t) 0 else 0)
    else 0).sum).sum

def driftOK (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (u : List ℚ) (s : ℚ) : Bool :=
  decide (u.length = Z.length) &&
  (Z.zip u).all fun vu => decide (0 < vu.2) && decide (outSum edges Z u vu.1 ≤ s * vu.2)

theorem driftOK_sound (edges : List (NEdge rel N)) (Z : List (NVert rel N))
    (u : List ℚ) (s : ℚ) (h : driftOK edges Z u s = true)
    (v : NVert rel N) (hv : v ∈ Z) :
    0 < u.getD (Z.idxOf v) 0 ∧ outSum edges Z u v ≤ s*u.getD (Z.idxOf v) 0 := by
  simp only [driftOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi := List.idxOf_lt_length_of_mem hv
  have hiu : Z.idxOf v < u.length := by omega
  have hiz : Z.idxOf v < (Z.zip u).length := by simp only [List.length_zip]; omega
  have hm := List.getElem_mem hiz
  have hm' : (v,u.getD (Z.idxOf v) 0) ∈ Z.zip u := by
    simpa only [List.getElem_zip,List.getElem_idxOf hi,List.getD_eq_getElem _ _ hiu] using hm
  have ht := List.all_eq_true.mp h.2 _ hm'
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using ht

/-- Search for the weights by value iteration. -/
def uSearch (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (s : ℚ) : ℕ → List ℚ → Option (List ℚ)
  | 0, _ => none
  | fuel + 1, u =>
    if driftOK edges Z u s then some u
    else uSearch edges Z s fuel (Z.map fun v => 1 + outSum edges Z u v / s)

end Foundations.Substitutions

namespace Foundations.Substitutions

variable {rel : List ℤ} {N : ℕ}

/-- A rational upper bound for the square root (Newton iteration from above). -/
def qSqrtUp (a : ℚ) : ℚ :=
  if a ≤ 0 then 0 else
    (List.range 14).foldl (fun r _ => (r + a / r) / 2) (max 1 a)

/-- Doubling search for the least power-of-two multiple of `x0` passing a monotone test. -/
def findUp (test : ℚ → Bool) (x0 : ℚ) : ℕ → Option ℚ
  | 0 => none
  | fuel + 1 => if test x0 then some x0 else findUp test (2 * x0) fuel

/-- Bisection refinement of a passing value from above, between `lo` (failing) and `hi`. -/
def refineUp (test : ℚ → Bool) (lo hi : ℚ) : ℕ → ℚ
  | 0 => hi
  | k + 1 =>
    let mid := (lo + hi) / 2
    if test mid then refineUp test lo mid k else refineUp test mid hi k

def searchUp (test : ℚ → Bool) (x0 : ℚ) (fuel steps : ℕ) : Option ℚ :=
  (findUp test x0 fuel).map fun hi => if test (hi / 2) then hi / 2 else refineUp test (hi / 2) hi steps

/-- The largest absolute entry of the Stein form. -/
def formBound (C : GreedyBoundCertificate rel) : ℚ :=
  ((List.finRange rel.length).flatMap fun i =>
    (List.finRange rel.length).map fun j => |C.stein.form i j|).foldl max 0

/-- Round up to a dyadic rational with `k` fractional bits. -/
def roundUp (x : ℚ) (k : ℕ) : ℚ := (⌈x * 2 ^ k⌉ : ℚ) / 2 ^ k

/-- `|x| ≤ c · P`. -/
def absLeTest (O : SignOracle rel) (x : QV rel) (c : ℚ) : Bool :=
  nonnegTest O (c • derivq rel - x) && nonnegTest O (c • derivq rel + x)

@[noinline] def bndMatrixData (O : SignOracle rel) (K : ℕ) :
    CoordinateData rel.length (CoordinateData rel.length ℚ) :=
  coordinateData fun i => coordinateData fun j =>
    let numerator := materializeQVBox (pmEntry rel K i j)
    (searchUp (absLeTest O numerator.down) (1 / 64) 60 12).getD 0

def matrixDataFn {n : ℕ} (d : CoordinateData n (CoordinateData n ℚ)) : Fin n → Fin n → ℚ :=
  fun i j => (d.down i).down j

/-- Compatibility interface; hot paths retain `bndMatrixData` explicitly. -/
def bndMatrix (O : SignOracle rel) (K : ℕ) : Fin rel.length → Fin rel.length → ℚ :=
  matrixDataFn (bndMatrixData O K)

def thetaOf (O : SignOracle rel) (K : ℕ) : ℚ :=
  let data := bndMatrixData O K
  let bnd := matrixDataFn data
  ((List.finRange rel.length).map fun i =>
    ((List.finRange rel.length).map fun j => bnd i j).sum).foldl max 0

/-- Retain the successful matrix and row sum, rather than recomputing them
after the power search. All data are constructed during the current run. -/
def chooseContraction (O : SignOracle rel) (limit : ℕ) :
    Option (ℕ × (Fin rel.length → Fin rel.length → ℚ) × ℚ) :=
  (List.range limit).findSome? fun k =>
    let data := bndMatrixData O (k+1)
    let bnd := matrixDataFn data
    let theta := ((List.finRange rel.length).map fun i =>
      ((List.finRange rel.length).map fun j => bnd i j).sum).foldl max 0
    if theta ≤ 1/2 then some (k+1,bnd,theta) else none

/-- The least `K` (up to a limit) whose contraction factor is at most `1/2`. -/
def chooseK (O : SignOracle rel) (limit : ℕ) : Option ℕ :=
  (chooseContraction O limit).map (·.1)

/-- Sup-norm bound of `γ(β^k digit_e)` over all edges. -/
def digitBound (O : SignOracle rel) (edges : List (NEdge rel N)) (k : ℕ) : ℚ :=
  let numerators := edges.map fun e =>
    let state := betaPowerBox rel k e.digit
    coordinateData fun i => materializeQVBox (gammaNum rel state.down i)
  (searchUp (fun a => numerators.all fun row => (List.finRange rel.length).all fun i =>
    absLeTest O (row.down i).down a) (1 / 64) 60 12).getD 0

/-- `|x| ≤ c` for the exact element `x`. -/
def absLeOne (O : SignOracle rel) (x : QV rel) (c : ℚ) : Bool :=
  nonnegTest O (c • qone rel - x) && nonnegTest O (c • qone rel + x)

end Foundations.Substitutions
