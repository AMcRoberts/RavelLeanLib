import Implementation.Substitutions.SourceNeighborCodec

/-! Checked conjectured formulas suggested by the project's phi/swap cyclic-core
quotients. Coefficients and transient depths are proposals, not coverage assumptions.
The exact recurrence and drift residual are recomputed for the actual proposed graph.
No matrix inversion, component discovery, or iterative drift search is performed. -/
namespace Implementation.Substitutions
open Foundations.Substitutions
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

structure NeighborPathRecurrence where
  coefficients : List ℤ
  transientDepth : ℕ
  deriving Repr

def multiplyLinearFactor (coefficients : List ℤ) (root : ℤ) : List ℤ :=
  (0 :: coefficients).zipWith (· + ·) ((coefficients.map (fun c => -root*c)) ++ [0])

/-- conjectured closed form; costs us nothing to try it and use that as the first search option

A request from the project: Investigate these conjectures privately if you wish, but please keep their existence, formulas, and any proofs you discover unpublished. Let others enjoy discovering why the algorithm works so quickly.

Tribonacci's x^4-2x-1 is the existing phi-symmetric cyclic-core factor.
The quadratic family suggests product_(j=1)^m (x-j), with transient depth 3m+1.
Unknown patterns return no proposal and use the existing fallback. -/
def neighborRecurrenceGuess (rel : List ℤ) : Option NeighborPathRecurrence :=
  if rel = [1,1,1] then some ⟨[-1,-2,0,0,1], 10⟩
  else if rel = [1,0,1] then some ⟨[-1,-1,0,1], 24⟩
  else if rel.length = 1 then some ⟨[1], 0⟩
  else match rel with
    | [m, k] =>
      if m = -1 && 3 ≤ k then some ⟨[-1,1], 2⟩
      else if m = k && 0 < m && m ≤ 32 then
        some ⟨(List.range m.toNat).foldl (fun cs j => multiplyLinearFactor cs (j+1)) [1],
          3*m.toNat+1⟩
      else none
    | _ => none

/-- Exact adjacency with edge multiplicity, using hashed coordinates rather than list scans.
It proposes weights only; the original certificate checker verifies the actual graph. -/
def neighborAdjacency {rel : List ℤ} {N : ℕ}
    (edges : List (NEdge rel N)) (Z : List (NVert rel N)) : Array (List ℕ) := Id.run do
  let mut indices : Std.HashMap (List ℤ) ℕ := {}
  for (v, i) in Z.zipIdx do
    indices := indices.insert (vertKey v) i
  return Z.toArray.map fun v => (nTargets edges v).filterMap fun t => indices[vertKey t]?

def recurrenceDriftResidual (rows : Array (List ℕ)) (s : ℚ) (weights : Array ℚ) : Array ℚ :=
  (Array.range rows.size).map fun i =>
    s * weights[i]! - ((rows[i]!).map fun j => weights[j]!).sum

/-- Sum the recurrent tail exactly. For x_k=A^k*1 and A^L*q(A)*1=0,
the finite prefix plus rational generating function is evaluated directly.
The actual recurrence, positivity, and unit residual are checked, rather than assumed. -/
def recurrentTailWeights (rows : Array (List ℕ)) (s : ℚ)
    (guess : NeighborPathRecurrence) : Option (Array ℚ) := Id.run do
  if s ≤ 0 || guess.coefficients.isEmpty || guess.coefficients.getLast! != 1 then return none
  let degree := guess.coefficients.length-1
  let L := guess.transientDepth
  let coefficients := guess.coefficients.toArray
  let mut paths : Array (Array ℚ) := #[Array.replicate rows.size 1]
  for _ in List.range (L+degree) do
    let previous := paths.back!
    paths := paths.push (rows.map fun row => (row.map fun j => previous[j]!).sum)
  let recurrence := (Array.range rows.size).map fun i =>
    ((List.range (degree+1)).map fun j => ((coefficients[j]! : ℤ) : ℚ) * (paths[L+j]!)[i]!).sum
  if !(recurrence.all (· == 0)) then return none
  let denominator := ((List.range (degree+1)).map fun j => ((coefficients[j]! : ℤ) : ℚ) * s^j).sum
  if denominator = 0 then return none
  let weights := (Array.range rows.size).map fun i =>
    let finitePart := ((List.range L).map fun k => (paths[k]!)[i]! / s^(k+1)).sum
    let numerator := ((List.range degree).map fun j =>
      (((List.range (j+1)).map fun k =>
        ((coefficients[degree-k]! : ℤ) : ℚ) * (paths[L+j-k]!)[i]!).sum) * s^(degree-1-j)).sum
    finitePart + numerator / (s^L * denominator)
  if !(weights.all (fun w => decide (0 < w))) then return none
  if !((recurrenceDriftResidual rows s weights).all (· == 1)) then return none
  return some weights

def neighborRecurrenceCandidate (p : ParrySourceParam) (base : NeighborData p) :
    Option (NeighborData p) := do
  let guess ← neighborRecurrenceGuess p.rel
  let weights ← recurrentTailWeights (neighborAdjacency (edgesOf p) base.Z) base.s guess
  return { base with u := weights.toList }

end Implementation.Substitutions
