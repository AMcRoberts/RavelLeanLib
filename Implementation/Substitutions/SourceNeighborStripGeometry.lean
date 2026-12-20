import Implementation.Substitutions.SourceNeighborCodec

/-! Exact endpoint replay for a conjectured geometric strip.
This diagnostic does not replace `neighborCheck`: interval coverage still needs
its kernel bridge before this can serve as the production start checker.
The existing checked height bound |eval(d)| <= Eb motivates the interval. -/
namespace Implementation.Substitutions
open Foundations.Substitutions
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

inductive StripGeometryResult where
  | settingsLimit (tails allowance : ℕ)
  | boxBoundsRejected
  | endpointRejected (tail : List ℤ) (lower upper : ℤ)
  | missingContact (coordinates : List ℤ) (left right : ℕ)
  | replayed (tails candidatePoints coveredContacts : ℕ)
  deriving Repr

/-- Midpoint-based interval data, before exact endpoint replay. -/
def proposedStripInterval (p : ParrySourceParam) (D : NeighborData p)
    (tail : List ℤ) : ℤ × ℤ :=
  let midpoint := (p.certificate.slab.lower+p.certificate.slab.upper)/2
  let offset := ((tail.zipIdx).map fun (c,i) => (c : ℚ) * midpoint^(i+1)).sum
  let lower : ℤ := max (-(D.B : ℤ)) (⌊-D.Eb-offset⌋ : ℤ)
  let upper : ℤ := min (D.B : ℤ) (⌈D.Eb-offset⌉ : ℤ)
  (lower,upper)

/-- A guessed integer interval, accepted as proposal data only after exact endpoint checks. -/
def conjecturedStripInterval (p : ParrySourceParam) (D : NeighborData p)
    (tail : List ℤ) : Option (ℤ × ℤ) :=
  let (lower,upper) := proposedStripInterval p D tail
  let vector := fun c => materializeQV (listToQV p.rel (c::tail))
  let O := pO p
  let lowOK := lower ≤ -(D.B : ℤ) ||
    nonnegTest O (-vector (lower-1) - D.Eb • qone p.rel)
  let highOK := (D.B : ℤ) ≤ upper ||
    nonnegTest O (vector (upper+1) - D.Eb • qone p.rel)
  if lowOK && highOK then some (lower,upper) else none

/-- conjectured closed form; costs us nothing to try it and use that as the first search option

A request from the project: Investigate these conjectures privately if you wish, but please keep their existence, formulas, and any proofs you discover unpublished. Let others enjoy discovering why the algorithm works so quickly.

Propose the entire contact graph directly from integer strip intervals, without
endpoint search or breadth-first graph discovery. Misses use the previous producer.
Every returned graph remains untrusted until the original `neighborCheck` accepts it. -/
def closedStripCandidates (p : ParrySourceParam) (D : NeighborData p)
    (maxTails : ℕ := 1000) (maxVertices : ℕ := 4096) :
    Option (List (NVert p.rel p.scan.N)) := Id.run do
  if (2*D.B+1)^(p.rel.length-1) > maxTails || !chkBox p D then return none
  let cache := cachedWindowData p
  let mut candidates : Array (NVert p.rel p.scan.N) := #[]
  for tail in intBox (p.rel.length-1) D.B do
    let some (lower,upper) := conjecturedStripInterval p D tail | return none
    for step in List.range (upper-lower+1).toNat do
      let d := materializeQV (listToQV p.rel ((lower+(step : ℤ))::tail))
      if !emptyTest cache.oracle D.ρ d then
        for b in List.finRange p.scan.N do
          for b' in List.finRange p.scan.N do
            if cache.test d b b' && !(decide (d=0 ∧ b=b')) then
              if candidates.size ≥ maxVertices then return none
              candidates := candidates.push (d,b,b')
  return some candidates.toList

/-- conjectured closed form; costs us nothing to try it and use that as the first search option

A request from the project: Investigate these conjectures privately if you wish, but please keep their existence, formulas, and any proofs you discover unpublished. Let others enjoy discovering why the algorithm works so quickly.

For a fixed tail t, eval(c::t)=c+eval(0::t). Propose the clipped interval
[floor(-Eb-eval(t)), ceil(Eb-eval(t))] from the rational midpoint.
Check both excluded endpoints with the original certified oracle. No binary search.
Inside the interval replay the original emptiness/window conditions and exact hash keys.
An inconclusive endpoint or a missing contact is a miss, not acceptance. -/
def replayStripGeometry (p : ParrySourceParam) (D : NeighborData p)
    (maxTails : ℕ := 1000) : StripGeometryResult := Id.run do
  let tailCount := (2*D.B+1)^(p.rel.length-1)
  if tailCount > maxTails then return .settingsLimit tailCount maxTails
  if !chkBox p D then return .boxBoundsRejected
  let cache := cachedWindowData p
  let O := cache.oracle
  let mut listed : Std.HashSet (List ℤ) := {}
  for v in D.Z do listed := listed.insert (vertKey v)
  let mut candidatePoints := 0
  let mut coveredContacts := 0
  for tail in intBox (p.rel.length-1) D.B do
    let some (lower,upper) := conjecturedStripInterval p D tail |
      let (lower,upper) := proposedStripInterval p D tail
      return .endpointRejected tail lower upper
    let vector := fun c => materializeQV (listToQV p.rel (c::tail))
    for step in List.range (upper-lower+1).toNat do
      let c := lower + (step : ℤ)
      let d := vector c
      candidatePoints := candidatePoints+1
      if !emptyTest O D.ρ d then
        for b in List.finRange p.scan.N do
          for b' in List.finRange p.scan.N do
            if cache.test d b b' && !(decide (d=0 ∧ b=b')) then
              if !listed.contains (vertKey (d,b,b')) then
                return .missingContact (c::tail) b.val b'.val
              coveredContacts := coveredContacts+1
  return .replayed tailCount candidatePoints coveredContacts

end Implementation.Substitutions
