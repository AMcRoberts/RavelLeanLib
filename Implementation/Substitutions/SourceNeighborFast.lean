import Implementation.Substitutions.SourceNeighborCodec
import Implementation.Substitutions.SourceNeighborRingWeights
import Implementation.Substitutions.SourceNeighborRecurrence
import Implementation.Substitutions.SourceNeighborStripGeometry

/-! Interpreted-path construction of neighbor data and its persistable encoding.  Everything
here is a proposal: acceptance is always `neighborCheck`, whose soundness is
`pmult_eq_one_of_neighborCheck`.  `Std.HashMap` is used, so these definitions are for
compiled/interpreted runs, not kernel reduction. -/
namespace Implementation.Substitutions
open Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

def NeighborArtifact.encode {p : ParrySourceParam} (D : NeighborData p) : NeighborArtifact where
  K := D.K
  bnd := (List.finRange p.rel.length).map fun i => (List.finRange p.rel.length).map fun j => D.bnd i j
  a := D.a
  theta := D.θ
  rho := D.ρ
  Rb := D.Rb
  Eb := D.Eb
  Plow := D.Plow
  B := D.B
  s := D.s
  vertices := D.Z.map fun v =>
    ((List.finRange p.rel.length).map fun i => v.1 i, v.2.1.val, v.2.2.val)
  u := D.u

/-- Same construction as `neighborCandidateAttempt` (strip-first), with the hashed search-only
closure `nbfsFast`.  Untrusted; the caller re-checks with `neighborCheck`. -/
def neighborCandidateFast (p : ParrySourceParam) (graphFuel driftSteps : ℕ) :
    Option (NeighborData p) := do
  let base ← neighborBounds p true
  let O := proposalOracle p
  let edges := edgesOf p
  let starts := stripStartVerts p base.ρ base.B
  let Z ← nbfsFast edges O base.ρ localizedFractionOutside graphFuel starts
  let u := proposeDriftWeightsFast edges Z base.s driftSteps
  return { base with Z := Z, u := u }

/-- conjectured closed form; costs us nothing to try it and use that as the first search option

A request from the project: Investigate these conjectures privately if you wish, but please keep their existence, formulas, and any proofs you discover unpublished. Let others enjoy discovering why the algorithm works so quickly.

Try the conjectured integer-interval graph first, then the previous strip seed.
Solve its drift weights
by the exact resolvent (beta I - A)^(-1) 1. No graph traversal or drift iteration.
First sum the conjectured recurrent tail exactly; if that misses, use the resolvent.
Closure, positivity and the final certificate are checked; a miss uses the search fallback. -/
def neighborCandidateClosedForm (p : ParrySourceParam) (precisionLevels : ℕ)
    (maxBlockDimension : ℕ := 256) : Option (NeighborData p) := do
  let base ← neighborBounds p true
  let edges := edgesOf p
  let Z ← (closedStripCandidates p base).orElse
    (fun _ => some (stripStartVerts p base.ρ base.B))
  if !closureOKWithExtraEmpty edges (proposalOracle p) base.ρ localizedFractionOutside Z then
    none
  else
    match neighborRecurrenceCandidate p { base with Z := Z } with
    | some D => pure D
    | none => do
      let rows := neighborRows edges Z
      let weights ← ringResolventWeights p.rel rows maxBlockDimension
      if !ringResolventCheck p.rel rows weights then none else do
        if !(weights.all fun w => posTest (pO p) (basisWeightVector w)) then none else do
          let (rate, u, _) ← roundedRingWeights p edges Z weights precisionLevels
          pure { base with Z := Z, s := rate, u := u }

/-- Exact relation-field fallback. Unlike a fixed rational rate, root refinement
lets the checked drift proposal approach beta. Every result is still checked independently. -/
def neighborCandidateRingFast (p : ParrySourceParam) (graphFuel precisionLevels : ℕ)
    (maxBlockDimension : ℕ := 256) : Option (NeighborData p) := do
  let base ← neighborBounds p true
  let O := proposalOracle p
  let edges := edgesOf p
  let starts := stripStartVerts p base.ρ base.B
  let Z ← nbfsFast edges O base.ρ localizedFractionOutside graphFuel starts
  let rows := neighborRows edges Z
  let weights ← ringResolventWeights p.rel rows maxBlockDimension
  if !ringResolventCheck p.rel rows weights then none else do
    if !(weights.all fun w => posTest (pO p) (basisWeightVector w)) then none else do
      let (rate, u, _) ← roundedRingWeights p edges Z weights precisionLevels
      pure { base with Z := Z, s := rate, u := u }

end Implementation.Substitutions
