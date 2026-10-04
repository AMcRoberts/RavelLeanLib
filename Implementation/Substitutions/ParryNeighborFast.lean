import Implementation.Substitutions.ParryNeighborCodec

/-! Interpreted-path construction of neighbor data and its persistable encoding.  Everything
here is a proposal: acceptance is always `neighborCheck`, whose soundness is
`pmult_eq_one_of_neighborCheck`.  `Std.HashMap` is used, so these definitions are for
compiled/interpreted runs, not kernel reduction. -/
namespace Implementation.Substitutions
open Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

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

end Implementation.Substitutions
