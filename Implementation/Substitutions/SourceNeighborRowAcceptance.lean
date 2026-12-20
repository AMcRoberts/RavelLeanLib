import Implementation.Substitutions.SourceNeighborCertifiedRows

/-! Kernel-checked acceptance and multiplicity one for two rows. These are
instances of the general licensed-neighbor method, not a totality theorem. -/

namespace Implementation.Substitutions.SourceNeighborCertifiedRows
open Foundations.Substitutions
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
open Foundations.RauzyTiling

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fibonacci_accepted : fibonacciCandidate.map (neighborCheck fibonacci) = some true := by
  decide +kernel

theorem signed_accepted : signedCandidate.map (neighborCheck signed) = some true := by
  decide +kernel

def fibonacciData : NeighborData fibonacci := fibonacciCandidate.get (by
  cases h : fibonacciCandidate with
  | none => have ht := fibonacci_accepted; simp [h] at ht
  | some D => simp)

def signedData : NeighborData signed := signedCandidate.get (by
  cases h : signedCandidate with
  | none => have ht := signed_accepted; simp [h] at ht
  | some D => simp)

theorem fibonacci_checked : neighborCheck fibonacci fibonacciData = true := by
  have ht := fibonacci_accepted
  cases h : fibonacciCandidate with
  | none => simp [h] at ht
  | some D => simpa [fibonacciData,h] using ht

theorem signed_checked : neighborCheck signed signedData = true := by
  have ht := signed_accepted
  cases h : signedCandidate with
  | none => simp [h] at ht
  | some D => simpa [signedData,h] using ht

theorem fibonacci_multiplicity_one : pmult fibonacci = 1 :=
  pmult_eq_one_of_neighborCheck fibonacci fibonacciData fibonacci_checked

theorem signed_multiplicity_one : pmult signed = 1 :=
  pmult_eq_one_of_neighborCheck signed signedData signed_checked

theorem fibonacci_exactMultiplicity_one :
    ∀ x ∈ offBoundary (sourceMultipleTilingBlock fibonacci).pieces
      (sourceMultipleTilingBlock fibonacci).translations,
      tileCoverCount (sourceMultipleTilingBlock fibonacci).pieces
        (sourceMultipleTilingBlock fibonacci).translations x = 1 :=
  source_exactMultiplicity_one_of_neighborCheck fibonacci fibonacciData fibonacci_checked

theorem signed_exactMultiplicity_one :
    ∀ x ∈ offBoundary (sourceMultipleTilingBlock signed).pieces
      (sourceMultipleTilingBlock signed).translations,
      tileCoverCount (sourceMultipleTilingBlock signed).pieces
        (sourceMultipleTilingBlock signed).translations x = 1 :=
  source_exactMultiplicity_one_of_neighborCheck signed signedData signed_checked

#print axioms fibonacci_accepted
#print axioms signed_accepted
#print axioms fibonacci_multiplicity_one
#print axioms signed_multiplicity_one

end Implementation.Substitutions.SourceNeighborCertifiedRows
