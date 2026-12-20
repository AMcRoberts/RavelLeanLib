import Implementation.Substitutions.SourceNeighborNonUnitRows

/-! Kernel acceptance of a mixed local-branch example and a degree-one
non-unit example, using the general checker without a nilpotence requirement. -/
namespace Implementation.Substitutions.SourceNeighborCertifiedRows
open Foundations.Substitutions
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mixed_attempt_accepted :
    (neighborCandidateAttempt mixed 10000 16 true).map (neighborCheck mixed) = some true := by
  decide +kernel

theorem mixed_accepted : mixedCandidate.map (neighborCheck mixed) = some true := by
  simpa [mixedCandidate, mixedCandidateWithStored] using
    neighborCandidate_accepted_of_attempt mixed 10000 16 mixed_attempt_accepted

theorem integerThree_attempt_accepted :
    (neighborCandidateAttempt integerThree 10000 16 true).map (neighborCheck integerThree) = some true := by
  decide +kernel

theorem integerThree_accepted :
    integerThreeCandidate.map (neighborCheck integerThree) = some true := by
  simpa [integerThreeCandidate, integerThreeCandidateWithStored] using
    neighborCandidate_accepted_of_attempt integerThree 10000 16 integerThree_attempt_accepted

def mixedData : NeighborData mixed := mixedCandidate.get (by
  cases h : mixedCandidate with
  | none => have ht := mixed_accepted; simp [h] at ht
  | some D => simp)

def integerThreeData : NeighborData integerThree := integerThreeCandidate.get (by
  cases h : integerThreeCandidate with
  | none => have ht := integerThree_accepted; simp [h] at ht
  | some D => simp)

theorem mixed_checked : neighborCheck mixed mixedData = true := by
  have ht := mixed_accepted
  cases h : mixedCandidate with
  | none => simp [h] at ht
  | some D => simpa [mixedData,h] using ht

theorem integerThree_checked : neighborCheck integerThree integerThreeData = true := by
  have ht := integerThree_accepted
  cases h : integerThreeCandidate with
  | none => simp [h] at ht
  | some D => simpa [integerThreeData,h] using ht

theorem mixed_multiplicity_one : pmult mixed = 1 :=
  pmult_eq_one_of_neighborCheck mixed mixedData mixed_checked

theorem integerThree_multiplicity_one : pmult integerThree = 1 :=
  pmult_eq_one_of_neighborCheck integerThree integerThreeData integerThree_checked

#print axioms mixed_accepted
#print axioms mixed_multiplicity_one
#print axioms integerThree_multiplicity_one

end Implementation.Substitutions.SourceNeighborCertifiedRows
