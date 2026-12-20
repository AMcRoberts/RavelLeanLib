import Implementation.Substitutions.SourceNeighborCertifiedRows
import Implementation.Substitutions.SourceNeighborArtifacts

/-! Non-unit fixtures for the same quotient-aware checker; no nilpotence gate. -/
namespace Implementation.Substitutions.SourceNeighborCertifiedRows
open Foundations.Substitutions Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- #eval ([[2,3],[2,2],[3,3],[4,4],[3]] : List (List ℤ)).map fun rel =>
--   (rel,(List.range 24).filter (certificateAccepted rel))
-- 
theorem mixedCertificate_checked : (rowCertificate [2,3] 0).check = true := by decide +kernel
theorem integerCertificate_checked : (rowCertificate [3] 0).check = true := by decide +kernel
theorem twoCertificate_checked : (rowCertificate [2,2] 0).check = true := by decide +kernel
theorem threeCertificate_checked : (rowCertificate [3,3] 0).check = true := by decide +kernel
theorem fourCertificate_checked : (rowCertificate [4,4] 0).check = true := by decide +kernel

def mixed : ParrySourceParam :=
  (rowSource [2,3] 0 mixedCertificate_checked).get (by decide +kernel)
def integerThree : ParrySourceParam :=
  (rowSource [3] 0 integerCertificate_checked).get (by decide +kernel)
def quadraticTwo : ParrySourceParam :=
  (rowSource [2,2] 0 twoCertificate_checked).get (by decide +kernel)
def quadraticThree : ParrySourceParam :=
  (rowSource [3,3] 0 threeCertificate_checked).get (by decide +kernel)
def quadraticFour : ParrySourceParam :=
  (rowSource [4,4] 0 fourCertificate_checked).get (by decide +kernel)

def mixedArtifact : NeighborArtifact where
  K := 2
  bnd := [] -- fixed-power bounds are supplied below and rechecked
  a := [1327/512,5961/4096]
  theta := 13939/32768
  rho := 132616/18829
  Rb := 1
  Eb := 1
  Plow := 1
  B := 16
  s := 1823/512
  vertices := [([14,-4],0,0),([14,-4],0,1),([14,-4],1,0),([14,-4],1,1),
    ([10,-3],0,0),([10,-3],0,1),([11,-3],0,0),([11,-3],0,1),([11,-3],1,0),([11,-3],1,1),
    ([7,-2],0,0),([7,-2],0,1),([7,-2],1,0),([7,-2],1,1),([8,-2],0,0),([8,-2],1,0),
    ([3,-1],0,0),([3,-1],0,1),([4,-1],0,0),([4,-1],0,1),([4,-1],1,0),([4,-1],1,1),
    ([0,0],0,1),([0,0],1,0),([-4,1],0,0),([-4,1],0,1),([-4,1],1,0),([-4,1],1,1),
    ([-3,1],0,0),([-3,1],1,0),([-8,2],0,0),([-8,2],0,1),([-7,2],0,0),([-7,2],0,1),
    ([-7,2],1,0),([-7,2],1,1),([-11,3],0,0),([-11,3],0,1),([-11,3],1,0),([-11,3],1,1),
    ([-10,3],0,0),([-10,3],1,0),([-14,4],0,0),([-14,4],0,1),([-14,4],1,0),([-14,4],1,1)]
  u := [1,1,1,1,1,1,1,1,1,1,35/8,21/16,23/8,1,33/8,25/16,289/16,45/16,14,25/16,
    55/8,9/4,55/8,55/8,14,55/8,25/16,9/4,289/16,45/16,33/8,25/16,35/8,23/8,21/16,1,
    1,1,1,1,1,1,1,1,1,1]

/-- Stored witnesses are diagnostic-only and explicitly default OFF. -/
def mixedCandidateWithStored (useStored : Bool := false) : Option (NeighborData mixed) :=
  if useStored then
    (mixedArtifact.decode mixed).map fun D => { D with bnd := bndMatrix (pO mixed) 2 }
  else neighborCandidate mixed 10000 16

def mixedCandidate := mixedCandidateWithStored (useStored := false)

def integerThreeArtifact : NeighborArtifact where
  K := 1
  bnd := [[1/128]]
  a := [1/128]
  theta := 1/128
  rho := 1/127
  Rb := 1
  Eb := 1
  Plow := 1
  B := 2
  s := 1533/512
  vertices := []
  u := []

def integerThreeCandidateWithStored (useStored : Bool := false) : Option (NeighborData integerThree) :=
  if useStored then integerThreeArtifact.decode integerThree
  else neighborCandidate integerThree 10000 16

def integerThreeCandidate := integerThreeCandidateWithStored (useStored := false)
def quadraticTwoCandidate := neighborCandidate quadraticTwo 20000 16
def quadraticThreeCandidate := neighborCandidate quadraticThree 20000 16
def quadraticFourCandidate := neighborCandidate quadraticFour 20000 16

-- #eval mixedCandidate.map (neighborCheck mixed)
-- #eval integerThreeCandidate.map (neighborCheck integerThree)
-- 
end Implementation.Substitutions.SourceNeighborCertifiedRows
