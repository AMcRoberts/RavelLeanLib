import Implementation.Substitutions.SourceNeighborExamples

/-! Per-row exact neighbor certificates. These fixtures use the same candidate
constructor and checker as the general methodology; no Property (F) is assumed. -/

namespace Implementation.Substitutions.SourceNeighborCertifiedRows
open Foundations.Substitutions Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

def rowCertificate (rel : List ℤ) (index : ℕ) : GreedyBoundCertificate rel :=
  (certificateCandidate rel index).getD ⟨⟨0,0,0,0⟩,⟨0,0,0,0,0,0⟩⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fibonacciCertificate_checked : (rowCertificate [1,1] 0).check = true := by decide +kernel
theorem signedCertificate_checked : (rowCertificate [-1,3] 4).check = true := by decide +kernel

/-- Pack a concrete checked certificate through the existing inverse stage. -/
def rowSource (rel : List ℤ) (index : ℕ) (hc : (rowCertificate rel index).check = true) :
    Option ParrySourceParam :=
  match hi : constructBetaInverse ⟨rel.length,rel.map Neg.neg⟩ with
  | .error _ => none
  | .ok inv => some (ParrySourceParam.ofCertified rel inv hi (rowCertificate rel index) hc)

def fibonacci : ParrySourceParam :=
  (rowSource [1,1] 0 fibonacciCertificate_checked).get (by decide +kernel)
def signed : ParrySourceParam :=
  (rowSource [-1,3] 4 signedCertificate_checked).get (by decide +kernel)

def fibonacciCandidate := neighborCandidate fibonacci 4000 8
def signedCandidate := neighborCandidate signed 4000 8

-- #eval fibonacciCandidate.map (neighborCheck fibonacci)
-- #eval signedCandidate.map (neighborCheck signed)
-- 
end Implementation.Substitutions.SourceNeighborCertifiedRows
