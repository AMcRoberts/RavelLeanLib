import Implementation.Substitutions.SourcePrimaryPruning

/-! Kernel-checked local power certificates for the live non-unit WorkedExamples.
These certify the pruning mechanism, not a complete neighbor/tiling certificate. -/

namespace Implementation.Substitutions.SourcePrimaryExamples
open Foundations.Substitutions Foundations.Spectral Foundations.Spectral.BetaPrimary
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

def ringOf (rel : List ℤ) : ExactPowerBasisRing := ⟨rel.length,rel.map Neg.neg⟩

-- #eval ([[2,2], [3,3], [4,4], [3], [2,3]] : List (List ℤ)).map fun rel =>
--   (rel,betaPrimes (ringOf rel),primaryPowerCheck (ringOf rel) rel.length)
-- 
theorem quadraticTwo_checked : primaryPowerCheck (ringOf [2,2]) 2 = true := by decide +kernel
theorem quadraticThree_checked : primaryPowerCheck (ringOf [3,3]) 2 = true := by decide +kernel
theorem quadraticFour_checked : primaryPowerCheck (ringOf [4,4]) 2 = true := by decide +kernel
theorem integerThree_checked : primaryPowerCheck (ringOf [3]) 1 = true := by decide +kernel

theorem quadraticTwo_unitPart_bot (i : Fin (betaPrimes (ringOf [2,2])).length) :
    unitPart ((betaPrimes (ringOf [2,2])).get i) (betaCompanionMatrix (ringOf [2,2])) = ⊥ :=
  primaryPowerCheck_sound _ _ quadraticTwo_checked i

-- #eval primaryFractionOutside 2 (betaCompanionMatrix (ringOf [2,2])) 2
--   (fun i : Fin 2 => if i.val = 0 then 1/2 else 0)
-- #eval primaryFractionOutside 2 (betaCompanionMatrix (ringOf [2,2])) 2
--   (fun _ : Fin 2 => 1)
-- 
#print axioms quadraticTwo_checked
#print axioms quadraticTwo_unitPart_bot

end Implementation.Substitutions.SourcePrimaryExamples
