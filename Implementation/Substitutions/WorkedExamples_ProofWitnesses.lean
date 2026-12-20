import Foundations.Substitutions.ParameterizedSubstitutionConstructor
import Foundations.FiniteAdelicCarrier.ExactCoordinateRowLookup
import Foundations.Substitutions.ComponentActions.HistoryComponents
import Foundations.Substitutions.Geometry.StrictMassContraction

/-! Concrete input/output witnesses underlying proof-level choices. The
computed cofactor column itself is verified as an exact eigenvector; no
existence proof supplies its coordinates. -/
namespace Implementation.Substitutions.ProofWitnessExamples
open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.RootIsolation

def ring : ExactPowerBasisRing := ⟨3,[-1,-1,-1]⟩
def tribonacci : Substitution (Fin 3) := ![[0,1],[0,2],[0]]

def leftColumn (j a : Fin 3) : QCoordinateState 3 := fun i =>
  ((canonicalPolynomialLeftRawQ tribonacci j).getD a.val PolyQ.zero).coeffs.getD i.val 0

def rightColumn (j a : Fin 3) : QCoordinateState 3 := fun i =>
  ((canonicalPolynomialRightRawQ tribonacci j).getD a.val PolyQ.zero).coeffs.getD i.val 0

def transposedRule : Substitution (Fin 3) := ![[0,1,2],[0],[1]]

theorem transposed_incidence (a b : Fin 3) :
    incidenceMatrix transposedRule a b = incidenceMatrix tribonacci b a := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem every_left_column_intertwines (j : Fin 3) :
    LetterIntertwines (⟨tribonacci⟩ : Input (Fin 3)) ring (leftColumn j) := by
  fin_cases j <;> intro a <;> fin_cases a <;> funext i <;> fin_cases i <;> decide +kernel

theorem every_right_column_intertwines (j : Fin 3) :
    LetterIntertwines (⟨transposedRule⟩ : Input (Fin 3)) ring (rightColumn j) := by
  fin_cases j <;> intro a <;> fin_cases a <;> funext i <;> fin_cases i <;> decide +kernel

/-- The apparently small last cofactor is exactly beta inverse in this
relation, not a number found by a positivity search. -/
theorem last_cofactor_inverse {β : ℝ} (relation : β^3 = β^2+β+1) :
    β*(β^2-β-1) = 1 := by
  calc
    β*(β^2-β-1) = β^3-β^2-β := by ring
    _ = (β^2+β+1)-β^2-β := by rw [relation]
    _ = 1 := by ring

theorem last_cofactor_positive {β : ℝ} (above : 1 < β) (relation : β^3 = β^2+β+1) :
    0 < β^2-β-1 :=
  (mul_pos_iff_of_pos_left (zero_lt_one.trans above)).mp
    (by rw [last_cofactor_inverse relation]; exact zero_lt_one)

def leftWitness : Fin 3 → QCoordinateState 3 := fun a i =>
  ((canonicalPolynomialLeftRawQ tribonacci 0).getD a.val PolyQ.zero).coeffs.getD i.val 0

theorem leftWitness_closed : leftWitness = ![![0,0,1],![1,1,0],![0,1,0]] := by
  funext a i
  fin_cases a <;> fin_cases i <;> decide +kernel

/-- The actual computed cofactor column satisfies the exact incidence action
over the full relation. This establishes its witness property directly. -/
theorem leftWitness_intertwines : LetterIntertwines (⟨tribonacci⟩ : Input (Fin 3)) ring leftWitness := by
  rw [leftWitness_closed]
  intro a
  fin_cases a <;> funext i <;> fin_cases i <;> decide +kernel

def rowRing : ExactPowerBasisRing := ⟨2,[-1,-1]⟩
def rows : List (ExactReturnCarrierState ℕ ℕ rowRing) :=
  [⟨7,0,[1,2]⟩,⟨8,1,[1,2]⟩,⟨9,0,[0,2]⟩,⟨10,0,[1,2]⟩]

def point (a b : ℚ) : QCoordinateState 2 := ![a,b]

#eval (List.finRange 3).map (fun j =>
  (j.val,(canonicalPolynomialRightRawQ tribonacci j).map (·.coeffs),
    (canonicalPolynomialLeftRawQ tribonacci j).map (·.coeffs)))

#eval ([(point 1 2,0),(point 1 2,1),(point 0 2,0),(point 1 2,2)] :
    List (QCoordinateState 2 × ℕ)).map (fun q =>
  (q.1 (0 : Fin 2),q.1 (1 : Fin 2),q.2,(findCoordinateRow (fun s => s.contact) rows q).map
    (fun s => (s.phase,s.contact,s.defect))))

def chosenRow := coordinateRow (fun s => s.contact) rows (point 1 2,0)
  ⟨⟨7,0,[1,2]⟩,by simp [rows],by
    apply Prod.ext
    · funext i
      fin_cases i <;> decide +kernel
    · rfl⟩

example : chosenRow.phase = 7 := by decide +kernel
example : chosenRow ∈ rows ∧ (point 1 2,0) = (chosenRow.qDefect,chosenRow.contact) :=
  coordinateRow_correct _ _ _ _

#print axioms leftWitness_intertwines
#print axioms every_left_column_intertwines
#print axioms every_right_column_intertwines
#print axioms coordinateRow_correct
#print axioms Foundations.Substitutions.Geometry.mass_eq_zero_of_strict_contraction
end Implementation.Substitutions.ProofWitnessExamples
