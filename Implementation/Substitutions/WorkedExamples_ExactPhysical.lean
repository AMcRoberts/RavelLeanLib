import Foundations.Substitutions.RelationConstructorFamily
import Foundations.Substitutions.Geometry.ExactPhysicalCoordinates

/-! Exact physical endpoint artifacts from a noncanonical incidence matrix
and an explicit nested source history. No real evaluation is executed. -/
namespace Implementation.Substitutions.ExactPhysicalExamples
open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry.ExactPhysicalCoordinates
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open scoped Matrix

def rule : Substitution (Fin 2) := ![[1,0,0,0,1],[0,1,0]]

def matrix : Matrix (Fin 2) (Fin 2) ℕ := ![![3,2],![2,1]]

def source : ChosenRelationSource [1,4] := constructRelationFamily [1,4]
  ⟨matrix,by decide +kernel⟩
  ⟨rule,by intro a b; fin_cases a <;> fin_cases b <;> simp [rule,matrix]⟩

def ancestors : History rule where
  ancestor _ := 0
  occurrence _ := ⟨0,0,[1,0],[0,1]⟩
  actual _ := by
    change rule 0 = [1,0] ++ [0] ++ [0,1]
    rfl
  parent _ := rfl
  child _ := rfl

def seed : CofinalHistory rule := ancestors.cofinalOfInterior
  (by intro a; fin_cases a <;> simp [rule])
  (fun _ => by change ([1,0] : List (Fin 2)) ≠ []; decide)
  (fun _ => by change ([0,1] : List (Fin 2)) ≠ []; decide)

def coordinates (a b : ℚ) : Coordinates 2 := Vector.ofFn ![a,b]

/-- β² = 4β+1. The physical lengths are exactly 2 and β-3. -/
def weights : Fin 2 → Coordinates 2 := ![coordinates 2 0,coordinates (-3) 1]

theorem weights_intertwine : LetterIntertwines source.input source.ring
    (fun a => coordinateFunction (weights a)) := by
  change LetterIntertwines (⟨rule⟩ : Input (Fin 2)) ⟨2,[-1,-4]⟩
    (fun a => coordinateFunction (weights a))
  intro a
  fin_cases a <;> funext i <;> fin_cases i <;>
    norm_num [coordinateMap,act,basis,incidence,source,constructRelationFamily,
      ChosenRelationSource.input,ChosenRelationSource.ring,weights,coordinates,
      coordinateFunction,Vector.get,Fin.cast,rule,rationalBetaMul,qcoeff,zcoeff,Fin.sum_univ_two]

def origin : Coordinates 2 := coordinates (1/3) (2/5)

def records := tilesFromHistory seed weights origin (-3) 7

#eval IO.println ("source words = " ++ reprStr source.words)
#eval IO.println ("exact records (index,label,left coefficients,right coefficients) = " ++
  reprStr (records.map (fun tile =>
    (tile.index,tile.label.val,tile.left.toArray.toList,tile.right.toArray.toList))))
#eval IO.println ("every exact interval has the supplied exact tile length = " ++
  reprStr (records.all (fun tile => decide (sub tile.right tile.left = weights tile.label))))

#print axioms weights_intertwine
#print axioms history_endpoint_agrees
end Implementation.Substitutions.ExactPhysicalExamples
