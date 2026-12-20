import Foundations.Substitutions.RelationConstructorFamily
import Foundations.Substitutions.ComponentActions.PeriodicContextVisits
import Foundations.Substitutions.Geometry.ExactPhysicalCoordinates

/-! Regression for cofinal realization when no single occurrence has both
contexts nonempty. Both word orders of a compatible matrix are exercised.
Only exact rational physical endpoint data are evaluated. -/
namespace Implementation.Substitutions.RecurrentPhysicalExamples
open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry.ExactPhysicalCoordinates
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open scoped Matrix

def rule (reversed : Bool) : Substitution (Fin 2) :=
  ![if reversed then [1,0] else [0,1],[0]]

def source (reversed : Bool) : ChosenRelationSource [1,1] :=
  constructRelationFamily [1,1]
    ⟨(![![1,1],![1,0]] : Matrix (Fin 2) (Fin 2) ℕ),by decide +kernel⟩
    ⟨rule reversed,by
      intro a b
      cases reversed <;> fin_cases a <;> fin_cases b <;> simp [rule]⟩

def ancestor (n : ℕ) : Fin 2 := if n%3 = 2 then 1 else 0

def edge (reversed : Bool) (n : ℕ) : PrefixSuffixStep (Fin 2) :=
  if n%3 = 0 then
    ⟨0,0,if reversed then [1] else [],if reversed then [] else [1]⟩
  else if n%3 = 1 then ⟨1,0,[],[]⟩
  else ⟨0,1,if reversed then [] else [0],if reversed then [0] else []⟩

def ancestors (reversed : Bool) : History (rule reversed) where
  ancestor := ancestor
  occurrence := edge reversed
  actual n := by
    rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h | h | h
    all_goals cases reversed <;> simp [edge,h,PrefixSuffixStep.Valid,rule]
  parent n := by
    rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h | h | h
    · have next : (n+1)%3 = 1 := by omega
      simp [edge,ancestor,h,next]
    · have next : (n+1)%3 = 2 := by omega
      simp [edge,ancestor,h,next]
    · have next : (n+1)%3 = 0 := by omega
      simp [edge,ancestor,h,next]
  child n := by
    rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h | h | h
    all_goals simp [edge,ancestor,h]

def searchedSeed (reversed : Bool) : CofinalHistory (rule reversed) :=
  (ancestors reversed).cofinalOfRecurrentContexts
    (by intro a; cases reversed <;> fin_cases a <;> simp [rule])
    (by
      intro n
      cases reversed with
      | false =>
        refine ⟨3*n+2,by omega,?_⟩
        have residue : (3*n+2)%3 = 2 := by omega
        simp [ancestors,edge,residue]
      | true =>
        refine ⟨3*n,by omega,?_⟩
        have residue : (3*n)%3 = 0 := by omega
        simp [ancestors,edge,residue])
    (by
      intro n
      cases reversed with
      | false =>
        refine ⟨3*n,by omega,?_⟩
        have residue : (3*n)%3 = 0 := by omega
        simp [ancestors,edge,residue]
      | true =>
        refine ⟨3*n+2,by omega,?_⟩
        have residue : (3*n+2)%3 = 2 := by omega
        simp [ancestors,edge,residue])

def leftOffset (reversed : Bool) : Fin 3 := if reversed then 0 else 2
def rightOffset (reversed : Bool) : Fin 3 := if reversed then 2 else 0

theorem leftSchedule (reversed : Bool) (n : ℕ) :
    ((ancestors reversed).occurrence n).pre.isEmpty = decide (n%3 ≠ (leftOffset reversed).val) := by
  rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h | h | h
  all_goals cases reversed <;> simp [ancestors,edge,leftOffset,h]

theorem rightSchedule (reversed : Bool) (n : ℕ) :
    ((ancestors reversed).occurrence n).suffix.isEmpty = decide (n%3 ≠ (rightOffset reversed).val) := by
  rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with h | h | h
  all_goals cases reversed <;> simp [ancestors,edge,rightOffset,h]

/-- The proven schedule now replaces radius search in the physical seed. -/
def seed (reversed : Bool) : CofinalHistory (rule reversed) :=
  (ancestors reversed).cofinalOfThreePhase
    (by intro a; cases reversed <;> fin_cases a <;> simp [rule])
    (leftOffset reversed) (rightOffset reversed) (leftSchedule reversed) (rightSchedule reversed)

theorem searched_depth_eq_closed (reversed : Bool) (radius : ℕ) :
    (searchedSeed reversed).depthForRadius radius = (seed reversed).depthForRadius radius := by
  change Nat.find _ = threePhaseDepth (leftOffset reversed) (rightOffset reversed) radius
  apply (ancestors reversed).threePhaseDepth_eq_search
    (leftOffset reversed) (rightOffset reversed) (leftSchedule reversed) (rightSchedule reversed)

theorem depth_closed_form (reversed : Bool) (radius : ℕ) :
    (seed reversed).depthForRadius radius = 3*radius := by
  cases reversed <;> cases radius <;>
    simp [seed,History.cofinalOfThreePhase,threePhaseDepth,leftOffset,rightOffset] <;> omega

/-- β² = β+1; the tile lengths are β and 1. -/
def weights : Fin 2 → Coordinates 2 :=
  ![Vector.ofFn ![0,1],Vector.ofFn ![1,0]]

theorem weights_intertwine (reversed : Bool) :
    LetterIntertwines (source reversed).input (source reversed).ring
      (fun a => coordinateFunction (weights a)) := by
  change LetterIntertwines (⟨rule reversed⟩ : Input (Fin 2)) ⟨2,[-1,-1]⟩
    (fun a => coordinateFunction (weights a))
  intro a
  cases reversed <;> fin_cases a <;> funext i <;> fin_cases i <;>
    norm_num [coordinateMap,act,basis,incidence,weights,coordinateFunction,
      Vector.get,Fin.cast,rule,rationalBetaMul,qcoeff,zcoeff,Fin.sum_univ_two]

def records (reversed : Bool) :=
  tilesFromHistory (seed reversed) weights (Vector.ofFn ![0,0]) (-3) 7

#eval ([false,true].map fun reversed =>
  (reversed,(source reversed).words,
    [0,1,2,4,8,16,32].map (fun radius => (radius,(seed reversed).depthForRadius radius))))

#eval ([false,true].map fun reversed =>
  (reversed,(records reversed).map (fun tile =>
    (tile.index,tile.label.val,tile.left.toArray.toList,tile.right.toArray.toList)),
    (records reversed).all (fun tile => decide (sub tile.right tile.left = weights tile.label))))

#print axioms weights_intertwine
end Implementation.Substitutions.RecurrentPhysicalExamples
