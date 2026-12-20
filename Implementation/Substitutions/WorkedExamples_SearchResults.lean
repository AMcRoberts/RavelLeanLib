import Implementation.Substitutions.WorkedExamples_RecurrentPhysical
import Implementation.Substitutions.WorkedExamples_CanonicalEncoding
import Foundations.Substitutions.ComponentActions.AncestorCoverage
import Foundations.Substitutions.ComponentActions.EmptyContextObstruction
import Foundations.Substitutions.Geometry.UniformRoofOwner

/-! Input/output ledger for searches next to physical construction. Closed
formulae are proved in Foundations; the retained searches are regression
baselines and diagnostics, not conjectural first-choice paths. -/
namespace Implementation.Substitutions.SearchResults
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.ComponentActions.AncestorCoverage
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.Substitutions.Geometry
open RecurrentPhysicalExamples

def minimalFilledDepth (reversed : Bool) (radius : ℕ) : ℕ :=
  Nat.find (show ∃ n, radius ≤ ((ancestors reversed).level n).pre.length ∧
      radius ≤ ((ancestors reversed).level n).post.length from
    ⟨(seed reversed).depthForRadius radius,(seed reversed).fills radius⟩)

def alphabet : AlphabetTable (Fin 2) :=
  ⟨[0,1],by decide,by intro a; fin_cases a <;> decide⟩

theorem reaches_two (reversed : Bool) (a b : Fin 2) :
    Reachable (⟨rule reversed⟩ : Input (Fin 2)) a b := by
  refine ⟨2,?_⟩
  cases reversed <;> fin_cases a <;> fin_cases b <;>
    simp [substituteIterate,substituteWord,rule]

def firstParentHistory (reversed : Bool) : History (rule reversed) where
  ancestor _ := 0
  occurrence _ := ⟨0,0,if reversed then [1] else [],if reversed then [] else [1]⟩
  actual _ := by cases reversed <;> rfl
  parent _ := rfl
  child _ := rfl

theorem first_parent_is_history_edge (reversed : Bool) :
    searchParent (⟨rule reversed⟩ : Input (Fin 2)) alphabet 0 =
      some ((firstParentHistory reversed).occurrence 0) := by
  cases reversed <;> decide +kernel

/-- Both searches return legal parents, yet repeating their first choice
cannot produce a bilateral seed. Word reversal exchanges the missing side. -/
theorem first_parent_not_cofinal (reversed : Bool) :
    ¬ ∃ K : CofinalHistory (rule reversed), K.toHistory = firstParentHistory reversed := by
  cases reversed with
  | false => exact (firstParentHistory false).no_cofinal_of_empty_left (fun _ => rfl)
  | true => exact (firstParentHistory true).no_cofinal_of_empty_right (fun _ => rfl)

#eval do
  IO.println "search\tinput\tsearched_result\tproved_closed_result\tadditional_observation"
  for reversed in [false,true] do
    for radius in List.range 17 do
      IO.println ("context_depth\t" ++ reprStr (reversed,radius) ++ "\t" ++
        reprStr ((searchedSeed reversed).depthForRadius radius) ++ "\t" ++
        reprStr ((seed reversed).depthForRadius radius) ++ "\tactual_minimum=" ++
        reprStr (minimalFilledDepth reversed radius))
    for a in List.finRange 2 do
      for b in List.finRange 2 do
        IO.println ("ancestor_depth\t" ++ reprStr (reversed,a.val,b.val) ++ "\t" ++
          reprStr (firstReachingDepth (⟨rule reversed⟩ : Input (Fin 2)) a b (reaches_two reversed a b)) ++
          "\tnot_replaced\tincidence_support")
    for a in List.finRange 2 do
      IO.println ("first_parent\t" ++ reprStr (reversed,a.val) ++ "\t" ++
        reprStr ((searchParent (⟨rule reversed⟩ : Input (Fin 2)) alphabet a).map
          (fun e : PrefixSuffixStep (Fin 2) => (e.parent.val,e.pre.map Fin.val,e.suffix.map Fin.val))) ++
        "\tnot_replaced\tparent_legal_does_not_imply_cofinal")
  for tileLength in ([1/2,1,3/2,2,3] : List ℚ) do
    if positive : 0 < tileLength then
      for j in List.range 25 do
        let origin : ℚ := ((j : ℤ)-12)/3
        IO.println ("uniform_owner\t" ++ reprStr (origin,tileLength) ++ "\t" ++
          reprStr (UniformRoofOwner.searchedOwner origin tileLength positive) ++ "\t" ++
          reprStr (UniformRoofOwner.owner origin tileLength) ++ "\texact_half_open_owner")

#print axioms first_parent_not_cofinal
#print axioms History.threePhaseDepth_eq_search
#print axioms UniformRoofOwner.searchedOwner_eq_owner
end Implementation.Substitutions.SearchResults
