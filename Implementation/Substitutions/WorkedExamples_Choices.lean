import Foundations.Substitutions.RelationConstructorFamily

/-! Exact source construction from explicit matrix and word-order choices.
These evaluations test source artifacts and ordered replay, not spectral
coverage or a universal physical-producer claim. -/
namespace Implementation.Substitutions.ChoiceExamples
open Foundations.Substitutions
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.Substitutions.ComponentActions.PointedHistory
open Foundations.WordSubstitution
open scoped Matrix

def choiceRow (label : String) (rel : List ℤ)
    (matrix : Matrix (Fin rel.length) (Fin rel.length) ℕ)
    (images : Substitution (Fin rel.length)) : String :=
  match tryConstructRelationSource rel matrix images with
  | none => label ++ ": INADMISSIBLE (matrix polynomial or word counts mismatch)"
  | some source =>
    let depth := 3
    let counts := (List.finRange rel.length).map fun a => (source.histories depth a).length
    let replayed := (List.finRange rel.length).all fun a =>
      (source.histories depth a).all fun es => (run source.input (singleton a) es).isSome
    label ++ ": full polynomial CHECKED; words " ++ reprStr source.words ++
      "; histories at depth 3 " ++ reprStr counts ++ "; all replay " ++ reprStr replayed

#eval IO.println (choiceRow "golden" [1,1] ![![1,1],![1,0]] ![[0,1],[0]])
#eval IO.println (choiceRow "golden reversed" [1,1] ![![1,1],![1,0]] ![[1,0],[0]])
#eval IO.println (choiceRow "golden-square separate heads" [-1,3]
  ![![1,1],![1,2]] ![[0,1],[1,0,1]])
#eval IO.println (choiceRow "tribonacci" [1,1,1]
  ![![1,1,1],![1,0,0],![0,1,0]] ![[0,1],[0,2],[0]])
#eval IO.println (choiceRow "tribonacci reversed" [1,1,1]
  ![![1,1,1],![1,0,0],![0,1,0]] ![[1,0],[2,0],[0]])
#eval IO.println (choiceRow "reducible opposite orders" [0,2]
  ![![1,1],![1,1]] ![[0,1],[1,0]])
#eval IO.println (choiceRow "reducible equal orders" [0,2]
  ![![1,1],![1,1]] ![[0,1],[0,1]])
#eval IO.println (choiceRow "two expanding roots" [-5,5]
  ![![2,1],![1,3]] ![[0,0,1],[0,1,1,1]])
#eval IO.println (choiceRow "wrong full polynomial" [-1,3]
  ![![1,1],![1,0]] ![[0,1],[0]])
#eval IO.println (choiceRow "wrong word counts" [1,1]
  ![![1,1],![1,0]] ![[0],[0]])

#print axioms ChosenRelationSource.full_charpoly
#print axioms ChosenRelationSource.observation_injective
#print axioms tryConstructRelationSource_complete
end Implementation.Substitutions.ChoiceExamples
