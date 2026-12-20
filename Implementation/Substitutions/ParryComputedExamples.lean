import Foundations.Substitutions.ParryBoundary

/-! # Execution of the actual universal Parry constructor

These fixtures exercise the schema and universal constructor, not a
parallel hand-written substitution. Sources are assembled from checked
classification and inverse stages; the fixtures supply no law proof.
-/

namespace Implementation.Substitutions

open Foundations.Substitutions Foundations.Substitutions.ParryReturn
open Foundations.FiniteAdelicCarrier.Executable

def parryConstructorReport (p : ParrySourceParam) : String :=
  let C := universalSourceConstructor parrySchema () () p
  let F := parrySchema.at () ()
  let n := F.alphabetLength p
  let words := (List.finRange n).map fun a =>
    ((derivedSubstitution F p) a).map Fin.val
  let weights := (List.finRange n).map p.weight
  let digits := (List.finRange n).map fun a => (List.finRange p.1.length).map (p.digit a)
  reprStr (p.scan,C.ring,n,words,weights,digits,p.coincidenceBound)

def parryStageReport (rel : List ℤ) : Option String :=
  (ParrySourceParam.ofClassification rel 24).map parryConstructorReport

-- #eval (ParrySourceParam.ofClassification [1,1] 24).map ParrySourceParam.scan
-- #eval parryStageReport [1,1]
-- #eval parryStageReport [1,1,0]
-- #eval parryStageReport [-1,8]
-- #eval parryStageReport [3]
-- 
end Implementation.Substitutions
