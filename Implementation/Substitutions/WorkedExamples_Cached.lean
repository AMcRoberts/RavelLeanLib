import Implementation.Substitutions.WorkedExampleCachedPipeline
import Implementation.Substitutions.WorkedExamples_LawAcceptance

#check Foundations.Substitutions.ComponentActions.irreducible_source_degree_one_of_contact_coverage
#check Foundations.Substitutions.ComponentActions.degree_gt_one_iff_persistent_contacts

/-! Worked examples with separate semantic law acceptance and row execution reports.

The law report is a proof-audit result for the supplied law object. It does not
inspect rows or depend on candidate budgets. Rows independently report their source
stage and produced artifacts; a settings limit is an execution observation.
-/

namespace Implementation
namespace Substitutions

#eval IO.println projectLawReport

open Foundations.Substitutions
open Foundations.Substitutions.Semantics
open Foundations.FiniteAdelicCarrier.Executable

/-- The per-relation family accepts the full incidence and word-order choices.
The legacy reports below evaluate one compatibility instance of this wider
source interface; universal physical coverage is reported separately. -/
def rowFamily (rel : List ℤ) : RelationConstructorFamily rel :=
  constructRelationFamily rel

#check ChosenRelationSource.full_charpoly
#check tryConstructRelationSource_complete

/-- Candidate indices tried (generator levels and enumeration interleaved). -/
def budget : ℕ := 24

/-- One row: source-stage execution and produced artifacts. No supplied-law verdict. -/
def rowReport (label : String) (rel : List ℤ) : String :=
  label ++ " " ++ reprStr rel ++ "\n" ++
    match hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
    | .error _ =>
      "  source stage: METHOD LIMIT (PROVED: beta inversion impossible at any budget; spectrum undetermined)\n" ++
      "  chain: stopped at stage 0 (beta-inverse); every later stage fails outright"
    | .ok inv =>
      match _hc : classifyRelationFromInverse rel inv budget with
      | .lawFails _ => "  source stage: METHOD LIMIT (certified source obstruction; spectrum undetermined)\n  chain: stopped at stage 0"
      | .budgetExhausted n =>
        "  source stage: INCONCLUSIVE, COVERAGE NOT ESTABLISHED FOR THIS ROW (no certificate within " ++ reprStr n ++ " candidates; too far in to calculate here)\n" ++
        "  chain: beta-inverse ok; stopped at stage 1 (certificate: budget exhausted)"
      | .certified C hcheck =>
        let p : ParrySourceParam := ParrySourceParam.ofCertified rel inv hinv C hcheck
        "  source stage: CHECKED (accepted source artifact)\n" ++
        "  chain: beta-inverse ok; certificate ok; Parry data ok: digits " ++ reprStr p.scan.digits ++
          ", N = " ++ reprStr p.scan.N ++ ", wrap " ++ reprStr p.scan.wrap ++ "\n" ++
        constructorHistoryReport p ++
        "         weight module: HNF basis " ++ reprStr (weightModuleBasis p) ++
          ", index in the ring " ++ reprStr (weightModuleIndex p) ++ "\n" ++
        (match weightTraceDual p with
          | none => "         trace dual: none (the weights do not span a full-rank module)\n"
          | some C =>
            "         trace-dual basis (power-basis coords): " ++ reprStr (C.toList.map (·.toList)) ++ "\n" ++
            "         dual basis interpreted exactly at the certified root; power basis [1,beta,...], polynomial " ++ reprStr (Foundations.RootIsolation.quotientRelationPolynomial rel).coeffs ++ "\n") ++
        "         beta-primary local factors at the primes of |rel0|: " ++
          (match betaPrimes ⟨rel.length, rel.map Neg.neg⟩ with
            | [] => "none (beta is a unit)"
            | ps => reprStr ps) ++ "\n" ++
        "         row geometric conclusion: strong coincidence, gap-rank descent, compact MT subtiles, completed GIFS; tiling/PDS not claimed" ++ "\n" ++ boundaryAuditReport p {} storedMultiplicityLine spectralReportLines

/-! ## 1. Final conclusion over the irreducible method law -/

-- #eval IO.println "== 1. final conclusion over GreedyMethod.InternalLaw =="
#check @GreedyMethod.InternalLaw
-- the row geometric conclusion: strong coincidence, gap-rank descent, compact MT subtiles, GIFS
#check @parry_lawConclusion
#check @parry_finalConclusions
#print axioms parry_lawConclusion
-- the law is derived from the stage data, and conversely
#check @ParrySourceParam.law
#check @ParrySourceParam.stage_exists_iff_sourceLaw
-- under the law, budget exhaustion is never final: a larger budget certifies
#check @classifyRelation_certified_of_law

/-! ## 2. Final conclusion over the permissive law -/

-- #eval IO.println "== 2. permissive law: no admission gate; every relation is run through the stages =="
-- a law failure is a proof of not-Law; budget exhaustion claims nothing; only relations
-- whose stages all succeed reach the law-level conclusion above
#check @classifyRelation_lawFails_not_law

/-! ## 3. Rows -/

-- #eval IO.println "== 3. rows: source-stage execution and chain depth, each evaluated before the next =="
-- 
-- #eval IO.println (rowReport "golden" [1,1])
-- 
-- #eval IO.println (rowReport "tribonacci" [1,1,1])
-- 
-- #eval IO.println (rowReport "tetranacci" [1,1,1,1])
-- 
-- #eval IO.println (rowReport "pentanacci" [1,1,1,1,1])
-- 
-- #eval IO.println (rowReport "plastic (cyclotomic Parry factor X^2-X+1)" [1,1,0])
-- 
-- #eval IO.println (rowReport "x^3 = x^2 + 1" [1,0,1])
-- 
-- #eval IO.println (rowReport "quadratic non-unit 2" [2,2])
-- 
-- #eval IO.println (rowReport "quadratic non-unit 3" [3,3])
-- 
-- #eval IO.println (rowReport "quadratic non-unit 4" [4,4])
-- 
-- #eval IO.println (rowReport "integer 3" [3])
-- 
-- #eval IO.println (rowReport "reciprocal k=3 (beta*gamma=1)" [-1,3])
-- 
-- #eval IO.println (rowReport "reciprocal k=4 (beta*gamma=1)" [-1,4])
-- 
-- #eval IO.println (rowReport "reciprocal k=10 (beta*gamma=1)" [-1,10])
-- 
-- #eval IO.println (rowReport "constant term zero: x^3 = x^2" [0,0,1])
-- 
-- #eval IO.println (rowReport "constant term zero: x^2 = x" [0,1])
-- 
-- #eval IO.println (rowReport "reducible (x-2)(x^2+x+1)" [2,1,1])
-- 
-- #eval IO.println (rowReport "reducible (x^2+1)(x^2-x-1)" [1,1,0,1])
-- 
-- #eval IO.println (rowReport "conjugate modulus 1.086" [2,0,1])
-- 
-- #eval IO.println (rowReport "conjugate -2.30" [3,-1])
-- 
-- #eval IO.println (rowReport "x^3 = 2 (conjugates modulus 1.26)" [2,0,0])
-- 
end Substitutions
end Implementation
