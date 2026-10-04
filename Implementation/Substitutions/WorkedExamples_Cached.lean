import Foundations.Substitutions.GreedyCertificateSearch
import Implementation.Substitutions.ParryFinalConclusion
import Implementation.Substitutions.ParrySpectralData
import Implementation.Substitutions.ParryBoundaryAudit
import Implementation.Substitutions.ParryNeighborStored
import Implementation.Substitutions.ParrySpectralReport

/-!
# Worked examples (cached): the executable head of the Parry pipeline, stored witnesses ON

Identical rows and stages to `WorkedExamples`.  The multiplicity-one line uses stored neighbor
witnesses (`storedNeighborArtifacts`): each is decoded and re-checked by `neighborCheck`, and the
interpreted search runs only when a witness is absent or fails the check.  The eigenfunction and
spectral lines come from the general `ParryConfigurationConjugacy` development.

Output order: (1) the final conclusion over the irreducible Pisot law, (2) the final
conclusion over the permissive law, then one block per row, each defined and evaluated
before the next.

The law annotates; it never gates.  Each row is run through the stages, and each stage
owns its precondition and fails with its own obstruction.  Every row prints two separate
facts:

* **law** -- whether `Law.irreduciblePisot` holds.  `HOLDS` means a stage source was
  built, and the law is then a theorem about it (`ParrySourceParam.law`, from the
  accepted certificate and `rel₀ ≠ 0`).  `FAILS` carries the β-inverse obstruction
  (`rel₀ = 0`), a proof of `¬ Law.irreduciblePisot`.  `UNDECIDED` is budget exhaustion:
  too far in to calculate under the candidate budget, nothing more.
* **chain** -- how far the stages got: β-inverse, certificate, Parry data and
  substitution, then the law-level geometric conclusion (`parry_lawConclusion`).

Exact algebraic data printed per row (not a spectral claim): the weight module's HNF basis
and index in the ring, and its trace-dual basis with Perron values.

What is and is not emitted.  The endpoint of this development is the exact geometric
conclusion (strong coincidence, gap-rank descent on the exact Γ carrier, compact MT subtiles,
the completed graph-directed equations), not the spectrum itself: passing from those to
pure discrete spectrum is the cited Minervino--Thuswaldner/Nakaishi step, and this
methodology has no Pontryagin dual with which to state the eigenvalue group.  No row
prints a spectrum.
-/

namespace Implementation
namespace Substitutions

open Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable

/-- Candidate indices tried (generator levels and enumeration interleaved). -/
def budget : ℕ := 24

def substitutionWords (s : ScanResult) : List (List ℕ) :=
  if hn : 0 < s.N then
    (List.finRange s.N).map fun a =>
      (ParryEndpoint.parrySubstitution s.digits s.N s.wrap hn a).map Fin.val
  else []

/-- One row: the law verdict and the chain depth, as separate lines. -/
def rowReport (label : String) (rel : List ℤ) : String :=
  label ++ " " ++ reprStr rel ++ "\n" ++
    match hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
    | .error _ =>
      "  law:   FAILS (beta is not invertible on the power basis: rel0 = 0; a proof of not-irreduciblePisot)\n" ++
      "  chain: stopped at stage 0 (beta-inverse); every later stage fails outright"
    | .ok inv =>
      match _hc : classifyRelation rel budget with
      | .lawFails _ => "  law:   FAILS\n  chain: stopped at stage 0"
      | .budgetExhausted n =>
        "  law:   UNDECIDED (no certificate within " ++ reprStr n ++ " candidates; too far in to calculate here)\n" ++
        "  chain: beta-inverse ok; stopped at stage 1 (certificate: budget exhausted)"
      | .certified C hcheck =>
        let p : ParrySourceParam := ParrySourceParam.ofCertified rel inv hinv C hcheck
        "  law:   HOLDS (derived: accepted certificate and rel0 <> 0 give irreducible Pisot)\n" ++
        "  chain: beta-inverse ok; certificate ok; Parry data ok: digits " ++ reprStr p.scan.digits ++
          ", N = " ++ reprStr p.scan.N ++ ", wrap " ++ reprStr p.scan.wrap ++ "\n" ++
        "         sigma = " ++ reprStr (substitutionWords p.scan) ++ "\n" ++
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
        "         law-level conclusion: strong coincidence, gap-rank descent, compact MT subtiles, completed GIFS; tiling/PDS not claimed" ++ "\n" ++ boundaryAuditReport p {} storedMultiplicityLine spectralReportLines

/-! ## 1. Final conclusion over the irreducible Pisot law -/

#eval IO.println "== 1. final conclusion over Law.irreduciblePisot =="
#check @Law.irreduciblePisot_implies_pisot
-- the law-level conclusion: strong coincidence, gap-rank descent, compact MT subtiles, GIFS
#check @parry_lawConclusion
#check @parry_finalConclusions
#print axioms parry_lawConclusion
-- the law is derived from the stage data, and conversely
#check @ParrySourceParam.law
#check @ParrySourceParam.stage_exists_iff_law
-- under the law, budget exhaustion is never final: a larger budget certifies
#check @classifyRelation_certified_of_law

/-! ## 2. Final conclusion over the permissive law -/

#eval IO.println "== 2. permissive law: no admission gate; every relation is run through the stages =="
-- a law failure is a proof of not-Law; budget exhaustion claims nothing; only relations
-- whose stages all succeed reach the law-level conclusion above
#check @classifyRelation_lawFails_not_law

/-! ## 3. Rows -/

#eval IO.println "== 3. rows: law verdict and chain depth, each evaluated before the next =="

#eval IO.println (rowReport "golden" [1,1])

#eval IO.println (rowReport "tribonacci" [1,1,1])

#eval IO.println (rowReport "tetranacci" [1,1,1,1])

#eval IO.println (rowReport "pentanacci" [1,1,1,1,1])

#eval IO.println (rowReport "plastic (cyclotomic Parry factor X^2-X+1)" [1,1,0])

#eval IO.println (rowReport "x^3 = x^2 + 1" [1,0,1])

#eval IO.println (rowReport "quadratic non-unit 2" [2,2])

#eval IO.println (rowReport "quadratic non-unit 3" [3,3])

#eval IO.println (rowReport "quadratic non-unit 4" [4,4])

#eval IO.println (rowReport "integer 3" [3])

#eval IO.println (rowReport "reciprocal k=3 (beta*gamma=1)" [-1,3])

#eval IO.println (rowReport "reciprocal k=4 (beta*gamma=1)" [-1,4])

#eval IO.println (rowReport "reciprocal k=10 (beta*gamma=1)" [-1,10])

#eval IO.println (rowReport "constant term zero: x^3 = x^2" [0,0,1])

#eval IO.println (rowReport "constant term zero: x^2 = x" [0,1])

#eval IO.println (rowReport "reducible (x-2)(x^2+x+1)" [2,1,1])

#eval IO.println (rowReport "reducible (x^2+1)(x^2-x-1)" [1,1,0,1])

#eval IO.println (rowReport "conjugate modulus 1.086" [2,0,1])

#eval IO.println (rowReport "conjugate -2.30" [3,-1])

#eval IO.println (rowReport "x^3 = 2 (conjugates modulus 1.26)" [2,0,0])

end Substitutions
end Implementation
