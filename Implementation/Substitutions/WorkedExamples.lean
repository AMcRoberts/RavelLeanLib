import Implementation.Substitutions.WorkedExamples_LawAcceptance
import Foundations.Substitutions.GreedyCertificateSearch
import Implementation.Substitutions.ParryFinalConclusion
import Implementation.Substitutions.SourceSpectralData
import Implementation.Substitutions.SourceSpectralReport
import Implementation.Substitutions.ParryBoundaryAudit
import Implementation.Substitutions.SourceLawPureDiscreteSpectrum
import Implementation.Substitutions.SourceLawPhysicalSpectrum
import Implementation.Substitutions.SourceBroadCompactModel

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

/-- Candidate indices tried (generator levels and enumeration interleaved). -/
def budget : ℕ := 24

def substitutionWords (s : ScanResult) : List (List ℕ) :=
  if hn : 0 < s.N then
    (List.finRange s.N).map fun a =>
      (ParryEndpoint.parrySubstitution s.digits s.N s.wrap hn a).map Fin.val
  else []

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
        "         row geometric conclusion: strong coincidence, gap-rank descent, compact MT subtiles, completed GIFS" ++ "\n" ++
        "         broad target: PT x R modulo the exact diagonal return lattice (non-unit capable)" ++ "\n" ++
        boundaryAuditReport p {} multiplicityPending spectralReportLines

/-! ## 1. Final conclusion over a supplied covered law

These are proof-bearing conclusion blocks.  There is no runtime verdict here: if this file is
green, Lean has checked the stated propositions.
-/

theorem worked_internalLaw_reflexive
    (rel : List ℤ) (hlaw : GreedyMethod.InternalLaw rel) : GreedyMethod.InternalLaw rel :=
  hlaw

theorem worked_source_has_lawConclusion (p : ParrySourceParam) :
    LawConclusion parrySchema () () p (parryCarrier p) :=
  parry_lawConclusion p

theorem worked_source_has_finalGeometricConclusions (p : ParrySourceParam) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence
        (parryConclusionWitness p).certificate.substitution ∧
      (∀ b, IsCompact ((parryConclusionWitness p).certificate.mtSubtile b)) :=
  parry_finalConclusions p

/-- The geometric conclusion and canonical companion-solenoid spectrum share one source. -/
theorem worked_source_has_finalConclusion_with_pureDiscrete (p : ParrySourceParam) :
    LawConclusion parrySchema () () p (parryCarrier p) ∧
      Foundations.Substitutions.Geometry.PureDiscreteSpectra
        (SourceCoordinates.rowSpectralProfile p) :=
  SourceCoordinates.source_finalConclusion_with_pureDiscrete p

#print axioms worked_source_has_finalConclusion_with_pureDiscrete

theorem worked_coveredLaw_eventually_certified
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ N, ∀ M, N ≤ M → ∃ (C : GreedyBoundCertificate rel) (hc : C.check = true),
      classifyRelation rel M = .certified C hc :=
  SourceCoordinates.sourceLaw_eventually_certified rel (hcover rel hrel)

theorem worked_coveredLaw_eventually_broadCompactModel
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ N, ∀ M, N ≤ M →
      ∃ (inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩)
        (hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ = .ok inv)
        (C : GreedyBoundCertificate rel) (hc : C.check = true),
          classifyRelation rel M = .certified C hc ∧
          let p := ParrySourceParam.ofCertified rel inv hinv C hc
          Function.Injective (Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge.sourceDiagonal p) ∧
          (∃ K : Set (Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge.SourceAmbient p), IsCompact K ∧
            ∀ y, ∃ q, y - Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge.sourceDiagonal p q ∈ K) :=
  SourceCoordinates.coveredLaw_eventually_broadCompactModel provided hcover rel hrel

theorem worked_coveredLaw_eventually_pureDiscrete
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ N, ∀ M, N ≤ M →
      ∃ (inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩)
        (hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ = .ok inv)
        (C : GreedyBoundCertificate rel) (hc : C.check = true),
          classifyRelation rel M = .certified C hc ∧
          let p := ParrySourceParam.ofCertified rel inv hinv C hc
          Nonempty (SourceCoordinates.LawSpectralBoundaryData rel) ∧
          Foundations.Substitutions.Geometry.PureDiscreteSpectra
            (SourceCoordinates.rowSpectralProfile p) :=
  SourceCoordinates.coveredLaw_eventually_pureDiscrete provided hcover rel hrel

/-- Coverage composes from the exact methodology guarantees; runtime settings do not enter
this law-level statement. The conclusion refers to physical translation. -/
theorem worked_exactMethodologies_cover_finalConclusion
    (provided : Law)
    (methods : SourceCoordinates.CoveredExactPhysicalMethodologies provided) :
    SourceCoordinates.FinalPhysicalMethodCovered provided := by
  intro rel admitted
  obtain ⟨settings, output, executed, semantic⟩ :=
    methods.conclusionAvailableInFiniteTime rel admitted
  exact semantic

/-- The source method's positive law control guarantees eventual finite completion. -/
theorem worked_internalLaw_source_eventuallyCovered :
    checkedSourceMethod.EventuallyCovers GreedyMethod.InternalLaw :=
  checkedSourceMethod_eventually_internalLaw

/-- The permissive law is a semantic noncoverage control, independent of runtime settings. -/
theorem worked_permissive_finalMethod_not_covered :
    ¬ SourceCoordinates.FinalPhysicalMethodCovered Law.permissive :=
  SourceCoordinates.finalPhysicalMethod_not_covered_permissive

#check @SourceCoordinates.CoveredExactPhysicalMethodologies.conclusionAvailableInFiniteTime
#print axioms worked_exactMethodologies_cover_finalConclusion
#print axioms worked_permissive_finalMethod_not_covered

/-! ## 2. Final conclusion over the permissive law

The permissive coverage result is the semantic negative-control theorem above.
Its report is independent of row execution. The following row rejection lemma is
an execution-stage guarantee and is not used to calculate a law-level verdict.
-/

theorem worked_lawFailure_is_definitive
    (rel : List ℤ) (levels : ℕ)
    (o : BetaInverseObstruction ⟨rel.length, rel.map Neg.neg⟩)
    (h : classifyRelation rel levels = .lawFails o) :
    ¬ ParrySourceParam.SourceLaw rel :=
  SourceCoordinates.classifyRelation_lawFails_not_sourceLaw rel levels o h

/-! ## 3. Rows -/

#eval IO.println "== 3. rows: source-stage execution and chain depth, each evaluated before the next =="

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
