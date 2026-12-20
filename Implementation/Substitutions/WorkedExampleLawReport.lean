import Implementation.Substitutions.SourceLawPhysicalSpectrum
import Foundations.Substitutions.Laws.AncestorMethodCoverage

/-! Proof-audit reporting for an explicitly supplied law. Concrete law
selection and acceptance controls live in WorkedExamples_LawAcceptance.
Row execution and classifier budgets do not determine these results. -/

namespace Implementation.Substitutions
open Foundations.Substitutions
open SourceCoordinates

abbrev AncestorGraphCoverage := AncestorMethod.GraphCoverage

/-- An audit result can report a conclusion only with its corresponding proof. -/
inductive CoverageAudit (claim : Prop) where
  | proved (proof : claim)
  | refuted (proof : ¬ claim)
  | inconclusive

def CoverageAudit.status {claim : Prop} : CoverageAudit claim → String
  | .proved _ => "PROVED"
  | .refuted _ => "REFUTED"
  | .inconclusive => "INCONCLUSIVE"

structure LawCoverageAudit (provided : Law) where
  source : CoverageAudit (ParrySourceParam.Covers provided)
  ancestor : CoverageAudit (AncestorGraphCoverage provided)
  physical : CoverageAudit (FinalPhysicalMethodCovered provided)

/-- Coverage on a larger law can be reused for a smaller supplied law.
A failure on the larger law does not prove failure on the smaller one. -/
def CoverageAudit.restrict {larger smaller : Prop} (implies : larger → smaller) :
    CoverageAudit larger → CoverageAudit smaller
  | .proved proof => .proved (implies proof)
  | .refuted _ => .inconclusive
  | .inconclusive => .inconclusive

def LawCoverageAudit.restrict {broader provided : Law}
    (audit : LawCoverageAudit broader) (included : Law.Covers provided broader) :
    LawCoverageAudit provided where
  source := audit.source.restrict (fun coverage rel admitted => coverage rel (included rel admitted))
  ancestor := audit.ancestor.restrict (fun coverage => coverage.restrict included)
  physical := audit.physical.restrict (fun coverage rel admitted => coverage rel (included rel admitted))

/-- The law and its proof audit are inputs. The display name has no role in
any proposition or method admission decision. -/
def suppliedLawReport (provided : Law) (label : String)
    (audit : LawCoverageAudit provided) : String :=
  "When tested under " ++ label ++ ", the law comes back " ++ audit.physical.status ++ ".\n" ++
  "  Source-method coverage: " ++ audit.source.status ++ ".\n" ++
  "  Ancestor-graph coverage: " ++ audit.ancestor.status ++ "."

/-- For any supplied law admitting every constructed source, physical
component coverage is equivalent to the universal producer obligation. -/
theorem suppliedLaw_physicalCoverage_iff (provided : Law)
    (admits : ∀ source : ParrySourceParam, provided source.rel) :
    PhysicalComponentCoverage provided ↔ PhysicalProducerCoverage := by
  constructor
  · intro coverage source
    exact coverage source (admits source)
  · intro producer
    exact physicalComponentCoverage_of_producer provided producer

end Implementation.Substitutions
