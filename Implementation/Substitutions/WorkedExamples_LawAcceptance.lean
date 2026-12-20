import Implementation.Substitutions.WorkedExampleLawReport

/-! Test-only project law selection and positive/negative acceptance controls.
Changing these objects does not change the constructors or method requirements. -/
namespace Foundations.Substitutions.Law
def IrreduciblePisotLaw : Foundations.Substitutions.Law := GreedyMethod.InternalLaw
end Foundations.Substitutions.Law

namespace Implementation.Substitutions
open Foundations.Substitutions
open SourceCoordinates

theorem projectLaw_source_covered : ParrySourceParam.Covers Law.IrreduciblePisotLaw :=
  ParrySourceParam.internalLaw_sourceCoverage

theorem projectLaw_covers_ancestorRequirements :
    Law.Covers Law.IrreduciblePisotLaw AncestorMethod.InternalLaw := by
  intro rel admitted
  obtain ⟨irreducible,β,above,root,_⟩ := admitted
  exact ⟨irreducible,
    Foundations.RootIsolation.relation_constant_ne_zero_of_irreducible_root_gt_one
      rel irreducible β above root⟩

theorem projectLaw_ancestorGraph_covered (rel : List ℤ)
    (admitted : Law.IrreduciblePisotLaw rel) (C : ChosenRelationSource rel) :
    (∀ root a, ComponentActions.AncestorCoverage.Reachable C.input root a) ∧
    (∀ a, ∃ parent, a ∈ C.order.images parent) ∧
    (∀ a, C.order.images a ≠ []) :=
  AncestorMethod.source_covered Law.IrreduciblePisotLaw
    projectLaw_covers_ancestorRequirements rel admitted C

/-- The graph proof is established under its own sufficient conditions first;
the project test law is only one class to which that proof is applied. -/
theorem ancestorMethod_covered : AncestorGraphCoverage AncestorMethod.InternalLaw :=
  AncestorMethod.graph_covered _ (fun _ admitted => admitted)

theorem projectLaw_ancestor_covered : AncestorGraphCoverage Law.IrreduciblePisotLaw :=
  ancestorMethod_covered.restrict projectLaw_covers_ancestorRequirements

/-- A second input law exercises the same proof without root-growth or
contraction conditions. No change to the method or report is required. -/
def ancestorMethodAudit : LawCoverageAudit AncestorMethod.InternalLaw :=
  ⟨.inconclusive, .proved ancestorMethod_covered, .inconclusive⟩

example : AncestorGraphCoverage Law.IrreduciblePisotLaw :=
  AncestorMethod.GraphCoverage.restrict ancestorMethod_covered projectLaw_covers_ancestorRequirements

theorem projectLaw_permissive_ancestor_not_covered : ¬ AncestorGraphCoverage Law.permissive :=
  AncestorMethod.graph_not_covered_of_disconnected Law.permissive trivial

theorem projectLaw_physicalCoverage_iff :
    PhysicalComponentCoverage Law.IrreduciblePisotLaw ↔ PhysicalProducerCoverage :=
  suppliedLaw_physicalCoverage_iff _ (fun source => source.law)

theorem projectLaw_permissive_not_covered : ¬ FinalPhysicalMethodCovered Law.permissive :=
  finalPhysicalMethod_not_covered_permissive

def irreduciblePisotAudit : LawCoverageAudit Law.IrreduciblePisotLaw :=
  ⟨.proved projectLaw_source_covered, .proved projectLaw_ancestor_covered, .inconclusive⟩

def permissiveAudit : LawCoverageAudit Law.permissive :=
  ⟨.refuted ParrySourceParam.not_sourceCoverage_permissive,
    .refuted projectLaw_permissive_ancestor_not_covered,
    .refuted projectLaw_permissive_not_covered⟩

def projectLawReport : String :=
  suppliedLawReport Law.IrreduciblePisotLaw "Law.IrreduciblePisotLaw" irreduciblePisotAudit ++
    "\n" ++ suppliedLawReport Law.permissive "Law.permissive" permissiveAudit

#print axioms projectLaw_ancestor_covered
#print axioms projectLaw_permissive_ancestor_not_covered
end Implementation.Substitutions
