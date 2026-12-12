import Foundations.Substitutions.ComponentActions.AncestorCoverage
import Foundations.Substitutions.Laws.Law

/-! Coverage of the ancestor method under a supplied relation law.
The method states only its own operator requirements. No project acceptance
law or arithmetic classification is selected here. -/
namespace Foundations.Substitutions.AncestorMethod
open ComponentActions.AncestorCoverage

/-- Sufficient intrinsic requirements for reachability, parent existence and
non-erasure. This is not asserted to be the maximal class the method covers. -/
def InternalLaw : Law := fun rel =>
  Irreducible (Foundations.RootIsolation.quotientRelationPolynomial rel).toPolynomial ∧
    rel.getD 0 0 ≠ 0

def GraphCoverage (provided : Law) : Prop :=
  ∀ rel, provided rel → ∀ C : ChosenRelationSource rel,
    ∀ root a, Reachable C.input root a

def SourceCoverage (provided : Law) : Prop :=
  ∀ rel, provided rel → ∀ C : ChosenRelationSource rel,
    (∀ root a, Reachable C.input root a) ∧
    (∀ a, ∃ parent, a ∈ C.order.images parent) ∧
    (∀ a, C.order.images a ≠ [])

/-- A theorem proved on a broader class also covers any supplied sub-class.
The broader class need not equal the supplied law or this method's sufficient
internal requirements. -/
theorem GraphCoverage.restrict {broader provided : Law}
    (coverage : GraphCoverage broader) (included : Law.Covers provided broader) :
    GraphCoverage provided := fun rel admitted => coverage rel (included rel admitted)

theorem SourceCoverage.restrict {broader provided : Law}
    (coverage : SourceCoverage broader) (included : Law.Covers provided broader) :
    SourceCoverage provided := fun rel admitted => coverage rel (included rel admitted)

theorem source_covered (provided : Law) (covers : Law.Covers provided InternalLaw) :
    SourceCoverage provided := by
  intro rel admitted C
  obtain ⟨irreducible,nonzero⟩ := covers rel admitted
  have constant := chosen_source_constant_nonzero C nonzero
  exact ⟨fun root a => chosen_source_ancestor_coverage C irreducible root a,
    every_letter_has_parent C.input constant, source_nonerasing C.input constant⟩

theorem graph_covered (provided : Law) (covers : Law.Covers provided InternalLaw) :
    GraphCoverage provided := fun rel admitted C => (source_covered provided covers rel admitted C).1

/-- Any incoming law admitting a particular disconnected source fails graph
coverage. Selecting a concrete negative-control law belongs to the tests. -/
theorem graph_not_covered_of_disconnected (provided : Law)
    (admitted : provided [-2,3]) : ¬ GraphCoverage provided := by
  intro coverage
  exact disconnected_source_not_reachable (coverage [-2,3] admitted disconnectedSource 0 1)

#print axioms source_covered
end Foundations.Substitutions.AncestorMethod
