import Foundations.Substitutions.Laws.SourceCoverage
import Foundations.Substitutions.GreedyCertificateSearch
import Foundations.Substitutions.Geometry.ExactMethodCoverage
import Foundations.Substitutions.Geometry.MethodConclusionOutcome

/-! Exact source-method coverage. The user-selected runtime budget is never
part of the law: admitted rows have an eventual finite successful execution.
-/
namespace Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable

/-- The existing classifier is the exact source producer. -/
def checkedSourceMethod : ExactMethod (List ℤ) (fun _ => ParrySourceParam) ℕ where
  execute := ParrySourceParam.ofClassification
  valid rel source := source.rel = rel
  sound := by
    intro rel budget source executed
    unfold ParrySourceParam.ofClassification at executed
    split at executed
    · cases executed
    · split at executed
      · have hrel := congrArg ParrySourceParam.rel (Option.some.inj executed)
        exact hrel.symm
      · cases executed

/-- An inverse obstruction prevents this producer at every budget. This is
not a statement about the spectrum of any separately supplied dynamical system. -/
theorem checkedSourceMethod_none_of_inverse_obstruction (rel : List ℤ)
    (obstruction : BetaInverseObstruction ⟨rel.length, rel.map Neg.neg⟩)
    (blocked : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ = .error obstruction) :
    ∀ settings, checkedSourceMethod.execute rel settings = none := by
  intro settings
  change ParrySourceParam.ofClassification rel settings = none
  unfold ParrySourceParam.ofClassification
  split
  · rfl
  · rename_i inverse succeeded
    rw [blocked] at succeeded
    cases succeeded

/-- All sufficiently large budgets produce a source on every admitted row. -/
theorem checkedSourceMethod_eventually_covered
    (provided : Law) (coverage : ParrySourceParam.Covers provided) :
    checkedSourceMethod.EventuallyCovers provided := by
  intro rel admitted
  obtain ⟨inv, hinv, certificate, checked⟩ := coverage rel admitted
  let source := ParrySourceParam.ofCertified rel inv hinv certificate checked
  obtain ⟨N, hN⟩ := classifyRelation_certified_of_law rel source.law
  refine ⟨N, fun budget hbudget => ?_⟩
  obtain ⟨certificate, checked, executed⟩ := hN budget hbudget
  have hclass : classifyRelationFromInverse rel inv budget = .certified certificate checked := by
    simpa only [classifyRelation, hinv] using executed
  refine ⟨ParrySourceParam.ofCertified rel inv hinv certificate checked, ?_⟩
  change ParrySourceParam.ofClassification rel budget = _
  unfold ParrySourceParam.ofClassification
  split
  · rename_i obstruction herror
    rw [hinv] at herror
    cases herror
  · rename_i inv' hinv'
    have heq : inv' = inv := Except.ok.inj (hinv'.symm.trans hinv)
    subst inv'
    rw [hclass]

/-- Finite completion follows immediately from eventual completion. -/
theorem checkedSourceMethod_covered
    (provided : Law) (coverage : ParrySourceParam.Covers provided) :
    checkedSourceMethod.Covers provided := by
  intro rel admitted
  obtain ⟨settings, eventual⟩ := checkedSourceMethod_eventually_covered provided coverage rel admitted
  obtain ⟨source, executed⟩ := eventual settings le_rfl
  exact ⟨settings, source, executed⟩

/-- Exact coverage of the irreducible-Pisot law, with no runtime-budget restriction. -/
theorem checkedSourceMethod_eventually_internalLaw :
    checkedSourceMethod.EventuallyCovers GreedyMethod.InternalLaw :=
  checkedSourceMethod_eventually_covered _ ParrySourceParam.internalLaw_sourceCoverage

/-- The source method is semantically correct wherever it actually produces an output. -/
theorem checkedSourceMethod_semantic (rel : List ℤ) (source : ParrySourceParam)
    (valid : checkedSourceMethod.valid rel source) : GreedyMethod.InternalLaw rel := by
  change source.rel = rel at valid
  rw [← valid]
  exact source.law

/-- A limited run retains both semantic validity and the finite-completion guarantee. -/
def runCoveredSource (provided : Law) (coverage : ParrySourceParam.Covers provided)
    (rel : List ℤ) (admitted : provided rel) (settings : ℕ) :=
  checkedSourceMethod.runCovered provided GreedyMethod.InternalLaw
    (checkedSourceMethod_covered provided coverage) checkedSourceMethod_semantic rel admitted settings

/-- This API preserves the proved finite-completion guarantee when a run is limited. -/
def coveredSourceOutcome (provided : Law) (coverage : ParrySourceParam.Covers provided)
    (rel : List ℤ) (admitted : provided rel) (settings : ℕ) :
    ExactMethod.ConclusionOutcome checkedSourceMethod rel (GreedyMethod.InternalLaw rel) :=
  (runCoveredSource provided coverage rel admitted settings).toConclusionOutcome

/-- A relation satisfying the internal irreducible-Pisot law cannot be rejected at any settings. -/
theorem law_valid_classifier_ne_rejection (rel : List ℤ)
    (admitted : GreedyMethod.InternalLaw rel) (settings : ℕ)
    (obstruction : BetaInverseObstruction ⟨rel.length, rel.map Neg.neg⟩) :
    classifyRelation rel settings ≠ .lawFails obstruction := by
  intro rejected
  exact classifyRelation_lawFails_not_law rel settings obstruction rejected admitted

/-- The permissive negative control is mathematical noncoverage, not a small-budget observation. -/
theorem checkedSourceMethod_not_covered_permissive :
    ¬ checkedSourceMethod.Covers Law.permissive := by
  intro coverage
  obtain ⟨settings, source, executed⟩ := coverage [0] trivial
  have valid := checkedSourceMethod.sound [0] settings source executed
  have hsource : ParrySourceParam.SourceLaw [0] := by
    rw [← valid]
    exact source.sourceLaw
  exact ParrySourceParam.not_sourceLaw_zero hsource

#print axioms checkedSourceMethod_eventually_internalLaw
#print axioms checkedSourceMethod_not_covered_permissive
end Foundations.Substitutions
