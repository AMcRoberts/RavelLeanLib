import Implementation.Substitutions.SourceOriginalHistoryCarrier
import Foundations.WordSubstitution.ReturnCharge

/-!
# Actual return licensing annihilates finite source-word charges

The four occurrences in ONE source iterate are essential. Merely placing a
local displacement in the original length module does not supply this fact.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier.Executable

namespace SourcePairReturn

variable {p : SourceData}

theorem SeedWitness.returnVector_charge_zero (s : SeedWitness p)
    (C : ReturnCharge.Certificate p.sigma) : C.evaluate s.returnVector = 0 := by
  unfold SeedWitness.returnVector
  rw [map_sub,C.evaluate_word,C.evaluate_word,
    C.prefix_at_every_depth s.depth s.ancestor _ _ _ s.returnLeft.split,
    C.prefix_at_every_depth s.depth s.ancestor _ _ _ s.returnRight.split,
    s.sameReturnLabel,sub_self]

/-- This is an unconditional conclusion for EVERY literal source seed,
given only the finite original-image charge certificate. No admissibility
conclusion or global source theorem is included among the certificate fields. -/
theorem SeedWitness.return_charge_zero (s : SeedWitness p)
    (C : ReturnCharge.Certificate p.sigma) :
    C.evaluate s.originalDefect-C.height s.state.minus+C.height s.state.plus = 0 := by
  exact C.four_occurrence_charge_zero s.depth s.ancestor
    s.plus.label s.minus.label s.returnLeft.label s.returnRight.label
    s.plus.pre s.plus.suffix s.minus.pre s.minus.suffix
    s.returnLeft.pre s.returnLeft.suffix s.returnRight.pre s.returnRight.suffix
    s.plus.split s.minus.split s.returnLeft.split s.returnRight.split s.sameReturnLabel

/-- An integer potential in a virtual graph is NOT a return witness. A
nonzero certified charge excludes exactly that putative source history. -/
theorem nonzero_return_charge_excludes_seed (C : ReturnCharge.Certificate p.sigma)
    (s : State p) (D : StrandLattice (Fin p.N))
    (nonzero : C.evaluate D-C.height s.minus+C.height s.plus ≠ 0) :
    ¬ ∃ w : SeedWitness p, w.state = s ∧ w.originalDefect = D := by
  rintro ⟨w,hs,hD⟩
  apply nonzero
  rw [← hs,← hD]
  exact w.return_charge_zero C

/-- Global return-blind charges annihilate genuine same-state history
differences. The virtual charge obstruction and actual count ambiguity are
therefore different mechanisms; one cannot silently substitute for the other. -/
theorem sourceHistoryDifference_return_charge_zero
    (C : ReturnCharge.Certificate p.sigma) (S : Set (State p))
    {D : StrandLattice (Fin p.N)} (actual : D ∈ sourceHistoryDifferences p S) :
    C.evaluate D = 0 := by
  obtain ⟨s,t,_,same,rfl⟩ := actual
  have left := s.return_charge_zero C
  have right := t.return_charge_zero C
  rw [same] at left
  rw [map_sub]
  linarith

section Observations
variable {G : Type*} [AddCommGroup G]

/-- A charge descends to an exact field observation whenever its values on
the ORIGINAL letters agree. This finite check works in any additive target,
including residue quotients; no homomorphism from Q to a finite ring is
incorrectly assumed. No source family or unit/nonunit case is selected. -/
theorem observe_original_charge (C : ReturnCharge.Certificate p.sigma)
    (project : ℚ →+ G) (observe : (Fin p.rel.length → ℚ) →+ G)
    (letters : ∀ a, observe (rationalizeZVector p.rel.length (p.weight a)) = project (C.eta a))
    (D : StrandLattice (Fin p.N)) :
    observe (sourceOriginalWeight p D) = project (C.evaluate D) := by
  let F := observe.comp (sourceOriginalWeightHom p)
  let J := project.comp C.evaluate
  have basis (a : Fin p.N) : F (basisVector a) = J (basisVector a) := by
    change observe (sourceOriginalWeight p (basisVector a)) = project (C.evaluate (basisVector a))
    rw [C.evaluate_basis]
    have weight : sourceOriginalWeight p (basisVector a) =
        rationalizeZVector p.rel.length (p.weight a) := by
      simpa [basisVector] using sourceOriginalWeight_sum p (basisVector a)
    rw [weight,letters]
  have expand : D = ∑ a, D a • basisVector a := by
    ext a
    simp [basisVector,Finset.sum_apply,Pi.smul_apply]
  change F D = J D
  rw [expand,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_zsmul,map_zsmul,basis]

theorem SeedWitness.observed_return_charge_zero (s : SeedWitness p)
    (C : ReturnCharge.Certificate p.sigma) (project : ℚ →+ G)
    (observe : (Fin p.rel.length → ℚ) →+ G)
    (letters : ∀ a, observe (rationalizeZVector p.rel.length (p.weight a)) = project (C.eta a)) :
    observe s.state.displacement-project (C.height s.state.minus)+project (C.height s.state.plus) = 0 := by
  rw [← s.originalDefect_weight,observe_original_charge C project observe letters]
  have h := congrArg project (s.return_charge_zero C)
  simpa only [map_sub,map_add,map_zero] using h

/-- The GLOBAL same-label return has zero observed charge. The LOCAL
overlap displacement obeys the separate label-corrected formula above. -/
theorem SeedWitness.observed_globalReturn_zero (s : SeedWitness p)
    (C : ReturnCharge.Certificate p.sigma) (project : ℚ →+ G)
    (observe : (Fin p.rel.length → ℚ) →+ G)
    (letters : ∀ a, observe (rationalizeZVector p.rel.length (p.weight a)) = project (C.eta a)) :
    observe s.globalReturn = 0 := by
  have weight : sourceOriginalWeight p s.returnVector = s.globalReturn := by
    change sourceOriginalWeightHom p (wordVector s.returnLeft.pre-wordVector s.returnRight.pre) = _
    rw [map_sub]
    change sourceOriginalWeight p (wordVector s.returnLeft.pre)-
      sourceOriginalWeight p (wordVector s.returnRight.pre) = _
    rw [sourceOriginalWeight_word,sourceOriginalWeight_word]
    rfl
  rw [← weight,observe_original_charge C project observe letters,s.returnVector_charge_zero C,map_zero]

/-- Nonzero descended charge excludes EVERY possible original integer lift
and every source depth, not merely one payload chosen by a graph producer. -/
theorem nonzero_observed_return_charge_excludes_state
    (C : ReturnCharge.Certificate p.sigma) (project : ℚ →+ G)
    (observe : (Fin p.rel.length → ℚ) →+ G)
    (letters : ∀ a, observe (rationalizeZVector p.rel.length (p.weight a)) = project (C.eta a))
    (s : State p)
    (nonzero : observe s.displacement-project (C.height s.minus)+project (C.height s.plus) ≠ 0) :
    ¬ ∃ w : SeedWitness p, w.state = s := by
  rintro ⟨w,same⟩
  apply nonzero
  rw [← same]
  exact w.observed_return_charge_zero C project observe letters

end Observations

end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
