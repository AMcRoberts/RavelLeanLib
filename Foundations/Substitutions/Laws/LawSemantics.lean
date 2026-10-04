import Foundations.PrimeIdealLattices
import Foundations.Spectral.CompanionHNF
import Foundations.RootIsolation
import Foundations.Substitutions.Laws.Law

/-! Law observations, propagated outcomes, and final acceptance live in the
semantic layer. The lattice and carrier layers supply their own arithmetic
results without imposing a law or accepting a spectral conclusion. -/

namespace Foundations.FiniteAdelicCarrier.Executable
namespace DisplayedHNFLattice
/-- The full-rank boundary retains the actual HNF result and records the
user-supplied law independently of the rank check. -/
structure LawAssessment (law : Prop) where
  lattice : DisplayedHNFLattice
  lawSatisfied : Bool
  law_correct : lawSatisfied = true ↔ law

/-- Evaluate a supplied executable law without imposing a coefficient sign,
unit condition, or full-rank premise on the HNF input. -/
def underLaw (L : DisplayedHNFLattice) (law : Prop) [Decidable law] :
    LawAssessment law where
  lattice := L
  lawSatisfied := decide law
  law_correct := by simp

namespace LawAssessment

/-- A downstream conclusion states whether it accepts a rejected-law result.
A satisfied law never licenses a failed full-rank check. -/
def Accepted {law : Prop} (R : LawAssessment law)
    (acceptLawViolation : Bool) : Prop :=
  R.lattice.shapeValid = true ∨
    (R.lawSatisfied = false ∧ acceptLawViolation = true)

instance {law : Prop} (R : LawAssessment law) (acceptLawViolation : Bool) :
    Decidable (R.Accepted acceptLawViolation) :=
  inferInstanceAs (Decidable
    (R.lattice.shapeValid = true ∨
      (R.lawSatisfied = false ∧ acceptLawViolation = true)))

/-- Only accepted outcomes may cross this boundary into a conclusion. -/
def AcceptedOutput {law : Prop} (R : LawAssessment law)
    (acceptLawViolation : Bool) : Type :=
  {output : LawAssessment law //
    output = R ∧ output.Accepted acceptLawViolation}

/-- Failed obligations retain the same lattice and law result. A conclusion
that requires an accepted output cannot silently consume the error branch. -/
def checked {law : Prop} (R : LawAssessment law) (acceptLawViolation : Bool) :
    Except (LawAssessment law) (R.AcceptedOutput acceptLawViolation) :=
  if h : R.Accepted acceptLawViolation then .ok ⟨R, rfl, h⟩ else .error R

theorem not_accepted_of_lawful_zeroPivot {law : Prop}
    (R : LawAssessment law) (hlaw : law)
    (j : Fin R.lattice.rank) (hj : R.lattice.diag j = 0)
    (acceptLawViolation : Bool) : ¬ R.Accepted acceptLawViolation := by
  have hrank := R.lattice.shapeValid_eq_false_of_zero_diagonal j hj
  have hlawB := R.law_correct.mpr hlaw
  simp [Accepted, hrank, hlawB]

theorem no_acceptedOutput_of_lawful_zeroPivot {law : Prop}
    (R : LawAssessment law) (hlaw : law)
    (j : Fin R.lattice.rank) (hj : R.lattice.diag j = 0)
    (acceptLawViolation : Bool) :
    IsEmpty (R.AcceptedOutput acceptLawViolation) := by
  refine ⟨?_⟩
  rintro ⟨output, heq, haccepted⟩
  subst output
  exact R.not_accepted_of_lawful_zeroPivot hlaw j hj acceptLawViolation haccepted

theorem not_accepted_of_zeroPivot_when_violation_rejected {law : Prop}
    (R : LawAssessment law) (j : Fin R.lattice.rank)
    (hj : R.lattice.diag j = 0) : ¬ R.Accepted false := by
  have hrank := R.lattice.shapeValid_eq_false_of_zero_diagonal j hj
  simp [Accepted, hrank]

theorem accepted_of_law_violation {law : Prop}
    (R : LawAssessment law) (hlaw : ¬ law) : R.Accepted true := by
  right
  refine ⟨?_, rfl⟩
  apply Bool.eq_false_of_not_eq_true
  intro h
  exact hlaw (R.law_correct.mp h)

theorem accepted_of_fullRank {law : Prop} (R : LawAssessment law)
    (hfull : R.lattice.shapeValid = true) (acceptLawViolation : Bool) :
    R.Accepted acceptLawViolation :=
  Or.inl hfull

end LawAssessment
end DisplayedHNFLattice

namespace PrimeIdealPowerQuotientModel
/-- Apply the supplied law at the first full-rank boundary, preserving the
model's HNF value for either successful or unavailable outcomes. -/
def rankUnderLaw (M : PrimeIdealPowerQuotientModel) (law : Prop) [Decidable law] :
    DisplayedHNFLattice.LawAssessment law :=
  M.idealPower.underLaw law

/-- This consumer returns an accepted HNF result or the complete rejected
result; downstream conclusions choose whether law rejection is permitted. -/
def checkedRankUnderLaw (M : PrimeIdealPowerQuotientModel)
    (law : Prop) [Decidable law] (acceptLawViolation : Bool) :
    Except (DisplayedHNFLattice.LawAssessment law)
      ((M.rankUnderLaw law).AcceptedOutput acceptLawViolation) :=
  (M.rankUnderLaw law).checked acceptLawViolation
@[simp] theorem rankUnderLaw_lattice (M : PrimeIdealPowerQuotientModel)
    (law : Prop) [Decidable law] : (M.rankUnderLaw law).lattice = M.idealPower := rfl
end PrimeIdealPowerQuotientModel

namespace DisplayedPrimeIdealAffineCompletionTower
/-- Propagate the exact HNF/law result at the requested completion precision. -/
def rankUnderLawAt (T : DisplayedPrimeIdealAffineCompletionTower)
    (law : Prop) [Decidable law] (n : ℕ) :
    DisplayedHNFLattice.LawAssessment law :=
  (T.tower.models n).rankUnderLaw law
end DisplayedPrimeIdealAffineCompletionTower

namespace DisplayedFiniteAdelicCompletionFamily
/-- The family preserves the selected place and precision of the original
full-rank consumer; no replacement lattice is constructed here. -/
def rankUnderLawAt (F : DisplayedFiniteAdelicCompletionFamily)
    (law : Prop) [Decidable law] (i : Fin F.places.length) (n : ℕ) :
    DisplayedHNFLattice.LawAssessment law :=
  ((F.places.get i).tower.models n).rankUnderLaw law

@[simp] theorem rankUnderLawAt_lattice (F : DisplayedFiniteAdelicCompletionFamily)
    (law : Prop) [Decidable law] (i : Fin F.places.length) (n : ℕ) :
    (F.rankUnderLawAt law i n).lattice =
      ((F.places.get i).tower.models n).idealPower := rfl
end DisplayedFiniteAdelicCompletionFamily

open DisplayedHNFLattice

def FiniteQuotientObstruction.message {L : DisplayedHNFLattice} :
    FiniteQuotientObstruction L → String
  | .infiniteQuotient _ _ =>
      "Quotient is infinite. Finite-quotient construction unavailable; pure discrete spectrum undetermined."
  | .finiteCheckRejected _ =>
      "Finite presentation rejected; quotient infinitude and pure discrete spectrum undetermined."

/-- Outcomes are independent of law satisfaction. A proved impossibility is
about this goal; a blocked construction does not establish spectral failure. -/
structure ConstructionObstruction where
  goal : Prop
  refuted : ¬ goal
  reason : String

inductive LawOutcome {law : Prop} (R : LawAssessment law)
    (Conclusion : Type*) where
  | success (artifact : Conclusion)
  | impossible (reason : String) (noArtifact : ¬ Nonempty Conclusion)
  | unavailable (obstruction : FiniteQuotientObstruction R.lattice)
  | notEstablished (cause : Option ConstructionObstruction)

namespace DisplayedHNFLattice.LawAssessment

/-- Consume the earlier law decision and rank check, without repeating the
law check, scanning another witness, or constructing a replacement lattice. -/
def conclude {law : Prop} (R : LawAssessment law) {Conclusion : Type*}
    (build : R.lattice.shapeValid = true → Conclusion)
    (explain : R.lattice.shapeValid = false → FiniteQuotientObstruction R.lattice) :
    LawOutcome R Conclusion :=
  if hfull : R.lattice.shapeValid = true then .success (build hfull)
  else .unavailable (explain (Bool.eq_false_of_not_eq_true hfull))

end DisplayedHNFLattice.LawAssessment

namespace LawOutcome

/-- Every outcome exposes the original result, including its complete basis,
missing pivots, and independent law status. -/
def rankResult {law : Prop} {R : LawAssessment law} {Conclusion : Type*}
    (_output : LawOutcome R Conclusion) : LawAssessment law := R

/-- The claimed goal under a law, distinguished from the law predicate itself. -/
def Guarantee {law : Prop} (R : LawAssessment law) : Prop :=
  law → R.lattice.shapeValid = true

/-- A final block may catch lawful unavailability as a proved failure of the
law's guarantee. This does not claim that the law predicate is false. -/
theorem guarantee_fails_of_unavailable {law : Prop} {R : LawAssessment law}
    {Conclusion : Type*} (output : LawOutcome R Conclusion)
    (hlaw : law) (obstruction : FiniteQuotientObstruction R.lattice)
    (_caught : output = .unavailable obstruction) : ¬ Guarantee R := by
  intro h
  have hsuccess := h hlaw
  rw [obstruction.rankFailed] at hsuccess
  contradiction

/-- Availability and law satisfaction are independent observations. -/
def Succeeded {law : Prop} {R : LawAssessment law} {Conclusion : Type*} :
    LawOutcome R Conclusion → Prop
  | .success _ => True
  | .impossible _ _ => False
  | .unavailable _ => False
  | .notEstablished _ => False

instance {law : Prop} {R : LawAssessment law} {Conclusion : Type*}
    (output : LawOutcome R Conclusion) : Decidable output.Succeeded := by
  cases output <;> dsimp [Succeeded] <;> infer_instance

/-- Law rejection remains reportable, but a satisfied law requires an actual
success artifact. Unavailability and uncertainty cannot discharge that claim. -/
def Accepted {law : Prop} {R : LawAssessment law} {Conclusion : Type*}
    (output : LawOutcome R Conclusion) : Prop := law → output.Succeeded

instance {law : Prop} [Decidable law] {R : LawAssessment law} {Conclusion : Type*}
    (output : LawOutcome R Conclusion) : Decidable output.Accepted :=
  inferInstanceAs (Decidable (law → output.Succeeded))

def AcceptedOutput {law : Prop} {R : LawAssessment law} {Conclusion : Type*}
    (output : LawOutcome R Conclusion) : Type _ :=
  {accepted : LawOutcome R Conclusion // accepted = output ∧ accepted.Accepted}

def finalize {law : Prop} [Decidable law] {R : LawAssessment law} {Conclusion : Type*}
    (output : LawOutcome R Conclusion) :
    Except (LawOutcome R Conclusion) output.AcceptedOutput :=
  if h : output.Accepted then .ok ⟨output, rfl, h⟩ else .error output

theorem no_accepted_undetermined_under_law {law : Prop} {R : LawAssessment law}
    {Conclusion : Type*} (hlaw : law) (cause : Option ConstructionObstruction) :
    ¬ (.notEstablished cause : LawOutcome R Conclusion).Accepted := by
  intro h
  exact h hlaw

theorem no_accepted_unavailable_under_law {law : Prop} {R : LawAssessment law}
    {Conclusion : Type*} (hlaw : law) (obstruction : FiniteQuotientObstruction R.lattice) :
    ¬ (.unavailable obstruction : LawOutcome R Conclusion).Accepted := by
  intro h
  exact h hlaw

theorem succeeded_of_accepted_under_law {law : Prop} {R : LawAssessment law}
    {Conclusion : Type*} (output : LawOutcome R Conclusion)
    (accepted : output.AcceptedOutput) (hlaw : law) : output.Succeeded := by
  have h := accepted.property.2 hlaw
  simpa only [accepted.property.1] using h

theorem law_not_necessary_of_success_outside {law : Prop} {R : LawAssessment law}
    {Conclusion : Type*} (artifact : Conclusion) (hlaw : ¬ law) :
    ¬ (Succeeded (.success artifact : LawOutcome R Conclusion) → law) := by
  intro h
  exact hlaw (h trivial)

/-- A counterexample caught at one input refutes a universal law-level goal. -/
theorem universal_guarantee_fails_of_unavailable
    {Input : Type*} {law : Input → Prop}
    (results : ∀ p, LawAssessment (law p)) (p : Input)
    (hlaw : law p) (hfailed : (results p).lattice.shapeValid = false) :
    ¬ (∀ q, law q → (results q).lattice.shapeValid = true) := by
  intro h
  have hsuccess := h p hlaw
  rw [hfailed] at hsuccess
  contradiction

end LawOutcome
end Foundations.FiniteAdelicCarrier.Executable

namespace Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable

/-- Total HNF-to-quotient conclusion, independent of whether the supplied
law accepts the input. The returned artifact remains tied to this HNF. -/
def companionQuotientConclusion (rel : List ℤ) (law : Prop) [Decidable law] :
    LawOutcome ((companionHNFLattice rel).underLaw law)
      (FullRankHNFArtifact (companionHNFLattice rel)) :=
  ((companionHNFLattice rel).underLaw law).conclude
    (fun hfull => ⟨companionHNFLattice rel, rfl, hfull⟩)
    (companionHNFObstruction rel)

def _root_.Foundations.FiniteAdelicCarrier.Executable.ExactPowerBasisRing.rankUnderLaw
    (R : ExactPowerBasisRing) (law : Prop) [Decidable law] :
    DisplayedHNFLattice.LawAssessment law :=
  R.relationHNF.underLaw law

def _root_.Foundations.FiniteAdelicCarrier.Executable.ExactPowerBasisRing.quotientConclusion
    (R : ExactPowerBasisRing) (law : Prop) [Decidable law] :
    LawOutcome (R.rankUnderLaw law) (FullRankHNFArtifact R.relationHNF) :=
  companionQuotientConclusion ((znormalize R.rank R.relation).map Neg.neg) law
end Foundations.Spectral

namespace Foundations.FiniteAdelicCarrier.Executable

def betaInversionConclusion (R : ExactPowerBasisRing) (law : Prop) [Decidable law] :
    LawOutcome (R.rankUnderLaw law) (BetaInverseArtifact R) :=
  match constructBetaInverse R with
  | .ok artifact => .success artifact
  | .error obstruction => .impossible
      "Beta inversion unavailable: the constant coefficient is zero; the zeroth-coordinate unit vector has no beta preimage. Pure discrete spectrum is undetermined by this obstruction."
      obstruction.noArtifact

end Foundations.FiniteAdelicCarrier.Executable
