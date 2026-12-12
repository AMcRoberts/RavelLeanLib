import Foundations.Substitutions.Geometry.ExactMethodCoverage
import Foundations.Substitutions.Geometry.SpectralProfile

/-! Proof-bearing outcomes keep lack of evidence, finite covered completion,
method limitations, and refutation of the conclusion distinct. In particular,
no method limitation implies a negative spectral conclusion. -/
namespace Foundations.Substitutions
namespace ExactMethod

universe u v w
variable {Input : Type u} {Output : Input → Type v} {Budget : Type w}

inductive ConclusionOutcome (method : ExactMethod Input Output Budget)
    (input : Input) (conclusion : Prop) where
  | exact (budget : Budget) (output : Output input)
      (executed : method.execute input budget = some output)
      (correct : method.valid input output) (semantic : conclusion)
  | inconclusive (budget : Budget) (limited : method.execute input budget = none)
  | inconclusiveCovered (budget : Budget) (limited : method.execute input budget = none)
      (finiteCompletion : ∃ settings output, method.execute input settings = some output)
      (semantic : conclusion)
  | methodUnable (reason : String)
      (neverProduces : ∀ settings, method.execute input settings = none)
  | conclusionRefuted (refutation : ¬ conclusion)

/-- A covered settings limit cannot lose its finite-completion or semantic proofs. -/
def CoveredExecution.toConclusionOutcome
    {method : ExactMethod Input Output Budget} {input : Input} {conclusion : Prop}
    (result : CoveredExecution method input conclusion) :
    ConclusionOutcome method input conclusion :=
  match result with
  | .produced budget output executed correct semantic =>
      .exact budget output executed correct semantic
  | .settingsLimit budget limited finiteCompletion semantic =>
      .inconclusiveCovered budget limited finiteCompletion semantic

/-- A semantic spectral claim, bundled only to certify the meaning of its proposition. -/
structure SpectrumClaim (claim : Prop) where
  Time : Type
  H : Type
  [timeGroup : Group Time]
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  profile : Geometry.SpectralProfile Time H
  identifies : claim = Geometry.PureDiscreteSpectra profile

/-- This proof-only tag is erased: reporting never evaluates a Hilbert-space profile. -/
class IsSpectralClaim (claim : Prop) : Prop where
  witness : Nonempty (SpectrumClaim claim)

instance spectralClaim {Time H : Type} [Group Time]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (profile : Geometry.SpectralProfile Time H) :
    IsSpectralClaim (Geometry.PureDiscreteSpectra profile) :=
  ⟨⟨{ Time := Time, H := H, profile := profile, identifies := rfl }⟩⟩

/-- This renderer can call a negative result "not pure discrete" only when the
refuted proposition is the spectrum of the actual supplied profile. It cannot
consume a source-law rejection or an artifact-existence refutation as that proof. -/
def spectralOutcomeLabel {conclusion : Prop} [IsSpectralClaim conclusion]
    {method : ExactMethod Input Output Budget} {input : Input}
    (result : ConclusionOutcome method input conclusion) : String :=
  match result with
  | .exact .. => "PURE DISCRETE (PROVED); EXACT ARTIFACT PRODUCED"
  | .inconclusive .. => "INCONCLUSIVE; METHOD COVERAGE NOT ESTABLISHED FOR THIS INPUT"
  | .inconclusiveCovered .. =>
      "INCONCLUSIVE BUT COVERED; PURE DISCRETE PROVED; USE MORE COMPUTE FOR THE EXACT ARTIFACT; FINITE COMPLETION PROVED"
  | .methodUnable reason _ =>
      "METHOD LIMIT (PROVED); THIS METHOD CANNOT PRODUCE THE ARTIFACT; NO SPECTRAL CONCLUSION FROM THIS METHOD: " ++ reason
  | .conclusionRefuted _ => "NOT PURE DISCRETE (CONCLUSIVELY PROVED)"

end ExactMethod
end Foundations.Substitutions
