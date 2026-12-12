import Foundations.Substitutions.Geometry.SpectralProfile

namespace Foundations.Substitutions.Geometry

/-- Per-row exact output capability. The executable producer is separate from
its proof-side specification. Coverage is about this producer, not merely the
classical existence of some unrelated artifact. -/
structure ExactSpectrumProducer (Artifact : Type*) (realizes : Artifact → Prop) where
  execute : ℕ → Option Artifact
  sound : ∀ budget artifact, execute budget = some artifact → realizes artifact
  coverage : ∃ budget artifact, execute budget = some artifact

/-- A settings limit retains the proved spectral fact and the exact producer's
coverage certificate, and records an actual unsuccessful budgeted execution. -/
inductive CertifiedSpectrumExecution
    {Time H : Type*} [Group Time] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (rel : List ℤ) (profile : SpectralProfile Time H)
    (Artifact : Type*) (realizes : Artifact → Prop) where
  | produced (artifact : Artifact) (correct : realizes artifact)
      (pureDiscrete : PureDiscreteSpectra profile)
  | settingsLimit (pureDiscrete : PureDiscreteSpectra profile)
      (producer : ExactSpectrumProducer Artifact realizes)
      (budget : ℕ) (limited : producer.execute budget = none)

/-- Both outcomes retain the mathematical spectral conclusion. -/
theorem CertifiedSpectrumExecution.pureDiscrete
    {Time H : Type*} [Group Time] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {rel : List ℤ} {profile : SpectralProfile Time H}
    {Artifact : Type*} {realizes : Artifact → Prop}
    (result : CertifiedSpectrumExecution rel profile Artifact realizes) :
    PureDiscreteSpectra profile := by
  cases result with
  | produced _ _ h => exact h
  | settingsLimit h _ _ _ => exact h

def CertifiedSpectrumExecution.describe
    {Time H : Type*} [Group Time] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {rel : List ℤ} {profile : SpectralProfile Time H}
    {Artifact : Type*} {realizes : Artifact → Prop}
    (result : CertifiedSpectrumExecution rel profile Artifact realizes) : String :=
  "rel=" ++ reprStr rel ++ ": " ++ match result with
  | .produced _ _ _ => "pure discrete spectrum; exact spectral artifact produced"
  | .settingsLimit _ _ budget _ =>
      "pure discrete spectrum; exact spectral artifact too expensive under settings (budget=" ++ reprStr budget ++ ")"

end Foundations.Substitutions.Geometry
