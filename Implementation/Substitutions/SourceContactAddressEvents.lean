import Implementation.Substitutions.SourceHaarContactSystem
import Implementation.Substitutions.SourceQuotientPruning
import Foundations.Substitutions.Geometry.ContactEventInformation

/-! Uniform Haar-conditioned incoming address events for the actual source.
Positivity and stochastic row normalization are derived, not assumed. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory Foundations.WordSubstitution
open scoped ENNReal

abbrev SourceContactFormula (p : SourceData) := ContactEventFormula (PQ p) (Fin p.N)

noncomputable def sourceAddressProbability (p : SourceData) (μ : Measure (PT p)) (i : pE p) : ℝ≥0∞ :=
  (sourceTiling p).addressProbability μ i

theorem sourceAddressProbability_sum (p : SourceData) (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (b : Fin p.N) :
    (∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b), sourceAddressProbability p μ i) = 1 :=
  (sourceTiling p).addressProbability_sum μ b (SourcePairReturn.source_tile_haar_positive p μ primitive b)

noncomputable def sourceContactEventProbability (p : SourceData) (μ : Measure (PT p))
    (b : Fin p.N) (P : SourceContactFormula p) : ℝ≥0∞ :=
  (sourceTiling p).formulaProbability μ b P

noncomputable def sourceContactEventStep (p : SourceData) (i : pE p)
    (P : SourceContactFormula p) : SourceContactFormula p :=
  (sourceTiling p).formulaStep i P

/-- One and the same ORIGINAL plus occurrence acts on all minus candidates
and every Boolean atom. This includes intersection and exclusion events needed
to count distinct candidate tiles. No approximation to a fractal is used. -/
theorem sourceContactEventProbability_refinement (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (b : Fin p.N) (P : SourceContactFormula p) :
    sourceContactEventProbability p μ b P =
      ∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
        sourceAddressProbability p μ i * sourceContactEventProbability p μ
          (pparent p i) (sourceContactEventStep p i P) :=
  (sourceTiling p).formulaProbability_refinement μ
    (SourcePairReturn.source_tile_haar_positive p μ primitive) b P

/-- Exact conditional-variance drift on the source's full Haar carrier.
Strictness is controlled by actual child event probabilities, not assumed
as a universal consequence of original irreducibility. -/
theorem sourceContactUncertainty_drift (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (b : Fin p.N) (P : SourceContactFormula p) :
    Foundations.Substitutions.Dynamics.ConditionalInformation.uncertainty
        (sourceContactEventProbability p μ b P).toReal -
      (∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
        (sourceAddressProbability p μ i).toReal *
          Foundations.Substitutions.Dynamics.ConditionalInformation.uncertainty
            (sourceContactEventProbability p μ (pparent p i) (sourceContactEventStep p i P)).toReal) =
      ∑ i ∈ Finset.univ.filter (fun i : pE p => pletter p i = b),
        (sourceAddressProbability p μ i).toReal *
          ((sourceContactEventProbability p μ (pparent p i) (sourceContactEventStep p i P)).toReal -
            (sourceContactEventProbability p μ b P).toReal)^2 :=
  (sourceTiling p).contact_uncertainty_drift μ
    (SourcePairReturn.source_tile_haar_positive p μ primitive) b P

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
