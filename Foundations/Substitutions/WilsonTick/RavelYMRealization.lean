import Mathlib

/-!
# Symmetry realizations (YM mirror of `FlowRealization`)

The PC realization `Realization (rowSource p) (physicalTilingFlow p)` is a measurable map from an
algebraic source into the physical system that intertwines the flows almost everywhere; the
physical measure is the pushforward, and properties of the source transfer.

The YM mirror is the same with a symmetry group in place of the flow: a measurable map
`realize : X → Y` that intertwines actions of a group `Γ` (e.g. Euclidean motions) almost
everywhere. Then:

* `SymRealization.invariant`: invariance of the source measure transfers to the pushforward.
* `SymRealization.integral`: correlations of the target are correlations of the source.

What a decoder for `JointExistence` must provide is recorded in `Decoder`: a realization into the
Wilson continuum, Euclidean-equivariant, whose pushforward is the Wilson continuum measure.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory

noncomputable section

variable {X Y Γ : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable map intertwining two actions of `Γ` almost everywhere. -/
structure SymRealization (μ : Measure X) (actX : Γ → X → X) (actY : Γ → Y → Y) where
  realize : X → Y
  measurable : Measurable realize
  actX_measurable : ∀ γ, Measurable (actX γ)
  actY_measurable : ∀ γ, Measurable (actY γ)
  equivariant : ∀ γ, (realize ∘ actX γ) =ᵐ[μ] (actY γ ∘ realize)

namespace SymRealization

variable {μ : Measure X} {actX : Γ → X → X} {actY : Γ → Y → Y} (R : SymRealization μ actX actY)

/-- The realized measure. -/
def measure : Measure Y := μ.map R.realize

/-- **Symmetry transfers through the realization.** -/
theorem invariant (hinv : ∀ γ, μ.map (actX γ) = μ) (γ : Γ) :
    R.measure.map (actY γ) = R.measure := by
  unfold measure
  rw [Measure.map_map (R.actY_measurable γ) R.measurable,
    ← Measure.map_congr (R.equivariant γ),
    ← Measure.map_map R.measurable (R.actX_measurable γ), hinv γ]

/-- **Correlations transfer**: target integrals are source integrals of the realized observable. -/
theorem integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Y → E}
    (hF : AEStronglyMeasurable F R.measure) :
    ∫ y, F y ∂(R.measure) = ∫ x, F (R.realize x) ∂μ :=
  integral_map R.measurable.aemeasurable hF

theorem measure_probability [IsProbabilityMeasure μ] : IsProbabilityMeasure R.measure :=
  Measure.isProbabilityMeasure_map R.measurable.aemeasurable

end SymRealization

/-- **The decoder obligation.** A Euclidean-symmetric source realized into a target
configuration space whose realized measure is the given target measure `ρ`. Supplying one
transfers the source symmetry to `ρ` (`Decoder.symmetric`). -/
structure Decoder (μ : Measure X) (actX : Γ → X → X) (actY : Γ → Y → Y) (ρ : Measure Y) extends
    SymRealization μ actX actY where
  source_invariant : ∀ γ, μ.map (actX γ) = μ
  realizes : toSymRealization.measure = ρ

theorem Decoder.symmetric {μ : Measure X} {actX : Γ → X → X} {actY : Γ → Y → Y} {ρ : Measure Y}
    (D : Decoder μ actX actY ρ) (γ : Γ) : ρ.map (actY γ) = ρ := by
  rw [← D.realizes]
  exact D.toSymRealization.invariant D.source_invariant γ

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.Decoder.symmetric
