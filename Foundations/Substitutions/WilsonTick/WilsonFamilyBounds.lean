import Foundations.Substitutions.WilsonTick.RavelWilsonMomentLimit

/-!
# Lattice bounds for every Wilson family

Every `YangMills.WilsonFamily` (in particular OAI's construction) samples the public
`wilsonLaw` with a probability Haar measure. So our lattice-scale results apply to it verbatim:

* `WilsonFamily.law_isProbability`;
* `WilsonFamily.energy_le`: expected Wilson energy `O(log β / β)` per plaquette;
* `WilsonFamily.plaqEnergy_le`: every single plaquette is within the budget.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory

noncomputable section

variable {g : GaugeGroup} (C : WilsonFamily g)

theorem WilsonFamily.law_isProbability (N p : ℕ) :
    IsProbabilityMeasure (wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) := by
  have := C.probability
  infer_instance

theorem WilsonFamily.energy_le (N p : ℕ) (hβ : 1 ≤ C.beta N p) :
    ∫ U, wilsonEnergy U ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar ≤
      2 / C.beta N p * (2 * ((g.n : ℝ) + 1) ^ 2 *
          Fintype.card (Site (C.period p * C.denominator N) × Axis) *
          Real.log (2 * ⌈C.beta N p⌉₊ + 1) +
        8 * ((g.n : ℝ) + 1) ^ 4 * Fintype.card (Site (C.period p * C.denominator N) × Directions)) := by
  have := C.probability
  have := C.invariantHaar
  exact wilson_energy_le _ hβ C.haar

theorem WilsonFamily.plaqEnergy_le (N p : ℕ) (hβ : 1 ≤ C.beta N p)
    (x : Site (C.period p * C.denominator N)) (d : Directions) :
    ∫ U, plaqEnergy x d U ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar ≤
      plaqBudget ((g.n : ℝ) + 1) (C.beta N p) := by
  have := C.probability
  have := C.invariantHaar
  exact plaqEnergy_within_budget x d hβ C.haar

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.WilsonFamily.plaqEnergy_le
