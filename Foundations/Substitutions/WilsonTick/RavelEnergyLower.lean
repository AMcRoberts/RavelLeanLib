import Foundations.Substitutions.WilsonTick.RavelWilsonDecoupling

/-!
# The energy lower bound (equipartition side), step 1

`wilson_energy_le_log_ratio` is Jensen for `exp` and holds for every pair of couplings. With
`β' > β` it is a LOWER bound on the energy:
`(β' - β) · E_β[S] ≥ log Z(β) - log Z(β')`.
Combined with an upper bound on `Z(β')` (Haar small-ball volume in axial gauge, step 2) this gives
`E_β[S] ≥ c · D / β`, the equipartition lower bound that fixes the free amplitude at each block.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter

noncomputable section

variable {g : GaugeGroup}

/-- Jensen at any pair of couplings. -/
theorem wilson_energy_jensen (l : ℕ+) (β β' : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    (β - β') * ∫ U, wilsonEnergy U ∂wilsonLaw g l β haar ≤
      Real.log (wilsonPartition l β' haar) - Real.log (wilsonPartition l β haar) := by
  set μ := wilsonLaw g l β haar
  have hS : Continuous (wilsonEnergy : Configuration g l → ℝ) := wilsonEnergy_continuous
  have hX : Continuous fun U : Configuration g l => (β - β') * wilsonEnergy U :=
    continuous_const.mul hS
  have hEX : Continuous fun U : Configuration g l => Real.exp ((β - β') * wilsonEnergy U) :=
    Real.continuous_exp.comp hX
  have iX : Integrable (fun U => (β - β') * wilsonEnergy U) μ :=
    hX.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iEX : Integrable (fun U => Real.exp ((β - β') * wilsonEnergy U)) μ :=
    hEX.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hratio : ∫ U, Real.exp ((β - β') * wilsonEnergy U) ∂μ =
      wilsonPartition l β' haar / wilsonPartition l β haar := by
    rw [integral_wilsonLaw]
    have : ∀ U : Configuration g l,
        Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar *
          Real.exp ((β - β') * wilsonEnergy U) =
        Real.exp (-β' * wilsonEnergy U) / wilsonPartition l β haar := by
      intro U
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2; ring
    simp_rw [this]
    rw [integral_div]
    rfl
  have jensen : Real.exp (∫ U, (β - β') * wilsonEnergy U ∂μ) ≤
      ∫ U, Real.exp ((β - β') * wilsonEnergy U) ∂μ :=
    (convexOn_exp.subset (Set.subset_univ _) convex_univ).map_integral_le
      Real.continuous_exp.continuousOn isClosed_univ (Eventually.of_forall fun _ => trivial)
      iX iEX
  rw [hratio, integral_const_mul] at jensen
  have hZ := wilsonPartition_pos l β haar
  have hZ' := wilsonPartition_pos l β' haar
  have := Real.log_le_log (Real.exp_pos _) jensen
  rw [Real.log_exp, Real.log_div hZ'.ne' hZ.ne'] at this
  exact this

/-- **Energy lower bound from the partition function.** For `β < β'`,
`E_β[S] ≥ (log Z(β) - log Z(β')) / (β' - β)`. -/
theorem wilson_energy_ge_log_ratio (l : ℕ+) {β β' : ℝ} (h : β < β') (haar : Measure g.image)
    [IsProbabilityMeasure haar] :
    (Real.log (wilsonPartition l β haar) - Real.log (wilsonPartition l β' haar)) / (β' - β) ≤
      ∫ U, wilsonEnergy U ∂wilsonLaw g l β haar := by
  have hj := wilson_energy_jensen l β β' haar
  rw [div_le_iff₀ (by linarith)]
  linarith

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.wilson_energy_ge_log_ratio
