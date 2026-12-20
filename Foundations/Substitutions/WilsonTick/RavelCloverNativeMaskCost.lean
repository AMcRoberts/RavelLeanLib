import Foundations.Substitutions.WilsonTick.RavelCloverNativeMaskSpread

/-! # A volume-independent exponential budget for every plaquette subset -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Masks
variable {l : ℕ+} {h : ℕ} {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]

variable [haar.IsHaarMeasure]

omit [haar.IsHaarMeasure] in
theorem full_score {D : ℝ} (hb : 0 ≤ β)
    (bound : (∫ U, Real.exp (β / 2 * wilsonEnergy U) ∂wilsonLaw g l β haar) ≤
      Real.exp (D*(l.val:ℝ)^4)) (d : Directions) :
    score haar β D d (fun _ : Site l => true) ≤ 1 := by
  let μ := wilsonLaw g l β haar
  have h : Continuous fun U : Configuration g l => Real.exp (β/2 * wilsonEnergy U) :=
    Real.continuous_exp.comp (wilsonEnergy_continuous.const_mul _)
  have card : Fintype.card (Site l) = l.val^4 := by
    simp [Site,ZMod.card,show Fintype.card Axis = 4 by decide]
  refine le_trans (b := ∫ U, Real.exp (β / 2 * wilsonEnergy U) / Real.exp (D*(l.val:ℝ)^4) ∂μ) ?_ ?_
  · apply integral_mono ((weight_cont _ _ _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      ((h.div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro U
    dsimp only
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    simp only [term,if_true,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card,
      nsmul_eq_mul,Nat.cast_pow,← Finset.mul_sum]
    rw [mul_comm ((l.val:ℝ)^4) D]
    refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    rw [wilsonEnergy_eq_sum,Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun x _ => Finset.single_le_sum
      (f := fun j => plaqEnergy x j U) (fun j _ => plaqEnergy_nonneg x j U) (Finset.mem_univ d)
  · rw [integral_div]
    exact (div_le_one (Real.exp_pos _)).mpr bound

theorem arbitrary_sites :
    ∃ D > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val:ℝ) → ∀ d : Directions, ∀ S : Finset (Site l),
        (∫ U, Real.exp (β/2 * ∑ x ∈ S, plaqEnergy x d U) ∂wilsonLaw g l β haar) ≤
          Real.exp (D * S.card) := by
  classical
  obtain ⟨D,dp,cost⟩ := wilson_action_exponential_moment haar
  refine ⟨D,dp,fun l h hl hh β hb fit d S => ?_⟩
  have bp : 0 ≤ β := by linarith
  let M : Mask l := fun x => decide (x ∈ S)
  have b := mask_maximum haar hl hh bp (full_score haar bp (cost l β hb fit)) d M
  have e (U : Configuration g l) : weight β D d M U =
      Real.exp (β/2 * ∑ x ∈ S, plaqEnergy x d U) / Real.exp (D*S.card) := by
    rw [weight,← Real.exp_sub]
    apply congrArg Real.exp
    simp only [term,M,decide_eq_true_eq,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    ring
  unfold score at b
  simp_rw [e,integral_div] at b
  exact (div_le_one (Real.exp_pos _)).mp b

end Masks

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Masks.arbitrary_sites
