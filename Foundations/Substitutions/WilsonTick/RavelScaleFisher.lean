import Foundations.Substitutions.WilsonTick.RavelFramedScore

/-! # A common oriented response at arbitrary dyadic depth -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

namespace FramedPlacements
variable (P : FramedPlacements g L m M)

theorem collective (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (v : g.image) :
    (∫ U, (∑ i, P.score β v i U)^2 ∂wilsonLaw g (dyadicLen L M) β haar) ≤
      (2:ℝ)^(M-m) * (Real.exp (24*β*(gaugeCore g).price v)-1) := by
  classical
  let μ := wilsonLaw g (dyadicLen L M) β haar
  let S := P.score β v
  have c (i) : Continuous (S i) := P.score_cont β v i
  have hi (i j) : Integrable (fun U => S i U * S j U) μ :=
    wilsonRealInt ((c i).mul (c j))
  have row (i) : (∫ U, ∑ j, S i U * S j U ∂μ) ≤ Real.exp (24*β*(gaugeCore g).price v)-1 := by
    rw [integral_finsetSum _ fun j _ => hi i j,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simpa only [sq] using P.score_square haar hl hb v i
    · intro j _ hj
      exact P.score_pair haar β v i j hj.symm
  change (∫ U, (∑ i, S i U)^2 ∂μ) ≤ _
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact (Finset.sum_le_sum fun i _ => row i).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,P.count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat])

/-- F can depend on all fine links other than the chosen placements.
The correction multiplies the coarse link on the left by v in every term. -/
theorem joint_response (β : ℝ) (v : g.image)
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F)
    (fix : ∀ i u U, F (editLink (axisLink (P.x i)) u U) = F U)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    (∫ U, (∑ i, P.score β v i U) * (F U * H (D U)) ∂μ) =
      (2:ℝ)^(M-m) * ((∫ U, F U * H (editLink (0,0) v (D U)) ∂μ) -
        ∫ U, F U * H (D U) ∂μ) := by
  intro μ D
  let f := fun U => F U * H (D U)
  have c : Continuous f := cf.mul (ch.comp (dyadicDown_continuous _ _ _))
  have h (i) : (∫ U, P.score β v i U * f U ∂μ) =
      (∫ U, F U * H (editLink (0,0) v (D U)) ∂μ) - ∫ U, f U ∂μ := by
    refine (varying_score_response haar β (P.oriented_cont v i) (P.oriented_fixed v i) c).trans ?_
    congr 1
    apply integral_congr_ae
    filter_upwards with U
    have inv : (P.oriented v i U)⁻¹ = (P.frame i U)⁻¹ * v * P.frame i U := by
      unfold oriented
      group
    unfold f
    rw [fix,inv]
    exact congrArg (fun x => F U * H x) (P.edit i v U)
  have hi (i) : Integrable (fun U => P.score β v i U * f U) μ :=
    wilsonRealInt ((P.score_cont β v i).mul c)
  change (∫ U, (∑ i, P.score β v i U) * f U ∂μ) = _
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,P.count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem orientation_gain (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (v : g.image)
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F)
    (fix : ∀ i u U, F (editLink (axisLink (P.x i)) u U) = F U)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    (2:ℝ)^(M-m) * ((∫ U, F U * H (editLink (0,0) v (D U)) ∂μ) -
        ∫ U, F U * H (D U) ∂μ)^2 ≤
      (Real.exp (24*β*(gaugeCore g).price v)-1) * ∫ U, (F U * H (D U))^2 ∂μ := by
  intro μ D
  have c : Continuous (fun U => F U * H (D U)) :=
    cf.mul (ch.comp (dyadicDown_continuous _ _ _))
  have h := real_pair_cs μ (continuous_finsetSum Finset.univ (fun i _ => P.score_cont β v i)) c
  have a := h.trans (mul_le_mul_of_nonneg_right (P.collective haar hl hb v)
    (integral_nonneg fun _ => sq_nonneg _))
  rw [P.joint_response haar β v cf fix ch,mul_pow,sq ((2:ℝ)^(M-m)),mul_assoc,mul_assoc] at a
  exact le_of_mul_le_mul_left a (by positivity)

end FramedPlacements
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.FramedPlacements.orientation_gain
