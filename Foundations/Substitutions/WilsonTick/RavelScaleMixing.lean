import Foundations.Substitutions.WilsonTick.RavelScaleFisher

/-! # Coarse-link invariance of the limiting ordered products -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M : ℕ} {s : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem block_response (len : ∀ j, 1 < (dyadicLen L j).val) (fit : m ≤ M) (hs : 0 < s)
    (v : g.image) {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) :
    let μ := wilsonLaw g (dyadicLen L M) (levelCoupling s M) haar
    let D := dyadicDown (g := g) L m M
    (2:ℝ)^(M-m) * ((∫ U, H (editLink (0,0) v (D U)) ∂μ) -
        ∫ U, H (D U) ∂μ)^2 ≤
      (Real.exp (24*levelCoupling s M*(gaugeCore g).price v)-1) * ∫ U, H (D U)^2 ∂μ := by
  obtain ⟨P⟩ := framed_placements g L m len M fit
  simpa only [one_mul] using P.orientation_gain haar (len M) (levelCoupling_pos hs M) v
    (F := fun _ => 1) continuous_const (fun _ _ _ => rfl) ch

theorem exponential_payment {z : ℝ} (small : 48*s*z ≤ 1) (M : ℕ) :
    Real.exp (24*levelCoupling s M*z) ≤ Real.sqrt ((2:ℝ)^M) := by
  rw [Real.le_sqrt (Real.exp_pos _).le (by positivity),← Real.exp_nat_mul]
  have t : Real.exp ((M:ℝ)*Real.log 2) = (2:ℝ)^M := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [← t,Real.exp_le_exp,levelCoupling_eq]
  push_cast
  linarith [mul_le_mul_of_nonneg_right small
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Real.log_pos (by norm_num : (1:ℝ)<2)).le)]

theorem block_response_decay (len : ∀ j, 1 < (dyadicLen L j).val) (fit : m ≤ M) (hs : 0 < s)
    (v : g.image) (small : 48*s*(gaugeCore g).price v ≤ 1)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) {B : ℝ}
    (bound : ∀ V, |H V| ≤ B) :
    let μ := wilsonLaw g (dyadicLen L M) (levelCoupling s M) haar
    let D := dyadicDown (g := g) L m M
    ((∫ U, H (editLink (0,0) v (D U)) ∂μ) - ∫ U, H (D U) ∂μ)^2 ≤
      ((2:ℝ)^m * B^2) / Real.sqrt ((2:ℝ)^M) := by
  intro μ D
  have top : (∫ U, H (D U)^2 ∂μ) ≤ B^2 := by
    have c : Continuous (fun U => H (D U)) := ch.comp (dyadicDown_continuous _ _ _)
    have a := integral_mono (μ := μ) (wilsonRealInt (c.pow 2)) (integrable_const (B^2))
      (fun U => show H (D U)^2 ≤ B^2 by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (bound (D U)) 2)
    simpa using a
  have h := (block_response haar len fit hs v ch).trans
    (mul_le_mul ((sub_le_self _ zero_le_one).trans (exponential_payment small M)) top
      (integral_nonneg fun _ => sq_nonneg _) (Real.sqrt_nonneg _))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(M-m))
  refine h.trans_eq ?_
  rw [← mul_div_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel fit]
  rw [eq_div_iff (by positivity),mul_right_comm,← sq,Real.sq_sqrt (by positivity)]

def BlockLimit (g : GaugeGroup) (L : ℕ+) (s : ℝ) (ν : Measure g.image) (φ : ℕ → ℕ)
    (m : ℕ) (ρ : Measure (Configuration g (dyadicLen L m))) :=
  ∀ F : Configuration g (dyadicLen L m) → ℝ, Continuous F →
    Tendsto (fun j => ∫ U, F (dyadicDown L m (φ j) U)
      ∂wilsonLaw g (dyadicLen L (φ j)) (levelCoupling s (φ j)) ν)
      atTop (𝓝 (∫ U, F U ∂ρ))

variable {φ : ℕ → ℕ} {ρ : Measure (Configuration g (dyadicLen L m))}
    (len : ∀ j, 1 < (dyadicLen L j).val) (hs : 0 < s)
    (up : Tendsto φ atTop atTop) (lim : BlockLimit g L s haar φ m ρ)

include len hs up lim in
theorem block_invariant_small (v : g.image) (small : 48*s*(gaugeCore g).price v ≤ 1)
    {F : Configuration g (dyadicLen L m) → ℝ} (cf : Continuous F) :
    (∫ U, F (editLink (0,0) v U) ∂ρ) = ∫ U, F U ∂ρ := by
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have bound (U) : |F U| ≤ B := by simpa using b U trivial
  have h := ((lim (fun U => F (editLink (0,0) v U)) (cf.comp (editLink_continuous _ _))).sub
    (lim F cf)).pow 2
  have big : Tendsto (fun i => Real.sqrt ((2:ℝ)^(φ i))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<2)).comp up)
  have z := tendsto_const_nhds.div_atTop (a := (2:ℝ)^m * B^2) big
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact le_antisymm (le_of_tendsto_of_tendsto h z ((up.eventually_ge_atTop m).mono fun i hi =>
    block_response_decay haar len hi hs v small cf bound)) (sq_nonneg _)

include len hs up lim in
theorem block_locally_constant {F : Configuration g (dyadicLen L m) → ℝ} (cf : Continuous F) :
    IsLocallyConstant (fun v : g.image => ∫ U, F (editLink (0,0) v U) ∂ρ) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro v
  have c : Continuous (fun u : g.image => 48*s*(gaugeCore g).price (v⁻¹*u)) :=
    ((gaugeCore g).continuous_price.comp (continuous_const.mul continuous_id)).const_mul _
  have a : 48*s*(gaugeCore g).price (v⁻¹*v) < 1 := by
    rw [inv_mul_cancel]
    have z : (gaugeCore g).price 1 = 0 := (gaugeCore g).price_one
    erw [z]; norm_num
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds a)] with u h
  have e := block_invariant_small haar len hs up lim (v⁻¹*u) h.le
    (show Continuous (fun U => F (editLink (0,0) v U)) from cf.comp (editLink_continuous _ _))
  simpa only [compose_edit,mul_inv_cancel_left] using e

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.block_locally_constant
