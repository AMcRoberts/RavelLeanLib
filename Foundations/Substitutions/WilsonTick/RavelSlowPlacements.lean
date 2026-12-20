import Foundations.Substitutions.WilsonTick.RavelPisotScoreScale

/-! # Slow decay against a growing insertion in the fine law -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology FramedPlacements
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m : ℕ} {s : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

abbrev fineLaw (L : ℕ+) (s : ℝ) (M : ℕ) :=
  wilsonLaw g (dyadicLen L M) (levelCoupling s M) haar

structure FineRead (L : ℕ+) (s : ℝ) where
  value : ∀ M, Configuration g (dyadicLen L M) → ℝ
  cont : ∀ M, Continuous (value M)
  fixed : ∀ M (x : Site (dyadicLen L M)), 0 < (x 0).val → ∀ u U,
    value M (editLink (axisLink x) u U) = value M U
  budget : ∃ A > 0, ∀ᶠ M : ℕ in atTop,
    (∫ U, value M U ^ 2 ∂fineLaw haar L s M) ≤ ((2:ℝ)^M)^18 * A

variable {haar}

def finePair (F : FineRead haar L s)
    (H : Configuration g (dyadicLen L m) → ℝ) (M : ℕ) :=
  ∫ U, F.value M U * H (dyadicDown L m M U) ∂fineLaw haar L s M

set_option maxRecDepth 3000 in
theorem difference_slow (hs : 0 < s) (len : ∀ j, 1 < (dyadicLen L j).val)
    (F : FineRead haar L s) (v : g.image) (small : 48*s*(gaugeCore g).price v ≤ 1)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) :
    Tendsto (finePair F (linkDifference v H 48)) atTop (𝓝 0) := by
  obtain ⟨A,ha,ba⟩ := F.budget
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn ch.continuousOn
  let K := ((2:ℝ)^(m+6))^48 * A * B^2
  have lim : Tendsto (fun M : ℕ => K / ((2:ℝ)^M)^6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  have bound : ∀ᶠ M : ℕ in atTop, finePair F (linkDifference v H 48) M ^ 2 ≤ K / ((2:ℝ)^M)^6 := by
    filter_upwards [ba,eventually_ge_atTop (2*(m+6))] with M cost deep
    let n := placementCount m M
    let β := levelCoupling s M
    let q := scoreFactor β v n
    let μ := fineLaw haar L s M
    obtain ⟨P⟩ := framed_placements g L m len M (by omega)
    obtain ⟨q0,q1,pay⟩ := paid_ratio hs v small deep
    have fix (j : P.I) (hj : 0 < (P.x j 0).val) : P.avoids j (F.value M) :=
      F.fixed M (P.x j) hj
    have base := P.pisot_block_bound haar v (F.cont M) fix (len M) (levelCoupling_pos hs M)
      (show 0 < n by unfold n placementCount; positivity) q1
      (placements_fit (m := m) (M := M) (by omega)) ch
    have h2 : (∫ U, H (dyadicDown L m M U)^2 ∂μ) ≤ B^2 := by
      have c := ch.comp (dyadicDown_continuous L m M)
      have a := integral_mono (μ := μ) (wilsonRealInt (c.pow 2)) (integrable_const (B^2))
        (fun U => show H (dyadicDown L m M U)^2 ≤ B^2 by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (b (dyadicDown L m M U) trivial) 2)
      simpa [μ,fineLaw] using a
    apply base.trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left cost (pow_nonneg q0 48)) h2
      (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (pow_nonneg q0 48) (by positivity))).trans
    apply le_trans _ (le_of_eq (show ((2:ℝ)^(m+6))^48 / ((2:ℝ)^M)^6 * (A*B^2) =
        K / ((2:ℝ)^M)^6 by unfold K; ring))
    rw [← mul_assoc, mul_assoc _ A]
    exact mul_le_mul_of_nonneg_right pay (by positivity)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [bound,lim.eventually (gt_mem_nhds (sq_pos_of_pos he))] with M bM t
  rw [Real.dist_eq,sub_zero]
  apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
  rw [sq_abs]
  exact bM.trans_lt t

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.difference_slow
