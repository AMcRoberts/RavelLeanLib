import Foundations.Substitutions.WilsonTick.RavelResolutionBudget
import Foundations.Substitutions.WilsonTick.RavelNativeNotSlow

/-! # Slow-span transfer at a moving Wilson scale -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology FramedPlacements
open scoped Matrix.Norms.Frobenius
noncomputable section
attribute [local instance] YM.Gauge.frobInner
variable {g : GaugeGroup} {L : ℕ+} {s : ℝ} {r : ℕ} {m : ℕ → ℕ}
  {haar : Measure g.image} [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

def SeparatedLevels (m : ℕ → ℕ) (r : ℕ) :=
  ∀ᶠ M : ℕ in atTop, M ≤ r*(M-m M-40*r)

theorem moving_generator (hs : 0 < s) (len : ∀ j, 1 < (dyadicLen L j).val)
    (hr : 0 < r) (sep : SeparatedLevels m r)
    (F : FineRead haar L s) (v : g.image) (small : 48*((r:ℝ)*s)*(gaugeCore g).price v ≤ 1)
    (B : (gaugeCore g).Mat) :
    Tendsto (fun M => probePair F (m M) M
      ((ContactSplit.jump (gaugeCore g) v⁻¹ ^ (40*r)) B)) atTop (𝓝 0) := by
  obtain ⟨A,ha,ba⟩ := F.budget
  let G := gaugeCore g
  have cont : Continuous (fun u : G.El => inner ℝ B (G.mat u)) := continuous_const.inner G.continuous_mat
  obtain ⟨W,b⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  have lim : Tendsto (fun M : ℕ => A*W^2 / ((2:ℝ)^M)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ba,sep,eventually_gt_atTop (0:ℕ),lim.eventually (gt_mem_nhds (sq_pos_of_pos he))]
    with M cost deep pos bound
  rw [Real.dist_eq,sub_zero]
  apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
  rw [sq_abs]
  apply lt_of_le_of_lt _ bound
  have h : 40*r < M-m M := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h,mul_zero] at deep
    omega
  let n := groupsAt r (m M) M
  let μ := fineLaw haar L s M
  let H := linkProbe g (dyadicLen L (m M)) B
  have ch : Continuous H := linkProbe_cont _
  have h2 : (∫ U, H (dyadicDown L (m M) M U)^2 ∂μ) ≤ W^2 := by
    have c := ch.comp (dyadicDown_continuous L (m M) M)
    have qb (U) : H (dyadicDown L (m M) M U)^2 ≤ W^2 := by
      let u : G.El := plaquette (dyadicDown L (m M) M U) 0 0 1
      change inner ℝ B (G.mat u) ^ 2 ≤ W^2
      simpa using pow_le_pow_left₀ (norm_nonneg _) (b u trivial) 2
    have a := integral_mono (μ := μ) (wilsonRealInt (c.pow 2)) (integrable_const (W^2)) qb
    simpa [μ,fineLaw] using a
  obtain ⟨P⟩ := framed_placements g L (m M) len M (by omega)
  obtain ⟨q0,q1,pay⟩ := moving_ratio hs v small hr deep
  have fix (j : P.I) (hj : 0 < (P.x j 0).val) : P.avoids j (F.value M) :=
    F.fixed M (P.x j) hj
  have step := P.pisot_block_bound haar v (F.cont M) fix (len M) (levelCoupling_pos hs M)
    (show 0 < n by unfold n groupsAt; positivity) q1 (moving_fit h.le) ch
  change finePair F (linkProbe g (dyadicLen L (m M)) ((ContactSplit.jump G v⁻¹ ^ (40*r)) B)) M ^ 2 ≤ _
  rw [← probe_difference (len (m M)) v B (40*r)]
  apply step.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left cost (pow_nonneg q0 (40*r))) h2
    (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (pow_nonneg q0 _) (by positivity))).trans
  apply le_trans _ (le_of_eq (show 1 / ((2:ℝ)^M)^2 * (A*W^2) = A*W^2 / ((2:ℝ)^M)^2 by ring))
  rw [← mul_assoc,mul_assoc _ A]
  exact mul_le_mul_of_nonneg_right pay (by positivity)

theorem moving_span (hs : 0 < s) (len : ∀ j, 1 < (dyadicLen L j).val)
    (hr : 0 < r) (sep : SeparatedLevels m r) (F : FineRead haar L s)
    (B : (gaugeCore g).Mat)
    (mem : B ∈ ContactSplit.slowDirections (gaugeCore g) ((r:ℝ)*s) (40*r)) :
    Tendsto (fun M => probePair F (m M) M B) atTop (𝓝 0) := by
  induction mem using Submodule.span_induction with
  | mem A h =>
    obtain ⟨v,small,X,rfl⟩ := h
    exact moving_generator hs len hr sep F v small X
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simpa only [map_add,add_zero] using h₁.add h₂
  | smul c _ _ h => simpa only [map_smul,smul_eq_mul,mul_zero] using h.const_mul c

theorem moving_scale_slow (hs : 0 < s) (len : ∀ j, 1 < (dyadicLen L j).val)
    (hr : 0 < r) (sep : SeparatedLevels m r)
    (F : FineRead haar L s) (S : ContactSplit (gaugeCore g)) :
    Tendsto (fun M => finePair F (linkProbe g (dyadicLen L (m M)) (1-S.Q)) M) atTop (𝓝 0) :=
  moving_span hs len hr sep F _ (ContactSplit.trace_in_slow_span _ S _ _)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.moving_scale_slow
