import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutDiagonal

/-! # Removing one whole insertion from the power growth of a reflected word -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

theorem power_shave {D W B : ℝ} (hd : 1 ≤ D) (hw : 0 ≤ W) {h q : ℕ}
    (hq : 8*q < h) (est : W^h ≤ B * D^(8*(h*n+1))) :
    (W^q / D^(8*n*q+1))^h ≤ B^q / D := by
  have dp := zero_lt_one.trans_le hd
  have bp := nonneg_of_mul_nonneg_left ((pow_nonneg hw _).trans est) (pow_pos dp _)
  rw [div_pow,← pow_mul,← pow_mul,Nat.mul_comm q h,pow_mul]
  apply (div_le_div_iff₀ (pow_pos dp _) dp).mpr
  calc
    _ ≤ (B*D^(8*(h*n+1)))^q * D := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_nonneg hw _) est _) dp.le
    _ = B^q * D^(8*(h*n+1)*q+1) := by rw [mul_pow,← pow_mul,pow_succ,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg bp _)
      apply pow_le_pow_right₀ hd
      rw [show 8*(h*n+1)*q+1 = 8*n*q*h+(8*q+1) by ring,Nat.add_mul,one_mul]
      omega

theorem improved_rate (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (sep : Function.Injective (T i).time)
    (size : (T i).arity = n+1) (q : ℕ) :
    Tendsto (fun a : ℕ × ℕ => ‖readWord T (m a.2) (o a.1) i i‖^q /
      ((m a.2:ℝ)+2)^(8*n*q+1)) nested (𝓝 0) := by
  obtain ⟨C,hc,A,ha,power⟩ := physical_power hg hs L sep size
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8*q) (by decide : 1 < (2:ℕ))
  let h := (2:ℕ)^k
  let B := A^(h-1)*C^(h*n+1)
  have far : Tendsto (fun a : ℕ × ℕ => (m a.2:ℝ)+2) nested atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).comp
      (L.meshMono.tendsto_atTop.comp nested_mesh)
  have vanish : Tendsto (fun a : ℕ × ℕ => B^q / ((m a.2:ℝ)+2)) nested (𝓝 0) :=
    tendsto_const_nhds.div_atTop far
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [power k,vanish.eventually (gt_mem_nhds (pow_pos he h))] with a est small
  let W := ‖readWord T (m a.2) (o a.1) i i‖
  let D := (m a.2:ℝ)+2
  have hd : 1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) (m a.2)]
  have hw : 0 ≤ W := norm_nonneg _
  have e : W^h ≤ B * D^(8*(h*n+1)) := by
    refine est.trans_eq ?_
    unfold B D h sourceCap
    rw [mul_pow,← pow_mul,mul_assoc]
  have z := (power_shave hd hw hk e).trans_lt small
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact lt_of_not_ge fun bad => z.not_ge (pow_le_pow_left₀ he.le bad h)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.improved_rate
