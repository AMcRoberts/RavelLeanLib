import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRaw

/-! # An exact normalization-free price for loss between Wilson grids -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {N p A B : ℕ} {r : ℝ}

def Drift (g : GaugeGroup) (slope : ℝ) (N p A B : ℕ) (r K : ℝ) :=
  ∃ s ∈ Ioc (0:ℝ) traceRadius, 1 ≤ oddScale s A ∧
    K * (unscaled g slope A B r * unscaled g slope N p s) <
      unscaled g slope N p r * unscaled g slope A B s

theorem drift_of_drop (a : Regular g slope N p) (b : Regular g slope A B)
    (mem : r ∈ Ioc (0:ℝ) traceRadius) {K : ℝ} (kp : 0 ≤ K)
    (drop : K * score g slope A B r < score g slope N p r) :
    Drift g slope N p A B r K := by
  let x := score g slope N p r
  let y := score g slope A B r
  have yn : 0 ≤ y := (b.2.1 _ mem).1
  have xp : 0 < x := (mul_nonneg kp yn).trans_lt drop
  obtain ⟨s,sm,tick,full⟩ := b.2.2 (K*y/x) ((div_lt_one xp).mpr drop)
  refine ⟨s,sm,tick,?_⟩
  have high : K * (score g slope A B r * score g slope N p s) <
      score g slope N p r * score g slope A B s := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg kp yn) (a.2.1 _ sm).2).trans_lt
      ((div_lt_iff₀' xp).mp full)
  have wr := zoomWeight_pos mem.1 (mem.2.trans_lt radius_lt)
  have ws := zoomWeight_pos sm.1 (sm.2.trans_lt radius_lt)
  have pa := a.1
  have pb := b.1
  apply lt_of_mul_lt_mul_left _ (by positivity :
    0 ≤ zoomWeight r * zoomWeight s * scale g slope N p ^ 2 * scale g slope A B ^ 2)
  unfold score at high
  linarith only [high]

theorem split_drift (before : Regular g slope N p) (mid : Regular g slope A p)
    (after : Regular g slope A B) (mem : r ∈ Ioc (0:ℝ) traceRadius)
    {K : ℝ} (kp : 0 ≤ K)
    (drop : K^2 * score g slope A B r < score g slope N p r) :
    Drift g slope N p A p r K ∨ Drift g slope A p A B r K := by
  by_cases e : K * score g slope A p r < score g slope N p r
  · exact .inl (drift_of_drop before mid mem kp e)
  right
  apply drift_of_drop mid after mem kp
  by_contra! no
  rw [sq,mul_assoc] at drop
  exact drop.not_ge ((not_lt.mp e).trans (mul_le_mul_of_nonneg_left no kp))

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
