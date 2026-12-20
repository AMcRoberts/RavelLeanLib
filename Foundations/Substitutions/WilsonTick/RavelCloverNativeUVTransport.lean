import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVWindow

/-! # Simultaneous retention or disappearance across every finite tick range -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

def Vanishes (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  Tendsto (fun a : ℕ × ℕ => relative g slope (m a.2) (o a.1)) nested (𝓝 0)

def Thin (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε → ∀ᶠ a in nested, ∀ r : ℝ,
    2 ≤ r*((m a.2:ℝ)+2) → r*((m a.2:ℝ)+2) ≤ J →
    signal g slope (m a.2) (o a.1) r < ε

theorem vanishes_iff (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) :
    Vanishes g slope m o ↔ Thin g slope m o := by
  have fine := hm.tendsto_atTop.comp nested_mesh
  constructor
  · intro loss J jp ε ep
    obtain ⟨_,_,C,_,cap⟩ := tick_window hg hs J jp
    unfold Vanishes at loss
    have h := loss.const_mul C
    rw [mul_zero] at h
    filter_upwards [fine.eventually cap,h.eventually (gt_mem_nhds ep)] with a bd small r lo hi
    exact (bd _ r lo hi).2.trans_lt small
  intro thin
  obtain ⟨c,cp,_,_,cap⟩ := tick_window hg hs 3 (by decide)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [fine.eventually cap,thin 3 (by decide) (c*ε) (mul_pos cp ep)] with a bd high
  let D := (m a.2:ℝ)+2
  have eq : 3/D*D = 3 := div_mul_cancel₀ _ (by unfold D; positivity)
  have lo : 2 ≤ 3/D*D := by linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (relative_nn _ _ _ _)]
  exact lt_of_mul_lt_mul_left (((bd (o a.1) _ lo eq.le).1).trans_lt (high _ lo eq.le)) cp.le

theorem retained_together (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (keep : ¬ Vanishes g slope m o) :
    ∃ b > (0:ℝ), ∀ J : ℕ, 0 < J → ∃ c > (0:ℝ), ∃ᶠ a in nested,
      b ≤ relative g slope (m a.2) (o a.1) ∧
      ∀ r : ℝ, 2 ≤ r*((m a.2:ℝ)+2) → r*((m a.2:ℝ)+2) ≤ J →
        c ≤ signal g slope (m a.2) (o a.1) r := by
  unfold Vanishes at keep
  rw [Metric.tendsto_nhds] at keep
  push Not at keep
  obtain ⟨b,bp,bad⟩ := keep
  refine ⟨b,bp,fun J jp => ?_⟩
  obtain ⟨c,cp,_,_,h⟩ := tick_window hg hs J jp
  refine ⟨c*b,mul_pos cp bp,?_⟩
  apply bad.mp
  filter_upwards [(hm.tendsto_atTop.comp nested_mesh).eventually h] with a cap high
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (relative_nn _ _ _ _)] at high
  exact ⟨high,fun r lo hi => (mul_le_mul_of_nonneg_left high cp.le).trans (cap _ r lo hi).1⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
