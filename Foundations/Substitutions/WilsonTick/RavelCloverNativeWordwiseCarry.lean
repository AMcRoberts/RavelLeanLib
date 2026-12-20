import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseRecover

/-! # Any failure forces a signed contribution on the complete high-amplitude tail -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

def highPart (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (u : Points d → ℂ) (K N p : ℕ) :=
  ∑ x : Sites g slope N p d, if (K:ℝ) < ‖entry g slope v N p x‖ then
    u (locate (family g slope) N p x) * contribution g slope v t N p x else 0

theorem high_eq (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (u : Points d → ℂ) (c : Continuous u) (K N p : ℕ) :
    highPart g slope v t u K N p = kernelSmear (entry g slope v) N p (rotate t u c) -
      kernelSmear (clip g slope v K) N p (rotate t u c) := by
  rw [rotate_sum,rotate_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases e : (K:ℝ) < ‖entry g slope v N p x‖
  · simp only [if_pos e,clip,if_neg e.not_ge,mul_zero,sub_zero,contribution]
  simp only [if_neg e,clip,if_pos (le_of_not_gt e),sub_self]

theorem high_one (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K N p : ℕ) :
    ‖highPart g slope v t 1 K N p‖ = mismatch g slope v t K N p := by
  have eq : rotate t 1 continuous_const = probe t := by
    ext x
    change (1:ℂ) * t x = t x
    exact one_mul _
  rw [high_eq g slope v t 1 (by exact continuous_const),eq,mismatch,dist_eq_norm]
  rfl

def SignedLoss (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) :=
  ∃ ε : ℝ, 0 < ε ∧
    ((∃ p, (family g slope).suitable p t ∧ ∃ᶠ K in atTop, ∃ᶠ j in atTop,
        ε < ‖highPart g slope v t 1 K (m j) p‖) ∨
     (∃ᶠ K in atTop, ∃ u : Points d → ℂ, Continuous u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
        ∃ᶠ l in atTop, ∃ᶠ j in atTop, ε < ‖highPart g slope v t u K (m j) (o l)‖))

theorem force_signed {v : Letters d} {t : WilsonFamily.SeparatedTest d}
    (bad : ¬ Quiet g slope m o v t) : SignedLoss g slope m o v t := by
  by_contra no
  unfold SignedLoss at no
  push Not at no
  apply bad
  refine ⟨?_,?_,?_⟩
  · intro p hp ε ep
    simpa only [high_one] using (no ε ep).1 p hp
  · intro ε ep
    filter_upwards [(no ε ep).2] with K guard
    simpa only [high_one] using guard 1 continuous_const (by simp)
  intro ε ep
  obtain ⟨k,hk⟩ := eventually_atTop.mp (no (ε/2) (half_pos ep)).2
  refine ⟨k,fun K a L b u c hu => ?_⟩
  filter_upwards [hk K a u c hu,hk L b u c hu] with i hi hj
  filter_upwards [hi,hj] with j hK hL
  rw [high_eq _ _ _ _ _ c] at hK hL
  rw [norm_sub_rev] at hK
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hK hL).trans_eq (add_halves _))

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
