import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseSelection

/-! # The lattice tail of a single word pays for every continuous phase comparison -/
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

def contribution (g : GaugeGroup) (slope : ℝ) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (N p : ℕ) (x : Sites g slope N p d) :=
  Recut.testWeights g slope t N p x * entry g slope a N p x

def tailMass (g : GaugeGroup) (slope : ℝ) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K N p : ℕ) :=
  ∑ x : Sites g slope N p d, if (K:ℝ) < ‖entry g slope a N p x‖ then
    ‖contribution g slope a t N p x‖ else 0

def Tight (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (a : Letters d)
    (t : WilsonFamily.SeparatedTest d) :=
  (∀ p, (family g slope).suitable p t → ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop,
    ∀ᶠ j in atTop, tailMass g slope a t K (m j) p ≤ ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ᶠ l in atTop, ∀ᶠ j in atTop,
    tailMass g slope a t K (m j) (o l) ≤ ε)

theorem full_sum (g : GaugeGroup) (slope : ℝ) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (N p : ℕ) :
    full g slope v t N p = ∑ x : Sites g slope N p d, Recut.testWeights g slope t N p x *
        (family g slope).finiteMoment N p v x := by
  unfold full WilsonFamily.smear Recut.testWeights
  rw [Finset.mul_sum]
  simp only [mul_assoc]
  rfl

theorem clip_error (g : GaugeGroup) (slope : ℝ) (a : Letters d)
    (t : WilsonFamily.SeparatedTest d) (K N p : ℕ) :
    dist (full g slope (basis ∘ a) t N p) (kernelSmear (clip g slope a K) N p (probe t))
      ≤ tailMass g slope a t K N p := by
  have eq : kernelSmear (clip g slope a K) N p (probe t) =
      ∑ x : Sites g slope N p d, Recut.testWeights g slope t N p x *
        clip g slope a K N p x := by
    unfold kernelSmear Recut.testWeights
    rw [Finset.mul_sum]
    simp only [mul_assoc]
    rfl
  rw [dist_eq_norm,full_sum,eq,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  change ‖_ * entry g slope a N p x - _‖ ≤ _
  by_cases h : (K:ℝ) < ‖entry g slope a N p x‖
  · simp [clip,h,h.not_ge,contribution]
  · simp [clip,h,le_of_not_gt h]

theorem clip_compare (g : GaugeGroup) (slope : ℝ) (a : Letters d)
    (t : WilsonFamily.SeparatedTest d) (u : Points d → ℂ) (c : Continuous u)
    (hu : ∀ x, ‖u x‖ ≤ 1) {k K L : ℕ} (hk : k ≤ K) (hl : k ≤ L) (N p : ℕ) :
    ‖kernelSmear (clip g slope a K) N p (rotate t u c) -
      kernelSmear (clip g slope a L) N p (rotate t u c)‖ ≤ tailMass g slope a t k N p := by
  rw [rotate_sum,rotate_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have pay : ‖u (locate (family g slope) N p x) * contribution g slope a t N p x‖ ≤
      ‖contribution g slope a t N p x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu _)
  by_cases h : (k:ℝ) < ‖entry g slope a N p x‖
  · rw [if_pos h]
    unfold clip
    split <;> split <;> simp only [mul_zero,sub_zero,zero_sub,norm_neg,sub_self,norm_zero]
    all_goals first | exact pay | exact norm_nonneg _
  · have b := le_of_not_gt h
    simp only [clip,if_neg h,if_pos (b.trans (Nat.cast_le.mpr hk)),
      if_pos (b.trans (Nat.cast_le.mpr hl)),sub_self,norm_zero,le_refl]

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
