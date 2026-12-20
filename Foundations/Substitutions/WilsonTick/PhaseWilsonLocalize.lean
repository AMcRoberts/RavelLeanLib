import Foundations.Substitutions.WilsonTick.RavelWilsonFamily

/-! # Normalized tests for arbitrary separated Wilson configurations -/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set _root_.YangMills
open scoped ContDiff
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ} {n : ℕ}


/-- Smooth probability density on the whole tuple, including all spectators.
The support is inside the prescribed neighborhood of the configuration. -/
structure LocalTest (x : Points n) (r : ℝ) where
  density : Points n → ℝ
  smooth : ContDiff ℝ ∞ density
  compact : HasCompactSupport density
  pos : ∀ y, 0 ≤ density y
  mass : (∫ y, density y) = 1
  near : tsupport density ⊆ Metric.ball x r
  separated : tsupport density ⊆ WilsonFamily.separated n

theorem local_test_exists {x : Points n} (hx : x ∈ WilsonFamily.separated n)
    {r : ℝ} (hr : 0 < r) : Nonempty (LocalTest x r) := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp ((WilsonFamily.separated n).isOpen.mem_nhds hx)
  let a := min R r / 2
  have ha : 0 < a := half_pos (lt_min hR hr)
  let b : ContDiffBump x := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
  have support : tsupport (b.normed volume) ⊆ Metric.ball x (min R r) := by
    rw [b.tsupport_normed_eq]
    exact Metric.closedBall_subset_ball (half_lt_self (lt_min hR hr))
  exact ⟨⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,b.nonneg_normed,
    b.integral_normed,support.trans (Metric.ball_subset_ball (min_le_right _ _)),
    (support.trans (Metric.ball_subset_ball (min_le_left _ _))).trans hsub⟩⟩

namespace LocalTest
variable {x : Points n} {r : ℝ} (w : LocalTest x r)

def test : WilsonFamily.SeparatedTest n :=
  ⟨fun y => (w.density y : ℂ), Complex.ofRealCLM.contDiff.comp w.smooth,
    by
      have eq : Function.support (fun y => (w.density y : ℂ)) = Function.support w.density := by
        ext y; simp
      unfold HasCompactSupport tsupport
      rw [eq]
      exact w.compact,
    by
      have eq : Function.support (fun y => (w.density y : ℂ)) = Function.support w.density := by
        ext y; simp
      unfold tsupport
      rw [eq]
      exact w.separated⟩

theorem product_continuous {f : Points n → ℂ}
    (hf : ContinuousOn f (WilsonFamily.separated n)) :
    Continuous (fun y => w.test y * f y) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport w.test
  · have mem := w.test.tsupport_subset hy
    exact w.test.continuous.continuousAt.mul
      ((hf y mem).continuousAt ((WilsonFamily.separated n).isOpen.mem_nhds mem))
  apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport w.test).isOpen_compl.mem_nhds hy] with z hz
  simp [image_eq_zero_of_notMem_tsupport hz]

theorem estimate {f : Points n → ℂ} (hf : ContinuousOn f (WilsonFamily.separated n))
    {ε : ℝ} (_he : 0 < ε) (close : ∀ y ∈ Metric.ball x r, dist (f y) (f x) ≤ ε) :
    dist (∫ y, w.test y * f y) (f x) ≤ ε := by
  have hi : Integrable w.density volume :=
    w.smooth.continuous.integrable_of_hasCompactSupport w.compact
  have hp : Integrable (fun y => w.test y * f y) volume :=
    (w.product_continuous hf).integrable_of_hasCompactSupport (w.test.hasCompactSupport.mul_right)
  rw [dist_eq_norm,← show (∫ y, w.density y • f x) = f x by
    rw [integral_smul_const,w.mass,one_smul],← integral_sub hp (hi.smul_const _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (b := ∫ y, w.density y * ε) ?_ (by rw [integral_mul_const,w.mass,one_mul])
  apply integral_mono (hp.sub (hi.smul_const _)).norm (hi.mul_const _)
  intro y
  change ‖(w.density y : ℂ) * f y - w.density y • f x‖ ≤ _
  rw [← Complex.real_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.pos y)]
  by_cases h : w.density y = 0
  · simp [h]
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (close _ (w.near (subset_tsupport _ h))) (w.pos y)

end LocalTest

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
