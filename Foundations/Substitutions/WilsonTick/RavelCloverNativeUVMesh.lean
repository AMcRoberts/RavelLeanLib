import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVLaw

/-! # Ordered limits of compact multiplicative intervals on the actual mesh -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}


theorem uniform_panel (hg : g.IsSimple) (hs : 0 < slope) {t : ℝ}
    (ht : 0 < t) (fit : 3*t ≤ traceRadius) :
    ∀ᶠ N in atTop, ∀ p, ∀ u ∈ Icc (0:ℝ) (Real.log 3),
      ‖atTime g slope N p (Real.exp u*t)‖ ≤ 1 / zoomWeight t := by
  have hi : 3*t < (0:ℕ)+(1:ℝ) := by simpa using fit.trans_lt radius_lt
  filter_upwards [scale_exact hg hs,oddScale_eventually ht (p := 0) (by linarith),
    oddScale_eventually (by positivity : 0 < 3*t) (p := 0) (by simpa using hi)]
    with N env lo big p u hu
  have low := le_mul_of_one_le_left ht.le (Real.one_le_exp hu.1)
  have high : Real.exp u*t ≤ 3*t :=
    mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hu.2).trans_eq
      (Real.exp_log (by norm_num))) ht.le
  have mono {x y : ℝ} (le : x ≤ y) : oddScale x N ≤ oddScale y N :=
    Nat.floor_le_floor (by gcongr)
  have pos := (read_order (g := g) hs.le N p lo.1 (mono low)
    (by
      have := mono high
      have b := big.2
      have w := Nat.le_mul_of_pos_left (N+2) (show 0 < p+1 by omega)
      omega))
  have tr : t ≤ traceRadius := by linarith
  rw [atTime,oddAddress,Real.norm_eq_abs,abs_of_nonneg pos.1]
  exact pos.2.trans ((le_div_iff₀' (zoomWeight_pos ht (tr.trans_lt radius_lt))).mpr
    ((env p).1 t ht tr lo.1))

theorem panel_order (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {t a b : ℝ} (ht : 0 < t) (fit : 3*t ≤ traceRadius)
    (ap : 0 ≤ a) (ab : a ≤ b) (bl : b ≤ Real.log 3) :
    (∀ p, Tendsto (fun j => ∫ u in a..b, atTime g slope (m j) p (Real.exp u*t))
      atTop (𝓝 (∫ u in a..b, F p (Real.exp u*t)))) ∧
    Tendsto (fun i => ∫ u in a..b, F (o i) (Real.exp u*t))
      atTop (𝓝 (∫ u in a..b, G (Real.exp u*t))) := by
  let μ := volume.restrict (Ioc a b)
  have le (u) (hu : u ∈ Ioc a b) : u ∈ Icc (0:ℝ) (Real.log 3) :=
    ⟨ap.trans hu.1.le,hu.2.trans bl⟩
  have mesh (p) (u) (hu : u ∈ Ioc a b) :
      Tendsto (fun j => atTime g slope (m j) p (Real.exp u*t)) atTop (𝓝 (F p (Real.exp u*t))) := by
    have pos := mul_pos (Real.exp_pos u) ht
    have high : Real.exp u*t ≤ 3*t :=
      mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (le u hu).2).trans_eq
        (Real.exp_log (by norm_num))) ht.le
    have small : Real.exp u*t < (p:ℝ)+1 := by linarith [radius_lt,Nat.cast_nonneg (α := ℝ) p]
    exact L.mesh p _ ⟨pos,small⟩ _ ((oddScale_tendsto pos.le).comp L.meshMono.tendsto_atTop)
  have meas (p j : ℕ) :
      AEStronglyMeasurable (fun u => atTime g slope (m j) p (Real.exp u*t)) μ := by
    have tick : Measurable (fun u => oddScale (Real.exp u*t) (m j)) := by
      unfold oddScale
      exact (((Real.measurable_exp.mul_const _).mul_const _).div_const _).nat_floor
    exact ((measurable_of_countable (fun k => read g slope (m j) p (2*k+1))).comp tick).aestronglyMeasurable
  have cap := L.meshMono.tendsto_atTop.eventually (uniform_panel hg hs ht fit)
  simp only [intervalIntegral.integral_of_le ab]
  constructor
  · intro p
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1/zoomWeight t)
      (Eventually.of_forall (meas p)) _ (integrable_const _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using mesh p u hu
    filter_upwards [cap] with j h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using h p u (le u hu)
  · have row (p : ℕ) : AEStronglyMeasurable (fun u => F p (Real.exp u*t)) μ := by
      apply aestronglyMeasurable_of_tendsto_ae atTop (meas p)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using mesh p u hu
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1/zoomWeight t)
      (Eventually.of_forall fun i => row (o i)) _ (integrable_const _)
    · filter_upwards with u using L.volume _ (mul_pos (Real.exp_pos u) ht)
    filter_upwards with i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact le_of_tendsto (mesh (o i) u hu).norm (cap.mono fun _ h => h _ _ (le u hu))

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
