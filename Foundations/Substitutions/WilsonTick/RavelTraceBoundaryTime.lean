import Foundations.Substitutions.WilsonTick.RavelTraceTemperate

/-! # Distributional boundary on the time axis

The Fourier variable is in cycles. A test at x samples the ordered
complex time difference -2πx + i h, where h decreases to zero.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology Set
open scoped FourierTransform
noncomputable section
variable {ρ : Measure ℝ}

def timeLaplace (ρ : Measure ℝ) (z : ℂ) :=
  ∫ E, Complex.exp (-z * (E:ℂ)) ∂ρ

def timeBoundary (ρ : Measure ℝ) (f : SchwartzMap ℝ ℂ) :=
  ∫ E, (𝓕 f) E ∂ρ

def timeLine (h x : ℝ) : ℂ := h + ↑(2*Real.pi*x) * Complex.I

theorem timeLaplace_axis (ρ : Measure ℝ) (t : ℝ) :
    timeLaplace ρ t = (energyRead ρ t : ℂ) := by
  rw [timeLaplace,energyRead,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with E
  rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

theorem timeLine_norm (h x E : ℝ) :
    ‖Complex.exp (-timeLine h x * (E:ℂ))‖ = Real.exp (-h*E) := by
  rw [Complex.norm_exp,Complex.re_mul_ofReal,Complex.neg_re]
  simp [timeLine]

theorem timeLine_transform [IsFiniteMeasureOnCompacts ρ] (cut : HasEnergyCutoffs ρ)
    (f : SchwartzMap ℝ ℂ) {h : ℝ} (hh : 0 < h) :
    (∫ x, timeLaplace ρ (timeLine h x) * f x) =
      ∫ E, (Real.exp (-h*E) : ℂ) * (𝓕 f) E ∂ρ := by
  let B := fun (x E : ℝ) => Complex.exp (-timeLine h x * (E:ℂ)) * f x
  have b : Integrable (Function.uncurry B) (volume.prod ρ) := by
    have hf : Integrable f volume := f.integrable
    apply (hf.norm.mul_prod (energyRead_integrable cut hh)).mono'
      (show Continuous (Function.uncurry B) by unfold B Function.uncurry timeLine; fun_prop).aestronglyMeasurable
    filter_upwards with z
    change ‖Complex.exp (-timeLine h z.1 * (z.2:ℂ)) * f z.1‖ ≤ ‖f z.1‖ * Real.exp (-h*z.2)
    rw [norm_mul,timeLine_norm,mul_comm]
  calc
    _ = ∫ x, ∫ E, B x E ∂ρ := by simp only [B,timeLaplace,integral_mul_const]
    _ = ∫ E, ∫ x, B x E ∂volume ∂ρ := integral_integral_swap b
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with E
      rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [smul_eq_mul,← mul_assoc,Complex.ofReal_exp,← Complex.exp_add]
      unfold B timeLine
      push_cast
      ring_nf

theorem time_boundary_of_temperate [ρ.HasTemperateGrowth] [IsFiniteMeasureOnCompacts ρ] (hn : ρ (Iio 0) = 0)
    (cut : HasEnergyCutoffs ρ) (f : SchwartzMap ℝ ℂ) :
    Tendsto (fun h => ∫ x, timeLaplace ρ (timeLine h x) * f x)
      (𝓝[>] 0) (𝓝 (timeBoundary ρ f)) := by
  have hf : Integrable (fun E => (𝓕 f) E) ρ := (𝓕 f).integrable
  let F := fun h E : ℝ => (Real.exp (-h*E) : ℂ) * (𝓕 f) E
  have a : Tendsto (fun h => ∫ E, F h E ∂ρ) (𝓝[>] 0) (𝓝 (timeBoundary ρ f)) := by
    unfold timeBoundary
    refine tendsto_integral_filter_of_dominated_convergence (fun E => ‖(𝓕 f) E‖)
      ?_ ?_ hf.norm ?_
    · exact Eventually.of_forall fun h =>
        (show Continuous (F h) by unfold F; fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [timeFactor_bound hn (show 0 < h from hh).le] with E he
      exact (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) he)
    · refine Eventually.of_forall fun E => ?_
      have c : Continuous (fun h => F h E) := by unfold F; fun_prop
      simpa [F] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact a.congr' (by filter_upwards [self_mem_nhdsWithin] with h hh using
    (timeLine_transform cut f hh).symm)

theorem time_boundary_limit [IsFiniteMeasureOnCompacts ρ] (hn : ρ (Iio 0) = 0)
    (cut : HasEnergyCutoffs ρ) (cap : TraceControlled ρ) (f : SchwartzMap ℝ ℂ) :
    Tendsto (fun h => ∫ x, timeLaplace ρ (timeLine h x) * f x)
      (𝓝[>] 0) (𝓝 (timeBoundary ρ f)) := by
  have : ρ.HasTemperateGrowth := trace_temperate cut cap
  exact time_boundary_of_temperate hn cut f

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.time_boundary_limit
