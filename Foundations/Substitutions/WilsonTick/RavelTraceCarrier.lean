import Foundations.Substitutions.WilsonTick.RavelTraceUltraviolet
import Foundations.Substitutions.WilsonTick.RavelSpectralContinuum

/-! # Fixed-vector and moving-vector spectral mass

A fixed vector in the continuum OS tower has finite total spectral mass.
The trace insertion at positive time instead gives a family of compatible
vectors. Its ultraviolet mass is measured on the diagonal of this family.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
noncomputable section

theorem finite_count_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Tendsto (fun t => (ρ (Ioo 0 t)).toReal * Real.log t ^ 2 / t ^ 8)
      atTop (𝓝 0) := by
  have a := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).const_mul
    (ρ.real univ)
  simp only [one_mul,add_zero,mul_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using by
      exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have b : 0 < t := zero_lt_one.trans_le ht
  rw [← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg measureReal_nonneg (sq_nonneg _)) (mul_le_mul_of_nonneg_right
    (measureReal_mono (μ := ρ) (subset_univ (Ioo 0 t))) (sq_nonneg _))
    b
    (le_self_pow₀ ht (by decide))

theorem fixed_tower_trace_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (S : ℕ → OSSystem X) {a : ℝ} (G : OSHilbertG (S 0)) :
    Tendsto (fun r : ℝ => zoomWeight r *
      (∫⁻ E in Ioi 0, ENNReal.ofReal (Real.exp (-r * E)) ∂(klMeasure S a G)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [zoomWeight,mul_zero] using kl_trace_law S G (finite_count_zero (klMeasure S a G))

variable {ρ : Measure ℝ} (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)

include hn cut in
theorem finite_energy_zero [IsFiniteMeasure ρ] : UVRead (energyRead ρ) 0 := by
  have a := weight_zero.mul_const (ρ.real univ)
  rw [zero_mul] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (by unfold zoomWeight; positivity) (integral_nonneg fun _ => Real.exp_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  apply mul_le_mul_of_nonneg_left _ (by unfold zoomWeight; positivity)
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  have ub : (∀ᵐ E : ℝ ∂ρ, Real.exp (-t*E) ≤ 1) := pos.mono fun _ e =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) e)
  simpa [energyRead] using integral_mono_ae (energyRead_integrable cut ht)
    (integrable_const (1:ℝ)) ub

include hn cut in
theorem positive_trace_requires_infinite_mass {a : ℝ} (ha : 0 < a)
    (h : UVRead (energyRead ρ) a) : ρ univ = ⊤ := by
  by_contra f
  have : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.mpr f⟩
  exact ha.ne' (tendsto_nhds_unique h (finite_energy_zero cut hn))

include hn in
theorem moving_trace_distance (cap : TraceControlled ρ) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (z : Tendsto r atTop (𝓝 0)) (y : TraceSpace ρ) :
    Tendsto (fun i => ‖uvState cut (hr i) - y‖^2 - zoomWeight (r i) * energyRead ρ (r i))
      atTop (𝓝 (‖y‖^2)) := by
  have u := uvState_weak cut hn cap hr z y
  have v := (((Complex.continuous_re.tendsto _).comp u).const_mul 2).const_sub (‖y‖^2)
  rw [Complex.zero_re,mul_zero,sub_zero] at v
  refine v.congr fun i => ?_
  rw [norm_sub_sq (𝕜 := ℂ),uvState_norm]
  simp only [RCLike.re_to_complex,Function.comp_apply]
  ring

include hn in
theorem moving_trace_outside_fixed_vector (cap : TraceControlled ρ) {a : ℝ}
    (h : UVRead (energyRead ρ) a) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (z : Tendsto r atTop (𝓝 0)) (y : TraceSpace ρ) :
    Tendsto (fun i => ‖uvState cut (hr i) - y‖^2) atTop (𝓝 (a + ‖y‖^2)) := by
  have x := h.comp (tendsto_nhdsWithin_iff.mpr ⟨z,Eventually.of_forall hr⟩ :
    Tendsto r atTop (𝓝[>] 0))
  refine (x.add (moving_trace_distance cut hn cap hr z y)).congr fun i => ?_
  simp only [Function.comp_apply]
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.fixed_tower_trace_zero
#print axioms Foundations.Substitutions.WilsonTick.positive_trace_requires_infinite_mass
#print axioms Foundations.Substitutions.WilsonTick.moving_trace_outside_fixed_vector

#print axioms Foundations.Substitutions.WilsonTick.moving_trace_distance
