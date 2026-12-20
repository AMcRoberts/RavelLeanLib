import Foundations.Substitutions.WilsonTick.RavelTraceEvolution

/-! # Strong continuity, symmetry and positivity of trace propagation -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
noncomputable section
variable {ρ : Measure ℝ} (hn : ρ (Iio 0) = 0) {t : ℝ}

theorem evolve_symm (ht : 0 ≤ t) (x y : TraceSpace ρ) :
    ⟪evolve hn ht x,y⟫_ℂ = ⟪x,evolve hn ht y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [evolve_ae hn ht x,evolve_ae hn ht y] with E a b
  have h : star (timeFactor t E) = timeFactor t E := Complex.conj_ofReal _
  rw [a,b,RCLike.inner_apply,RCLike.inner_apply]
  change y E * star (timeFactor t E * x E) = timeFactor t E * y E * star (x E)
  rw [star_mul,h]
  ring

theorem evolve_positive (ht : 0 ≤ t) (x : TraceSpace ρ) :
    0 ≤ (⟪x,evolve hn ht x⟫_ℂ).re := by
  rw [evolve_half,← evolve_symm]
  rw [inner_self_eq_norm_sq_to_K]
  change 0 ≤ ((‖evolve hn (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) x‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_nonneg _

theorem evolve_distance (ht : 0 ≤ t) (x : TraceSpace ρ) :
    ‖evolve hn ht x - x‖^2 =
      ∫ E, ‖timeFactor t E * x E - x E‖^2 ∂ρ := by
  let y := evolve hn ht x - x
  have h : ⟪y,y⟫_ℂ = ((‖y‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  change ((‖y‖^2 : ℝ) : ℂ) = _
  rw [← h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (evolve hn ht x) x,evolve_ae hn ht x] with E a b
  unfold y
  rw [a,Pi.sub_apply,b,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem evolve_strong {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (z : Tendsto u atTop (𝓝 0)) (x : TraceSpace ρ) :
    Tendsto (fun k => evolve hn (hu k) x) atTop (𝓝 x) := by
  let f := fun k E => ‖timeFactor (u k) E * x E - x E‖^2
  have mx := Lp.aestronglyMeasurable x
  have hi := (memLp_two_iff_integrable_sq_norm mx).mp (Lp.memLp x)
  have a : Tendsto (fun k => ∫ E, f k E ∂ρ) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun E => 4*‖x E‖^2) ?_ ?_
      (hi.const_mul 4) ?_
    · refine Eventually.of_forall fun k => ?_
      have c : Continuous (timeFactor (u k)) := by unfold timeFactor; fun_prop
      have m := ((c.aestronglyMeasurable.mul mx).sub mx).norm
      simp only [f,sq]
      exact m.mul m
    · refine Eventually.of_forall fun k => ?_
      filter_upwards [timeFactor_bound hn (hu k)] with E h
      have b := norm_sub_le (timeFactor (u k) E * x E) (x E)
      rw [norm_mul] at b
      have l := b.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) h) le_rfl)
      unfold f
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) l 2).trans_eq (by ring)
    · refine Eventually.of_forall fun E => ?_
      have c : Continuous (fun v : ℝ => ‖timeFactor v E * x E - x E‖^2) := by
        unfold timeFactor
        fun_prop
      simpa [Function.comp_def,f,timeFactor] using (c.tendsto 0).comp z
  rw [integral_zero] at a
  have h : Tendsto (fun k => ‖evolve hn (hu k) x - x‖^2) atTop (𝓝 0) := by
    simp_rw [evolve_distance]
    exact a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq] using h.sqrt

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.evolve_positive
#print axioms Foundations.Substitutions.WilsonTick.evolve_strong
