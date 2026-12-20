import Foundations.Substitutions.WilsonTick.RavelWilsonTraceStates

/-! # The ultraviolet trace is a moving vector

Fixed positive times erase its normalization. The resulting weak limit
does not determine the diagonal norms. -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
noncomputable section
variable {ρ : Measure ℝ} (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
  {t s : ℝ} {r : ℕ → ℝ}

def uvState (ht : 0 < t) : TraceSpace ρ :=
  (Real.sqrt (zoomWeight t) : ℂ) • traceState cut (half_pos ht)

theorem uvState_norm (ht : 0 < t) :
    ‖uvState cut ht‖^2 = zoomWeight t * energyRead ρ t := by
  have w : 0 ≤ zoomWeight t := by unfold zoomWeight; positivity
  rw [uvState,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt w,traceState_norm,add_halves]

theorem uvState_displacement (ht : 0 < t) :
    ‖uvState cut ht - evolve hn ht.le (uvState cut ht)‖^2 = spectralSquare ρ t := by
  have w : 0 ≤ zoomWeight t := by unfold zoomWeight; positivity
  rw [uvState,map_smul,← smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt w,evolve_cut hn cut ht]

theorem uvState_bound (cap : TraceControlled ρ) (ht : 0 < t) (fit : t ≤ traceRadius) :
    ‖uvState cut ht‖ ≤ 1 := by
  have a := cap t ht fit
  rw [← uvState_norm cut ht] at a
  nlinarith

theorem uvState_fixed_time (hr : ∀ i, 0 < r i) (z : Tendsto r atTop (𝓝 0)) (hs : 0 < s) :
    Tendsto (fun i => evolve hn hs.le (uvState cut (hr i))) atTop (𝓝 0) := by
  have w := weight_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨z,Eventually.of_forall hr⟩ : Tendsto r atTop (𝓝[>] 0))
  have b := w.sqrt.mul_const ‖traceState cut hs‖
  rw [Real.sqrt_zero,zero_mul] at b
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b (fun _ => norm_nonneg _)
  intro i
  change ‖evolve hn hs.le (uvState cut (hr i))‖ ≤ Real.sqrt (zoomWeight (r i)) * ‖traceState cut hs‖
  rw [uvState,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have e : evolve hn hs.le (traceState cut (half_pos (hr i))) =
      evolve hn (half_pos (hr i)).le (traceState cut hs) := by
    rw [evolve_trace,evolve_trace]
    simp only [add_comm s (r i/2)]
  rw [e]
  exact (evolve_bound hn (half_pos (hr i)).le (traceState cut hs)).trans_eq (one_mul _)

include hn in
theorem uvState_weak (cap : TraceControlled ρ) (hr : ∀ i, 0 < r i)
    (z : Tendsto r atTop (𝓝 0)) (y : TraceSpace ρ) :
    Tendsto (fun i => ⟪uvState cut (hr i),y⟫_ℂ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have u : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hp (k : ℕ) : 0 < ((k:ℝ)+1)⁻¹ := by positivity
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp
    (evolve_strong hn (fun k => (hp k).le) u y) _ (half_pos he)).exists
  rw [dist_comm,dist_eq_norm] at hk
  have a := (uvState_fixed_time cut hn hr z (hp k)).norm.mul_const ‖y‖
  rw [norm_zero,zero_mul] at a
  filter_upwards [z.eventually (gt_mem_nhds radius_pos),
    a.eventually (gt_mem_nhds (half_pos he))] with i small h
  let x := uvState cut (hr i)
  let v := evolve hn (hp k).le y
  have f : ‖⟪x,v⟫_ℂ‖ < ε/2 := by
    unfold v
    rw [← evolve_symm]
    exact (norm_inner_le_norm _ _).trans_lt h
  have d : ‖⟪x,y-v⟫_ℂ‖ < ε/2 :=
    (norm_inner_le_norm _ _).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) (uvState_bound cut cap (hr i) small.le)).trans_lt hk)
  rw [dist_zero_right]
  change ‖⟪x,y⟫_ℂ‖ < ε
  rw [← sub_add_cancel y v,inner_add_right]
  exact (norm_add_le _ _).trans_lt (by linarith)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.uvState_weak
#print axioms Foundations.Substitutions.WilsonTick.uvState_displacement
