import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVTimeZero

/-! # Strong continuity at zero and recovery of the original trace from one vector -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

theorem evolve_limit (hn : ρ (Iio 0) = 0) (x : TraceSpace ρ)
    {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {r : I → ℝ} (pos : ∀ i, 0 ≤ r i) (lim : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => evolve hn (pos i) x) l (𝓝 x) := by
  let f := fun i E => ‖timeFactor (r i) E * x E - x E‖^2
  have e (i) : ‖evolve hn (pos i) x - x‖^2 = ∫ E, f i E ∂ρ := by
    rw [trace_norm_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (evolve hn (pos i) x) x,evolve_ae hn (pos i) x] with E a b
    rw [a,Pi.sub_apply,b]
  have u := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)
  have v : Tendsto (fun i => ∫ E, f i E ∂ρ) l (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun E => 4*‖x E‖^2) _ _
      (u.const_mul 4)
    · exact Eventually.of_forall fun E => by
        have c : Continuous (fun t : ℝ => ‖timeFactor t E*x E-x E‖^2) := by
          unfold timeFactor
          fun_prop
        have h := (c.tendsto 0).comp lim
        simp only [timeFactor,neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,
          sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h
        exact h
    · refine Eventually.of_forall fun i => ?_
      have a : Continuous (timeFactor (r i)) := by unfold timeFactor; fun_prop
      have b := Lp.aestronglyMeasurable x
      exact ((a.aestronglyMeasurable.mul b).sub b).norm.pow 2
    · refine Eventually.of_forall fun i => ?_
      filter_upwards [timeFactor_bound hn (pos i)] with E h
      unfold f
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have k := norm_sub_le (timeFactor (r i) E*x E) (x E)
      rw [norm_mul] at k
      have b := k.trans (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) h) _)
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) b 2]
  rw [integral_zero] at v
  have j := v.sqrt
  rw [Real.sqrt_zero] at j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact j.congr fun i => by rw [← e,Real.sqrt_sq (norm_nonneg _)]

theorem source_realization (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    ∃ hn : ρ (Iio 0) = 0, ∃ x : TraceSpace ρ,
      ‖x‖^2 = (∫ E, inverseMass E ∂ρ) ∧
      (∀ r : ℕ → ℝ, ∀ hr : ∀ i, 0 ≤ r i, Tendsto r atTop (𝓝 0) →
        Tendsto (fun i => evolve hn (hr i) x) atTop (𝓝 x)) ∧
      (∀ t : ℝ, ∀ tp : 0 < t, ∃! y, fourthPower (evolve hn tp.le x) y) ∧
      ∀ s t : ℝ, ∀ sp : 0 < s, ∀ tp : 0 < t, ∀ y z,
        fourthPower (evolve hn sp.le x) y → fourthPower (evolve hn tp.le x) z →
        ⟪y,z⟫_ℂ = (G (s+t) : ℂ) := by
  have h := critical_energy hg hs L R
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  refine ⟨hn,source h,source_norm h,fun _ pos lim => evolve_limit hn _ pos lim,?_,?_⟩
  · intro t tp
    exact ⟨_,source_trace h cut hn tp,fun _ eq => fourth_unique eq (source_trace h cut hn tp)⟩
  intro s t sp tp y z a b
  rw [fourth_unique a (source_trace h cut hn sp),fourth_unique b (source_trace h cut hn tp),
    traceState_gram,read _ (add_pos sp tp)]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.source_realization
