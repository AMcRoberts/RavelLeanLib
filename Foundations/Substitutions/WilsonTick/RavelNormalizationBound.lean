import Foundations.Substitutions.WilsonTick.RavelUniformSignal

/-! # The trace normalization grows at most as the fourth power of inverse mesh -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module Topology
noncomputable section

variable {g : GaugeGroup} {slope : ℝ}

private theorem first_weight {D : ℝ} (hd : 9 ≤ D) :
    Real.log D ^ 2 ≤ D^8 * zoomWeight (3/D) := by
  have dp : 0 < D := by linarith
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 3^2)
    (by linarith : (3:ℝ)^2 ≤ D)
  rw [Real.log_pow] at h
  norm_num at h
  have b : Real.log D ≤ 2 * Real.log (3/D)⁻¹ := by
    rw [inv_div, Real.log_div dp.ne' (by norm_num)]
    linarith
  rw [zoomWeight,← mul_assoc,← mul_pow,mul_div_cancel₀ _ dp.ne']
  have l := Real.log_pos (by linarith : 1 < D)
  nlinarith [pow_le_pow_left₀ l.le b 2,sq_nonneg (Real.log (3/D)⁻¹)]

theorem microscopic_lower (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∀ p,
      c ≤ ((N:ℝ)+2)^8 * zoomWeight (3/((N:ℝ)+2)) * ravelTwoPoint g slope N p 3 := by
  obtain ⟨c,hc,_,_,b⟩ := uniform_signal hg hs
  refine ⟨c/slope^2,by positivity,?_⟩
  filter_upwards [b,eventually_ge_atTop (7:ℕ)] with N h hn p
  have e : c ≤ (slope * Real.log ((N:ℝ)+2))^2 * ravelTwoPoint g slope N p 3 := (h p).1
  have pp := pos_of_mul_pos_right (hc.trans_le e) (sq_nonneg _)
  rw [mul_pow] at e
  have hd : 9 ≤ (N:ℝ)+2 := by exact_mod_cast (show 9 ≤ N+2 by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right (first_weight hd) pp.le)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem normalization_upper (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K > 0, ∀ᶠ N : ℕ in atTop, traceNormalization g slope N ^ 2 ≤ K * ((N:ℝ)+2)^8 := by
  obtain ⟨c,hc,base⟩ := microscopic_lower hg hs
  have lim : Tendsto (fun i : ℕ => 3 / ((i:ℝ)+2)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨c⁻¹,by positivity,?_⟩
  filter_upwards [base,envelope_exact hg hs,lim.eventually (gt_mem_nhds radius_pos)] with N h cap small
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have idx : oddScale (3/D) N = 1 := by
    change ⌊3/D * D / 2⌋₊ = 1
    rw [div_mul_cancel₀ _ dp.ne']
    norm_num
  have a := cap.1 0 (3/D) (by positivity) small.le idx.ge
  rw [ravelTraceSample,idx,show 2*1+1 = (3:ℕ) from rfl] at a
  have b := mul_le_mul_of_nonneg_left (h 0) (sq_nonneg (traceNormalization g slope N))
  have e := mul_le_mul_of_nonneg_left a (pow_nonneg dp.le 8)
  rw [le_inv_mul_iff₀ hc]
  unfold D at e a
  linarith

/-- The physical target admits insertion normalization by the actual
envelope within the polynomial budget used by local curvature recovery. -/
theorem normalization_budget (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop, traceNormalization g slope N ^ 2 ≤ ((N:ℝ)+2)^9 := by
  obtain ⟨K,_,b⟩ := normalization_upper hg hs
  filter_upwards [b,tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with N h hn
  rw [show (9:ℕ) = 8+1 by decide,pow_succ' ((N:ℝ)+2) 8]
  exact h.trans (mul_le_mul_of_nonneg_right (show K ≤ (N:ℝ)+2 by change K ≤ (N:ℝ) at hn; linarith) (by positivity))

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.normalization_upper
#print axioms Foundations.Substitutions.WilsonTick.normalization_budget
