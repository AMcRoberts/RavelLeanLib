import Foundations.Substitutions.WilsonTick.RavelTraceCarrier

/-! # Polynomial growth of the Wilson time spectral measure from the trace cap -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Set Filter
noncomputable section
variable {ρ : Measure ℝ}

theorem energy_polynomial_cap_scaled {M : ℝ}
    (cap : ∀ t, 0 < t → t ≤ traceRadius → zoomWeight t * energyRead ρ t ≤ M)
    {D : ℝ} (hD : 1 ≤ D) :
    energyRead ρ (traceRadius/D) ≤ M * D^8 / traceRadius^8 := by
  have dp : 0 < D := zero_lt_one.trans_le hD
  have hp := radius_pos
  have ht := div_pos hp dp
  have fit := div_le_self hp.le hD
  have log : 1 ≤ Real.log (traceRadius/D)⁻¹ := by
    have e := Real.log_le_log (inv_pos.mpr hp) (inv_anti₀ ht fit)
    rw [Real.log_inv,traceRadius,Real.log_exp,neg_neg] at e
    exact e
  have c := cap _ ht fit
  have non : 0 ≤ energyRead ρ (traceRadius/D) := integral_nonneg fun _ => Real.exp_nonneg _
  have low : (traceRadius/D)^8 ≤ zoomWeight (traceRadius/D) :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ log)
  have e := (mul_le_mul_of_nonneg_right low non).trans c
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (traceRadius^8)] at e
  exact (le_div_iff₀ (by positivity)).mpr e

theorem trace_temperate_scaled {M : ℝ} [IsFiniteMeasureOnCompacts ρ] (cut : HasEnergyCutoffs ρ)
    (cap : ∀ t, 0 < t → t ≤ traceRadius → zoomWeight t * energyRead ρ t ≤ M) :
    ρ.HasTemperateGrowth := by
  let S := fun n : ℕ => {x : ℝ | (n:ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ (n:ℝ)+1}
  let f := fun E : ℝ => (1+‖E‖ : ℝ) ^ (-(10:ℕ) : ℝ)
  have cont : Continuous f := by
    simp only [f,Real.rpow_neg (by positivity : 0 ≤ 1 + ‖(_ : ℝ)‖),Real.rpow_natCast]
    apply Continuous.inv₀ (by fun_prop)
    intro E
    exact pow_ne_zero 10 (by positivity : (1:ℝ)+‖E‖ ≠ 0)
  have cover : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro E
    exact mem_iUnion.mpr ⟨⌊‖E‖⌋₊,Nat.floor_le (norm_nonneg _),(Nat.lt_floor_add_one _).le⟩
  have hi (n : ℕ) : IntegrableOn f (S n) ρ := by
    apply (cont.continuousOn.integrableOn_compact (μ := ρ) (isCompact_Icc (a := -((n:ℝ)+1))
      (b := (n:ℝ)+1))).mono_set
    intro E h
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using h.2)
  refine ⟨10,?_⟩
  change Integrable f ρ
  rw [← integrableOn_univ,← cover]
  apply integrableOn_iUnion_of_summable_integral_norm hi
  have hsum : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa only [Real.rpow_two,abs_of_nonneg (by positivity : 0 ≤ ((_ : ℕ):ℝ)+1)]
      using (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    _ (hsum.mul_left (M * Real.exp traceRadius / traceRadius^8))
  intro n
  let D := (n:ℝ)+1
  have dp : 0 < D := by unfold D; positivity
  have hp := radius_pos
  have a := energyRead_integrable cut (div_pos hp dp)
  let K := Real.exp traceRadius / D^10
  have kp : 0 < K := by unfold K; positivity
  have le : (∫ E in S n, ‖f E‖ ∂ρ) ≤ K * energyRead ρ (traceRadius/D) := by
    unfold energyRead
    rw [← integral_const_mul]
    apply le_trans _ (setIntegral_le_integral (s := S n) (a.const_mul K)
      (Eventually.of_forall fun _ => mul_nonneg kp.le (Real.exp_pos _).le))
    have ms : MeasurableSet (S n) :=
      (isClosed_le continuous_const continuous_norm |>.inter
        (isClosed_le continuous_norm continuous_const)).measurableSet
    apply setIntegral_mono_on (hi n).norm (a.const_mul K).integrableOn ms
    intro E h
    have sm : E ≤ D := (le_abs_self E).trans (by simpa only [Real.norm_eq_abs] using h.2)
    have q := mul_le_mul_of_nonneg_left sm (div_pos hp dp).le
    rw [div_mul_cancel₀ _ dp.ne'] at q
    have u : 1 ≤ Real.exp traceRadius * Real.exp (-(traceRadius/D)*E) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith
    have l : D ≤ 1+‖E‖ := by unfold D; linarith [h.1]
    unfold f K
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div,← one_div]
    exact div_le_div₀ (by positivity) u (by positivity) (pow_le_pow_left₀ dp.le l 10)
  apply le.trans
  apply (mul_le_mul_of_nonneg_left (energy_polynomial_cap_scaled cap
    (show 1 ≤ D by unfold D; simp)) kp.le).trans_eq
  change Real.exp traceRadius / D^10 * (M*D^8/traceRadius^8) =
    M * Real.exp traceRadius / traceRadius^8 * (1/D^2)
  field_simp
  <;> ring

theorem energy_polynomial_cap (cap : TraceControlled ρ)
    {D : ℝ} (hD : 1 ≤ D) :
    energyRead ρ (traceRadius/D) ≤ D^8 / traceRadius^8 := by
  simpa only [one_mul] using energy_polynomial_cap_scaled (M := 1) cap hD

theorem trace_temperate [IsFiniteMeasureOnCompacts ρ] (cut : HasEnergyCutoffs ρ)
    (cap : TraceControlled ρ) : ρ.HasTemperateGrowth :=
  trace_temperate_scaled (M := 1) cut cap

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.trace_temperate
