import Foundations.Substitutions.WilsonTick.RavelCloverNativeCarrier

/-! # Positive integer times separate the entire Wilson trace space -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


open scoped ENNReal InnerProductSpace
variable {ρ : Measure ℝ}

private theorem signed_moments (hn : ρ (Iio 0) = 0) {f : ℝ → ℝ}
    (hf : Integrable f ρ)
    (zero : ∀ n : ℕ, (∫ E, Real.exp (-((n:ℝ)+1)*E) * f E ∂ρ) = 0) :
    f =ᵐ[ρ] 0 := by
  let g := fun E => |f E| + f E
  let h := fun E => |f E|
  have ig : Integrable g ρ := hf.abs.add hf
  have ih : Integrable h ρ := hf.abs
  have gp (E) : 0 ≤ g E := by unfold g; linarith [neg_le_abs (f E)]
  have hp (E) : 0 ≤ h E := abs_nonneg _
  let W := fun (a : ℝ → ℝ) E => ENNReal.ofReal (a E)
  have wm {a : ℝ → ℝ} (hi : Integrable a ρ) : AEMeasurable (W a) ρ := hi.aemeasurable.ennreal_ofReal
  have fin {a : ℝ → ℝ} (hi : Integrable a ρ) (p : ∀ E, 0 ≤ a E) :
      (∫⁻ E, W a E ∂ρ) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall p)).mp hi.2
  have supp {a : ℝ → ℝ} : ρ.withDensity (W a) (Iio 0) = 0 :=
    withDensity_absolutelyContinuous ρ _ hn
  have ae : ∀ᵐ E ∂ρ, 0 ≤ E := by rw [ae_iff]; simpa only [not_le] using! hn
  have cut {a : ℝ → ℝ} (hi : Integrable a ρ) (p : ∀ E, 0 ≤ a E) :
      HasEnergyCutoffs (ρ.withDensity (W a)) := by
    intro t ht
    rw [lintegral_withDensity_eq_lintegral_mul₀ (wm hi)
      (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-t*x)))).aemeasurable]
    apply lt_of_le_of_lt _ (fin hi p)
    apply lintegral_mono_ae
    filter_upwards [ae] with E he
    exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) he)))
  have val {a : ℝ → ℝ} (hi : Integrable a ρ) (p : ∀ E, 0 ≤ a E) (t : ℝ) :
      energyRead (ρ.withDensity (W a)) t = ∫ E, Real.exp (-t*E) * a E ∂ρ := by
    rw [energyRead,integral_withDensity_eq_integral_toReal_smul₀ (wm hi)
      (Eventually.of_forall fun E => ENNReal.ofReal_lt_top)]
    simp only [W,ENNReal.toReal_ofReal (p _),smul_eq_mul,mul_comm]
  have int {a : ℝ → ℝ} (hi : Integrable a ρ) (t : ℝ) (ht : 0 < t) :
      Integrable (fun E => Real.exp (-t*E) * a E) ρ := by
    refine hi.mono (((show Continuous (fun E : ℝ => Real.exp (-t*E)) by
      fun_prop).aestronglyMeasurable).mul hi.1) ?_
    filter_upwards [ae] with E he
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) he))
  have same : ρ.withDensity (W g) = ρ.withDensity (W h) := by
    apply CloverSplit.energy_ext (cut ig gp) (cut ih hp) supp supp
    intro n
    rw [val ig gp,val ih hp]
    unfold g h
    simp_rw [mul_add]
    rw [integral_add (int hf.abs _ (by positivity)) (int hf _ (by positivity)),zero n,add_zero]
  filter_upwards [(withDensity_eq_iff (wm ig) (wm ih) (fin ig gp).ne).mp same] with E e
  have q := congrArg ENNReal.toReal e
  simp only [W,ENNReal.toReal_ofReal (gp E),ENNReal.toReal_ofReal (hp E)] at q
  exact add_left_cancel (q.trans (add_zero (h E)).symm)


/-- A tail of the integer probes suffices. The offset may be chosen
arbitrarily far along the orbit before the vector is given. -/
theorem probe_zero (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    {a : ℝ} (ha : 0 < a) (x : TraceSpace ρ)
    (h : ∀ n : ℕ, inner ℂ (traceState cut
      (show 0 < (n:ℝ)+1+a by positivity)) x = 0) : x = 0 := by
  let f := fun E : ℝ => timeFactor a E * x E
  have prod {t : ℝ} (ht : 0 < t) :
      (fun E => inner ℂ (traceState cut ht E) (x E)) =ᵐ[ρ]
        fun E => timeFactor t E * x E := by
    filter_upwards [traceState_ae cut ht] with E e
    rw [e,RCLike.inner_apply,mul_comm]
    exact congrArg (· * x E) (Complex.conj_ofReal _)
  have fi : Integrable f ρ :=
    (L2.integrable_inner (traceState cut ha) x).congr (prod ha)
  have times (n : ℕ) :
      Integrable (fun E => timeFactor ((n:ℝ)+1) E * f E) ρ ∧
      (∫ E, timeFactor ((n:ℝ)+1) E * f E ∂ρ) = 0 := by
    have ht : 0 < (n:ℝ)+1+a := by positivity
    have eq := prod ht
    simp only [timeFactor_add ((n:ℝ)+1) a,mul_assoc] at eq
    refine ⟨(L2.integrable_inner (traceState cut ht) x).congr eq,?_⟩
    have hz := h n
    rw [L2.inner_def] at hz
    exact (integral_congr_ae eq).symm.trans hz
  have re : (fun E => (f E).re) =ᵐ[ρ] 0 := by
    apply signed_moments hn fi.re
    intro n
    have r := integral_re (times n).1
    rw [(times n).2] at r
    simpa only [timeFactor,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] using r
  have im : (fun E => (f E).im) =ᵐ[ρ] 0 := by
    apply signed_moments hn fi.im
    intro n
    have r := integral_im (times n).1
    rw [(times n).2] at r
    simpa only [timeFactor,RCLike.im_to_complex,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,Complex.zero_im] using r
  apply Lp.ext
  filter_upwards [re,im,Lp.coeFn_zero ℂ 2 ρ] with E hr hi hz
  rw [hz]
  have he : f E = 0 := Complex.ext hr hi
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

theorem probe_separates (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    {a : ℝ} (ha : 0 < a) {x y : TraceSpace ρ}
    (h : ∀ n : ℕ, inner ℂ (traceState cut (show 0 < (n:ℝ)+1+a by positivity)) x =
      inner ℂ (traceState cut (show 0 < (n:ℝ)+1+a by positivity)) y) : x = y := by
  apply sub_eq_zero.mp
  apply probe_zero hn cut ha
  intro n
  rw [inner_sub_right,h n,sub_self]

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.probe_separates
