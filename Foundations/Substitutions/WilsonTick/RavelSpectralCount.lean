import Foundations.Substitutions.WilsonTick.RavelSpectralTrace

/-!
# Spectral counting at any order, and the measure (Laplace–Stieltjes) form

* `abelian_log_law_pow`: if `ρ E · log² E / E^k → B` (`k ≥ 1`, `ρ` locally bounded), then
  `r^(k+1) · log²(1/r) · ∫ e^{-rE} ρ(E) dE → k! · B`.
-/

namespace Foundations.Substitutions.WilsonTick

open Filter Topology Real MeasureTheory Set

noncomputable section

variable (k : ℕ)

theorem integrableOn_exp_neg_mul_pow :
    IntegrableOn (fun s : ℝ => exp (-s) * s ^ k) (Ioi 0) := by
  refine (GammaIntegral_convergent (s := k + 1) (by positivity)).congr_fun (fun s _ => ?_)
    measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]

theorem integral_exp_neg_mul_pow : ∫ s in Ioi (0:ℝ), exp (-s) * s ^ k = (k.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (s := k + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [add_sub_cancel_right, Real.rpow_natCast]

/-- Change of variables `E = s / r`. -/
theorem spectral_rescale_pow (ρ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ (k + 1) * Real.log r⁻¹ ^ 2 * ∫ E in Ioi 0, exp (-(r * E)) * ρ E =
      ∫ s in Ioi 0, exp (-s) * (r ^ k * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)) := by
  have h := integral_comp_mul_left_Ioi (fun E => exp (-(r * E)) * ρ E) 0 (inv_pos.mpr hr)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  have h2 : ∀ s : ℝ, exp (-(r * (r⁻¹ * s))) * ρ (r⁻¹ * s) = exp (-s) * ρ (r⁻¹ * s) := fun s => by
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simp_rw [h2] at h
  have h3 : ∀ s : ℝ, exp (-s) * (r ^ k * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)) =
      (r ^ k * Real.log r⁻¹ ^ 2) * (exp (-s) * ρ (r⁻¹ * s)) := fun s => by ring
  simp_rw [h3]
  rw [integral_const_mul, h]
  ring

/-- **Abelian lemma: spectral counting gives the logarithmic trace law.** -/
theorem abelian_log_law_pow (hk : 0 < k) (ρ : ℝ → ℝ) (hρ : Measurable ρ)
    (hloc : ∀ T, ∃ K, ∀ E, 0 < E → E ≤ T → |ρ E| ≤ K)
    {B : ℝ} (hasym : Tendsto (fun E => ρ E * Real.log E ^ 2 / E ^ k) atTop (𝓝 B)) :
    Tendsto (fun r : ℝ => r ^ (k + 1) * Real.log r⁻¹ ^ 2 * ∫ E in Ioi 0, exp (-(r * E)) * ρ E)
      (𝓝[>] 0) (𝓝 ((k.factorial : ℝ) * B)) := by
  -- high-energy bound
  set M := ‖B‖ + 1 with hM
  have hev := hasym.norm.eventually (gt_mem_nhds (lt_add_one ‖B‖))
  obtain ⟨E1, hE1⟩ := eventually_atTop.mp hev
  set E0 := max E1 (exp 1) with hE0
  have hE0pos : 0 < E0 := lt_of_lt_of_le (exp_pos 1) (le_max_right _ _)
  obtain ⟨K, hK⟩ := hloc E0
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK E0 hE0pos le_rfl)
  have hM0 : 0 < M := by positivity
  have hhigh : ∀ E, E0 < E → |ρ E| ≤ M * E ^ k / Real.log E ^ 2 ∧ 1 ≤ Real.log E := by
    intro E hE
    have hEpos : 0 < E := lt_trans hE0pos hE
    have hlog1 : 1 ≤ Real.log E := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (exp_pos 1) (le_trans (le_max_right _ _) hE.le)
    refine ⟨?_, hlog1⟩
    have h := hE1 E (le_trans (le_max_left _ _) hE.le)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (Real.log E)),
      abs_of_pos (pow_pos hEpos k), div_lt_iff₀ (pow_pos hEpos k)] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- small-r conditions
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < 1 ∧ Real.log r ^ 2 * r ^ ((k:ℝ) / 2) ≤ 1 := by
    have h1 : Tendsto (fun r : ℝ => (Real.log r * r ^ ((k:ℝ) / 4)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero (r := (k:ℝ) / 4) (by have : (0:ℝ) < k := Nat.cast_pos.mpr hk; positivity)).pow 2
    have h2 := h1.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
    have h3 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [h2, h3, self_mem_nhdsWithin] with r hr2 hr1 hr0
    refine ⟨hr0, hr1, ?_⟩
    have : (Real.log r * r ^ ((k:ℝ) / 4)) ^ 2 = Real.log r ^ 2 * r ^ ((k:ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ ((k:ℝ) / 4)), ← Real.rpow_mul (le_of_lt hr0)]
      congr 2; push_cast; ring
    linarith
  -- the pointwise bound
  have hbound : ∀ r, 0 < r → r < 1 → Real.log r ^ 2 * r ^ ((k:ℝ) / 2) ≤ 1 → ∀ s, 0 < s →
      |r ^ k * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)| ≤ (K + M) + 4 * M * s ^ k := by
    intro r hr0 hr1 hrl s hs
    set L := Real.log r⁻¹ with hL
    have hLpos : 0 < L := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩)
    have hLr : L ^ 2 = Real.log r ^ 2 := by rw [hL, Real.log_inv, neg_sq]
    have hr7 : r ^ k ≤ r ^ ((k:ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    have hr7L : r ^ k * L ^ 2 ≤ 1 := by
      rw [hLr]; nlinarith [sq_nonneg (Real.log r), pow_pos hr0 k]
    set E := r⁻¹ * s with hEdef
    have hEpos : 0 < E := by positivity
    have hrE : r ^ k * E ^ k = s ^ k := by
      rw [hEdef, ← mul_pow, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ k * L ^ 2)]
    rcases le_or_gt E E0 with hE | hE
    · have := hK E hEpos hE
      have : r ^ k * L ^ 2 * |ρ E| ≤ 1 * K :=
        mul_le_mul hr7L this (abs_nonneg _) zero_le_one
      nlinarith [pow_pos hs k]
    · obtain ⟨hρE, hlogE⟩ := hhigh E hE
      have hlogpos : 0 < Real.log E := by linarith
      have hstep : r ^ k * L ^ 2 * |ρ E| ≤ M * s ^ k * (L ^ 2 / Real.log E ^ 2) := by
        calc r ^ k * L ^ 2 * |ρ E| ≤ r ^ k * L ^ 2 * (M * E ^ k / Real.log E ^ 2) :=
              mul_le_mul_of_nonneg_left hρE (by positivity)
          _ = M * (r ^ k * E ^ k) * (L ^ 2 / Real.log E ^ 2) := by ring
          _ = M * s ^ k * (L ^ 2 / Real.log E ^ 2) := by rw [hrE]
      have hlogE_eq : Real.log E = L + Real.log s := by
        rw [hEdef, Real.log_mul (inv_ne_zero hr0.ne') hs.ne']
      rcases le_or_gt (r ^ (1/2 : ℝ)) s with hs2 | hs2
      · -- log E ≥ L / 2
        have hlogs : -(L / 2) ≤ Real.log s := by
          have := Real.log_le_log (by positivity) hs2
          rw [Real.log_rpow hr0] at this
          have hLv : L = -Real.log r := by rw [hL, Real.log_inv]
          linarith
        have hratio : L ^ 2 / Real.log E ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]
          have : L / 2 ≤ Real.log E := by rw [hlogE_eq]; linarith
          nlinarith
        have : M * s ^ k * (L ^ 2 / Real.log E ^ 2) ≤ M * s ^ k * 4 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        nlinarith
      · -- s small: s^7 L² ≤ r^{7/2} L² ≤ 1
        have hratio : L ^ 2 / Real.log E ^ 2 ≤ L ^ 2 := by
          apply div_le_self (sq_nonneg _)
          nlinarith
        have hs7 : s ^ k ≤ r ^ ((k:ℝ) / 2) := by
          have h' : s ^ k ≤ (r ^ (1/2 : ℝ)) ^ k := pow_le_pow_left₀ hs.le hs2.le k
          rw [← Real.rpow_natCast (r ^ (1/2 : ℝ)), ← Real.rpow_mul hr0.le] at h'
          rw [show (1/2:ℝ) * k = k / 2 by ring] at h'
          exact h'
        have h1 : s ^ k * L ^ 2 ≤ 1 := by
          rw [hLr]
          nlinarith [sq_nonneg (Real.log r)]
        have : M * s ^ k * (L ^ 2 / Real.log E ^ 2) ≤ M * (s ^ k * L ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by positivity)) hM0.le
        nlinarith [pow_pos hs k]
  -- pointwise limit
  have hlim : ∀ s, 0 < s → Tendsto (fun r => r ^ k * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)) (𝓝[>] 0)
      (𝓝 (s ^ k * B)) := by
    intro s hs
    have hE : Tendsto (fun r : ℝ => r⁻¹ * s) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.atTop_mul_const hs
    have h1 := hasym.comp hE
    have hL : Tendsto (fun r : ℝ => Real.log r⁻¹) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun r : ℝ => Real.log r⁻¹ / Real.log (r⁻¹ * s)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Tendsto (fun r : ℝ => Real.log s / (Real.log r⁻¹ + Real.log s)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ hL)
      have := (tendsto_const_nhds (x := (1:ℝ))).sub hc
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hL.eventually_gt_atTop (-Real.log s)] with r hr hr2
      have hr0 : (0:ℝ) < r := hr
      rw [Real.log_mul (inv_ne_zero hr0.ne') hs.ne']
      have : Real.log r⁻¹ + Real.log s ≠ 0 := by linarith
      have h' : Real.log s + Real.log r⁻¹ ≠ 0 := by linarith
      rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]
      ring
    have h3 := (tendsto_const_nhds (x := s ^ k)).mul (h1.mul (h2.pow 2))
    rw [one_pow, mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hE.eventually_gt_atTop 1] with r hr hE1
    have hr0 : (0:ℝ) < r := hr
    have hlog : Real.log (r⁻¹ * s) ≠ 0 := (Real.log_pos hE1).ne'
    have hEne : r⁻¹ * s ≠ 0 := by positivity
    simp only [Function.comp_apply]
    have hEr : (r⁻¹ * s) ^ k = s ^ k / r ^ k := by rw [mul_pow, inv_pow]; ring
    rw [hEr]
    field_simp
    have hlog' : Real.log (s / r) ≠ 0 := by rw [div_eq_inv_mul]; exact hlog
    field_simp
  -- dominated convergence
  have hDCT : Tendsto (fun r => ∫ s in Ioi 0, exp (-s) * (r ^ k * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)))
      (𝓝[>] 0) (𝓝 (∫ s in Ioi 0, exp (-s) * (s ^ k * B))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => exp (-s) * ((K + M) + 4 * M * s ^ k)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun r => ?_
      exact (measurable_exp.comp measurable_neg).aestronglyMeasurable.mul
        ((measurable_const.mul (hρ.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
    · filter_upwards [hsmall] with r ⟨hr0, hr1, hrl⟩
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s hs => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hbound r hr0 hr1 hrl s hs) (exp_pos _).le
    · have h1 := integrableOn_exp_neg'.const_mul (K + M)
      have h2 := (integrableOn_exp_neg_mul_pow k).const_mul (4 * M)
      have he : (fun s : ℝ => exp (-s) * ((K + M) + 4 * M * s ^ k)) =
          (fun s => (K + M) * exp (-s)) + (fun s => 4 * M * (exp (-s) * s ^ k)) := by
        funext s; simp only [Pi.add_apply]; ring
      rw [he]; exact h1.add h2
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun s hs => (hlim s hs).const_mul _
  have hval : ∫ s in Ioi 0, exp (-s) * (s ^ k * B) = (k.factorial : ℝ) * B := by
    have : ∀ s : ℝ, exp (-s) * (s ^ k * B) = (exp (-s) * s ^ k) * B := fun s => by ring
    simp_rw [this]
    rw [integral_mul_const, integral_exp_neg_mul_pow k]
  rw [hval] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (spectral_rescale_pow k ρ hr).symm

/-! ## The measure form (Laplace–Stieltjes) -/

theorem exp_tail {r : ℝ} (hr : 0 < r) (E : ℝ) :
    ENNReal.ofReal (exp (-r * E)) = ∫⁻ t in Ioi E, ENNReal.ofReal (r * exp (-r * t)) := by
  have hint : IntegrableOn (fun t => r * exp (-r * t)) (Ioi E) :=
    (exp_neg_integrableOn_Ioi E hr).const_mul r
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) E]
    field_simp
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t _ => by positivity

/-- **Laplace–Stieltjes by Tonelli.** -/
theorem laplace_stieltjes (ν : Measure ℝ) [SFinite ν] {r : ℝ} (hr : 0 < r) :
    ∫⁻ E in Ioi 0, ENNReal.ofReal (exp (-r * E)) ∂ν =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (r * exp (-r * t)) * ν (Ioo 0 t) := by
  set g : ℝ → ENNReal := fun t => ENNReal.ofReal (r * exp (-r * t)) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_exp.comp (measurable_const.mul measurable_id)))
  set F : ℝ → ℝ → ENNReal := fun E t => if E < t then g t else 0 with hF
  have hFm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (hgm.comp measurable_snd)
      measurable_const
  have h1 : ∀ E, ENNReal.ofReal (exp (-r * E)) = ∫⁻ t, F E t := fun E => by
    rw [exp_tail hr E, ← lintegral_indicator measurableSet_Ioi]
    congr 1
  have h2 : ∀ t, ∫⁻ E in Ioi 0, F E t ∂ν = g t * ν (Ioo 0 t) := fun t => by
    have : (fun E => F E t) = (Iio t).indicator (fun _ => g t) := by
      funext E; simp only [Set.indicator, mem_Iio, hF]
    rw [this, lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    congr 2
    ext E; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]; tauto
  simp_rw [h1]
  rw [lintegral_lintegral_swap hFm.aemeasurable]
  simp_rw [h2]
  rw [setLIntegral_eq_of_support_subset]
  intro t ht
  simp only [Function.mem_support, ne_eq] at ht
  by_contra hne
  apply ht
  have : Ioo (0:ℝ) t = ∅ := Ioo_eq_empty fun h => hne (lt_of_lt_of_le' h le_rfl |> fun h' => h')
  rw [this, measure_empty, mul_zero]

/-- **The trace law from spectral counting, measure form.** If the spectral measure `ν` (locally
finite) counts as `ν(0,t) · log² t / t^k → A`, then
`r^k · log²(1/r) · ∫ e^{-rE} dν(E) → k! · A`. -/
theorem stieltjes_log_law (ν : Measure ℝ) [IsFiniteMeasureOnCompacts ν] (hk : 0 < k) {A : ℝ}
    (hasym : Tendsto (fun t => (ν (Ioo 0 t)).toReal * Real.log t ^ 2 / t ^ k) atTop (𝓝 A)) :
    Tendsto (fun r : ℝ => r ^ k * Real.log r⁻¹ ^ 2 *
        (∫⁻ E in Ioi 0, ENNReal.ofReal (exp (-r * E)) ∂ν).toReal) (𝓝[>] 0)
      (𝓝 ((k.factorial : ℝ) * A)) := by
  set Fν : ℝ → ℝ := fun t => (ν (Ioo 0 t)).toReal with hFν
  have hfin : ∀ t, ν (Ioo 0 t) ≠ ⊤ := fun t =>
    (lt_of_le_of_lt (measure_mono Ioo_subset_Icc_self) isCompact_Icc.measure_lt_top).ne
  have hmono : Monotone Fν := fun a b hab =>
    ENNReal.toReal_mono (hfin b) (measure_mono (Ioo_subset_Ioo_right hab))
  have hnn : ∀ t, 0 ≤ Fν t := fun t => ENNReal.toReal_nonneg
  have hloc : ∀ T, ∃ K, ∀ E, 0 < E → E ≤ T → |Fν E| ≤ K := fun T =>
    ⟨Fν T, fun E _ hE => by rw [abs_of_nonneg (hnn E)]; exact hmono hE⟩
  have hmain := abelian_log_law_pow k hk Fν hmono.measurable hloc hasym
  -- growth bound for integrability
  have hev := hasym.norm.eventually (gt_mem_nhds (lt_add_one ‖A‖))
  obtain ⟨E1, hE1⟩ := eventually_atTop.mp hev
  set E0 := max E1 (exp 1)
  have hE0pos : 0 < E0 := lt_of_lt_of_le (exp_pos 1) (le_max_right _ _)
  set M := ‖A‖ + 1
  have hgrow : ∀ t, 0 < t → Fν t ≤ Fν E0 + M * t ^ k := by
    intro t ht
    rcases le_or_gt t E0 with h | h
    · have := hmono h; nlinarith [pow_pos ht k, norm_nonneg A]
    · have hlog1 : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (exp_pos 1) (le_trans (le_max_right _ _) h.le)
      have h' := hE1 t (le_trans (le_max_left _ _) h.le)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hnn t),
        abs_of_nonneg (sq_nonneg (Real.log t)), abs_of_pos (pow_pos ht k),
        div_lt_iff₀ (pow_pos ht k)] at h'
      have : Fν t ≤ Fν t * Real.log t ^ 2 := le_mul_of_one_le_right (hnn t) (by nlinarith)
      nlinarith [hnn E0]
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : (0:ℝ) < r := hr
  -- integrability of the Stieltjes integrand
  have hpowint : IntegrableOn (fun t : ℝ => exp (-r * t) * t ^ k) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ => exp (-s) * s ^ k) 0 hr0).mpr
      (by rw [mul_zero]; exact integrableOn_exp_neg_mul_pow k)
    refine IntegrableOn.congr_fun (f := fun x => (r ^ k)⁻¹ * (exp (-(r * x)) * (r * x) ^ k))
      (h.const_mul _) (fun t _ => ?_) measurableSet_Ioi
    show (r ^ k)⁻¹ * (exp (-(r * t)) * (r * t) ^ k) = exp (-r * t) * t ^ k
    rw [mul_pow, neg_mul]
    field_simp
  have hexpint : IntegrableOn (fun t : ℝ => exp (-r * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hr0
  have hint : IntegrableOn (fun t => r * exp (-r * t) * Fν t) (Ioi 0) := by
    refine Integrable.mono' (((hexpint.const_mul (r * Fν E0)).add (hpowint.const_mul (r * M))))
      ((measurable_const.mul (measurable_exp.comp (measurable_const.mul measurable_id))).mul
        hmono.measurable).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hnn t; positivity)]
    have := hgrow t ht
    have he : 0 < r * exp (-r * t) := by positivity
    calc r * exp (-r * t) * Fν t ≤ r * exp (-r * t) * (Fν E0 + M * t ^ k) :=
          mul_le_mul_of_nonneg_left this he.le
      _ = r * Fν E0 * exp (-r * t) + r * M * (exp (-r * t) * t ^ k) := by ring
  rw [laplace_stieltjes ν hr0]
  have hcongr : ∫⁻ t in Ioi 0, ENNReal.ofReal (r * exp (-r * t)) * ν (Ioo 0 t) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (r * exp (-r * t) * Fν t) := by
    refine lintegral_congr fun t => ?_
    symm
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ r * exp (-r * t))]
    show ENNReal.ofReal (r * exp (-r * t)) * ENNReal.ofReal ((ν (Ioo 0 t)).toReal) = _
    rw [ENNReal.ofReal_toReal (hfin t)]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint, ENNReal.toReal_ofReal]
  · have : ∀ t, r * exp (-r * t) * Fν t = r * (exp (-(r * t)) * Fν t) := fun t => by
      rw [neg_mul]; ring
    simp_rw [this]
    rw [integral_const_mul]
    ring
  · exact setIntegral_nonneg measurableSet_Ioi fun t _ => by have := hnn t; positivity
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t _ => by have := hnn t; positivity

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.abelian_log_law_pow
#print axioms Foundations.Substitutions.WilsonTick.stieltjes_log_law
