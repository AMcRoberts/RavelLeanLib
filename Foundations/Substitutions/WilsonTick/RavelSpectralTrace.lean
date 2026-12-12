import Mathlib

/-!
# From spectral counting to the trace law (Abelian lemma)

The transfer operator of the reconstructed theory is a positive self-adjoint contraction
(`transferOp`), so a two-point function at physical distance `r` is a spectral (Källén–Lehmann)
integral `S r = ∫_{E>0} e^{-rE} ρ(E) dE`. The trace law is then a statement about how the spectral
density counts at high energy, the YM counterpart of Perron/Weyl counting on the PC side:

* `abelian_log_law`: if `ρ E · log² E / E⁷ → B` (and `ρ` is locally bounded), then
  `r⁸ · log²(1/r) · S r → 7! · B` as `r → 0⁺`.
-/

namespace Foundations.Substitutions.WilsonTick

open Filter Topology Real MeasureTheory Set

noncomputable section

theorem integrableOn_exp_neg_mul_pow_seven :
    IntegrableOn (fun s : ℝ => exp (-s) * s ^ 7) (Ioi 0) := by
  refine (GammaIntegral_convergent (s := 8) (by norm_num)).congr_fun (fun s hs => ?_) measurableSet_Ioi
  simp only
  rw [show (8:ℝ) - 1 = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem integrableOn_exp_neg' : IntegrableOn (fun s : ℝ => exp (-s)) (Ioi 0) := by
  refine (GammaIntegral_convergent (s := 1) (by norm_num)).congr_fun (fun s hs => ?_) measurableSet_Ioi
  simp

theorem integral_exp_neg_mul_pow_seven : ∫ s in Ioi (0:ℝ), exp (-s) * s ^ 7 = 5040 := by
  have h := Real.Gamma_eq_integral (s := 8) (by norm_num)
  have h8 : Real.Gamma 8 = 5040 := by
    have := Real.Gamma_nat_eq_factorial 7
    rw [show ((7:ℕ):ℝ) + 1 = 8 by norm_num] at this
    rw [this]; norm_num [Nat.factorial]
  rw [h8] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [show (8:ℝ) - 1 = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- Change of variables `E = s / r`. -/
theorem spectral_rescale (ρ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 8 * Real.log r⁻¹ ^ 2 * ∫ E in Ioi 0, exp (-(r * E)) * ρ E =
      ∫ s in Ioi 0, exp (-s) * (r ^ 7 * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)) := by
  have h := integral_comp_mul_left_Ioi (fun E => exp (-(r * E)) * ρ E) 0 (inv_pos.mpr hr)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  have h2 : ∀ s : ℝ, exp (-(r * (r⁻¹ * s))) * ρ (r⁻¹ * s) = exp (-s) * ρ (r⁻¹ * s) := fun s => by
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  simp_rw [h2] at h
  have h3 : ∀ s : ℝ, exp (-s) * (r ^ 7 * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)) =
      (r ^ 7 * Real.log r⁻¹ ^ 2) * (exp (-s) * ρ (r⁻¹ * s)) := fun s => by ring
  simp_rw [h3]
  rw [integral_const_mul, h]
  ring

/-- **Abelian lemma: spectral counting gives the logarithmic trace law.** -/
theorem abelian_log_law (ρ : ℝ → ℝ) (hρ : Measurable ρ)
    (hloc : ∀ T, ∃ K, ∀ E, 0 < E → E ≤ T → |ρ E| ≤ K)
    {B : ℝ} (hasym : Tendsto (fun E => ρ E * Real.log E ^ 2 / E ^ 7) atTop (𝓝 B)) :
    Tendsto (fun r : ℝ => r ^ 8 * Real.log r⁻¹ ^ 2 * ∫ E in Ioi 0, exp (-(r * E)) * ρ E)
      (𝓝[>] 0) (𝓝 (5040 * B)) := by
  -- high-energy bound
  set M := ‖B‖ + 1 with hM
  have hev := hasym.norm.eventually (gt_mem_nhds (lt_add_one ‖B‖))
  obtain ⟨E1, hE1⟩ := eventually_atTop.mp hev
  set E0 := max E1 (exp 1) with hE0
  have hE0pos : 0 < E0 := lt_of_lt_of_le (exp_pos 1) (le_max_right _ _)
  obtain ⟨K, hK⟩ := hloc E0
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK E0 hE0pos le_rfl)
  have hM0 : 0 < M := by positivity
  have hhigh : ∀ E, E0 < E → |ρ E| ≤ M * E ^ 7 / Real.log E ^ 2 ∧ 1 ≤ Real.log E := by
    intro E hE
    have hEpos : 0 < E := lt_trans hE0pos hE
    have hlog1 : 1 ≤ Real.log E := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (exp_pos 1) (le_trans (le_max_right _ _) hE.le)
    refine ⟨?_, hlog1⟩
    have h := hE1 E (le_trans (le_max_left _ _) hE.le)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (Real.log E)),
      abs_of_pos (pow_pos hEpos 7), div_lt_iff₀ (pow_pos hEpos 7)] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- small-r conditions
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < 1 ∧ Real.log r ^ 2 * r ^ (7/2 : ℝ) ≤ 1 := by
    have h1 : Tendsto (fun r : ℝ => (Real.log r * r ^ (7/4 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero (r := 7/4) (by norm_num)).pow 2
    have h2 := h1.eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
    have h3 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [h2, h3, self_mem_nhdsWithin] with r hr2 hr1 hr0
    refine ⟨hr0, hr1, ?_⟩
    have : (Real.log r * r ^ (7/4 : ℝ)) ^ 2 = Real.log r ^ 2 * r ^ (7/2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ (7/4 : ℝ)), ← Real.rpow_mul (le_of_lt hr0)]
      norm_num
    linarith
  -- the pointwise bound
  have hbound : ∀ r, 0 < r → r < 1 → Real.log r ^ 2 * r ^ (7/2 : ℝ) ≤ 1 → ∀ s, 0 < s →
      |r ^ 7 * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)| ≤ (K + M) + 4 * M * s ^ 7 := by
    intro r hr0 hr1 hrl s hs
    set L := Real.log r⁻¹ with hL
    have hLpos : 0 < L := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩)
    have hLr : L ^ 2 = Real.log r ^ 2 := by rw [hL, Real.log_inv, neg_sq]
    have hr7 : r ^ 7 ≤ r ^ (7/2 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by norm_num)
    have hr7L : r ^ 7 * L ^ 2 ≤ 1 := by
      rw [hLr]; nlinarith [sq_nonneg (Real.log r), pow_pos hr0 7]
    set E := r⁻¹ * s with hEdef
    have hEpos : 0 < E := by positivity
    have hrE : r ^ 7 * E ^ 7 = s ^ 7 := by
      rw [hEdef, ← mul_pow, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ 7 * L ^ 2)]
    rcases le_or_gt E E0 with hE | hE
    · have := hK E hEpos hE
      have : r ^ 7 * L ^ 2 * |ρ E| ≤ 1 * K :=
        mul_le_mul hr7L this (abs_nonneg _) zero_le_one
      nlinarith [pow_pos hs 7]
    · obtain ⟨hρE, hlogE⟩ := hhigh E hE
      have hlogpos : 0 < Real.log E := by linarith
      have hstep : r ^ 7 * L ^ 2 * |ρ E| ≤ M * s ^ 7 * (L ^ 2 / Real.log E ^ 2) := by
        calc r ^ 7 * L ^ 2 * |ρ E| ≤ r ^ 7 * L ^ 2 * (M * E ^ 7 / Real.log E ^ 2) :=
              mul_le_mul_of_nonneg_left hρE (by positivity)
          _ = M * (r ^ 7 * E ^ 7) * (L ^ 2 / Real.log E ^ 2) := by ring
          _ = M * s ^ 7 * (L ^ 2 / Real.log E ^ 2) := by rw [hrE]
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
        have : M * s ^ 7 * (L ^ 2 / Real.log E ^ 2) ≤ M * s ^ 7 * 4 :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        nlinarith
      · -- s small: s^7 L² ≤ r^{7/2} L² ≤ 1
        have hratio : L ^ 2 / Real.log E ^ 2 ≤ L ^ 2 := by
          apply div_le_self (sq_nonneg _)
          nlinarith
        have hs7 : s ^ 7 ≤ r ^ (7/2 : ℝ) := by
          have h' : s ^ 7 ≤ (r ^ (1/2 : ℝ)) ^ 7 := pow_le_pow_left₀ hs.le hs2.le 7
          rw [← Real.rpow_natCast (r ^ (1/2 : ℝ)), ← Real.rpow_mul hr0.le] at h'
          norm_num at h'
          exact h'
        have h1 : s ^ 7 * L ^ 2 ≤ 1 := by
          rw [hLr]
          nlinarith [sq_nonneg (Real.log r)]
        have : M * s ^ 7 * (L ^ 2 / Real.log E ^ 2) ≤ M * (s ^ 7 * L ^ 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by positivity)) hM0.le
        nlinarith [pow_pos hs 7]
  -- pointwise limit
  have hlim : ∀ s, 0 < s → Tendsto (fun r => r ^ 7 * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)) (𝓝[>] 0)
      (𝓝 (s ^ 7 * B)) := by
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
    have h3 := (tendsto_const_nhds (x := s ^ 7)).mul (h1.mul (h2.pow 2))
    rw [one_pow, mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hE.eventually_gt_atTop 1] with r hr hE1
    have hr0 : (0:ℝ) < r := hr
    have hlog : Real.log (r⁻¹ * s) ≠ 0 := (Real.log_pos hE1).ne'
    have hEne : r⁻¹ * s ≠ 0 := by positivity
    simp only [Function.comp_apply]
    have hEr : (r⁻¹ * s) ^ 7 = s ^ 7 / r ^ 7 := by rw [mul_pow, inv_pow]; ring
    rw [hEr]
    field_simp
    have hlog' : Real.log (s / r) ≠ 0 := by rw [div_eq_inv_mul]; exact hlog
    field_simp
  -- dominated convergence
  have hDCT : Tendsto (fun r => ∫ s in Ioi 0, exp (-s) * (r ^ 7 * Real.log r⁻¹ ^ 2 * ρ (r⁻¹ * s)))
      (𝓝[>] 0) (𝓝 (∫ s in Ioi 0, exp (-s) * (s ^ 7 * B))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => exp (-s) * ((K + M) + 4 * M * s ^ 7)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun r => ?_
      exact (measurable_exp.comp measurable_neg).aestronglyMeasurable.mul
        ((measurable_const.mul (hρ.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
    · filter_upwards [hsmall] with r ⟨hr0, hr1, hrl⟩
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun s hs => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hbound r hr0 hr1 hrl s hs) (exp_pos _).le
    · have h1 := integrableOn_exp_neg'.const_mul (K + M)
      have h2 := integrableOn_exp_neg_mul_pow_seven.const_mul (4 * M)
      have he : (fun s : ℝ => exp (-s) * ((K + M) + 4 * M * s ^ 7)) =
          (fun s => (K + M) * exp (-s)) + (fun s => 4 * M * (exp (-s) * s ^ 7)) := by
        funext s; simp only [Pi.add_apply]; ring
      rw [he]; exact h1.add h2
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun s hs => (hlim s hs).const_mul _
  have hval : ∫ s in Ioi 0, exp (-s) * (s ^ 7 * B) = 5040 * B := by
    have : ∀ s : ℝ, exp (-s) * (s ^ 7 * B) = (exp (-s) * s ^ 7) * B := fun s => by ring
    simp_rw [this]
    rw [integral_mul_const, integral_exp_neg_mul_pow_seven]
  rw [hval] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (spectral_rescale ρ hr).symm

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.abelian_log_law
