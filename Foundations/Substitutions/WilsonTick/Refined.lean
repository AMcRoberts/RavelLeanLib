import Foundations.Substitutions.WilsonTick.SlowMode

/-! The coupling comparison under refinement.

`Shared.cpl_cost` bounds the unmatched part of the shared-noise coupling by the sphere diameter:
`E ‖x - x'‖² ≤ ‖c - c'‖² M + 4 (1 - M)`. In the units relevant at running coupling,
`β ‖x - x'‖²`, the unmatched term is `4 β (1 - M)`, and `1 - M ≲ ‖s - s'‖/θ ∼ √(D/β)` for a scaled
mismatch `D = β ‖s - s'‖²`: it grows like `√β`. That comparison does not survive refinement.

Here the unmatched draws are kept near their own centers: on a residual density `0 ≤ r ≤ f_κ` of
mass `δ = 1 - M`, the radial tail (`cond_moment`) gives
`∫ κ v r dσ ≤ t δ + (2 + t) e^{-t/2} K` for every `t ≥ 0` (`resid_moment`).

* `cpl_cost_refined`: `E ‖x - x'‖² ≤ ‖c - c'‖² (M + 3δ) + (6/κ + 6/κ') (t δ + (2 + t) e^{-t/2} K)`.
* `pair_refined`: on the actual paired block with both staples `≥ θ`, in `β`-units,
  `β E ‖x - x'‖² ≤ (1 + 2δ) β ‖c - c'‖² + (12/θ) (t δ + (2 + t) e^{-t/2} K)` with
  `δ ≤ 8 K |log(|s'|/|s|)|`. Every constant is independent of the periodic volume `n` (only `n ≥ 2`
  enters), so the bound passes to `n → ∞` at fixed `β` before `β → ∞`.
* `pair_refined_scaled`: with `t = 2 log(1/d)` the radial term is `(24(1+K)/θ) d (1 + log(1/d))`,
  `d = 8KB/θ = 8K√(D/β)/θ → 0` at fixed scaled mismatch `D = βB²`.
* `small_staple`: `P_β(|s_e| < θ) ≤ |P|/(|P| - θ) (4 log(1/h(δ))/β + 24δ²)`, from the per-site
  normalized energy bound; no volume dependence.
* `price_lip`: the gauge-invariant face observable is Lipschitz in the link distances;
  `phase_bridge`: flat sectors with different holonomy have equal gauge-invariant face observables
  while their link coupling cost is the full holonomy mismatch.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Quaternion ENNReal Finset
open Foundations.Substitutions.WilsonTick.Bridge (S3 σ_univ_pos)
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (A K A_pos)
open scoped Real Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

/-- The centered radial variable `v = 1 - Re y`. -/
def vr (y : S3) : ℝ := 1 - (y : ℍ[ℝ]).re

lemma vr_cont : Continuous vr :=
  continuous_const.sub (Quaternion.continuous_re.comp continuous_subtype_val)

lemma unit_of (y : S3) : ‖(y : ℍ[ℝ])‖ = 1 := by simpa using y.2

lemma vr_nonneg (y : S3) : 0 ≤ vr y := by
  have h := norm_sub_one_sq (y : ℍ[ℝ]) (unit_of y)
  unfold vr; nlinarith [sq_nonneg ‖(y : ℍ[ℝ]) - 1‖]

lemma dist_vr (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (y : S3) : ‖c * (y : ℍ[ℝ]) - c‖ ^ 2 = 2 * vr y := by
  rw [show c * (y : ℍ[ℝ]) - c = c * ((y : ℍ[ℝ]) - 1) by noncomm_ring, norm_mul, hc, one_mul,
    norm_sub_one_sq _ (unit_of y)]
  unfold vr; ring

/-- Pointwise tail inequality: `x ≤ t + (2 + t) e^{-t/2} e^{x/2}` for `x, t ≥ 0`. -/
lemma tail_pt {x t : ℝ} (_hx : 0 ≤ x) (ht : 0 ≤ t) :
    x ≤ t + (2 + t) * Real.exp (-(t / 2)) * Real.exp (x / 2) := by
  have hE : 0 ≤ (2 + t) * Real.exp (-(t / 2)) * Real.exp (x / 2) := by positivity
  rcases le_or_gt x t with h | h
  · linarith
  · have h1 : (2 + t) * Real.exp (-(t / 2)) * Real.exp (x / 2) = (2 + t) * Real.exp ((x - t) / 2) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp ((x - t) / 2)
    rw [h1]
    nlinarith

/-- The centered exponential moment: `∫ e^{κ v / 2} f_κ dσ ≤ K`. -/
lemma fc_moment {κ : ℝ} (hκ : 1 ≤ κ) :
    ∫ y, Real.exp (κ * vr y / 2) * fc κ y ∂σ ≤ K := by
  have h := cond_moment 1 (by simp) hκ
  simp only [inner_one] at h
  have hZ := Zc_pos hκ
  have e : ∫ y, Real.exp (κ * vr y / 2) * fc κ y ∂σ =
      (∫ x, Real.exp (κ * (1 - (x : ℍ[ℝ]).re) / 2) * Real.exp (κ * (x : ℍ[ℝ]).re) ∂σ) / Zc κ := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [fc, vr]; ring
  rw [e, div_le_iff₀ hZ]
  exact h

/-- **Residual moment**: for `0 ≤ r ≤ f_κ`, `∫ κ v r ≤ t ∫ r + (2 + t) e^{-t/2} K`. -/
theorem resid_moment {κ : ℝ} (hκ : 1 ≤ κ) {r : S3 → ℝ} (hr : Continuous r) (hr0 : ∀ y, 0 ≤ r y)
    (hrf : ∀ y, r y ≤ fc κ y) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y, κ * vr y * r y ∂σ ≤ t * ∫ y, r y ∂σ + (2 + t) * Real.exp (-(t / 2)) * K := by
  have hκ0 : 0 ≤ κ := by linarith
  have hpt : ∀ y, κ * vr y * r y ≤
      t * r y + (2 + t) * Real.exp (-(t / 2)) * (Real.exp (κ * vr y / 2) * fc κ y) := fun y => by
    have h := tail_pt (mul_nonneg hκ0 (vr_nonneg y)) ht
    have h1 : κ * vr y * r y ≤ (t + (2 + t) * Real.exp (-(t / 2)) * Real.exp (κ * vr y / 2)) * r y :=
      mul_le_mul_of_nonneg_right h (hr0 y)
    have h2 : Real.exp (κ * vr y / 2) * r y ≤ Real.exp (κ * vr y / 2) * fc κ y :=
      mul_le_mul_of_nonneg_left (hrf y) (Real.exp_pos _).le
    have h3 : 0 ≤ (2 + t) * Real.exp (-(t / 2)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hi1 : Integrable (fun y => κ * vr y * r y) σ :=
    integrable_cont ((continuous_const.mul vr_cont).mul hr)
  have hi2 : Integrable (fun y => Real.exp (κ * vr y / 2) * fc κ y) σ :=
    integrable_cont ((Real.continuous_exp.comp ((continuous_const.mul vr_cont).div_const _)).mul
      (fc_cont κ))
  calc ∫ y, κ * vr y * r y ∂σ
      ≤ ∫ y, (t * r y + (2 + t) * Real.exp (-(t / 2)) * (Real.exp (κ * vr y / 2) * fc κ y)) ∂σ :=
        integral_mono hi1 (((integrable_cont hr).const_mul t).add (hi2.const_mul _)) hpt
    _ = t * ∫ y, r y ∂σ + (2 + t) * Real.exp (-(t / 2)) *
          ∫ y, Real.exp (κ * vr y / 2) * fc κ y ∂σ := by
        rw [integral_add ((integrable_cont hr).const_mul t) (hi2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by
        have := fc_moment hκ
        have h3 : 0 ≤ (2 + t) * Real.exp (-(t / 2)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this h3]

/-! ### The refined coupling cost -/

lemma prod_split (μ ν : Measure S3) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F G : S3 → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (C : ℝ≥0∞) :
    ∫⁻ q, (F q.1 + C + G q.2) ∂(μ.prod ν) =
      ν Set.univ * ∫⁻ x, F x ∂μ + C * (μ Set.univ * ν Set.univ) + μ Set.univ * ∫⁻ y, G y ∂ν := by
  rw [lintegral_add_left (f := fun q : S3 × S3 => F q.1 + C) ((hF.comp measurable_fst).add measurable_const),
    lintegral_add_left (f := fun q : S3 × S3 => F q.1) (hF.comp measurable_fst), lintegral_const, ← Set.univ_prod_univ,
    Measure.prod_prod]
  have h1 : ∫⁻ q, F q.1 ∂(μ.prod ν) = ν Set.univ * ∫⁻ x, F x ∂μ := by
    rw [lintegral_prod (fun q : S3 × S3 => F q.1) (hF.comp measurable_fst).aemeasurable]
    simp only [lintegral_const]
    rw [lintegral_mul_const _ hF, mul_comm]
  have h2 : ∫⁻ q, G q.2 ∂(μ.prod ν) = μ Set.univ * ∫⁻ y, G y ∂ν := by
    rw [lintegral_prod (fun q : S3 × S3 => G q.2) (hG.comp measurable_snd).aemeasurable]
    simp only [lintegral_const]
    rw [mul_comm]
  rw [h1, h2]

lemma resid_lint (c : ℍ[ℝ]) (hc : ‖c‖ = 1) {r : S3 → ℝ} (hr : Continuous r) (hr0 : ∀ y, 0 ≤ r y) :
    ∫⁻ x, ENNReal.ofReal (3 * ‖(x : ℍ[ℝ]) - c‖ ^ 2) ∂((dens r).map (lmul c hc)) =
      ENNReal.ofReal (∫ y, 6 * vr y * r y ∂σ) := by
  have hm : Measurable fun x : S3 => ENNReal.ofReal (3 * ‖(x : ℍ[ℝ]) - c‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.mul ((continuous_subtype_val.sub continuous_const).norm.pow 2)).measurable)
  rw [lintegral_map hm (lmul_meas c hc), dens,
    lintegral_withDensity_eq_lintegral_mul σ (f := fun y => ENNReal.ofReal (r y))
      (ENNReal.measurable_ofReal.comp hr.measurable)
      (g := fun a => ENNReal.ofReal (3 * ‖((lmul c hc a : S3) : ℍ[ℝ]) - c‖ ^ 2)) (hm.comp (lmul_meas c hc)),
    ofReal_integral_eq_lintegral_ofReal (f := fun y => 6 * vr y * r y)
      (integrable_cont ((continuous_const.mul vr_cont).mul hr))
      (Filter.Eventually.of_forall fun y => by
        have := vr_nonneg y; have := hr0 y; dsimp only; positivity)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  have hv : ((lmul c hc y : S3) : ℍ[ℝ]) = c * y := rfl
  rw [hv, dist_vr c hc y, ← ENNReal.ofReal_mul (hr0 y)]
  congr 1; ring

/-- **Refined coupling cost**: the unmatched draws stay near their own centers,
`E ‖x - x'‖² ≤ ‖c - c'‖² (M + 3δ) + (6/κ) X + (6/κ') X`, `X = t δ + (2 + t) e^{-t/2} K`, `δ = 1 - M`. -/
theorem cpl_cost_refined {κ κ' : ℝ} (hκ : 1 ≤ κ) (hκ' : 1 ≤ κ') (c c' : ℍ[ℝ]) (hc : ‖c‖ = 1)
    (hc' : ‖c'‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂cpl κ κ' c c' hc hc' ≤
      ENNReal.ofReal (‖c - c'‖ ^ 2 * (Mm κ κ' + 3 * (1 - Mm κ κ')) +
        (6 / κ + 6 / κ') * (t * (1 - Mm κ κ') + (2 + t) * Real.exp (-(t / 2)) * K)) := by
  have hM := Mm_le hκ hκ'
  have hM0 := Mm_nonneg hκ hκ'
  have hκ0 : 0 < κ := by linarith
  have hκ0' : 0 < κ' := by linarith
  set δ := 1 - Mm κ κ' with hδ
  have hδ0 : 0 ≤ δ := by linarith
  set X := t * δ + (2 + t) * Real.exp (-(t / 2)) * K
  have : IsFiniteMeasure (dens fun y => fc κ y - mn κ κ' y) :=
    dens_finite (f := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont)
  have : IsFiniteMeasure (dens fun y => fc κ' y - mn κ κ' y) :=
    dens_finite (f := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont)
  set μ1 := (dens fun y => fc κ y - mn κ κ' y).map (lmul c hc)
  set μ2 := (dens fun y => fc κ' y - mn κ κ' y).map (lmul c' hc')
  have hmass1 : μ1 Set.univ = ENNReal.ofReal δ := by
    simp only [μ1]
    rw [Measure.map_apply (lmul_meas c hc) MeasurableSet.univ, Set.preimage_univ,
      dens_univ (f := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont) res_nonneg, res_mass hκ]
  have hmass2 : μ2 Set.univ = ENNReal.ofReal δ := by
    simp only [μ2]
    rw [Measure.map_apply (lmul_meas c' hc') MeasurableSet.univ, Set.preimage_univ,
      dens_univ (f := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont) res_nonneg',
      res_mass' hκ']
  -- residual moments
  have hX1 : ∫ y, 6 * vr y * (fc κ y - mn κ κ' y) ∂σ ≤ 6 / κ * X := by
    have h := resid_moment hκ (r := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont) res_nonneg
      (fun y => by have := le_min (fc_nonneg hκ y) (fc_nonneg hκ' y); unfold mn at *; linarith) ht
    rw [res_mass hκ] at h
    have e : ∫ y, 6 * vr y * (fc κ y - mn κ κ' y) ∂σ =
        6 / κ * ∫ y, κ * vr y * (fc κ y - mn κ κ' y) ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hX2 : ∫ y, 6 * vr y * (fc κ' y - mn κ κ' y) ∂σ ≤ 6 / κ' * X := by
    have h := resid_moment hκ' (r := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont) res_nonneg'
      (fun y => by have := le_min (fc_nonneg hκ y) (fc_nonneg hκ' y); unfold mn at *; linarith) ht
    rw [res_mass' hκ'] at h
    have e : ∫ y, 6 * vr y * (fc κ' y - mn κ κ' y) ∂σ =
        6 / κ' * ∫ y, κ' * vr y * (fc κ' y - mn κ κ' y) ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  -- the unmatched part
  have hpt : ∀ q : S3 × S3, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ≤
      ENNReal.ofReal (3 * ‖(q.1 : ℍ[ℝ]) - c‖ ^ 2) + ENNReal.ofReal (3 * ‖c - c'‖ ^ 2) +
        ENNReal.ofReal (3 * ‖(q.2 : ℍ[ℝ]) - c'‖ ^ 2) := fun q => by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have htri : ‖(q.1 : ℍ[ℝ]) - q.2‖ ≤ ‖(q.1 : ℍ[ℝ]) - c‖ + ‖c - c'‖ + ‖(q.2 : ℍ[ℝ]) - c'‖ := by
      have a1 := norm_sub_le_norm_sub_add_norm_sub (q.1 : ℍ[ℝ]) c q.2
      have a2 := norm_sub_le_norm_sub_add_norm_sub c c' (q.2 : ℍ[ℝ])
      rw [norm_sub_rev c' (q.2 : ℍ[ℝ])] at a2
      linarith
    nlinarith [norm_nonneg ((q.1 : ℍ[ℝ]) - q.2), norm_nonneg ((q.1 : ℍ[ℝ]) - c), norm_nonneg (c - c'),
      norm_nonneg ((q.2 : ℍ[ℝ]) - c'), sq_nonneg (‖(q.1 : ℍ[ℝ]) - c‖ - ‖c - c'‖),
      sq_nonneg (‖c - c'‖ - ‖(q.2 : ℍ[ℝ]) - c'‖), sq_nonneg (‖(q.1 : ℍ[ℝ]) - c‖ - ‖(q.2 : ℍ[ℝ]) - c'‖)]
  have hF : Measurable fun x : S3 => ENNReal.ofReal (3 * ‖(x : ℍ[ℝ]) - c‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.mul ((continuous_subtype_val.sub continuous_const).norm.pow 2)).measurable)
  have hG : Measurable fun x : S3 => ENNReal.ofReal (3 * ‖(x : ℍ[ℝ]) - c'‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.mul ((continuous_subtype_val.sub continuous_const).norm.pow 2)).measurable)
  have hun : ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂(μ1.prod μ2) ≤
      ENNReal.ofReal δ * ENNReal.ofReal (6 / κ * X) +
        ENNReal.ofReal (3 * ‖c - c'‖ ^ 2) * (ENNReal.ofReal δ * ENNReal.ofReal δ) +
        ENNReal.ofReal δ * ENNReal.ofReal (6 / κ' * X) := by
    refine (lintegral_mono hpt).trans ?_
    rw [prod_split μ1 μ2 hF hG, hmass1, hmass2]
    simp only [μ1, μ2]
    rw [resid_lint c hc (r := fun y => fc κ y - mn κ κ' y) ((fc_cont κ).sub mn_cont) res_nonneg,
      resid_lint c' hc' (r := fun y => fc κ' y - mn κ κ' y) ((fc_cont κ').sub mn_cont) res_nonneg']
    gcongr
  have hmeas : Measurable fun q : S3 × S3 => ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) := by
    apply ENNReal.measurable_ofReal.comp
    exact (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2).measurable
  unfold cpl
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_map hmeas (pair_meas c c' hc hc')]
  have h1 : ∫⁻ y, ENNReal.ofReal (‖((pair c c' hc hc' y).1 : ℍ[ℝ]) - (pair c c' hc hc' y).2‖ ^ 2)
      ∂dens (mn κ κ') = ENNReal.ofReal (‖c - c'‖ ^ 2) * ENNReal.ofReal (Mm κ κ') := by
    have : ∀ y, ‖((pair c c' hc hc' y).1 : ℍ[ℝ]) - (pair c c' hc hc' y).2‖ = ‖c - c'‖ :=
      fun y => shared_dist c c' y
    simp_rw [this]
    rw [lintegral_const, dens_univ mn_cont (fun y => le_min (fc_nonneg hκ y) (fc_nonneg hκ' y))]
    rfl
  rw [h1]
  have hX0 : 0 ≤ X := add_nonneg (mul_nonneg ht hδ0)
    (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (by have := K_ge; linarith))
  have a1 : 0 ≤ δ * (6 / κ * X) := mul_nonneg hδ0 (mul_nonneg (div_nonneg (by norm_num) hκ0.le) hX0)
  have a3 : 0 ≤ δ * (6 / κ' * X) := mul_nonneg hδ0 (mul_nonneg (div_nonneg (by norm_num) hκ0'.le) hX0)
  have a2 : 0 ≤ 3 * ‖c - c'‖ ^ 2 * (δ * δ) := mul_nonneg (by positivity) (mul_self_nonneg δ)
  have b1 : 0 ≤ 6 / κ * X + 3 * ‖c - c'‖ ^ 2 * δ + 6 / κ' * X :=
    add_nonneg (add_nonneg (mul_nonneg (div_nonneg (by norm_num) hκ0.le) hX0)
      (mul_nonneg (by positivity) hδ0)) (mul_nonneg (div_nonneg (by norm_num) hκ0'.le) hX0)
  have hres : ENNReal.ofReal δ⁻¹ *
      (ENNReal.ofReal δ * ENNReal.ofReal (6 / κ * X) +
        ENNReal.ofReal (3 * ‖c - c'‖ ^ 2) * (ENNReal.ofReal δ * ENNReal.ofReal δ) +
        ENNReal.ofReal δ * ENNReal.ofReal (6 / κ' * X)) ≤
      ENNReal.ofReal (6 / κ * X + 3 * ‖c - c'‖ ^ 2 * δ + 6 / κ' * X) := by
    rcases eq_or_lt_of_le hδ0 with h0 | hpos
    · rw [← h0]; simp
    · rw [← ENNReal.ofReal_mul hδ0, ← ENNReal.ofReal_mul hδ0, ← ENNReal.ofReal_mul hδ0,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add a1 a2,
        ← ENNReal.ofReal_add (add_nonneg a1 a2) a3,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ0)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  calc ENNReal.ofReal (‖c - c'‖ ^ 2) * ENNReal.ofReal (Mm κ κ') +
        ENNReal.ofReal δ⁻¹ * ∫⁻ q, ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂(μ1.prod μ2)
      ≤ ENNReal.ofReal (‖c - c'‖ ^ 2) * ENNReal.ofReal (Mm κ κ') +
          ENNReal.ofReal (6 / κ * X + 3 * ‖c - c'‖ ^ 2 * δ + 6 / κ' * X) := by
        gcongr
        exact (mul_le_mul' le_rfl hun).trans hres
    _ = _ := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hM0) b1]
        congr 1; ring

/-! ### The actual paired block, in `β`-units -/

variable {n : YM.Lattice.Side}

/-- **Refined paired coupling** on the actual block: with both staples `≥ θ`, `βθ ≥ 1`,
`B = ‖s - s'‖`, `d = 8 K B / θ` and any `t ≥ 0`,
`β E ‖x - x'‖² ≤ (4 β B² / θ²)(1 + 2d) + (12/θ)(t d + (2 + t) e^{-t/2} K)`. -/
theorem pair_refined (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n)
    (e : YM.Lattice.Edge (YM.Lattice.Site n)) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖) {t : ℝ} (ht : 0 ≤ t) :
    ∃ γ : Measure (S3 × S3),
      γ.map Prod.fst = law (β * ‖sq U e‖) (cq e U) (cq_norm e U (norm_pos_iff.mp (by linarith))) ∧
      γ.map Prod.snd = law (β * ‖sq U' e‖) (cq e U') (cq_norm e U' (norm_pos_iff.mp (by linarith))) ∧
      ∫⁻ q, ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (4 * β * ‖sq U e - sq U' e‖ ^ 2 / θ ^ 2 *
            (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
          12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K)) := by
  have hs0 : 0 < ‖sq U e‖ := by linarith
  have hs0' : 0 < ‖sq U' e‖ := by linarith
  have hκ : 1 ≤ β * ‖sq U e‖ := hβθ.trans (by gcongr)
  have hκ' : 1 ≤ β * ‖sq U' e‖ := hβθ.trans (by gcongr)
  refine ⟨cpl _ _ _ _ _ _, cpl_fst hκ hκ' _ _ _ _, cpl_snd hκ hκ' _ _ _ _, ?_⟩
  have hmeas : Measurable fun q : S3 × S3 => ENNReal.ofReal (‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) := by
    apply ENNReal.measurable_ofReal.comp
    exact (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2).measurable
  simp_rw [ENNReal.ofReal_mul hβ.le]
  rw [lintegral_const_mul _ hmeas]
  refine (mul_le_mul' le_rfl (cpl_cost_refined hκ hκ' _ _ _ _ ht)).trans ?_
  rw [← ENNReal.ofReal_mul hβ.le]
  apply ENNReal.ofReal_le_ofReal
  -- the real inequality
  set B := ‖sq U e - sq U' e‖
  set M := Mm (β * ‖sq U e‖) (β * ‖sq U' e‖)
  have hM := Mm_le hκ hκ'
  have hM0 := Mm_nonneg hκ hκ'
  have hK : 16 ≤ K := K_ge
  -- defect
  have hd := defect_le_abs hκ hκ'
  rw [show β * ‖sq U' e‖ / (β * ‖sq U e‖) = ‖sq U' e‖ / ‖sq U e‖ by field_simp] at hd
  have hl := log_ratio hθ hs hs'
  have hn : |‖sq U' e‖ - ‖sq U e‖| ≤ B := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
  have hδ : 1 - M ≤ 8 * K * B / θ := by
    have := hd.trans (mul_le_mul_of_nonneg_left (hl.trans (div_le_div_of_nonneg_right hn hθ.le))
      (by linarith))
    rw [mul_div_assoc]; exact this
  -- center
  have hc := center_mismatch (sq U e) (sq U' e) (norm_pos_iff.mp hs0) (norm_pos_iff.mp hs0')
  have hc2 : ‖cq e U - cq e U'‖ ^ 2 ≤ 4 * B ^ 2 / θ ^ 2 := by
    have h1 : ‖cq e U - cq e U'‖ ≤ 2 * B / θ :=
      hc.trans (div_le_div_of_nonneg_left (by positivity) hθ hs)
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [div_pow, mul_pow] at this; norm_num at this ⊢; linarith
  -- radial weights
  have hw : β * (6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖)) ≤ 12 / θ := by
    have e1 : β * (6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖)) = 6 / ‖sq U e‖ + 6 / ‖sq U' e‖ := by
      field_simp
    rw [e1]
    have a1 : 6 / ‖sq U e‖ ≤ 6 / θ := div_le_div_of_nonneg_left (by norm_num) hθ hs
    have a2 : 6 / ‖sq U' e‖ ≤ 6 / θ := div_le_div_of_nonneg_left (by norm_num) hθ hs'
    have : 12 / θ = 6 / θ + 6 / θ := by ring
    linarith
  set d := 8 * K * B / θ
  set E := Real.exp (-(t / 2))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hX : t * (1 - M) + (2 + t) * E * K ≤ t * d + (2 + t) * E * K := by
    have := mul_le_mul_of_nonneg_left hδ ht; linarith
  have hX0 : 0 ≤ t * (1 - M) + (2 + t) * E * K :=
    add_nonneg (mul_nonneg ht (by linarith)) (mul_nonneg (mul_nonneg (by linarith) hE) (by linarith))
  have t1 : β * (‖cq e U - cq e U'‖ ^ 2 * (M + 3 * (1 - M))) ≤ 4 * β * B ^ 2 / θ ^ 2 * (1 + 2 * d) := by
    have hm : M + 3 * (1 - M) ≤ 1 + 2 * d := by linarith
    have hm0 : 0 ≤ M + 3 * (1 - M) := by linarith
    calc β * (‖cq e U - cq e U'‖ ^ 2 * (M + 3 * (1 - M)))
        ≤ β * (4 * B ^ 2 / θ ^ 2 * (1 + 2 * d)) := by
          gcongr
      _ = _ := by ring
  have t2 : β * ((6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖)) * (t * (1 - M) + (2 + t) * E * K)) ≤
      12 / θ * (t * d + (2 + t) * E * K) := by
    calc β * ((6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖)) * (t * (1 - M) + (2 + t) * E * K))
        = (β * (6 / (β * ‖sq U e‖) + 6 / (β * ‖sq U' e‖))) * (t * (1 - M) + (2 + t) * E * K) := by ring
      _ ≤ 12 / θ * (t * d + (2 + t) * E * K) := by
          exact mul_le_mul hw hX hX0 (div_nonneg (by norm_num) hθ.le)
  rw [mul_add]
  linarith

/-- **Scaled form**: choosing `t = 2 log (1/d)` (for `0 < d ≤ 1`), the radial term becomes
`(24 (1 + K)/θ) d (1 + log (1/d))`, with `d = 8 K B / θ`. For a fixed scaled mismatch
`D = β B²` one has `d = 8 K √(D/β) / θ → 0` as `β → ∞`, so this term vanishes under refinement,
uniformly in the periodic volume. -/
theorem pair_refined_scaled (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n)
    (e : YM.Lattice.Edge (YM.Lattice.Site n)) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖)
    (hd0 : 0 < 8 * K * ‖sq U e - sq U' e‖ / θ) (hd1 : 8 * K * ‖sq U e - sq U' e‖ / θ ≤ 1) :
    ∃ γ : Measure (S3 × S3),
      γ.map Prod.fst = law (β * ‖sq U e‖) (cq e U) (cq_norm e U (norm_pos_iff.mp (by linarith))) ∧
      γ.map Prod.snd = law (β * ‖sq U' e‖) (cq e U') (cq_norm e U' (norm_pos_iff.mp (by linarith))) ∧
      ∫⁻ q, ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (4 * (β * ‖sq U e - sq U' e‖ ^ 2) / θ ^ 2 *
            (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
          24 * (1 + K) / θ * ((8 * K * ‖sq U e - sq U' e‖ / θ) *
            (1 + Real.log (1 / (8 * K * ‖sq U e - sq U' e‖ / θ))))) := by
  set d := 8 * K * ‖sq U e - sq U' e‖ / θ with hd
  have hl : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd0]; linarith)
  obtain ⟨γ, h1, h2, h3⟩ := pair_refined U U' e hβ hθ hβθ hs hs' (t := 2 * Real.log (1 / d))
    (by positivity)
  refine ⟨γ, h1, h2, h3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hE : Real.exp (-(2 * Real.log (1 / d) / 2)) = d := by
    rw [show -(2 * Real.log (1 / d) / 2) = Real.log d by
      rw [one_div, Real.log_inv]; ring, Real.exp_log hd0]
  rw [hE]
  have hK : 16 ≤ K := K_ge
  have key : 2 * Real.log (1 / d) * d + (2 + 2 * Real.log (1 / d)) * d * K ≤
      2 * (1 + K) * (d * (1 + Real.log (1 / d))) := by nlinarith [mul_nonneg hd0.le hl]
  have hθ' : 0 ≤ 12 / θ := div_nonneg (by norm_num) hθ.le
  have := mul_le_mul_of_nonneg_left key hθ'
  have e1 : 4 * β * ‖sq U e - sq U' e‖ ^ 2 / θ ^ 2 = 4 * (β * ‖sq U e - sq U' e‖ ^ 2) / θ ^ 2 := by ring
  rw [e1]
  have e2 : 12 / θ * (2 * (1 + K) * (d * (1 + Real.log (1 / d)))) =
      24 * (1 + K) / θ * (d * (1 + Real.log (1 / d))) := by ring
  linarith

/-! ### Gauge-invariant transfer and the flat-holonomy (selected-phase) sector -/

lemma re_le (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ := by
  have h := SU2.norm_sq_eq q
  rw [← Real.sqrt_sq (norm_nonneg q), h, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

lemma prod4_diff (a b c d a' b' c' d' : ℍ[ℝ]) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (ha' : ‖a'‖ = 1) (hb' : ‖b'‖ = 1) (hc' : ‖c'‖ = 1) :
    ‖a * b * c * d - a' * b' * c' * d'‖ ≤ ‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ + ‖d - d'‖ := by
  have e : a * b * c * d - a' * b' * c' * d' =
      (a - a') * b * c * d + a' * (b - b') * c * d + a' * b' * (c - c') * d + a' * b' * c' * (d - d') := by
    noncomm_ring
  rw [e]
  refine (norm_add₄_le).trans (le_of_eq ?_)
  simp only [norm_mul, hb, hc, hd, ha', hb', hc', mul_one, one_mul]

/-- **Gauge-invariant face observable is Lipschitz in the link distances**:
`|price(U_p) - price(U'_p)| ≤ Σ_k dlink(link p k) / √2`. -/
theorem price_lip (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n) (p : YM.Lattice.Face (YM.Lattice.Per n)) :
    |YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U p) -
        YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U' p)| ≤
      ∑ k, dlink U U' (flink p k) / √2 := by
  have h1 := face_price U p
  have h2 := face_price U' p
  rw [norm_sub_one_sq _ (fq_norm _ p)] at h1
  rw [norm_sub_one_sq _ (fq_norm _ p)] at h2
  have hre : |(fq U' p).re - (fq U p).re| ≤ ‖fq U p - fq U' p‖ := by
    rw [abs_sub_comm]
    have := re_le (fq U p - fq U' p)
    rwa [Quaternion.re_sub] at this
  have hprod : ‖fq U p - fq U' p‖ ≤ ∑ k, dq U U' p k := by
    unfold fq
    refine (prod4_diff _ _ _ _ _ _ _ _ (qread_norm _ _ _) (qread_norm _ _ _) (qread_norm _ _ _)
      (qread_norm _ _ _) (qread_norm _ _ _) (qread_norm _ _ _)).trans (le_of_eq ?_)
    rw [Fin.sum_univ_four]; rfl
  have hdq : ∑ k, dq U U' p k = ∑ k, dlink U U' (flink p k) / √2 :=
    Finset.sum_congr rfl fun k _ => dq_dlink U U' p k
  have : YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U p) -
      YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U' p) = (fq U' p).re - (fq U p).re := by
    linarith
  rw [this, ← hdq]
  exact hre.trans hprod

/-- **Selected-phase bridge at a link**: two configurations flat on the faces through `e` (e.g. two
commuting constant modes in different holonomy sectors) have identical gauge-invariant face
observables there, while the link coupling cost is the full center (holonomy) mismatch
`U_e = Ĉ_e`, `U'_e = Ĉ'_e`. The coupling distance is gauge-variant; the vacuum sector is read through
gauge-invariant observables. -/
theorem phase_bridge (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (U U' : YM.Wilson.Config YM.Next.Foundations.SUtwo n)
    (e : YM.Lattice.Edge (YM.Lattice.Site n)) (hP : (through e).Nonempty)
    (hflat : ∀ p ∈ through e, YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U p) = 0)
    (hflat' : ∀ p ∈ through e, YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U' p) = 0) :
    (∀ p ∈ through e, YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U p) =
      YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U' p)) ∧
    YM.Next.Foundations.SUtwo.mat (U e) - YM.Next.Foundations.SUtwo.mat (U' e) = ctr e U - ctr e U' := by
  obtain ⟨_, h1, h2⟩ := flat_pair hn hβ U U' e hP hflat hflat'
  exact ⟨fun p hp => by rw [hflat p hp, hflat' p hp], by rw [h1, h2]⟩

/-! ### The small-staple event, uniformly in the periodic volume -/

/-- The staple quaternion dominates the incident face total: `‖s_e‖ ≥ Σ_{p ∋ e} (1 - price_p)`. -/
lemma sq_ge (U : YM.Wilson.Config YM.Next.Foundations.SUtwo n) (e : YM.Lattice.Edge (YM.Lattice.Site n)) :
    ∑ p ∈ through e, (1 - YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U p)) ≤ ‖sq U e‖ := by
  have h := staple_event U e (through e) (pos e) fun p hp => pos_spec e p hp
  have h2 : ‖∑ p ∈ through e, staple U p (pos e p)‖ = √2 * ‖sq U e‖ := norm_stapleSum U e
  rw [h2, Bridge.repDim_two] at h
  exact le_of_mul_le_mul_left h (by positivity)

lemma card_edge : Fintype.card (YM.Lattice.Edge (YM.Lattice.Site n)) =
    4 * Fintype.card (YM.Lattice.Site n) := by
  rw [Fintype.card_prod, mul_comm]; rfl

lemma card_face : Fintype.card (YM.Lattice.Face (YM.Lattice.Per n)) =
    6 * Fintype.card (YM.Lattice.Site n) := by
  rw [Fintype.card_prod, mul_comm]; rfl

/-- **Small-staple event, volume-uniform**: for `β > 0`, `0 < θ < |P|` (`P` the faces through `e`)
and any Haar-ball radius `δ` with positive mass `h(δ)`,
`P_β(|s_e| < θ) ≤ |P| / (|P| - θ) · (4 log (1/h(δ)) / β + 24 δ²)`.
The right side does not depend on the periodic volume; it tends to `0` as `β → ∞` with `δ → 0`
slowly. -/
theorem small_staple {β : ℝ} (hβ : 0 < β) (e : YM.Lattice.Edge (YM.Lattice.Site n)) {θ : ℝ}
    (hθ : θ < (through e).card) {δ : ℝ}
    (hh : 0 < (YM.Next.Foundations.SUtwo.probHaar (hball YM.Next.Foundations.SUtwo δ)).toReal) :
    (∫ U, (if kap β e U < β * θ then 1 else 0) * YM.Wilson.bare β U ∂YM.Wilson.prior YM.Next.Foundations.SUtwo n) /
        YM.Wilson.partition YM.Next.Foundations.SUtwo n β ≤
      (through e).card / ((through e).card - θ) *
        (4 * Real.log (1 / (YM.Next.Foundations.SUtwo.probHaar (hball YM.Next.Foundations.SUtwo δ)).toReal) / β +
          24 * δ ^ 2) := by
  set P := through e
  set θ' : ℝ := P.card - θ
  have hθ' : 0 < θ' := by simp only [θ']; linarith
  have hZ := YM.Wilson.partition_pos (G := YM.Next.Foundations.SUtwo) (n := n) β
  have hpt : ∀ U : YM.Wilson.Config YM.Next.Foundations.SUtwo n,
      (if kap β e U < β * θ then (1 : ℝ) else 0) * YM.Wilson.bare β U ≤
      (if θ' ≤ ∑ p ∈ P, YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U p) then 1 else 0) *
        YM.Wilson.bare β U := fun U => by
    have hb := (YM.Wilson.bare_pos β U).le
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      rw [kap_eq] at h1
      have hs : ‖sq U e‖ < θ := lt_of_mul_lt_mul_left h1 hβ.le
      have hg := sq_ge U e
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hg
      simp only [θ'] at h2
      push Not at h2
      linarith
    · simpa using hb
    · exact le_rfl
  have hm1 : Measurable fun U : YM.Wilson.Config YM.Next.Foundations.SUtwo n =>
      (if kap β e U < β * θ then (1 : ℝ) else 0) * YM.Wilson.bare β U :=
    (Measurable.ite (measurableSet_lt (kap_cont β e).measurable measurable_const) measurable_const
      measurable_const).mul (YM.Wilson.measurable_bare β)
  have hm2 : Measurable fun U : YM.Wilson.Config YM.Next.Foundations.SUtwo n =>
      (if θ' ≤ ∑ p ∈ P, YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U p) then (1 : ℝ) else 0) *
        YM.Wilson.bare β U := by
    refine Measurable.mul ?_ (YM.Wilson.measurable_bare β)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const (Finset.measurable_sum _ fun p _ => by
      unfold YM.Lattice.faceValue; fun_prop)
  have hb1 : ∀ U : YM.Wilson.Config YM.Next.Foundations.SUtwo n, |YM.Wilson.bare β U| ≤ 1 := fun U => by
    rw [abs_of_pos (YM.Wilson.bare_pos β U)]; exact bare_le_one hβ.le U
  have hi1 := Integrable.of_bound (μ := YM.Wilson.prior YM.Next.Foundations.SUtwo n) hm1.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_mul]
      have := hb1 U
      calc |(if kap β e U < β * θ then (1 : ℝ) else 0)| * |YM.Wilson.bare β U| ≤ 1 * 1 := by
            gcongr; split_ifs <;> simp
        _ = 1 := by ring)
  have hi2 := Integrable.of_bound (μ := YM.Wilson.prior YM.Next.Foundations.SUtwo n) hm2.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_mul]
      have := hb1 U
      calc |(if θ' ≤ ∑ p ∈ P, YM.Next.Foundations.SUtwo.price (YM.Lattice.faceValue U p) then (1 : ℝ) else 0)| *
            |YM.Wilson.bare β U| ≤ 1 * 1 := by gcongr; split_ifs <;> simp
        _ = 1 := by ring)
  have hmono := integral_mono hi1 hi2 hpt
  have hmk := staple_markov (G := YM.Next.Foundations.SUtwo) (n := n) β P hθ'
  have heb := energy_bound (G := YM.Next.Foundations.SUtwo) (n := n) hβ hh
  rw [card_edge, card_face, Bridge.repDim_two] at heb
  set E := ∫ U, YM.Wilson.energy U * YM.Wilson.bare β U ∂YM.Wilson.prior YM.Next.Foundations.SUtwo n
  set N : ℝ := (Fintype.card (YM.Lattice.Site n) : ℝ)
  have hN : 0 < N := by simp only [N]; exact_mod_cast Fintype.card_pos
  set L := Real.log (1 / (YM.Next.Foundations.SUtwo.probHaar (hball YM.Next.Foundations.SUtwo δ)).toReal)
  have hEN : E / YM.Wilson.partition YM.Next.Foundations.SUtwo n β / N ≤ 4 * L / β + 24 * δ ^ 2 := by
    rw [div_le_iff₀ hN]
    push_cast at heb
    calc E / YM.Wilson.partition YM.Next.Foundations.SUtwo n β
        ≤ 4 * N * L / β + 6 * N * (8 * δ ^ 2 / 2) := heb
      _ = (4 * L / β + 24 * δ ^ 2) * N := by ring
  rw [div_le_iff₀ hZ]
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  calc ∫ U, (if kap β e U < β * θ then 1 else 0) * YM.Wilson.bare β U ∂YM.Wilson.prior YM.Next.Foundations.SUtwo n
      ≤ P.card * (E / N) / θ' := hmono.trans hmk
    _ = P.card / θ' * (E / YM.Wilson.partition YM.Next.Foundations.SUtwo n β / N) *
          YM.Wilson.partition YM.Next.Foundations.SUtwo n β := by field_simp
    _ ≤ P.card / θ' * (4 * L / β + 24 * δ ^ 2) * YM.Wilson.partition YM.Next.Foundations.SUtwo n β := by
        gcongr

end

end Foundations.Substitutions.WilsonTick.Orient
