import Mathlib

/-! The SU(2) one-link radial estimate.

Conditional on its staple `S`, an SU(2) link `U` (a unit quaternion) has weight `exp (β ⟪U, S⟫)` against
Haar. Write `κ = β |S|`, `c = S / |S|` (the center) and `v = 1 - ⟪U, c⟫ ∈ [0, 2]`. Then
`‖U - c‖² = 2 v` (`dist_center`) and the weight is `∝ exp (-κ v)`. Against the Haar radial density
`√(v (2 - v))` on `[0, 2]`, the normalizer is `A κ = ∫₀² exp (-κ v) √(v (2 - v)) dv`.

* `A_lower`: `A κ ≥ e⁻¹ · (1 / 2κ) · √(1 / 2κ)` for `κ ≥ 1`.
* `A_upper`: `A s ≤ 2 √2 e^{-1/2} / (s √s)` for `s > 0`.
* `moment_bound`: `E[exp (κ v / 2)] = A (κ/2) / A κ ≤ 16 √2 e^{1/2}`, uniformly in `κ ≥ 1`.
* `mean_bound`: `E[κ v] ≤ 2 · 16 √2 e^{1/2}`.
* `tail_bound`: `P(κ v ≥ t) ≤ 16 √2 e^{1/2} · e^{-t/2}`.
* `same_staple`: two draws with the same staple: `β ‖U - U'‖² ≤ 4 (κ v + κ v') / |S|`.
* `center_split`: draws with staples `S, S'`:
  `β ‖U - U'‖² ≤ 6 κ v / |S| + 6 κ' v' / |S'| + 12 β ‖S - S'‖² / |S|²`;
  the last term (difference of centers) is the only one without the radial `1/β` gain.
-/

namespace Foundations.Substitutions.WilsonTick.Radial

open Real intervalIntegral MeasureTheory

noncomputable section

set_option autoImplicit false

/-- The conditional radial integrand. -/
def rad (κ v : ℝ) : ℝ := exp (-(κ * v)) * √(v * (2 - v))

/-- The radial normalizer. -/
def A (κ : ℝ) : ℝ := ∫ v in (0 : ℝ)..2, rad κ v

lemma rad_cont (κ : ℝ) : Continuous (rad κ) := by unfold rad; fun_prop

lemma rad_nonneg (κ v : ℝ) : 0 ≤ rad κ v := mul_nonneg (exp_pos _).le (sqrt_nonneg _)

/-- **Lower bound** on the normalizer. -/
theorem A_lower {κ : ℝ} (hκ : 1 ≤ κ) :
    exp (-1) * (1 / (2 * κ)) * √(1 / (2 * κ)) ≤ A κ := by
  have hk : 0 < κ := by linarith
  have h1 : 0 ≤ 1 / (2 * κ) := by positivity
  have h2 : 1 / (2 * κ) ≤ 1 / κ := by
    rw [div_le_div_iff₀ (by positivity) hk]; linarith
  have h3 : 1 / κ ≤ 2 := by rw [div_le_iff₀ hk]; linarith
  have hsub : ∫ v in (1 / (2 * κ))..(1 / κ), rad κ v ≤ A κ :=
    integral_mono_interval h1 h2 h3 (Filter.Eventually.of_forall fun v => rad_nonneg κ v)
      ((rad_cont κ).intervalIntegrable _ _)
  have hpt : ∀ v ∈ Set.Icc (1 / (2 * κ)) (1 / κ), exp (-1) * √(1 / (2 * κ)) ≤ rad κ v := by
    rintro v ⟨hv1, hv2⟩
    have hv0 : 0 ≤ v := h1.trans hv1
    have hkv : κ * v ≤ 1 := by rw [le_div_iff₀ hk] at hv2; linarith
    have hv1' : v ≤ 1 := hv2.trans (by rw [div_le_iff₀ hk]; linarith)
    unfold rad
    refine mul_le_mul (exp_le_exp.2 (by linarith)) (sqrt_le_sqrt ?_) (sqrt_nonneg _) (exp_pos _).le
    nlinarith
  have hc := integral_mono_on h2 (intervalIntegrable_const (μ := volume))
    ((rad_cont κ).intervalIntegrable (μ := volume) _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hc
  have : 1 / κ - 1 / (2 * κ) = 1 / (2 * κ) := by field_simp; ring
  rw [this] at hc
  linarith

lemma sqrt_exp_le {s v : ℝ} (hs : 0 < s) (hv : 0 ≤ v) :
    √v * exp (-(s / 2 * v)) ≤ exp (-(1 / 2)) / √s := by
  have hss : 0 < √s := sqrt_pos.2 hs
  rw [le_div_iff₀ hss]
  have hl : 0 ≤ √v * exp (-(s / 2 * v)) * √s := by positivity
  have hr : 0 ≤ exp (-(1 / 2)) := (exp_pos _).le
  refine (sq_le_sq₀ hl hr).1 ?_
  have e1 : (√v * exp (-(s / 2 * v)) * √s) ^ 2 = (s * v) * exp (-(s * v)) := by
    rw [mul_pow, mul_pow, sq_sqrt hv, sq_sqrt hs.le, ← exp_nat_mul]; push_cast; ring_nf
  have e2 : exp (-(1 / 2)) ^ 2 = exp (-1) := by rw [← exp_nat_mul]; norm_num
  rw [e1, e2]
  have := add_one_le_exp (s * v - 1)
  have hx : s * v ≤ exp (s * v - 1) := by linarith
  calc s * v * exp (-(s * v)) ≤ exp (s * v - 1) * exp (-(s * v)) :=
        mul_le_mul_of_nonneg_right hx (exp_pos _).le
    _ = exp (-1) := by rw [← exp_add]; ring_nf

lemma integral_exp_neg {s : ℝ} (hs : 0 < s) : ∫ v in (0 : ℝ)..2, exp (-(s / 2 * v)) ≤ 2 / s := by
  have hc : (-(s / 2)) ≠ 0 := by intro h; linarith
  have : ∫ v in (0 : ℝ)..2, exp (-(s / 2 * v)) = ∫ v in (0 : ℝ)..2, exp (-(s / 2) * v) := by
    congr 1; funext v; ring_nf
  rw [this, intervalIntegral.integral_comp_mul_left (fun x => exp x) hc, integral_exp, smul_eq_mul]
  have he : exp (-(s / 2) * 2) - exp (-(s / 2) * 0) ≥ -1 := by
    simp only [mul_zero, exp_zero]; linarith [exp_pos (-(s / 2) * 2)]
  rw [inv_neg, neg_mul, inv_div]
  have hle : exp (-(s / 2) * 2) - exp (-(s / 2) * 0) ≤ 0 := by
    simp only [mul_zero, exp_zero, sub_nonpos]; exact exp_le_one_iff.2 (by nlinarith)
  have h2s : 0 < 2 / s := by positivity
  nlinarith

/-- **Upper bound** on the normalizer. -/
theorem A_upper {s : ℝ} (hs : 0 < s) : A s ≤ 2 * √2 * exp (-(1 / 2)) / (s * √s) := by
  have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 2,
      rad s v ≤ √2 * (exp (-(1 / 2)) / √s) * exp (-(s / 2 * v)) := by
    rintro v ⟨hv0, hv2⟩
    unfold rad
    have hw : √(v * (2 - v)) ≤ √2 * √v := by
      rw [← sqrt_mul (by norm_num)]; exact sqrt_le_sqrt (by nlinarith)
    have hsplit : exp (-(s * v)) = exp (-(s / 2 * v)) * exp (-(s / 2 * v)) := by
      rw [← exp_add]; ring_nf
    have hb := sqrt_exp_le hs hv0
    calc exp (-(s * v)) * √(v * (2 - v)) ≤ exp (-(s * v)) * (√2 * √v) :=
          mul_le_mul_of_nonneg_left hw (exp_pos _).le
      _ = √2 * (√v * exp (-(s / 2 * v))) * exp (-(s / 2 * v)) := by rw [hsplit]; ring
      _ ≤ √2 * (exp (-(1 / 2)) / √s) * exp (-(s / 2 * v)) := by gcongr
  have hc := integral_mono_on (g := fun v => √2 * (exp (-(1 / 2)) / √s) * exp (-(s / 2 * v)))
    (by norm_num : (0 : ℝ) ≤ 2) ((rad_cont s).intervalIntegrable (μ := volume) _ _)
    ((continuous_const.mul (continuous_exp.comp (by fun_prop))).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul] at hc
  have hi := integral_exp_neg hs
  have hk : 0 ≤ √2 * (exp (-(1 / 2)) / √s) := by positivity
  calc A s ≤ √2 * (exp (-(1 / 2)) / √s) * ∫ v in (0 : ℝ)..2, exp (-(s / 2 * v)) := hc
    _ ≤ √2 * (exp (-(1 / 2)) / √s) * (2 / s) := mul_le_mul_of_nonneg_left hi hk
    _ = 2 * √2 * exp (-(1 / 2)) / (s * √s) := by field_simp

lemma A_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < A κ := by
  have hk : 0 < κ := by linarith
  have h1 : 0 < 1 / (2 * κ) := by positivity
  exact lt_of_lt_of_le (mul_pos (mul_pos (exp_pos _) h1) (sqrt_pos.2 h1)) (A_lower hκ)

/-- The moment constant. -/
def K : ℝ := 16 * √2 * exp (1 / 2)

/-- **Exponential moment**: `E[exp (κ v / 2)] = A (κ/2) / A κ ≤ K`, uniformly in `κ ≥ 1`. -/
theorem moment_bound {κ : ℝ} (hκ : 1 ≤ κ) :
    (∫ v in (0 : ℝ)..2, exp (κ * v / 2) * rad κ v) / A κ ≤ K := by
  have hk : 0 < κ := by linarith
  have hnum : ∫ v in (0 : ℝ)..2, exp (κ * v / 2) * rad κ v = A (κ / 2) := by
    unfold A; congr 1; funext v; unfold rad
    rw [← mul_assoc, ← exp_add]; ring_nf
  rw [hnum, div_le_iff₀ (A_pos hκ)]
  have hu := A_upper (s := κ / 2) (by positivity)
  have hl := A_lower hκ
  have hsk : 0 < √κ := sqrt_pos.2 hk
  have s2 : √(κ / 2) = √κ / √2 := sqrt_div hk.le 2
  have s3 : √(1 / (2 * κ)) = 1 / (√2 * √κ) := by
    rw [sqrt_div zero_le_one, sqrt_one, sqrt_mul (by norm_num)]
  have h22 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hs2 : 0 < √2 := sqrt_pos.2 (by norm_num)
  rw [s2] at hu
  rw [s3] at hl
  have e1 : 2 * √2 * exp (-(1 / 2)) / (κ / 2 * (√κ / √2)) = 8 * exp (-(1 / 2)) / (κ * √κ) := by
    field_simp; nlinarith [h22]
  have e2 : exp (-1) * (1 / (2 * κ)) * (1 / (√2 * √κ)) = exp (-1) / (2 * √2 * (κ * √κ)) := by
    field_simp
  rw [e1] at hu
  rw [e2] at hl
  have hq : 0 < κ * √κ := by positivity
  have hexp : exp (-(1 / 2)) = exp (1 / 2) * exp (-1) := by rw [← exp_add]; norm_num
  calc A (κ / 2) ≤ 8 * exp (-(1 / 2)) / (κ * √κ) := hu
    _ = K * (exp (-1) / (2 * √2 * (κ * √κ))) := by
        unfold K; rw [hexp]; field_simp; nlinarith [h22]
    _ ≤ K * A κ := mul_le_mul_of_nonneg_left hl (by unfold K; positivity)

lemma rad_int (κ : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    IntervalIntegrable (fun v => g v * rad κ v) volume 0 2 :=
  (hg.mul (rad_cont κ)).intervalIntegrable _ _

/-- **Mean bound**: `E[κ v] ≤ 2 K`. -/
theorem mean_bound {κ : ℝ} (hκ : 1 ≤ κ) :
    (∫ v in (0 : ℝ)..2, (κ * v) * rad κ v) / A κ ≤ 2 * K := by
  have hA := A_pos hκ
  have hpt : ∀ v ∈ Set.Icc (0 : ℝ) 2, (κ * v) * rad κ v ≤ 2 * (exp (κ * v / 2) * rad κ v) := by
    intro v _
    have h := add_one_le_exp (κ * v / 2)
    have hx : κ * v ≤ 2 * exp (κ * v / 2) := by nlinarith [exp_pos (κ * v / 2)]
    have := mul_le_mul_of_nonneg_right hx (rad_nonneg κ v)
    linarith
  have hc := integral_mono_on (by norm_num : (0 : ℝ) ≤ 2) (rad_int κ _ (by fun_prop))
    ((rad_int κ _ (by fun_prop)).const_mul 2) hpt
  rw [intervalIntegral.integral_const_mul] at hc
  have hm := moment_bound hκ
  rw [div_le_iff₀ hA] at hm ⊢
  nlinarith

/-- **Tail bound**: `P(κ v ≥ t) ≤ K e^{-t/2}`. -/
theorem tail_bound {κ : ℝ} (hκ : 1 ≤ κ) (t : ℝ) :
    (∫ v in (0 : ℝ)..2, (if t ≤ κ * v then 1 else 0) * rad κ v) / A κ ≤ K * exp (-(t / 2)) := by
  have hA := A_pos hκ
  have hpt : ∀ v, (if t ≤ κ * v then (1 : ℝ) else 0) * rad κ v ≤
      exp (-(t / 2)) * (exp (κ * v / 2) * rad κ v) := by
    intro v
    split_ifs with h
    · rw [one_mul, ← mul_assoc, ← exp_add]
      have : 1 ≤ exp (-(t / 2) + κ * v / 2) := one_le_exp (by linarith)
      nlinarith [rad_nonneg κ v]
    · rw [zero_mul]; exact mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (rad_nonneg κ v))
  have hmeas : IntervalIntegrable (fun v => (if t ≤ κ * v then (1 : ℝ) else 0) * rad κ v) volume 0 2 := by
    refine (rad_cont κ).intervalIntegrable 0 2 |>.mono_fun' ?_ ?_
    · exact ((Measurable.ite (measurableSet_le measurable_const (measurable_const.mul measurable_id))
        measurable_const measurable_const).mul (rad_cont κ).measurable).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      dsimp only
      rw [Real.norm_eq_abs, abs_mul]
      split_ifs <;> simp [abs_of_nonneg (rad_nonneg κ v), rad_nonneg κ v]
  have hc := integral_mono_on (by norm_num : (0 : ℝ) ≤ 2) hmeas
    ((rad_int κ _ (by fun_prop)).const_mul (exp (-(t / 2)))) fun v _ => hpt v
  rw [intervalIntegral.integral_const_mul] at hc
  have hm := moment_bound hκ
  rw [div_le_iff₀ hA] at hm ⊢
  have he := exp_pos (-(t / 2))
  nlinarith

/-! ### Unit quaternions: distance to the center, same and different staples -/

open Quaternion

/-- Distance to the center: `‖U - c‖² = 2 (1 - ⟪U, c⟫)` for unit quaternions. -/
theorem dist_center (U c : ℍ[ℝ]) (hU : ‖U‖ = 1) (hc : ‖c‖ = 1) :
    ‖U - c‖ ^ 2 = 2 * (1 - inner ℝ U c) := by
  rw [@norm_sub_sq_real, hU, hc]; ring

/-- Normalization is Lipschitz away from `0`. -/
theorem normalize_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (hx : x ≠ 0)
    (hy : y ≠ 0) : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le)]
  have h2 : ‖‖x‖⁻¹ - ‖y‖⁻¹‖ * ‖y‖ ≤ ‖x - y‖ / ‖x‖ := by
    rw [Real.norm_eq_abs, inv_sub_inv hnx.ne' hny.ne', abs_div, abs_of_pos (mul_pos hnx hny),
      div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hnx hny) hnx]
    have := abs_norm_sub_norm_le y x
    rw [norm_sub_rev y x] at this
    nlinarith [abs_nonneg (‖y‖ - ‖x‖), mul_le_mul_of_nonneg_right this (mul_pos hnx hny).le]
  calc ‖x‖⁻¹ * ‖x - y‖ + ‖‖x‖⁻¹ - ‖y‖⁻¹‖ * ‖y‖ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x - y‖ / ‖x‖ := by linarith
    _ = 2 * ‖x - y‖ / ‖x‖ := by rw [inv_mul_eq_div]; ring

/-- **Same staple**: `β ‖U - U'‖² ≤ 4 (κ v + κ v') / |S|`, with `κ = β |S|`. -/
theorem same_staple (U U' S : ℍ[ℝ]) (hU : ‖U‖ = 1) (hU' : ‖U'‖ = 1) (hS : S ≠ 0) (β : ℝ)
    (hβ : 0 ≤ β) :
    let c := ‖S‖⁻¹ • S
    let κ := β * ‖S‖
    β * ‖U - U'‖ ^ 2 ≤
      4 * (κ * (1 - inner ℝ U c) + κ * (1 - inner ℝ U' c)) / ‖S‖ := by
  intro c κ
  have hn : 0 < ‖S‖ := norm_pos_iff.2 hS
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne']
  have h1 := dist_center U c hU hc
  have h2 := dist_center U' c hU' hc
  have htri : ‖U - U'‖ ^ 2 ≤ 2 * (‖U - c‖ ^ 2 + ‖U' - c‖ ^ 2) := by
    have := norm_sub_le_norm_sub_add_norm_sub U c U'
    rw [norm_sub_rev c U'] at this
    have hp := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith [sq_nonneg (‖U - c‖ - ‖U' - c‖)]
  rw [h1, h2] at htri
  simp only [κ]
  rw [show 4 * (β * ‖S‖ * (1 - inner ℝ U c) + β * ‖S‖ * (1 - inner ℝ U' c)) / ‖S‖ =
      4 * β * ((1 - inner ℝ U c) + (1 - inner ℝ U' c)) by field_simp]
  nlinarith

/-- **Different staples**: the center difference is the only term without the radial gain. -/
theorem center_split (U U' S S' : ℍ[ℝ]) (hU : ‖U‖ = 1) (hU' : ‖U'‖ = 1) (hS : S ≠ 0)
    (hS' : S' ≠ 0) (β : ℝ) (hβ : 0 ≤ β) :
    let c := ‖S‖⁻¹ • S
    let c' := ‖S'‖⁻¹ • S'
    β * ‖U - U'‖ ^ 2 ≤
      6 * (β * ‖S‖ * (1 - inner ℝ U c)) / ‖S‖ + 6 * (β * ‖S'‖ * (1 - inner ℝ U' c')) / ‖S'‖ +
        12 * β * ‖S - S'‖ ^ 2 / ‖S‖ ^ 2 := by
  intro c c'
  have hn : 0 < ‖S‖ := norm_pos_iff.2 hS
  have hn' : 0 < ‖S'‖ := norm_pos_iff.2 hS'
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_cancel₀ hn.ne']
  have hc' : ‖c'‖ = 1 := by
    simp only [c', norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn'.le), inv_mul_cancel₀ hn'.ne']
  have h1 := dist_center U c hU hc
  have h2 := dist_center U' c' hU' hc'
  have hlip := normalize_lip S S' hS hS'
  have htri : ‖U - U'‖ ≤ ‖U - c‖ + ‖c - c'‖ + ‖U' - c'‖ := by
    have a1 := norm_sub_le_norm_sub_add_norm_sub U c U'
    have a2 := norm_sub_le_norm_sub_add_norm_sub c c' U'
    rw [norm_sub_rev c' U'] at a2
    linarith
  have hsq : ‖U - U'‖ ^ 2 ≤ 3 * (‖U - c‖ ^ 2 + ‖c - c'‖ ^ 2 + ‖U' - c'‖ ^ 2) := by
    nlinarith [norm_nonneg (U - U'), norm_nonneg (U - c), norm_nonneg (c - c'), norm_nonneg (U' - c'),
      sq_nonneg (‖U - c‖ - ‖c - c'‖), sq_nonneg (‖c - c'‖ - ‖U' - c'‖),
      sq_nonneg (‖U - c‖ - ‖U' - c'‖)]
  have hcc : ‖c - c'‖ ^ 2 ≤ 4 * ‖S - S'‖ ^ 2 / ‖S‖ ^ 2 := by
    have h0 : 0 ≤ ‖c - c'‖ := norm_nonneg _
    have := pow_le_pow_left₀ h0 hlip 2
    rw [div_pow, mul_pow] at this
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [h1, h2] at hsq
  have e1 : 6 * (β * ‖S‖ * (1 - inner ℝ U c)) / ‖S‖ = 6 * β * (1 - inner ℝ U c) := by
    field_simp
  have e2 : 6 * (β * ‖S'‖ * (1 - inner ℝ U' c')) / ‖S'‖ = 6 * β * (1 - inner ℝ U' c') := by
    field_simp
  rw [e1, e2]
  have : β * ‖c - c'‖ ^ 2 ≤ β * (4 * ‖S - S'‖ ^ 2 / ‖S‖ ^ 2) := mul_le_mul_of_nonneg_left hcc hβ
  have e3 : 12 * β * ‖S - S'‖ ^ 2 / ‖S‖ ^ 2 = 3 * (β * (4 * ‖S - S'‖ ^ 2 / ‖S‖ ^ 2)) := by ring
  rw [e3]
  nlinarith [mul_le_mul_of_nonneg_left hsq hβ]

end

end Foundations.Substitutions.WilsonTick.Radial
