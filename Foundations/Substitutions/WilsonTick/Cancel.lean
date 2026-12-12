import Foundations.Substitutions.WilsonTick.Curvature

/-! Exterior-conditional cancellation of the signed curvature at one link.

Condition on the exterior of `e`: the link is `x ∼ law κ c` (`κ = β‖s‖`, `c = s*/‖s‖`, `s = Σ_{p ∋ e} W_p`
with the oriented staples `W_p = OneLink.squat U p (pos e p)`), and the field strength of `p` based at `e`
is `F_p(x) = Im(x W_p)`.

* `law_centered`: `∫ G d(law κ c) = ∫ G(c y) f_κ(y) dσ(y)`.
* `mY`, `mY_eq`, `mY_abs`: `m = E[Re y] = 1 - E[v] ∈ [-1, 1]`.
* `mean_linear`: `E[L(y)] = m L(1)` for every real-linear `L` (odd symmetry of the centered law).
* `star_cancel`: `E[Σ_{p ∋ e} F_p | exterior] = m Im(c s) = 0` exactly, on the actual staples.
* `mean_F`: `E[F_p | exterior] = m Im(c W_p)`; `im_dist`: `|Im(c W_p)|² ≤ ‖W_p - ŝ‖²`, so
  `Σ_p |E F_p|² ≤ 2 (D_e - ‖s‖)` (`Frame.deficit_eq`).
* `F_var`: `E‖F_p - E F_p‖² ≤ E‖x - c‖² = 2 E[v] ≤ 4K/κ`.
* `star_decomp` (exact): for coefficients `B_p(x)` and any common `B_e`,
  `E[Σ_p B_p·F_p] = m Σ_p (B_p(c) - B_e)·Im(c W_p) + E[Σ_p (B_p(x) - B_p(c))·F_p]`.
* `variation_bound`: the first term squared is `≤ Σ_p ‖B_p(c) - B_e‖² · 2(D_e - ‖s‖)`.
* `remainder_bound`, `remainder_law`: if `B_p` is `L_p`-Lipschitz in the link value, the second term
  is `≤ Σ_p L_p (‖W_p - ŝ‖ E‖x - c‖ + E‖x - c‖²)`; `md2_le`: `E‖x - c‖² ≤ 4K/κ`; `md1_sq_le`: Jensen.
  Exterior-measurable coefficients (`L_p = 0`) give zero remainder.
* `curv_cond_bound`: the combined conditional bound.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (K)

noncomputable section

set_option autoImplicit false

variable {n : Side} {κ : ℝ}

attribute [local fun_prop] Quaternion.continuous_re Quaternion.continuous_imI
  Quaternion.continuous_imJ Quaternion.continuous_imK

/-- **Centered representation of the conditional link law.** -/
theorem law_centered (hκ : 1 ≤ κ) (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (G : S3 → ℝ) :
    ∫ x, G x ∂law κ c hc = ∫ y, G (lmul c hc y) * fc κ y ∂σ := by
  unfold law dens
  have hdm : Measurable fun y : S3 => ENNReal.ofReal (fc κ y) :=
    ENNReal.measurable_ofReal.comp (fc_cont κ).measurable
  rw [(lmul_emb c hc).integral_map,
    integral_withDensity_eq_integral_toReal_smul hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (fc_nonneg hκ y), smul_eq_mul, mul_comm]

/-- The mean radial component `m = E[Re y]`. -/
def mY (κ : ℝ) : ℝ := ∫ y, (y : ℍ[ℝ]).re * fc κ y ∂σ

lemma mY_eq (hκ : 1 ≤ κ) : mY κ = 1 - ∫ y, vr y * fc κ y ∂σ := by
  have h := int_sum (κ := κ) Finset.univ ![1, -1] ![fun _ => (1 : ℝ), fun q : ℍ[ℝ] => 1 - q.re]
    (by intro i; fin_cases i <;> simp <;> fun_prop)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h
  rw [fc_int hκ] at h
  have e : ∫ y, (1 + -1 * (1 - (y : ℍ[ℝ]).re)) * fc κ y ∂σ = mY κ := by
    unfold mY; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [e] at h
  have e2 : ∫ y, (1 - (y : ℍ[ℝ]).re) * fc κ y ∂σ = ∫ y, vr y * fc κ y ∂σ := rfl
  rw [e2] at h
  linarith

lemma vr_mean_le_two (hκ : 1 ≤ κ) : ∫ y, vr y * fc κ y ∂σ ≤ 2 := by
  have h : ∫ y, vr y * fc κ y ∂σ ≤ ∫ y, 2 * fc κ y ∂σ :=
    integral_mono (integrable_cont (vr_cont.mul (fc_cont κ)))
      (integrable_cont (continuous_const.mul (fc_cont κ))) fun y =>
        mul_le_mul_of_nonneg_right (vr_le_two y) (fc_nonneg hκ y)
  rw [integral_const_mul, fc_int hκ] at h; linarith

lemma mY_abs (hκ : 1 ≤ κ) : |mY κ| ≤ 1 := by
  rw [mY_eq hκ]
  have h0 : 0 ≤ ∫ y, vr y * fc κ y ∂σ :=
    integral_nonneg fun y => mul_nonneg (vr_nonneg y) (fc_nonneg hκ y)
  have h2 := vr_mean_le_two hκ
  rw [abs_le]; constructor <;> linarith

lemma y_decomp (y : ℍ[ℝ]) :
    y = (y.re : ℍ[ℝ]) + y.imI • mkq 0 1 0 0 + y.imJ • mkq 0 0 1 0 + y.imK • mkq 0 0 0 1 := by
  ext <;> simp

lemma lin_decomp (L : ℍ[ℝ] →ₗ[ℝ] ℝ) (q : ℍ[ℝ]) :
    L q = q.re * L 1 + q.imI * L (mkq 0 1 0 0) + q.imJ * L (mkq 0 0 1 0) +
      q.imK * L (mkq 0 0 0 1) := by
  conv_lhs => rw [y_decomp q]
  have h1 : (q.re : ℍ[ℝ]) = q.re • (1 : ℍ[ℝ]) := by ext <;> simp
  rw [h1, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- **Mean of a linear functional of the centered draw**: `E[L(y)] = m L(1)`. -/
theorem mean_linear (hκ : 1 ≤ κ) (L : ℍ[ℝ] →ₗ[ℝ] ℝ) :
    ∫ y, L (y : ℍ[ℝ]) * fc κ y ∂σ = mY κ * L 1 := by
  have h := int_sum (κ := κ) Finset.univ ![L 1, L (mkq 0 1 0 0), L (mkq 0 0 1 0), L (mkq 0 0 0 1)]
    ![fun q => q.re, fun q => q.imI, fun q => q.imJ, fun q => q.imK]
    (by intro i; fin_cases i <;> simp <;> fun_prop)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero] at h
  have e : ∫ y, L (y : ℍ[ℝ]) * fc κ y ∂σ = ∫ y, (L 1 * (y : ℍ[ℝ]).re + (L (mkq 0 1 0 0) * (y : ℍ[ℝ]).imI +
      (L (mkq 0 0 1 0) * (y : ℍ[ℝ]).imJ + L (mkq 0 0 0 1) * (y : ℍ[ℝ]).imK))) * fc κ y ∂σ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by
      beta_reduce; rw [lin_decomp L y]; ring)
  rw [e, h]
  have h0 : ∫ y, (y : ℍ[ℝ]).imI * fc κ y ∂σ = 0 := im_fc_zero κ 0
  have h1 : ∫ y, (y : ℍ[ℝ]).imJ * fc κ y ∂σ = 0 := im_fc_zero κ 1
  have h2 : ∫ y, (y : ℍ[ℝ]).imK * fc κ y ∂σ = 0 := im_fc_zero κ 2
  rw [h0, h1, h2]; unfold mY; ring

/-- Sandwich form: `E[g(P y Q)] = m g(P Q)`. -/
theorem mean_sandwich (hκ : 1 ≤ κ) (P Q : ℍ[ℝ]) (g : ℍ[ℝ] →ₗ[ℝ] ℝ) :
    ∫ y, g (P * y * Q) * fc κ y ∂σ = mY κ * g (P * Q) := by
  have h := mean_linear hκ (g.comp ((LinearMap.mulRight ℝ Q).comp (LinearMap.mulLeft ℝ P)))
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_one] at h
  exact h

lemma imL_coe (a : Fin 3) (r : ℝ) : imL a (r : ℍ[ℝ]) = 0 := by fin_cases a <;> simp [imL]

lemma cq_mul_sq (U : Config SUtwo n) (e : Edge (Site n)) :
    cq e U * sq U e = ((‖sq U e‖⁻¹ * normSq (sq U e) : ℝ) : ℍ[ℝ]) := by
  unfold cq
  rw [smul_mul_assoc, Quaternion.star_mul_self, Quaternion.smul_coe]

lemma lmul_coe (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (y : S3) : ((lmul c hc y : S3) : ℍ[ℝ]) = c * y := rfl

/-- **Exact star cancellation**: `E[Σ_{p ∋ e} Im_a(x W_p) | exterior] = 0` under the actual
conditional link law `x ∼ law κ c`, `c = s*/‖s‖`, for every strength `κ ≥ 1`. -/
theorem star_cancel (hκ : 1 ≤ κ) (U : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0)
    (a : Fin 3) :
    ∫ x, ∑ p ∈ through e, imL a ((x : ℍ[ℝ]) * squat U p (pos e p)) ∂law κ (cq e U) (cq_norm e U hs)
      = 0 := by
  have hsum : ∀ x : S3, ∑ p ∈ through e, imL a ((x : ℍ[ℝ]) * squat U p (pos e p)) =
      imL a ((x : ℍ[ℝ]) * sq U e) := fun x => by
    unfold sq; rw [Finset.mul_sum, map_sum]
  simp_rw [hsum]
  rw [law_centered hκ]
  simp_rw [lmul_coe]
  rw [mean_sandwich hκ (cq e U) (sq U e) (imL a), cq_mul_sq, imL_coe, mul_zero]

/-- **Per-plaquette conditional mean**: `E[Im_a(x W) | exterior] = m Im_a(c W)`. -/
theorem mean_F (hκ : 1 ≤ κ) (c : ℍ[ℝ]) (hc : ‖c‖ = 1) (W : ℍ[ℝ]) (a : Fin 3) :
    ∫ x, imL a ((x : ℍ[ℝ]) * W) ∂law κ c hc = mY κ * imL a (c * W) := by
  rw [law_centered hκ]
  simp_rw [lmul_coe]
  exact mean_sandwich hκ c W (imL a)

lemma im_sum_le (z : ℍ[ℝ]) : ∑ a : Fin 3, imL a z ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Fin.sum_univ_three]
  show z.imI ^ 2 + z.imJ ^ 2 + z.imK ^ 2 ≤ _
  rw [SU2.norm_sq_eq]; nlinarith [sq_nonneg z.re]

/-- `|Im(u* W)|² ≤ ‖W - u‖²` for unit `u, W`. -/
lemma im_dist {u W : ℍ[ℝ]} (hu : ‖u‖ = 1) (hW : ‖W‖ = 1) :
    ∑ a : Fin 3, imL a (star u * W) ^ 2 ≤ ‖W - u‖ ^ 2 := by
  have hz : ‖star u * W‖ = 1 := by rw [norm_mul, _root_.norm_star, hu, hW, one_mul]
  have h := SU2.norm_sq_eq (star u * W)
  rw [hz] at h
  have hn := norm_sub_sq_real W u
  rw [hu, hW, inner_def, re_cyc] at hn
  rw [Fin.sum_univ_three]
  show (star u * W).imI ^ 2 + (star u * W).imJ ^ 2 + (star u * W).imK ^ 2 ≤ _
  rw [hn]
  nlinarith [sq_nonneg (1 - (star u * W).re)]

lemma cq_star (U : Config SUtwo n) (e : Edge (Site n)) :
    cq e U = star (‖sq U e‖⁻¹ • sq U e) := by
  unfold cq; rw [Quaternion.star_smul]

/-- **Size of the conditional means**: `Σ_p |Im(c W_p)|² ≤ 2 (D_e - ‖s‖)`. -/
theorem mean_F_sq (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0) :
    ∑ p ∈ through e, ∑ a : Fin 3, imL a (cq e U * squat U p (pos e p)) ^ 2 ≤
      2 * (D e - ‖sq U e‖) := by
  have hn0 : 0 < ‖sq U e‖ := norm_pos_iff.mpr hs
  have hu : ‖‖sq U e‖⁻¹ • sq U e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  rw [deficit_eq hn U e hs, cq_star]
  have h : ∀ p ∈ through e, ∑ a : Fin 3, imL a (star (‖sq U e‖⁻¹ • sq U e) * squat U p (pos e p)) ^ 2
      ≤ ‖squat U p (pos e p) - ‖sq U e‖⁻¹ • sq U e‖ ^ 2 := fun p _ => im_dist hu (squat_norm U p _)
  calc _ ≤ ∑ p ∈ through e, ‖squat U p (pos e p) - ‖sq U e‖⁻¹ • sq U e‖ ^ 2 := Finset.sum_le_sum h
    _ = _ := by ring

/-- **Conditional fluctuation of `F_p`**: `E Σ_a (Im_a(x W) - E Im_a(x W))² ≤ 4K/κ`. -/
theorem F_var (hκ : 1 ≤ κ) (c W : ℍ[ℝ]) (hc : ‖c‖ = 1) (hW : ‖W‖ = 1) :
    ∫ x, ∑ a : Fin 3, (imL a ((x : ℍ[ℝ]) * W) - mY κ * imL a (c * W)) ^ 2 ∂law κ c hc ≤
      4 * K / κ := by
  rw [law_centered hκ]
  simp_rw [lmul_coe]
  set m := mY κ
  have hpt : ∀ y : S3, ∑ a : Fin 3, (imL a (c * (y : ℍ[ℝ]) * W) - m * imL a (c * W)) ^ 2 ≤
      2 * vr y + (1 - m) * (2 * (y : ℍ[ℝ]).re - 1 - m) := fun y => by
    have e1 : ∀ a : Fin 3, imL a (c * (y : ℍ[ℝ]) * W) - m * imL a (c * W) =
        imL a (c * ((y : ℍ[ℝ]) - (m : ℍ[ℝ])) * W) := fun a => by
      rw [mul_sub, sub_mul, map_sub, Quaternion.mul_coe_eq_smul, smul_mul_assoc, map_smul,
        smul_eq_mul]
    simp_rw [e1]
    refine (im_sum_le _).trans ?_
    rw [norm_mul, norm_mul, hc, hW, one_mul, mul_one, norm_sub_sq_real, unit_of y, inner_def]
    simp only [Quaternion.star_coe, Quaternion.mul_coe_eq_smul, Quaternion.re_smul, smul_eq_mul,
      norm_algebraMap', Real.norm_eq_abs, sq_abs]
    have hm : ‖(m : ℍ[ℝ])‖ ^ 2 = m ^ 2 := by rw [Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
    rw [hm]; unfold vr; apply le_of_eq; ring
  have hcont : Continuous fun y : S3 =>
      ∑ a : Fin 3, (imL a (c * (y : ℍ[ℝ]) * W) - m * imL a (c * W)) ^ 2 := by
    refine continuous_finset_sum _ fun a _ => ?_
    exact (((imL a).continuous_of_finiteDimensional.comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)).sub continuous_const).pow 2
  have hmono : ∫ y, (∑ a : Fin 3, (imL a (c * (y : ℍ[ℝ]) * W) - m * imL a (c * W)) ^ 2) * fc κ y ∂σ ≤
      ∫ y, (2 * vr y + (1 - m) * (2 * (y : ℍ[ℝ]).re - 1 - m)) * fc κ y ∂σ :=
    integral_mono (integrable_cont (hcont.mul (fc_cont κ)))
      (integrable_cont (((continuous_const.mul vr_cont).add (continuous_const.mul
        ((continuous_const.mul (Quaternion.continuous_re.comp continuous_subtype_val)).sub
          continuous_const |>.sub continuous_const))).mul (fc_cont κ)))
      fun y => mul_le_mul_of_nonneg_right (hpt y) (fc_nonneg hκ y)
  have h := int_sum (κ := κ) Finset.univ ![2, 2 * (1 - m), -((1 - m) * (1 + m))]
    ![fun q => 1 - q.re, fun q => q.re, fun _ => (1 : ℝ)]
    (by intro i; fin_cases i <;> simp <;> fun_prop)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero, one_mul, mul_one] at h
  have e2 : ∫ y, (2 * vr y + (1 - m) * (2 * (y : ℍ[ℝ]).re - 1 - m)) * fc κ y ∂σ =
      ∫ y, (2 * (1 - (y : ℍ[ℝ]).re) + (2 * (1 - m) * (y : ℍ[ℝ]).re + -((1 - m) * (1 + m)))) *
        fc κ y ∂σ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by unfold vr; ring)
  rw [e2, h, fc_int hκ] at hmono
  have a1 : ∫ y, (1 - (y : ℍ[ℝ]).re) * fc κ y ∂σ = ∫ y, vr y * fc κ y ∂σ := rfl
  have a2 : ∫ y, (y : ℍ[ℝ]).re * fc κ y ∂σ = m := rfl
  rw [a1, a2] at hmono
  have hv := mean_v hκ
  have hmeq : m = 1 - ∫ y, vr y * fc κ y ∂σ := mY_eq hκ
  have h4 : 2 * (2 * K / κ) = 4 * K / κ := by ring
  have hsq := sq_nonneg (1 - m)
  nlinarith

/-! ### Coefficients: common part, variation across the star, fluctuation -/

/-- `Σ_{p ∋ e} Im_a(c W_p) = 0` (deterministic form of the star cancellation). -/
lemma star_zero (U : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3) :
    ∑ p ∈ through e, imL a (cq e U * squat U p (pos e p)) = 0 := by
  rw [← map_sum, ← Finset.mul_sum]
  show imL a (cq e U * sq U e) = 0
  rw [cq_mul_sq, imL_coe]

/-- **Exact decomposition** of the conditional curvature pairing at `e`: with coefficients
`B_p(x) ∈ ℝ³` (any continuous dependence on the link value `x`) and any common `B_e`,
`E[Σ_p B_p(x)·F_p(x)] = m Σ_p (B_p(c) - B_e)·Im(c W_p) + E[Σ_p (B_p(x) - B_p(c))·F_p(x)]`. -/
theorem star_decomp (hκ : 1 ≤ κ) (U : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0)
    (B : Face (Per n) → ℍ[ℝ] → Fin 3 → ℝ) (hB : ∀ p a, Continuous fun q => B p q a)
    (Be : Fin 3 → ℝ) :
    ∫ x, ∑ p ∈ through e, ∑ a : Fin 3, B p x a * imL a ((x : ℍ[ℝ]) * squat U p (pos e p))
        ∂law κ (cq e U) (cq_norm e U hs) =
      mY κ * ∑ p ∈ through e, ∑ a : Fin 3,
          (B p (cq e U) a - Be a) * imL a (cq e U * squat U p (pos e p)) +
        ∫ x, ∑ p ∈ through e, ∑ a : Fin 3,
          (B p x a - B p (cq e U) a) * imL a ((x : ℍ[ℝ]) * squat U p (pos e p))
            ∂law κ (cq e U) (cq_norm e U hs) := by
  set c := cq e U
  set T := through e
  set W : Face (Per n) → ℍ[ℝ] := fun p => squat U p (pos e p)
  rw [law_centered hκ, law_centered hκ]
  simp_rw [lmul_coe]
  have hF : ∀ (p : Face (Per n)) (a : Fin 3), Continuous fun y : S3 => imL a (c * (y : ℍ[ℝ]) * W p) :=
    fun p a => (imL a).continuous_of_finiteDimensional.comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hBy : ∀ (p : Face (Per n)) (a : Fin 3), Continuous fun y : S3 => B p (c * (y : ℍ[ℝ])) a :=
    fun p a => (hB p a).comp (continuous_const.mul continuous_subtype_val)
  -- the linear part
  let L : ℍ[ℝ] →ₗ[ℝ] ℝ := ∑ p ∈ T, ∑ a : Fin 3,
    B p c a • ((imL a).comp ((LinearMap.mulRight ℝ (W p)).comp (LinearMap.mulLeft ℝ c)))
  have hL : ∀ q : ℍ[ℝ], L q = ∑ p ∈ T, ∑ a : Fin 3, B p c a * imL a (c * q * W p) := fun q => by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, smul_eq_mul]
  have hlin := mean_linear hκ L
  rw [hL] at hlin
  simp only [mul_one] at hlin
  have hsplit : ∀ y : S3, (∑ p ∈ T, ∑ a : Fin 3, B p (c * (y : ℍ[ℝ])) a * imL a (c * (y : ℍ[ℝ]) * W p)) *
      fc κ y = L y * fc κ y + (∑ p ∈ T, ∑ a : Fin 3, (B p (c * (y : ℍ[ℝ])) a - B p c a) *
        imL a (c * (y : ℍ[ℝ]) * W p)) * fc κ y := fun y => by
    rw [hL, ← add_mul]; congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have i1 : Integrable (fun y : S3 => L y * fc κ y) σ :=
    integrable_cont ((L.continuous_of_finiteDimensional.comp continuous_subtype_val).mul (fc_cont κ))
  have i2 : Integrable (fun y : S3 => (∑ p ∈ T, ∑ a : Fin 3, (B p (c * (y : ℍ[ℝ])) a - B p c a) *
      imL a (c * (y : ℍ[ℝ]) * W p)) * fc κ y) σ :=
    integrable_cont ((continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun a _ =>
      ((hBy p a).sub continuous_const).mul (hF p a)).mul (fc_cont κ))
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_add i1 i2,
    show ∫ y, L y * fc κ y ∂σ = mY κ * ∑ p ∈ T, ∑ a : Fin 3, B p c a * imL a (c * W p) from hlin]
  congr 1
  congr 1
  have hz : ∀ a : Fin 3, ∑ p ∈ T, imL a (c * W p) = 0 := star_zero U e
  have : ∑ p ∈ T, ∑ a : Fin 3, B p c a * imL a (c * W p) =
      ∑ p ∈ T, ∑ a : Fin 3, (B p c a - Be a) * imL a (c * W p) +
        ∑ a : Fin 3, Be a * ∑ p ∈ T, imL a (c * W p) := by
    rw [Finset.sum_comm (s := T) (t := Finset.univ) (f := fun p a => (B p c a - Be a) * imL a (c * W p))]
    rw [show ∑ p ∈ T, ∑ a : Fin 3, B p c a * imL a (c * W p) =
      ∑ a : Fin 3, ∑ p ∈ T, B p c a * imL a (c * W p) from Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [this]
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

/-- **Variation term**, Cauchy–Schwarz against the staple disorder:
`(m Σ_p (B_p(c) - B_e)·Im(c W_p))² ≤ (Σ_p ‖B_p(c) - B_e‖²) · 2 (D_e - ‖s‖)`. -/
theorem variation_bound (hn : 2 ≤ (n : ℕ)) (hκ : 1 ≤ κ) (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (Bc : Face (Per n) → Fin 3 → ℝ) (Be : Fin 3 → ℝ) :
    (mY κ * ∑ p ∈ through e, ∑ a : Fin 3, (Bc p a - Be a) * imL a (cq e U * squat U p (pos e p))) ^ 2
      ≤ (∑ p ∈ through e, ∑ a : Fin 3, (Bc p a - Be a) ^ 2) * (2 * (D e - ‖sq U e‖)) := by
  have hm : mY κ ^ 2 ≤ 1 := by
    have := mY_abs hκ; rw [← sq_abs]; nlinarith [abs_nonneg (mY κ)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (through e ×ˢ (Finset.univ : Finset (Fin 3)))
    (fun x => Bc x.1 x.2 - Be x.2) (fun x => imL x.2 (cq e U * squat U x.1 (pos e x.1)))
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
  have hF := mean_F_sq hn U e hs
  have hA : 0 ≤ ∑ p ∈ through e, ∑ a : Fin 3, (Bc p a - Be a) ^ 2 :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [mul_pow]
  calc mY κ ^ 2 * (∑ p ∈ through e, ∑ a : Fin 3,
        (Bc p a - Be a) * imL a (cq e U * squat U p (pos e p))) ^ 2
      ≤ 1 * ((∑ p ∈ through e, ∑ a : Fin 3, (Bc p a - Be a) ^ 2) *
          ∑ p ∈ through e, ∑ a : Fin 3, imL a (cq e U * squat U p (pos e p)) ^ 2) :=
        mul_le_mul hm hcs (sq_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hF hA

/-- Three-term Cauchy–Schwarz with square bounds. -/
lemma cs3 (b f : Fin 3 → ℝ) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hb : ∑ a, b a ^ 2 ≤ M ^ 2)
    (hf : ∑ a, f a ^ 2 ≤ N ^ 2) : |∑ a, b a * f a| ≤ M * N := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b f
  have h2 : (∑ a, b a * f a) ^ 2 ≤ (M * N) ^ 2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul hb hf (Finset.sum_nonneg fun a _ => sq_nonneg _) (sq_nonneg _))
  exact (sq_le_sq.mp h2).trans_eq (abs_of_nonneg (mul_nonneg hM hN))

/-- **Pointwise remainder bound**: if `Σ_a (B_p(q)_a - B_p(c)_a)² ≤ L_p² ‖q - c‖²`, then
`|Σ_a (B_p(q) - B_p(c))_a Im_a(q W)| ≤ L_p ‖q - c‖ (‖W - ŝ‖ + ‖q - c‖)`, with `c = ŝ*`. -/
lemma remainder_pt {u W q : ℍ[ℝ]} (hu : ‖u‖ = 1) (hW : ‖W‖ = 1) (b : Fin 3 → ℝ) {Lp : ℝ}
    (hL0 : 0 ≤ Lp) (hb : ∑ a, b a ^ 2 ≤ Lp ^ 2 * ‖q - star u‖ ^ 2) :
    |∑ a, b a * imL a (q * W)| ≤ Lp * ‖q - star u‖ * (‖W - u‖ + ‖q - star u‖) := by
  have hsplit : ∀ a, b a * imL a (q * W) =
      b a * imL a (star u * W) + b a * imL a ((q - star u) * W) := fun a => by
    rw [← mul_add, ← map_add, sub_mul, add_sub_cancel]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hb' : ∑ a, b a ^ 2 ≤ (Lp * ‖q - star u‖) ^ 2 := by rw [mul_pow]; exact hb
  have h1 := cs3 b (fun a => imL a (star u * W)) (mul_nonneg hL0 (norm_nonneg _)) (norm_nonneg _) hb'
    (im_dist hu hW)
  have h2 := cs3 b (fun a => imL a ((q - star u) * W)) (mul_nonneg hL0 (norm_nonneg _))
    (norm_nonneg (q - star u)) hb' (by
      refine (im_sum_le _).trans ?_
      rw [norm_mul, hW, mul_one])
  calc |∑ a, b a * imL a (star u * W) + ∑ a, b a * imL a ((q - star u) * W)|
      ≤ |∑ a, b a * imL a (star u * W)| + |∑ a, b a * imL a ((q - star u) * W)| := abs_add_le _ _
    _ ≤ Lp * ‖q - star u‖ * ‖W - u‖ + Lp * ‖q - star u‖ * ‖q - star u‖ := add_le_add h1 h2
    _ = _ := by ring

/-- The conditional first and second distance moments `E‖x - c‖`, `E‖x - c‖²`. -/
def md1 (κ : ℝ) : ℝ := ∫ y, ‖(y : ℍ[ℝ]) - 1‖ * fc κ y ∂σ
def md2 (κ : ℝ) : ℝ := ∫ y, ‖(y : ℍ[ℝ]) - 1‖ ^ 2 * fc κ y ∂σ

lemma dist_unit {c : ℍ[ℝ]} (hc : ‖c‖ = 1) (y : ℍ[ℝ]) : ‖c * y - c‖ = ‖y - 1‖ := by
  rw [show c * y - c = c * (y - 1) by noncomm_ring, norm_mul, hc, one_mul]

lemma md2_eq (κ : ℝ) : md2 κ = 2 * ∫ y, vr y * fc κ y ∂σ := by
  unfold md2; rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h := norm_sub_sq_real (y : ℍ[ℝ]) 1
  rw [unit_of y, norm_one, inner_def] at h
  simp only [star_one, mul_one] at h
  beta_reduce; rw [h]; unfold vr; ring

lemma md2_le (hκ : 1 ≤ κ) : md2 κ ≤ 4 * K / κ := by
  rw [md2_eq]; have := mean_v hκ; linarith [show 2 * (2 * K / κ) = 4 * K / κ by ring]

/-- **Jensen**: `(E‖x - c‖)² ≤ E‖x - c‖²`. -/
lemma md1_sq_le (hκ : 1 ≤ κ) : md1 κ ^ 2 ≤ md2 κ := by
  have h0 : 0 ≤ ∫ y, (‖(y : ℍ[ℝ]) - 1‖ - md1 κ) ^ 2 * fc κ y ∂σ :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (fc_nonneg hκ y)
  have h := int_sum (κ := κ) Finset.univ ![1, -(2 * md1 κ), md1 κ ^ 2]
    ![fun q : ℍ[ℝ] => ‖q - 1‖ ^ 2, fun q : ℍ[ℝ] => ‖q - 1‖, fun _ => (1 : ℝ)]
    (by intro i; fin_cases i <;> simp <;> fun_prop)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero, one_mul, mul_one] at h
  have e : ∫ y, (‖(y : ℍ[ℝ]) - 1‖ - md1 κ) ^ 2 * fc κ y ∂σ =
      ∫ y, (‖(y : ℍ[ℝ]) - 1‖ ^ 2 + (-(2 * md1 κ) * ‖(y : ℍ[ℝ]) - 1‖ + md1 κ ^ 2)) * fc κ y ∂σ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by beta_reduce; ring)
  rw [e, h, fc_int hκ] at h0
  unfold md2
  have : ∫ y, ‖(y : ℍ[ℝ]) - 1‖ * fc κ y ∂σ = md1 κ := rfl
  rw [this] at h0
  nlinarith

/-- **Remainder (fluctuation) bound**, centered form: with `x = c y`, `c = ŝ*`, and coefficients
`L_p`-Lipschitz in the link value,
`|E[Σ_p (B_p(x) - B_p(c))·F_p(x)]| ≤ Σ_p L_p (‖W_p - ŝ‖ E‖x - c‖ + E‖x - c‖²)`. -/
theorem remainder_bound (hκ : 1 ≤ κ) {ι : Type*} (T : Finset ι) {u : ℍ[ℝ]} (hu : ‖u‖ = 1)
    (W : ι → ℍ[ℝ]) (hW : ∀ p, ‖W p‖ = 1) (B : ι → ℍ[ℝ] → Fin 3 → ℝ)
    (hB : ∀ p a, Continuous fun q => B p q a) (Lp : ι → ℝ) (hL0 : ∀ p, 0 ≤ Lp p)
    (hL : ∀ p ∈ T, ∀ q : ℍ[ℝ], ‖q‖ = 1 →
      ∑ a, (B p q a - B p (star u) a) ^ 2 ≤ Lp p ^ 2 * ‖q - star u‖ ^ 2) :
    |∫ y, (∑ p ∈ T, ∑ a : Fin 3, (B p (star u * y) a - B p (star u) a) *
        imL a (star u * (y : ℍ[ℝ]) * W p)) * fc κ y ∂σ| ≤
      ∑ p ∈ T, Lp p * (‖W p - u‖ * md1 κ + md2 κ) := by
  have hc : ‖star u‖ = 1 := by rw [_root_.norm_star, hu]
  have hpt : ∀ y : S3, |∑ p ∈ T, ∑ a : Fin 3, (B p (star u * y) a - B p (star u) a) *
      imL a (star u * (y : ℍ[ℝ]) * W p)| ≤
      ∑ p ∈ T, (Lp p * ‖W p - u‖ * ‖(y : ℍ[ℝ]) - 1‖ + Lp p * ‖(y : ℍ[ℝ]) - 1‖ ^ 2) := fun y => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hq : ‖star u * (y : ℍ[ℝ])‖ = 1 := by rw [norm_mul, hc, unit_of y, one_mul]
    have h := remainder_pt hu (hW p) (fun a => B p (star u * y) a - B p (star u) a) (hL0 p)
      (hL p hp _ hq) (q := star u * y)
    rw [dist_unit hc] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  have hcont : Continuous fun y : S3 => ∑ p ∈ T, ∑ a : Fin 3,
      (B p (star u * y) a - B p (star u) a) * imL a (star u * (y : ℍ[ℝ]) * W p) :=
    continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun a _ =>
      (((hB p a).comp (continuous_const.mul continuous_subtype_val)).sub continuous_const).mul
        ((imL a).continuous_of_finiteDimensional.comp
          ((continuous_const.mul continuous_subtype_val).mul continuous_const))
  have hn1 : Continuous fun y : S3 => ‖(y : ℍ[ℝ]) - 1‖ :=
    (continuous_subtype_val.sub continuous_const).norm
  refine (abs_integral_le_integral_abs).trans ?_
  have hmono : ∫ y, |(∑ p ∈ T, ∑ a : Fin 3, (B p (star u * y) a - B p (star u) a) *
      imL a (star u * (y : ℍ[ℝ]) * W p)) * fc κ y| ∂σ ≤
      ∫ y, ∑ p ∈ T, ((Lp p * ‖W p - u‖) * (‖(y : ℍ[ℝ]) - 1‖ * fc κ y) +
        Lp p * (‖(y : ℍ[ℝ]) - 1‖ ^ 2 * fc κ y)) ∂σ := by
    refine integral_mono (integrable_cont (hcont.mul (fc_cont κ))).abs
      (integrable_cont (continuous_finset_sum _ fun p _ =>
        (continuous_const.mul (hn1.mul (fc_cont κ))).add
          (continuous_const.mul ((hn1.pow 2).mul (fc_cont κ))))) fun y => ?_
    rw [abs_mul, abs_of_nonneg (fc_nonneg hκ y)]
    have := mul_le_mul_of_nonneg_right (hpt y) (fc_nonneg hκ y)
    rw [Finset.sum_mul] at this
    refine this.trans (le_of_eq (Finset.sum_congr rfl fun p _ => by ring))
  refine hmono.trans (le_of_eq ?_)
  have ia : ∀ p : ι, Integrable (fun y : S3 => Lp p * ‖W p - u‖ * (‖(y : ℍ[ℝ]) - 1‖ * fc κ y)) σ :=
    fun p => (integrable_cont (hn1.mul (fc_cont κ))).const_mul _
  have ib : ∀ p : ι, Integrable (fun y : S3 => Lp p * (‖(y : ℍ[ℝ]) - 1‖ ^ 2 * fc κ y)) σ :=
    fun p => (integrable_cont ((hn1.pow 2).mul (fc_cont κ))).const_mul _
  have iab : ∀ p : ι, Integrable (fun y : S3 => Lp p * ‖W p - u‖ * (‖(y : ℍ[ℝ]) - 1‖ * fc κ y) +
      Lp p * (‖(y : ℍ[ℝ]) - 1‖ ^ 2 * fc κ y)) σ := fun p => (ia p).add (ib p)
  rw [integral_finsetSum T fun p _ => iab p]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_add (ia p) (ib p), integral_const_mul, integral_const_mul]
  unfold md1 md2; ring

/-- The remainder for the actual star, under the actual conditional link law. -/
theorem remainder_law (hκ : 1 ≤ κ) (U : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0)
    (B : Face (Per n) → ℍ[ℝ] → Fin 3 → ℝ) (hB : ∀ p a, Continuous fun q => B p q a)
    (Lp : Face (Per n) → ℝ) (hL0 : ∀ p, 0 ≤ Lp p)
    (hL : ∀ p ∈ through e, ∀ q : ℍ[ℝ], ‖q‖ = 1 →
      ∑ a, (B p q a - B p (cq e U) a) ^ 2 ≤ Lp p ^ 2 * ‖q - cq e U‖ ^ 2) :
    |∫ x, ∑ p ∈ through e, ∑ a : Fin 3,
        (B p x a - B p (cq e U) a) * imL a ((x : ℍ[ℝ]) * squat U p (pos e p))
          ∂law κ (cq e U) (cq_norm e U hs)| ≤
      ∑ p ∈ through e, Lp p * (‖squat U p (pos e p) - ‖sq U e‖⁻¹ • sq U e‖ * md1 κ + md2 κ) := by
  have hn0 : 0 < ‖sq U e‖ := norm_pos_iff.mpr hs
  have hu : ‖‖sq U e‖⁻¹ • sq U e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  rw [law_centered hκ]
  simp_rw [lmul_coe]
  have h := remainder_bound hκ (through e) hu (fun p => squat U p (pos e p))
    (fun p => squat_norm U p _) B hB Lp hL0 (by rw [← cq_star]; exact hL)
  rw [← cq_star] at h
  exact h

/-- **Conditional curvature bound at one link** (actual star, actual conditional law):
`|E[Σ_p B_p·F_p | exterior]| ≤ (Σ_p ‖B_p(c) - B_e‖²)^{1/2} (2(D_e - ‖s‖))^{1/2}
  + Σ_p L_p (‖W_p - ŝ‖ E‖x - c‖ + E‖x - c‖²)`, for every common `B_e`. -/
theorem curv_cond_bound (hn : 2 ≤ (n : ℕ)) (hκ : 1 ≤ κ) (U : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (B : Face (Per n) → ℍ[ℝ] → Fin 3 → ℝ) (hB : ∀ p a, Continuous fun q => B p q a)
    (Be : Fin 3 → ℝ) (Lp : Face (Per n) → ℝ) (hL0 : ∀ p, 0 ≤ Lp p)
    (hL : ∀ p ∈ through e, ∀ q : ℍ[ℝ], ‖q‖ = 1 →
      ∑ a, (B p q a - B p (cq e U) a) ^ 2 ≤ Lp p ^ 2 * ‖q - cq e U‖ ^ 2) :
    |∫ x, ∑ p ∈ through e, ∑ a : Fin 3, B p x a * imL a ((x : ℍ[ℝ]) * squat U p (pos e p))
        ∂law κ (cq e U) (cq_norm e U hs)| ≤
      √(∑ p ∈ through e, ∑ a : Fin 3, (B p (cq e U) a - Be a) ^ 2) * √(2 * (D e - ‖sq U e‖)) +
      ∑ p ∈ through e, Lp p * (‖squat U p (pos e p) - ‖sq U e‖⁻¹ • sq U e‖ * md1 κ + md2 κ) := by
  rw [star_decomp hκ U e hs B hB Be]
  refine (abs_add_le _ _).trans (add_le_add ?_ (remainder_law hκ U e hs B hB Lp hL0 hL))
  have hv := variation_bound hn hκ U e hs (fun p a => B p (cq e U) a) Be
  have hA : 0 ≤ ∑ p ∈ through e, ∑ a : Fin 3, (B p (cq e U) a - Be a) ^ 2 :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hv

end

end Foundations.Substitutions.WilsonTick.Orient
