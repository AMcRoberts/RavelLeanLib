import Foundations.Substitutions.WilsonTick.Conditional

/-! The link bound on the actual Wilson law: distance of a link from its staple center.

For `G = SUtwo`, the staple center (as a matrix) is `Ĉ_e = (√2 / ‖S_e‖) S_e*` (`ctr`); it is `φ c`
with `c = s̄ / ‖s‖` the unit-quaternion center. The squared distance `β ‖U_e - Ĉ_e‖²` is `cdev`.

* `ctr_φ`, `cdist`: `Ĉ_e = φ c`, `‖U_e - Ĉ_e‖ = √2 ‖x - c‖` (`U_e = Φ x`).
* `cdev_eq`: `‖s_e‖ · β ‖U_e - Ĉ_e‖² = 4 κ_e v_e` (exact, also when `s_e = 0`).
* `law_center`: for `β > 0`, `θ > 0`, `β θ ≥ 1`,
  `E_β[β ‖U_e - Ĉ_e‖² ; |s_e| ≥ θ] ≤ (8K/θ) · P_β(|s_e| ≥ θ)` (unnormalized), under the actual
  finite-volume SU(2) Wilson measure.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.SU2 (φ φ_mul φ_star φ_trace φ_add φ_dist)
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Quaternion Real Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The staple center, as a matrix. -/
def ctr (e : Edge (Site n)) (U : Config SUtwo n) : SUtwo.Mat :=
  (√2 / ‖stapleSum U e‖) • star (stapleSum U e)

/-- The unit-quaternion center `s̄ / ‖s‖` (`0` if `s = 0`). -/
def cq (e : Edge (Site n)) (U : Config SUtwo n) : ℍ[ℝ] := ‖sq U e‖⁻¹ • star (sq U e)

/-- The squared distance of the link from its center. -/
def cdev (β : ℝ) (e : Edge (Site n)) (U : Config SUtwo n) : ℝ :=
  β * ‖SUtwo.mat (U e) - ctr e U‖ ^ 2

lemma ctr_φ (e : Edge (Site n)) (U : Config SUtwo n) : ctr e U = φ (cq e U) := by
  unfold ctr cq
  rw [norm_stapleSum, stapleSum_q, φ_smul, φ_star]
  have : √2 / (√2 * ‖sq U e‖) = ‖sq U e‖⁻¹ := by
    rw [div_mul_eq_div_div, div_self (by positivity), one_div]
  rw [this]; rfl

lemma mat_lift (U : Config SUtwo n) (e : Edge (Site n)) :
    SUtwo.mat (U e) = φ (lift (U e)) := by
  rw [← mat_Φ, Φ_lift]

lemma cdist (e : Edge (Site n)) (U : Config SUtwo n) :
    ‖SUtwo.mat (U e) - ctr e U‖ = √2 * ‖(lift (U e) : ℍ[ℝ]) - cq e U‖ := by
  rw [ctr_φ, mat_lift]; exact φ_dist _ _

lemma cq_norm (e : Edge (Site n)) (U : Config SUtwo n) (hs : sq U e ≠ 0) : ‖cq e U‖ = 1 := by
  have hn : 0 < ‖sq U e‖ := norm_pos_iff.mpr hs
  unfold cq; rw [norm_smul, norm_star, norm_inv, norm_norm]; field_simp

lemma dev_pair (_hn : 2 ≤ (n : ℕ)) (β : ℝ) (e : Edge (Site n)) (U : Config SUtwo n) :
    dev β e U = β * ‖sq U e‖ - β * inner ℝ (lift (U e) : ℍ[ℝ]) (star (sq U e)) := by
  unfold dev
  rw [kap_eq]
  have h := pairing_Φ (lift (U e)) (sq U e) (stapleSum U e) (stapleSum_q U e)
  rw [repDim_two, Φ_lift] at h
  rw [h]

/-- **Exact identity**: `‖s‖ · β ‖U - Ĉ‖² = 4 κ v`. -/
theorem cdev_eq (hn : 2 ≤ (n : ℕ)) (β : ℝ) (e : Edge (Site n)) (U : Config SUtwo n) :
    ‖sq U e‖ * cdev β e U = 4 * dev β e U := by
  rw [dev_pair hn]
  unfold cdev
  rw [cdist, mul_pow, Real.sq_sqrt (by norm_num)]
  by_cases hs : sq U e = 0
  · simp [hs, cq]
  · have hl : ‖(lift (U e) : ℍ[ℝ])‖ = 1 := lift_norm _
    rw [Radial.dist_center _ _ hl (cq_norm e U hs)]
    have hns : 0 < ‖sq U e‖ := norm_pos_iff.mpr hs
    have hi : inner ℝ (lift (U e) : ℍ[ℝ]) (star (sq U e)) =
        ‖sq U e‖ * inner ℝ (lift (U e) : ℍ[ℝ]) (cq e U) := by
      unfold cq; rw [inner_smul_right]; field_simp
    rw [hi]; ring

lemma dev_nonneg (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 ≤ β) (e : Edge (Site n)) (U : Config SUtwo n) :
    0 ≤ dev β e U := by
  have h := cdev_eq hn β e U
  have hc : 0 ≤ cdev β e U := mul_nonneg hβ (sq_nonneg _)
  nlinarith [norm_nonneg (sq U e)]

lemma cdev_bound {β : ℝ} (hβ : 0 ≤ β) (e : Edge (Site n)) (U : Config SUtwo n) :
    |cdev β e U| ≤ 8 * β := by
  have hc : ‖cq e U‖ ≤ 1 := by
    by_cases hs : sq U e = 0
    · simp [cq, hs]
    · rw [cq_norm e U hs]
  have hd : ‖(lift (U e) : ℍ[ℝ]) - cq e U‖ ≤ 2 := by
    have := norm_sub_le (lift (U e) : ℍ[ℝ]) (cq e U); rw [lift_norm] at this; linarith
  unfold cdev
  rw [cdist, abs_of_nonneg (mul_nonneg hβ (sq_nonneg _)), mul_pow, Real.sq_sqrt (by norm_num)]
  have : ‖(lift (U e) : ℍ[ℝ]) - cq e U‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ((lift (U e) : ℍ[ℝ]) - cq e U)]
  nlinarith

lemma cdev_meas (β : ℝ) (e : Edge (Site n)) : Measurable (cdev (n := n) β e) := by
  have hS := stapleSum_cont (G := SUtwo) (n := n) e
  have hg : Continuous fun p : ℝ × Config SUtwo n =>
      β * ‖SUtwo.mat (p.2 e) - p.1 • star (stapleSum p.2 e)‖ ^ 2 := by fun_prop
  exact Continuous.measurable2
    (c := fun (a : ℝ) (V : Config SUtwo n) => β * ‖SUtwo.mat (V e) - a • star (stapleSum V e)‖ ^ 2)
    (f := fun U => √2 / ‖stapleSum U e‖) (g := id) hg
    (measurable_const.div hS.norm.measurable) measurable_id

/-- **Link bound on the actual Wilson law**:
`E_β[β ‖U_e - Ĉ_e‖² ; |s_e| ≥ θ] ≤ (8K/θ) · P_β(|s_e| ≥ θ)`. -/
theorem law_center (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hθ : 0 < θ)
    (hβθ : 1 ≤ β * θ) (e : Edge (Site n)) :
    ∫ U, bare β U * (cdev β e U * big β (β * θ) e U) ∂prior SUtwo n ≤
      8 * K / θ * ∫ U, bare β U * big β (β * θ) e U ∂prior SUtwo n := by
  have hb1 : ∀ U : Config SUtwo n, |bare β U| ≤ 1 := fun U => by
    rw [abs_of_pos (bare_pos β U)]; exact bare_le_one hβ.le U
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn (dev_cont (n := n) β e).continuousOn
  have hD' : ∀ U, |dev β e U| ≤ D := fun U => by simpa using hD U (Set.mem_univ _)
  have hint1 : Integrable (fun U : Config SUtwo n => bare β U * (cdev β e U * big β (β * θ) e U))
      (prior SUtwo n) :=
    Integrable.of_bound ((measurable_bare β).mul ((cdev_meas β e).mul (big_meas β _ e))).aestronglyMeasurable
      (8 * β) (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have := hb1 U; have := cdev_bound hβ.le e U; have := big_bound β (β * θ) e U
        calc |bare β U| * (|cdev β e U| * |big β (β * θ) e U|) ≤ 1 * (8 * β * 1) := by gcongr
          _ = 8 * β := by ring)
  have hint2 : Integrable (fun U : Config SUtwo n => bare β U * (dev β e U * big β (β * θ) e U))
      (prior SUtwo n) :=
    Integrable.of_bound ((measurable_bare β).mul ((dev_cont β e).measurable.mul (big_meas β _ e))).aestronglyMeasurable
      D (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have := hb1 U; have := hD' U; have := big_bound β (β * θ) e U
        have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD' U)
        calc |bare β U| * (|dev β e U| * |big β (β * θ) e U|) ≤ 1 * (D * 1) := by gcongr
          _ = D := by ring)
  have hpt : ∀ U, bare β U * (cdev β e U * big β (β * θ) e U) ≤
      4 / θ * (bare β U * (dev β e U * big β (β * θ) e U)) := fun U => by
    have hb := bare_pos β U
    unfold big
    split_ifs with hk
    · rw [kap_eq] at hk
      have hs : θ ≤ ‖sq U e‖ := le_of_mul_le_mul_left hk hβ
      have hns : 0 < ‖sq U e‖ := lt_of_lt_of_le hθ hs
      have heq := cdev_eq hn β e U
      have hdev := dev_nonneg hn hβ.le e U
      have hc : cdev β e U = 4 * dev β e U / ‖sq U e‖ := by field_simp; linarith
      rw [hc]
      have : 4 * dev β e U / ‖sq U e‖ ≤ 4 * dev β e U / θ :=
        div_le_div_of_nonneg_left (by positivity) hθ hs
      have h2 : 4 * dev β e U / θ = 4 / θ * dev β e U := by ring
      nlinarith
    · simp
  calc ∫ U, bare β U * (cdev β e U * big β (β * θ) e U) ∂prior SUtwo n
      ≤ ∫ U, 4 / θ * (bare β U * (dev β e U * big β (β * θ) e U)) ∂prior SUtwo n :=
        integral_mono hint1 (hint2.const_mul _) hpt
    _ = 4 / θ * ∫ U, bare β U * (dev β e U * big β (β * θ) e U) ∂prior SUtwo n :=
        integral_const_mul _ _
    _ ≤ 4 / θ * (2 * K * ∫ U, bare β U * big β (β * θ) e U ∂prior SUtwo n) :=
        mul_le_mul_of_nonneg_left (law_mean hn hβ.le hβθ e) (by positivity)
    _ = 8 * K / θ * ∫ U, bare β U * big β (β * θ) e U ∂prior SUtwo n := by ring

end

end Foundations.Substitutions.WilsonTick.Orient
