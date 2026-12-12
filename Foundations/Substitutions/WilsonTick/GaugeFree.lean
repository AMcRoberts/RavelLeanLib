import Foundations.Substitutions.WilsonTick.SpaceTime

/-! The signed center mismatch without a gauge hypothesis.

`Jacobi.pair_signed'` needs both centers in a common local gauge (`Re c + Re c' ≥ 1`). Here the real
part of the staple is computed exactly as well, so the full mismatch is signed and gauge-free.

* `re_squat`: `Re (staple of p at e) = 1 - ½ Σ_j ‖x_j‖² + Re R₃` (`Re(q - 1) = -½ ‖q - 1‖²` for unit
  `q`; the star of backward steps does not change the real part).
* `re_sq`: `Re s_e = D_e - ½ Σ_{p ∋ e} Σ_j ‖x_j‖² + Σ_{p ∋ e} Re R₃`.
* `re_exact`: `Re c - Re c' = J_re` with
  `J_re = (-½ (Σ‖x‖² - Σ‖x'‖²) + (Σ Re R₃ - Σ Re R₃') - (‖s‖ - ‖s'‖) Re c') / ‖s‖`: `D_e` cancels, the real
  part of the center mismatch is second order in the link deviations.
* `center_exact`: `‖c - c'‖² = J_re² + Σ_a J_a²` exactly (no gauge condition).
* `pair_free`: the shared-noise coupling of the two actual conditional updates satisfies
  `β E ‖x - x'‖² ≤ (1 + 2d) β (J_re² + Σ_a J_a²) + (12/θ)(t d + (2+t) e^{-t/2} K)`.
* `lift_coupling`, `pair_kernel_free`: the same on configuration pairs, with marginals the actual
  conditional kernels `condK` (DLR, `Update.cond_expect`) and gauge-variant link distance changed only
  at `e`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Real Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

variable {n : Side}

lemma reL_apply (q : ℍ[ℝ]) : reL q = q.re := rfl

lemma reL_star (q : ℍ[ℝ]) : reL (star q) = reL q := by
  show (star q).re = q.re; simp

lemma reL_one : reL (1 : ℍ[ℝ]) = 1 := by
  show (1 : ℍ[ℝ]).re = 1; simp

lemma reL_xdev (U : Config SUtwo n) (p : Face (Per n)) (j : Fin 4) :
    reL (xdev U p j) = -(1 / 2) * ‖xdev U p j‖ ^ 2 := by
  have h := norm_sub_one_sq (qread U p j) (qread_norm U p j)
  unfold xdev
  rw [h, map_sub, reL_one, reL_apply]; ring

/-- **Real part of one staple**. -/
theorem re_squat (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    reL (squat U p k) = 1 - (1 / 2) * (‖xdev U p (k + 1)‖ ^ 2 + ‖xdev U p (k + 2)‖ ^ 2 +
      ‖xdev U p (k + 3)‖ ^ 2) + reL (R3 U p k) := by
  have hprod : qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3) =
      1 + (xdev U p (k + 1) + xdev U p (k + 2) + xdev U p (k + 3)) + R3 U p k := by
    unfold R3; abel
  have hq : reL (qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3)) =
      1 - (1 / 2) * (‖xdev U p (k + 1)‖ ^ 2 + ‖xdev U p (k + 2)‖ ^ 2 + ‖xdev U p (k + 3)‖ ^ 2) +
        reL (R3 U p k) := by
    rw [hprod, map_add, map_add, map_add, map_add, reL_one, reL_xdev, reL_xdev, reL_xdev]; ring
  unfold squat
  split_ifs
  · rw [reL_star, hq]
  · exact hq

/-- Squared deviations of the three other links of each face through `e`. -/
def sq2 (U : Config SUtwo n) (e : Edge (Site n)) : ℝ :=
  ∑ p ∈ through e, (‖xdev U p (pos e p + 1)‖ ^ 2 + ‖xdev U p (pos e p + 2)‖ ^ 2 +
    ‖xdev U p (pos e p + 3)‖ ^ 2)

/-- The real parts of the nonlinear remainders. -/
def rre (U : Config SUtwo n) (e : Edge (Site n)) : ℝ := ∑ p ∈ through e, reL (R3 U p (pos e p))

/-- **Real part of the summed staple**. -/
theorem re_sq (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) :
    reL (sq U e) = D e - (1 / 2) * sq2 U e + rre U e := by
  unfold sq sq2 rre
  rw [map_sum, D_through hn]
  simp_rw [re_squat]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.mul_sum]

lemma cq_re (U : Config SUtwo n) (e : Edge (Site n)) : ‖sq U e‖ * reL (cq e U) = reL (sq U e) := by
  unfold cq
  rw [map_smul, reL_star, smul_eq_mul]
  by_cases hs : sq U e = 0
  · simp [hs]
  · field_simp

/-- The gauge-free real part of the center mismatch. -/
def Jre (U U' : Config SUtwo n) (e : Edge (Site n)) : ℝ :=
  (-(1 / 2) * (sq2 U e - sq2 U' e) + (rre U e - rre U' e) - (‖sq U e‖ - ‖sq U' e‖) * reL (cq e U')) /
    ‖sq U e‖

/-- **Exact real part**: `Re c - Re c' = J_re` (the `D_e` terms cancel). -/
theorem re_exact (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n))
    (hs : 0 < ‖sq U e‖) : reL (cq e U) - reL (cq e U') = Jre U U' e := by
  have h1 := cq_re U e
  have h2 := cq_re U' e
  rw [re_sq hn] at h1 h2
  unfold Jre
  rw [eq_div_iff hs.ne']
  linarith

/-- **Gauge-free exact center mismatch**: `‖c - c'‖² = J_re² + Σ_a J_a²`. -/
theorem center_exact (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n))
    (hs : 0 < ‖sq U e‖) :
    ‖cq e U - cq e U'‖ ^ 2 = Jre U U' e ^ 2 + ∑ a : Fin 3, Jc U U' e a ^ 2 := by
  rw [norm_split]
  have hre := re_exact hn U U' e hs
  rw [reL_apply, reL_apply] at hre
  rw [hre]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [dIm_exact hn U U' e a (D_ne hn e) hs]

/-- **Paired coupling, gauge-free**. -/
theorem pair_free (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n)) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ γ : Measure (S3 × S3),
      γ.map Prod.fst = law (β * ‖sq U e‖) (cq e U) (cq_norm e U (norm_pos_iff.mp (by linarith))) ∧
      γ.map Prod.snd = law (β * ‖sq U' e‖) (cq e U') (cq_norm e U' (norm_pos_iff.mp (by linarith))) ∧
      ∫⁻ q, ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (β * (Jre U U' e ^ 2 + ∑ a : Fin 3, Jc U U' e a ^ 2) *
            (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
          12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K)) :=
  pair_refined_gen U U' e hβ hθ hβθ hs hs' ht
    (le_of_eq (center_exact hn U U' e (by linarith)))

/-! ### Lifting a coupling to configuration pairs -/

/-- **Lift**: any coupling `γ` of the two centered link laws gives a coupling of the actual
conditional kernels on configuration pairs; the gauge-variant link distance changes only at `e`. -/
theorem lift_coupling {β : ℝ} (hβ : 0 ≤ β) (U U' : Config SUtwo n) (e : Edge (Site n))
    (hs : sq U e ≠ 0) (hs' : sq U' e ≠ 0) (hκ : 1 ≤ β * ‖sq U e‖) (γ : Measure (S3 × S3))
    (h1 : γ.map Prod.fst = law (β * ‖sq U e‖) (cq e U) (cq_norm e U hs))
    (h2 : γ.map Prod.snd = law (β * ‖sq U' e‖) (cq e U') (cq_norm e U' hs')) {X : ℝ} (hX0 : 0 ≤ X)
    (hX : ∫⁻ q, ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ ≤ ENNReal.ofReal X) :
    ∃ Γ : Measure (Config SUtwo n × Config SUtwo n),
      Γ.map Prod.fst = condK β U e hs ∧ Γ.map Prod.snd = condK β U' e hs' ∧
      ∫⁻ q, ENNReal.ofReal (β * ∑ l, dlink q.1 q.2 l ^ 2) ∂Γ ≤
        ENNReal.ofReal (β * ∑ l ∈ univ.erase e, dlink U U' l ^ 2 + 2 * X) := by
  set g2 : S3 × S3 → Config SUtwo n × Config SUtwo n := fun q => (resamp U e q.1, resamp U' e q.2)
  have hg2 : Measurable g2 :=
    ((resamp_meas U e).comp measurable_fst).prodMk ((resamp_meas U' e).comp measurable_snd)
  refine ⟨γ.map g2, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hg2]
    have : Prod.fst ∘ g2 = resamp U e ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (resamp_meas U e) measurable_fst, h1]; rfl
  · rw [Measure.map_map measurable_snd hg2]
    have : Prod.snd ∘ g2 = resamp U' e ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (resamp_meas U' e) measurable_snd, h2]; rfl
  · have hγ : γ Set.univ = 1 := by
      have := congrArg (fun μ : Measure S3 => μ Set.univ) h1
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
      rw [this, law_univ hκ]
    have hmeasF : Measurable fun q : Config SUtwo n × Config SUtwo n =>
        ENNReal.ofReal (β * ∑ l, dlink q.1 q.2 l ^ 2) := by
      apply ENNReal.measurable_ofReal.comp
      refine measurable_const.mul (Finset.measurable_sum _ fun l _ => ?_)
      unfold dlink
      have : Continuous fun q : Config SUtwo n × Config SUtwo n =>
          ‖SUtwo.mat (q.1 l) - SUtwo.mat (q.2 l)‖ ^ 2 := by fun_prop
      exact this.measurable
    rw [lintegral_map hmeasF hg2]
    simp only [g2, dlink_resamp]
    set R0 := ∑ l ∈ univ.erase e, dlink U U' l ^ 2
    have hR0 : 0 ≤ R0 := Finset.sum_nonneg fun l _ => sq_nonneg _
    have hsplit : ∀ q : S3 × S3, ENNReal.ofReal (β * (R0 + 2 * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2)) =
        ENNReal.ofReal (β * R0) + 2 * ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) := fun q => by
      rw [mul_add, ENNReal.ofReal_add (mul_nonneg hβ hR0) (mul_nonneg hβ (by positivity)),
        show β * (2 * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) = 2 * (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) by ring,
        ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    simp_rw [hsplit]
    have hmq : Measurable fun q : S3 × S3 => ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) := by
      apply ENNReal.measurable_ofReal.comp
      exact (continuous_const.mul (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm.pow 2)).measurable
    rw [lintegral_add_right _ (hmq.const_mul _), lintegral_const, hγ, mul_one,
      lintegral_const_mul _ hmq]
    calc ENNReal.ofReal (β * R0) + 2 * ∫⁻ q, ENNReal.ofReal (β * ‖(q.1 : ℍ[ℝ]) - q.2‖ ^ 2) ∂γ
        ≤ ENNReal.ofReal (β * R0) + 2 * ENNReal.ofReal X := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (mul_nonneg hβ hR0) (mul_nonneg (by norm_num) hX0)]

/-- **Gauge-free coupled conditional update on the paired block**. -/
theorem pair_kernel_free (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n)) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ Γ : Measure (Config SUtwo n × Config SUtwo n),
      Γ.map Prod.fst = condK β U e (norm_pos_iff.mp (by linarith)) ∧
      Γ.map Prod.snd = condK β U' e (norm_pos_iff.mp (by linarith)) ∧
      ∫⁻ q, ENNReal.ofReal (β * ∑ l, dlink q.1 q.2 l ^ 2) ∂Γ ≤
        ENNReal.ofReal (β * ∑ l ∈ univ.erase e, dlink U U' l ^ 2 +
          2 * (β * (Jre U U' e ^ 2 + ∑ a : Fin 3, Jc U U' e a ^ 2) *
              (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
            12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K))) := by
  have hκ : 1 ≤ β * ‖sq U e‖ := hβθ.trans (by gcongr)
  obtain ⟨γ, h1, h2, h3⟩ := pair_free hn U U' e hβ hθ hβθ hs hs' ht
  have hK : 16 ≤ K := K_ge
  have hX0 : 0 ≤ β * (Jre U U' e ^ 2 + ∑ a : Fin 3, Jc U U' e a ^ 2) *
      (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
      12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K) := by
    have hJ : 0 ≤ Jre U U' e ^ 2 + ∑ a : Fin 3, Jc U U' e a ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have h8 : 0 ≤ 8 * K * ‖sq U e - sq U' e‖ / θ :=
      div_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) hθ.le
    have h12 : 0 ≤ 12 / θ := div_nonneg (by norm_num) hθ.le
    have h3' : 0 ≤ (2 + t) * Real.exp (-(t / 2)) * K :=
      mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (by linarith)
    exact add_nonneg (mul_nonneg (mul_nonneg hβ.le hJ) (by linarith))
      (mul_nonneg h12 (add_nonneg (mul_nonneg ht h8) h3'))
  exact lift_coupling hβ.le U U' e _ _ hκ γ h1 h2 hX0 h3

end

end Foundations.Substitutions.WilsonTick.Orient
