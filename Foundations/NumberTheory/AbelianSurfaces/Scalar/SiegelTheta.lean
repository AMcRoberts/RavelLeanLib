import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThetaInversion

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti

open Matrix Complex Real Topology Filter
open scoped Matrix.Norms.Elementwise UpperHalfPlane Classical

noncomputable section

/-! ### 3. Full Multivariable Holomorphy (`AnalyticAt ℂ`) on `SiegelHalf` -/

/-- Coordinates for the elementwise norm used by the power series. -/
abbrev ThetaCoords := Fin 2 → Fin 2 → ℂ

/-- Continuous linear map `H ↦ π i nᵀ H n` on `Plane`. -/
def quadFormCLM (n : Fin 2 → ℤ) : ThetaCoords →L[ℂ] ℂ where
  toFun H := (Real.pi : ℂ) * Complex.I * quadForm H n
  map_add' H₁ H₂ := (congrArg ((Real.pi : ℂ) * Complex.I * ·) (quadForm_add H₁ H₂ n)).trans
    (mul_add _ _ _)
  map_smul' c H := (congrArg ((Real.pi : ℂ) * Complex.I * ·) (quadForm_smul c H n)).trans
    (mul_left_comm _ _ _)
  cont := by
    have ev (i j : Fin 2) : Continuous (fun H : ThetaCoords => H i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ =>
        (continuous_const.mul (ev i j)).mul continuous_const)

theorem norm_quadFormCLM_le (n : Fin 2 → ℤ) :
    ‖quadFormCLM n‖ ≤ 2 * Real.pi * intNormSq n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [intNormSq_nonneg n])
  intro H
  change ‖(Real.pi : ℂ) * Complex.I * quadForm H n‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one]
  calc Real.pi * ‖quadForm H n‖
      ≤ Real.pi * (2 * ‖H‖ * intNormSq n) := mul_le_mul_of_nonneg_left (norm_quadForm_le H n) Real.pi_pos.le
    _ = 2 * Real.pi * intNormSq n * ‖H‖ := by ring

/-- The `k`-th multilinear term `H ↦ ∏ j : Fin k, quadFormCLM n (H j)`. -/
def quadFormMultilinear (n : Fin 2 → ℤ) (k : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin k => ThetaCoords) ℂ :=
  ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ) |>.compContinuousLinearMap (fun _ => quadFormCLM n)

theorem quadFormMultilinear_apply (n : Fin 2 → ℤ) (k : ℕ) (H : Fin k → ThetaCoords) :
    quadFormMultilinear n k H = ∏ j : Fin k, quadFormCLM n (H j) := by
  simp [quadFormMultilinear]

theorem norm_quadFormMultilinear_le (n : Fin 2 → ℤ) (k : ℕ) :
    ‖quadFormMultilinear n k‖ ≤ (2 * Real.pi * intNormSq n) ^ k := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity [intNormSq_nonneg n])
  intro H
  rw [quadFormMultilinear_apply, norm_prod]
  calc ∏ j : Fin k, ‖quadFormCLM n (H j)‖
      ≤ ∏ j : Fin k, (2 * Real.pi * intNormSq n * ‖H j‖) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          exact (quadFormCLM n).le_opNorm (H j) |>.trans
            (mul_le_mul_of_nonneg_right (norm_quadFormCLM_le n) (norm_nonneg _))
    _ = (2 * Real.pi * intNormSq n) ^ k * ∏ j : Fin k, ‖H j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Explicit `FormalMultilinearSeries ℂ ThetaCoords ℂ` for `siegelTheta` centered at `Z₀ ∈ SiegelHalf`. -/
def siegelThetaSeries (Z₀ : Plane) : FormalMultilinearSeries ℂ ThetaCoords ℂ := fun k =>
  ((k.factorial : ℂ)⁻¹) •
    ∑' n : Fin 2 → ℤ, siegelThetaTerm Z₀ n • quadFormMultilinear n k

set_option maxHeartbeats 1200000 in
/-- **Multivariable Analyticity of `siegelTheta` on `SiegelHalf`**:
for EVERY `Z₀ ∈ SiegelHalf`, `siegelTheta` admits `siegelThetaSeries Z₀` as a convergent
multilinear power series on an open ball in `Plane = M₂(ℂ)` around `Z₀`! -/
theorem siegelTheta_analyticAt {Z₀ : Plane} (hZ₀ : Z₀ ∈ SiegelHalf) :
    AnalyticAt ℂ siegelTheta Z₀ := by
  change AnalyticAt ℂ (fun Z : ThetaCoords => siegelTheta Z) Z₀
  obtain ⟨c, hc, hlow⟩ := siegelHalf_eigen_lower hZ₀
  let r : NNReal := ⟨c / 4, by positivity⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by change 0 < c / 4; positivity
  -- Dominating summable function on `ℤ²` with radius `r = c / 4`:
  have hdom_sum : Summable (fun n : Fin 2 → ℤ => Real.exp (-(Real.pi * (c / 2)) * intNormSq n)) :=
    summable_exp_neg_intNormSq (by positivity)
  have hterm_le (n : Fin 2 → ℤ) :
      ‖siegelThetaTerm Z₀ n‖ ≤ Real.exp (-Real.pi * c * intNormSq n) := by
    rw [norm_siegelThetaTerm]
    apply Real.exp_le_exp.mpr
    have := hlow (fun i => (n i : ℝ))
    rw [mul_assoc (-Real.pi)]
    exact mul_le_mul_of_nonpos_left this (neg_nonpos.mpr Real.pi_pos.le)
  have hpow_le (k : ℕ) (n : Fin 2 → ℤ) :
      ((k.factorial : ℝ)⁻¹) * (‖siegelThetaTerm Z₀ n‖ * (2 * Real.pi * intNormSq n) ^ k) *
          (r : ℝ) ^ k ≤
        Real.exp (-(Real.pi * (c / 2)) * intNormSq n) := by
    have hx : 0 ≤ 2 * Real.pi * (r : ℝ) * intNormSq n := by
      have := intNormSq_nonneg n; positivity
    have hexp_ge : (2 * Real.pi * (r : ℝ) * intNormSq n) ^ k / (k.factorial : ℝ) ≤
        Real.exp (2 * Real.pi * (r : ℝ) * intNormSq n) :=
      Real.pow_div_factorial_le_exp _ hx k
    have hpow_eq : ((k.factorial : ℝ)⁻¹) * (2 * Real.pi * intNormSq n) ^ k * (r : ℝ) ^ k =
        (2 * Real.pi * (r : ℝ) * intNormSq n) ^ k / (k.factorial : ℝ) := by
      rw [div_eq_inv_mul, mul_assoc, ← mul_pow]
      congr 2; ring
    have hcomb : -Real.pi * c * intNormSq n + 2 * Real.pi * (r : ℝ) * intNormSq n =
        -(Real.pi * (c / 2)) * intNormSq n := by
      change -Real.pi * c * intNormSq n + 2 * Real.pi * (c / 4) * intNormSq n = _
      ring
    calc ((k.factorial : ℝ)⁻¹) * (‖siegelThetaTerm Z₀ n‖ * (2 * Real.pi * intNormSq n) ^ k) *
            (r : ℝ) ^ k
        = ‖siegelThetaTerm Z₀ n‖ *
            (((k.factorial : ℝ)⁻¹) * (2 * Real.pi * intNormSq n) ^ k * (r : ℝ) ^ k) := by ring
      _ ≤ Real.exp (-Real.pi * c * intNormSq n) *
            Real.exp (2 * Real.pi * (r : ℝ) * intNormSq n) := by
          rw [hpow_eq]
          exact mul_le_mul (hterm_le n) hexp_ge (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-(Real.pi * (c / 2)) * intNormSq n) := by
          rw [← Real.exp_add, hcomb]
  have hsumm_k (k : ℕ) : Summable (fun n : Fin 2 → ℤ =>
      ‖siegelThetaTerm Z₀ n • quadFormMultilinear n k‖) := by
    have hrk : 0 < (r : ℝ) ^ k := pow_pos hr_pos k
    have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (hdom_sum.mul_left ((k.factorial : ℝ) * ((r : ℝ) ^ k)⁻¹))
    rw [norm_smul]
    have h1 := hpow_le k n
    have h2 : ‖siegelThetaTerm Z₀ n‖ * ‖quadFormMultilinear n k‖ ≤
        ‖siegelThetaTerm Z₀ n‖ * (2 * Real.pi * intNormSq n) ^ k :=
      mul_le_mul_of_nonneg_left (norm_quadFormMultilinear_le n k) (norm_nonneg _)
    have h3 : ‖siegelThetaTerm Z₀ n‖ * (2 * Real.pi * intNormSq n) ^ k ≤
        (k.factorial : ℝ) * ((r : ℝ) ^ k)⁻¹ * Real.exp (-(Real.pi * (c / 2)) * intNormSq n) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hfac.le (inv_nonneg.mpr hrk.le))
      have hsimp : (k.factorial : ℝ) * ((r : ℝ) ^ k)⁻¹ *
          ((k.factorial : ℝ)⁻¹ * (‖siegelThetaTerm Z₀ n‖ * (2 * Real.pi * intNormSq n) ^ k) *
            (r : ℝ) ^ k) =
          ‖siegelThetaTerm Z₀ n‖ * (2 * Real.pi * intNormSq n) ^ k := by
        field_simp [hfac.ne', hrk.ne']
      rwa [hsimp] at hmul
    exact h2.trans h3
  -- Radius lower bound `r ≤ (siegelThetaSeries Z₀).radius`:
  let C : ℝ := ∑' n : Fin 2 → ℤ, Real.exp (-(Real.pi * (c / 2)) * intNormSq n)
  have hrad : (r : ENNReal) ≤ (siegelThetaSeries Z₀).radius := by
    apply (siegelThetaSeries Z₀).le_radius_of_bound C
    intro k
    unfold siegelThetaSeries
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have htsum_le : ‖∑' n : Fin 2 → ℤ, siegelThetaTerm Z₀ n • quadFormMultilinear n k‖ ≤
        ∑' n : Fin 2 → ℤ, ‖siegelThetaTerm Z₀ n • quadFormMultilinear n k‖ :=
      norm_tsum_le_tsum_norm (hsumm_k k)
    calc (k.factorial : ℝ)⁻¹ * ‖∑' n : Fin 2 → ℤ, siegelThetaTerm Z₀ n • quadFormMultilinear n k‖ *
            (r : ℝ) ^ k
        ≤ (k.factorial : ℝ)⁻¹ *
            (∑' n : Fin 2 → ℤ, ‖siegelThetaTerm Z₀ n • quadFormMultilinear n k‖) * (r : ℝ) ^ k := by
          gcongr
      _ = ∑' n : Fin 2 → ℤ, (k.factorial : ℝ)⁻¹ *
            ‖siegelThetaTerm Z₀ n • quadFormMultilinear n k‖ * (r : ℝ) ^ k := by
          rw [← tsum_mul_left, ← tsum_mul_right]
      _ ≤ ∑' n : Fin 2 → ℤ, Real.exp (-(Real.pi * (c / 2)) * intNormSq n) := by
          refine Summable.tsum_le_tsum (fun n => ?_)
            (((hsumm_k k).mul_left _).mul_right _) hdom_sum
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_quadFormMultilinear_le n k) (norm_nonneg _))
              (by positivity))
            (by positivity)).trans (hpow_le k n)
  -- Power series sum equals `siegelTheta (Z₀ + Matrix.of H)` on `eball 0 r` by Fubini!
  refine ⟨siegelThetaSeries Z₀, (r : ENNReal), ⟨hrad, ENNReal.coe_pos.mpr hr_pos, fun {H} hH => ?_⟩⟩
  have hH_lt : ‖H‖ < (r : ℝ) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hH
    exact_mod_cast ENNReal.coe_lt_coe.mp hH
  -- Evaluate `siegelThetaSeries Z₀ k (fun _ => H)` via continuous evaluation
  have heval (k : ℕ) : siegelThetaSeries Z₀ k (fun _ : Fin k => H) =
      ∑' n : Fin 2 → ℤ, siegelThetaTerm Z₀ n *
        ((quadFormCLM n H) ^ k / (k.factorial : ℂ)) := by
    let ev : ContinuousMultilinearMap ℂ (fun _ : Fin k => ThetaCoords) ℂ →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => ThetaCoords) ℂ (fun _ => H)
    have hsum_ml := (hsumm_k k).of_norm
    change ((k.factorial : ℂ)⁻¹) *
        ev (∑' n : Fin 2 → ℤ, siegelThetaTerm Z₀ n • quadFormMultilinear n k) = _
    rw [ev.map_tsum hsum_ml, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    change ((k.factorial : ℂ)⁻¹) * (siegelThetaTerm Z₀ n * quadFormMultilinear n k (fun _ => H)) = _
    rw [quadFormMultilinear_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  -- Joint summability on `ℕ × (Fin 2 → ℤ)` for Fubini
  let term : ℕ × (Fin 2 → ℤ) → ℂ := fun p =>
    siegelThetaTerm Z₀ p.2 * ((quadFormCLM p.2 H) ^ p.1 / (p.1.factorial : ℂ))
  have hterm_norm (k : ℕ) (n : Fin 2 → ℤ) :
      ‖term (k, n)‖ ≤ Real.exp (-Real.pi * c * intNormSq n) *
        ((2 * Real.pi * (r : ℝ) * intNormSq n) ^ k / (k.factorial : ℝ)) := by
    dsimp only [term]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have h1 : ‖quadFormCLM n H‖ ≤ 2 * Real.pi * (r : ℝ) * intNormSq n := by
      calc ‖quadFormCLM n H‖
          ≤ ‖quadFormCLM n‖ * ‖H‖ := (quadFormCLM n).le_opNorm H
        _ ≤ (2 * Real.pi * intNormSq n) * (r : ℝ) :=
            mul_le_mul (norm_quadFormCLM_le n) hH_lt.le (norm_nonneg H)
              (by positivity [intNormSq_nonneg n])
        _ = 2 * Real.pi * (r : ℝ) * intNormSq n := by ring
    exact mul_le_mul (hterm_le n)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 k) (by positivity))
      (by positivity) (Real.exp_pos _).le
  have hjoint : Summable (fun p : ℕ × (Fin 2 → ℤ) => ‖term p‖) := by
    have hinner : ∀ n : Fin 2 → ℤ,
        Summable (fun k : ℕ => ‖term (k, n)‖) := fun n => by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hterm_norm k n) ?_
      exact (Real.summable_pow_div_factorial (2 * Real.pi * (r : ℝ) * intNormSq n)).mul_left _
    have houter : Summable (fun n : Fin 2 → ℤ => ∑' k : ℕ, ‖term (k, n)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) hdom_sum
      have hexp_sum := (NormedSpace.expSeries_div_hasSum_exp (2 * Real.pi * (r : ℝ) * intNormSq n)).mul_left
        (Real.exp (-Real.pi * c * intNormSq n))
      have hcomb : -Real.pi * c * intNormSq n + 2 * Real.pi * (r : ℝ) * intNormSq n =
          -(Real.pi * (c / 2)) * intNormSq n := by
        change -Real.pi * c * intNormSq n + 2 * Real.pi * (c / 4) * intNormSq n = _
        ring
      calc ∑' k : ℕ, ‖term (k, n)‖
          ≤ ∑' k : ℕ, Real.exp (-Real.pi * c * intNormSq n) *
              ((2 * Real.pi * (r : ℝ) * intNormSq n) ^ k / (k.factorial : ℝ)) :=
            Summable.tsum_le_tsum (fun k => hterm_norm k n) (hinner n) hexp_sum.summable
        _ = Real.exp (-Real.pi * c * intNormSq n) *
              Real.exp (2 * Real.pi * (r : ℝ) * intNormSq n) := by
                rw [← Real.exp_eq_exp_ℝ] at hexp_sum
                exact hexp_sum.tsum_eq
        _ = Real.exp (-(Real.pi * (c / 2)) * intNormSq n) := by rw [← Real.exp_add, hcomb]
    have hswap : Summable (fun p : (Fin 2 → ℤ) × ℕ => ‖term (p.2, p.1)‖) :=
      (summable_prod_of_nonneg (f := fun p : (Fin 2 → ℤ) × ℕ => ‖term (p.2, p.1)‖) (fun _ => norm_nonneg _)).mpr ⟨hinner, houter⟩
    exact hswap.prod_symm
  -- Swap `∑_k` and `∑_n` via `Summable.hasSum_iff_tendsto` / `tsum_comm`
  have hjointC : Summable term := hjoint.of_norm
  have hrow (n : Fin 2 → ℤ) :
      ∑' k : ℕ, term (k, n) = siegelThetaTerm (Z₀ + Matrix.of H) n := by
    dsimp only [term]
    rw [tsum_mul_left]
    have hexp : ∑' k : ℕ, (quadFormCLM n H) ^ k / (k.factorial : ℂ) =
        Complex.exp (quadFormCLM n H) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    rw [hexp]
    unfold siegelThetaTerm
    change Complex.exp ((Real.pi : ℂ) * Complex.I * quadForm Z₀ n) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * quadForm (Matrix.of H) n) = _
    rw [← Complex.exp_add, ← mul_add, ← quadForm_add]
  have hsum_k : Summable (fun k : ℕ => siegelThetaSeries Z₀ k (fun _ : Fin k => H)) := by
    simp_rw [heval]
    exact hjointC.prod
  have htsum_eq : ∑' k : ℕ, siegelThetaSeries Z₀ k (fun _ : Fin k => H) =
      siegelTheta (Z₀ + Matrix.of H) := by
    simp_rw [heval]
    calc ∑' k : ℕ, ∑' n : Fin 2 → ℤ, term (k, n)
        = ∑' n : Fin 2 → ℤ, ∑' k : ℕ, term (k, n) :=
          (Summable.tsum_comm (f := fun k n => term (k, n)) hjointC).symm
      _ = ∑' n : Fin 2 → ℤ, siegelThetaTerm (Z₀ + Matrix.of H) n := tsum_congr hrow
      _ = siegelTheta (Z₀ + Matrix.of H) := rfl
  exact htsum_eq ▸ hsum_k.hasSum

theorem siegelTheta4_analyticAt {Z₀ : Plane} (hZ₀ : Z₀ ∈ SiegelHalf) :
    AnalyticAt ℂ siegelTheta4 Z₀ :=
  (siegelTheta_analyticAt hZ₀).pow 4

#print axioms siegelTheta_analyticAt
#print axioms siegelTheta4_analyticAt

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
