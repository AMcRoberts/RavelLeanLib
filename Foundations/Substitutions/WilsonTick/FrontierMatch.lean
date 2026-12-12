import Foundations.Spectral.MatchedExchange
import Foundations.Substitutions.WilsonTick.Block
import Foundations.Substitutions.WilsonTick.Decor
import Foundations.Substitutions.WilsonTick.BridgeVariance
import Foundations.Substitutions.WilsonTick.StarBlock

/-! Normalized matching for the actual Wilson conditional score at an exposed link. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Spectral.MatchedExchange

noncomputable section

variable {n : Side}

/-- This is the local score in `wilson_link_sphere`; the exterior-only
factor cancels on normalizing the conditional law. -/
def frontierScore (β : ℝ) (U : Config SUtwo n) (e : Edge (Site n)) (x : S3) : ℝ :=
  β * inner ℝ (x : ℍ[ℝ]) (star (sq U e))

private lemma frontier_cont (β : ℝ) (U : Config SUtwo n) (e : Edge (Site n)) :
    Continuous (fun x => Real.exp (frontierScore β U e x)) :=
  Real.continuous_exp.comp
    (continuous_const.mul (continuous_subtype_val.inner continuous_const))

private lemma score_integral_pos (β : ℝ) (U : Config SUtwo n) (e : Edge (Site n)) :
    0 < ∫ y, Real.exp (frontierScore β U e y) ∂σ := by
  apply (integral_pos_iff_support_of_nonneg (fun y => (Real.exp_pos _).le)
    (integrable_cont (frontier_cont β U e))).mpr
  have hs : Function.support (fun y => Real.exp (frontierScore β U e y)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (Real.exp_pos _).ne'
  rw [hs]
  exact ENNReal.toReal_pos_iff.mp σ_univ_pos |>.1

/-- Bounded staple discrepancy supplies common normalized child mass, with
no reference to the number of links in the sample. -/
theorem frontier_match_lower {β d : ℝ} (hβ : 0 ≤ β) (U V : Config SUtwo n) (e : Edge (Site n))
    (hd : β * ‖sq U e - sq V e‖ ≤ d) (x : S3) :
    Real.exp (-2 * d) * normalized σ (frontierScore β U e) x ≤
      min (normalized σ (frontierScore β U e) x) (normalized σ (frontierScore β V e) x) := by
  refine normalized_match_lower σ _ _ d
    (integrable_cont (frontier_cont β U e)) (integrable_cont (frontier_cont β V e))
    (score_integral_pos β U e) (score_integral_pos β V e) ?_ x
  intro y
  unfold frontierScore
  rw [← mul_sub, ← inner_sub_right, ← star_sub, abs_mul, abs_of_nonneg hβ]
  have h := abs_real_inner_le_norm (y : ℍ[ℝ]) (star (sq U e - sq V e))
  rw [unit_of y, one_mul, norm_star] at h
  exact (mul_le_mul_of_nonneg_left h hβ).trans hd

/-- A disagreement at most of commutator scale in the neighboring reads
gives a fixed common mass at the exposed coordinate. -/
theorem frontier_commutator_scale {β : ℝ} (hβ : 0 ≤ β)
    (U V : Config SUtwo n) (e : Edge (Site n))
    (close : ∀ p ∈ through e, ∀ j : Fin 4, dq U V p j ≤ 1 / (1 + β)) (x : S3) :
    Real.exp (-336) * normalized σ (frontierScore β U e) x ≤
      min (normalized σ (frontierScore β U e) x) (normalized σ (frontierScore β V e) x) := by
  let r := 1 / (1 + β)
  have hr₀ : 0 ≤ r := by unfold r; positivity
  have hr₁ : r ≤ 1 := by
    unfold r
    rw [div_le_one (by positivity)]
    linarith
  have hrβ : β * r ≤ 1 := by
    unfold r
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hf (p : Face (Per n)) (hp : p ∈ through e) : fbound U V p (pos e p) ≤ 7 * r := by
    unfold fbound
    dsimp only
    have h₁ (j : Fin 4) : 0 ≤ dq U V p j := norm_nonneg _
    have h₂ (j : Fin 4) : dq U V p j ≤ 1 := (close p hp j).trans hr₁
    have h₃ (j k : Fin 4) : dq U V p j * dq U V p k ≤ r :=
      (mul_le_of_le_one_right (h₁ j) (h₂ k)).trans (close p hp j)
    have h₄ (j k l : Fin 4) : dq U V p j * dq U V p k * dq U V p l ≤ r :=
      (mul_le_of_le_one_right (mul_nonneg (h₁ j) (h₁ k)) (h₂ l)).trans (h₃ j k)
    linarith only [close p hp (pos e p + 1), close p hp (pos e p + 2), close p hp (pos e p + 3),
      h₃ (pos e p + 1) (pos e p + 2), h₃ (pos e p + 1) (pos e p + 3),
      h₃ (pos e p + 2) (pos e p + 3), h₄ (pos e p + 1) (pos e p + 2) (pos e p + 3)]
  have hs : ‖sq U e - sq V e‖ ≤ 168 * r := by
    calc
      _ ≤ ∑ p ∈ through e, fbound U V p (pos e p) := staple_mismatch U V e
      _ ≤ ∑ _p ∈ through e, 7 * r := Finset.sum_le_sum hf
      _ = (through e).card * (7 * r) := by simp
      _ ≤ _ := by
        have hc : ((through e).card : ℝ) ≤ 24 := by exact_mod_cast card_through_le e
        nlinarith only [mul_le_mul_of_nonneg_right hc hr₀]
  have hscore : β * ‖sq U e - sq V e‖ ≤ 168 := by
    calc
      _ ≤ β * (168 * r) := mul_le_mul_of_nonneg_left hs hβ
      _ ≤ _ := by nlinarith only [hrβ]
  have h := frontier_match_lower hβ U V e hscore x
  norm_num at h
  exact le_min h.1 h.2

/-- Common mass of the actual exposed Wilson link at thermal separation.
Only the baseline staple needs a lower concentration bound. -/
theorem frontier_thermal_scale {β R : ℝ} (hβ : 0 < β)
    (U V : Config SUtwo n) (e : Edge (Site n))
    (strong : 1 ≤ β * ‖sq U e‖) (close : β * ‖sq V e - sq U e‖ ^ 2 ≤ R * ‖sq U e‖) :
    1 / (1 + (Radial.K * Real.exp R) ^ 2) ≤
      ∫ x, min (normalized σ (frontierScore β U e) x)
        (normalized σ (frontierScore β V e) x) ∂σ := by
  let a := ‖sq U e‖
  let κ := β * a
  let c := a⁻¹ • star (sq U e)
  let d := β • star (sq V e - sq U e)
  have ha : 0 < a := by
    by_contra! hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hβ.le hn
    linarith only [show 1 ≤ β * a from strong, hm]
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_smul, norm_star, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    exact inv_mul_cancel₀ ha.ne'
  have hU (x : S3) : κ * inner ℝ (x : ℍ[ℝ]) c = frontierScore β U e x := by
    unfold κ c frontierScore
    rw [real_inner_smul_right]
    have H := inv_mul_cancel₀ ha.ne'
    linear_combination (β * inner ℝ (x : ℍ[ℝ]) (star (sq U e))) * H
  have hV (x : S3) :
      κ * inner ℝ (x : ℍ[ℝ]) c + inner ℝ (x : ℍ[ℝ]) d = frontierScore β V e x := by
    rw [hU]
    unfold d frontierScore
    rw [real_inner_smul_right, star_sub, inner_sub_right]
    ring
  have hcost : ‖d‖ ^ 2 / κ ≤ R := by
    unfold d κ
    rw [norm_smul, norm_star, Real.norm_eq_abs, abs_of_pos hβ]
    apply (div_le_iff₀ (mul_pos hβ ha)).mpr
    calc
      (β * ‖sq V e - sq U e‖) ^ 2 = β * (β * ‖sq V e - sq U e‖ ^ 2) := by ring
      _ ≤ β * (R * a) := mul_le_mul_of_nonneg_left close hβ.le
      _ = R * (β * a) := by ring
  have price : (Radial.K * Real.exp (‖d‖ ^ 2 / κ)) ^ 2 ≤ (Radial.K * Real.exp R) ^ 2 := by
    have hK : 0 ≤ Radial.K := by unfold Radial.K; positivity
    apply pow_le_pow_left₀ (mul_nonneg hK (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) hK
  refine (one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl price)).trans ?_
  have h := thermal_staple_match c hc (κ := κ) strong d
  rw [show (fun x : S3 => κ * inner ℝ (x : ℍ[ℝ]) c) = frontierScore β U e from funext hU,
    show (fun x : S3 => κ * inner ℝ (x : ℍ[ℝ]) c + inner ℝ (x : ℍ[ℝ]) d) =
      frontierScore β V e from funext hV] at h
  exact h

/-- A bounded message read across a thermally close pair of actual
frontiers loses at least the thermal matching fraction of its oscillation. -/
theorem frontier_thermal_readout {β R lo hi : ℝ} (hβ : 0 < β)
    (U V : Config SUtwo n) (e : Edge (Site n))
    (strong : 1 ≤ β * ‖sq U e‖) (close : β * ‖sq V e - sq U e‖ ^ 2 ≤ R * ‖sq U e‖)
    (f : S3 → ℝ) (hf : Continuous f) (hlohi : lo ≤ hi)
    (bounds : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    |(∫ x, normalized σ (frontierScore β V e) x * f x ∂σ) -
      (∫ x, normalized σ (frontierScore β U e) x * f x ∂σ)| ≤
      (1 - 1 / (1 + (Radial.K * Real.exp R) ^ 2)) * (hi - lo) := by
  have hn (W : Config SUtwo n) : Continuous (normalized σ (frontierScore β W e)) :=
    (frontier_cont β W e).div_const _
  have mass (W : Config SUtwo n) : ∫ x, normalized σ (frontierScore β W e) x ∂σ = 1 := by
    unfold normalized
    rw [integral_div, div_self (score_integral_pos β W e).ne']
  exact oscillation_of_overlap _ _ f (integrable_cont (hn U)) (integrable_cont (hn V))
    (integrable_cont ((hn U).mul hf)) (integrable_cont ((hn V).mul hf))
    (mass U) (mass V) hlohi bounds (frontier_thermal_scale hβ U V e strong close)

/-- One changed link can feed into a neighboring staple. Unit-quaternion
telescoping bounds the complete geometric response independently of volume. -/
theorem staple_after_one_edit (U V : Config SUtwo n) (e f : Edge (Site n))
    (same : ∀ g, g ≠ f → U g = V g) :
    ‖sq V e - sq U e‖ ≤ 72 * ‖(lift (V f) : ℍ[ℝ]) - (lift (U f) : ℍ[ℝ])‖ := by
  let d := ‖(lift (V f) : ℍ[ℝ]) - (lift (U f) : ℍ[ℝ])‖
  have hd : 0 ≤ d := norm_nonneg _
  have hr (p : Face (Per n)) (j : Fin 4) : ‖qread V p j - qread U p j‖ ≤ d := by
    by_cases h : flink p j = f
    · unfold qread
      rw [h]
      split_ifs
      · rw [← star_sub, norm_star]
      · rfl
    · rw [show qread V p j = qread U p j by simp [qread, same _ h], sub_self, norm_zero]
      exact hd
  have hface (p : Face (Per n)) (k : Fin 4) :
      ‖squat V p k - squat U p k‖ ≤ 3 * d := by
    have hh :
        ‖qread V p (k + 1) * qread V p (k + 2) * qread V p (k + 3) -
          qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3)‖ ≤ 3 * d := by
      have tel (A B C A' B' C' : ℍ[ℝ]) :
          A * B * C - A' * B' * C' =
            (A - A') * B * C + A' * (B - B') * C + A' * B' * (C - C') := by
        noncomm_ring
      rw [tel]
      refine norm_add₃_le.trans ?_
      simp only [norm_mul, qread_norm, one_mul, mul_one]
      linarith only [hr p (k + 1), hr p (k + 2), hr p (k + 3)]
    unfold squat
    split_ifs
    · rw [← star_sub, norm_star]
      exact hh
    · exact hh
  calc
    _ ≤ ∑ p ∈ through e, ‖squat V p (pos e p) - squat U p (pos e p)‖ := by
      unfold sq
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le _ _
    _ ≤ ∑ _ ∈ through e, 3 * d := Finset.sum_le_sum fun p _ => hface p (pos e p)
    _ = (through e).card * (3 * d) := by simp
    _ ≤ 72 * d := by
      have hcard : ((through e).card : ℝ) ≤ 24 := by exact_mod_cast card_through_le e
      nlinarith only [mul_le_mul_of_nonneg_right hcard hd]

/-- A thermal edit emitted by one link leaves a fixed matching fraction
when it is read at another link with a strong staple. -/
theorem thermal_match_after_one_edit {β θ D : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (U V : Config SUtwo n) (e f : Edge (Site n))
    (same : ∀ g, g ≠ f → U g = V g)
    (strong : θ ≤ ‖sq U e‖) (scale : 1 ≤ β * θ)
    (edit : β * ‖(lift (V f) : ℍ[ℝ]) - (lift (U f) : ℍ[ℝ])‖ ^ 2 ≤ D) :
    1 / (1 + (Radial.K * Real.exp (72 ^ 2 * D / θ)) ^ 2) ≤
      ∫ x, min (normalized σ (frontierScore β U e) x)
        (normalized σ (frontierScore β V e) x) ∂σ := by
  have hD : 0 ≤ D := (mul_nonneg hβ.le (sq_nonneg _)).trans edit
  have hR : 0 ≤ 72 ^ 2 * D / θ := by positivity
  apply frontier_thermal_scale hβ U V e (scale.trans (mul_le_mul_of_nonneg_left strong hβ.le))
  have hs := pow_le_pow_left₀ (norm_nonneg _) (staple_after_one_edit U V e f same) 2
  calc
    _ ≤ β * (72 * ‖(lift (V f) : ℍ[ℝ]) - (lift (U f) : ℍ[ℝ])‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hs hβ.le
    _ = 72 ^ 2 * (β * ‖(lift (V f) : ℍ[ℝ]) - (lift (U f) : ℍ[ℝ])‖ ^ 2) := by ring
    _ ≤ 72 ^ 2 * D := mul_le_mul_of_nonneg_left edit (sq_nonneg _)
    _ = (72 ^ 2 * D / θ) * θ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left strong hR

/-- Two descendants from a common staple cap can be matched at the next
exposed link. The cap mass is supplied by `staple_thermal_cap_mass`. -/
theorem frontier_match_from_parent_cap {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (W : Config SUtwo n) (e f : Edge (Site n)) (c x y : S3)
    (source : θ ≤ ‖sq W f‖)
    (target : 2 * θ ≤ ‖sq (Function.update W f (Φ c)) e‖)
    (scale : 1 ≤ β * θ)
    (scale_bound : 72 ^ 2 * (16 * Radial.K / θ) ≤ β * θ ^ 2)
    (capX : β * ‖sq W f‖ * (1 - inner ℝ (x : ℍ[ℝ]) (c : ℍ[ℝ])) ≤ 8 * Radial.K)
    (capY : β * ‖sq W f‖ * (1 - inner ℝ (y : ℍ[ℝ]) (c : ℍ[ℝ])) ≤ 8 * Radial.K) :
    1 / (1 + (Radial.K * Real.exp (72 ^ 2 * (64 * Radial.K / θ) / θ)) ^ 2) ≤
      ∫ z, min (normalized σ (frontierScore β (Function.update W f (Φ x)) e) z)
        (normalized σ (frontierScore β (Function.update W f (Φ y)) e) z) ∂σ := by
  let U := Function.update W f (Φ x)
  let V := Function.update W f (Φ y)
  let C := Function.update W f (Φ c)
  have sameVC (g : Edge (Site n)) (hg : g ≠ f) : U g = C g := by
    simp [U, C, Function.update_of_ne hg]
  have sameUV (g : Edge (Site n)) (hg : g ≠ f) : U g = V g := by
    simp [U, V, Function.update_of_ne hg]
  have rad (z : S3)
      (cap : β * ‖sq W f‖ * (1 - inner ℝ (z : ℍ[ℝ]) (c : ℍ[ℝ])) ≤ 8 * Radial.K) :
      β * ‖(z : ℍ[ℝ]) - (c : ℍ[ℝ])‖ ^ 2 ≤ 16 * Radial.K / θ := by
    have h := Radial.dist_center (z : ℍ[ℝ]) (c : ℍ[ℝ]) (unit_of z) (unit_of c)
    have hz : 0 ≤ 1 - inner ℝ (z : ℍ[ℝ]) (c : ℍ[ℝ]) :=
      by nlinarith only [h, sq_nonneg ‖(z : ℍ[ℝ]) - (c : ℍ[ℝ])‖]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left source hβ.le) hz
    rw [le_div_iff₀ hθ, h]
    nlinarith only [hh, cap]
  have hs : ‖sq C e - sq U e‖ ≤ 72 * ‖(c : ℍ[ℝ]) - (x : ℍ[ℝ])‖ := by
    simpa only [U, C, Function.update_self, lift_Φ] using staple_after_one_edit U C e f sameVC
  rw [norm_sub_rev (c : ℍ[ℝ]) (x : ℍ[ℝ])] at hs
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hdist : ‖sq C e - sq U e‖ ≤ θ := by
    have hbound : β * ‖sq C e - sq U e‖ ^ 2 ≤ β * θ ^ 2 := by
      calc
        _ ≤ β * (72 * ‖(x : ℍ[ℝ]) - (c : ℍ[ℝ])‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hβ.le
        _ = 72 ^ 2 * (β * ‖(x : ℍ[ℝ]) - (c : ℍ[ℝ])‖ ^ 2) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (rad x capX) (sq_nonneg _)).trans scale_bound
    exact (sq_le_sq₀ (norm_nonneg _) hθ.le).mp (le_of_mul_le_mul_left hbound hβ)
  have strong : θ ≤ ‖sq U e‖ := by
    have hc := norm_le_norm_sub_add (sq C e) (sq U e)
    linarith only [target, hdist, hc]
  have edist : β * ‖(lift (V f) : ℍ[ℝ]) - (lift (U f) : ℍ[ℝ])‖ ^ 2 ≤
      64 * Radial.K / θ := by
    simp only [U, V, Function.update_self, lift_Φ]
    have ht := norm_sub_le_norm_sub_add_norm_sub (y : ℍ[ℝ]) (c : ℍ[ℝ]) (x : ℍ[ℝ])
    rw [norm_sub_rev (c : ℍ[ℝ]) (x : ℍ[ℝ])] at ht
    have hp := pow_le_pow_left₀ (norm_nonneg _) ht 2
    have htwo :
        ‖(y : ℍ[ℝ]) - (x : ℍ[ℝ])‖ ^ 2 ≤
          2 * (‖(y : ℍ[ℝ]) - (c : ℍ[ℝ])‖ ^ 2 + ‖(x : ℍ[ℝ]) - (c : ℍ[ℝ])‖ ^ 2) := by
      nlinarith only [hp, sq_nonneg (‖(y : ℍ[ℝ]) - (c : ℍ[ℝ])‖ - ‖(x : ℍ[ℝ]) - (c : ℍ[ℝ])‖)]
    calc
      _ ≤ β * (2 * (‖(y : ℍ[ℝ]) - (c : ℍ[ℝ])‖ ^ 2 + ‖(x : ℍ[ℝ]) - (c : ℍ[ℝ])‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left htwo hβ.le
      _ = 2 * (β * ‖(y : ℍ[ℝ]) - (c : ℍ[ℝ])‖ ^ 2 +
        β * ‖(x : ℍ[ℝ]) - (c : ℍ[ℝ])‖ ^ 2) := by ring
      _ ≤ 2 * (16 * Radial.K / θ + 16 * Radial.K / θ) :=
        mul_le_mul_of_nonneg_left (add_le_add (rad y capY) (rad x capX)) (by norm_num)
      _ = _ := by ring
  exact thermal_match_after_one_edit hβ hθ U V e f sameUV strong scale edist

private theorem incident_energy_update (hn : 2 ≤ (n : ℕ)) (W : Config SUtwo n)
    (f : Edge (Site n)) (q : S3) :
    (∑ p ∈ through f, SUtwo.price (faceValue (Function.update W f (Φ q)) p)) =
      (through f).card - inner ℝ (q : ℍ[ℝ]) (star (sq W f)) := by
    let X := Function.update W f (Φ q)
    have h := staple_sum X f (through f) (pos f) (fun p hp => pos_spec f p hp)
    change _ = (SUtwo.mat (X f) * stapleSum X f).trace.re / SUtwo.repDim at h
    have hf : X f = Φ q := Function.update_self _ _ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hf,
      show stapleSum X f = stapleSum W f from stapleSum_update hn W f (Φ q),
      pairing_Φ q (sq W f) _ (stapleSum_q W f)] at h
    linarith only [h]

/-- Centering the parent link minimizes its incident energy. Face
energies outside that parent's star agree pointwise. -/
theorem centered_incident_energy (hn : 2 ≤ (n : ℕ)) (W : Config SUtwo n) (f : Edge (Site n))
    (c : S3) (center : ‖sq W f‖ • (c : ℍ[ℝ]) = star (sq W f)) :
    (∑ p ∈ through f, SUtwo.price (faceValue (Function.update W f (Φ c)) p)) ≤
      ∑ p ∈ through f, SUtwo.price (faceValue W p) := by
  have hc : inner ℝ (c : ℍ[ℝ]) (star (sq W f)) = ‖sq W f‖ := by
    rw [← center, real_inner_smul_right, real_inner_self_eq_norm_sq, unit_of c]
    ring
  have hw := incident_energy_update hn W f (lift (W f))
  rw [Φ_lift, Function.update_eq_self] at hw
  rw [incident_energy_update hn, hw, hc]
  have h := (le_abs_self _).trans (abs_real_inner_le_norm
    (lift (W f) : ℍ[ℝ]) (star (sq W f)))
  rw [lift_norm, norm_star, one_mul] at h
  linarith only [h]

/-- A low-energy pair of plaquette stars supplies the strength margin
for the next real frontier before either descendant is drawn. -/
theorem centered_frontier_from_energy (hn : 2 ≤ (n : ℕ)) (W : Config SUtwo n)
    (e f : Edge (Site n)) (c : S3)
    (center : ‖sq W f‖ • (c : ℍ[ℝ]) = star (sq W f)) :
    ((through e).card : ℝ) -
        (∑ p ∈ through e, SUtwo.price (faceValue W p)) -
        (∑ p ∈ through f, SUtwo.price (faceValue W p)) ≤
      ‖sq (Function.update W f (Φ c)) e‖ := by
  classical
  let Z := Function.update W f (Φ c)
  let E := fun (X : Config SUtwo n) p => SUtwo.price (faceValue X p)
  have E0 (X : Config SUtwo n) (p : Face (Per n)) : 0 ≤ E X p :=
    (SUtwo.price_range (faceValue X p)).1
  have agree (p : Face (Per n)) (hp : p ∉ through f) : E Z p = E W p := by
    refine congrArg SUtwo.price (face_update_out W f (Φ c) p fun k hk => hp ?_)
    simpa only [through, Finset.mem_filter, Finset.mem_univ, true_and] using Exists.intro k hk
  have compare : (∑ p ∈ through e, E Z p) ≤
      (∑ p ∈ through e, E W p) + ∑ p ∈ through f, E Z p := by
    rw [← Finset.sum_filter_add_sum_filter_not (through e) (fun p => p ∈ through f),
      add_comm (∑ p ∈ through e, E W p)]
    apply add_le_add
    · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => E0 Z p)
      exact fun p hp => (Finset.mem_filter.mp hp).2
    · calc
        _ = ∑ p ∈ (through e).filter (fun p => p ∉ through f), E W p :=
          Finset.sum_congr rfl fun p hp => agree p (Finset.mem_filter.mp hp).2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => E0 W p)
  have hm := centered_incident_energy hn W f c center
  have hs := sq_ge Z e
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  change ((through e).card : ℝ) - (∑ p ∈ through e, E Z p) ≤ ‖sq Z e‖ at hs
  change (∑ p ∈ through f, E Z p) ≤ ∑ p ∈ through f, E W p at hm
  change ((through e).card : ℝ) - (∑ p ∈ through e, E W p) -
    (∑ p ∈ through f, E W p) ≤ ‖sq Z e‖
  linarith only [compare, hm, hs]

/-- The cap's exact energy allowance is paid only at the edited faces. -/
theorem thermal_incident_budget (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β)
    (W : Config SUtwo n) (f : Edge (Site n)) (c q : S3)
    (center : ‖sq W f‖ • (c : ℍ[ℝ]) = star (sq W f))
    (cap : β * ‖sq W f‖ * (1 - inner ℝ (q : ℍ[ℝ]) (c : ℍ[ℝ])) ≤ 8 * Radial.K) :
    (∑ p ∈ through f, SUtwo.price (faceValue (Function.update W f (Φ q)) p)) ≤
      (∑ p ∈ through f, SUtwo.price (faceValue W p)) + 8 * Radial.K / β := by
  have hm := centered_incident_energy hn W f c center
  rw [incident_energy_update hn] at hm ⊢
  rw [← center, real_inner_smul_right, real_inner_self_eq_norm_sq, unit_of c, one_pow,
    mul_one] at hm
  rw [← center, real_inner_smul_right]
  have h := (le_div_iff₀ hβ).mpr
    (show (‖sq W f‖ * (1 - inner ℝ (q : ℍ[ℝ]) (c : ℍ[ℝ]))) * β ≤ 8 * Radial.K by
      calc
        _ = β * ‖sq W f‖ * (1 - inner ℝ (q : ℍ[ℝ]) (c : ℍ[ℝ])) := by ring
        _ ≤ _ := cap)
  linarith only [hm, h]

/-- Energy supported by the union of faces touched by a comparison path. -/
def patchFaces (B : Finset (Edge (Site n))) : Finset (Face (Per n)) :=
  B.biUnion through

/-- The excess above the minimum with the rest of the lattice fixed. -/
def linkExcess (e : Edge (Site n)) (W : Config SUtwo n) : ℝ :=
  fe e W - ((through e).card - ‖sq W e‖)

lemma link_excess_nonnegative (e : Edge (Site n)) (W : Config SUtwo n) :
    0 ≤ linkExcess e W := by
  have h := sq_ge W e
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact sub_nonneg.mpr (by unfold fe; linarith only [h])

lemma link_excess_continuous (e : Edge (Site n)) : Continuous (linkExcess e) :=
  (continuous_finsetSum _ fun p _ => face_cont p).sub
    (continuous_const.sub (sq_cont e).norm)

/-- The one-link Wilson conditional gives a pointwise bound on the
expected excess, even with a weak or vanishing staple. -/
theorem link_excess_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β)
    (e : Edge (Site n)) (W : Config SUtwo n) :
    blockMean β {e} (linkExcess e) W ≤ max (2 * Radial.K) 2 / β := by
  let g := fun X : Config SUtwo n => ((through e).card : ℝ) - ‖sq X e‖
  have hf : Continuous (fe e) := continuous_finsetSum _ fun p _ => face_cont p
  have hg : Continuous g := continuous_const.sub (sq_cont e).norm
  have ext : Ext e g := fun U u => by unfold g; rw [sq_update hn U e u]
  change blockMean β {e} (fun X => fe e X - g X) W ≤ _
  rw [blockMean_sub β e hf hg, blockMean_ext β e ext]
  exact fast_mean hn hβ e W

/-- A whole patch pays at most the excess of the actual resampled link.
This inequality has no cutoff on the new link value. -/
theorem patch_update_excess (hn : 2 ≤ (n : ℕ))
    (B : Finset (Edge (Site n))) (W : Config SUtwo n) (f : Edge (Site n)) (hf : f ∈ B)
    (u : SUtwo.El) :
    (∑ p ∈ patchFaces B, SUtwo.price (faceValue (Function.update W f u) p)) ≤
      (∑ p ∈ patchFaces B, SUtwo.price (faceValue W p)) +
        linkExcess f (Function.update W f u) := by
  let Z := Function.update W f u
  have sub : through f ⊆ patchFaces B := fun p hp =>
    Finset.mem_biUnion.mpr ⟨f, hf, hp⟩
  have off :
      (∑ p ∈ patchFaces B \ through f, SUtwo.price (faceValue Z p)) =
      ∑ p ∈ patchFaces B \ through f, SUtwo.price (faceValue W p) := by
    refine Finset.sum_congr rfl fun p hp => congrArg SUtwo.price
      (face_update_out W f u p fun k hk => (Finset.mem_sdiff.mp hp).2 ?_)
    simp [through]
    exact ⟨k, hk⟩
  have hm := link_excess_nonnegative f W
  change _ ≤ _ + linkExcess f Z
  rw [← Finset.sum_sdiff sub (f := fun p => SUtwo.price (faceValue Z p)),
    ← Finset.sum_sdiff sub (f := fun p => SUtwo.price (faceValue W p)), off]
  unfold linkExcess fe at hm ⊢
  rw [show sq Z f = sq W f from sq_update hn W f u]
  linarith only [hm]

/-- Centering uses zero excess on the union of affected plaquettes. -/
theorem centered_patch_nonincrease (hn : 2 ≤ (n : ℕ))
    (B : Finset (Edge (Site n))) (W : Config SUtwo n) (f : Edge (Site n)) (hf : f ∈ B)
    (c : S3) (center : ‖sq W f‖ • (c : ℍ[ℝ]) = star (sq W f)) :
    (∑ p ∈ patchFaces B, SUtwo.price (faceValue (Function.update W f (Φ c)) p)) ≤
      ∑ p ∈ patchFaces B, SUtwo.price (faceValue W p) := by
  have h := patch_update_excess hn B W f hf (Φ c)
  have zero : linkExcess f (Function.update W f (Φ c)) = 0 := by
    unfold linkExcess fe
    rw [incident_energy_update hn, sq_update hn, ← center, real_inner_smul_right,
      real_inner_self_eq_norm_sq, unit_of c]
    ring
  simpa only [zero, add_zero] using h

/-- The expectation of the cumulative excess under an ordered sequence
of the actual one-link Wilson conditional updates. -/
def sweepExcess (β : ℝ) : List (Edge (Site n)) → Config SUtwo n → ℝ
  | [] => fun _ => 0
  | e :: es => blockMean β {e} (fun X => linkExcess e X + sweepExcess β es X)

lemma sweep_excess_continuous (β : ℝ) (es : List (Edge (Site n))) :
    Continuous (sweepExcess β es) := by
  induction es with
  | nil => exact continuous_const
  | cons e es ih =>
      exact blockMean_cont β {e} ((link_excess_continuous e).add ih)

theorem sweep_excess_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β)
    (es : List (Edge (Site n))) (W : Config SUtwo n) :
    sweepExcess β es W ≤ es.length * (max (2 * Radial.K) 2 / β) := by
  induction es generalizing W with
  | nil => simp [sweepExcess]
  | cons e es ih =>
      let C := max (2 * Radial.K) 2 / β
      have h := blockMean_mono β e (sweep_excess_continuous β es)
        (continuous_const (y := (es.length : ℝ) * C)) ih W
      rw [blockMean_ext β e (show Ext e (fun _ => (es.length : ℝ) * C) from fun _ _ => rfl)] at h
      have hl := link_excess_mean hn hβ e W
      simp only [sweepExcess, List.length_cons, Nat.cast_succ]
      rw [blockMean_add β e (link_excess_continuous e) (sweep_excess_continuous β es)]
      change _ ≤ ((es.length : ℝ) + 1) * C
      change _ ≤ C at hl
      change _ ≤ (es.length : ℝ) * C at h
      linarith only [hl, h]

/-- Every prefix of the same physical comparison path is controlled
by the total excess of that path. Repeated edits of a plaquette do not
replicate its original energy. -/
theorem path_frontier_strength (hn : 2 ≤ (n : ℕ))
    (B : Finset (Edge (Site n))) (W : ℕ → Config SUtwo n) (f : ℕ → Edge (Site n))
    (u : ℕ → SUtwo.El) (m : ℕ)
    (mem : ∀ j < m, f j ∈ B)
    (step : ∀ j < m, W (j + 1) = Function.update (W j) (f j) (u j))
    (e : Edge (Site n)) (he : e ∈ B) (k : ℕ) (hk : k ≤ m) :
    ((through e).card : ℝ) -
      (∑ p ∈ patchFaces B, SUtwo.price (faceValue (W 0) p)) -
      (∑ j ∈ Finset.range m, linkExcess (f j) (W (j + 1))) ≤ ‖sq (W k) e‖ := by
  let A (j : ℕ) := ∑ p ∈ patchFaces B, SUtwo.price (faceValue (W j) p)
  let d (j : ℕ) := linkExcess (f j) (W (j + 1))
  have h0 (j : ℕ) (hj : j ≤ m) : A j ≤ A 0 + ∑ i ∈ Finset.range j, d i := by
    induction j with
    | zero => simp
    | succ j ih =>
        have hj' : j < m := by omega
        have h : A (j + 1) ≤ A j + d j := by
          change (∑ p ∈ patchFaces B, SUtwo.price (faceValue (W (j + 1)) p)) ≤
            A j + linkExcess (f j) (W (j + 1))
          rw [step j hj']
          exact patch_update_excess hn B (W j) (f j) (mem j hj') (u j)
        rw [Finset.sum_range_succ]
        linarith only [h, ih (by omega)]
  have hsum : (∑ j ∈ Finset.range k, d j) ≤ ∑ j ∈ Finset.range m, d j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun j _ _ => link_excess_nonnegative (f j) (W (j + 1)))
  have sub : through e ⊆ patchFaces B := fun p hp => Finset.mem_biUnion.mpr ⟨e, he, hp⟩
  have hlocal : (∑ p ∈ through e, SUtwo.price (faceValue (W k) p)) ≤ A k :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => (SUtwo.price_range _).1)
  have hs := sq_ge (W k) e
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  change ((through e).card : ℝ) - A 0 - (∑ j ∈ Finset.range m, d j) ≤ _
  linarith only [hs, hlocal, h0 k hk, hsum]

/-- At each actual edit the exterior of the edited plaquette star is
unchanged. Summing over a fixed patch counts overlapping stars once. -/
theorem thermal_patch_budget (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β)
    (B : Finset (Edge (Site n))) (W : ℕ → Config SUtwo n) (f : ℕ → Edge (Site n))
    (c q : ℕ → S3) (m : ℕ)
    (mem : ∀ j < m, f j ∈ B)
    (step : ∀ j < m, W (j + 1) = Function.update (W j) (f j) (Φ (q j)))
    (center : ∀ j < m, ‖sq (W j) (f j)‖ • (c j : ℍ[ℝ]) = star (sq (W j) (f j)))
    (cap : ∀ j < m, β * ‖sq (W j) (f j)‖ *
      (1 - inner ℝ (q j : ℍ[ℝ]) (c j : ℍ[ℝ])) ≤ 8 * Radial.K) :
    (∑ p ∈ patchFaces B, SUtwo.price (faceValue (W m) p)) ≤
      (∑ p ∈ patchFaces B, SUtwo.price (faceValue (W 0) p)) + m * (8 * Radial.K / β) := by
  classical
  let A (j : ℕ) := ∑ p ∈ patchFaces B, SUtwo.price (faceValue (W j) p)
  have hstep (j : ℕ) (hj : j < m) : A (j + 1) ≤ A j + 8 * Radial.K / β := by
    have sub : through (f j) ⊆ patchFaces B := fun p hp =>
      Finset.mem_biUnion.mpr ⟨f j, mem j hj, hp⟩
    have hother :
        (∑ p ∈ patchFaces B \ through (f j), SUtwo.price (faceValue (W (j + 1)) p)) =
        ∑ p ∈ patchFaces B \ through (f j), SUtwo.price (faceValue (W j) p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [step j hj]
      apply congrArg SUtwo.price (face_update_out (W j) (f j) (Φ (q j)) p ?_)
      intro k hk
      exact (Finset.mem_sdiff.mp hp).2 (by simp [through]; exact ⟨k, hk⟩)
    have h := thermal_incident_budget hn hβ (W j) (f j) (c j) (q j)
      (center j hj) (cap j hj)
    rw [← step j hj] at h
    unfold A
    rw [← Finset.sum_sdiff sub (f := fun p => SUtwo.price (faceValue (W (j + 1)) p)),
      ← Finset.sum_sdiff sub (f := fun p => SUtwo.price (faceValue (W j) p)), hother]
    linarith only [h]
  have it (j : ℕ) (hj : j ≤ m) : A j ≤ A 0 + j * (8 * Radial.K / β) := by
    induction j with
    | zero => simp
    | succ j ih =>
        have h := hstep j (by omega)
        have h' := ih (by omega)
        rw [Nat.cast_succ]
        linarith only [h, h']
  exact it m le_rfl

end

end Foundations.Substitutions.WilsonTick.Orient
