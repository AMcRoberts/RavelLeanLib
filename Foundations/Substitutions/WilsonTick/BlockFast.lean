import Foundations.Substitutions.WilsonTick.ReplicaFast

/-! Shared-exterior block inequalities for the actual signed curvature at running coupling.

For a block `B` and the shared-exterior DLR coupling `Γ_B` (`DLRCoupling`), with coefficients supported
on a finite set of links `E_B`:

* `loss_le_sq_B`: `‖Q_B f‖² ≤ ‖f‖²` in `L²(μ_β)`, for every block.
* `curv_L2_loc`: the signed block curvature `C = Σ_p ⟨curl B̄, Im f_p⟩` (exact orientation identity
  `block_eq_stars`, conditional common-staple cancellation via `decor_gen`, coefficient variation zero by
  that identity) satisfies `E_β C² ≤ 96 B_max |E_B| · 48 max(2K,2)/β`.
* `head_L2_loc`: the gauge-covariant head pairing `Σ_e Yhead_e` (coefficients independent of their own
  link, so the one-link conditional covariance vanishes; cross-link dependence through `hind`) satisfies
  `E_β (Σ Yhead)² ≤ Δ B_max |E_B| · 48 max(2K,2)/β`.
* `shared_curv_fast`, `shared_head_fast`: the same with a factor `2` for
  `E_{Γ_B} (X(U) - X(V))² = 2 ‖Q_B X‖²`.

All bounds are uniform in the torus size and frustration-free (rate `1/β`, no `log β`).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

local notation "Cf" => Config SUtwo n

/-- The block projection loses at most the second moment. -/
lemma loss_le_sq_B (β : ℝ) (B : Finset (Edge (Site n))) {f : Cf → ℝ} (hf : Continuous f) :
    ∫ W, (f W - blockMean β B f W) ^ 2 ∂wmeas β ≤ ∫ W, f W ^ 2 ∂wmeas β := by
  set m := blockMean β B f
  have hm : Continuous m := blockMean_cont β B hf
  have hfm : ∫ W, f W * m W ∂wmeas β = ∫ W, m W * m W ∂wmeas β := by
    rw [tower β B (F := fun W => f W * m W) (hf.mul hm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    exact blockMean_mul_exterior β B f m (blockMean_merge β B f) W
  have e1 : ∀ W, (f W - m W) ^ 2 = f W ^ 2 - 2 * (f W * m W) + m W * m W := fun W => by ring
  simp_rw [e1]
  rw [integral_add (f := fun W => f W ^ 2 - 2 * (f W * m W)) (g := fun W => m W * m W)
      (cf_int β ((hf.pow 2).sub (continuous_const.mul (hf.mul hm)))) (cf_int β (hm.mul hm)),
    integral_sub (f := fun W => f W ^ 2) (g := fun W => 2 * (f W * m W)) (cf_int β (hf.pow 2))
      (cf_int β (continuous_const.mul (hf.mul hm))), integral_const_mul, hfm]
  have : 0 ≤ ∫ W, m W * m W ∂wmeas β := integral_nonneg fun W => mul_self_nonneg _
  linarith

/-- Shared-exterior loss bounded by the second moment. -/
lemma shared_le (β : ℝ) (B : Finset (Edge (Site n))) {f : Cf → ℝ} (hf : Continuous f) :
    ∫ z, (f z.1 - f z.2) ^ 2 ∂GammaB β B ≤ 2 * ∫ W, f W ^ 2 ∂wmeas β := by
  rw [Γ_squared_loss β B hf]
  linarith [loss_le_sq_B β B hf]

/-- Indicator of the coefficient support. -/
def ind (EB : Finset (Edge (Site n))) (e : Edge (Site n)) : ℝ := if e ∈ EB then 1 else 0

lemma ind_nonneg (EB : Finset (Edge (Site n))) (e : Edge (Site n)) : 0 ≤ ind EB e := by
  unfold ind; split_ifs <;> norm_num

lemma ind_sum (EB : Finset (Edge (Site n))) : ∑ e, ind EB e = EB.card := by
  unfold ind
  rw [Finset.sum_boole]
  congr 2
  ext e; simp

/-- The localized frustration-free weight has total mean `≤ |E_B| · 48 max(2K,2)/β`. -/
lemma wloc_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (EB : Finset (Edge (Site n))) :
    (∫ U, (∑ e, ind EB e * wfast e U) * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      EB.card * (48 * max (2 * K) 2 / β) := by
  have hw : ∀ e, Continuous fun U : Cf => ind EB e * wfast e U := fun e =>
    continuous_const.mul (wfast_cont e)
  have hc : Continuous fun U : Cf => ∑ e, ind EB e * wfast e U := continuous_finset_sum _ fun e _ => hw e
  rw [← integral_wmeas β hc, integral_finset_sum _ fun e _ => cf_int β (hw e), ← ind_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (wfast_mean hn hβ e) (ind_nonneg EB e)

/-! ### Signed block curvature, localized -/

/-- The signed block curvature `Σ_p ⟨curl B̄, Im f_p⟩`. -/
def Ccurv (Bb : Edge (Site n) → Fin 3 → ℝ) (U : Cf) : ℝ :=
  ∑ p, inner ℝ (curlU U (Bq Bb) p) (imQ (fq U p))

lemma Ccurv_eq (hn : 2 ≤ (n : ℕ)) (Bb : Edge (Site n) → Fin 3 → ℝ) (U : Cf) :
    Ccurv Bb U = ∑ e, Spair Bb e U := block_eq_stars hn U Bb

lemma Ccurv_cont (hn : 2 ≤ (n : ℕ)) (Bb : Edge (Site n) → Fin 3 → ℝ) : Continuous (Ccurv Bb) := by
  have : Ccurv Bb = fun U => ∑ e, Spair Bb e U := funext fun U => Ccurv_eq hn Bb U
  rw [this]; exact continuous_finset_sum _ fun e _ => Spair_cont Bb e

theorem curv_L2_loc (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (EB : Finset (Edge (Site n)))
    (Bb : Edge (Site n) → Fin 3 → ℝ) (hsupp : ∀ e, e ∉ EB → ∀ a, Bb e a = 0)
    {Bm : ℝ} (hB : ∀ e, ∑ a, Bb e a ^ 2 ≤ Bm) :
    ∫ U, Ccurv Bb U ^ 2 ∂wmeas β ≤ 96 * Bm * (EB.card * (48 * max (2 * K) 2 / β)) := by
  classical
  have hBm : 0 ≤ Bm := (Finset.sum_nonneg fun a _ => sq_nonneg _).trans (hB (Classical.arbitrary _))
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hS : ∀ e, Continuous (Spair Bb e) := fun e => Spair_cont Bb e
  rw [integral_wmeas β (f := fun U => Ccurv Bb U ^ 2) ((Ccurv_cont hn Bb).pow 2)]
  simp_rw [Ccurv_eq hn]
  have hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Spair Bb e' (Function.update U e u) = Spair Bb e' U) →
      ∫ U, bare β U * (Spair Bb e U * Spair Bb e' U) ∂prior SUtwo n = 0 := fun e e' _ hind =>
    decor_gen hn β (fun e _ a => Bb e a) (fun _ _ => continuous_const) e (hS e') (fun _ _ => rfl) hind
  have hind : ∀ e e', ¬ adj e e' → ∀ U u, Spair Bb e' (Function.update U e u) = Spair Bb e' U := by
    intro e e' hna U u
    have hgeo : ∀ p ∈ through e', ∀ k, flink p k ≠ e := fun p hp k hk => hna ⟨p, hp, k, hk⟩
    have hne : e' ≠ e := fun h => hna (h ▸ adj_refl e')
    unfold Spair; rw [Function.update_of_ne hne, sq_indep U e e' u hgeo]
  have hsq : ∀ e U, Spair Bb e U ^ 2 ≤ Bm * (ind EB e * wfast e U) := fun e U => by
    by_cases he : e ∈ EB
    · simp only [ind, he, if_true, one_mul]; exact Spair_sq_fast hn Bb hB e U
    · have h0 : Spair Bb e U = 0 := by
        unfold Spair; exact Finset.sum_eq_zero fun a _ => by rw [hsupp e he a, zero_mul]
      simp [ind, he, h0]
  have hw : ∀ e, Continuous fun U : Cf => ind EB e * wfast e U := fun e =>
    continuous_const.mul (wfast_cont e)
  have h1 := second_moment_w (Spair Bb) hS β hzero (fun e U => ind EB e * wfast e U) hw (M := Bm) hsq
    adj adj_refl (fun e e' h => adj_symm h) (Δ := 96) (fun e => deg_le e) hind
  have h2 := wloc_mean hn hβ EB
  have hc : ∫ U, (∑ e, Spair Bb e U) ^ 2 * bare β U ∂prior SUtwo n =
      ∫ U, bare β U * (∑ e, Spair Bb e U) ^ 2 ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => mul_comm _ _)
  rw [hc, div_le_iff₀ hZ]
  rw [div_le_iff₀ hZ] at h2
  calc ∫ U, bare β U * (∑ e, Spair Bb e U) ^ 2 ∂prior SUtwo n
      ≤ ((96 : ℕ) : ℝ) * Bm * ∫ U, (∑ e, ind EB e * wfast e U) * bare β U ∂prior SUtwo n := h1
    _ ≤ 96 * Bm * (EB.card * (48 * max (2 * K) 2 / β) * partition SUtwo n β) := by
        push_cast
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **Shared-exterior block inequality, signed curvature**, at running coupling. -/
theorem shared_curv_fast (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (B EB : Finset (Edge (Site n)))
    (Bb : Edge (Site n) → Fin 3 → ℝ) (hsupp : ∀ e, e ∉ EB → ∀ a, Bb e a = 0)
    {Bm : ℝ} (hB : ∀ e, ∑ a, Bb e a ^ 2 ≤ Bm) :
    ∫ z, (Ccurv Bb z.1 - Ccurv Bb z.2) ^ 2 ∂GammaB β B ≤
      2 * (96 * Bm * (EB.card * (48 * max (2 * K) 2 / β))) := by
  have h := shared_le β B (Ccurv_cont hn Bb)
  have h2 := curv_L2_loc hn hβ EB Bb hsupp hB
  linarith

/-! ### Gauge-covariant head pairing, localized -/

theorem head_L2_loc (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (EB : Finset (Edge (Site n)))
    (b : Edge (Site n) → Cf → ℍ[ℝ]) (hbc : ∀ e, Continuous (b e))
    (hbi : ∀ e U u, b e (Function.update U e u) = b e U) (hsupp : ∀ e U, e ∉ EB → b e U = 0)
    {Bm : ℝ} (hBm0 : 0 ≤ Bm) (hB : ∀ e U, ‖b e U‖ ^ 2 ≤ Bm)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Yhead b e' (Function.update U e u) = Yhead b e' U) :
    ∫ U, (∑ e, Yhead b e U) ^ 2 ∂wmeas β ≤ Δ * Bm * (EB.card * (48 * max (2 * K) 2 / β)) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hY : ∀ e, Continuous (Yhead b e) := fun e => Yhead_cont b hbc e
  have hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Yhead b e' (Function.update U e u) = Yhead b e' U) →
      ∫ U, bare β U * (Yhead b e U * Yhead b e' U) ∂prior SUtwo n = 0 := fun e e' _ hi =>
    decor_head hn β b hbc e (hY e') (hbi e) hi
  have hsq : ∀ e U, Yhead b e U ^ 2 ≤ Bm * (ind EB e * wfast e U) := fun e U => by
    by_cases he : e ∈ EB
    · simp only [ind, he, if_true, one_mul]
      have h1 := abs_real_inner_le_norm (b e U) (imQ (sq U e * (lift (U e) : ℍ[ℝ])))
      have h2 := head_sq_fast hn e U
      have h3 : Yhead b e U ^ 2 ≤ ‖b e U‖ ^ 2 * ‖imQ (sq U e * (lift (U e) : ℍ[ℝ]))‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      exact h3.trans (mul_le_mul (hB e U) h2 (sq_nonneg _) hBm0)
    · have h0 : Yhead b e U = 0 := by unfold Yhead; rw [hsupp e U he, inner_zero_left]
      simp [ind, he, h0]
  have hw : ∀ e, Continuous fun U : Cf => ind EB e * wfast e U := fun e =>
    continuous_const.mul (wfast_cont e)
  have h1 := second_moment_w (Yhead b) hY β hzero (fun e U => ind EB e * wfast e U) hw (M := Bm) hsq
    R hRr hRs hdeg hind
  have h2 := wloc_mean hn hβ EB
  have hcY : Continuous fun U : Cf => (∑ e, Yhead b e U) ^ 2 :=
    (continuous_finset_sum _ fun e _ => hY e).pow 2
  rw [integral_wmeas β hcY]
  have hc : ∫ U, (∑ e, Yhead b e U) ^ 2 * bare β U ∂prior SUtwo n =
      ∫ U, bare β U * (∑ e, Yhead b e U) ^ 2 ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => mul_comm _ _)
  rw [hc, div_le_iff₀ hZ]
  rw [div_le_iff₀ hZ] at h2
  calc ∫ U, bare β U * (∑ e, Yhead b e U) ^ 2 ∂prior SUtwo n
      ≤ Δ * Bm * ∫ U, (∑ e, ind EB e * wfast e U) * bare β U ∂prior SUtwo n := h1
    _ ≤ Δ * Bm * (EB.card * (48 * max (2 * K) 2 / β) * partition SUtwo n β) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **Shared-exterior block inequality, gauge-covariant head pairing**, at running coupling. -/
theorem shared_head_fast (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (B EB : Finset (Edge (Site n)))
    (b : Edge (Site n) → Cf → ℍ[ℝ]) (hbc : ∀ e, Continuous (b e))
    (hbi : ∀ e U u, b e (Function.update U e u) = b e U) (hsupp : ∀ e U, e ∉ EB → b e U = 0)
    {Bm : ℝ} (hBm0 : 0 ≤ Bm) (hB : ∀ e U, ‖b e U‖ ^ 2 ≤ Bm)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Yhead b e' (Function.update U e u) = Yhead b e' U) :
    ∫ z, ((∑ e, Yhead b e z.1) - ∑ e, Yhead b e z.2) ^ 2 ∂GammaB β B ≤
      2 * (Δ * Bm * (EB.card * (48 * max (2 * K) 2 / β))) := by
  have hc : Continuous fun U : Cf => ∑ e, Yhead b e U :=
    continuous_finset_sum _ fun e _ => Yhead_cont b hbc e
  have h := shared_le β B hc
  have h2 := head_L2_loc hn hβ EB b hbc hbi hsupp hBm0 hB R hRr hRs hdeg hind
  linarith

end

end Foundations.Substitutions.WilsonTick.Orient
