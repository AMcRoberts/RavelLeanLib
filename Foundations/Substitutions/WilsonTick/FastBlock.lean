import Foundations.Substitutions.WilsonTick.StarBlock

/-! Frustration-free block second moments of the actual signed curvature, at order `1/β`.

The earlier block bounds (`block_L2`, `head_L2`, `block_local`) charge each star term pointwise by the
local energy `Σ_{p∋e} price_p = (|through e| - ‖s_e‖) + ‖s_e‖ v`. The first piece is the *slow singlet
frustration*, untouched by the link heat bath; it is what produces the rate `R(β) ~ log β / β`.
Here the charge is the frustration-free weight
`wfast e = 2 ‖s_e‖ (fe e - (|through e| - ‖s_e‖))`, which still dominates the star (`star_im_le`) and
whose Wilson mean is `≤ 48 max(2K,2)/β` for every volume (`wfast_mean`, from `fast_mean` and the tower
property of the exact one-link conditional law).

* `block_L2_fast`: signed block curvature through the exact orientation identity `block_eq_stars`,
  `E_β (Σ_p ⟨curl B, Im f_p⟩)² ≤ 96 B_max |E| · 48 max(2K,2)/β`.
* `head_L2_fast`: gauge-covariant head coefficients (`Yhead`, no bias by `head_identity`),
  `E_β (Σ_e Yhead_e)² ≤ Δ B_max |E| · 48 max(2K,2)/β`.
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

/-- The frustration-free star weight. -/
def wfast (e : Edge (Site n)) (U : Cf) : ℝ :=
  2 * ‖sq U e‖ * (fe e U - ((through e).card - ‖sq U e‖))

lemma wfast_cont (e : Edge (Site n)) : Continuous (wfast (n := n) e) :=
  (continuous_const.mul (continuous_norm.comp (sq_cont e))).mul
    ((fe_cont e).sub (continuous_const.sub (continuous_norm.comp (sq_cont e))))

lemma wfast_nonneg (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n)) (U : Cf) : 0 ≤ wfast e U := by
  unfold wfast
  have := fe_ge hn e U
  have h0 : 0 ≤ ‖sq U e‖ := norm_nonneg _
  have : 0 ≤ fe e U - ((through e).card - ‖sq U e‖) := by linarith
  positivity

/-- **The frustration-free weight has Wilson mean of order `1/β`**, uniformly in the volume. -/
theorem wfast_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (e : Edge (Site n)) :
    ∫ U, wfast e U ∂wmeas β ≤ 48 * max (2 * K) 2 / β := by
  haveI := wmeas_prob (n := n) β
  set d : Cf → ℝ := fun U => (through e).card - ‖sq U e‖
  set cc : Cf → ℝ := fun U => 2 * ‖sq U e‖
  have hd : Continuous d := continuous_const.sub (continuous_norm.comp (sq_cont e))
  have hcc : Continuous cc := continuous_const.mul (continuous_norm.comp (sq_cont e))
  have hde : Ext e d := fun U u => by simp only [d, sq_update hn]
  have hcce : Ext e cc := fun U u => by simp only [cc, sq_update hn]
  have hw : ∀ U, wfast e U = (fe e U - d U) * cc U := fun U => by simp only [wfast, d, cc]; ring
  have hwf : wfast e = fun U => (fe e U - d U) * cc U := funext hw
  rw [tower β {e} (F := wfast e) (wfast_cont e)]
  have hpt : ∀ W, blockMean β {e} (wfast e) W ≤ 48 * max (2 * K) 2 / β := fun W => by
    rw [hwf, blockMean_mul_exterior β {e} (fun U => fe e U - d U) cc (ext_merge hcce) W,
      blockMean_sub β e (fe_cont e) hd W, blockMean_ext β e hde W]
    have hfm := fast_mean hn hβ e W
    have hr24 : ‖sq W e‖ ≤ 24 := (sq_norm_le W e).trans (by exact_mod_cast card_through_le e)
    have hM : 0 ≤ max (2 * K) 2 / β := div_nonneg (le_trans zero_le_two (le_max_right _ _)) hβ.le
    simp only [cc, d] at hfm ⊢
    calc (blockMean β {e} (fe e) W - ((through e).card - ‖sq W e‖)) * (2 * ‖sq W e‖)
        ≤ max (2 * K) 2 / β * (2 * ‖sq W e‖) :=
          mul_le_mul_of_nonneg_right hfm (by positivity)
      _ ≤ max (2 * K) 2 / β * (2 * 24) := mul_le_mul_of_nonneg_left (by linarith) hM
      _ = 48 * max (2 * K) 2 / β := by ring
  calc ∫ W, blockMean β {e} (wfast e) W ∂wmeas β ≤ ∫ _W, 48 * max (2 * K) 2 / β ∂wmeas β :=
        integral_mono (cf_int β (blockMean_cont β {e} (wfast_cont e))) (integrable_const _) hpt
    _ = _ := by simp

/-- Sum of the weights over all links. -/
lemma wfast_sum_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) :
    (∫ U, (∑ e, wfast e U) * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      (Fintype.card (Edge (Site n)) : ℝ) * (48 * max (2 * K) 2 / β) := by
  have hc : Continuous fun U : Cf => ∑ e, wfast e U := continuous_finset_sum _ fun e _ => wfast_cont e
  rw [← integral_wmeas β hc, integral_finset_sum _ fun e _ => cf_int β (wfast_cont e)]
  calc ∑ e, ∫ U, wfast e U ∂wmeas β ≤ ∑ _e : Edge (Site n), 48 * max (2 * K) 2 / β :=
        Finset.sum_le_sum fun e _ => wfast_mean hn hβ e
    _ = _ := by simp

/-! ### Signed block curvature through the orientation identity -/

lemma Spair_sq_fast (hn : 2 ≤ (n : ℕ)) (Bb : Edge (Site n) → Fin 3 → ℝ) {Bm : ℝ}
    (hB : ∀ e, ∑ a, Bb e a ^ 2 ≤ Bm) (e : Edge (Site n)) (U : Cf) :
    Spair Bb e U ^ 2 ≤ Bm * wfast e U := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun a => Bb e a)
    (fun a => imL a ((lift (U e) : ℍ[ℝ]) * sq U e))
  have hi := star_im_le hn e U
  have hw := wfast_nonneg hn e U
  have hS : 0 ≤ ∑ a : Fin 3, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  unfold Spair
  unfold starQ at hi
  calc (∑ a, Bb e a * imL a ((lift (U e) : ℍ[ℝ]) * sq U e)) ^ 2
      ≤ (∑ a, Bb e a ^ 2) * ∑ a, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 := hcs
    _ ≤ Bm * wfast e U := by
        unfold wfast
        exact mul_le_mul (hB e) hi hS ((Finset.sum_nonneg fun a _ => sq_nonneg _).trans (hB e))

lemma adj_refl (e : Edge (Site n)) : adj e e := by
  obtain ⟨p, hp⟩ := through_nonempty e
  exact ⟨p, hp, pos e p, pos_spec e p hp⟩

/-- **Signed block curvature at order `1/β`**, frustration-free, uniformly in the volume. -/
theorem block_L2_fast (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (Bb : Edge (Site n) → Fin 3 → ℝ)
    {Bm : ℝ} (hB : ∀ e, ∑ a, Bb e a ^ 2 ≤ Bm) :
    ∫ U, (∑ p, inner ℝ (curlU U (Bq Bb) p) (imQ (fq U p))) ^ 2 ∂wmeas β ≤
      96 * Bm * ((Fintype.card (Edge (Site n)) : ℝ) * (48 * max (2 * K) 2 / β)) := by
  classical
  have hBm : 0 ≤ Bm := (Finset.sum_nonneg fun a _ => sq_nonneg _).trans (hB (Classical.arbitrary _))
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hS : ∀ e, Continuous (Spair Bb e) := fun e => Spair_cont Bb e
  have hcurv : Continuous fun U : Cf => (∑ p, inner ℝ (curlU U (Bq Bb) p) (imQ (fq U p))) ^ 2 := by
    have : (fun U : Cf => (∑ p, inner ℝ (curlU U (Bq Bb) p) (imQ (fq U p))) ^ 2) =
        fun U => (∑ e, Spair Bb e U) ^ 2 := funext fun U => by rw [block_eq_stars hn]
    rw [this]; exact (continuous_finset_sum _ fun e _ => hS e).pow 2
  rw [integral_wmeas β hcurv]
  simp_rw [block_eq_stars hn]
  have hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Spair Bb e' (Function.update U e u) = Spair Bb e' U) →
      ∫ U, bare β U * (Spair Bb e U * Spair Bb e' U) ∂prior SUtwo n = 0 := fun e e' _ hind =>
    decor_gen hn β (fun e _ a => Bb e a) (fun _ _ => continuous_const) e (hS e') (fun _ _ => rfl) hind
  have hind : ∀ e e', ¬ adj e e' → ∀ U u, Spair Bb e' (Function.update U e u) = Spair Bb e' U := by
    intro e e' hna U u
    have hgeo : ∀ p ∈ through e', ∀ k, flink p k ≠ e := fun p hp k hk => hna ⟨p, hp, k, hk⟩
    have hne : e' ≠ e := fun h => hna (h ▸ adj_refl e')
    unfold Spair; rw [Function.update_of_ne hne, sq_indep U e e' u hgeo]
  have h1 := second_moment_w (Spair Bb) hS β hzero wfast wfast_cont (M := Bm)
    (Spair_sq_fast hn Bb hB) adj adj_refl (fun e e' h => adj_symm h) (Δ := 96) (fun e => deg_le e) hind
  have h2 := wfast_sum_mean hn hβ (n := n)
  have hc : ∫ U, (∑ e, Spair Bb e U) ^ 2 * bare β U ∂prior SUtwo n =
      ∫ U, bare β U * (∑ e, Spair Bb e U) ^ 2 ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => mul_comm _ _)
  rw [hc, div_le_iff₀ hZ]
  rw [div_le_iff₀ hZ] at h2
  calc ∫ U, bare β U * (∑ e, Spair Bb e U) ^ 2 ∂prior SUtwo n
      ≤ (96 : ℕ) * Bm * ∫ U, (∑ e, wfast e U) * bare β U ∂prior SUtwo n := h1
    _ ≤ 96 * Bm * ((Fintype.card (Edge (Site n)) : ℝ) * (48 * max (2 * K) 2 / β) * partition SUtwo n β) := by
        push_cast
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-! ### Gauge-covariant head coefficients -/

lemma imQ_norm_sq (q : ℍ[ℝ]) : ‖imQ q‖ ^ 2 = ‖q‖ ^ 2 - q.re ^ 2 := by
  rw [SU2.norm_sq_eq, SU2.norm_sq_eq]
  simp [imQ]
  ring

lemma head_sq_fast (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n)) (U : Cf) :
    ‖imQ (sq U e * (lift (U e) : ℍ[ℝ]))‖ ^ 2 ≤ wfast e U := by
  rw [imQ_norm_sq]
  have h := star_im_le hn e U
  have hsum : ∑ a : Fin 3, imL a (starQ e U) ^ 2 = ‖starQ e U‖ ^ 2 - (starQ e U).re ^ 2 := by
    rw [Fin.sum_univ_three, SU2.norm_sq_eq]
    show (starQ e U).imI ^ 2 + (starQ e U).imJ ^ 2 + (starQ e U).imK ^ 2 = _
    ring
  have hn1 : ‖sq U e * (lift (U e) : ℍ[ℝ])‖ = ‖starQ e U‖ := by
    simp only [starQ, norm_mul, mul_comm]
  have hr1 : (sq U e * (lift (U e) : ℍ[ℝ])).re = (starQ e U).re := by
    simp only [starQ]; exact re_cyc _ _
  rw [hn1, hr1, ← hsum]
  exact h

/-- **Gauge-covariant head block at order `1/β`**, frustration-free, uniformly in the volume. -/
theorem head_L2_fast (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (b : Edge (Site n) → Cf → ℍ[ℝ])
    (hbc : ∀ e, Continuous (b e)) (hbi : ∀ e U u, b e (Function.update U e u) = b e U)
    {Bm : ℝ} (hBm0 : 0 ≤ Bm) (hB : ∀ e U, ‖b e U‖ ^ 2 ≤ Bm)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Yhead b e' (Function.update U e u) = Yhead b e' U) :
    ∫ U, (∑ e, Yhead b e U) ^ 2 ∂wmeas β ≤
      Δ * Bm * ((Fintype.card (Edge (Site n)) : ℝ) * (48 * max (2 * K) 2 / β)) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hY : ∀ e, Continuous (Yhead b e) := fun e => Yhead_cont b hbc e
  have hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Yhead b e' (Function.update U e u) = Yhead b e' U) →
      ∫ U, bare β U * (Yhead b e U * Yhead b e' U) ∂prior SUtwo n = 0 := fun e e' _ hi =>
    decor_head hn β b hbc e (hY e') (hbi e) hi
  have hsq : ∀ e U, Yhead b e U ^ 2 ≤ Bm * wfast e U := fun e U => by
    have h1 := abs_real_inner_le_norm (b e U) (imQ (sq U e * (lift (U e) : ℍ[ℝ])))
    have h2 := head_sq_fast hn e U
    have h3 : Yhead b e U ^ 2 ≤ ‖b e U‖ ^ 2 * ‖imQ (sq U e * (lift (U e) : ℍ[ℝ]))‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact h3.trans (mul_le_mul (hB e U) h2 (sq_nonneg _) hBm0)
  have h1 := second_moment_w (Yhead b) hY β hzero wfast wfast_cont (M := Bm) hsq R hRr hRs hdeg hind
  have h2 := wfast_sum_mean hn hβ (n := n)
  have hcY : Continuous fun U : Cf => (∑ e, Yhead b e U) ^ 2 :=
    (continuous_finset_sum _ fun e _ => hY e).pow 2
  rw [integral_wmeas β hcY]
  have hc : ∫ U, (∑ e, Yhead b e U) ^ 2 * bare β U ∂prior SUtwo n =
      ∫ U, bare β U * (∑ e, Yhead b e U) ^ 2 ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => mul_comm _ _)
  rw [hc, div_le_iff₀ hZ]
  rw [div_le_iff₀ hZ] at h2
  calc ∫ U, bare β U * (∑ e, Yhead b e U) ^ 2 ∂prior SUtwo n
      ≤ Δ * Bm * ∫ U, (∑ e, wfast e U) * bare β U ∂prior SUtwo n := h1
    _ ≤ Δ * Bm * ((Fintype.card (Edge (Site n)) : ℝ) * (48 * max (2 * K) 2 / β) * partition SUtwo n β) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end

end Foundations.Substitutions.WilsonTick.Orient
