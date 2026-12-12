import Foundations.Substitutions.WilsonTick.LinkEnergy

/-! One-link shared-exterior block inequality for the actual signed curvature pairing.

At a link `e`, with oriented staples `W_p = squat U p (pos e p)` and star `s = Σ_{p ∋ e} W_p`, the signed
curvature pairing with coefficients `b_{p,a}` is
`X = Σ_{p ∋ e, a} b_{p,a} · Im_a(U_e W_p)`. For any exterior common coefficient `B̄` it splits exactly
(`decomp`) as `X = X_c + X_v + X_k`:

* `X_c = Σ_a B̄_a Im_a(U_e s)` (common staple): `common_cancel`, `E_e X_c = 0` for every `β` (`haar_star_zero`);
  `common_var`, `E_e X_c² ≤ 48 max(2K,2)/β · |B̄|²` pointwise in the exterior, through `star_im_le`
  (`|Im(U_e s)|² ≤ 2‖s‖ (fe - (|through e| - ‖s‖))`) and `fast_mean` (the radial deficit
  `E_e fe - (|through e| - ‖s‖) ≤ max(2K,2)/β`).
* `X_v = Σ (E_e b_{p,a} - B̄_a) Im_a(U_e W_p)` (coefficient variation, exterior coefficients):
  `‖Q_e X_v‖² ≤ 4 (|T| D)² R(β)` if `|E_e b - B̄| ≤ D`, via `link_move` and `loss_by_price`.
* `X_k = Σ (b_{p,a} - E_e b_{p,a}) Im_a(U_e W_p)` (conditional covariance):
  `‖Q_e X_k‖² ≤ |T| Σ ‖Q_e b_{p,a}‖²`.

`star_block`: `‖Q_e X‖² ≤ 3 (48 max(2K,2) M²/β + 4 (72 D)² R(β) + 72 Σ ‖Q_e b_{p,a}‖²)`, uniformly in `n`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

local notation "Cf" => Config SUtwo n

/-- Independence of the link `e`. -/
def Ext (e : Edge (Site n)) (g : Cf → ℝ) : Prop := ∀ (U : Cf) (u : SUtwo.El), g (Function.update U e u) = g U

lemma ext_blockMean (β : ℝ) (e : Edge (Site n)) (f : Cf → ℝ) : Ext e (blockMean β {e} f) := fun U u => by
  rw [update_merge U e u, blockMean_merge]

lemma ext_merge {e : Edge (Site n)} {g : Cf → ℝ} (hg : Ext e g) (W V : Cf) : g (merge {e} W V) = g W := by
  rw [merge_single, hg]

lemma sq_update (hn : 2 ≤ (n : ℕ)) (U : Cf) (e : Edge (Site n)) (u : SUtwo.El) :
    sq (Function.update U e u) e = sq U e := by
  unfold sq
  exact Finset.sum_congr rfl fun p hp => squat_update hn U e u p _ (pos_spec e p hp)

lemma agree_update {e : Edge (Site n)} {U V : Cf} (h : ∀ e', e' ≠ e → U e' = V e') :
    V = Function.update U e (V e) := by
  funext e'
  by_cases he : e' = e
  · subst he; simp
  · rw [Function.update_of_ne he, h e' he]

lemma upd_cont (W : Cf) (e : Edge (Site n)) : Continuous fun u : SUtwo.El => Function.update W e u :=
  continuous_const.update e continuous_id

lemma haar_int {g : SUtwo.El → ℝ} (hg : Continuous g) : Integrable g SUtwo.probHaar :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma cf_int (β : ℝ) {g : Cf → ℝ} (hg : Continuous g) : Integrable g (wmeas β) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The one-link block mean through the Haar integral of the link. -/
lemma blockMean_haar (β : ℝ) (e : Edge (Site n)) {g : Cf → ℝ} (hg : Continuous g) (W : Cf) :
    blockMean β {e} g W = (∫ u, g (Function.update W e u) * bare β (Function.update W e u)
      ∂SUtwo.probHaar) / ZB β {e} W := by
  unfold blockMean
  simp_rw [merge_single W _ e]
  rw [link_int e (h := fun u => g (Function.update W e u) * bare β (Function.update W e u))
    ((hg.comp (upd_cont W e)).mul ((bare_cont β).comp (upd_cont W e)))]

lemma blockMean_sub (β : ℝ) (e : Edge (Site n)) {f g : Cf → ℝ} (hf : Continuous f) (hg : Continuous g)
    (W : Cf) : blockMean β {e} (fun U => f U - g U) W = blockMean β {e} f W - blockMean β {e} g W := by
  rw [blockMean_haar β e (g := fun U => f U - g U) (hf.sub hg), blockMean_haar β e hf,
    blockMean_haar β e hg, ← sub_div]
  congr 1
  have hb := (bare_cont β).comp (upd_cont W e)
  rw [← integral_sub (f := fun u => f (Function.update W e u) * bare β (Function.update W e u))
    (g := fun u => g (Function.update W e u) * bare β (Function.update W e u))
    (haar_int ((hf.comp (upd_cont W e)).mul hb)) (haar_int ((hg.comp (upd_cont W e)).mul hb))]
  congr 1; funext u; ring

lemma blockMean_add (β : ℝ) (e : Edge (Site n)) {f g : Cf → ℝ} (hf : Continuous f) (hg : Continuous g)
    (W : Cf) : blockMean β {e} (fun U => f U + g U) W = blockMean β {e} f W + blockMean β {e} g W := by
  rw [blockMean_haar β e (g := fun U => f U + g U) (hf.add hg), blockMean_haar β e hf,
    blockMean_haar β e hg, ← add_div]
  congr 1
  have hb := (bare_cont β).comp (upd_cont W e)
  rw [← integral_add (f := fun u => f (Function.update W e u) * bare β (Function.update W e u))
    (g := fun u => g (Function.update W e u) * bare β (Function.update W e u))
    (haar_int ((hf.comp (upd_cont W e)).mul hb)) (haar_int ((hg.comp (upd_cont W e)).mul hb))]
  congr 1; funext u; ring

lemma blockMean_mono (β : ℝ) (e : Edge (Site n)) {f g : Cf → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ U, f U ≤ g U) (W : Cf) : blockMean β {e} f W ≤ blockMean β {e} g W := by
  rw [blockMean_haar β e hf, blockMean_haar β e hg]
  have hb := (bare_cont β).comp (upd_cont W e)
  refine div_le_div_of_nonneg_right ?_ (ZB_pos β {e} W).le
  exact integral_mono (haar_int ((hf.comp (upd_cont W e)).mul hb)) (haar_int ((hg.comp (upd_cont W e)).mul hb))
    fun u => mul_le_mul_of_nonneg_right (hfg _) (bare_pos β _).le

lemma blockMean_ext (β : ℝ) (e : Edge (Site n)) {d : Cf → ℝ} (hd : Ext e d) (W : Cf) :
    blockMean β {e} d W = d W := by
  have h := blockMean_mul_exterior β {e} (fun _ => (1 : ℝ)) d (ext_merge hd) W
  simp only [one_mul, blockMean_one] at h
  exact h

/-- The projection loses at most the second moment. -/
lemma loss_le_sq (β : ℝ) (e : Edge (Site n)) {f : Cf → ℝ} (hf : Continuous f) :
    ∫ W, (f W - blockMean β {e} f W) ^ 2 ∂wmeas β ≤ ∫ W, f W ^ 2 ∂wmeas β := by
  set m := blockMean β {e} f
  have hm : Continuous m := blockMean_cont β {e} hf
  have hfm : ∫ W, f W * m W ∂wmeas β = ∫ W, m W * m W ∂wmeas β := by
    rw [tower β {e} (F := fun W => f W * m W) (hf.mul hm)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    exact blockMean_mul_exterior β {e} f m (blockMean_merge β {e} f) W
  have e1 : ∀ W, (f W - m W) ^ 2 = f W ^ 2 - 2 * (f W * m W) + m W * m W := fun W => by ring
  simp_rw [e1]
  rw [integral_add (f := fun W => f W ^ 2 - 2 * (f W * m W)) (g := fun W => m W * m W)
      (cf_int β ((hf.pow 2).sub (continuous_const.mul (hf.mul hm)))) (cf_int β (hm.mul hm)),
    integral_sub (f := fun W => f W ^ 2) (g := fun W => 2 * (f W * m W)) (cf_int β (hf.pow 2))
      (cf_int β (continuous_const.mul (hf.mul hm))), integral_const_mul, hfm]
  have : 0 ≤ ∫ W, m W * m W ∂wmeas β := integral_nonneg fun W => mul_self_nonneg _
  linarith

/-! ### The common staple -/

/-- The star `U_e s_e`. -/
def starQ (e : Edge (Site n)) (U : Cf) : ℍ[ℝ] := (lift (U e) : ℍ[ℝ]) * sq U e

lemma lift_e_cont (e : Edge (Site n)) : Continuous fun U : Cf => ((lift (U e) : S3) : ℍ[ℝ]) :=
  (continuous_subtype_val.comp lift_cont).comp (continuous_apply e)

lemma starQ_cont (e : Edge (Site n)) : Continuous (starQ (n := n) e) :=
  (lift_e_cont e).mul (sq_cont e)

lemma imL_cont (a : Fin 3) : Continuous (imL a) := (imL a).continuous_of_finiteDimensional

/-- The common-staple part. -/
def Xc (e : Edge (Site n)) (Bb : Fin 3 → Cf → ℝ) (U : Cf) : ℝ := ∑ a, Bb a U * imL a (starQ e U)

lemma Xc_cont (e : Edge (Site n)) {Bb : Fin 3 → Cf → ℝ} (hB : ∀ a, Continuous (Bb a)) :
    Continuous (Xc e Bb) :=
  continuous_finset_sum _ fun a _ => (hB a).mul ((imL_cont a).comp (starQ_cont e))

/-- **Conditional common-staple cancellation**, for every `β`. -/
theorem common_cancel (hn : 2 ≤ (n : ℕ)) (β : ℝ) (e : Edge (Site n)) {Bb : Fin 3 → Cf → ℝ}
    (hB : ∀ a, Continuous (Bb a)) (hBe : ∀ a, Ext e (Bb a)) (W : Cf) :
    blockMean β {e} (Xc e Bb) W = 0 := by
  rw [blockMean_haar β e (Xc_cont e hB) W]
  have hpt : ∀ u, Xc e Bb (Function.update W e u) * bare β (Function.update W e u) =
      ∑ a, Bb a W * (bare β (Function.update W e u) * imL a ((lift u : ℍ[ℝ]) * sq W e)) := fun u => by
    simp only [Xc, starQ, hBe, Function.update_self, sq_update hn, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [hBe a W u]; ring
  simp_rw [hpt]
  rw [integral_finset_sum (f := fun a u => Bb a W * (bare β (Function.update W e u) *
    imL a ((lift u : ℍ[ℝ]) * sq W e))) _ fun a _ => haar_int (continuous_const.mul
    (((bare_cont β).comp (upd_cont W e)).mul ((imL_cont a).comp
      ((continuous_subtype_val.comp lift_cont).mul continuous_const))))]
  rw [Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, haar_star_zero hn β W e a, mul_zero],
    zero_div]

/-- The fast radial deficit of the link energy, pointwise in the exterior. -/
theorem fast_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (e : Edge (Site n)) (W : Cf) :
    blockMean β {e} (fe e) W - ((through e).card - ‖sq W e‖) ≤ max (2 * K) 2 / β := by
  set r := ‖sq W e‖ with hr
  set a := ((through e).card : ℝ) - r
  set Z := ∫ x, wt β e W x ∂σ
  have hZ : 0 < Z := Zw_pos β e W
  rw [mean_eq hn]
  have hsplit : (∫ x, Fx e W x * wt β e W x ∂σ) / Z - a =
      (∫ x, (r - inner ℝ (x : ℍ[ℝ]) (star (sq W e))) * wt β e W x ∂σ) / Z := by
    have e1 : ∀ x : S3, (r - inner ℝ (x : ℍ[ℝ]) (star (sq W e))) * wt β e W x =
        Fx e W x * wt β e W x - a * wt β e W x := fun x => by simp only [Fx, a]; ring
    simp_rw [e1]
    rw [integral_sub (f := fun x => Fx e W x * wt β e W x) (g := fun x => a * wt β e W x)
      (sphere_int ((Fx_cont e W).mul (wt_cont β e W)))
      (sphere_int (continuous_const.mul (wt_cont β e W))), integral_const_mul]
    field_simp
    rw [mul_comm Z a]
  rw [hsplit, div_le_iff₀ hZ]
  have hb : 0 < β := hβ
  by_cases hκ : 1 ≤ β * r
  · have hs : sq W e ≠ 0 := by
      intro h; rw [hr, h, norm_zero, mul_zero] at hκ; linarith
    set c := cq e W
    have hc : ‖c‖ = 1 := cq_norm e W hs
    have hin : ∀ x : S3, inner ℝ (x : ℍ[ℝ]) (star (sq W e)) = r * inner ℝ (x : ℍ[ℝ]) c := fun x => by
      rw [star_eq e W hs, real_inner_smul_right]
    have hm := cond_mean c hc hκ
    have e2 : ∀ x : S3, (r - inner ℝ (x : ℍ[ℝ]) (star (sq W e))) * wt β e W x =
        β⁻¹ * (β * r * (1 - inner ℝ (x : ℍ[ℝ]) c) * Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c)) := fun x => by
      simp only [wt, hin]
      rw [show β * (r * inner ℝ (x : ℍ[ℝ]) c) = β * r * inner ℝ (x : ℍ[ℝ]) c by ring]
      field_simp
    have hZc : Z = ∫ x, Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c) ∂σ := by
      simp only [Z, wt, hin]; congr 1; funext x; ring_nf
    simp_rw [e2]
    rw [integral_const_mul, hZc]
    rw [← hZc] at hm ⊢
    have hβi : 0 < β⁻¹ := inv_pos.mpr hb
    calc β⁻¹ * ∫ x, β * r * (1 - inner ℝ (x : ℍ[ℝ]) c) * Real.exp (β * r * inner ℝ (x : ℍ[ℝ]) c) ∂σ
        ≤ β⁻¹ * (2 * K * Z) := mul_le_mul_of_nonneg_left hm hβi.le
      _ ≤ max (2 * K) 2 / β * Z := by
          rw [show β⁻¹ * (2 * K * Z) = 2 * K / β * Z by field_simp]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hb.le) hZ.le
  · push_neg at hκ
    have hpt : ∀ x : S3, (r - inner ℝ (x : ℍ[ℝ]) (star (sq W e))) * wt β e W x ≤ 2 / β * wt β e W x :=
      fun x => by
        have h1 := abs_real_inner_le_norm (x : ℍ[ℝ]) (star (sq W e))
        rw [unit_of x, _root_.norm_star, one_mul, ← hr] at h1
        have h2 : r - inner ℝ (x : ℍ[ℝ]) (star (sq W e)) ≤ 2 / β := by
          rw [le_div_iff₀ hb]; nlinarith [(abs_le.mp h1).1]
        exact mul_le_mul_of_nonneg_right h2 (wt_pos β e W x).le
    calc _ ≤ ∫ x, 2 / β * wt β e W x ∂σ :=
          integral_mono (sphere_int ((continuous_const.sub (by fun_prop)).mul (wt_cont β e W)))
            (sphere_int (continuous_const.mul (wt_cont β e W))) hpt
      _ = 2 / β * Z := integral_const_mul _ _
      _ ≤ max (2 * K) 2 / β * Z :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hb.le) hZ.le

/-- Transverse star size bounded by the radial deficit. -/
lemma star_im_le (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n)) (U : Cf) :
    ∑ a : Fin 3, imL a (starQ e U) ^ 2 ≤
      2 * ‖sq U e‖ * (fe e U - ((through e).card - ‖sq U e‖)) := by
  set q := starQ e U
  set r := ‖sq U e‖
  have hq : ‖q‖ = r := by simp only [q, starQ, norm_mul, unit_of, one_mul, r]
  have hfe : fe e U = (through e).card - q.re := by
    have h0 := fe_update hn U e (lift (U e))
    rw [Φ_lift, Function.update_eq_self] at h0
    rw [h0, inner_def, star_star]; rfl
  have hsum : ∑ a : Fin 3, imL a q ^ 2 = r ^ 2 - q.re ^ 2 := by
    rw [Fin.sum_univ_three, ← hq, SU2.norm_sq_eq]
    show q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = _
    ring
  have hre : |q.re| ≤ r := by
    rw [← hq]
    have h2 : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [SU2.norm_sq_eq]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    exact abs_le.mpr (abs_le_of_sq_le_sq' h2 (norm_nonneg q))
  rw [hsum, hfe]
  have := abs_le.mp hre
  nlinarith

/-- **Common-staple conditional second moment**, pointwise in the exterior. -/
theorem common_var (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 0 < β) (e : Edge (Site n)) {Bb : Fin 3 → Cf → ℝ}
    (hB : ∀ a, Continuous (Bb a)) (hBe : ∀ a, Ext e (Bb a)) (W : Cf) :
    blockMean β {e} (fun U => Xc e Bb U ^ 2) W ≤ 48 * max (2 * K) 2 / β * ∑ a, Bb a W ^ 2 := by
  set S : Cf → ℝ := fun U => ∑ a, Bb a U ^ 2
  set d : Cf → ℝ := fun U => (through e).card - ‖sq U e‖
  set cc : Cf → ℝ := fun U => 2 * ‖sq U e‖ * S U
  have hS : Continuous S := continuous_finset_sum _ fun a _ => (hB a).pow 2
  have hd : Continuous d := continuous_const.sub (continuous_norm.comp (sq_cont e))
  have hcc : Continuous cc := (continuous_const.mul (continuous_norm.comp (sq_cont e))).mul hS
  have hSe : Ext e S := fun U u => Finset.sum_congr rfl fun a _ => by rw [hBe a U u]
  have hde : Ext e d := fun U u => by simp only [d, sq_update hn]
  have hcce : Ext e cc := fun U u => by
    show 2 * ‖sq (Function.update U e u) e‖ * S (Function.update U e u) = 2 * ‖sq U e‖ * S U
    rw [sq_update hn, hSe U u]
  have hpt : ∀ U, Xc e Bb U ^ 2 ≤ (fe e U - d U) * cc U := fun U => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun a => Bb a U) (fun a => imL a (starQ e U))
    have hi := star_im_le hn e U
    have hS0 : 0 ≤ S U := Finset.sum_nonneg fun a _ => sq_nonneg _
    simp only [Xc]
    calc (∑ a, Bb a U * imL a (starQ e U)) ^ 2 ≤ S U * ∑ a, imL a (starQ e U) ^ 2 := hcs
      _ ≤ S U * (2 * ‖sq U e‖ * (fe e U - ((through e).card - ‖sq U e‖))) :=
          mul_le_mul_of_nonneg_left hi hS0
      _ = (fe e U - d U) * cc U := by simp only [d, cc]; ring
  have h1 := blockMean_mono β e (f := fun U => Xc e Bb U ^ 2) (g := fun U => (fe e U - d U) * cc U)
    ((Xc_cont e hB).pow 2) (((fe_cont e).sub hd).mul hcc) hpt W
  rw [blockMean_mul_exterior β {e} (fun U => fe e U - d U) cc (ext_merge hcce) W,
    blockMean_sub β e (fe_cont e) hd W, blockMean_ext β e hde W] at h1
  have hfm := fast_mean hn hβ e W
  have hr0 : 0 ≤ ‖sq W e‖ := norm_nonneg _
  have hr24 : ‖sq W e‖ ≤ 24 := (sq_norm_le W e).trans (by exact_mod_cast card_through_le e)
  have hS0 : 0 ≤ S W := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hM : 0 ≤ max (2 * K) 2 / β := div_nonneg (le_trans zero_le_two (le_max_right _ _)) hβ.le
  simp only [cc, d] at h1 hfm
  calc blockMean β {e} (fun U => Xc e Bb U ^ 2) W
      ≤ (blockMean β {e} (fe e) W - ((through e).card - ‖sq W e‖)) * (2 * ‖sq W e‖ * S W) := h1
    _ ≤ max (2 * K) 2 / β * (2 * ‖sq W e‖ * S W) :=
        mul_le_mul_of_nonneg_right hfm (by positivity)
    _ ≤ max (2 * K) 2 / β * (2 * 24 * S W) := by
        apply mul_le_mul_of_nonneg_left _ hM; nlinarith
    _ = 48 * max (2 * K) 2 / β * ∑ a, Bb a W ^ 2 := by simp only [S]; ring

/-! ### The full signed pairing and its exact split -/

/-- Plaquette–colour index set at `e`. -/
def Tidx (e : Edge (Site n)) : Finset (Face (Per n) × Fin 3) := (through e) ×ˢ univ

lemma Tidx_card (e : Edge (Site n)) : ((Tidx e).card : ℝ) ≤ 72 := by
  unfold Tidx
  rw [card_product, card_univ, Fintype.card_fin]
  have := card_through_le e
  have : (through e).card * 3 ≤ 72 := by omega
  exact_mod_cast this

/-- The oriented plaquette field `Im_a(U_e W_p)`. -/
def Fpe (e : Edge (Site n)) (U : Cf) (i : Face (Per n) × Fin 3) : ℝ :=
  imL i.2 ((lift (U e) : ℍ[ℝ]) * squat U i.1 (pos e i.1))

lemma Fpe_cont (e : Edge (Site n)) (i : Face (Per n) × Fin 3) : Continuous fun U : Cf => Fpe e U i :=
  (imL_cont i.2).comp ((lift_e_cont e).mul (squat_cont i.1 _))

lemma Fpe_sq_le (e : Edge (Site n)) (U : Cf) (i : Face (Per n) × Fin 3) : Fpe e U i ^ 2 ≤ 1 := by
  have h := im_sum_le ((lift (U e) : ℍ[ℝ]) * squat U i.1 (pos e i.1))
  rw [norm_mul, unit_of, squat_norm, one_mul, one_pow] at h
  exact (Finset.single_le_sum (f := fun a : Fin 3 =>
    imL a ((lift (U e) : ℍ[ℝ]) * squat U i.1 (pos e i.1)) ^ 2) (fun a _ => sq_nonneg _)
    (Finset.mem_univ i.2)).trans h

/-- The signed curvature pairing at `e`. -/
def Xs (e : Edge (Site n)) (b : Face (Per n) × Fin 3 → Cf → ℝ) (U : Cf) : ℝ :=
  ∑ i ∈ Tidx e, b i U * Fpe e U i

lemma Xs_cont (e : Edge (Site n)) {b : Face (Per n) × Fin 3 → Cf → ℝ} (hb : ∀ i, Continuous (b i)) :
    Continuous (Xs e b) :=
  continuous_finset_sum _ fun i _ => (hb i).mul (Fpe_cont e i)

lemma common_as_sum (e : Edge (Site n)) (Bb : Fin 3 → Cf → ℝ) (U : Cf) :
    Xs e (fun i => Bb i.2) U = Xc e Bb U := by
  unfold Xs Xc Tidx Fpe starQ sq
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]

/-- **Exact split** into common star, coefficient variation and conditional covariance. -/
theorem decomp (β : ℝ) (e : Edge (Site n)) (b : Face (Per n) × Fin 3 → Cf → ℝ) (Bb : Fin 3 → Cf → ℝ)
    (U : Cf) :
    Xs e b U = Xc e Bb U + Xs e (fun i W => blockMean β {e} (b i) W - Bb i.2 W) U +
      Xs e (fun i W => b i W - blockMean β {e} (b i) W) U := by
  rw [← common_as_sum]
  unfold Xs
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Coefficient variation** at running coupling. -/
theorem variation_loss (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (e : Edge (Site n))
    {d : Face (Per n) × Fin 3 → Cf → ℝ} (hd : ∀ i, Continuous (d i)) (hde : ∀ i, Ext e (d i)) {D : ℝ}
    (hD : ∀ i U, |d i U| ≤ D) :
    ∫ W, (Xs e d W - blockMean β {e} (Xs e d) W) ^ 2 ∂wmeas β ≤
      4 * (72 * D) ^ 2 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  obtain ⟨p0, hp0⟩ := through_nonempty e
  have hk := pos_spec e p0 hp0
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD (p0, 0) (fun _ => 1))
  have h := loss_by_price hβ {e} (Xs_cont e hd) {p0} (fun _ => 4 * (72 * D) ^ 2) (fun _ => by positivity)
    (fun U V hUV => by
      have hUV' : ∀ e', e' ≠ e → U e' = V e' := fun e' he => hUV e' (by simpa using he)
      have hV := agree_update hUV'
      have hsq : ∀ p ∈ through e, squat V p (pos e p) = squat U p (pos e p) := fun p hp => by
        rw [hV]; exact squat_update hn U e (V e) p _ (pos_spec e p hp)
      have hdV : ∀ i, d i V = d i U := fun i => by rw [hV]; exact hde i U (V e)
      set δ := ‖(lift (U e) : ℍ[ℝ]) - lift (V e)‖
      have hdiff : |Xs e d U - Xs e d V| ≤ (Tidx e).card * (D * δ) := by
        unfold Xs
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        have hp : i.1 ∈ through e := (Finset.mem_product.mp hi).1
        rw [hdV i, Fpe, Fpe, hsq i.1 hp, ← mul_sub, ← map_sub, ← sub_mul, abs_mul]
        have hF : |imL i.2 (((lift (U e) : ℍ[ℝ]) - lift (V e)) * squat U i.1 (pos e i.1))| ≤ δ := by
          have h2 := Fpe_sq_le e U i
          have h3 := im_sum_le (((lift (U e) : ℍ[ℝ]) - lift (V e)) * squat U i.1 (pos e i.1))
          rw [norm_mul, squat_norm, mul_one] at h3
          have h4 := (Finset.single_le_sum (f := fun a : Fin 3 =>
            imL a (((lift (U e) : ℍ[ℝ]) - lift (V e)) * squat U i.1 (pos e i.1)) ^ 2)
            (fun a _ => sq_nonneg _) (Finset.mem_univ i.2)).trans h3
          exact abs_le_of_sq_le_sq' (by simpa using h4) (norm_nonneg _) |> fun h => abs_le.mpr h
        exact mul_le_mul (hD i U) hF (abs_nonneg _) hD0
      have hmove := link_move hn p0 (pos e p0) (U := U) (V := V) (fun e' he => hUV' e' (by rwa [hk] at he))
      rw [qread_move, hk] at hmove
      have hT := Tidx_card e
      have hT0 : (0 : ℝ) ≤ (Tidx e).card := Nat.cast_nonneg _
      rw [Finset.sum_singleton]
      have h5 : (Xs e d U - Xs e d V) ^ 2 ≤ ((Tidx e).card * (D * δ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      have h6 : ((Tidx e).card * (D * δ)) ^ 2 ≤ (72 * D) ^ 2 * δ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow]
        have : ((Tidx e).card : ℝ) ^ 2 ≤ 72 ^ 2 := pow_le_pow_left₀ hT0 hT 2
        nlinarith [sq_nonneg D, sq_nonneg δ, mul_nonneg (sq_nonneg D) (sq_nonneg δ)]
      nlinarith [sq_nonneg (72 * D)])
  simpa using h

/-- **Conditional covariance** part: bounded by the coefficients' own conditional variances. -/
theorem covariance_loss (β : ℝ) (e : Edge (Site n)) {b : Face (Per n) × Fin 3 → Cf → ℝ}
    (hb : ∀ i, Continuous (b i)) :
    ∫ W, (Xs e (fun i U => b i U - blockMean β {e} (b i) U) W -
        blockMean β {e} (Xs e (fun i U => b i U - blockMean β {e} (b i) U)) W) ^ 2 ∂wmeas β ≤
      72 * ∑ i ∈ Tidx e, ∫ W, (b i W - blockMean β {e} (b i) W) ^ 2 ∂wmeas β := by
  have hk : ∀ i, Continuous fun U => b i U - blockMean β {e} (b i) U := fun i =>
    (hb i).sub (blockMean_cont β {e} (hb i))
  refine (loss_le_sq β e (Xs_cont e hk)).trans ?_
  have hpt : ∀ W, Xs e (fun i U => b i U - blockMean β {e} (b i) U) W ^ 2 ≤
      72 * ∑ i ∈ Tidx e, (b i W - blockMean β {e} (b i) W) ^ 2 := fun W => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Tidx e) (fun i => b i W - blockMean β {e} (b i) W)
      (fun i => Fpe e W i)
    have hF : ∑ i ∈ Tidx e, Fpe e W i ^ 2 ≤ 72 := by
      refine (Finset.sum_le_sum fun i _ => Fpe_sq_le e W i).trans ?_
      simpa using Tidx_card e
    have h0 : 0 ≤ ∑ i ∈ Tidx e, (b i W - blockMean β {e} (b i) W) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold Xs
    nlinarith
  calc ∫ W, Xs e (fun i U => b i U - blockMean β {e} (b i) U) W ^ 2 ∂wmeas β
      ≤ ∫ W, 72 * ∑ i ∈ Tidx e, (b i W - blockMean β {e} (b i) W) ^ 2 ∂wmeas β :=
        integral_mono (cf_int β ((Xs_cont e hk).pow 2))
          (cf_int β (continuous_const.mul (continuous_finset_sum _ fun i _ => (hk i).pow 2))) hpt
    _ = _ := by
        rw [integral_const_mul, integral_finset_sum (f := fun i W => (b i W - blockMean β {e} (b i) W) ^ 2) _
          fun i _ => cf_int β ((hk i).pow 2)]

/-- **Shared-exterior one-link block inequality for the signed curvature** at running coupling. -/
theorem star_block (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (e : Edge (Site n))
    {b : Face (Per n) × Fin 3 → Cf → ℝ} (hb : ∀ i, Continuous (b i))
    {Bb : Fin 3 → Cf → ℝ} (hB : ∀ a, Continuous (Bb a)) (hBe : ∀ a, Ext e (Bb a))
    {M D : ℝ} (hM : ∀ U, ∑ a, Bb a U ^ 2 ≤ M ^ 2)
    (hD : ∀ i U, |blockMean β {e} (b i) U - Bb i.2 U| ≤ D) :
    ∫ W, (Xs e b W - blockMean β {e} (Xs e b) W) ^ 2 ∂wmeas β ≤
      3 * (48 * max (2 * K) 2 / β * M ^ 2 +
        4 * (72 * D) ^ 2 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) +
        72 * ∑ i ∈ Tidx e, ∫ W, (b i W - blockMean β {e} (b i) W) ^ 2 ∂wmeas β) := by
  haveI := wmeas_prob (n := n) β
  have hβ0 : 0 < β := by linarith
  set dv : Face (Per n) × Fin 3 → Cf → ℝ := fun i W => blockMean β {e} (b i) W - Bb i.2 W
  set dk : Face (Per n) × Fin 3 → Cf → ℝ := fun i W => b i W - blockMean β {e} (b i) W
  have hdv : ∀ i, Continuous (dv i) := fun i => (blockMean_cont β {e} (hb i)).sub (hB i.2)
  have hdk : ∀ i, Continuous (dk i) := fun i => (hb i).sub (blockMean_cont β {e} (hb i))
  have hdve : ∀ i, Ext e (dv i) := fun i U u => by simp only [dv, ext_blockMean β e _ U u, hBe i.2 U u]
  have hXc := Xc_cont e hB
  have hXv := Xs_cont e hdv
  have hXk := Xs_cont e hdk
  -- the conditional mean of the full pairing
  have hmean : ∀ W, blockMean β {e} (Xs e b) W =
      blockMean β {e} (Xs e dv) W + blockMean β {e} (Xs e dk) W := fun W => by
    have h1 : Xs e b = fun U => (Xc e Bb U + Xs e dv U) + Xs e dk U := funext fun U => decomp β e b Bb U
    rw [h1, blockMean_add β e (f := fun U => Xc e Bb U + Xs e dv U) (g := Xs e dk) (hXc.add hXv) hXk,
      blockMean_add β e (f := Xc e Bb) (g := Xs e dv) hXc hXv,
      common_cancel hn β e hB hBe, zero_add]
  have hpt : ∀ W, (Xs e b W - blockMean β {e} (Xs e b) W) ^ 2 ≤
      3 * (Xc e Bb W ^ 2 + (Xs e dv W - blockMean β {e} (Xs e dv) W) ^ 2 +
        (Xs e dk W - blockMean β {e} (Xs e dk) W) ^ 2) := fun W => by
    rw [hmean W, decomp β e b Bb W]
    nlinarith [sq_nonneg (Xc e Bb W - (Xs e dv W - blockMean β {e} (Xs e dv) W)),
      sq_nonneg (Xc e Bb W - (Xs e dk W - blockMean β {e} (Xs e dk) W)),
      sq_nonneg ((Xs e dv W - blockMean β {e} (Xs e dv) W) - (Xs e dk W - blockMean β {e} (Xs e dk) W))]
  have cv : Continuous fun W => (Xs e dv W - blockMean β {e} (Xs e dv) W) ^ 2 :=
    (hXv.sub (blockMean_cont β {e} hXv)).pow 2
  have ck : Continuous fun W => (Xs e dk W - blockMean β {e} (Xs e dk) W) ^ 2 :=
    (hXk.sub (blockMean_cont β {e} hXk)).pow 2
  have hint : ∫ W, (Xs e b W - blockMean β {e} (Xs e b) W) ^ 2 ∂wmeas β ≤
      ∫ W, 3 * (Xc e Bb W ^ 2 + (Xs e dv W - blockMean β {e} (Xs e dv) W) ^ 2 +
        (Xs e dk W - blockMean β {e} (Xs e dk) W) ^ 2) ∂wmeas β := integral_mono (cf_int β (((Xs_cont e hb).sub (blockMean_cont β {e} (Xs_cont e hb))).pow 2))
    (cf_int β (continuous_const.mul (((hXc.pow 2).add cv).add ck))) hpt
  rw [integral_const_mul, integral_add (f := fun W => Xc e Bb W ^ 2 + (Xs e dv W - blockMean β {e} (Xs e dv) W) ^ 2)
    (g := fun W => (Xs e dk W - blockMean β {e} (Xs e dk) W) ^ 2) (cf_int β ((hXc.pow 2).add cv)) (cf_int β ck),
    integral_add (f := fun W => Xc e Bb W ^ 2) (g := fun W => (Xs e dv W - blockMean β {e} (Xs e dv) W) ^ 2)
    (cf_int β (hXc.pow 2)) (cf_int β cv)] at hint
  -- common part
  have hc : ∫ W, Xc e Bb W ^ 2 ∂wmeas β ≤ 48 * max (2 * K) 2 / β * M ^ 2 := by
    rw [tower β {e} (F := fun W => Xc e Bb W ^ 2) (hXc.pow 2)]
    have hM0 : 0 ≤ 48 * max (2 * K) 2 / β :=
      div_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_two (le_max_right _ _))) hβ0.le
    calc ∫ W, blockMean β {e} (fun U => Xc e Bb U ^ 2) W ∂wmeas β
        ≤ ∫ _W, 48 * max (2 * K) 2 / β * M ^ 2 ∂wmeas β :=
          integral_mono (cf_int β (blockMean_cont β {e} (hXc.pow 2))) (integrable_const _)
            fun W => (common_var hn hβ0 e hB hBe W).trans (mul_le_mul_of_nonneg_left (hM W) hM0)
      _ = _ := by simp
  have hv : ∫ W, (Xs e dv W - blockMean β {e} (Xs e dv) W) ^ 2 ∂wmeas β ≤
      4 * (72 * D) ^ 2 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) :=
    variation_loss hn hβ e hdv hdve hD
  have hk : ∫ W, (Xs e dk W - blockMean β {e} (Xs e dk) W) ^ 2 ∂wmeas β ≤
      72 * ∑ i ∈ Tidx e, ∫ W, (b i W - blockMean β {e} (b i) W) ^ 2 ∂wmeas β :=
    covariance_loss β e hb
  linarith

end

end Foundations.Substitutions.WilsonTick.Orient
