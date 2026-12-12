import Foundations.Substitutions.WilsonTick.FrontierMatch
import Foundations.Substitutions.WilsonTick.Equipart
import Foundations.Substitutions.WilsonTick.BridgeExchangeLoss

/-! A Wilson block can supply a low-energy interior even with its whole exterior fixed. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations
open scoped BigOperators

noncomputable section

variable {n : Side}

/-- The plaquettes whose four links are free in the block. -/
def interiorFaces (B : Finset (Edge (Site n))) : Finset (Face (Per n)) := by
  classical
  exact (patchFaces B).filter fun p => ∀ k, flink p k ∈ B

def patchEnergy (B : Finset (Edge (Site n))) (W : Config SUtwo n) : ℝ :=
  ∑ p ∈ patchFaces B, SUtwo.price (faceValue W p)

lemma patch_energy_cont (B : Finset (Edge (Site n))) : Continuous (patchEnergy B) :=
  continuous_finsetSum _ fun p _ => face_cont p

private lemma patch_weight_factor (β : ℝ) (B : Finset (Edge (Site n))) (W U : Config SUtwo n) :
    bare β (merge B W U) =
      Real.exp (-β * ∑ p ∈ Finset.univ \ patchFaces B, SUtwo.price (faceValue W p)) *
        Real.exp (-β * patchEnergy B (merge B W U)) := by
  classical
  have same : (∑ p ∈ Finset.univ \ patchFaces B, SUtwo.price (faceValue (merge B W U) p)) =
      ∑ p ∈ Finset.univ \ patchFaces B, SUtwo.price (faceValue W p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [price_fq, price_fq]
    congr 2
    apply fq_congr
    intro k
    have off : flink p k ∉ B := fun he => (Finset.mem_sdiff.mp hp).2
      (Finset.mem_biUnion.mpr ⟨_, he, by simp [through]⟩)
    simp [merge, off]
  unfold bare energy patchEnergy
  rw [← Finset.sum_sdiff (Finset.subset_univ (patchFaces B)), same, mul_add, Real.exp_add]

private lemma patch_energy_on_cap (B : Finset (Edge (Site n))) (W U : Config SUtwo n)
    {r : ℝ} (hr : 0 ≤ r) (cap : ∀ e ∈ B, SUtwo.price (U e) ≤ r) :
    patchEnergy B (merge B W U) ≤
      2 * ((patchFaces B \ interiorFaces B).card : ℝ) +
        16 * r * ((interiorFaces B).card : ℝ) := by
  classical
  have sub : interiorFaces B ⊆ patchFaces B := by unfold interiorFaces; exact Finset.filter_subset _ _
  unfold patchEnergy
  rw [← Finset.sum_sdiff sub]
  apply add_le_add
  · calc
      _ ≤ ∑ p ∈ patchFaces B \ interiorFaces B, (2 : ℝ) :=
        Finset.sum_le_sum fun p _ => (SUtwo.price_range (faceValue (merge B W U) p)).2
      _ = _ := by simp; ring
  · calc
      _ ≤ ∑ p ∈ interiorFaces B, 16 * r := by
        refine Finset.sum_le_sum fun p hp => ?_
        have inside : ∀ k, flink p k ∈ B := (Finset.mem_filter.mp hp).2
        have same : fq (merge B W U) p = fq (merge B 1 U) p :=
          fq_congr p fun k => by simp [merge, inside k]
        rw [price_fq, same, ← price_fq]
        apply face_le _ _ hr
        intro e
        by_cases he : e ∈ B
        · simpa [merge, he] using cap e he
        · simp [merge, he, hr]
      _ = _ := by simp; ring

/-- Pointwise in the exterior, the expected block energy pays the
boundary faces once, plus the Haar cost of filling the interior. -/
theorem conditional_window_energy {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (hr1 : r ≤ 1)
    (B : Finset (Edge (Site n))) (W : Config SUtwo n) :
    blockMean β B (patchEnergy B) W ≤
      2 * ((patchFaces B \ interiorFaces B).card : ℝ) +
      16 * r * ((interiorFaces B).card : ℝ) +
      B.card * Real.log (1 / (∫ u, bump r u ∂SUtwo.probHaar)) / β := by
  classical
  let μ := prior SUtwo n
  let S := fun U => patchEnergy B (merge B W U)
  let Z := ∫ U, Real.exp (-β * S U) ∂μ
  let b := ∫ u, bump r u ∂SUtwo.probHaar
  let A := 2 * ((patchFaces B \ interiorFaces B).card : ℝ) +
    16 * r * ((interiorFaces B).card : ℝ)
  have hb : 0 < b := (by positivity : 0 < r * Real.sqrt r / (8 * Real.pi)).trans_le (bump_mean hr hr1)
  have hS : Continuous S := (patch_energy_cont B).comp ((merge_cont B).comp
    (continuous_const.prodMk continuous_id))
  have int (f : Config SUtwo n → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : Continuous (fun U => Real.exp (-β * S U)) := Real.continuous_exp.comp (hS.const_mul _)
  have hZ : 0 < Z := integral_exp_pos (int _ hw)
  have hcap (U : Config SUtwo n) :
      Real.exp (-β * A) * (∏ e ∈ B, bump r (U e)) ≤ Real.exp (-β * S U) := by
    by_cases good : ∀ e ∈ B, SUtwo.price (U e) < r
    · have hP : ∏ e ∈ B, bump r (U e) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => bump_nonneg _ _) (fun _ _ => bump_le_one hr _)
      have hA : S U ≤ A := patch_energy_on_cap B W U hr.le (fun e he => (good e he).le)
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hP).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hA (by linarith)))
    · push Not at good
      obtain ⟨e, he, hval⟩ := good
      rw [Finset.prod_eq_zero he (bump_zero hr _ hval), mul_zero]
      exact (Real.exp_pos _).le
  have hx : (∫ U, ∏ e ∈ B, bump r (U e) ∂μ) = b ^ B.card := by
    let f : Edge (Site n) → SUtwo.El → ℝ := fun e u => if e ∈ B then bump r u else 1
    have hf (U : Config SUtwo n) : (∏ e, f e (U e)) = ∏ e ∈ B, bump r (U e) := by
      rw [← Finset.prod_filter]
      simp
    simp_rw [← hf]
    change (∫ U, ∏ e, f e (U e) ∂Measure.pi (fun _ => SUtwo.probHaar)) = _
    rw [integral_fintype_prod_eq_prod f]
    have h (e : Edge (Site n)) : (∫ u, f e u ∂SUtwo.probHaar) = if e ∈ B then b else 1 := by
      by_cases he : e ∈ B <;> simp [f, he, b]
    simp_rw [h]
    rw [← Finset.prod_filter]
    simp
  have hlo : Real.exp (-β * A) * b ^ B.card ≤ Z := by
    have hp : Continuous (fun U : Config SUtwo n => ∏ e ∈ B, bump r (U e)) :=
      continuous_finsetProd _ fun e _ => (bump_cont r).comp (continuous_apply e)
    have h := integral_mono (int _ (hp.const_mul (Real.exp (-β * A)))) (int _ hw) hcap
    rwa [integral_const_mul, hx] at h
  have loglo := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos hb _)) hlo
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ hb.ne'), Real.log_exp, Real.log_pow] at loglo
  have hG := gibbs_mean μ S β (int _ hw) (int _ (hS.mul hw))
  change β * (∫ U, S U * Real.exp (-β * S U) ∂μ) ≤ -(Z * Real.log Z) at hG
  have eq : blockMean β B (patchEnergy B) W =
      (∫ U, S U * Real.exp (-β * S U) ∂μ) / Z := by
    unfold blockMean ZB
    simp_rw [patch_weight_factor]
    let c := Real.exp (-β * ∑ p ∈ Finset.univ \ patchFaces B, SUtwo.price (faceValue W p))
    have h (U : Config SUtwo n) :
        S U * (c * Real.exp (-β * S U)) = c * (S U * Real.exp (-β * S U)) := by ring
    change (∫ U, S U * (c * Real.exp (-β * S U)) ∂μ) /
      (∫ U, c * Real.exp (-β * S U) ∂μ) = _
    simp_rw [h, integral_const_mul]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  rw [eq]
  change (∫ U, S U * Real.exp (-β * S U) ∂μ) / Z ≤ A + B.card * Real.log (1 / b) / β
  rw [one_div, Real.log_inv, div_le_iff₀ hZ]
  have hbound : -(Real.log Z) ≤ β * A - B.card * Real.log b := by linarith only [loglo]
  apply le_of_mul_le_mul_left _ hβ
  have h := mul_le_mul_of_nonneg_left hbound hZ.le
  calc
    _ ≤ -(Z * Real.log Z) := hG
    _ ≤ Z * (β * A - B.card * Real.log b) := by linarith only [h]
    _ = _ := by field_simp; ring

/-- A whole collection of weak staples is charged to the same plaquette
energy. A face contributes at most its four incidences. -/
theorem window_deficit_budget (hn : 2 ≤ (n : ℕ)) (B : Finset (Edge (Site n)))
    (W : Config SUtwo n) :
    (∑ e ∈ B, (((through e).card : ℝ) - ‖sq W e‖)) ≤ 4 * patchEnergy B W := by
  classical
  let price := fun p : Face (Per n) => SUtwo.price (faceValue W p)
  have hnon (p : Face (Per n)) : 0 ≤ price p := (SUtwo.price_range _).1
  have hl (e : Edge (Site n)) : ((through e).card : ℝ) - ‖sq W e‖ ≤ ∑ p ∈ through e, price p := by
    have h := sq_ge W e
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    change ((through e).card : ℝ) - (∑ p ∈ through e, price p) ≤ ‖sq W e‖ at h
    linarith only [h]
  have counted :
      (∑ e ∈ B, ∑ p ∈ through e, price p) =
        ∑ p, ∑ k : Fin 4, if flink p k ∈ B then price p else 0 := by
    have h := double_count hn (fun e p => if e ∈ B then price p else 0)
    have conv (e : Edge (Site n)) :
        (∑ p ∈ through e, if e ∈ B then price p else 0) =
          if e ∈ B then ∑ p ∈ through e, price p else 0 := by
      split_ifs <;> simp
    simp_rw [conv] at h
    simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using h
  calc
    _ ≤ ∑ e ∈ B, ∑ p ∈ through e, price p := Finset.sum_le_sum fun e _ => hl e
    _ = _ := counted
    _ ≤ ∑ p, if p ∈ patchFaces B then 4 * price p else 0 := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p ∈ patchFaces B
      · rw [if_pos hp]
        calc
          _ ≤ ∑ k : Fin 4, price p := Finset.sum_le_sum fun k _ => by
            split_ifs <;> simp [hnon p]
          _ = _ := by simp
      · rw [if_neg hp]
        apply le_of_eq
        exact Finset.sum_eq_zero fun k _ => if_neg fun he =>
          hp (Finset.mem_biUnion.mpr ⟨_, he, by simp [through]⟩)
    _ = _ := by
      unfold patchEnergy
      rw [← Finset.sum_filter, Finset.mul_sum]
      simp [price]

/-- A block with low boundary-to-volume ratio has a low proportion of
weak sites, uniformly in its exterior. -/
theorem weak_frontier_count (hn : 2 ≤ (n : ℕ)) (B : Finset (Edge (Site n)))
    (W : Config SUtwo n) (θ : ℝ) :
    ((B.filter fun e => ‖sq W e‖ < θ).card : ℝ) * (1 - θ) ≤ 4 * patchEnergy B W := by
  classical
  let deficit := fun e : Edge (Site n) => ((through e).card : ℝ) - ‖sq W e‖
  have h0 (e : Edge (Site n)) : 0 ≤ deficit e := sub_nonneg.mpr (sq_norm_le W e)
  let Q := B.filter (fun e => ‖sq W e‖ < θ)
  change (Q.card : ℝ) * (1 - θ) ≤ _
  calc
    _ = ∑ _ ∈ Q, (1 - θ) := by simp; ring
    _ ≤ ∑ e ∈ Q, deficit e := by
      apply Finset.sum_le_sum
      intro e he
      have heθ : ‖sq W e‖ < θ := (Finset.mem_filter.mp he).2
      have hcard : (1 : ℝ) ≤ (through e).card := by
        exact_mod_cast (Finset.card_pos.mpr (through_nonempty e))
      unfold deficit
      linarith only [heθ, hcard]
    _ ≤ ∑ e ∈ B, deficit e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => h0 e)
    _ ≤ _ := window_deficit_budget hn B W

/-- Continuous upper estimate for the fraction of weak staples. -/
def windowRejection (B : Finset (Edge (Site n))) (θ : ℝ) (W : Config SUtwo n) : ℝ :=
  min 1 (4 * patchEnergy B W / ((B.card : ℝ) * (1 - θ)))

lemma window_rejection_cont (B : Finset (Edge (Site n))) (θ : ℝ) :
    Continuous (windowRejection B θ) :=
  continuous_const.min (((patch_energy_cont B).const_mul 4).div_const _)

theorem weak_fraction_le_rejection (hn : 2 ≤ (n : ℕ)) (B : Finset (Edge (Site n)))
    (hB : B.Nonempty) (W : Config SUtwo n) {θ : ℝ} (hθ : θ < 1) :
    ((B.filter fun e => ‖sq W e‖ < θ).card : ℝ) / B.card ≤ windowRejection B θ W := by
  classical
  let w : ℝ := (B.filter fun e => ‖sq W e‖ < θ).card
  have hcard : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hθ' : 0 < 1 - θ := sub_pos.mpr hθ
  unfold windowRejection
  apply le_min
  · apply (div_le_one hcard).mpr
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun e => ‖sq W e‖ < θ) B)
  · change w / _ ≤ _
    rw [div_le_div_iff₀ hcard (mul_pos hcard hθ')]
    calc
      w * ((B.card : ℝ) * (1 - θ)) = (w * (1 - θ)) * B.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (weak_frontier_count hn B W θ) hcard.le

/-- The per-window rejection budget with the original exterior fixed. -/
def windowRejectionBudget (β r θ : ℝ) (B : Finset (Edge (Site n))) : ℝ :=
  4 * (2 * ((patchFaces B \ interiorFaces B).card : ℝ) +
    16 * r * ((interiorFaces B).card : ℝ) +
    B.card * Real.log (1 / (∫ u, bump r u ∂SUtwo.probHaar)) / β) /
      ((B.card : ℝ) * (1 - θ))

theorem window_rejection_conditional {β r θ : ℝ} (hβ : 0 < β) (hr : 0 < r) (hr1 : r ≤ 1)
    (B : Finset (Edge (Site n))) (hB : B.Nonempty) (hθ : θ < 1) (W : Config SUtwo n) :
    blockMean β B (windowRejection B θ) W ≤ windowRejectionBudget β r θ B := by
  let b := windowRejection B θ
  let D : ℝ := B.card * (1 - θ)
  have hp : 0 < D := mul_pos (by exact_mod_cast hB.card_pos) (by linarith)
  have hb : Continuous b := window_rejection_cont B θ
  have hc (W : Config SUtwo n) :
      blockMean β B b W ≤ (4 / D) * blockMean β B (patchEnergy B) W := by
    have hnorm := ZB_pos β B W
    unfold blockMean
    rw [← mul_div_assoc, ← integral_const_mul]
    apply div_le_div_of_nonneg_right _ hnorm.le
    have hmerge : Continuous (fun U : Config SUtwo n => merge B W U) :=
      (merge_cont B).comp (continuous_const.prodMk continuous_id)
    have hw := (bare_cont β).comp hmerge
    have int (k : Config SUtwo n → ℝ) (hk : Continuous k) : Integrable k (prior SUtwo n) :=
      hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply integral_mono (int _ ((hb.comp hmerge).mul hw))
      (int _ (continuous_const.mul (((patch_energy_cont B).comp hmerge).mul hw)))
    intro U
    have hh : b (merge B W U) ≤ 4 * patchEnergy B (merge B W U) / D := min_le_right _ _
    calc
      b (merge B W U) * bare β (merge B W U) ≤
          (4 * patchEnergy B (merge B W U) / D) * bare β (merge B W U) :=
        mul_le_mul_of_nonneg_right hh (bare_pos β _).le
      _ = _ := by
        change _ = (4 / D) * (patchEnergy B (merge B W U) * bare β (merge B W U))
        ring
  refine (hc W).trans ?_
  change _ ≤ 4 * _ / D
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (conditional_window_energy hβ hr hr1 B W) (by norm_num)) hp.le

/-- The window estimate applies to a squared residual that can be
arbitrarily concentrated. The part explained by the exterior pays the
uniform rejection rate; the rest pays actual block variance. -/
theorem weighted_window_rejection {β r θ : ℝ} (hβ : 0 < β) (hr : 0 < r) (hr1 : r ≤ 1)
    (B : Finset (Edge (Site n))) (hB : B.Nonempty) (hθ : θ < 1)
    {f : Config SUtwo n → ℝ} (hf : Continuous f) :
    let b := windowRejection B θ
    let g := blockMean β B f
    let δ := 4 * (2 * ((patchFaces B \ interiorFaces B).card : ℝ) +
      16 * r * ((interiorFaces B).card : ℝ) +
      B.card * Real.log (1 / (∫ u, bump r u ∂SUtwo.probHaar)) / β) /
        ((B.card : ℝ) * (1 - θ))
    (∫ W, b W * f W ^ 2 ∂wmeas β) ≤
      2 * (∫ W, (f W - g W) ^ 2 ∂wmeas β) +
        2 * δ * ∫ W, g W ^ 2 ∂wmeas β := by
  intro b g δ
  let D : ℝ := B.card * (1 - θ)
  have hp : 0 < D := mul_pos (by exact_mod_cast hB.card_pos) (by linarith)
  have hb : Continuous b := window_rejection_cont B θ
  have hg : Continuous g := blockMean_cont β B hf
  have hbs (W : Config SUtwo n) : 0 ≤ b W ∧ b W ≤ 1 :=
    ⟨le_min zero_le_one (div_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => (SUtwo.price_range _).1)) hp.le),
      min_le_left _ _⟩
  have hd := window_rejection_conditional hβ hr hr1 B hB hθ
  have hbg : Continuous (fun W => b W * g W ^ 2) := hb.mul (hg.pow 2)
  have hreread : (∫ W, b W * g W ^ 2 ∂wmeas β) ≤ δ * ∫ W, g W ^ 2 ∂wmeas β := by
    rw [tower β B hbg, ← integral_const_mul]
    have e (W : Config SUtwo n) :
        blockMean β B (fun X => b X * g X ^ 2) W = blockMean β B b W * g W ^ 2 :=
      blockMean_mul_exterior β B b (fun X => g X ^ 2)
        (fun X U => congrArg (fun x : ℝ => x ^ 2) (blockMean_merge β B f X U)) W
    simp_rw [e]
    exact integral_mono (cf_int β ((blockMean_cont β B hb).mul (hg.pow 2)))
      (cf_int β (continuous_const.mul (hg.pow 2))) fun W => mul_le_mul_of_nonneg_right (hd W) (sq_nonneg _)
  exact Doeblin.rare_event_readout hbs (cf_int β ((hf.sub hg).pow 2))
    (cf_int β hbg) hreread

/-- Once good placements have paid for their squared readout, the
rejection bound absorbs the rest. The coverage premise concerns only
good placements, with no separate coverage required on weak staples. -/
theorem absorb_window_rejection {β θ C L δ : ℝ} (B : Finset (Edge (Site n)))
    {f : Config SUtwo n → ℝ} (hf : Continuous f) (hδ : 0 ≤ δ) (small : 2 * δ < 1)
    (reject :
      (∫ W, windowRejection B θ W * f W ^ 2 ∂wmeas β) ≤
        2 * (∫ W, (f W - blockMean β B f W) ^ 2 ∂wmeas β) +
          2 * δ * ∫ W, blockMean β B f W ^ 2 ∂wmeas β)
    (patch : (∫ W, (f W - blockMean β B f W) ^ 2 ∂wmeas β) ≤ L)
    (cover : (∫ W, (1 - windowRejection B θ W) * f W ^ 2 ∂wmeas β) ≤ C * L) :
    (∫ W, f W ^ 2 ∂wmeas β) ≤ ((C + 2) / (1 - 2 * δ)) * L := by
  let b := windowRejection B θ
  let g := blockMean β B f
  have hb : Continuous b := window_rejection_cont B θ
  have hg : Continuous g := blockMean_cont β B hf
  have cross : (∫ W, g W ^ 2 ∂wmeas β) = ∫ W, f W * g W ∂wmeas β := by
    have h := blockMean_symm β B hf hg
    change (∫ W, g W * g W ∂wmeas β) = ∫ W, f W * blockMean β B g W ∂wmeas β at h
    have idem (W : Config SUtwo n) : blockMean β B g W = g W := blockMean_idem β B f W
    simpa only [idem, ← pow_two] using h
  have proj : (∫ W, g W ^ 2 ∂wmeas β) ≤ ∫ W, f W ^ 2 ∂wmeas β := by
    have h := integral_mono (cf_int β (continuous_const.mul (hf.mul hg)))
      (cf_int β ((hf.pow 2).add (hg.pow 2))) (fun W =>
        show 2 * (f W * g W) ≤ f W ^ 2 + g W ^ 2 by nlinarith only [sq_nonneg (f W - g W)])
    change (∫ W, 2 * (f W * g W) ∂wmeas β) ≤ ∫ W, f W ^ 2 + g W ^ 2 ∂wmeas β at h
    rw [integral_const_mul, integral_add (f := fun W => f W ^ 2) (g := fun W => g W ^ 2)
      (cf_int β (hf.pow 2)) (cf_int β (hg.pow 2)), ← cross] at h
    linarith only [h]
  have split : (∫ W, f W ^ 2 ∂wmeas β) =
      (∫ W, (1 - b W) * f W ^ 2 ∂wmeas β) + ∫ W, b W * f W ^ 2 ∂wmeas β := by
    rw [← integral_add (f := fun W => (1 - b W) * f W ^ 2) (g := fun W => b W * f W ^ 2)
      (cf_int β ((continuous_const.sub hb).mul (hf.pow 2)))
      (cf_int β (hb.mul (hf.pow 2)))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun W => by ring)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr small)]
  have h := mul_le_mul_of_nonneg_left proj (show 0 ≤ 2 * δ by positivity)
  change (∫ W, b W * f W ^ 2 ∂wmeas β) ≤
    2 * (∫ W, (f W - g W) ^ 2 ∂wmeas β) + 2 * δ * ∫ W, g W ^ 2 ∂wmeas β at reject
  change (∫ W, (1 - b W) * f W ^ 2 ∂wmeas β) ≤ C * L at cover
  change (∫ W, (f W - g W) ^ 2 ∂wmeas β) ≤ L at patch
  nlinarith only [split, reject, patch, cover, h]

/-- Any read on the retained ancestor is a permissible center in the
patch. Thus the actual block variance can be charged to the variance
around that ancestral read. -/
theorem patch_loss_le_ancestor_loss (β : ℝ) (B : Finset (Edge (Site n)))
    {f center : Config SUtwo n → ℝ} (hf : Continuous f) (hc : Continuous center)
    (retained : ∀ W U, center (merge B W U) = center W) :
    (∫ W, (f W - blockMean β B f W) ^ 2 ∂wmeas β) ≤
      ∫ W, (f W - center W) ^ 2 ∂wmeas β := by
  let g := blockMean β B f
  let d := fun W => g W - center W
  have hg : Continuous g := blockMean_cont β B hf
  have hd : Continuous d := hg.sub hc
  have dExt (W U : Config SUtwo n) : d (merge B W U) = d W := by
    unfold d g
    rw [blockMean_merge, retained]
  have meanD (W : Config SUtwo n) : blockMean β B d W = d W := by
    have h := blockMean_mul_exterior β B (fun _ => (1 : ℝ)) d dExt W
    simpa only [one_mul, blockMean_one] using h
  have ortho : (∫ W, (f W - g W) * d W ∂wmeas β) = 0 := by
    have h := blockMean_symm β B hf hd
    have eq : (∫ W, g W * d W ∂wmeas β) = ∫ W, f W * d W ∂wmeas β := by
      simpa only [g, meanD] using h
    simp_rw [sub_mul]
    rw [integral_sub (f := fun W => f W * d W) (g := fun W => g W * d W)
      (cf_int β (hf.mul hd)) (cf_int β (hg.mul hd)), eq, sub_self]
  have decomp (W : Config SUtwo n) :
      (f W - center W) ^ 2 =
        ((f W - g W) ^ 2 + d W ^ 2) + 2 * ((f W - g W) * d W) := by unfold d; ring
  simp_rw [decomp]
  have h₁ : Integrable (fun W => (f W - g W) ^ 2) (wmeas β) := cf_int β ((hf.sub hg).pow 2)
  have h₂ : Integrable (fun W => d W ^ 2) (wmeas β) := cf_int β (hd.pow 2)
  have h₃ : Integrable (fun W => 2 * ((f W - g W) * d W)) (wmeas β) :=
    cf_int β (continuous_const.mul ((hf.sub hg).mul hd))
  have hi : Integrable (fun W => (f W - g W) ^ 2 + d W ^ 2) (wmeas β) := h₁.add h₂
  change (∫ W, (f W - g W) ^ 2 ∂wmeas β) ≤ _
  rw [integral_add hi h₃, integral_add h₁ h₂, integral_const_mul, ortho, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun W => sq_nonneg (d W))

end

end Foundations.Substitutions.WilsonTick.Orient
