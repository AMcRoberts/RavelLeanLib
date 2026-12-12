import Foundations.Substitutions.WilsonTick.WindowForcing
import Foundations.Spectral.ReplicaCluster

/-! Joint estimates on the actual Wilson Gibbs law. The exterior is
retained in each conditional expectation so spatial independence is
not needed for the product estimate. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Filter Finset YM YM.Lattice YM.Wilson YM.Next.Foundations
open scoped BigOperators Topology
noncomputable section
variable {n : Side}

/-- Integrate the bad-window factors one at a time under the actual
conditional Wilson law. Other factors and the retained readout are
unchanged by the corresponding block update. -/
theorem joint_wilson_window_moments {ι : Type*} (β : ℝ)
    (s : Finset ι) (B : ι → Finset (Edge (Site n))) (bad : ι → Config SUtwo n → ℝ)
    (δ : ι → ℝ) (g : Config SUtwo n → ℝ)
    (cg : Continuous g) (g0 : ∀ W, 0 ≤ g W)
    (cbad : ∀ i ∈ s, Continuous (bad i)) (bad0 : ∀ i ∈ s, ∀ W, 0 ≤ bad i W)
    (cap : ∀ i ∈ s, ∀ W, blockMean β (B i) (bad i) W ≤ δ i) (δ0 : ∀ i ∈ s, 0 ≤ δ i)
    (retained : ∀ i ∈ s, ∀ W U, g (merge (B i) W U) = g W)
    (separate : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ W U, bad j (merge (B i) W U) = bad j W) :
    (∫ W, g W * (∏ i ∈ s, bad i W) ∂wmeas β) ≤
      (∏ i ∈ s, δ i) * ∫ W, g W ∂wmeas β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let H := fun W => g W * ∏ j ∈ s, bad j W
    have hH : Continuous H := cg.mul (continuous_finsetProd _ fun j hj =>
      cbad j (Finset.mem_insert_of_mem hj))
    have hH0 (W : Config SUtwo n) : 0 ≤ H W := mul_nonneg (g0 W)
      (Finset.prod_nonneg fun j hj => bad0 j (Finset.mem_insert_of_mem hj) W)
    have hHext (W U : Config SUtwo n) : H (merge (B i) W U) = H W := by
      unfold H
      rw [retained i (Finset.mem_insert_self _ _) W U]
      congr 1
      exact Finset.prod_congr rfl fun j hj =>
        separate i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun h => hi (h.symm ▸ hj)) W U
    have hbi := cbad i (Finset.mem_insert_self _ _)
    have hstep :
        (∫ W, bad i W * H W ∂wmeas β) ≤ δ i * ∫ W, H W ∂wmeas β := by
      change (∫ W, (bad i * H) W ∂wmeas β) ≤ _
      rw [tower β (B i) (hbi.mul hH), ← integral_const_mul]
      have eq (W : Config SUtwo n) : blockMean β (B i) (bad i * H) W =
          blockMean β (B i) (bad i) W * H W :=
        blockMean_mul_exterior β (B i) (bad i) H hHext W
      simp_rw [eq]
      exact integral_mono (cf_int β ((blockMean_cont β (B i) hbi).mul hH))
        (cf_int β (hH.const_mul _)) (fun W =>
          mul_le_mul_of_nonneg_right (cap i (Finset.mem_insert_self _ _) W) (hH0 W))
    have htail := ih
      (fun j hj => cbad j (Finset.mem_insert_of_mem hj))
      (fun j hj => bad0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => cap j (Finset.mem_insert_of_mem hj))
      (fun j hj => δ0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => retained j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => separate j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    simp only [Finset.prod_insert hi]
    calc
      _ = ∫ W, bad i W * H W ∂wmeas β := by simp only [H]; congr 1; funext W; ring
      _ ≤ δ i * ∫ W, H W ∂wmeas β := hstep
      _ ≤ _ := (mul_le_mul_of_nonneg_left htail (δ0 i (Finset.mem_insert_self _ _))).trans_eq
        (by ring)

/-- Two windows can be paid separately when none of the faces read
by the second window uses a link updated by the first. -/
theorem window_rejection_exterior (B D : Finset (Edge (Site n))) (θ : ℝ)
    (separate : Disjoint (patchFaces B) (patchFaces D)) (W U : Config SUtwo n) :
    windowRejection D θ (merge B W U) = windowRejection D θ W := by
  classical
  have eq : patchEnergy D (merge B W U) = patchEnergy D W := by
    unfold patchEnergy
    apply Finset.sum_congr rfl
    intro p hp
    rw [price_fq, price_fq]
    congr 2
    apply fq_congr
    intro j
    have hn : flink p j ∉ B := by
      intro he
      have hb : p ∈ patchFaces B := Finset.mem_biUnion.mpr ⟨_,he,by simp [through]⟩
      exact Finset.disjoint_left.mp separate hb hp
    simp [merge, hn]
  unfold windowRejection
  rw [eq]

private theorem window_rejection_nonneg (B : Finset (Edge (Site n))) {θ : ℝ} (hθ : θ < 1)
    (W : Config SUtwo n) : 0 ≤ windowRejection B θ W := by
  unfold windowRejection patchEnergy
  apply le_min zero_le_one
  apply div_nonneg
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => (SUtwo.price_range _).1)
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr hθ.le)

theorem wilson_weak_window_joint_moments {ι : Type*} {β r θ : ℝ} (hβ : 0 < β)
    (hr : 0 < r) (hr1 : r ≤ 1) (hθ : θ < 1)
    (s : Finset ι) (B : ι → Finset (Edge (Site n))) (nonempty : ∀ i ∈ s, (B i).Nonempty)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (patchFaces (B i)) (patchFaces (B j)))
    (g : Config SUtwo n → ℝ) (cg : Continuous g) (g0 : ∀ W, 0 ≤ g W)
    (retained : ∀ i ∈ s, ∀ W U, g (merge (B i) W U) = g W) :
    (∫ W, g W * (∏ i ∈ s, windowRejection (B i) θ W) ∂wmeas β) ≤
      (∏ i ∈ s, windowRejectionBudget β r θ (B i)) * ∫ W, g W ∂wmeas β := by
  have cap (i : ι) (hi : i ∈ s) (W : Config SUtwo n) :=
    window_rejection_conditional hβ hr hr1 (B i) (nonempty i hi) hθ W
  have δ0 (i : ι) (hi : i ∈ s) : 0 ≤ windowRejectionBudget β r θ (B i) := by
    refine le_trans ?_ (cap i hi 1)
    unfold blockMean
    exact div_nonneg (integral_nonneg fun U =>
      mul_nonneg (window_rejection_nonneg (B i) hθ _) (bare_pos β _).le)
      (ZB_pos β (B i) 1).le
  exact joint_wilson_window_moments β s B (fun i => windowRejection (B i) θ)
    (fun i => windowRejectionBudget β r θ (B i)) g cg g0
    (fun i _ => window_rejection_cont (B i) θ) (fun i _ => window_rejection_nonneg (B i) hθ)
    cap δ0 retained (fun i hi j hj h => window_rejection_exterior (B i) (B j) θ (apart i hi j hj h))

/-- Squared continuum readouts may concentrate on the exceptional
windows. The part determined by the retained exterior satisfies the
joint moment bound. The other part is paid for by the actual block
variance, without imposing independence of the readout and the windows. -/
theorem wilson_weak_window_weighted_joint_moments {ι : Type*} {β r θ : ℝ} (hβ : 0 < β)
    (hr : 0 < r) (hr1 : r ≤ 1) (hθ : θ < 1)
    (s : Finset ι) (B : ι → Finset (Edge (Site n))) (nonempty : ∀ i ∈ s, (B i).Nonempty)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (patchFaces (B i)) (patchFaces (B j)))
    (f : Config SUtwo n → ℝ) (hf : Continuous f) :
    let A := s.biUnion B
    let g := blockMean β A f
    (∫ W, (∏ i ∈ s, windowRejection (B i) θ W) * f W ^ 2 ∂wmeas β) ≤
      2 * (∫ W, (f W - g W) ^ 2 ∂wmeas β) +
      2 * (∏ i ∈ s, windowRejectionBudget β r θ (B i)) * ∫ W, g W ^ 2 ∂wmeas β := by
  classical
  intro A g
  let b := fun W => ∏ i ∈ s, windowRejection (B i) θ W
  have hb : Continuous b :=
    continuous_finsetProd _ fun i _ => window_rejection_cont _ _
  have hg : Continuous g := blockMean_cont β A hf
  have b01 (W : Config SUtwo n) : 0 ≤ b W ∧ b W ≤ 1 := by
    have hn (i : ι) : 0 ≤ windowRejection (B i) θ W := window_rejection_nonneg _ hθ W
    exact ⟨Finset.prod_nonneg fun i _ => hn i,
      Finset.prod_le_one (fun i _ => hn i) (fun _ _ => min_le_left _ _)⟩
  have keep (i : ι) (hi : i ∈ s) (W U : Config SUtwo n) :
      g (merge (B i) W U) ^ 2 = g W ^ 2 := by
    have sub : B i ⊆ A := fun e he => Finset.mem_biUnion.mpr ⟨i,hi,he⟩
    have same (V : Config SUtwo n) : merge A (merge (B i) W U) V = merge A W V := by
      funext e
      by_cases h : e ∈ A
      · simp [merge, h]
      · have h' : e ∉ B i := fun he => h (sub he)
        simp [merge, h, h']
    unfold g blockMean ZB
    simp_rw [same]
  have weighted := wilson_weak_window_joint_moments hβ hr hr1 hθ s B nonempty apart
    (fun W => g W ^ 2) (hg.pow 2) (fun _ => sq_nonneg _) keep
  have weighted' : (∫ W, b W * g W ^ 2 ∂wmeas β) ≤
        (∏ i ∈ s, windowRejectionBudget β r θ (B i)) * ∫ W, g W ^ 2 ∂wmeas β := by
    simpa only [b, mul_comm (g _ ^ 2)] using weighted
  exact Doeblin.rare_event_readout b01 (cf_int β ((hf.sub hg).pow 2))
    (cf_int β (hb.mul (hg.pow 2))) weighted'

/-- The local good-contact factor and its weak-window remainder are
summed under the Wilson law. This is the integral version of the
finite activation expansion, with the conditional budgets proved for
the actual windows. -/
theorem wilson_window_activation_product {ι : Type*} {β r θ : ℝ} (hβ : 0 < β)
    (hr : 0 < r) (hr1 : r ≤ 1) (hθ : θ < 1)
    (s : Finset ι) (B : ι → Finset (Edge (Site n))) (nonempty : ∀ i ∈ s, (B i).Nonempty)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (patchFaces (B i)) (patchFaces (B j)))
    (g : Config SUtwo n → ℝ) (cg : Continuous g) (g0 : ∀ W, 0 ≤ g W)
    (retained : ∀ i ∈ s, ∀ W U, g (merge (B i) W U) = g W)
    (activation : ι → Config SUtwo n → ℝ) (good : ι → ℝ) (good0 : ∀ i ∈ s, 0 ≤ good i)
    (ca : ∀ i ∈ s, Continuous (activation i))
    (bound : ∀ i ∈ s, ∀ W, 0 ≤ activation i W ∧
      activation i W ≤ good i + windowRejection (B i) θ W) :
    (∫ W, g W * (∏ i ∈ s, activation i W) ∂wmeas β) ≤
      (∏ i ∈ s, (good i + windowRejectionBudget β r θ (B i))) * ∫ W, g W ∂wmeas β := by
  classical
  let bad := fun i => windowRejection (B i) θ
  let δ := fun i => windowRejectionBudget β r θ (B i)
  have hb (i : ι) : Continuous (bad i) := window_rejection_cont (B i) θ
  have hprod : Continuous (fun W => g W * ∏ i ∈ s, (good i + bad i W)) :=
    cg.mul (continuous_finsetProd _ fun i _ => continuous_const.add (hb i))
  have expand (W : Config SUtwo n) :
      (∏ i ∈ s, (good i + bad i W)) =
        ∑ A ∈ s.powerset, (∏ i ∈ A, bad i W) * ∏ i ∈ s \ A, good i := by
    simp_rw [add_comm (good _)]
    exact Finset.prod_add _ _ _
  calc
    _ ≤ ∫ W, g W * (∏ i ∈ s, (good i + bad i W)) ∂wmeas β :=
      integral_mono (cf_int β (cg.mul (continuous_finsetProd _ ca))) (cf_int β hprod)
        (fun W => mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun i hi => (bound i hi W).1) (fun i hi => (bound i hi W).2))
          (g0 W))
    _ = ∑ A ∈ s.powerset, ((∏ i ∈ s \ A, good i) *
        ∫ W, g W * (∏ i ∈ A, bad i W) ∂wmeas β) := by
      simp_rw [expand, Finset.mul_sum]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro A _
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun W => by ring
      · intro A _
        exact cf_int β (cg.mul ((continuous_finsetProd _ (fun i _ => hb i)).mul continuous_const))
    _ ≤ ∑ A ∈ s.powerset, ((∏ i ∈ s \ A, good i) *
        ((∏ i ∈ A, δ i) * ∫ W, g W ∂wmeas β)) := by
      apply Finset.sum_le_sum
      intro A hA
      have sub := Finset.mem_powerset.mp hA
      exact mul_le_mul_of_nonneg_left
        (wilson_weak_window_joint_moments hβ hr hr1 hθ A B (fun i hi => nonempty i (sub hi))
          (fun i hi j hj => apart i (sub hi) j (sub hj)) g cg g0 (fun i hi => retained i (sub hi)))
        (Finset.prod_nonneg fun i hi => good0 i (Finset.mem_sdiff.mp hi).1)
    _ = _ := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      apply congrArg (· * ∫ W, g W ∂wmeas β)
      simpa only [δ, add_comm, mul_comm] using (Finset.prod_add δ good s).symm


/-- The actual conditional rejection cost separates into a
frontier-to-volume ratio and an explicit small-cap entropy cost.
The bound is independent of the total size of the torus. -/
theorem window_rejection_budget_surface_volume {β r θ : ℝ} (hβ : 0 < β)
    (hr : 0 < r) (hr1 : r ≤ 1) (hθ : θ < 1)
    (B : Finset (Edge (Site n))) (hne : B.Nonempty) :
    windowRejectionBudget β r θ B ≤
      (4 / (1 - θ)) *
        (2 * (((patchFaces B \ interiorFaces B).card : ℝ) / B.card) +
          384 * r + (Real.log (8 * Real.pi) - 2 * Real.log r) / β) := by
  have hr2 : r ≤ Real.sqrt r := by
    have h := Real.sq_sqrt hr.le
    exact (sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mp (by nlinarith only [h, mul_le_mul_of_nonneg_left hr1 hr.le])
  let b := ∫ u, bump r u ∂SUtwo.probHaar
  have kpi : 0 < 8 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have lower : r^2 / (8 * Real.pi) ≤ b :=
    (div_le_div_of_nonneg_right (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hr2 hr.le)
      kpi.le).trans (bump_mean hr hr1)
  have bp : 0 < b := (div_pos (sq_pos_of_pos hr) kpi).trans_le lower
  have lg : Real.log (1 / b) ≤ Real.log (8 * Real.pi) - 2 * Real.log r := by
    have hinv := one_div_le_one_div_of_le (div_pos (sq_pos_of_pos hr) kpi) lower
    have h := Real.log_le_log (one_div_pos.mpr bp) hinv
    rwa [one_div_div, Real.log_div kpi.ne' (pow_ne_zero _ hr.ne'), Real.log_pow] at h
  have hc : 0 < (B.card : ℝ) := by exact_mod_cast hne.card_pos
  have hfaces : ((interiorFaces B).card : ℝ) ≤ 24 * B.card := by
    have sub : interiorFaces B ⊆ patchFaces B := by
      unfold interiorFaces
      exact Finset.filter_subset _ _
    have hh := (Finset.card_le_card sub).trans
      (Finset.card_biUnion_le_card_mul B through 24 (fun e _ => card_through_le e))
    simpa [mul_comm] using (show ((interiorFaces B).card : ℝ) ≤ (B.card : ℝ) * 24 by exact_mod_cast hh)
  have hθ' : 0 < 1 - θ := sub_pos.mpr hθ
  unfold windowRejectionBudget
  have he :
      16 * r * ((interiorFaces B).card : ℝ) ≤ 384 * r * B.card := by
    have h := mul_le_mul_of_nonneg_left hfaces (show 0 ≤ 16*r by positivity)
    linarith only [h]
  have hlog := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left lg hc.le) hβ.le
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (2 * ((patchFaces B \ interiorFaces B).card : ℝ))) he) hlog) (by norm_num : (0 : ℝ) ≤ 4)) (mul_pos hc hθ').le).trans_eq ?_
  field_simp [hc.ne', hθ'.ne', hβ.ne']


/-- Growing Wilson windows with vanishing frontier-to-volume ratio
have vanishing conditional weak-staple budget at weak coupling, even
when the ambient periods vary. -/
theorem wilson_window_rejection_budget_continuum
    (period : ℕ → Side) (B : ∀ j, Finset (Edge (Site (period j))))
    (ne : ∀ j, (B j).Nonempty) (β : ℕ → ℝ) (scale : Tendsto β atTop atTop)
    {θ : ℝ} (hθ : θ < 1)
    (frontier : Tendsto (fun j =>
      ((patchFaces (B j) \ interiorFaces (B j)).card : ℝ) / (B j).card) atTop (𝓝 0)) :
    Tendsto (fun j => windowRejectionBudget (β j) (β j)⁻¹ θ (B j)) atTop (𝓝 0) := by
  have large : ∀ᶠ j in atTop, 1 ≤ β j := scale.eventually (eventually_ge_atTop 1)
  have inv := tendsto_inv_atTop_zero.comp scale
  have lg : Tendsto (fun j => Real.log (β j) / β j) atTop (𝓝 0) :=
    (show Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp scale
  have err : Tendsto (fun j => (Real.log (8 * Real.pi) + 2 * Real.log (β j)) / β j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, add_mul, mul_assoc, zero_add, mul_zero, Function.comp_def] using
      (inv.const_mul (Real.log (8 * Real.pi))).add (lg.const_mul 2)
  have up :
      Tendsto (fun j => (4 / (1 - θ)) *
        (2 * (((patchFaces (B j) \ interiorFaces (B j)).card : ℝ) / (B j).card) +
          384 * (β j)⁻¹ + (Real.log (8 * Real.pi) + 2 * Real.log (β j)) / β j)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, Function.comp_def] using
      (((frontier.const_mul 2).add (inv.const_mul 384)).add err).const_mul (4 / (1 - θ))
  apply squeeze_zero' _ _ up
  · filter_upwards [large] with j hj
    have hβ : 0 < β j := zero_lt_one.trans_le hj
    have h := window_rejection_conditional hβ (inv_pos.mpr hβ) (inv_le_one_of_one_le₀ hj)
      (B j) (ne j) hθ 1
    refine le_trans ?_ h
    unfold blockMean
    exact div_nonneg (integral_nonneg fun U =>
      mul_nonneg (window_rejection_nonneg (B j) hθ _) (bare_pos _ _).le) (ZB_pos _ _ _).le
  · filter_upwards [large] with j hj
    have hβ : 0 < β j := zero_lt_one.trans_le hj
    have h := window_rejection_budget_surface_volume hβ (inv_pos.mpr hβ)
      (inv_le_one_of_one_le₀ hj) hθ (B j) (ne j)
    simpa only [Real.log_inv, mul_neg, sub_neg_eq_add] using h


end
end Foundations.Substitutions.WilsonTick.Orient
