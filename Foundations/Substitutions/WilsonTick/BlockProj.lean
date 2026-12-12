import Foundations.Substitutions.WilsonTick.DLRCoupling

/-! The block conditional expectations as commuting orthogonal projections (actual Wilson law).

`E_B = blockMean β B` (exterior fixed, interior from the normalized block-conditional Wilson law).

* `blockMean_idem`: `E_B (E_B f) = E_B f`.
* `tower`: `E_W[F] = E_W[E_B F]`; `blockMean_symm`: `E_W[(E_B f) g] = E_W[f (E_B g)]`: `E_B` is a symmetric
  idempotent on the continuous observables in `L²(μ_β)` (an orthogonal projection there).
* Locality, `Separated B B'` (no plaquette contains links of both blocks):
  `bare_factor`: `bare(X) bare(W) = bare(merge_B W U) bare(merge_{B'} W U')` for
  `X = U on B, U' on B', W elsewhere`, plaquette by plaquette;
  `blockMean_comm`: `E_B (E_{B'} f) = E_{B'} (E_B f)`: the block heat baths of separated blocks commute
  (factorization at fixed exterior). This is the commutation hypothesis of `OrderedSweep.sweep_bound`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

local notation "Cf" => Config SUtwo n

/-! ### Projection properties -/

theorem blockMean_idem (β : ℝ) (B : Finset (Edge (Site n))) (f : Cf → ℝ) (W : Cf) :
    blockMean β B (blockMean β B f) W = blockMean β B f W := by
  have h := blockMean_mul_exterior β B (fun _ => (1 : ℝ)) (blockMean β B f) (blockMean_merge β B f) W
  simp only [one_mul, blockMean_one] at h
  exact h

/-- **Tower property** under the actual Wilson measure. -/
theorem tower (β : ℝ) (B : Finset (Edge (Site n))) {F : Cf → ℝ} (hF : Continuous F) :
    ∫ W, F W ∂wmeas β = ∫ W, blockMean β B F W ∂wmeas β := by
  rw [integral_wmeas β hF, integral_wmeas β (blockMean_cont β B hF), block_dlr β B hF]
  rfl

/-- **Symmetry**: `E_W[(E_B f) g] = E_W[f (E_B g)]`. -/
theorem blockMean_symm (β : ℝ) (B : Finset (Edge (Site n))) {f g : Cf → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ W, blockMean β B f W * g W ∂wmeas β = ∫ W, f W * blockMean β B g W ∂wmeas β := by
  have h1 : ∫ W, blockMean β B f W * g W ∂wmeas β =
      ∫ W, blockMean β B f W * blockMean β B g W ∂wmeas β := by
    rw [tower β B (F := fun W => blockMean β B f W * g W) ((blockMean_cont β B hf).mul hg)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have := blockMean_mul_exterior β B g (blockMean β B f) (blockMean_merge β B f) W
    simp only at this ⊢
    rw [show (fun U => blockMean β B f U * g U) = fun U => g U * blockMean β B f U from
      funext fun U => mul_comm _ _, this, mul_comm]
  have h2 : ∫ W, f W * blockMean β B g W ∂wmeas β =
      ∫ W, blockMean β B f W * blockMean β B g W ∂wmeas β := by
    rw [tower β B (F := fun W => f W * blockMean β B g W) (hf.mul (blockMean_cont β B hg))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    exact blockMean_mul_exterior β B f (blockMean β B g) (blockMean_merge β B g) W
  rw [h1, h2]

/-! ### Locality: separated blocks commute -/

/-- No plaquette contains links of both blocks. -/
def Separated (B B' : Finset (Edge (Site n))) : Prop :=
  ∀ p : Face (Per n), (∃ k, flink p k ∈ B) → (∃ k, flink p k ∈ B') → False

lemma sep_disjoint {B B' : Finset (Edge (Site n))} (h : Separated B B') (e : Edge (Site n))
    (hB : e ∈ B) (hB' : e ∈ B') : False := by
  obtain ⟨p, hp⟩ := through_nonempty e
  have hk := pos_spec e p hp
  exact h p ⟨pos e p, by rw [hk]; exact hB⟩ ⟨pos e p, by rw [hk]; exact hB'⟩

lemma price_fq (U : Cf) (p : Face (Per n)) : SUtwo.price (faceValue U p) = 1 - (fq U p).re := by
  have h := face_price U p
  have h3 := norm_sub_sq_real (fq U p) 1
  rw [fq_norm, norm_one, inner_def] at h3
  simp only [star_one, mul_one] at h3
  linarith

lemma fq_congr {U V : Cf} (p : Face (Per n)) (h : ∀ k, U (flink p k) = V (flink p k)) :
    fq U p = fq V p := by
  unfold fq qread; simp only [h]

lemma merge_swap {B B' : Finset (Edge (Site n))} (h : Separated B B') (W U U' : Cf) :
    merge B' (merge B W U) U' = merge B (merge B' W U') U := by
  classical
  funext e
  simp only [merge]
  by_cases h1 : e ∈ B'
  · by_cases h2 : e ∈ B
    · exact (sep_disjoint h e h2 h1).elim
    · simp [h1, h2]
  · simp [h1]

/-- **Plaquette-wise factorization** of the Wilson weight for separated blocks. -/
theorem energy_factor {B B' : Finset (Edge (Site n))} (h : Separated B B') (W U U' : Cf) :
    energy (merge B' (merge B W U) U') + energy W = energy (merge B W U) + energy (merge B' W U') := by
  classical
  unfold energy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [price_fq]
  by_cases hB : ∃ k, flink p k ∈ B
  · have hB' : ∀ k, flink p k ∉ B' := fun k hk => h p hB ⟨k, hk⟩
    have e1 : fq (merge B' (merge B W U) U') p = fq (merge B W U) p :=
      fq_congr p fun k => by simp [merge, hB' k]
    have e2 : fq (merge B' W U') p = fq W p := fq_congr p fun k => by simp [merge, hB' k]
    rw [e1, e2]
  · simp only [not_exists] at hB
    have e1 : fq (merge B' (merge B W U) U') p = fq (merge B' W U') p :=
      fq_congr p fun k => by simp [merge, hB k]
    have e2 : fq (merge B W U) p = fq W p := fq_congr p fun k => by simp [merge, hB k]
    rw [e1, e2]
    ring

theorem bare_factor {B B' : Finset (Edge (Site n))} (h : Separated B B') (β : ℝ) (W U U' : Cf) :
    bare β (merge B' (merge B W U) U') * bare β W = bare β (merge B W U) * bare β (merge B' W U') := by
  have hE := energy_factor h W U U'
  have hx : -β * energy (merge B' (merge B W U) U') + -β * energy W =
      -β * energy (merge B W U) + -β * energy (merge B' W U') := by
    linear_combination (-β) * hE
  simp only [bare]
  rw [← Real.exp_add, ← Real.exp_add, hx]

/-- The inner conditional mean, factored. -/
lemma blockMean_inner {B B' : Finset (Edge (Site n))} (h : Separated B B') (β : ℝ) (f : Cf → ℝ)
    (W U : Cf) :
    blockMean β B' f (merge B W U) =
      (∫ U', f (merge B' (merge B W U) U') * bare β (merge B' W U') ∂prior SUtwo n) / ZB β B' W := by
  have hW := bare_pos β W
  have hmB := bare_pos β (merge B W U)
  have hfac : ∀ U', bare β (merge B' (merge B W U) U') =
      bare β (merge B W U) / bare β W * bare β (merge B' W U') := fun U' => by
    have := bare_factor h β W U U'
    field_simp; linarith
  have hZ : ZB β B' (merge B W U) = bare β (merge B W U) / bare β W * ZB β B' W := by
    unfold ZB; simp_rw [hfac]; rw [integral_const_mul]
  unfold blockMean
  rw [hZ]
  simp_rw [hfac]
  have e : ∀ U', f (merge B' (merge B W U) U') * (bare β (merge B W U) / bare β W * bare β (merge B' W U')) =
      bare β (merge B W U) / bare β W * (f (merge B' (merge B W U) U') * bare β (merge B' W U')) :=
    fun U' => by ring
  simp_rw [e]
  rw [integral_const_mul]
  have hZ' := ZB_pos β B' W
  field_simp

/-- **Separated block heat baths commute.** -/
theorem blockMean_comm {B B' : Finset (Edge (Site n))} (h : Separated B B') (β : ℝ) {f : Cf → ℝ}
    (hf : Continuous f) (W : Cf) :
    blockMean β B (blockMean β B' f) W = blockMean β B' (blockMean β B f) W := by
  have h' : Separated B' B := fun p a b => h p b a
  have hZ := ZB_pos β B W
  have hZ' := ZB_pos β B' W
  -- left side
  have hL : blockMean β B (blockMean β B' f) W =
      (∫ U, ∫ U', f (merge B' (merge B W U) U') * (bare β (merge B W U) * bare β (merge B' W U'))
        ∂prior SUtwo n ∂prior SUtwo n) / (ZB β B W * ZB β B' W) := by
    rw [show blockMean β B (blockMean β B' f) W = (∫ U, blockMean β B' f (merge B W U) *
      bare β (merge B W U) ∂prior SUtwo n) / ZB β B W from rfl]
    simp only [blockMean_inner h β f W]
    have e : ∀ U, (∫ U', f (merge B' (merge B W U) U') * bare β (merge B' W U') ∂prior SUtwo n) /
        ZB β B' W * bare β (merge B W U) = (ZB β B' W)⁻¹ *
          ∫ U', f (merge B' (merge B W U) U') * (bare β (merge B W U) * bare β (merge B' W U'))
            ∂prior SUtwo n := fun U => by
      rw [div_eq_inv_mul, mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
      ring
    simp_rw [e]
    rw [integral_const_mul]
    field_simp
  -- right side
  have hR : blockMean β B' (blockMean β B f) W =
      (∫ U', ∫ U, f (merge B (merge B' W U') U) * (bare β (merge B' W U') * bare β (merge B W U))
        ∂prior SUtwo n ∂prior SUtwo n) / (ZB β B' W * ZB β B W) := by
    rw [show blockMean β B' (blockMean β B f) W = (∫ U', blockMean β B f (merge B' W U') *
      bare β (merge B' W U') ∂prior SUtwo n) / ZB β B' W from rfl]
    simp only [blockMean_inner h' β f W]
    have e : ∀ U', (∫ U, f (merge B (merge B' W U') U) * bare β (merge B W U) ∂prior SUtwo n) /
        ZB β B W * bare β (merge B' W U') = (ZB β B W)⁻¹ *
          ∫ U, f (merge B (merge B' W U') U) * (bare β (merge B' W U') * bare β (merge B W U))
            ∂prior SUtwo n := fun U' => by
      rw [div_eq_inv_mul, mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      ring
    simp_rw [e]
    rw [integral_const_mul]
    field_simp
  rw [hL, hR, mul_comm (ZB β B' W)]
  congr 1
  have hc : Continuous (Function.uncurry fun (U U' : Cf) =>
      f (merge B' (merge B W U) U') * (bare β (merge B W U) * bare β (merge B' W U'))) := by
    have m1 : Continuous fun q : Cf × Cf => merge B W q.1 :=
      (merge_cont B).comp (continuous_const.prodMk continuous_fst)
    have m2 : Continuous fun q : Cf × Cf => merge B' W q.2 :=
      (merge_cont B').comp (continuous_const.prodMk continuous_snd)
    exact (hf.comp ((merge_cont B').comp (m1.prodMk continuous_snd))).mul
      (((bare_cont β).comp m1).mul ((bare_cont β).comp m2))
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only
  rw [merge_swap h W U U']
  ring

end

end Foundations.Substitutions.WilsonTick.Orient
