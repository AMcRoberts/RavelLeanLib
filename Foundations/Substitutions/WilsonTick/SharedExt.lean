import Foundations.Substitutions.WilsonTick.BlockLocal

/-! The shared-exterior block inequality for two replicas at running coupling.

* `wmeas`: the normalized Wilson measure `Z(β)⁻¹ · prior.withDensity bare_β` (the exterior-weighted
  normalization of the periodic torus), `integral_wmeas`: `∫ f dμ_β = Z⁻¹ ∫ f · bare dprior`.
* `block_restrict`: the block-local inequality for the pairings restricted to a link set `E_B`.
* `shared_block`: for any coupling `Γ` of two replicas with Wilson marginals whose star pairings agree
  off `E_B` (shared exterior), with the exterior-conditional cancellation, `Y_e² ≤ M L_e` and dependency
  degree `Δ`,
  `∫ (Σ_e Y_e(U) - Σ_e Y_e(U'))² dΓ ≤ 96 Δ M |E_B| (96 + 4 log 8π + 6 log β) / β`, `β ≥ 1`,
  independent of the torus size.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real ENNReal

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The normalized Wilson measure. -/
def wmeas (β : ℝ) : Measure (Config SUtwo n) :=
  ENNReal.ofReal (partition SUtwo n β)⁻¹ • (prior SUtwo n).withDensity fun U => ENNReal.ofReal (bare β U)

instance wmeas_finite (β : ℝ) : IsFiniteMeasure (wmeas (n := n) β) := by
  unfold wmeas
  have : IsFiniteMeasure ((prior SUtwo n).withDensity fun U => ENNReal.ofReal (bare β U)) :=
    isFiniteMeasure_withDensity_ofReal (bare_integrable β).2
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem integral_wmeas (β : ℝ) {f : Config SUtwo n → ℝ} (hf : Continuous f) :
    ∫ U, f U ∂wmeas β = (∫ U, f U * bare β U ∂prior SUtwo n) / partition SUtwo n β := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  unfold wmeas
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    ((measurable_bare β).ennreal_ofReal) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (bare_pos β U).le, mul_comm]

/-! ### Restriction to the block -/

/-- **Block-local inequality for the restricted pairings.** -/
theorem block_restrict (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (EB : Finset (Edge (Site n)))
    (Y : Edge (Site n) → Config SUtwo n → ℝ) (hYc : ∀ e, Continuous (Y e))
    (hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Y e' (Function.update U e u) = Y e' U) →
      ∫ U, bare β U * (Y e U * Y e' U) ∂prior SUtwo n = 0)
    {M : ℝ} (hM : 0 ≤ M) (hsq : ∀ e U, Y e U ^ 2 ≤ M * Lloc e U)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Y e' (Function.update U e u) = Y e' U) :
    (∫ U, (∑ e ∈ EB, Y e U) ^ 2 * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      24 * Δ * M * EB.card * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  classical
  set Y' : Edge (Site n) → Config SUtwo n → ℝ := fun e U => if e ∈ EB then Y e U else 0 with hY'
  have hY'c : ∀ e, Continuous (Y' e) := fun e => by
    simp only [hY']; split_ifs
    · exact hYc e
    · exact continuous_const
  have hsum : ∀ U, ∑ e, Y' e U = ∑ e ∈ EB, Y e U := fun U => by
    simp only [hY']; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hzero' : ∀ e e', ¬ (e' = e) → (∀ U u, Y' e' (Function.update U e u) = Y' e' U) →
      ∫ U, bare β U * (Y' e U * Y' e' U) ∂prior SUtwo n = 0 := by
    intro e e' hne hG
    simp only [hY']
    by_cases he : e ∈ EB
    · by_cases he' : e' ∈ EB
      · simp only [he, he', if_true]
        refine hzero e e' hne fun U u => ?_
        have := hG U u; simp only [hY', he', if_true] at this; exact this
      · simp [he']
    · simp [he]
  have hsupp : ∀ e, e ∉ EB → ∀ U, Y' e U = 0 := fun e he U => by simp [hY', he]
  have hsq' : ∀ e U, Y' e U ^ 2 ≤ M * Lloc e U := fun e U => by
    simp only [hY']; split_ifs
    · exact hsq e U
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hM (Finset.sum_nonneg fun p _ => (Gauge.price_range SUtwo _).1)
  have hind' : ∀ e e', ¬ R e e' → ∀ U u, Y' e' (Function.update U e u) = Y' e' U := fun e e' h U u => by
    simp only [hY']; split_ifs
    · exact hind e e' h U u
    · rfl
  have h := block_local hn hβ EB Y' hY'c hzero' hsupp hM hsq' R hRr hRs hdeg hind'
  have hcongr : ∫ U, (∑ e ∈ EB, Y e U) ^ 2 * bare β U ∂prior SUtwo n =
      ∫ U, bare β U * (∑ e, Y' e U) ^ 2 ∂prior SUtwo n :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by beta_reduce; rw [hsum U]; ring)
  rw [hcongr]; exact h

/-! ### Two replicas with a shared exterior -/

/-- **Shared-exterior block inequality.** -/
theorem shared_block (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (EB : Finset (Edge (Site n)))
    (Y : Edge (Site n) → Config SUtwo n → ℝ) (hYc : ∀ e, Continuous (Y e))
    (hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Y e' (Function.update U e u) = Y e' U) →
      ∫ U, bare β U * (Y e U * Y e' U) ∂prior SUtwo n = 0)
    {M : ℝ} (hM : 0 ≤ M) (hsq : ∀ e U, Y e U ^ 2 ≤ M * Lloc e U)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Y e' (Function.update U e u) = Y e' U)
    (Γ : Measure (Config SUtwo n × Config SUtwo n))
    (h1 : Γ.map Prod.fst = wmeas β) (h2 : Γ.map Prod.snd = wmeas β)
    (hext : ∀ᵐ q ∂Γ, ∀ e, e ∉ EB → Y e q.1 = Y e q.2) :
    ∫ q, (∑ e, Y e q.1 - ∑ e, Y e q.2) ^ 2 ∂Γ ≤
      96 * Δ * M * EB.card * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  classical
  have : IsFiniteMeasure Γ := by
    constructor
    have hu : Γ.map Prod.fst Set.univ = (wmeas (n := n) β) Set.univ := by rw [h1]
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at hu
    rw [hu]; exact measure_lt_top _ _
  set f : Config SUtwo n → ℝ := fun U => ∑ e ∈ EB, Y e U with hfdef
  have hfc : Continuous f := continuous_finset_sum _ fun e _ => hYc e
  have hB := block_restrict hn hβ EB Y hYc hzero hM hsq R hRr hRs hdeg hind
  set B := 24 * Δ * M * EB.card * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β)
  have hmarg : ∀ (g : Config SUtwo n × Config SUtwo n → Config SUtwo n),
      Measurable g → Γ.map g = wmeas β → ∫ q, f (g q) ^ 2 ∂Γ ≤ B := by
    intro g hg hmap
    calc ∫ q, f (g q) ^ 2 ∂Γ = ∫ y, f y ^ 2 ∂(Γ.map g) :=
          (integral_map hg.aemeasurable (hfc.pow 2).aestronglyMeasurable).symm
      _ = (∫ U, f U ^ 2 * bare β U ∂prior SUtwo n) / partition SUtwo n β := by
          rw [hmap, integral_wmeas β (f := fun U => f U ^ 2) (hfc.pow 2)]
      _ ≤ B := hB
  have hpt : ∀ᵐ q ∂Γ, (∑ e, Y e q.1 - ∑ e, Y e q.2) ^ 2 ≤ 2 * f q.1 ^ 2 + 2 * f q.2 ^ 2 := by
    filter_upwards [hext] with q hq
    have hsplit : ∀ U : Config SUtwo n, ∑ e, Y e U = f U + ∑ e ∈ Finset.univ.filter (· ∉ EB), Y e U :=
      fun U => by
        rw [hfdef, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ EB)]
        simp [Finset.filter_mem_eq_inter]
    have hout : ∑ e ∈ Finset.univ.filter (· ∉ EB), Y e q.1 =
        ∑ e ∈ Finset.univ.filter (· ∉ EB), Y e q.2 :=
      Finset.sum_congr rfl fun e he => hq e (Finset.mem_filter.mp he).2
    rw [hsplit q.1, hsplit q.2, hout]
    nlinarith [sq_nonneg (f q.1 + f q.2)]
  have hcont2 : Continuous fun q : Config SUtwo n × Config SUtwo n => 2 * f q.1 ^ 2 + 2 * f q.2 ^ 2 :=
    (continuous_const.mul ((hfc.comp continuous_fst).pow 2)).add
      (continuous_const.mul ((hfc.comp continuous_snd).pow 2))
  have hint2 : Integrable (fun q : Config SUtwo n × Config SUtwo n => 2 * f q.1 ^ 2 + 2 * f q.2 ^ 2) Γ :=
    hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => sq_nonneg _) hint2 hpt
  have i1 : Integrable (fun q : Config SUtwo n × Config SUtwo n => 2 * f q.1 ^ 2) Γ :=
    (continuous_const.mul ((hfc.comp continuous_fst).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun q : Config SUtwo n × Config SUtwo n => 2 * f q.2 ^ 2) Γ :=
    (continuous_const.mul ((hfc.comp continuous_snd).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at hmono
  have m1 := hmarg Prod.fst measurable_fst h1
  have m2 := hmarg Prod.snd measurable_snd h2
  calc _ ≤ _ := hmono
    _ ≤ 2 * B + 2 * B := by linarith
    _ = _ := by simp only [B]; ring

end

end Foundations.Substitutions.WilsonTick.Orient
