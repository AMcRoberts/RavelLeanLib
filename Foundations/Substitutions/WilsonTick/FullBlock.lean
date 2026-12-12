import Foundations.Substitutions.WilsonTick.GoodBlock

/-! The shared-exterior block inequality for the full signed curvature, variation and covariance separate.

For two replicas `(U, U')` coupled by `Γ` with actual normalized Wilson marginals and sharing the exterior of
a block's link set `E_B`, the signed block curvature is
`X(U) = Σ_e Y_e(U) + Σ_{e ∈ E_B} C_e(U)`:

* `Y_e` the variation part: star pairings with the exterior-conditional common-staple cancellation
  (tail coefficients: `decor_gen`; head/transported coefficients: `decor_head`), `Y_e² ≤ M L_e`,
  dependency degree `Δ`, agreeing off `E_B`;
* `C_e` the conditional-covariance residual (non-covariant part of the coefficients), only assumed to obey
  the pointwise bound `|C_e| ≤ 2 L L_e` (`CovSplit.cov_pt`).

* `l1_le_l2`: `(∫ |Z|)² ≤ ∫ Z²` under a probability measure.
* `full_block`: with `R(β) = (96 + 4 log 8π + 6 log β)/β`,
  `∫ |X(U) - X(U')| dΓ ≤ √(96 Δ M |E_B| R(β)) + 96 L |E_B| R(β)` for `β ≥ 1`,
  independent of the torus size; per block link both terms tend to `0` as `β → ∞`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real ENNReal

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- Jensen under a probability measure. -/
lemma l1_le_l2 {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {Z : Ω → ℝ} (hZ : Integrable Z ν) (hZ2 : Integrable (fun x => Z x ^ 2) ν) :
    (∫ x, |Z x| ∂ν) ^ 2 ≤ ∫ x, Z x ^ 2 ∂ν := by
  set m := ∫ x, |Z x| ∂ν
  have h0 : 0 ≤ ∫ x, (|Z x| - m) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have e : ∀ x, (|Z x| - m) ^ 2 = Z x ^ 2 - 2 * m * |Z x| + m ^ 2 := fun x => by
    rw [sub_sq, sq_abs]; ring
  simp_rw [e] at h0
  have i1 : Integrable (fun x => Z x ^ 2 - 2 * m * |Z x|) ν := hZ2.sub (hZ.abs.const_mul _)
  rw [integral_add i1 (integrable_const _), integral_sub hZ2 (hZ.abs.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h0
  nlinarith

/-- **Full signed block inequality with a shared exterior.** -/
theorem full_block (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (EB : Finset (Edge (Site n)))
    (Y : Edge (Site n) → Config SUtwo n → ℝ) (hYc : ∀ e, Continuous (Y e))
    (hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Y e' (Function.update U e u) = Y e' U) →
      ∫ U, bare β U * (Y e U * Y e' U) ∂prior SUtwo n = 0)
    {M : ℝ} (hM : 0 ≤ M) (hsq : ∀ e U, Y e U ^ 2 ≤ M * Lloc e U)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u, Y e' (Function.update U e u) = Y e' U)
    (C : Edge (Site n) → Config SUtwo n → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hC : ∀ e U, |C e U| ≤ 2 * L * Lloc e U)
    (Γ : Measure (Config SUtwo n × Config SUtwo n))
    (h1 : Γ.map Prod.fst = wmeas β) (h2 : Γ.map Prod.snd = wmeas β)
    (hext : ∀ᵐ q ∂Γ, ∀ e, e ∉ EB → Y e q.1 = Y e q.2) :
    ∫ q, |(∑ e, Y e q.1 + ∑ e ∈ EB, C e q.1) - (∑ e, Y e q.2 + ∑ e ∈ EB, C e q.2)| ∂Γ ≤
      √(96 * Δ * M * EB.card * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β)) +
        96 * L * EB.card * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  set Rb := (96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β
  -- Γ is a probability measure
  have hprob : IsProbabilityMeasure Γ := by
    haveI := wmeas_prob (n := n) β
    constructor
    have hu : Γ.map Prod.fst Set.univ = (wmeas (n := n) β) Set.univ := by rw [h1]
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at hu
    rw [hu, measure_univ]
  have int : ∀ {f : Config SUtwo n × Config SUtwo n → ℝ}, Continuous f → Integrable f Γ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set D : Config SUtwo n × Config SUtwo n → ℝ := fun q => ∑ e, Y e q.1 - ∑ e, Y e q.2 with hDdef
  have hDc : Continuous D :=
    (continuous_finset_sum _ fun e _ => (hYc e).comp continuous_fst).sub
      (continuous_finset_sum _ fun e _ => (hYc e).comp continuous_snd)
  set Lb : Config SUtwo n → ℝ := fun U => ∑ e ∈ EB, Lloc e U with hLbdef
  have hLbc : Continuous Lb := continuous_finset_sum _ fun e _ => Lloc_cont e
  -- pointwise majorant
  have hpt : ∀ q : Config SUtwo n × Config SUtwo n,
      |(∑ e, Y e q.1 + ∑ e ∈ EB, C e q.1) - (∑ e, Y e q.2 + ∑ e ∈ EB, C e q.2)| ≤
        |D q| + 2 * L * Lb q.1 + 2 * L * Lb q.2 := fun q => by
    have hc : ∀ U, |∑ e ∈ EB, C e U| ≤ 2 * L * Lb U := fun U => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hLbdef, Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => hC e U
    have := abs_add_le (D q) ((∑ e ∈ EB, C e q.1) - ∑ e ∈ EB, C e q.2)
    have h3 := abs_sub (∑ e ∈ EB, C e q.1) (∑ e ∈ EB, C e q.2)
    calc _ = |D q + ((∑ e ∈ EB, C e q.1) - ∑ e ∈ EB, C e q.2)| := by
            congr 1; simp only [hDdef]; ring
      _ ≤ _ := this
      _ ≤ |D q| + (|∑ e ∈ EB, C e q.1| + |∑ e ∈ EB, C e q.2|) := by gcongr
      _ ≤ _ := by linarith [hc q.1, hc q.2]
  have hmaj : Continuous fun q : Config SUtwo n × Config SUtwo n =>
      |D q| + 2 * L * Lb q.1 + 2 * L * Lb q.2 :=
    ((hDc.abs.add (continuous_const.mul (hLbc.comp continuous_fst))).add
      (continuous_const.mul (hLbc.comp continuous_snd)))
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => abs_nonneg _)
    (int hmaj) (Filter.Eventually.of_forall hpt)
  have iD := int hDc.abs
  have i1 := int (continuous_const.mul (hLbc.comp continuous_fst) :
    Continuous fun q : Config SUtwo n × Config SUtwo n => 2 * L * Lb q.1)
  have i2 := int (continuous_const.mul (hLbc.comp continuous_snd) :
    Continuous fun q : Config SUtwo n × Config SUtwo n => 2 * L * Lb q.2)
  rw [integral_add (f := fun q => |D q| + 2 * L * Lb q.1) (g := fun q => 2 * L * Lb q.2) (iD.add i1) i2,
    integral_add (f := fun q => |D q|) (g := fun q => 2 * L * Lb q.1) iD i1, integral_const_mul,
    integral_const_mul] at hmono
  -- variation part: Jensen and the shared-exterior second moment
  have hD2 := shared_block hn hβ EB Y hYc hzero hM hsq R hRr hRs hdeg hind Γ h1 h2 hext
  have hJ := l1_le_l2 Γ (int hDc) (int (hDc.pow 2))
  have hDb : ∫ q, |D q| ∂Γ ≤ √(96 * Δ * M * EB.card * Rb) :=
    Real.le_sqrt_of_sq_le (hJ.trans hD2)
  -- covariance part: marginals and the block energy mean
  have hmarg : ∀ (g : Config SUtwo n × Config SUtwo n → Config SUtwo n),
      Measurable g → Γ.map g = wmeas β → ∫ q, Lb (g q) ∂Γ ≤ 24 * EB.card * Rb := by
    intro g hg hmap
    calc ∫ q, Lb (g q) ∂Γ = ∫ y, Lb y ∂(Γ.map g) :=
          (integral_map hg.aemeasurable hLbc.aestronglyMeasurable).symm
      _ = (∫ U, Lb U * bare β U ∂prior SUtwo n) / partition SUtwo n β := by
          rw [hmap, integral_wmeas β hLbc]
      _ ≤ _ := block_energy_mean hβ EB
  have m1 := hmarg Prod.fst measurable_fst h1
  have m2 := hmarg Prod.snd measurable_snd h2
  have hL2 : 0 ≤ 2 * L := by positivity
  calc _ ≤ _ := hmono
    _ ≤ √(96 * Δ * M * EB.card * Rb) + 2 * L * (24 * EB.card * Rb) + 2 * L * (24 * EB.card * Rb) := by
        gcongr
    _ = _ := by ring

end

end Foundations.Substitutions.WilsonTick.Orient
