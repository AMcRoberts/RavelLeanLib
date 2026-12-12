import Foundations.Substitutions.WilsonTick.SharedExt

/-! Good blocks: excluding frustrated exteriors at running coupling.

`SharedExt.shared_block` averages over the exterior of the block. On an exterior forcing flux through the
block (frustration) the local energy stays large and a conditional bound cannot hold; this is the term at
which the comparison loses. It is controlled in probability:

* `block_energy_mean`: `E_β[Σ_{e ∈ E_B} L_e] ≤ 24 |E_B| (96 + 4 log 8π + 6 log β)/β` (actual Wilson
  measure, translation invariance, uniform in the torus size).
* `wmeas_prob`: the normalized Wilson measure is a probability measure.
* `bad_block_prob`: `μ_β{ Σ_{e ∈ E_B} L_e ≥ ε |E_B| } ≤ 24 (96 + 4 log 8π + 6 log β) / (β ε)`, independent of
  the block size and of the torus size.
* `bad_rate_tendsto`: this tends to `0` as `β → ∞` for every fixed `ε > 0`.

On the complementary good event the average local energy per block link (in particular the
boundary-forced minimum) is below `ε`, and `shared_block` controls the curvature pairing.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion Filter
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real ENNReal Topology

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- **Mean local energy of a block** at running coupling. -/
theorem block_energy_mean {β : ℝ} (hβ : 1 ≤ β) (EB : Finset (Edge (Site n))) :
    (∫ U, (∑ e ∈ EB, Lloc e U) * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      24 * EB.card * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hβ0 : 0 < β := by linarith
  have int : ∀ {f : Config SUtwo n → ℝ}, Continuous f → Integrable f (prior SUtwo n) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE0 : 0 ≤ ∫ U, energy U * bare β U ∂prior SUtwo n :=
    integral_nonneg fun U => mul_nonneg (energy_nonneg U) (bare_pos β U).le
  have hloc : ((n : ℕ) : ℝ) ^ 4 * ∫ U, (∑ e ∈ EB, Lloc e U) * bare β U ∂prior SUtwo n ≤
      24 * EB.card * ∫ U, energy U * bare β U ∂prior SUtwo n := by
    have hsw : ∀ U, (∑ e ∈ EB, Lloc e U) * bare β U = ∑ e ∈ EB, ∑ p ∈ through e,
        SUtwo.price (faceValue U p) * bare β U := fun U => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by unfold Lloc; rw [Finset.sum_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall hsw),
      integral_finset_sum (f := fun e U => ∑ p ∈ through e, SUtwo.price (faceValue U p) * bare β U) _
        fun e _ => int (continuous_finset_sum _ fun p _ => (face_cont p).mul (bare_cont β))]
    rw [Finset.mul_sum]
    calc ∑ e ∈ EB, ((n : ℕ) : ℝ) ^ 4 * ∫ U, ∑ p ∈ through e, SUtwo.price (faceValue U p) * bare β U
          ∂prior SUtwo n
        ≤ ∑ e ∈ EB, 24 * ∫ U, energy U * bare β U ∂prior SUtwo n := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [integral_finset_sum (f := fun p U => SUtwo.price (faceValue U p) * bare β U) _
            fun p _ => int ((face_cont p).mul (bare_cont β)), Finset.mul_sum]
          calc ∑ p ∈ through e, ((n : ℕ) : ℝ) ^ 4 * ∫ U, SUtwo.price (faceValue U p) * bare β U ∂prior SUtwo n
              ≤ ∑ p ∈ through e, ∫ U, energy U * bare β U ∂prior SUtwo n :=
                Finset.sum_le_sum fun p _ => price_mean_le β p
            _ = (through e).card * ∫ U, energy U * bare β U ∂prior SUtwo n := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 24 * ∫ U, energy U * bare β U ∂prior SUtwo n :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast card_through_le e) hE0
      _ = 24 * EB.card * ∫ U, energy U * bare β U ∂prior SUtwo n := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hE := wilson_energy_mean (n := n) hβ
  rw [card_face_n, card_edge_n] at hE
  push_cast at hE
  rw [div_le_iff₀ hZ] at hE
  have hn4 : (0 : ℝ) < ((n : ℕ) : ℝ) ^ 4 := by have : 0 < (n : ℕ) := n.pos; positivity
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hsimp : (16 * (6 * ((n : ℕ) : ℝ) ^ 4) + 4 * ((n : ℕ) : ℝ) ^ 4 *
      (Real.log (8 * π) + 3 / 2 * Real.log β)) / β =
      ((n : ℕ) : ℝ) ^ 4 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
    field_simp; ring
  rw [hsimp] at hE
  rw [div_le_iff₀ hZ]
  have hkey : ((n : ℕ) : ℝ) ^ 4 * ∫ U, (∑ e ∈ EB, Lloc e U) * bare β U ∂prior SUtwo n ≤
      ((n : ℕ) : ℝ) ^ 4 * (24 * EB.card * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) *
        partition SUtwo n β) := by
    calc _ ≤ _ := hloc
      _ ≤ 24 * EB.card * (((n : ℕ) : ℝ) ^ 4 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) *
            partition SUtwo n β) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left hkey hn4

/-- The normalized Wilson measure is a probability measure. -/
theorem wmeas_prob (β : ℝ) : IsProbabilityMeasure (wmeas (n := n) β) := by
  constructor
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have h := integral_wmeas (n := n) β (f := fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul] at h
  have h1 : ∫ U, bare β U ∂prior SUtwo n = partition SUtwo n β := rfl
  rw [h1, div_self hZ.ne', integral_const, smul_eq_mul, mul_one] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (wmeas β) Set.univ)]
  rw [show (wmeas (n := n) β Set.univ).toReal = (wmeas (n := n) β).real Set.univ from rfl, h,
    ENNReal.ofReal_one]

/-- **Frustrated blocks are rare at running coupling**: for `ε > 0` and a nonempty block,
`μ_β{Σ_{e ∈ E_B} L_e ≥ ε |E_B|} ≤ 24 (96 + 4 log 8π + 6 log β) / (β ε)`. -/
theorem bad_block_prob {β : ℝ} (hβ : 1 ≤ β) (EB : Finset (Edge (Site n))) (hEB : EB.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    (wmeas (n := n) β {U | ε * EB.card ≤ ∑ e ∈ EB, Lloc e U}).toReal ≤
      24 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) / ε := by
  haveI := wmeas_prob (n := n) β
  have hc : Continuous fun U : Config SUtwo n => ∑ e ∈ EB, Lloc e U :=
    continuous_finset_sum _ fun e _ => Lloc_cont e
  have h0 : 0 ≤ᵐ[wmeas β] fun U : Config SUtwo n => ∑ e ∈ EB, Lloc e U :=
    Filter.Eventually.of_forall fun U => Finset.sum_nonneg fun e _ =>
      Finset.sum_nonneg fun p _ => (Gauge.price_range SUtwo _).1
  have hint : Integrable (fun U : Config SUtwo n => ∑ e ∈ EB, Lloc e U) (wmeas β) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmk := mul_meas_ge_le_integral_of_nonneg h0 hint (ε * EB.card)
  rw [integral_wmeas β hc] at hmk
  have hm := block_energy_mean (n := n) hβ EB
  have hcard : (0 : ℝ) < EB.card := by exact_mod_cast hEB.card_pos
  have hpos : 0 < ε * EB.card := mul_pos hε hcard
  rw [le_div_iff₀ hε]
  have : (ε * EB.card) * (wmeas (n := n) β {U | ε * EB.card ≤ ∑ e ∈ EB, Lloc e U}).toReal ≤
      EB.card * (24 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β)) := by
    calc _ ≤ _ := hmk
      _ ≤ _ := hm
      _ = _ := by ring
  nlinarith [this]

theorem bad_rate_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun β : ℝ => 24 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) / ε) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => (96 + 4 * Real.log (8 * π)) / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h3 := ((h1.add (h2.const_mul 6)).const_mul 24).div_const ε
  simp only [mul_zero, add_zero, zero_div] at h3
  refine h3.congr fun β => ?_
  ring

end

end Foundations.Substitutions.WilsonTick.Orient
