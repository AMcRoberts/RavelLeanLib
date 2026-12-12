import Foundations.Substitutions.WilsonTick.GaugeRand

/-! The replica plaquette pairing: the gauge-invariant form of the frame-fixed decorrelation.

`GaugeRand.corner_mean` bounds `Σ_p ⟨H_p, F_p⟩` for coefficients fixed in a frame (a selected phase); for
coefficients covariant at the base corner the gauge randomization is lost. The comparison is changed at
that term: the covariant coefficients are taken from an independent replica `V`,
`X_F(U, V) = Σ_p ⟨F_p(V), F_p(U)⟩`.

* `XF_gauge`: `X_F` is invariant under a simultaneous gauge transformation (gauge-invariant sector).
* `XF_cond`: for every fixed `V` (the selected-phase bridge: `V` fixes the frame of the coefficients),
  `E_β[X_F(·, V)²] ≤ 24 energy(V) R(β)`, `R(β) = (96 + 4 log 8π + 6 log β)/β`.
* `XF_double`: averaging `V` over the actual Wilson measure,
  `E_V E_U[X_F²] ≤ 24 n⁴ R(β)²`; per plaquette `≤ 4 R(β)²`, uniform in the torus size.
* `XF_rate_tendsto`: `4 R(β)² → 0` as `β → ∞`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion Filter
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real Topology

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The replica plaquette pairing. -/
def XF (U V : Config SUtwo n) : ℝ := ∑ p, inner ℝ (Fp V p) (Fp U p)

/-- **Gauge invariance** under a simultaneous gauge transformation of both replicas. -/
theorem XF_gauge (t : Site n → SUtwo.El) (U V : Config SUtwo n) :
    XF (YM.Lattice.gauge t U) (YM.Lattice.gauge t V) = XF U V := by
  unfold XF
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fp_gauge, Fp_gauge]
  have h := inner_conj (g := star (tq t p.1)) (by rw [_root_.norm_star, tq_norm]) (Fp V p) (Fp U p)
  rwa [star_star] at h

lemma Fp_total (V : Config SUtwo n) : ∑ p, ‖Fp V p‖ ^ 2 ≤ 2 * energy V := by
  unfold energy; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => Fp_sq V p

/-- **Conditional bound** for a fixed second replica. -/
theorem XF_cond {β : ℝ} (hβ : 1 ≤ β) (V : Config SUtwo n) :
    (∫ U, XF U V ^ 2 * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      24 * energy V * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
  have h := corner_mean (n := n) hβ (fun p => Fp V p)
  have hR : 0 ≤ (96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β := by
    have : 0 ≤ Real.log β := Real.log_nonneg hβ
    have : 0 ≤ Real.log (8 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    have : 0 < β := by linarith
    positivity
  calc _ = (∫ U, (∑ p, inner ℝ (Fp V p) (Fp U p)) ^ 2 * bare β U ∂prior SUtwo n) /
        partition SUtwo n β := rfl
    _ ≤ _ := h
    _ ≤ 12 * (2 * energy V) * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) := by
        gcongr; exact Fp_total V
    _ = _ := by ring

/-- **Double replica bound** over the actual Wilson measure. -/
theorem XF_double {β : ℝ} (hβ : 1 ≤ β) :
    (∫ V, (∫ U, XF U V ^ 2 * bare β U ∂prior SUtwo n) / partition SUtwo n β * bare β V ∂prior SUtwo n) /
        partition SUtwo n β ≤
      24 * ((n : ℕ) : ℝ) ^ 4 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) ^ 2 := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hβ0 : 0 < β := by linarith
  set Rb := (96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β
  have hint : Integrable (fun V : Config SUtwo n => 24 * Rb * (energy V * bare β V)) (prior SUtwo n) :=
    (continuous_const.mul (energy_cont.mul (bare_cont β))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun V => mul_nonneg (div_nonneg (integral_nonneg fun U =>
      mul_nonneg (sq_nonneg _) (bare_pos β U).le) hZ.le) (bare_pos β V).le) hint
    (Filter.Eventually.of_forall fun V => by
      have := mul_le_mul_of_nonneg_right (XF_cond hβ V) (bare_pos β V).le
      calc _ ≤ _ := this
        _ = 24 * Rb * (energy V * bare β V) := by ring)
  rw [integral_const_mul] at hmono
  have hE := wilson_energy_mean (n := n) hβ
  rw [card_face_n, card_edge_n] at hE
  push_cast at hE
  have hsimp : (16 * (6 * ((n : ℕ) : ℝ) ^ 4) + 4 * ((n : ℕ) : ℝ) ^ 4 *
      (Real.log (8 * π) + 3 / 2 * Real.log β)) / β = ((n : ℕ) : ℝ) ^ 4 * Rb := by
    simp only [Rb]; field_simp; ring
  rw [hsimp, div_le_iff₀ hZ] at hE
  have hR0 : 0 ≤ Rb := by
    have : 0 ≤ Real.log β := Real.log_nonneg hβ
    have : 0 ≤ Real.log (8 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    positivity
  rw [div_le_iff₀ hZ]
  calc _ ≤ 24 * Rb * ∫ V, energy V * bare β V ∂prior SUtwo n := hmono
    _ ≤ 24 * Rb * (((n : ℕ) : ℝ) ^ 4 * Rb * partition SUtwo n β) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

/-- Per plaquette (`N_p = 6 n⁴`): `≤ 4 R(β)²`. -/
theorem XF_per_plaquette {β : ℝ} (hβ : 1 ≤ β) :
    (∫ V, (∫ U, XF U V ^ 2 * bare β U ∂prior SUtwo n) / partition SUtwo n β * bare β V ∂prior SUtwo n) /
        partition SUtwo n β / (Fintype.card (Face (Per n)) : ℝ) ≤
      4 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card (Face (Per n)) := by
    rw [card_face_n]; have : 0 < (n : ℕ) := n.pos; positivity
  rw [div_le_iff₀ hN, card_face_n]
  push_cast
  calc _ ≤ _ := XF_double (n := n) hβ
    _ = _ := by ring

theorem XF_rate_tendsto :
    Tendsto (fun β : ℝ => 4 * ((96 + 4 * Real.log (8 * π) + 6 * Real.log β) / β) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => (96 + 4 * Real.log (8 * π)) / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h3 := h1.add (h2.const_mul 6)
  simp only [mul_zero, add_zero] at h3
  have h4 := (h3.pow 2).const_mul 4
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h4
  refine h4.congr fun β => ?_
  ring

end

end Foundations.Substitutions.WilsonTick.Orient
