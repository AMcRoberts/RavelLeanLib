import Foundations.Substitutions.WilsonTick.DecorGen

/-! The replica star pairing: gauge invariant, local, and decorrelated at running coupling.

`DecorGen` shows that covariant coefficients obtained by transport over range `r` cost a dependency
degree `Δ ∼ r⁴`, which loses at fixed physical scale. The comparison is changed at that term: the star
field of one replica is paired with the star field of the other,
`X_rep(U, V) = Σ_e ⟨S_e(V), S_e(U)⟩`, `S_e(U) = Im(U_e s_e(U))`.

* `S_gauge`: `S_e(gauge t U) = T(e⁻) S_e(U) T(e⁻)*`.
* `Xrep_gauge`: `X_rep` is invariant under a simultaneous gauge transformation of both replicas
  (gauge-invariant sector; no transport, no gauge fixing, no phase selection needed).
* `Xrep_eq`: `X_rep(·, V)` is a star pairing whose coefficients do not depend on `U`, so it falls under
  `Decor.second_moment` with `Δ = 96`, and `|S_e(V)|² ≤ 576`.
* `replica_L2`: for every replica `V`, `∫_U bare · X_rep(U,V)² ≤ 18432 · 576 · ∫ energy · bare`.
* `card_face_n`, `card_edge_n`: `N_p = 6 n⁴`, `N_l = 4 n⁴`.
* `replica_per_link`: for `β ≥ 1`, `E_β[X_rep(·,V)²] / N_l ≤ 18432 · 576 · (24 + log 8π + (3/2) log β) / β`,
  for every torus size `n` and every `V`;
* `rate_tendsto`: the right side tends to `0` as `β → ∞`. The bound is uniform in the volume, so the
  mesh limit (`β → ∞` along the running coupling) can be taken after, or before, the volume limit.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion Filter
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real Topology

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The star field as an imaginary quaternion. -/
def Svec (U : Config SUtwo n) (e : Edge (Site n)) : ℍ[ℝ] := imQ ((lift (U e) : ℍ[ℝ]) * sq U e)

theorem S_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n)) :
    Svec (YM.Lattice.gauge t U) e = tq t e.1 * Svec U e * star (tq t e.1) := by
  unfold Svec
  rw [lift_gauge, sq_gauge]
  have hc : tq t (e.1 + step e.2) * star (tq t (e.1 + step e.2)) = 1 := mul_star_unit (tq_norm t _)
  have h' : tq t e.1 * (lift (U e) : ℍ[ℝ]) * star (tq t (e.1 + step e.2)) *
      (tq t (e.1 + step e.2) * sq U e * star (tq t e.1)) =
      star (star (tq t e.1)) * ((lift (U e) : ℍ[ℝ]) * sq U e) * star (tq t e.1) := by
    rw [star_star, show tq t e.1 * (lift (U e) : ℍ[ℝ]) * star (tq t (e.1 + step e.2)) *
      (tq t (e.1 + step e.2) * sq U e * star (tq t e.1)) =
      tq t e.1 * (lift (U e) : ℍ[ℝ]) * (star (tq t (e.1 + step e.2)) * tq t (e.1 + step e.2)) *
        sq U e * star (tq t e.1) by noncomm_ring, star_mul_unit (tq_norm t _), mul_one]
    noncomm_ring
  rw [h', imQ_conj (by rw [_root_.norm_star, tq_norm]), star_star]

/-- The replica star pairing. -/
def Xrep (U V : Config SUtwo n) : ℝ := ∑ e, inner ℝ (Svec V e) (Svec U e)

/-- **Gauge invariance** under a simultaneous gauge transformation of both replicas. -/
theorem Xrep_gauge (t : Site n → SUtwo.El) (U V : Config SUtwo n) :
    Xrep (YM.Lattice.gauge t U) (YM.Lattice.gauge t V) = Xrep U V := by
  unfold Xrep
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [S_gauge, S_gauge]
  have h := inner_conj (g := star (tq t e.1)) (by rw [_root_.norm_star, tq_norm]) (Svec V e) (Svec U e)
  rwa [star_star] at h

/-- The coefficients of the replica pairing. -/
def BV (V : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3) : ℝ := imL a ((lift (V e) : ℍ[ℝ]) * sq V e)

lemma inner_imQ (z w : ℍ[ℝ]) : inner ℝ (imQ z) (imQ w) = ∑ a : Fin 3, imL a z * imL a w := by
  rw [inner_def, Fin.sum_univ_three]
  simp [imQ, imL, Quaternion.re_mul]
  ring

theorem Xrep_eq (U V : Config SUtwo n) : Xrep U V = ∑ e, Spair (BV V) e U := by
  unfold Xrep Spair Svec BV
  exact Finset.sum_congr rfl fun e _ => inner_imQ _ _

lemma BV_sq (V : Config SUtwo n) (e : Edge (Site n)) : ∑ a, BV V e a ^ 2 ≤ 576 := by
  unfold BV
  refine (im_sum_le _).trans ?_
  rw [norm_mul, lift_norm, one_mul]
  have h := (sq_norm_le V e).trans (by exact_mod_cast card_through_le e : ((through e).card : ℝ) ≤ 24)
  nlinarith [norm_nonneg (sq V e)]

/-- **Replica second moment**: for every `V`, `∫_U bare · X_rep(U,V)² ≤ 18432 · 576 ∫ energy · bare`. -/
theorem replica_L2 (hn : 2 ≤ (n : ℕ)) (β : ℝ) (V : Config SUtwo n) :
    ∫ U, bare β U * Xrep U V ^ 2 ∂prior SUtwo n ≤
      18432 * 576 * ∫ U, energy U * bare β U ∂prior SUtwo n := by
  simp_rw [Xrep_eq]
  exact second_moment hn β (BV V) (BV_sq V)

/-! ### Volume normalization and the mesh limit -/

lemma card_site : Fintype.card (Site n) = (n : ℕ) ^ 4 := by
  simp [Site, Four, Axis, Fintype.card_fun, ZMod.card]

theorem card_face_n : Fintype.card (Face (Per n)) = 6 * (n : ℕ) ^ 4 := by
  rw [card_face, card_site]

theorem card_edge_n : Fintype.card (Edge (Site n)) = 4 * (n : ℕ) ^ 4 := by
  rw [card_edge, card_site]

/-- **Per-link replica bound at running coupling**, uniform in the torus size and in `V`. -/
theorem replica_per_link (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (V : Config SUtwo n) :
    (∫ U, bare β U * Xrep U V ^ 2 ∂prior SUtwo n) / partition SUtwo n β /
        (Fintype.card (Edge (Site n)) : ℝ) ≤
      18432 * 576 * ((24 + Real.log (8 * π) + 3 / 2 * Real.log β) / β) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hβ0 : 0 < β := by linarith
  have hN : (0 : ℝ) < Fintype.card (Edge (Site n)) := by
    rw [card_edge_n]; have : 0 < (n : ℕ) := n.pos; positivity
  have h1 := replica_L2 hn β V
  have hE := wilson_energy_mean (n := n) hβ
  have hcounts : (Fintype.card (Face (Per n)) : ℝ) = 3 / 2 * Fintype.card (Edge (Site n)) := by
    rw [card_face_n, card_edge_n]; push_cast; ring
  rw [hcounts] at hE
  rw [div_le_iff₀ hN, div_le_iff₀ hZ]
  rw [div_le_iff₀ hZ] at hE
  have hlog : 0 ≤ Real.log β := Real.log_nonneg hβ
  calc ∫ U, bare β U * Xrep U V ^ 2 ∂prior SUtwo n
      ≤ 18432 * 576 * ∫ U, energy U * bare β U ∂prior SUtwo n := h1
    _ ≤ 18432 * 576 * ((16 * (3 / 2 * (Fintype.card (Edge (Site n)) : ℝ)) +
          (Fintype.card (Edge (Site n)) : ℝ) * (Real.log (8 * π) + 3 / 2 * Real.log β)) / β *
          partition SUtwo n β) := mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = _ := by field_simp; ring

/-- **Mesh limit**: the per-link bound tends to `0` as `β → ∞`. -/
theorem rate_tendsto :
    Tendsto (fun β : ℝ => 18432 * 576 * ((24 + Real.log (8 * π) + 3 / 2 * Real.log β) / β))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => (24 + Real.log (8 * π)) / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h3 : Tendsto (fun β : ℝ => (24 + Real.log (8 * π)) / β + 3 / 2 * (Real.log β / β))
      atTop (𝓝 (0 + 3 / 2 * 0)) := h1.add (h2.const_mul _)
  simp only [mul_zero, add_zero] at h3
  have h4 := h3.const_mul (18432 * 576)
  rw [mul_zero] at h4
  refine h4.congr fun β => ?_
  ring

end

end Foundations.Substitutions.WilsonTick.Orient
