import Foundations.Substitutions.WilsonTick.HeadPair

/-! Covariant curvature pairings with tail- and head-based coefficients through the Wilson pairing.

A covariant coefficient field on links is the sum of a tail-based part (transforming at `e⁻`, not
depending on `U_e`) and a head-based part transported by `U_e` (`HeadPair`). The signed curvature pairing
`X_cov(U) = Σ_e (⟨B^t_e, Im(U_e s_e)⟩ + ⟨b^h_e, Im(s_e U_e)⟩)` is treated as a whole:

* `Hvec_gauge`, `Xcov_gauge`: `X_cov` is gauge invariant when `B^t` transforms at the tail and `b^h` at the
  head (gauge-invariant sector; no gauge fixing and no phase selection).
* `mixed_L2`: with dependency degree `Δ` and `|B^t|² ≤ B_t`, `|b^h|² ≤ B_h`,
  `∫ bare · X_cov² ≤ 384 Δ (B_t + B_h) ∫ energy · bare`: both parts use the exterior-conditional common-staple
  cancellation (tail: `Decor`, head: `HeadPair`), no bias term.
* `mixed_per_link`: for `β ≥ 1`, `E_β[X_cov²] / N_l ≤ 384 Δ (B_t + B_h) (24 + log 8π + (3/2) log β) / β`,
  uniformly in the torus size `n`; by `RepPair.rate_tendsto` this tends to `0` as `β → ∞`, so the mesh
  limit can be taken after the volume limit.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The head-based star field `Im(s_e U_e)`. -/
def Hvec (U : Config SUtwo n) (e : Edge (Site n)) : ℍ[ℝ] := imQ (sq U e * (lift (U e) : ℍ[ℝ]))

theorem Hvec_gauge (t : Site n → SUtwo.El) (U : Config SUtwo n) (e : Edge (Site n)) :
    Hvec (YM.Lattice.gauge t U) e =
      tq t (e.1 + step e.2) * Hvec U e * star (tq t (e.1 + step e.2)) := by
  unfold Hvec
  rw [lift_gauge, sq_gauge]
  have h' : tq t (e.1 + step e.2) * sq U e * star (tq t e.1) *
      (tq t e.1 * (lift (U e) : ℍ[ℝ]) * star (tq t (e.1 + step e.2))) =
      star (star (tq t (e.1 + step e.2))) * (sq U e * (lift (U e) : ℍ[ℝ])) *
        star (tq t (e.1 + step e.2)) := by
    rw [star_star, show tq t (e.1 + step e.2) * sq U e * star (tq t e.1) *
      (tq t e.1 * (lift (U e) : ℍ[ℝ]) * star (tq t (e.1 + step e.2))) =
      tq t (e.1 + step e.2) * sq U e * (star (tq t e.1) * tq t e.1) * (lift (U e) : ℍ[ℝ]) *
        star (tq t (e.1 + step e.2)) by noncomm_ring, star_mul_unit (tq_norm t _), mul_one]
    noncomm_ring
  rw [h', imQ_conj (by rw [_root_.norm_star, tq_norm]), star_star]

/-- The covariant curvature pairing with tail and head coefficients. -/
def Xcov (Bt bh : Edge (Site n) → Config SUtwo n → ℍ[ℝ]) (U : Config SUtwo n) : ℝ :=
  ∑ e, (inner ℝ (Bt e U) (Svec U e) + inner ℝ (bh e U) (Hvec U e))

/-- **Gauge invariance** of the covariant pairing. -/
theorem Xcov_gauge (Bt bh : Edge (Site n) → Config SUtwo n → ℍ[ℝ]) (t : Site n → SUtwo.El)
    (hBt : ∀ e U, Bt e (YM.Lattice.gauge t U) = tq t e.1 * Bt e U * star (tq t e.1))
    (hbh : ∀ e U, bh e (YM.Lattice.gauge t U) =
      tq t (e.1 + step e.2) * bh e U * star (tq t (e.1 + step e.2))) (U : Config SUtwo n) :
    Xcov Bt bh (YM.Lattice.gauge t U) = Xcov Bt bh U := by
  unfold Xcov
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hBt, hbh, S_gauge, Hvec_gauge]
  have h1 := inner_conj (g := star (tq t e.1)) (by rw [_root_.norm_star, tq_norm]) (Bt e U) (Svec U e)
  have h2 := inner_conj (g := star (tq t (e.1 + step e.2))) (by rw [_root_.norm_star, tq_norm])
    (bh e U) (Hvec U e)
  rw [star_star] at h1 h2
  rw [h1, h2]

/-! ### Second moment -/

lemma inner_imQ_right (B z : ℍ[ℝ]) : inner ℝ B (imQ z) = ∑ a : Fin 3, imL a B * imL a z := by
  rw [inner_def, Fin.sum_univ_three]
  simp [imQ, imL, Quaternion.re_mul]
  ring

lemma tail_eq (Bt : Edge (Site n) → Config SUtwo n → ℍ[ℝ]) (e : Edge (Site n)) (U : Config SUtwo n) :
    inner ℝ (Bt e U) (Svec U e) = SpairG (fun e U a => imL a (Bt e U)) e U := by
  unfold Svec SpairG; exact inner_imQ_right _ _

lemma tail_cont (Bt : Edge (Site n) → Config SUtwo n → ℍ[ℝ]) (hc : ∀ e, Continuous (Bt e)) :
    ∀ e a, Continuous fun U => imL a (Bt e U) := fun e a =>
  (imL a).continuous_of_finiteDimensional.comp (hc e)

lemma imL_sq_le (B : ℍ[ℝ]) : ∑ a : Fin 3, imL a B ^ 2 ≤ ‖B‖ ^ 2 := im_sum_le B

lemma head_sq (hn : 2 ≤ (n : ℕ)) (bh : Edge (Site n) → Config SUtwo n → ℍ[ℝ]) {Bh : ℝ} (hBh0 : 0 ≤ Bh)
    (hB : ∀ e U, ‖bh e U‖ ^ 2 ≤ Bh) (e : Edge (Site n)) (U : Config SUtwo n) :
    inner ℝ (bh e U) (Hvec U e) ^ 2 ≤ 48 * Bh * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
  have h1' := abs_real_inner_le_norm (bh e U) (Hvec U e)
  have h2 := imQ_head_sq hn U e
  have hsq1 : inner ℝ (bh e U) (Hvec U e) ^ 2 ≤ ‖bh e U‖ ^ 2 * ‖Hvec U e‖ ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq.mpr (h1'.trans_eq (abs_of_nonneg (by positivity)).symm)
  calc _ ≤ _ := hsq1
    _ ≤ Bh * (48 * ∑ p ∈ through e, SUtwo.price (faceValue U p)) := mul_le_mul (hB e U) h2 (sq_nonneg _) hBh0
    _ = _ := by ring

/-- **Second moment of the covariant pairing**, tail and head parts together. -/
theorem mixed_L2 (hn : 2 ≤ (n : ℕ)) (β : ℝ) (Bt bh : Edge (Site n) → Config SUtwo n → ℍ[ℝ])
    (hBtc : ∀ e, Continuous (Bt e)) (hbhc : ∀ e, Continuous (bh e))
    (hBti : ∀ e U u, Bt e (Function.update U e u) = Bt e U)
    (hbhi : ∀ e U u, bh e (Function.update U e u) = bh e U)
    {B1 B2 : ℝ} (hB10 : 0 ≤ B1) (hB20 : 0 ≤ B2)
    (hB1 : ∀ e U, ‖Bt e U‖ ^ 2 ≤ B1) (hB2 : ∀ e U, ‖bh e U‖ ^ 2 ≤ B2)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u,
      inner ℝ (Bt e' (Function.update U e u)) (Svec (Function.update U e u) e') +
        inner ℝ (bh e' (Function.update U e u)) (Hvec (Function.update U e u) e') =
      inner ℝ (Bt e' U) (Svec U e') + inner ℝ (bh e' U) (Hvec U e')) :
    ∫ U, bare β U * Xcov Bt bh U ^ 2 ∂prior SUtwo n ≤
      384 * Δ * (B1 + B2) * ∫ U, energy U * bare β U ∂prior SUtwo n := by
  set Y : Edge (Site n) → Config SUtwo n → ℝ :=
    fun e U => inner ℝ (Bt e U) (Svec U e) + inner ℝ (bh e U) (Hvec U e) with hYdef
  have hYt : ∀ e, Continuous fun U => inner ℝ (Bt e U) (Svec U e) := fun e => by
    have : (fun U => inner ℝ (Bt e U) (Svec U e)) = SpairG (fun e U a => imL a (Bt e U)) e :=
      funext fun U => tail_eq Bt e U
    rw [this]; exact SpairG_cont _ (tail_cont Bt hBtc) e
  have hYh : ∀ e, Continuous fun U => inner ℝ (bh e U) (Hvec U e) := fun e => Yhead_cont bh hbhc e
  have hYc : ∀ e, Continuous (Y e) := fun e => (hYt e).add (hYh e)
  have int : ∀ {f : Config SUtwo n → ℝ}, Continuous f → Integrable f (prior SUtwo n) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero : ∀ e e', ¬ (e' = e) → (∀ U u, Y e' (Function.update U e u) = Y e' U) →
      ∫ U, bare β U * (Y e U * Y e' U) ∂prior SUtwo n = 0 := by
    intro e e' _ hG
    have ht := decor_gen hn β (fun e U a => imL a (Bt e U)) (tail_cont Bt hBtc) e (hYc e')
      (fun U u => by rw [hBti]) hG
    have hh := decor_head hn β bh hbhc e (hYc e') (hbhi e) hG
    have e1 : ∀ U, bare β U * (Y e U * Y e' U) =
        bare β U * (SpairG (fun e U a => imL a (Bt e U)) e U * Y e' U) +
          bare β U * (Yhead bh e U * Y e' U) := fun U => by
      simp only [hYdef, tail_eq]; unfold Yhead Hvec; ring
    simp_rw [e1]
    rw [integral_add (f := fun U => bare β U * (SpairG (fun e U a => imL a (Bt e U)) e U * Y e' U))
      (g := fun U => bare β U * (Yhead bh e U * Y e' U))
      (int ((bare_cont β).mul ((SpairG_cont _ (tail_cont Bt hBtc) e).mul (hYc e'))))
      (int ((bare_cont β).mul ((Yhead_cont bh hbhc e).mul (hYc e')))), ht, hh, add_zero]
  have hsq : ∀ e U, Y e U ^ 2 ≤ (96 * (B1 + B2)) * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
    intro e U
    have h1 : inner ℝ (Bt e U) (Svec U e) ^ 2 ≤ 48 * B1 * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
      rw [tail_eq]
      exact SpairG_sq hn (fun e U a => imL a (Bt e U)) (fun e U => (imL_sq_le _).trans (hB1 e U)) U e
    have h2 := head_sq hn bh hB20 hB2 e U
    have hab : Y e U ^ 2 ≤ 2 * inner ℝ (Bt e U) (Svec U e) ^ 2 + 2 * inner ℝ (bh e U) (Hvec U e) ^ 2 := by
      simp only [hYdef]
      nlinarith [sq_nonneg (inner ℝ (Bt e U) (Svec U e) - inner ℝ (bh e U) (Hvec U e))]
    linarith
  have h := second_moment_abs Y hYc β hzero hsq hn R hRr hRs hdeg hind
  have hX : ∀ U, Xcov Bt bh U = ∑ e, Y e U := fun U => rfl
  simp_rw [hX]
  calc _ ≤ 4 * Δ * (96 * (B1 + B2)) * ∫ U, energy U * bare β U ∂prior SUtwo n := h
    _ = _ := by ring

/-- **Per-link bound at running coupling**, uniform in the torus size. -/
theorem mixed_per_link (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (Bt bh : Edge (Site n) → Config SUtwo n → ℍ[ℝ])
    (hBtc : ∀ e, Continuous (Bt e)) (hbhc : ∀ e, Continuous (bh e))
    (hBti : ∀ e U u, Bt e (Function.update U e u) = Bt e U)
    (hbhi : ∀ e U u, bh e (Function.update U e u) = bh e U)
    {B1 B2 : ℝ} (hB10 : 0 ≤ B1) (hB20 : 0 ≤ B2)
    (hB1 : ∀ e U, ‖Bt e U‖ ^ 2 ≤ B1) (hB2 : ∀ e U, ‖bh e U‖ ^ 2 ≤ B2)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRr : ∀ e, R e e)
    (hRs : ∀ e e', R e e' → R e' e) {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' → ∀ U u,
      inner ℝ (Bt e' (Function.update U e u)) (Svec (Function.update U e u) e') +
        inner ℝ (bh e' (Function.update U e u)) (Hvec (Function.update U e u) e') =
      inner ℝ (Bt e' U) (Svec U e') + inner ℝ (bh e' U) (Hvec U e')) :
    (∫ U, bare β U * Xcov Bt bh U ^ 2 ∂prior SUtwo n) / partition SUtwo n β /
        (Fintype.card (Edge (Site n)) : ℝ) ≤
      384 * Δ * (B1 + B2) * ((24 + Real.log (8 * π) + 3 / 2 * Real.log β) / β) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hN : (0 : ℝ) < Fintype.card (Edge (Site n)) := by
    rw [card_edge_n]; have : 0 < (n : ℕ) := n.pos; positivity
  have h2 := mixed_L2 hn β Bt bh hBtc hbhc hBti hbhi hB10 hB20 hB1 hB2 R hRr hRs hdeg hind
  have hE := wilson_energy_mean (n := n) hβ
  have hcounts : (Fintype.card (Face (Per n)) : ℝ) = 3 / 2 * Fintype.card (Edge (Site n)) := by
    rw [card_face_n, card_edge_n]; push_cast; ring
  rw [hcounts] at hE
  rw [div_le_iff₀ hZ] at hE
  rw [div_le_iff₀ hN, div_le_iff₀ hZ]
  have hβ0 : 0 < β := by linarith
  calc _ ≤ 384 * Δ * (B1 + B2) * ∫ U, energy U * bare β U ∂prior SUtwo n := h2
    _ ≤ 384 * Δ * (B1 + B2) * ((16 * (3 / 2 * (Fintype.card (Edge (Site n)) : ℝ)) +
          (Fintype.card (Edge (Site n)) : ℝ) * (Real.log (8 * π) + 3 / 2 * Real.log β)) / β *
          partition SUtwo n β) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by field_simp; ring

end

end Foundations.Substitutions.WilsonTick.Orient
