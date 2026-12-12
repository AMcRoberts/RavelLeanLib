import Foundations.Substitutions.WilsonTick.RepPair

/-! Coefficient variation and conditional covariance, separated exactly, at running coupling.

For coefficients `B̄_e(U)` that depend on the link `U_e` itself (covariant coefficients built from the
configuration, e.g. from a replica difference), split at every link
`B̄_e(U) = B̄ᶜ_e(U) + (B̄_e(U) - B̄ᶜ_e(U))`, `B̄ᶜ_e(U) = B̄_e(U with U_e := c_e)`, `c_e = s_e*/‖s_e‖`.

* `cS3`, `Bcen`, `Bcen_indep`: the centered coefficient does not depend on `U_e` (the conditional center
  depends only on the staples). The variation part `M = Σ_e ⟨B̄ᶜ_e, S_e⟩` is therefore covered by the
  orthogonality of `DecorGen.second_moment_gen`.
* `dist_center_sq`: `‖s_e‖ ‖U_e - c_e‖² ≤ 2 L_e`, `L_e = Σ_{p ∋ e} price_p` (from `Curvature.local_quad`).
* `cov_pt`: if `|B̄_e(U) - B̄ᶜ_e(U)| ≤ L ‖U_e - c_e‖`, then `|⟨B̄_e - B̄ᶜ_e, S_e⟩| ≤ 2 L L_e`, pointwise.
* `cov_split`: `X = M + C` exactly, with `|C| ≤ 8 L · energy` pointwise.
* `cov_mean`: `E_β|C| ≤ 8 L (16 N_p + N_l (log 8π + (3/2) log β)) / β` for `β ≥ 1`, and per link
  `E_β|C| / N_l ≤ 8 L (24 + log 8π + (3/2) log β) / β → 0`, uniformly in the volume.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The unit quaternion `1` on the sphere. -/
def one3 : S3 := ⟨1, by simp⟩

open Classical in
/-- The conditional center of `e` as a point of `S³` (`1` on the null event `s_e = 0`). -/
def cS3 (e : Edge (Site n)) (U : Config SUtwo n) : S3 :=
  if h : sq U e = 0 then one3 else ⟨cq e U, by rw [mem_sphere_zero_iff_norm]; exact cq_norm e U h⟩

lemma cq_self (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (u : SUtwo.El) :
    cq e (Function.update U e u) = cq e U := by
  unfold cq; rw [sq_self hn]

lemma cS3_self (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (u : SUtwo.El) :
    cS3 e (Function.update U e u) = cS3 e U := by
  have h := sq_self hn U e u
  unfold cS3
  by_cases h2 : sq U e = 0
  · rw [dif_pos (h.trans h2), dif_pos h2]
  · rw [dif_neg (fun h1 => h2 (h.symm.trans h1)), dif_neg h2]
    exact Subtype.ext (cq_self hn U e u)

/-- The centered coefficient: `B̄_e` evaluated with `U_e` replaced by the conditional center. -/
def Bcen (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ) (e : Edge (Site n)) (U : Config SUtwo n) :
    Fin 3 → ℝ :=
  Bb e (Function.update U e (Φ (cS3 e U)))

/-- **The centered coefficient does not depend on `U_e`.** -/
theorem Bcen_indep (hn : 2 ≤ (n : ℕ)) (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ)
    (e : Edge (Site n)) (U : Config SUtwo n) (u : SUtwo.El) :
    Bcen Bb e (Function.update U e u) = Bcen Bb e U := by
  unfold Bcen
  rw [cS3_self hn, Function.update_idem]

/-- `‖s_e‖ ‖U_e - c_e‖² ≤ 2 L_e`. -/
theorem dist_center_sq (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0) :
    ‖sq U e‖ * ‖(lift (U e) : ℍ[ℝ]) - cq e U‖ ^ 2 ≤
      2 * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
  have hq := local_quad (lift_norm (U e)) hs
  have hloc : ∑ p ∈ through e, SUtwo.price (faceValue U p) =
      D e - inner ℝ (lift (U e) : ℍ[ℝ]) (star (sq U e)) := by
    have h := energy_update hn U e (U e)
    rw [Function.update_eq_self] at h
    have hp := pairing_Φ (lift (U e)) (sq U e) _ (stapleSum_q U e)
    rw [Φ_lift] at hp
    rw [hp] at h
    have hs' := energy_split_local U e
    rw [D_through hn]; linarith
  have hD : ‖sq U e‖ ≤ D e := by rw [D_through hn]; exact sq_norm_le U e
  unfold cq
  rw [hloc]
  linarith

/-- **Pointwise conditional-covariance bound** at one link. -/
theorem cov_pt (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (b : Fin 3 → ℝ) {L : ℝ}
    (hL0 : 0 ≤ L) (hb : sq U e ≠ 0 → ∑ a, b a ^ 2 ≤ L ^ 2 * ‖(lift (U e) : ℍ[ℝ]) - cq e U‖ ^ 2) :
    |∑ a : Fin 3, b a * imL a ((lift (U e) : ℍ[ℝ]) * sq U e)| ≤
      2 * L * ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
  have hLe : 0 ≤ ∑ p ∈ through e, SUtwo.price (faceValue U p) :=
    Finset.sum_nonneg fun p _ => (Gauge.price_range SUtwo _).1
  by_cases hs : sq U e = 0
  · simp [hs]; positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b
    (fun a => imL a ((lift (U e) : ℍ[ℝ]) * sq U e))
  have hS := S_sq_le hn U e
  have hd := dist_center_sq hn U e hs
  have hb' := hb hs
  set Le := ∑ p ∈ through e, SUtwo.price (faceValue U p)
  set d := ‖(lift (U e) : ℍ[ℝ]) - cq e U‖
  set s := ‖sq U e‖
  have hX : 0 ≤ ∑ a : Fin 3, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 : (∑ a : Fin 3, b a * imL a ((lift (U e) : ℍ[ℝ]) * sq U e)) ^ 2 ≤ (2 * L * Le) ^ 2 := by
    calc _ ≤ (∑ a, b a ^ 2) * ∑ a : Fin 3, imL a ((lift (U e) : ℍ[ℝ]) * sq U e) ^ 2 := hcs
      _ ≤ (L ^ 2 * d ^ 2) * (2 * s * Le) :=
          mul_le_mul hb' hS hX (by positivity)
      _ = 2 * L ^ 2 * Le * (s * d ^ 2) := by ring
      _ ≤ 2 * L ^ 2 * Le * (2 * Le) := by gcongr
      _ = (2 * L * Le) ^ 2 := by ring
  exact (sq_le_sq.mp h2).trans_eq (abs_of_nonneg (by positivity))

/-! ### The block split -/

/-- The variation part (centered coefficients). -/
def Mpart (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ) (U : Config SUtwo n) : ℝ :=
  ∑ e, ∑ a : Fin 3, Bcen Bb e U a * imL a ((lift (U e) : ℍ[ℝ]) * sq U e)

/-- The conditional-covariance part. -/
def Cpart (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ) (U : Config SUtwo n) : ℝ :=
  ∑ e, ∑ a : Fin 3, (Bb e U a - Bcen Bb e U a) * imL a ((lift (U e) : ℍ[ℝ]) * sq U e)

/-- **Exact split with a pointwise covariance bound**: `X = M + C`, `|C| ≤ 8 L energy`. -/
theorem cov_split (hn : 2 ≤ (n : ℕ)) (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ e U, sq U e ≠ 0 →
      ∑ a, (Bb e U a - Bcen Bb e U a) ^ 2 ≤ L ^ 2 * ‖(lift (U e) : ℍ[ℝ]) - cq e U‖ ^ 2)
    (U : Config SUtwo n) :
    ∑ e, SpairG Bb e U = Mpart Bb U + Cpart Bb U ∧ |Cpart Bb U| ≤ 8 * L * energy U := by
  constructor
  · unfold SpairG Mpart Cpart
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  · unfold Cpart
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e, |∑ a : Fin 3, (Bb e U a - Bcen Bb e U a) * imL a ((lift (U e) : ℍ[ℝ]) * sq U e)|
        ≤ ∑ e, 2 * L * ∑ p ∈ through e, SUtwo.price (faceValue U p) :=
          Finset.sum_le_sum fun e _ => cov_pt hn U e _ hL0 (hL e U)
      _ = 2 * L * (4 * energy U) := by rw [← Finset.mul_sum, local_sum hn U]
      _ = 8 * L * energy U := by ring

/-- **Conditional covariance under the actual Wilson measure at running coupling.** -/
theorem cov_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ e U, sq U e ≠ 0 →
      ∑ a, (Bb e U a - Bcen Bb e U a) ^ 2 ≤ L ^ 2 * ‖(lift (U e) : ℍ[ℝ]) - cq e U‖ ^ 2) :
    (∫ U, |Cpart Bb U| * bare β U ∂prior SUtwo n) / partition SUtwo n β /
        (Fintype.card (Edge (Site n)) : ℝ) ≤
      8 * L * ((24 + Real.log (8 * π) + 3 / 2 * Real.log β) / β) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hN : (0 : ℝ) < Fintype.card (Edge (Site n)) := by
    rw [card_edge_n]; have : 0 < (n : ℕ) := n.pos; positivity
  have hint : Integrable (fun U : Config SUtwo n => 8 * L * (energy U * bare β U)) (prior SUtwo n) :=
    (continuous_const.mul (energy_cont.mul (bare_cont β))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun U => mul_nonneg (abs_nonneg _) (bare_pos β U).le) hint
    (Filter.Eventually.of_forall fun U => by
      have := (cov_split hn Bb hL0 hL U).2
      have hb := (bare_pos β U).le
      show |Cpart Bb U| * bare β U ≤ 8 * L * (energy U * bare β U)
      nlinarith [mul_le_mul_of_nonneg_right this hb])
  rw [integral_const_mul] at hmono
  have hE := wilson_energy_mean (n := n) hβ
  have hcounts : (Fintype.card (Face (Per n)) : ℝ) = 3 / 2 * Fintype.card (Edge (Site n)) := by
    rw [card_face_n, card_edge_n]; push_cast; ring
  rw [hcounts] at hE
  rw [div_le_iff₀ hZ] at hE
  rw [div_le_iff₀ hN, div_le_iff₀ hZ]
  have hβ0 : 0 < β := by linarith
  calc ∫ U, |Cpart Bb U| * bare β U ∂prior SUtwo n
      ≤ 8 * L * ∫ U, energy U * bare β U ∂prior SUtwo n := hmono
    _ ≤ 8 * L * ((16 * (3 / 2 * (Fintype.card (Edge (Site n)) : ℝ)) +
          (Fintype.card (Edge (Site n)) : ℝ) * (Real.log (8 * π) + 3 / 2 * Real.log β)) / β *
          partition SUtwo n β) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by field_simp; ring

/-- **Variation part at running coupling**: with the centered coefficients (independent of their own
link by `Bcen_indep`) and a dependency relation of degree `Δ` for the remaining dependence,
`E_β[M²] / N_l ≤ 192 Δ B_max (24 + log 8π + (3/2) log β) / β`. -/
theorem var_mean (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β) (Bb : Edge (Site n) → Config SUtwo n → Fin 3 → ℝ)
    (hBc : ∀ e a, Continuous fun U => Bcen Bb e U a) {Bm : ℝ} (hBm0 : 0 ≤ Bm)
    (hB : ∀ e U, ∑ a, Bcen Bb e U a ^ 2 ≤ Bm)
    (R : Edge (Site n) → Edge (Site n) → Prop) [DecidableRel R] (hRs : ∀ e e', R e e' → R e' e)
    {Δ : ℕ} (hdeg : ∀ e, (Finset.univ.filter (R e)).card ≤ Δ)
    (hind : ∀ e e', ¬ R e e' →
      ∀ U u, SpairG (Bcen Bb) e' (Function.update U e u) = SpairG (Bcen Bb) e' U) :
    (∫ U, bare β U * Mpart Bb U ^ 2 ∂prior SUtwo n) / partition SUtwo n β /
        (Fintype.card (Edge (Site n)) : ℝ) ≤
      192 * Δ * Bm * ((24 + Real.log (8 * π) + 3 / 2 * Real.log β) / β) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hN : (0 : ℝ) < Fintype.card (Edge (Site n)) := by
    rw [card_edge_n]; have : 0 < (n : ℕ) := n.pos; positivity
  have hM : ∀ U, Mpart Bb U = ∑ e, SpairG (Bcen Bb) e U := fun U => rfl
  simp_rw [hM]
  have h2 := second_moment_gen hn β (Bcen Bb) hBc hB R hRs hdeg
    (fun e e' h => ⟨fun U u => Bcen_indep hn Bb e U u, hind e e' h⟩)
  have hE := wilson_energy_mean (n := n) hβ
  have hcounts : (Fintype.card (Face (Per n)) : ℝ) = 3 / 2 * Fintype.card (Edge (Site n)) := by
    rw [card_face_n, card_edge_n]; push_cast; ring
  rw [hcounts] at hE
  rw [div_le_iff₀ hZ] at hE
  rw [div_le_iff₀ hN, div_le_iff₀ hZ]
  have hβ0 : 0 < β := by linarith
  calc _ ≤ 192 * Δ * Bm * ∫ U, energy U * bare β U ∂prior SUtwo n := h2
    _ ≤ 192 * Δ * Bm * ((16 * (3 / 2 * (Fintype.card (Edge (Site n)) : ℝ)) +
          (Fintype.card (Edge (Site n)) : ℝ) * (Real.log (8 * π) + 3 / 2 * Real.log β)) / β *
          partition SUtwo n β) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by field_simp; ring

end

end Foundations.Substitutions.WilsonTick.Orient
