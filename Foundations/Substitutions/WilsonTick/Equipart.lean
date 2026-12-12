import Foundations.Substitutions.WilsonTick.Dipole

/-! Quantitative plaquette energy of the actual Wilson measure at running coupling.

The staple disorder `D_e - ‖s_e‖` controls the variation term of the conditional curvature bound
(`Cancel.variation_bound`). Here it is bounded on the actual periodic Wilson measure
`prior = Π_l Haar`, weight `bare β = exp(-β · energy)`, with the exterior normalization `Z(β)`.

* `gibbs_mean`: Gibbs variational inequality `β E_β[S] ≤ -log Z(β)` for any probability prior.
* `bump`, `bump_mean`: a continuous cap bump `0 ≤ b_r ≤ 1` supported in `{price < r}` with
  `∫ b_r dHaar ≥ r^{3/2}/(8π)` (first-coordinate density).
* `qread_sub_one`, `face_le`, `energy_le`: if every link has `price < r`, every plaquette has
  `price ≤ 16 r` (`Nonlinear.face_price`).
* `partition_lower`: `Z(β) ≥ exp(-16 β r N_p) (∫ b_r)^{N_l}` (product over links, `Measure.pi`).
* `wilson_energy_mean`: for `β ≥ 1`,
  `E_β[energy] ≤ (16 N_p + N_l (log(8π) + (3/2) log β)) / β`, uniformly in the torus size: per
  plaquette `O(log β / β)`. Extensive in the volume; mesh-then-volume order is free.
* `local_le`, `disorder_le`: `D_e - ‖s_e‖ ≤ Σ_{p ∋ e} price_p` and `Σ_e (D_e - ‖s_e‖) ≤ 4 · energy`
  pointwise; hence `E_β[Σ_e (D_e - ‖s_e‖)] = O(N log β / β)`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### Gibbs variational inequality -/

theorem gibbs_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → ℝ) (β : ℝ) (h1 : Integrable (fun ω => Real.exp (-β * S ω)) μ)
    (h2 : Integrable (fun ω => S ω * Real.exp (-β * S ω)) μ) :
    β * ∫ ω, S ω * Real.exp (-β * S ω) ∂μ ≤
      -((∫ ω, Real.exp (-β * S ω) ∂μ) * Real.log (∫ ω, Real.exp (-β * S ω) ∂μ)) := by
  set Z := ∫ ω, Real.exp (-β * S ω) ∂μ with hZdef
  have hZ : 0 < Z := integral_exp_pos h1
  have hpt : ∀ ω, Real.exp (-β * S ω) - Z ≤
      -β * (S ω * Real.exp (-β * S ω)) - Real.log Z * Real.exp (-β * S ω) := fun ω => by
    have ha : 0 < Real.exp (-β * S ω) := Real.exp_pos _
    have hl := Real.log_le_sub_one_of_pos (div_pos hZ ha)
    rw [Real.log_div hZ.ne' ha.ne', Real.log_exp] at hl
    have h := mul_le_mul_of_nonneg_left hl ha.le
    have e : Real.exp (-β * S ω) * (Z / Real.exp (-β * S ω) - 1) = Z - Real.exp (-β * S ω) := by
      field_simp
    rw [e] at h
    nlinarith [h]
  have i1 : Integrable (fun ω => Real.exp (-β * S ω) - Z) μ := h1.sub (integrable_const Z)
  have i2 : Integrable (fun ω => -β * (S ω * Real.exp (-β * S ω)) - Real.log Z * Real.exp (-β * S ω)) μ :=
    (h2.const_mul (-β)).sub (h1.const_mul (Real.log Z))
  have hint := integral_mono i1 i2 hpt
  rw [integral_sub h1 (integrable_const Z), integral_sub (h2.const_mul (-β)) (h1.const_mul _),
    integral_const, integral_const_mul, integral_const_mul, ← hZdef] at hint
  simp only [probReal_univ, one_smul] at hint
  linarith

/-! ### The cap bump -/

/-- A continuous bump supported in `{price < r}`. -/
def bump (r : ℝ) (g : SUtwo.El) : ℝ := max 0 ((r - SUtwo.price g) / r)

lemma bump_cont (r : ℝ) : Continuous (bump r) :=
  continuous_const.max ((continuous_const.sub (Gauge.continuous_price SUtwo)).div_const r)

lemma bump_nonneg (r : ℝ) (g : SUtwo.El) : 0 ≤ bump r g := le_max_left _ _

lemma bump_le_one {r : ℝ} (hr : 0 < r) (g : SUtwo.El) : bump r g ≤ 1 := by
  unfold bump
  have hp := (Gauge.price_range SUtwo g).1
  refine max_le zero_le_one ?_
  rw [div_le_one hr]; linarith

lemma bump_zero {r : ℝ} (hr : 0 < r) (g : SUtwo.El) (h : r ≤ SUtwo.price g) : bump r g = 0 := by
  unfold bump
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)

/-- **Cap mass**: `∫ b_r dHaar ≥ r^{3/2}/(8π)` for `0 < r ≤ 1`. -/
theorem bump_mean {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * √r / (8 * π) ≤ ∫ g, bump r g ∂SUtwo.probHaar := by
  set h : ℝ → ℝ := fun t => max 0 ((r - (1 - t)) / r) with hh
  have hcont : Continuous h := continuous_const.max ((continuous_const.sub
    (continuous_const.sub continuous_id)).div_const r)
  have e1 : ∀ x : S3, bump r (Φ x) = h (x : ℍ[ℝ]).re := fun x => by
    simp only [bump, price_Φ, hh]
  rw [haar_integral]
  simp_rw [e1]
  rw [Density.first_coord hcont]
  have hσ : 0 < (σ Set.univ).toReal := σ_univ_pos
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
  -- interval lower bound on `[1 - r/2, 1 - r/4]`
  set f : ℝ → ℝ := fun t => h t * √(1 - t ^ 2)
  have hfc : Continuous f := hcont.mul ((continuous_const.sub (continuous_pow 2)).sqrt)
  have hf0 : ∀ t, 0 ≤ f t := fun t => mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  have ha : (-1 : ℝ) ≤ 1 - r / 2 := by linarith
  have hab : 1 - r / 2 ≤ 1 - r / 4 := by linarith
  have hb : 1 - r / 4 ≤ (1 : ℝ) := by linarith
  have hsub : ∫ t in (1 - r / 2)..(1 - r / 4), f t ≤ ∫ t in (-1 : ℝ)..1, f t :=
    intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall fun t => hf0 t) (hfc.intervalIntegrable _ _)
  have hpt : ∀ t ∈ Set.Icc (1 - r / 2) (1 - r / 4), √r / 4 ≤ f t := fun t ht => by
    have h1 : 1 / 2 ≤ h t := by
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hr0]; linarith [ht.1]
    have h2 : √r / 2 ≤ √(1 - t ^ 2) := by
      have hs : √(r / 4) = √r / 2 := by
        rw [Real.sqrt_div hr0.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← hs]
      apply Real.sqrt_le_sqrt
      have : r / 4 ≤ 1 - t := by linarith [ht.2]
      have : 1 ≤ 1 + t := by linarith [ht.1]
      nlinarith
    have hsr : 0 ≤ √r / 2 := by positivity
    calc √r / 4 = (1 / 2) * (√r / 2) := by ring
      _ ≤ h t * √(1 - t ^ 2) := mul_le_mul h1 h2 hsr (le_trans (by norm_num) h1)
  have hlow : (1 - r / 4 - (1 - r / 2)) * (√r / 4) ≤ ∫ t in (1 - r / 2)..(1 - r / 4), f t := by
    have := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => √r / 4) MeasureTheory.volume _ _)
      (hfc.intervalIntegrable _ _) hpt
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have hπ : 0 < π := Real.pi_pos
  have key : r * √r / 16 ≤ ∫ t in (-1 : ℝ)..1, f t := by
    have : (1 - r / 4 - (1 - r / 2)) * (√r / 4) = r * √r / 16 := by ring
    linarith
  calc r * √r / (8 * π) = 2 / π * (r * √r / 16) := by field_simp; ring
    _ ≤ 2 / π * ∫ t in (-1 : ℝ)..1, f t := mul_le_mul_of_nonneg_left key (by positivity)

/-! ### Plaquettes on the cap -/

lemma lift_sub_one_sq (g : SUtwo.El) : ‖(lift g : ℍ[ℝ]) - 1‖ ^ 2 = 2 * SUtwo.price g := by
  have h := price_Φ (lift g)
  rw [Φ_lift] at h
  rw [h, norm_sub_sq_real, lift_norm, norm_one, inner_def]
  simp only [star_one, mul_one]; ring

lemma qread_sub_one (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) :
    ‖qread U p k - 1‖ ^ 2 = 2 * SUtwo.price (U (flink p k)) := by
  unfold qread
  split_ifs
  · rw [show star (lift (U (flink p k)) : ℍ[ℝ]) - 1 = star ((lift (U (flink p k)) : ℍ[ℝ]) - 1) by
      rw [star_sub, star_one], _root_.norm_star, lift_sub_one_sq]
  · exact lift_sub_one_sq _

lemma unit_mul_sub_one {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) : ‖a * b - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖ := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, ha, one_mul, add_comm]

lemma qread_close (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) {r : ℝ}
    (h : SUtwo.price (U (flink p k)) ≤ r) : ‖qread U p k - 1‖ ≤ √(2 * r) := by
  apply Real.le_sqrt_of_sq_le
  rw [qread_sub_one]; linarith

/-- On the cap, every plaquette has `price ≤ 16 r`. -/
theorem face_le (U : Config SUtwo n) (p : Face (Per n)) {r : ℝ} (hr : 0 ≤ r)
    (hall : ∀ l, SUtwo.price (U l) ≤ r) : SUtwo.price (faceValue U p) ≤ 16 * r := by
  have hfp := face_price U p
  have hq : ∀ k, ‖qread U p k - 1‖ ≤ √(2 * r) := fun k => qread_close U p k (hall _)
  have hn : ∀ k, ‖qread U p k‖ = 1 := qread_norm U p
  have h01 : ‖qread U p 0 * qread U p 1‖ = 1 := by rw [norm_mul, hn, hn, one_mul]
  have h012 : ‖qread U p 0 * qread U p 1 * qread U p 2‖ = 1 := by rw [norm_mul, h01, hn, one_mul]
  have hb : ‖fq U p - 1‖ ≤ 4 * √(2 * r) := by
    unfold fq
    calc ‖qread U p 0 * qread U p 1 * qread U p 2 * qread U p 3 - 1‖
        ≤ ‖qread U p 0 * qread U p 1 * qread U p 2 - 1‖ + ‖qread U p 3 - 1‖ := unit_mul_sub_one h012
      _ ≤ (‖qread U p 0 * qread U p 1 - 1‖ + ‖qread U p 2 - 1‖) + ‖qread U p 3 - 1‖ := by
          gcongr; exact unit_mul_sub_one h01
      _ ≤ ((‖qread U p 0 - 1‖ + ‖qread U p 1 - 1‖) + ‖qread U p 2 - 1‖) + ‖qread U p 3 - 1‖ := by
          gcongr; exact unit_mul_sub_one (hn 0)
      _ ≤ 4 * √(2 * r) := by linarith [hq 0, hq 1, hq 2, hq 3]
  have hsq : ‖fq U p - 1‖ ^ 2 ≤ (4 * √(2 * r)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
  linarith

theorem energy_le (U : Config SUtwo n) {r : ℝ} (hr : 0 ≤ r) (hall : ∀ l, SUtwo.price (U l) ≤ r) :
    energy U ≤ 16 * r * (Fintype.card (Face (Per n))) := by
  unfold energy
  calc ∑ p : Face (Per n), SUtwo.price (faceValue U p) ≤ ∑ _p : Face (Per n), 16 * r :=
        Finset.sum_le_sum fun p _ => face_le U p hr hall
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Partition function lower bound and the energy mean -/

theorem partition_lower {β r : ℝ} (hβ : 0 ≤ β) (hr0 : 0 < r) :
    Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) *
        (∫ g, bump r g ∂SUtwo.probHaar) ^ (Fintype.card (Edge (Site n))) ≤
      partition SUtwo n β := by
  have hpt : ∀ U : Config SUtwo n, Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) *
      ∏ l, bump r (U l) ≤ bare β U := fun U => by
    by_cases hall : ∀ l, SUtwo.price (U l) < r
    · have hE := energy_le U hr0.le fun l => (hall l).le
      have hP : ∏ l, bump r (U l) ≤ 1 :=
        Finset.prod_le_one (fun l _ => bump_nonneg r _) fun l _ => bump_le_one hr0 _
      have hexp : Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) ≤ bare β U := by
        unfold bare; apply Real.exp_le_exp.mpr; nlinarith
      calc _ ≤ Real.exp (-β * (16 * r * (Fintype.card (Face (Per n))))) * 1 :=
            mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
        _ ≤ bare β U := by rw [mul_one]; exact hexp
    · simp only [not_forall, not_lt] at hall
      obtain ⟨l, hl⟩ := hall
      have h0 : ∏ l, bump r (U l) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (bump_zero hr0 _ hl)
      rw [h0, mul_zero]; exact (bare_pos β U).le
  have hc : Continuous fun U : Config SUtwo n => ∏ l, bump r (U l) :=
    continuous_finset_prod _ fun l _ => (bump_cont r).comp (continuous_apply l)
  have i1 : Integrable (fun U : Config SUtwo n => Real.exp (-β * (16 * r *
      (Fintype.card (Face (Per n))))) * ∏ l, bump r (U l)) (prior SUtwo n) :=
    (continuous_const.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm := integral_mono i1 (bare_integrable β) hpt
  rw [integral_const_mul] at hm
  unfold partition
  unfold prior at hm ⊢
  rwa [integral_fintype_prod_eq_pow] at hm

/-- **Plaquette energy of the actual Wilson measure**: for `β ≥ 1`,
`E_β[energy] ≤ (16 N_p + N_l (log(8π) + (3/2) log β)) / β`. -/
theorem wilson_energy_mean {β : ℝ} (hβ : 1 ≤ β) :
    (∫ U, energy U * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      (16 * (Fintype.card (Face (Per n)) : ℝ) + (Fintype.card (Edge (Site n)) : ℝ) *
        (Real.log (8 * π) + 3 / 2 * Real.log β)) / β := by
  have hβ0 : 0 < β := by linarith
  set Np := (Fintype.card (Face (Per n)) : ℝ)
  set Nl := (Fintype.card (Edge (Site n)) : ℝ)
  have hc : Continuous fun U : Config SUtwo n => energy U * bare β U := energy_cont.mul (bare_cont β)
  have h2 : Integrable (fun U : Config SUtwo n => energy U * Real.exp (-β * energy U)) (prior SUtwo n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg := gibbs_mean (prior SUtwo n) energy β (bare_integrable β) h2
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hZdef : ∫ U, Real.exp (-β * energy U) ∂prior SUtwo n = partition SUtwo n β := rfl
  rw [hZdef] at hg
  -- lower bound on `log Z`
  set r := β⁻¹
  have hr0 : 0 < r := inv_pos.mpr hβ0
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hβ
  set q := ∫ g, bump r g ∂SUtwo.probHaar
  have hq := bump_mean hr0 hr1
  have hq0 : 0 < r * √r / (8 * π) := by have := Real.sqrt_pos.mpr hr0; positivity
  have hqpos : 0 < q := lt_of_lt_of_le hq0 hq
  have hpl := partition_lower (n := n) hβ0.le hr0
  have hβr : β * r = 1 := mul_inv_cancel₀ hβ0.ne'
  have hlogZ : -16 * Np + Nl * Real.log q ≤ Real.log (partition SUtwo n β) := by
    have hpos : 0 < Real.exp (-β * (16 * r * Np)) * q ^ (Fintype.card (Edge (Site n))) := by positivity
    have := Real.log_le_log hpos hpl
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hqpos _).ne', Real.log_exp, Real.log_pow] at this
    have e : -β * (16 * r * Np) = -16 * Np := by
      rw [show -β * (16 * r * Np) = -16 * Np * (β * r) by ring, hβr, mul_one]
    rw [e] at this
    exact this
  have hlogq : -(Real.log (8 * π) + 3 / 2 * Real.log β) ≤ Real.log q := by
    have := Real.log_le_log hq0 hq
    have hsr : Real.log √r = -(1 / 2) * Real.log β := by
      rw [Real.log_sqrt hr0.le, Real.log_inv]; ring
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hr0.ne'
      (Real.sqrt_pos.mpr hr0).ne', hsr, Real.log_inv] at this
    linarith
  have hNl : 0 ≤ Nl := Nat.cast_nonneg _
  have hmean : (∫ U, energy U * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      -Real.log (partition SUtwo n β) / β := by
    rw [div_le_div_iff₀ hZ hβ0]
    have : ∫ U, energy U * bare β U ∂prior SUtwo n = ∫ U, energy U * Real.exp (-β * energy U)
        ∂prior SUtwo n := rfl
    rw [this]; nlinarith [hg]
  refine hmean.trans (div_le_div_of_nonneg_right ?_ hβ0.le)
  nlinarith [mul_le_mul_of_nonneg_left hlogq hNl]

/-! ### Staple disorder from the local energy -/

lemma energy_split_local (U : Config SUtwo n) (e : Edge (Site n)) :
    energy U = Eout U e + ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
  unfold energy Eout
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∉ through e)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p; simp

/-- **Pointwise**: `D_e - ‖s_e‖ ≤ Σ_{p ∋ e} price_p`. -/
theorem local_le (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) :
    D e - ‖sq U e‖ ≤ ∑ p ∈ through e, SUtwo.price (faceValue U p) := by
  have h := energy_update hn U e (U e)
  rw [Function.update_eq_self] at h
  have hp := pairing_Φ (lift (U e)) (sq U e) _ (stapleSum_q U e)
  rw [Φ_lift] at hp
  rw [hp] at h
  have hin : inner ℝ (lift (U e) : ℍ[ℝ]) (star (sq U e)) ≤ ‖sq U e‖ := by
    have := real_inner_le_norm (lift (U e) : ℍ[ℝ]) (star (sq U e))
    rwa [lift_norm, _root_.norm_star, one_mul] at this
  have hs := energy_split_local U e
  rw [D_through hn]
  linarith

/-- **Pointwise**: `Σ_e (D_e - ‖s_e‖) ≤ 4 · energy`. -/
theorem disorder_le (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) :
    ∑ e, (D e - ‖sq U e‖) ≤ 4 * energy U := by
  calc ∑ e, (D e - ‖sq U e‖) ≤ ∑ e, ∑ p ∈ through e, SUtwo.price (faceValue U p) :=
        Finset.sum_le_sum fun e _ => local_le hn U e
    _ = ∑ p, ∑ _k : Fin 4, SUtwo.price (faceValue U p) :=
        double_count hn (fun _ p => SUtwo.price (faceValue U p))
    _ = 4 * energy U := by
        unfold energy; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

end

end Foundations.Substitutions.WilsonTick.Orient
