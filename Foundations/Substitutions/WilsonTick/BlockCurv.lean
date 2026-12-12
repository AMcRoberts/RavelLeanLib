import Foundations.Substitutions.WilsonTick.Equipart

/-! A block inequality for the signed curvature at running coupling.

Every link `e` is conditioned on its own exterior: `x = U_e ∼ law(β‖s_e‖, c_e)`, with the common
staple sum `s_e` subtracted exactly (`Cancel.star_decomp`). The coefficient variation and its
one-link conditional covariance are kept separate (`Cancel.curv_cond_bound`).

* `lift_cont`: the unit-quaternion lift `SU(2) → S³` is continuous (compact-to-Hausdorff inverse),
  so staples, staple sums and centers are continuous in the configuration.
* `sqrt_cs`: `Σ √a_i √b_i ≤ √(Σ a) √(Σ b)`.
* `block_curv`: for every configuration with `β‖s_e‖ ≥ 1` at all links, summing the conditional
  bounds over all links of the torus,
  `Σ_e |E_e[Σ_{p ∋ e} B^e_p·F^e_p]| ≤ √(Σ_e Σ_p ‖B^e_p(c_e) - B̄_e‖²) · √(8 · energy U)
     + Σ_e Σ_p L^e_p (‖W_p - ŝ_e‖ E_e‖x - c_e‖ + E_e‖x - c_e‖²)`
  (`Equipart.disorder_le` converts the summed staple disorder into the Wilson energy).
* `sqrt_energy_mean`: under the actual Wilson measure, `E_β[√energy] ≤ √(E_β[energy])`, so with
  `Equipart.wilson_energy_mean`, `E_β[√(8 energy)] ≤ √(8 (16 N_p + N_l (log 8π + (3/2) log β)) / β)`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Sphere (σ)
open scoped Real

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- **The lift is continuous.** -/
theorem lift_cont : Continuous (fun g : SUtwo.El => (lift g : S3)) := by
  have hb : Function.Bijective Φ := ⟨Φ_inj, fun g => Φ_surj g⟩
  let h : S3 ≃ₜ SUtwo.El := Φ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hb)
  have e : (fun g : SUtwo.El => (lift g : S3)) = h.symm := funext fun g => by
    apply Φ_inj
    rw [Φ_lift]
    exact (h.apply_symm_apply g).symm
  rw [e]; exact h.symm.continuous

/-- Cauchy–Schwarz for square roots. -/
lemma sqrt_cs {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, √(a i) * √(b i) ≤ √(∑ i ∈ s, a i) * √(∑ i ∈ s, b i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(a i)) (fun i => √(b i))
  simp only [Real.sq_sqrt (ha _), Real.sq_sqrt (hb _)] at h
  have hA : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
  have hB : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i _ => hb i
  rw [← Real.sqrt_mul hA]
  calc ∑ i ∈ s, √(a i) * √(b i) ≤ |∑ i ∈ s, √(a i) * √(b i)| := le_abs_self _
    _ = √((∑ i ∈ s, √(a i) * √(b i)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √((∑ i ∈ s, a i) * ∑ i ∈ s, b i) := Real.sqrt_le_sqrt h

/-- The conditional curvature pairing at `e`: `E_e[Σ_{p ∋ e} B_p(x)·Im(x W_p)]`. -/
def condPair (β : ℝ) (U : Config SUtwo n) (e : Edge (Site n)) (hs : sq U e ≠ 0)
    (B : Face (Per n) → ℍ[ℝ] → Fin 3 → ℝ) : ℝ :=
  ∫ x, ∑ p ∈ through e, ∑ a : Fin 3, B p x a * imL a ((x : ℍ[ℝ]) * squat U p (pos e p))
    ∂law (β * ‖sq U e‖) (cq e U) (cq_norm e U hs)

/-- **Block inequality for the signed curvature** (all links of the torus, each conditioned on its
own exterior, common staple subtracted, variation and covariance separate). -/
theorem block_curv (hn : 2 ≤ (n : ℕ)) {β : ℝ} (U : Config SUtwo n) (hs : ∀ e, sq U e ≠ 0)
    (hκ : ∀ e, 1 ≤ β * ‖sq U e‖) (B : Edge (Site n) → Face (Per n) → ℍ[ℝ] → Fin 3 → ℝ)
    (hB : ∀ e p a, Continuous fun q => B e p q a) (Be : Edge (Site n) → Fin 3 → ℝ)
    (L : Edge (Site n) → Face (Per n) → ℝ) (hL0 : ∀ e p, 0 ≤ L e p)
    (hL : ∀ e, ∀ p ∈ through e, ∀ q : ℍ[ℝ], ‖q‖ = 1 →
      ∑ a, (B e p q a - B e p (cq e U) a) ^ 2 ≤ L e p ^ 2 * ‖q - cq e U‖ ^ 2) :
    ∑ e, |condPair β U e (hs e) (B e)| ≤
      √(∑ e, ∑ p ∈ through e, ∑ a : Fin 3, (B e p (cq e U) a - Be e a) ^ 2) * √(8 * energy U) +
      ∑ e, ∑ p ∈ through e, L e p * (‖squat U p (pos e p) - ‖sq U e‖⁻¹ • sq U e‖ *
        md1 (β * ‖sq U e‖) + md2 (β * ‖sq U e‖)) := by
  have hpt : ∀ e, |condPair β U e (hs e) (B e)| ≤
      √(∑ p ∈ through e, ∑ a : Fin 3, (B e p (cq e U) a - Be e a) ^ 2) * √(2 * (D e - ‖sq U e‖)) +
      ∑ p ∈ through e, L e p * (‖squat U p (pos e p) - ‖sq U e‖⁻¹ • sq U e‖ *
        md1 (β * ‖sq U e‖) + md2 (β * ‖sq U e‖)) := fun e =>
    curv_cond_bound hn (hκ e) U e (hs e) (B e) (hB e) (Be e) (L e) (hL0 e) (hL e)
  refine (Finset.sum_le_sum fun e _ => hpt e).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  have hδ : ∀ e, 0 ≤ 2 * (D e - ‖sq U e‖) := fun e => by
    have := sq_norm_le U e; rw [D_through hn]; linarith
  have hA : ∀ e, 0 ≤ ∑ p ∈ through e, ∑ a : Fin 3, (B e p (cq e U) a - Be e a) ^ 2 := fun e =>
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  refine (sqrt_cs Finset.univ _ _ hA hδ).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  have := disorder_le hn U
  rw [← Finset.mul_sum]
  linarith

/-! ### The energy factor under the actual Wilson measure -/

/-- **Jensen under the Wilson weight**: `(∫ √E · bare)² ≤ Z ∫ E · bare`. -/
theorem sqrt_energy_jensen (β : ℝ) :
    (∫ U, √(energy U) * bare β U ∂prior SUtwo n) ^ 2 ≤
      partition SUtwo n β * ∫ U, energy U * bare β U ∂prior SUtwo n := by
  set Z := partition SUtwo n β
  set M := ∫ U, √(energy U) * bare β U ∂prior SUtwo n
  have hZ : 0 < Z := partition_pos β
  set t := M / Z
  have hcE : Continuous fun U : Config SUtwo n => energy U * bare β U := energy_cont.mul (bare_cont β)
  have hcS : Continuous fun U : Config SUtwo n => √(energy U) * bare β U :=
    (energy_cont.sqrt).mul (bare_cont β)
  have int : ∀ {f : Config SUtwo n → ℝ}, Continuous f → Integrable f (prior SUtwo n) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : 0 ≤ ∫ U, (√(energy U) - t) ^ 2 * bare β U ∂prior SUtwo n :=
    integral_nonneg fun U => mul_nonneg (sq_nonneg _) (bare_pos β U).le
  have e : ∀ U : Config SUtwo n, (√(energy U) - t) ^ 2 * bare β U =
      energy U * bare β U - 2 * t * (√(energy U) * bare β U) + t ^ 2 * bare β U := fun U => by
    have h := Real.sq_sqrt (energy_nonneg U)
    rw [sub_sq, h]; ring
  simp_rw [e] at h0
  have i1 : Integrable (fun U : Config SUtwo n => energy U * bare β U -
      2 * t * (√(energy U) * bare β U)) (prior SUtwo n) := (int hcE).sub ((int hcS).const_mul _)
  have i2 : Integrable (fun U : Config SUtwo n => t ^ 2 * bare β U) (prior SUtwo n) :=
    (bare_integrable β).const_mul _
  rw [integral_add i1 i2, integral_sub (f := fun U => energy U * bare β U)
    (g := fun U => 2 * t * (√(energy U) * bare β U)) (int hcE) ((int hcS).const_mul _),
    integral_const_mul, integral_const_mul] at h0
  have hZdef : ∫ U, bare β U ∂prior SUtwo n = Z := rfl
  rw [hZdef] at h0
  have ht : t * Z = M := div_mul_cancel₀ M hZ.ne'
  nlinarith [h0, ht]

/-- **Energy factor at running coupling**: for `β ≥ 1`,
`E_β[√(8 energy)] ≤ √(8 (16 N_p + N_l (log 8π + (3/2) log β)) / β)`. -/
theorem sqrt_energy_mean {β : ℝ} (hβ : 1 ≤ β) :
    (∫ U, √(8 * energy U) * bare β U ∂prior SUtwo n) / partition SUtwo n β ≤
      √(8 * ((16 * (Fintype.card (Face (Per n)) : ℝ) + (Fintype.card (Edge (Site n)) : ℝ) *
        (Real.log (8 * π) + 3 / 2 * Real.log β)) / β)) := by
  have hZ : 0 < partition SUtwo n β := partition_pos β
  have hJ := sqrt_energy_jensen (n := n) β
  have hE := wilson_energy_mean (n := n) hβ
  set Z := partition SUtwo n β
  set M := ∫ U, √(energy U) * bare β U ∂prior SUtwo n
  set I := ∫ U, energy U * bare β U ∂prior SUtwo n
  have e8 : ∫ U, √(8 * energy U) * bare β U ∂prior SUtwo n = √8 * M := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only; rw [Real.sqrt_mul (by norm_num)]; ring
  rw [e8]
  have hM0 : 0 ≤ M := integral_nonneg fun U => mul_nonneg (Real.sqrt_nonneg _) (bare_pos β U).le
  -- `M / Z ≤ √(I / Z)`
  have hMZ : M / Z ≤ √(I / Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) hZ]
    nlinarith [hJ]
  rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
  exact mul_le_mul_of_nonneg_left (hMZ.trans (Real.sqrt_le_sqrt hE)) (Real.sqrt_nonneg _)

/-! ### Continuity of the actual staples in the configuration -/

lemma qread_cont (p : Face (Per n)) (k : Fin 4) : Continuous fun U : Config SUtwo n => qread U p k := by
  have hl : Continuous fun U : Config SUtwo n => ((lift (U (flink p k)) : S3) : ℍ[ℝ]) :=
    continuous_subtype_val.comp (lift_cont.comp (continuous_apply _))
  by_cases h : (fsteps p k).neg = true
  · simp only [qread, h, if_true]; exact continuous_star.comp hl
  · simp only [qread, h, Bool.false_eq_true, if_false]; exact hl

lemma squat_cont (p : Face (Per n)) (k : Fin 4) : Continuous fun U : Config SUtwo n => squat U p k := by
  have hp : Continuous fun U : Config SUtwo n => qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3) :=
    ((qread_cont p _).mul (qread_cont p _)).mul (qread_cont p _)
  by_cases h : (fsteps p k).neg = true
  · simp only [squat, h, if_true]; exact continuous_star.comp hp
  · simp only [squat, h, Bool.false_eq_true, if_false]; exact hp

/-- The grouped staple sum is continuous in the configuration. -/
lemma sq_cont (e : Edge (Site n)) : Continuous fun U : Config SUtwo n => sq U e := by
  unfold sq; exact continuous_finset_sum _ fun p _ => squat_cont p _

end

end Foundations.Substitutions.WilsonTick.Orient
