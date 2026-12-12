import Foundations.Substitutions.WilsonTick.ZTree

/-! Partition ratio with a finite number of uneliminated end coordinates. -/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset MeasureTheory YM YM.Lattice YM.Wilson YM.Next.Foundations
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Radial (A)

noncomputable section

variable {n : Side}

/-- Ranked plaquettes in a subset of the non-tree links suffice. The unranked
links have a separate contribution, independent of the ranked bulk. -/
theorem energy_mean_ranked_with_ends (hn : 2 ≤ (n : ℕ)) {β : ℝ} (hβ : 1 ≤ β)
    (R : Forest n) (M N : Finset (Edge (Site n)))
    (hM : ∀ e, e ∈ M ↔ e ∉ R.T) (hNM : N ⊆ M)
    (π' : Edge (Site n) → Face (Per n)) (kp : Edge (Site n) → Fin 4)
    (ρ : Edge (Site n) → ℕ)
    (hspec : ∀ e ∈ N, flink (π' e) (kp e) = e)
    (hrank : ∀ e ∈ N, ∀ j, j ≠ kp e → flink (π' e) j ∈ R.T ∨ ρ (flink (π' e) j) < ρ e) :
    ∫ U : Config SUtwo n, energy U ∂wmeas β ≤
      2 / β * (N.card * Real.log 128 + 16 * (Fintype.card (Face (Per n)) : ℝ) +
        ((M \ N).card : ℝ) * Real.log (8 * Real.pi * β * Real.sqrt β)) := by
  have hb : 0 < β := by linarith
  have hi : 0 < Real.pi := Real.pi_pos
  let b := ∫ g, bump (1 / β) g ∂SUtwo.probHaar
  have hb₀ : 1 / β * Real.sqrt (1 / β) / (8 * Real.pi) ≤ b :=
    bump_mean (by positivity) ((div_le_one hb).mpr hβ)
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hb
  have rb : 1 / β * Real.sqrt (1 / β) / (8 * Real.pi) =
      1 / (8 * Real.pi * β * Real.sqrt β) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp
  rw [rb] at hb₀
  have hbpos : 0 < b := (by positivity : 0 < 1 / (8 * Real.pi * β * Real.sqrt β)).trans_le hb₀
  let faces : ℝ := Fintype.card (Face (Per n))
  have hup := Z_upper hn (by positivity : 0 ≤ β / 2) R N π' kp ρ
    (fun e he => (hM e).mp (hNM he)) hspec hrank
  have hlo := Z_lower hb.le (by positivity : 0 < 1 / β) R M hM
  change Real.exp (-β * (16 * (1 / β) * faces)) * b ^ M.card ≤ _ at hlo
  rw [show -β * (16 * (1 / β) * faces) = -(16 * faces) by field_simp] at hlo
  have hI : 2 / Real.pi * A (β / 2) ≤ 128 * b :=
    (weight_vs_bump hβ).trans (by
      rw [← rb] at hb₀
      exact mul_le_mul_of_nonneg_left hb₀ (by norm_num))
  have hI₀ : 0 ≤ 2 / Real.pi * A (β / 2) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num)
      fun v _ => Radial.rad_nonneg _ v)
  have hlogUpper : Real.log (partition SUtwo n (β / 2)) ≤
      N.card * (Real.log 128 + Real.log b) := by
    have h := Real.log_le_log (partition_pos (G := SUtwo) (n := n) (β / 2))
      (hup.trans (pow_le_pow_left₀ hI₀ hI _))
    rw [Real.log_pow, Real.log_mul (by norm_num) hbpos.ne'] at h
    exact h
  have hlogLower : -(16 * faces) + M.card * Real.log b ≤ Real.log (partition SUtwo n β) := by
    have h := Real.log_le_log (by positivity : 0 < Real.exp (-(16 * faces)) * b ^ M.card) hlo
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ hbpos.ne'), Real.log_exp, Real.log_pow] at h
    exact h
  have hlogb : -Real.log b ≤ Real.log (8 * Real.pi * β * Real.sqrt β) := by
    have h := Real.log_le_log (by positivity : 0 < 1 / (8 * Real.pi * β * Real.sqrt β)) hb₀
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub] at h
    linarith only [h]
  have hc : (M.card : ℝ) = (M \ N).card + N.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hNM).symm
  have hend : (-( (M \ N).card : ℝ)) * Real.log b ≤
      ((M \ N).card : ℝ) * Real.log (8 * Real.pi * β * Real.sqrt β) := by
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hlogb (by positivity)
  have hJ := energy_ratio (n := n) hb
  rw [show 2 / β = 1 / (β / 2) by field_simp, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  rw [hc, add_mul] at hlogLower
  change _ ≤ (N.card : ℝ) * Real.log 128 + 16 * faces +
    ((M \ N).card : ℝ) * Real.log (8 * Real.pi * β * Real.sqrt β)
  linarith only [hlogUpper, hlogLower, hend, hJ]

end

end Foundations.Substitutions.WilsonTick.Orient
