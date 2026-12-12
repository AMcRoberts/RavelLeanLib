import Mathlib

/-! # Weak approximation by integers at finitely many primes

For finitely many distinct primes `P i` and `p`-adic integers `wᵢ ∈ ℤ_{P i}`, a single natural
number approximates all of them simultaneously.  Proof: approximate `wᵢ / uᵢ` at `P i`, where
`uᵢ = ∏_{j ≠ i} P j ^ e` is a unit at `P i` and divisible by `P i ^ e` at every other prime, and
add up `uᵢ aᵢ`. -/
namespace Foundations.Spectral.PadicApprox

open Metric

theorem exists_nat_near {p : ℕ} [Fact p.Prime] {w : ℚ_[p]} (hw : ‖w‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ, ‖(a : ℚ_[p]) - w‖ < ε := by
  let x : ℤ_[p] := ⟨w, hw⟩
  obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.1 (PadicInt.denseRange_natCast x) ε hε
  refine ⟨a, ?_⟩
  have hc : ((x - (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = w - (a : ℚ_[p]) := by
    rw [PadicInt.coe_sub, PadicInt.coe_natCast]
  rw [dist_eq_norm, PadicInt.norm_def, hc] at ha
  rw [norm_sub_rev]
  exact ha

theorem norm_natCast_le_one' {p : ℕ} [Fact p.Prime] (k : ℕ) : ‖(k : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (k : ℤ)

variable {m : ℕ} (P : Fin m → ℕ) [hP : ∀ i, Fact (P i).Prime]

/-- **Weak approximation.** -/
theorem exists_nat_near_all (hinj : Function.Injective P) (w : (i : Fin m) → ℚ_[P i])
    (hw : ∀ i, ‖w i‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ, ∀ i, ‖(a : ℚ_[P i]) - w i‖ < ε := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ, (1 / 2 : ℝ) ^ e < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  let u : Fin m → ℕ := fun j => ∏ k ∈ Finset.univ.erase j, P k ^ e
  have hu_unit : ∀ i, ‖((u i : ℕ) : ℚ_[P i])‖ = 1 := by
    intro i
    rw [Padic.norm_natCast_eq_one_iff]
    apply Nat.Coprime.prod_right
    intro k hk
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes (hP i).out (hP k).out).2 (hinj.ne (Finset.ne_of_mem_erase hk).symm)
  have hu_small : ∀ i j, i ≠ j → ‖((u j : ℕ) : ℚ_[P i])‖ ≤ (1 / 2 : ℝ) ^ e := by
    intro i j hij
    have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩
    have hsplit : u j = P i ^ e * ∏ k ∈ (Finset.univ.erase j).erase i, P k ^ e :=
      (Finset.mul_prod_erase _ (fun k => P k ^ e) hmem).symm
    rw [hsplit, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p]
    have h1 := norm_natCast_le_one' (p := P i) (∏ k ∈ (Finset.univ.erase j).erase i, P k ^ e)
    have h2 : (P i : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      apply inv_anti₀ (by norm_num)
      exact_mod_cast (hP i).out.two_le
    calc ((P i : ℝ)⁻¹) ^ e * ‖((∏ k ∈ (Finset.univ.erase j).erase i, P k ^ e : ℕ) : ℚ_[P i])‖
        ≤ ((P i : ℝ)⁻¹) ^ e * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ e := by rw [mul_one]; exact pow_le_pow_left₀ (by positivity) h2 e
  have hu_ne : ∀ i, ((u i : ℕ) : ℚ_[P i]) ≠ 0 := fun i h => by
    have := hu_unit i; rw [h, norm_zero] at this; exact zero_ne_one this
  have happr : ∀ i, ∃ a : ℕ, ‖(a : ℚ_[P i]) - w i / (u i : ℚ_[P i])‖ < ε := fun i =>
    exists_nat_near (by rw [norm_div, hu_unit i, div_one]; exact hw i) hε
  choose a ha using happr
  refine ⟨∑ j, u j * a j, fun i => ?_⟩
  have hsum : ((∑ j, u j * a j : ℕ) : ℚ_[P i]) - w i =
      (u i : ℚ_[P i]) * ((a i : ℚ_[P i]) - w i / (u i : ℚ_[P i])) +
        ∑ j ∈ Finset.univ.erase i, ((u j * a j : ℕ) : ℚ_[P i]) := by
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_sub,
      mul_div_cancel₀ _ (hu_ne i)]
    push_cast
    ring
  rw [hsum]
  have hfirst : ‖(u i : ℚ_[P i]) * ((a i : ℚ_[P i]) - w i / (u i : ℚ_[P i]))‖ < ε := by
    rw [norm_mul, hu_unit i, one_mul]; exact ha i
  have hrest : ‖∑ j ∈ Finset.univ.erase i, ((u j * a j : ℕ) : ℚ_[P i])‖ ≤ (1 / 2 : ℝ) ^ e := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
    rw [Nat.cast_mul, norm_mul]
    calc ‖((u j : ℕ) : ℚ_[P i])‖ * ‖((a j : ℕ) : ℚ_[P i])‖ ≤ (1 / 2 : ℝ) ^ e * 1 :=
          mul_le_mul (hu_small i j (Finset.ne_of_mem_erase hj).symm) (norm_natCast_le_one' _)
            (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ e := mul_one _
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt hfirst (lt_of_le_of_lt hrest he))

/-- Weak approximation of integral vectors. -/
theorem exists_intVec_near_all (hinj : Function.Injective P) {n : ℕ}
    (w : (i : Fin m) → Fin n → ℚ_[P i]) (hw : ∀ i, ‖w i‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin n → ℤ, ∀ i, ‖(fun k => (v k : ℚ_[P i])) - w i‖ < ε := by
  have h : ∀ k : Fin n, ∃ a : ℕ, ∀ i, ‖(a : ℚ_[P i]) - w i k‖ < ε := fun k =>
    exists_nat_near_all P hinj (fun i => w i k) (fun i => (norm_le_pi_norm (w i) k).trans (hw i)) hε
  choose a ha using h
  refine ⟨fun k => (a k : ℤ), fun i => (pi_norm_lt_iff hε).2 fun k => ?_⟩
  simpa using ha k i

end Foundations.Spectral.PadicApprox
