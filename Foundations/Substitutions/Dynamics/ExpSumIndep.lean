import Mathlib

/-! # Exponential sums determine their nonzero bases

REDUCTION_THEOREM.md, Proposition 8, eigenvalue step: if the power sums of a multiset `E` (the eigenvalues of `M_std`)
agree for all `n ≥ 1` with an exponential sum over a finite set `Λ` (exterior products, roots of unity, boundary
eigenvalues), then every nonzero element of `E` lies in `Λ`. The engine is Vandermonde independence of geometric
sequences with distinct nonzero ratios. -/

namespace Foundations.Substitutions.Dynamics.ExpSumIndep

open Finset

variable {K : Type*} [Field K] [DecidableEq K]

/-- Geometric sequences with distinct nonzero ratios are linearly independent on `n ≥ 1`. -/
theorem coeff_eq_zero_of_forall_sum_pow (s : Finset K) (hs : (0 : K) ∉ s) (a : K → K)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ x ∈ s, a x * x ^ n = 0) : ∀ x ∈ s, a x = 0 := by
  classical
  let e := s.equivFin
  let f : Fin s.card → K := fun i => (e.symm i : K)
  have hf : Function.Injective f := fun i j hij => e.symm.injective (Subtype.ext hij)
  let v : Fin s.card → K := fun j => a (f j) * f j
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    have := h ((i : ℕ) + 1) (by omega)
    rw [← this, ← s.sum_coe_sort]
    rw [← e.symm.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    simp only [v, f, pow_succ]
    ring
  intro x hx
  have hv' := congrFun hv (e ⟨x, hx⟩)
  simp only [v, f, Equiv.symm_apply_apply, Pi.zero_apply] at hv'
  rcases mul_eq_zero.1 hv' with h0 | h0
  · exact h0
  · exact absurd (h0 ▸ hx) hs

/-- **Proposition 8, eigenvalue step.** If `Σ_{μ ∈ E} μⁿ = Σ_{λ ∈ Λ} c λ · λⁿ` for every `n ≥ 1` in characteristic zero,
then every nonzero `μ ∈ E` belongs to `Λ`. -/
theorem mem_of_powerSums_eq [CharZero K] (E : Multiset K) (Λ : Finset K) (c : K → K)
    (h : ∀ n : ℕ, 1 ≤ n → (E.map (· ^ n)).sum = ∑ λ ∈ Λ, c λ * λ ^ n) :
    ∀ μ ∈ E, μ ≠ 0 → μ ∈ Λ := by
  classical
  intro μ hμ hμ0
  by_contra hnot
  -- combine over the finite support s = (E.toFinset ∪ Λ) \ {0}
  let s : Finset K := (E.toFinset ∪ Λ).erase 0
  let a : K → K := fun x => (E.count x : K) - (if x ∈ Λ then c x else 0)
  have hs : (0 : K) ∉ s := by simp [s]
  have hsum : ∀ n : ℕ, 1 ≤ n → ∑ x ∈ s, a x * x ^ n = 0 := by
    intro n hn
    have hE : (E.map (· ^ n)).sum = ∑ x ∈ s, (E.count x : K) * x ^ n := by
      rw [Multiset.sum_map_eq_sum_count_mul_of_subset (s := E.toFinset ∪ Λ)]
      · rw [← Finset.sum_erase_add _ _ (show (0 : K) ∈ E.toFinset ∪ Λ ∨ True from Or.inr trivial).elim
            (fun h => h) (fun _ => by
              by_cases h0 : (0 : K) ∈ E.toFinset ∪ Λ
              · exact h0
              · exact absurd h0 h0)]
        sorry
      · intro x hx; simp [Multiset.mem_toFinset.1 hx]
    sorry
  have := coeff_eq_zero_of_forall_sum_pow s hs a hsum μ (by simp [s, hμ0, Multiset.mem_toFinset.2 hμ])
  simp only [a, if_neg hnot, sub_zero, Nat.cast_eq_zero] at this
  exact (Multiset.count_ne_zero.2 hμ) this

end Foundations.Substitutions.Dynamics.ExpSumIndep
