import Mathlib

/-!
# Summable operator decay from pointwise decay

For a linear map `F` of `A → ℝ` (sup norm) whose iterates tend to `0` on every vector, the numbers
`s k = Σ_a ‖Fᵏ eₐ‖` tend to `0`, satisfy `‖Fᵏ x‖ ≤ s k * ‖x‖`, and are summable:
`Σ_{j<N} s j ≤ 2 Σ_{j<m} s j` for all `N`, where `m` is any index with `s m ≤ 1/2`.
-/

namespace Foundations.Spectral.LinearDecay

open Filter Topology Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- `Σ_a ‖Fᵏ eₐ‖`. -/
noncomputable def opSum (F : (A → ℝ) →ₗ[ℝ] (A → ℝ)) (k : ℕ) : ℝ :=
  ∑ a, ‖(⇑F)^[k] (Pi.single a 1)‖

theorem opSum_nonneg (F : (A → ℝ) →ₗ[ℝ] (A → ℝ)) (k : ℕ) : 0 ≤ opSum F k :=
  Finset.sum_nonneg (fun a _ => norm_nonneg _)

theorem iterate_linear (F : (A → ℝ) →ₗ[ℝ] (A → ℝ)) (k : ℕ) :
    (⇑F)^[k] = ⇑(F ^ k) := by
  funext x
  exact (Module.End.pow_apply F k x).symm

theorem norm_iterate_le (F : (A → ℝ) →ₗ[ℝ] (A → ℝ)) (k : ℕ) (x : A → ℝ) :
    ‖(⇑F)^[k] x‖ ≤ opSum F k * ‖x‖ := by
  rw [iterate_linear]
  have hx : x = ∑ a, x a • (Pi.single a (1 : ℝ) : A → ℝ) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  unfold opSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [map_smul, norm_smul, ← iterate_linear]
  have : ‖x a‖ ≤ ‖x‖ := norm_le_pi_norm x a
  calc ‖x a‖ * ‖(⇑F)^[k] (Pi.single a 1)‖ ≤ ‖x‖ * ‖(⇑F)^[k] (Pi.single a 1)‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = ‖(⇑F)^[k] (Pi.single a 1)‖ * ‖x‖ := by ring

theorem opSum_tendsto (F : (A → ℝ) →ₗ[ℝ] (A → ℝ))
    (h : ∀ x, Tendsto (fun k => (⇑F)^[k] x) atTop (𝓝 0)) :
    Tendsto (fun k => opSum F k) atTop (𝓝 0) := by
  unfold opSum
  have hterm : ∀ a ∈ (Finset.univ : Finset A),
      Tendsto (fun k => ‖(⇑F)^[k] (Pi.single a (1 : ℝ) : A → ℝ)‖) atTop (𝓝 0) := by
    intro a _
    simpa using (h (Pi.single a 1)).norm
  simpa using tendsto_finsetSum Finset.univ hterm

theorem opSum_add (F : (A → ℝ) →ₗ[ℝ] (A → ℝ)) (j m : ℕ) (hm : opSum F m ≤ 1 / 2) :
    opSum F (j + m) ≤ opSum F j / 2 := by
  unfold opSum at *
  have h : ∀ a, ‖(⇑F)^[j + m] (Pi.single a (1 : ℝ) : A → ℝ)‖ ≤
      (1 / 2) * ‖(⇑F)^[j] (Pi.single a (1 : ℝ) : A → ℝ)‖ := by
    intro a
    rw [add_comm j m, Function.iterate_add_apply]
    have := norm_iterate_le F m ((⇑F)^[j] (Pi.single a (1 : ℝ) : A → ℝ))
    unfold opSum at this
    calc ‖(⇑F)^[m] ((⇑F)^[j] (Pi.single a 1))‖ ≤
          (∑ b, ‖(⇑F)^[m] (Pi.single b (1 : ℝ) : A → ℝ)‖) * ‖(⇑F)^[j] (Pi.single a 1)‖ := this
      _ ≤ (1 / 2) * ‖(⇑F)^[j] (Pi.single a 1)‖ :=
          mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  calc ∑ a, ‖(⇑F)^[j + m] (Pi.single a (1 : ℝ) : A → ℝ)‖
      ≤ ∑ a, (1 / 2) * ‖(⇑F)^[j] (Pi.single a (1 : ℝ) : A → ℝ)‖ :=
        Finset.sum_le_sum (fun a _ => h a)
    _ = (∑ a, ‖(⇑F)^[j] (Pi.single a (1 : ℝ) : A → ℝ)‖) / 2 := by
        rw [← Finset.mul_sum]; ring

/-- **Summability**: `Σ_{j<N} s j ≤ 2 Σ_{j<m} s j` for every `N`. -/
theorem opSum_partial_le (F : (A → ℝ) →ₗ[ℝ] (A → ℝ)) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : opSum F m ≤ 1 / 2) :
    ∀ N, ∑ j ∈ Finset.range N, opSum F j ≤ 2 * ∑ j ∈ Finset.range m, opSum F j := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N ≤ m
    · have hsub : Finset.range N ⊆ Finset.range m := Finset.range_subset_range.2 hN
      have h1 : ∑ j ∈ Finset.range N, opSum F j ≤ ∑ j ∈ Finset.range m, opSum F j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => opSum_nonneg F j)
      have h2 : 0 ≤ ∑ j ∈ Finset.range m, opSum F j :=
        Finset.sum_nonneg (fun j _ => opSum_nonneg F j)
      linarith
    · obtain ⟨N', rfl⟩ : ∃ N', N = m + N' := ⟨N - m, by omega⟩
      rw [Finset.sum_range_add]
      have hih := ih N' (by omega)
      have hstep : ∑ j ∈ Finset.range N', opSum F (m + j) ≤
          (∑ j ∈ Finset.range N', opSum F j) / 2 := by
        calc ∑ j ∈ Finset.range N', opSum F (m + j)
            ≤ ∑ j ∈ Finset.range N', opSum F j / 2 :=
              Finset.sum_le_sum (fun j _ => by
                have := opSum_add F j m hm
                rwa [add_comm] at this)
          _ = (∑ j ∈ Finset.range N', opSum F j) / 2 := by rw [← Finset.sum_div]
      linarith

/-- Existence of a good index and a uniform bound. -/
theorem exists_summable_bound (F : (A → ℝ) →ₗ[ℝ] (A → ℝ))
    (h : ∀ x, Tendsto (fun k => (⇑F)^[k] x) atTop (𝓝 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ N, ∑ j ∈ Finset.range N, opSum F j ≤ R := by
  have ht := opSum_tendsto F h
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 ht) (1 / 2) (by norm_num)
  have hmM := hM (M + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (opSum_nonneg F _)] at hmM
  refine ⟨2 * ∑ j ∈ Finset.range (M + 1), opSum F j, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => opSum_nonneg F j))
  · exact opSum_partial_le F (M + 1) (by omega) hmM.le

end Foundations.Spectral.LinearDecay

#print axioms Foundations.Spectral.LinearDecay.exists_summable_bound
