import Mathlib
import Foundations.Spectral.ReplicaCluster

/-! Observable moments and the linear space of indefinitely preserved distinctions. -/

namespace Foundations.Spectral.PersistentCarrier

open scoped BigOperators

section Linear

variable {H E : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup E] [Module ℝ E]

/-- A direction is retained if every read on its actual forward history is zero. -/
def carrier (P : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] E) : Submodule ℝ H :=
  ⨅ j : ℕ, LinearMap.ker (Q.comp (P ^ j))

theorem mem_carrier (P : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] E) (x : H) :
    x ∈ carrier P Q ↔ ∀ j : ℕ, Q ((P ^ j) x) = 0 := by
  simp [carrier]

theorem carrier_invariant (P : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] E) {x : H}
    (hx : x ∈ carrier P Q) : P x ∈ carrier P Q := by
  rw [mem_carrier] at hx ⊢
  intro j
  simpa only [pow_succ, Module.End.mul_apply] using hx (j + 1)

/-- Every invariant invisible subspace is contained in the carrier. -/
theorem le_carrier (P : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] E)
    (S : Submodule ℝ H) (invariant : ∀ x ∈ S, P x ∈ S)
    (silent : ∀ x ∈ S, Q x = 0) : S ≤ carrier P Q := by
  intro x hx
  rw [mem_carrier]
  intro j
  apply silent
  induction j with
  | zero => simpa using hx
  | succ j ih => simpa only [pow_succ', Module.End.mul_apply] using invariant _ ih

end Linear

section MomentSpan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual transported comparison moments span the directions visible
to the hierarchy of cuts. -/
def momentSpan (P : H →ₗ[ℝ] H) (probes : Set H) : Submodule ℝ H :=
  Submodule.span ℝ {y | ∃ j : ℕ, ∃ b ∈ probes, y = (P ^ j) b}

theorem mem_moment_perp (P : H →ₗ[ℝ] H) (probes : Set H) (x : H) :
    x ∈ (momentSpan P probes)ᗮ ↔ ∀ j : ℕ, ∀ b ∈ probes, inner ℝ ((P ^ j) b) x = 0 := by
  constructor
  · intro hx j b hb
    exact ((momentSpan P probes).mem_orthogonal x).mp hx _ (Submodule.subset_span ⟨j, b, hb, rfl⟩)
  · intro hx
    refine ((momentSpan P probes).mem_orthogonal x).mpr fun y hy => ?_
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, b, hb, rfl⟩ := hy
      exact hx j b hb
    | zero => simp
    | add y z _ _ ihy ihz => simp [inner_add_left, ihy, ihz]
    | smul a y _ ih => simp [real_inner_smul_left, ih]

/-- When the observation moments are read against all probes in the
observation space, their transported span has exactly the carrier as
its orthogonal complement. -/
theorem carrier_eq_moment_perp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] E) (probe : E → H)
    (symm : ∀ u v, inner ℝ (P u) v = inner ℝ u (P v))
    (read : ∀ e x, inner ℝ (probe e) x = inner ℝ e (Q x)) :
    carrier P Q = (momentSpan P (Set.range probe))ᗮ := by
  have pw (j : ℕ) (b x : H) : inner ℝ ((P ^ j) b) x = inner ℝ b ((P ^ j) x) := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      have h₁ : (P ^ (j + 1)) b = P ((P ^ j) b) := by rw [pow_succ', Module.End.mul_apply]
      have h₂ : (P ^ (j + 1)) x = (P ^ j) (P x) := by rw [pow_succ, Module.End.mul_apply]
      rw [h₁, h₂, symm, ih]
  ext x
  rw [mem_carrier, mem_moment_perp]
  constructor
  · rintro h j _ ⟨e, rfl⟩
    rw [pw, read, h, inner_zero_right]
  · intro h j
    let z := Q ((P ^ j) x)
    have hz := h j (probe z) (Set.mem_range_self z)
    rw [pw, read] at hz
    change inner ℝ z z = 0 at hz
    exact inner_self_eq_zero.mp hz

end MomentSpan

section Loss

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (P : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] E)
variable (balance : ∀ x, ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 = ‖x‖ ^ 2)
include balance

/-- Exact accounting at all cuts. -/
theorem total_observed_loss (x : H) (K : ℕ) :
    ‖(P ^ K) x‖ ^ 2 + ∑ j ∈ Finset.range K, ‖Q ((P ^ j) x)‖ ^ 2 = ‖x‖ ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have step : (P ^ (K + 1)) x = P ((P ^ K) x) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [Finset.sum_range_succ, step]
    linarith only [balance ((P ^ K) x), ih]

/-- Conservation produces the actual invariant linear carrier, using the
loss measured at each cut. The reverse implication is exact as well. -/
theorem conserve_iff_carrier (x : H) :
    (∀ j : ℕ, ‖(P ^ j) x‖ ^ 2 = ‖x‖ ^ 2) ↔ x ∈ carrier P Q := by
  rw [mem_carrier]
  constructor
  · intro h j
    have hh := balance ((P ^ j) x)
    have hs := h (j + 1)
    have step : (P ^ (j + 1)) x = P ((P ^ j) x) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [step] at hs
    have hzero : ‖Q ((P ^ j) x)‖ ^ 2 = 0 := by linarith only [hh, h j, hs]
    rw [pow_two, mul_self_eq_zero] at hzero
    exact norm_eq_zero.mp hzero
  · intro h j
    have hl := total_observed_loss P Q balance x j
    simpa [h] using hl

/-- A finite sequence of observations that reconstructs a fraction of
every direction yields a block gap at precisely that scale. -/
theorem block_gap_of_observed_fraction (K : ℕ) {δ : ℝ}
    (coverage : ∀ x, δ * ‖x‖ ^ 2 ≤ ∑ j ∈ Finset.range K, ‖Q ((P ^ j) x)‖ ^ 2)
    (x : H) : ‖(P ^ K) x‖ ^ 2 ≤ (1 - δ) * ‖x‖ ^ 2 := by
  linear_combination total_observed_loss P Q balance x K + coverage x

end Loss

section ProbeEnergy

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The transported comparison weights share one budget across all
cuts. A repeated probe occurrence spends its squared weight. -/
theorem transported_probe_budget (P : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] E)
    (balance : ∀ x, ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 = ‖x‖ ^ 2)
    (x : H) (e : ℕ → E) (N : ℕ) :
    (∑ j ∈ Finset.range N, inner ℝ (e j) (Q ((P ^ j) x))) ^ 2 ≤
      (∑ j ∈ Finset.range N, ‖e j‖ ^ 2) * (‖x‖ ^ 2 - ‖(P ^ N) x‖ ^ 2) := by
  have total := total_observed_loss P Q balance x N
  have eq : ‖x‖ ^ 2 - ‖(P ^ N) x‖ ^ 2 =
      ∑ j ∈ Finset.range N, ‖Q ((P ^ j) x)‖ ^ 2 := by linarith only [total]
  rw [eq]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => sq_nonneg _
  · exact fun _ _ => sq_nonneg _
  · intro j _
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (e j) (Q ((P ^ j) x))) 2
    simpa only [sq_abs, mul_pow] using h

/-- A finite family of realized comparisons can force positive loss
through a reconstruction estimate, with no use of uniform pair counts. -/
theorem gap_from_probe_synthesis (P : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] E)
    (balance : ∀ x, ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 = ‖x‖ ^ 2)
    (x : H) (hx : ‖x‖ = 1) (e : ℕ → E) (N : ℕ) {C σ : ℝ}
    (hC : 0 < C) (hσ : 0 ≤ σ)
    (load : (∑ j ∈ Finset.range N, ‖e j‖ ^ 2) ≤ C)
    (signal : σ ≤ ∑ j ∈ Finset.range N, inner ℝ (e j) (Q ((P ^ j) x))) :
    ‖(P ^ N) x‖ ^ 2 ≤ 1 - σ ^ 2 / C := by
  have h := transported_probe_budget P Q balance x e N
  have loss0 : 0 ≤ ‖x‖ ^ 2 - ‖(P ^ N) x‖ ^ 2 := by
    have total := total_observed_loss P Q balance x N
    linarith only [total, Finset.sum_nonneg (s := Finset.range N)
      (fun j _ => sq_nonneg ‖Q ((P ^ j) x)‖)]
  have gain := (pow_le_pow_left₀ hσ signal 2).trans
    (h.trans (mul_le_mul_of_nonneg_right load loss0))
  rw [hx, one_pow] at gain
  have hbound : σ ^ 2 / C ≤ 1 - ‖(P ^ N) x‖ ^ 2 :=
    (div_le_iff₀ hC).mpr (by simpa only [mul_comm (1 - ‖(P ^ N) x‖ ^ 2) C] using gain)
  linarith only [hbound]

end ProbeEnergy

section Approximate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At any chosen time block the loss gives a direct estimate of the
linear equation obeyed by a nearly conserved direction. -/
theorem defect_of_near_conservation (P : H →ₗ[ℝ] H)
    (symmetric : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (contract : ∀ x, ‖P x‖ ≤ ‖x‖) (x : H) :
    ‖x - P (P x)‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
  have hc : ‖P (P x)‖ ^ 2 ≤ ‖P x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (contract _) 2
  have h := norm_sub_sq_real x (P (P x))
  rw [← symmetric, real_inner_self_eq_norm_sq] at h
  linarith only [h, hc]

/-- Physical comparison probes see an almost conserved direction only
through its loss. Probe-dependent constants are allowed. -/
theorem moment_of_defect (P : H →ₗ[ℝ] H)
    (symmetric : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (contract : ∀ x, ‖P x‖ ≤ ‖x‖) (x b : H) :
    (inner ℝ (b - P (P b)) x) ^ 2 ≤
      ‖b‖ ^ 2 * (‖x‖ ^ 2 - ‖P x‖ ^ 2) := by
  have eq : inner ℝ (b - P (P b)) x = inner ℝ b (x - P (P x)) := by
    rw [inner_sub_left, inner_sub_right, symmetric (P b) x, symmetric b (P x)]
  rw [eq]
  have hc := abs_real_inner_le_norm b (x - P (P x))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs, mul_pow] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left
    (defect_of_near_conservation P symmetric contract x) (sq_nonneg _))

/-- A bounded primitive that reconstructs a direction with relative error
less than one excludes that direction from the nearly conserved sector. -/
theorem gap_of_approximate_primitive (P : H →ₗ[ℝ] H)
    (symmetric : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (contract : ∀ x, ‖P x‖ ≤ ‖x‖) (x b : H) {C ε : ℝ}
    (hC : 0 < C) (hε : ε < 1)
    (primitive : ‖b‖ ≤ C * ‖x‖)
    (error : ‖x - (b - P (P b))‖ ≤ ε * ‖x‖) :
    ((1 - ε) / C) ^ 2 * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
  by_cases hx : x = 0
  · subst x
    simp
  have hx' := norm_pos_iff.mpr hx
  have loss0 : 0 ≤ ‖x‖ ^ 2 - ‖P x‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (contract x) 2)
  let z := b - P (P b)
  have cap : inner ℝ (x - z) x ≤ ε * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖x - z‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (ε * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right error (norm_nonneg _)
      _ = _ := by ring
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at cap
  have low : (1 - ε) * ‖x‖ ^ 2 ≤ inner ℝ z x := by linarith only [cap]
  have lhs := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hε.le) (sq_nonneg _)) low 2
  have hsq := pow_le_pow_left₀ (norm_nonneg _) primitive 2
  have gain : ((1 - ε) * ‖x‖ ^ 2) ^ 2 ≤ (C * ‖x‖) ^ 2 * (‖x‖ ^ 2 - ‖P x‖ ^ 2) :=
    (lhs.trans (moment_of_defect P symmetric contract x b)).trans
      (mul_le_mul_of_nonneg_right hsq loss0)
  have hp : 0 < (C * ‖x‖) ^ 2 := sq_pos_of_pos (mul_pos hC hx')
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ((1 - ε) * ‖x‖ ^ 2) ^ 2 := by field_simp [hC.ne']
    _ ≤ _ := by simpa only [mul_comm (‖x‖ ^ 2 - ‖P x‖ ^ 2)] using gain

/-- If a family of physical-time blocks has no uniform loss, then a
normalized direction can evade every bounded defect probe at once.
This quantifies the carrier obstruction across different block types. -/
theorem approximate_carrier_of_no_uniform_gap {ι : Type*} (P : ι → H →ₗ[ℝ] H)
    (symm : ∀ i x y, inner ℝ (P i x) y = inner ℝ x (P i y))
    (contract : ∀ i x, ‖P i x‖ ≤ ‖x‖)
    (missing : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ i x, ‖x‖ = 1 → ‖P i x‖ ^ 2 ≤ 1 - δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i x, ‖x‖ = 1 ∧ ‖x - P i (P i x)‖ ^ 2 < ε ∧
      ∀ b, (inner ℝ (b - P i (P i b)) x) ^ 2 ≤ ‖b‖ ^ 2 * ε := by
  have fail : ∃ i x, ‖x‖ = 1 ∧ 1 - ε < ‖P i x‖ ^ 2 := by
    by_contra! h
    exact missing ⟨ε, hε, h⟩
  obtain ⟨i, x, hx, hs⟩ := fail
  have less : ‖x‖ ^ 2 - ‖P i x‖ ^ 2 < ε := by
    rw [hx, one_pow]
    linarith only [hs]
  exact ⟨i, x, hx, (defect_of_near_conservation (P i) (symm i) (contract i) x).trans_lt less,
    fun b => (moment_of_defect (P i) (symm i) (contract i) x b).trans
      (mul_le_mul_of_nonneg_left less.le (sq_nonneg _))⟩

/-- A common long-time rate on a dense physical test domain bounds the
whole transfer. Every test may have its own long-time prefactor. -/
theorem norm_bound_from_dense_decay (P : H →L[ℝ] H)
    (symmetric : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    {S : Set H} (dense : Dense S) {r : ℝ} (hr : 0 ≤ r)
    (decay : ∀ x ∈ S, ∃ C : ℝ, ∀ n : ℕ, ‖(P^[n]) x‖ ^ 2 ≤ C * (r ^ 2) ^ n)
    (x : H) : ‖P x‖ ≤ r * ‖x‖ := by
  let good := {y : H | ‖P y‖ ≤ r * ‖y‖}
  have closed : IsClosed good := isClosed_le P.continuous.norm (continuous_const.mul continuous_norm)
  have sub : S ⊆ good := by
    intro y hy
    by_cases hzero : y = 0
    · simp [good, hzero]
    · obtain ⟨C, hC⟩ := decay y hy
      exact ReplicaCluster.first_step_of_symmetric_decay P symmetric y hr hzero hC
  exact (closure_minimal sub closed) (dense x)

end Approximate

end Foundations.Spectral.PersistentCarrier
