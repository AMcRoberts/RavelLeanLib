import Mathlib

/-! # Perron–Frobenius subinvariance for non-closed components

REDUCTION_THEOREM.md, Lemma 3.3. For a nonnegative irreducible matrix `A`, a positive row vector `w` with
`w A = β w − R`, `R ≥ 0`, `R ≠ 0` (the overlap lengths of a non-closed strongly connected component, `R` = lengths of
children leaving the component), every complex eigenvalue of `A` has modulus `< β`. -/

namespace Foundations.Substitutions.Dynamics.Subinvariance

open Matrix Finset

variable {ι : Type*} [Fintype ι]

theorem norm_eigenvalue_lt (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hirr : ∀ S : Finset ι, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, 0 < A i j)
    (β : ℝ) (w R : ι → ℝ) (hw : ∀ i, 0 < w i) (hR : ∀ i, 0 ≤ R i) (hR' : ∃ i, 0 < R i)
    (heq : ∀ j, ∑ i, w i * A i j = β * w j - R j)
    (μ : ℂ) (v : ι → ℂ) (hv : v ≠ 0) (hev : ∀ i, ∑ j, (A i j : ℂ) * v j = μ * v i) : ‖μ‖ < β := by
  by_contra hcon
  push Not at hcon
  set a : ι → ℝ := fun i => ‖v i‖ with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => norm_nonneg _
  -- triangle inequality: ‖μ‖ a_i ≤ Σ_j A_ij a_j
  have htri : ∀ i, ‖μ‖ * a i ≤ ∑ j, A i j * a j := by
    intro i
    have h := congrArg norm (hev i)
    rw [norm_mul] at h
    rw [ha]; simp only
    rw [← h]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
  -- pair with w
  have hpair : ∑ i, w i * (∑ j, A i j * a j - ‖μ‖ * a i) = ∑ j, (β - ‖μ‖) * w j * a j - ∑ j, R j * a j := by
    have : ∑ i, w i * ∑ j, A i j * a j = ∑ j, (β * w j - R j) * a j := by
      calc ∑ i, w i * ∑ j, A i j * a j = ∑ i, ∑ j, w i * A i j * a j := by
            simp only [mul_sum, mul_assoc]
        _ = ∑ j, ∑ i, w i * A i j * a j := sum_comm
        _ = ∑ j, (∑ i, w i * A i j) * a j := by simp only [sum_mul]
        _ = ∑ j, (β * w j - R j) * a j := by simp only [heq]
    simp only [mul_sub, sum_sub_distrib, this]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => by ring
  have hterm : ∀ i, 0 ≤ w i * (∑ j, A i j * a j - ‖μ‖ * a i) :=
    fun i => mul_nonneg (hw i).le (sub_nonneg.2 (htri i))
  have hlhs : 0 ≤ ∑ i, w i * (∑ j, A i j * a j - ‖μ‖ * a i) := sum_nonneg fun i _ => hterm i
  have hrhs1 : ∑ j, (β - ‖μ‖) * w j * a j ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcon) (hw j).le) (ha0 j)
  have hRa : ∑ j, R j * a j = 0 := by
    have hnn : 0 ≤ ∑ j, R j * a j := sum_nonneg fun j _ => mul_nonneg (hR j) (ha0 j)
    linarith
  -- every pairing term vanishes, so A a = ‖μ‖ a
  have hsum0 : ∑ i, w i * (∑ j, A i j * a j - ‖μ‖ * a i) = 0 := by linarith
  have heig : ∀ i, ∑ j, A i j * a j = ‖μ‖ * a i := by
    intro i
    have := (sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 hsum0 i (mem_univ i)
    have h2 := (mul_eq_zero.1 this).resolve_left (hw i).ne'
    linarith
  -- the zero set of a is closed under successors, hence empty
  have hpos : ∀ i, 0 < a i := by
    by_contra hneg
    push Not at hneg
    obtain ⟨i₀, hi₀⟩ := hneg
    let Z : Finset ι := univ.filter fun i => a i = 0
    have hZne : Z.Nonempty := ⟨i₀, by simp [Z, le_antisymm hi₀ (ha0 i₀)]⟩
    have hZu : Z ≠ univ := by
      intro hZ
      apply hv
      funext i
      have : i ∈ Z := hZ ▸ mem_univ i
      simpa [Z, ha] using this
    obtain ⟨i, hi, j, hj, hAij⟩ := hirr Z hZne hZu
    have hai : a i = 0 := by simpa [Z] using hi
    have hzero : ∑ k, A i k * a k = 0 := by rw [heig i, hai, mul_zero]
    have hk := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hA i k) (ha0 k)).1 hzero j (mem_univ j)
    have haj : a j = 0 := (mul_eq_zero.1 hk).resolve_left hAij.ne'
    exact hj (by simp [Z, haj])
  obtain ⟨i₁, hi₁⟩ := hR'
  have : 0 < ∑ j, R j * a j :=
    lt_of_lt_of_le (mul_pos hi₁ (hpos i₁))
      (single_le_sum (f := fun j => R j * a j) (fun j _ => mul_nonneg (hR j) (ha0 j)) (mem_univ i₁))
  linarith

end Foundations.Substitutions.Dynamics.Subinvariance
