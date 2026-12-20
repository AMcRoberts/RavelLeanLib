import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonColumn

/-! # Quantitative spectral comparison of distinct tail states -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]
variable {N p c d H m : ℕ} {x : Site (ravelLattice g slope N p)}
  {Y : I → Chain (ravelLattice g slope N p)}

variable {D : ℕ} {r : Fin D → ℝ} {u : I → Fin D → ℝ} {K : I → I → ℕ → ℝ}

omit [Fintype I] in
theorem Resolves.diagonal (q : Resolves K m r u) (i : I) {j : ℕ} (hj : j+1 ≤ 2*m) :
    K i i j = ∑ p, u i p ^ 2 * r p ^ j := by
  simp only [pow_two,q.2 i i j hj]

omit [Fintype I] in
theorem Resolves.filter_bound (q : Resolves K m r u) (i : I) {s : ℝ} (sp : 0 ≤ s)
    {a b : ℕ} (h : a+b+1 ≤ 2*m) :
    s^a * (∑ p ∈ Finset.univ.filter (fun p => s < r p), u i p ^ 2 * r p ^ b) ≤ K i i (a+b) := by
  rw [q.diagonal i h,Finset.mul_sum]
  refine le_trans (b := ∑ p ∈ Finset.univ.filter (fun p => s < r p),
    u i p ^ 2 * r p ^ (a+b)) (Finset.sum_le_sum fun p hp => ?_) ?_
  · have e := pow_le_pow_left₀ sp (Finset.mem_filter.mp hp).2.le a
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_right e (mul_nonneg (sq_nonneg _) (pow_nonneg (q.1 p) b))).trans_eq
      (by ring)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg (q.1 p) _)

omit [Fintype I] in
theorem Resolves.column (q : Resolves (columnKernel g slope N p c x Y) m r u)
    (hz : 0 < traceNormalization g slope N) (i : I) {j : ℕ} (hj : j+1 ≤ 2*m) :
    profile g slope N p c x (Y i) j = ∑ a, u i a ^ 2 * r a ^ j := by
  rw [← q.diagonal i hj,column_diag hz]

omit [Fintype I] in
theorem Resolves.heavy (q : Resolves K m r u) (i : I) {γ : ℝ} (gp : 0 ≤ γ)
    {j : ℕ} (hj : j+2 ≤ 2*m) (big : 2*γ*K i i j < K i i (j+1)) :
    K i i (j+1) / 2 <
      ∑ p ∈ Finset.univ.filter (fun p => γ < r p), u i p ^ 2 * r p ^ (j+1) := by
  have small : (∑ p ∈ Finset.univ.filter (fun p => ¬ γ < r p), u i p^2*r p^(j+1)) ≤
      K i i j * γ := by
    rw [q.diagonal i (by omega : j+1 ≤ 2*m),Finset.sum_mul]
    refine le_trans (b := ∑ p ∈ Finset.univ.filter (fun p => ¬ γ < r p),
        u i p^2 * r p^j * γ) (Finset.sum_le_sum fun p hp => ?_) ?_
    · rw [pow_succ (r p) j,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt (Finset.mem_filter.mp hp).2)
        (mul_nonneg (sq_nonneg _) (pow_nonneg (q.1 p) _))
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (q.1 p) _)) gp
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => γ < r p)
    (fun p => u i p^2*r p^(j+1))
  have eq := q.diagonal i (j := j+1) hj
  linarith only [small,big,split,eq]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
