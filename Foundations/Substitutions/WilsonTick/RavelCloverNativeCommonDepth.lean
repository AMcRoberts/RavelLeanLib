import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonEscape

/-! # Uniform one-step control of a coherent sum with an arbitrarily small absolute remainder -/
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

theorem Resolves.sum_cap (q : Resolves K m r u) {j : ℕ} (ht : j+1 ≤ 2*m) {B : ℝ} (bp : 0 ≤ B)
    (v : I → ℝ) (bd : ∀ i, v i ≠ 0 → K i i j ≤ B) :
    quadratic K v j ≤ B * (∑ i, |v i|)^2 := by
  let f := fun i => band r (u i) Finset.univ j
  have val (i) (h : v i ≠ 0) : ‖f i‖ ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq]
    exact (q.band_inner _ _ ht).trans_le (bd i h)
  have upper : ‖∑ i, v i • f i‖ ≤ Real.sqrt B * ∑ i, |v i| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases z : v i = 0
    · simp [z]
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (val i z) (abs_nonneg _)
  have eq : quadratic K v j = ‖∑ i, v i • f i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change _ = ⟪combine f v,combine f v⟫_ℝ
    rw [combine_inner]
    unfold quadratic f
    simp_rw [q.band_inner _ _ ht]
  rw [eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) upper 2).trans_eq (by rw [mul_pow,Real.sq_sqrt bp])


theorem Resolves.sum_step (q : Resolves K m r u) (v : I → ℝ) {L : ℝ} (lp : 0 < L)
    {k : ℕ} (hk : k+2 ≤ 2*m) :
    quadratic K v 1 ≤ L*quadratic K v 0 + quadratic K v (k+1)/L^k := by
  rw [q.quadratic_eq v (j := 1) (by omega),q.quadratic_eq v (j := 0) (by omega),
    q.quadratic_eq v (j := k+1) hk]
  simp only [pow_one,pow_zero,mul_one,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have rp := q.1 i
  rcases le_total (r i) L with h|h
  · exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
      ((mul_comm _ _).trans_le (le_add_of_nonneg_right (by positivity)))
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (pow_pos lp _),pow_succ' (r i) k,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le h k)
      (mul_nonneg (sq_nonneg _) rp)

def budgetDepth (n s : ℕ) := 8*(n+1)+s

theorem Resolves.mesh_step (q : Resolves K m r u) (v : I → ℝ)
    {d : ℝ} (dp : 0 < d) {n s : ℕ} (hk : budgetDepth n s + 2 ≤ 2*m)
    (h : ∀ i, K i i (budgetDepth n s+1) ≤ (d^8)^(budgetDepth n s+1+n)) :
    quadratic K v 1 ≤ d^9 * quadratic K v 0 + (∑ i, |v i|)^2 / d^s := by
  let k := budgetDepth n s
  have e := q.sum_step v (by positivity : 0 < d^9) hk
  refine e.trans (add_le_add le_rfl ?_)
  have bound := q.sum_cap hk (by positivity : 0 ≤ (d^8)^(k+1+n)) v (fun i _ => h i)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right bound (pow_pos dp _).le).trans_eq ?_
  rw [mul_comm ((d^8)^_),mul_assoc,← pow_mul,← pow_add,← pow_mul]
  have e' : 8*(k+1+n)+s = 9*budgetDepth n s := by unfold k budgetDepth; omega
  rw [e']

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
