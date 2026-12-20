import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonProjection

/-! # A spectral estimate from pre-insertion error and the far endpoint -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]

variable {D m : ℕ} {r : Fin D → ℝ} {u : I → Fin D → ℝ} {K : I → I → ℕ → ℝ}

/-- The quadratic cost can be evaluated from the untransformed cross moments. -/
def quadratic (K : I → I → ℕ → ℝ) (v : I → ℝ) (j : ℕ) :=
  ∑ i, ∑ l, v i * (K i l j * v l)

def coeff (u : I → Fin D → ℝ) (v : I → ℝ) (p : Fin D) := ∑ i, v i * u i p

theorem Resolves.quadratic_eq (q : Resolves K m r u) (v : I → ℝ)
    {j : ℕ} (hj : j+1 ≤ 2*m) :
    quadratic K v j = ∑ p, coeff u v p ^ 2 * r p^j := by
  unfold quadratic coeff
  simp_rw [q.2 _ _ _ hj]
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin D))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin D))]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
  ring

open scoped Classical in
def pointError (K : I → I → ℕ → ℝ) (y : I) (v : I → ℝ) :=
  quadratic K (Pi.single y 1 - v) 0

theorem Resolves.error_eq (q : Resolves K m r u) (hm : 1 ≤ m) (y : I) (v : I → ℝ) :
    pointError K y v = ∑ p, (u y p - coeff u v p)^2 := by
  classical
  rw [pointError,q.quadratic_eq _ (by omega : 0+1 ≤ 2*m)]
  simp [coeff,Pi.single_apply,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem Resolves.endpoint (q : Resolves K m r u) (y : I) (v : I → ℝ)
    {s : ℝ} (sp : 0 < s) {k : ℕ} (hk : k+2 ≤ 2*m) :
    K y y 1 ≤ 2 * quadratic K v 1 + 2*s*pointError K y v + K y y (k+1) / s^k := by
  rw [q.diagonal y (j := 1) (by omega),q.quadratic_eq v (j := 1) (by omega),
    q.error_eq (by omega),q.diagonal y (j := k+1) hk]
  simp only [pow_one,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have rp := q.1 p
  rcases le_total (r p) s with le|le
  · have e := mul_le_mul_of_nonneg_right le (sq_nonneg (u y p - coeff u v p))
    have t := mul_nonneg rp (sq_nonneg (u y p - 2 * coeff u v p))
    have h := div_nonneg (mul_nonneg (sq_nonneg (u y p)) (pow_nonneg rp (k+1))) (pow_pos sp k).le
    linarith only [e,t,h]
  · have h : u y p ^ 2 * r p ≤ u y p ^ 2 * r p ^ (k+1) / s^k := by
      apply (le_div_iff₀ (pow_pos sp k)).mpr
      rw [pow_succ' (r p) k,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le le _)
        (mul_nonneg (sq_nonneg _) rp)
    exact h.trans (le_add_of_nonneg_left (by positivity))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
