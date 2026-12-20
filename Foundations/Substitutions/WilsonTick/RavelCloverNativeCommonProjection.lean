import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonWeight

/-! # Coherent sums of tails in a common gain band -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]

variable {D m : ℕ} {r : Fin D → ℝ} {u : I → Fin D → ℝ} {K : I → I → ℕ → ℝ}

def band (r a : Fin D → ℝ) (S : Finset (Fin D)) (j : ℕ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun p => if p ∈ S then a p * Real.sqrt (r p ^ j) else 0)

theorem band_square (hr : ∀ p, 0 ≤ r p) (a : Fin D → ℝ)
    (S : Finset (Fin D)) (j : ℕ) :
    ‖band r a S j‖^2 = ∑ p ∈ S, a p ^ 2 * r p ^ j := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,← Finset.sum_filter_of_ne (p := fun i => i ∈ S)]
  · simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Real.inner_apply,← sq]
    simp only [band,WithLp.ofLp_toLp,if_pos hp,mul_pow,Real.sq_sqrt (pow_nonneg (hr p) _)]
  · intro p _ ne
    by_contra out
    exact ne (by simp [band,out])

omit [Fintype I] in
theorem Resolves.band_inner (q : Resolves K m r u) (i j : I) {k : ℕ}
    (hk : k+1 ≤ 2*m) :
    ⟪band r (u i) Finset.univ k,band r (u j) Finset.univ k⟫_ℝ = K i j k := by
  rw [PiLp.inner_apply,q.2 i j k hk]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.inner_apply]
  simp only [band,WithLp.ofLp_toLp,Finset.mem_univ,if_true]
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (pow_nonneg (q.1 p) _)]

open scoped Classical in
theorem Resolves.coherent (q : Resolves K m r u) {s B : ℝ} (sp : 0 < s)
    (v : I → ℝ) {a b : ℕ} (h : a+b+1 ≤ 2*m)
    (small : ∀ i, v i ≠ 0 → K i i (a+b) ≤ B) :
    let S := Finset.univ.filter (fun p => s < r p)
    ‖∑ i, v i • band r (u i) S b‖ ≤
      (∑ i, |v i|) * Real.sqrt (B/s^a) := by
  intro S
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs]
  by_cases z : v i = 0
  · simp [z]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [band_square q.1,le_div_iff₀' (pow_pos sp _)]
  exact (q.filter_bound i sp.le h).trans (small i z)

open scoped Classical in
theorem Resolves.rejection (q : Resolves K m r u) (y : I)
    {s B : ℝ} (sp : 0 < s) (v : I → ℝ)
    {a j : ℕ} (h : a+(j+1)+1 ≤ 2*m)
    (large : 2*s*K y y j < K y y (j+1))
    (small : ∀ i, v i ≠ 0 → K i i (a+(j+1)) ≤ B) :
    let S := Finset.univ.filter (fun p => s < r p)
    Real.sqrt (K y y (j+1)/2) <
      ‖band r (u y) S (j+1) - ∑ i, v i • band r (u i) S (j+1)‖ +
        (∑ i, |v i|) * Real.sqrt (B/s^a) := by
  intro S
  have z : K y y (j+1) / 2 < ‖band r (u y) S (j+1)‖^2 := by
    rw [band_square q.1]
    exact q.heavy y sp.le (by omega) large
  have pos : 0 ≤ K y y (j+1) := by
    rw [q.diagonal y (by omega : j+1+1 ≤ 2*m)]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg (q.1 i) _)
  have low := (Real.sqrt_lt (div_nonneg pos (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _)).mpr z
  apply low.trans_le
  exact (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl (q.coherent sp v h small))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
