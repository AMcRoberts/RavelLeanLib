import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthControl

/-! # Summation by parts in the Wilson reflection norm -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open CloverSplit (nested nested_volume nested_mesh)
open scoped ENNReal

variable {N p : ℕ}

def variation (w : ℕ → ℝ) (n : ℕ) :=
  |w (n-1)| + ∑ j ∈ Finset.range (n-1), |w (j+1)-w j|

theorem abel_bound (f w : ℕ → ℝ) (i n : ℕ) {C : ℝ}
    (h : ∀ j ≤ n, |prefixSum f i j| ≤ C) :
    |∑ j ∈ Finset.range n, w j * f (i+j)| ≤ variation w n * C := by
  have eq := Finset.sum_range_by_parts w (fun j => f (i+j)) n
  simp only [smul_eq_mul] at eq
  rw [eq,variation,add_mul,Finset.sum_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h n le_rfl) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h (j+1) (by have := Finset.mem_range.mp hj; omega))
    (abs_nonneg _)

def smeared (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (X : ℕ → HalfRead g slope N p) (w : ℕ → ℝ) (i n : ℕ) (U : halfField g slope N p) :=
  (∑ j ∈ Finset.range n, w j * X (i+j) U) / ((N:ℝ)+2)

theorem smeared_cont {X : ℕ → HalfRead g slope N p}
    (cx : ∀ i, Continuous (X i)) (w : ℕ → ℝ) (i n : ℕ) :
    Continuous (smeared g slope N p X w i n) :=
  (continuous_finsetSum _ fun _ _ => (cx _).const_mul _).div_const _

theorem smeared_pair {X : ℕ → HalfRead g slope N p}
    (cx : ∀ i, Continuous (X i)) (w : ℕ → ℝ) (i n : ℕ) {Z : HalfRead g slope N p}
    (cz : Continuous Z) :
    pairing g slope N p (smeared g slope N p X w i n) Z =
      (∑ j ∈ Finset.range n, w j * pairing g slope N p (X (i+j)) Z) / ((N:ℝ)+2) := by
  have := law_prob g slope N p
  unfold pairing reflForm smeared
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul,mul_assoc]
  rw [integral_div,integral_finsetSum _ (fun j _ =>
    (reflForm_integrable _ (cx (i+j)) cz).const_mul (w j))]
  simp_rw [integral_const_mul]

theorem smeared_bound {X : ℕ → HalfRead g slope N p} {A : ℝ}
    (cx : ∀ i, Continuous (X i)) (bound : PrimitiveBound g slope N p X A)
    (w : ℕ → ℝ) {i n : ℕ} (fit : i+n ≤ N+2) (short : 8*n ≤ N+2)
    {Z : HalfRead g slope N p} (cz : Continuous Z) :
    |pairing g slope N p (smeared g slope N p X w i n) Z| ≤
      (2*A*variation w n) * Real.sqrt (cost g slope N p Z) := by
  rw [smeared_pair cx w i n cz,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)+2),
    div_le_iff₀ (by positivity)]
  exact (abel_bound (fun j => pairing g slope N p (X j) Z) w i n
    (fun j hj => bound i j (by omega) (by omega) Z cz)).trans_eq (by ring)

theorem smeared_energy (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p} {A : ℝ}
    (cx : ∀ i, Continuous (X i)) (bound : PrimitiveBound g slope N p X A)
    (w : ℕ → ℝ) {i n : ℕ} (fit : i+n ≤ N+2) (short : 8*n ≤ N+2) :
    cost g slope N p (smeared g slope N p X w i n) ≤ (2*A*variation w n)^2 := by
  let Y := smeared g slope N p X w i n
  have cy : Continuous Y := smeared_cont cx _ _ _
  have h := smeared_bound cx bound w fit short cy
  have nn : 0 ≤ cost g slope N p Y := pairing_nonneg hs _ _ cy
  change |cost g slope N p Y| ≤ _ * Real.sqrt (cost g slope N p Y) at h
  rw [abs_of_nonneg nn] at h
  rcases nn.eq_or_lt with z|pos
  · change cost g slope N p Y ≤ _
    rw [← z]
    exact sq_nonneg _
  have e := pow_le_pow_left₀ nn h 2
  rw [mul_pow,Real.sq_sqrt nn,pow_two] at e
  exact le_of_mul_le_mul_right e pos
end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
