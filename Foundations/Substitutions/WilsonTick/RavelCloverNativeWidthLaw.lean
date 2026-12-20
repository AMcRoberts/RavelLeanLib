import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthTests

/-! # Two-sided signed bounds for nonfactorized time tests -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open CloverSplit (nested nested_volume nested_mesh)
open scoped ENNReal

variable {N p : ℕ}

def mixedVariation (w : ℕ → ℕ → ℝ) (n b : ℕ) :=
  variation (w (n-1)) b +
    ∑ a ∈ Finset.range (n-1), variation (fun l => w (a+1) l - w a l) b

def rectangle (F : ℕ → ℕ → ℝ) (n b : ℕ) :=
  ∑ a ∈ Finset.range n, ∑ j ∈ Finset.range b, F a j

theorem abel_rectangle {F : ℕ → ℕ → ℝ} {n b : ℕ} {C : ℝ}
    (h : ∀ i ≤ n, ∀ j ≤ b, |rectangle F i j| ≤ C) (w : ℕ → ℕ → ℝ) :
    |rectangle (fun i j => w i j * F i j) n b| ≤ mixedVariation w n b * C := by
  let S := fun i j => prefixSum (fun a => F a j) 0 i
  have one (i) (hi : i ≤ n) (v : ℕ → ℝ) :
      |∑ j ∈ Finset.range b, v j * S i j| ≤ variation v b * C := by
    have e (j) (hj : j ≤ b) : |prefixSum (S i) 0 j| ≤ C := by
      simp only [prefixSum,S,zero_add]
      rw [Finset.sum_comm]
      exact h i hi j hj
    simpa only [zero_add] using abel_bound (S i) v 0 b e
  have bycol (j : ℕ) : (∑ i ∈ Finset.range n, w i j * F i j) =
      w (n-1) j * S n j - ∑ i ∈ Finset.range (n-1), (w (i+1) j - w i j) * S (i+1) j := by
    simpa only [S,prefixSum,zero_add,smul_eq_mul] using
      Finset.sum_range_by_parts (fun i => w i j) (fun i => F i j) n
  unfold rectangle mixedVariation
  rw [Finset.sum_comm]
  simp_rw [bycol]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := Finset.range b) (t := Finset.range (n-1)),
    add_mul,Finset.sum_mul]
  refine (abs_sub _ _).trans (add_le_add (one _ le_rfl _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  exact one (i+1) (by have := Finset.mem_range.mp hi; omega) (fun j => w (i+1) j - w i j)

def rawSum (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (X : ℕ → HalfRead g slope N p) (i n : ℕ) : HalfRead g slope N p :=
  fun U => prefixSum (fun j => X j U) i n

theorem rawSum_cont {X : ℕ → HalfRead g slope N p} (cx : ∀ j, Continuous (X j)) (i n : ℕ) :
    Continuous (rawSum g slope N p X i n) := continuous_finsetSum (Finset.range n) fun j _ => cx (i+j)

theorem rawSum_pair {X : ℕ → HalfRead g slope N p} (cx : ∀ j, Continuous (X j))
    (i n : ℕ) {Z : HalfRead g slope N p} (cz : Continuous Z) :
    pairing g slope N p (rawSum g slope N p X i n) Z =
      prefixSum (fun a => pairing g slope N p (X a) Z) i n := by
  have := law_prob g slope N p
  unfold pairing rawSum reflForm prefixSum
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => reflForm_integrable _ (cx (i+j)) cz]

theorem rawSum_norm (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p}
    (cx : ∀ j, Continuous (X j)) {A : ℝ} (ap : 0 ≤ A)
    (h : PrimitiveBound g slope N p X A)
    {i n : ℕ} (fit : i+n ≤ N+2) (short : 8*n ≤ N+2) :
    Real.sqrt (cost g slope N p (rawSum g slope N p X i n)) ≤ 2*((N:ℝ)+2)*A := by
  let Y := rawSum g slope N p X i n
  have cy : Continuous Y := rawSum_cont cx _ _
  have nn : 0 ≤ cost g slope N p Y := pairing_nonneg hs _ _ cy
  have e := h i n fit short Y cy
  rw [← rawSum_pair cx i n cy] at e
  change |cost g slope N p Y| ≤ _ at e
  rw [abs_of_nonneg nn] at e
  rcases nn.eq_or_lt with z|pos
  · change Real.sqrt (cost g slope N p Y) ≤ _
    rw [← z,Real.sqrt_zero]
    positivity
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr pos)
  exact (Real.mul_self_sqrt nn).trans_le e

theorem rectangle_bound (hs : 0 ≤ slope) {X Y : ℕ → HalfRead g slope N p}
    (cx : ∀ j, Continuous (X j)) (cy : ∀ j, Continuous (Y j))
    {A B : ℝ} (ap : 0 ≤ A) (bp : 0 ≤ B)
    (hx : PrimitiveBound g slope N p X A) (hy : PrimitiveBound g slope N p Y B)
    {i u n b : ℕ} (fi : i+n ≤ N+2) (fu : u+b ≤ N+2) (sn : 8*n ≤ N+2) (sb : 8*b ≤ N+2) :
    |rectangle (fun j k => pairing g slope N p (X (i+j)) (Y (u+k))) n b| ≤
      (2*((N:ℝ)+2)*A) * (2*((N:ℝ)+2)*B) := by
  have e := hx i n fi sn _ (rawSum_cont cy u b)
  refine le_trans (le_of_eq ?_) (e.trans (mul_le_mul_of_nonneg_left
    (rawSum_norm hs cy bp hy fu sb) (by positivity)))
  apply congrArg abs
  unfold rectangle prefixSum
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [pairing_symm (cx _) (rawSum_cont cy u b),rawSum_pair cy _ _ (cx _)]
  unfold prefixSum
  exact Finset.sum_congr rfl fun l _ => pairing_symm (cx _) (cy _)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
