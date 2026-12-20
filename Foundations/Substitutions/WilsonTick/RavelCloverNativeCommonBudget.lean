import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonGain

/-! # A native comparison with no target word in its error term -/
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

theorem Resolves.cheap (q : Resolves K m r u) (hm : 1 ≤ m) {B : ℝ} (bp : 0 ≤ B)
    (v : I → ℝ) (bd : ∀ i, v i ≠ 0 → K i i 1 ≤ B) :
    quadratic K v 1 ≤ B * (∑ i, |v i|)^2 := by
  have ht : 1+1 ≤ 2*m := by omega
  let f := fun i => band r (u i) Finset.univ 1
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
  have eq : quadratic K v 1 = ‖∑ i, v i • f i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change _ = ⟪combine f v,combine f v⟫_ℝ
    rw [combine_inner]
    unfold quadratic f
    simp_rw [q.band_inner _ _ ht]
  rw [eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) upper 2).trans_eq (by rw [mul_pow,Real.sq_sqrt bp])

theorem Resolves.compare (q : Resolves K m r u) (y : I) (v : I → ℝ)
    {U L B : ℝ} (lp : 0 < L) (bp : 0 ≤ B)
    {k n : ℕ} (hk : k+2 ≤ 2*m)
    (bd : ∀ i, v i ≠ 0 → K i i 1 ≤ B)
    (cap : K y y (k+1) ≤ U^(k+1+n)) (depth : U^(k+1+n) ≤ L^k) :
    K y y 1 ≤ 2*B*(∑ i, |v i|)^2 + 2*L*pointError K y v + 1 := by
  have h := q.endpoint y v lp hk
  have z := q.cheap (by omega) bp v bd
  have t := (div_le_one (pow_pos lp k)).mpr (cap.trans depth)
  linarith only [h,z,t]

open scoped Classical in
def before (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (Y : I → Chain (ravelLattice g slope N p))
    (y : I) (v : I → ℝ) :=
  quadratic (fun i j _ => overlap g slope N p (Y i) (Y j)) (Pi.single y 1 - v) 0

theorem before_eq (y : I) (v : I → ℝ) :
    before g slope N p Y y v = pointError (columnKernel g slope N p c x Y) y v := by
  classical
  simp only [before,pointError,quadratic,columnKernel,walk]

theorem depth_cost {U L : ℝ} {n q : ℕ} (up : 0 ≤ U) (hle : U ≤ L^q) :
    U^(q*(1+n)+1+n) ≤ (L^(q+1))^(q*(1+n)) := by
  refine (pow_le_pow_left₀ up hle _).trans_eq ?_
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
