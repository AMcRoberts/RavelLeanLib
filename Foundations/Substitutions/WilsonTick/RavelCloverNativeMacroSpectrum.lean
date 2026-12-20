import Foundations.Substitutions.WilsonTick.RavelCloverNativeMacroDichotomy

/-! # Concentration on a single set of gain modes at every later order -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


open scoped Classical

theorem concentration {D : ℕ} (r w : Fin D → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    {F K : ℝ} (fp : 0 < F) (kp : 0 < K) (first : (∑ i, w i * r i) = F)
    (large : K*(K+1)*F^2 < ∑ i, w i * r i^2) :
    let S := Finset.univ.filter (fun i => K*F < r i)
    K*(∑ i ∈ S, w i) ≤ 1 ∧ ∀ j : ℕ,
      K*(∑ i ∈ Sᶜ, w i*r i^(j+2)) < ∑ i ∈ S, w i*r i^(j+2) := by
  let a := K*F
  let S := Finset.univ.filter (fun i => a < r i)
  have ap : 0 < a := mul_pos kp fp
  have low (i) (hi : i ∈ Sᶜ) : r i ≤ a := by
    exact le_of_not_gt (fun e => Finset.mem_compl.mp hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
  have high (i) (hi : i ∈ S) : a ≤ r i := (Finset.mem_filter.mp hi).2.le
  have part (T : Finset (Fin D)) : ∑ i ∈ T, w i * r i ≤ F :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun i _ _ => mul_nonneg (hw i) (hr i))).trans_eq first
  constructor
  · have b : (∑ i ∈ S, w i) * a ≤ F := by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (high i hi) (hw i)).trans (part _)
    apply le_of_mul_le_mul_right _ fp
    unfold a at b
    linarith only [b]
  have small : (∑ i ∈ Sᶜ, w i * r i ^ 2) ≤ F * a := by
    refine le_trans (b := (∑ i ∈ Sᶜ, w i*r i)*a) ?_
      (mul_le_mul_of_nonneg_right (part _) ap.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (low i hi) (mul_nonneg (hw i) (hr i))
  have split := Finset.sum_add_sum_compl S (fun i => w i * r i^2)
  have z : K*(∑ i ∈ Sᶜ, w i*r i^2) < ∑ i ∈ S, w i*r i^2 := by
    have b := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ K+1)
    unfold a at b
    linarith only [b,large,split]
  intro j
  have lo : (∑ i ∈ Sᶜ, w i*r i^(j+2)) ≤ (∑ i ∈ Sᶜ, w i*r i^2)*a^j := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Nat.add_comm j,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i) (low i hi) _)
      (mul_nonneg (hw i) (sq_nonneg _))
  have up : (∑ i ∈ S, w i*r i^2)*a^j ≤ ∑ i ∈ S, w i*r i^(j+2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Nat.add_comm j,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le (high i hi) _)
      (mul_nonneg (hw i) (sq_nonneg _))
  have h := mul_le_mul_of_nonneg_left lo kp.le
  rw [← mul_assoc] at h
  exact h.trans_lt ((mul_lt_mul_of_pos_right z (pow_pos ap _)).trans_le up)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
