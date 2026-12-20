import Foundations.Substitutions.WilsonTick.PhaseDifferenceSelected

/-! # A single time step suffices for all the shifted comparisons -/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set
noncomputable section

theorem telescoping (B : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (B (t+i) - B (t+i+1))) = B t - B (t+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ,← add_assoc]
    ring

theorem square_sum (B : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    second B n t = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, second B 1 (t+i+j) := by
  have row (i : ℕ) : (∑ j ∈ Finset.range n, second B 1 (t+i+j)) =
      (B (t+i) - B (t+i+1)) - (B (t+n+i) - B (t+n+i+1)) := by
    have e := telescoping (fun r => B r - B (r+1)) (t+i) n
    simp only [second]
    rw [add_right_comm t (n:ℝ) (i:ℝ)]
    exact e
  simp_rw [row]
  rw [Finset.sum_sub_distrib,telescoping,telescoping,second]

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Ω → ℝ → ℝ} {m : ℝ}

theorem increment_bound (cont : ∀ t, Continuous fun i => B i t) (hm : 0 < m)
    {C T : ℝ}
    (avg : ∀ t : ℝ, T ≤ t → (∫ i, second (B i) 1 t ∂P) ≤ C * Real.exp (-m*t)) :
    ∀ n : ℕ, ∃ C' T' : ℝ, ∀ t : ℝ, T' ≤ t →
      (∫ i, second (B i) (n:ℝ) t ∂P) ≤ C' * Real.exp (-m*t) := by
  intro n
  refine ⟨(n:ℝ)*n*|C|,T,fun t ht => ?_⟩
  have hi (s : ℝ) : Integrable (fun i => second (B i) 1 s) P :=
    (((cont s).sub (cont (s+1))).sub ((cont (s+1)).sub (cont (s+1+1)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [square_sum]
  rw [integral_finsetSum _ (fun (i : ℕ) _ => integrable_finsetSum (Finset.range n) fun (j : ℕ) _ => hi (t+i+j))]
  simp_rw [integral_finsetSum (Finset.range n) fun (j : ℕ) _ => hi (_+(j:ℝ))]
  apply le_trans (b := ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, |C| * Real.exp (-m*t))
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have le : t ≤ t+(i:ℝ)+j := by linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
    exact (avg _ (ht.trans le)).trans (mul_le_mul (le_abs_self _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left le (neg_nonpos.mpr hm.le)))
      (Real.exp_pos _).le (abs_nonneg _))
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
