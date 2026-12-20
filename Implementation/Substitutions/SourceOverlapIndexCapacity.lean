import Implementation.Substitutions.SourcePairReturnMeasure
import Foundations.Substitutions.Geometry.OverlapIndexCapacity

/-! Uniform final-occurrence ambiguity over one fixed plus tile, for all
source words and hence all substitution depths. The full source arithmetic
state is retained; this bounds one observation, not arbitrary word memory. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions
open PairedOccurrenceEnumeration PairedOccurrenceEnumeration.OverlapIndexCapacity

theorem source_uniform_overlap_index_capacity (p : SourceData) :
    ∃ B : ℕ, ∀ (w : List (Fin p.N)) (x y : ℝ) (a : Fin p.N) (S : Finset ℕ),
      (∀ j ∈ S, ∃ hj : j < w.length,
        x < y+prefixOffset p.perronData.omega_dual w j+p.perronData.omega_dual w[j] ∧
        y+prefixOffset p.perronData.omega_dual w j < x+p.perronData.omega_dual a) →
      S.card ≤ B ∧ ∀ weights : ℕ → ℝ,
        (∀ j ∈ S, 0 ≤ weights j) → (∑ j ∈ S, weights j)=1 →
        (∑ j ∈ S, Real.negMulLog (weights j)) ≤ Real.log (B : ℝ) := by
  let : Nonempty (Fin p.N) := ⟨⟨0,p.N_pos⟩⟩
  obtain ⟨B,bound⟩ := exists_uniform_index_budget p.perronData.omega_dual
    p.perronData.omega_dual_pos
  refine ⟨B,fun w x y a S selected => ?_⟩
  have capacity := bound w x y a S selected
  exact ⟨capacity,fun weights nonnegative row =>
    entropy_le_log_budget S weights nonnegative row B capacity⟩

/-- The final opposite-occurrence index has ZERO additional entropy rate
once a plus subtile is fixed. This holds even for an NC class; it does not
bound all ordered histories or imply coincidence. -/
theorem source_final_index_entropy_rate_zero (p : SourceData)
    (words : ℕ → List (Fin p.N)) (x y : ℕ → ℝ) (letters : ℕ → Fin p.N)
    (indices : ℕ → Finset ℕ) (weights : ℕ → ℕ → ℝ)
    (selected : ∀ n, ∀ j ∈ indices n, ∃ hj : j < (words n).length,
      x n < y n+prefixOffset p.perronData.omega_dual (words n) j+
        p.perronData.omega_dual (words n)[j] ∧
      y n+prefixOffset p.perronData.omega_dual (words n) j <
        x n+p.perronData.omega_dual (letters n))
    (nonnegative : ∀ n, ∀ j ∈ indices n, 0 ≤ weights n j)
    (row : ∀ n, (∑ j ∈ indices n, weights n j)=1) :
    Filter.Tendsto
      (fun n : ℕ => (∑ j ∈ indices n, Real.negMulLog (weights n j))/(n : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨B,bound⟩ := source_uniform_overlap_index_capacity p
  have above (n : ℕ) : (∑ j ∈ indices n, Real.negMulLog (weights n j)) ≤
      Real.log (B : ℝ) :=
    (bound (words n) (x n) (y n) (letters n) (indices n) (selected n)).2
      (weights n) (nonnegative n) (row n)
  have below (n : ℕ) : 0 ≤ ∑ j ∈ indices n, Real.negMulLog (weights n j) := by
    apply Finset.sum_nonneg
    intro j hj
    have upper : weights n j ≤ 1 := by
      simpa only [row n] using Finset.single_le_sum (nonnegative n) hj
    exact Real.negMulLog_nonneg (nonnegative n j hj) upper
  have tends : Filter.Tendsto (fun n : ℕ => Real.log (B : ℝ)/(n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero
    (fun n => div_nonneg (below n) (Nat.cast_nonneg n))
    (fun n => div_le_div_of_nonneg_right (above n) (Nat.cast_nonneg n)) tends

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
