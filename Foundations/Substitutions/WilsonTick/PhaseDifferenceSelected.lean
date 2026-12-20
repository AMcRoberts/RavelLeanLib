import Foundations.Substitutions.WilsonTick.PhaseDifferenceTransfer
import Foundations.Substitutions.WilsonTick.PhaseDifferenceVacuum

/-! # Selected-phase decay with no atomicity or factorization assumption -/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set
noncomputable section

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsOpenPosMeasure]
  {B : Ω → ℝ → ℝ} {m : ℝ}
  {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
  (T : YangMills.WightmanTheory H Labels)

/-- Only the selected phase is required to identify a Wightman read.
The shifts, phases and other vacuum terms need no common prefactor. -/
theorem selected_ratio (h : T.Axioms) (v : H.carrier) (i : Ω)
    (gram : ∀ j, Reflected (B j)) (cont : ∀ t, Continuous fun j => B j t)
    (avg : ∀ n : ℕ, ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      (∫ j, second (B j) (n:ℝ) t ∂P) ≤ C * Real.exp (-m*t))
    (id : ∃ c : ℝ, ∀ t, 0 < t → B i t = connected T v t + c)
    {s t : ℝ} (hs : 0 < s) (st : s < t) :
    connected T v t ≤ Real.exp (-m*(t-s)) * connected T v s := by
  obtain ⟨c,e⟩ := id
  have lim : Tendsto (B i) atTop (𝓝 c) := by
    have a := (connected_tendsto T h v).add_const c
    rw [zero_add] at a
    exact a.congr' ((eventually_gt_atTop 0).mono fun t ht => (e t ht).symm)
  have q := transfer_limit gram cont avg i lim hs st
  rwa [e t (hs.trans st),e s hs,add_sub_cancel_right,add_sub_cancel_right] at q

theorem selected_decay (h : T.Axioms) (v : H.carrier) (i : Ω) (hm : 0 < m)
    (gram : ∀ j, Reflected (B j)) (cont : ∀ t, Continuous fun j => B j t)
    (avg : ∀ n : ℕ, ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      (∫ j, second (B j) (n:ℝ) t ∂P) ≤ C * Real.exp (-m*t))
    (id : ∃ c : ℝ, ∀ t, 0 < t → B i t = connected T v t + c) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → connected T v t ≤ C * Real.exp (-m*t) := by
  let M := (T.energyMomentum.diagonal (centered T v)).real univ
  have hp : 0 ≤ M := measureReal_nonneg
  refine ⟨M * Real.exp m,fun t ht => ?_⟩
  rw [mul_assoc,← Real.exp_add]
  by_cases le : t ≤ 1
  · exact (connected_bound T h v ht).trans (le_mul_of_one_le_right hp
      (Real.one_le_exp_iff.mpr (by nlinarith)))
  have a := selected_ratio T h v i gram cont avg id zero_lt_one (lt_of_not_ge le)
  rw [show -m*(t-1) = m + -m*t by ring,mul_comm] at a
  exact a.trans (mul_le_mul_of_nonneg_right (connected_bound T h v zero_le_one)
    (Real.exp_pos _).le)

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
#print axioms Foundations.Substitutions.WilsonTick.PhaseDifference.selected_decay
