import Foundations.Substitutions.Bell.OccurrenceRetry

/-! Comparing two motions, conditionally on the same endpoint data.
The argument works for any nonconstant real motion statistic. -/
namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section
variable {I : Type*} [Fintype I] (cost : I → ℝ)

def motionVote (i j : I) : Option Bool :=
  if cost i < cost j then some false else if cost j < cost i then some true else none


def upPairs := ∑ i : I, ∑ j : I, if cost i < cost j then (1:ℝ) else 0

theorem motion_balance :
    (∑ i : I, ∑ j : I, if cost j < cost i then (1:ℝ) else 0) = upPairs cost := by
  unfold upPairs
  rw [Finset.sum_comm]

theorem motion_live (a b : I) (h : cost a ≠ cost b) : 0 < upPairs cost := by
  have pos (i j : I) (e : cost i < cost j) : 0 < upPairs cost := by
    unfold upPairs
    apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => by split <;> norm_num))
    refine ⟨i,Finset.mem_univ _,?_⟩
    apply Finset.sum_pos' (fun _ _ => by split <;> norm_num)
    exact ⟨j,Finset.mem_univ _,by simp [e]⟩
  exact h.lt_or_gt.elim (pos a b) (pos b a)

theorem motion_sum (f : Option Bool → ℝ) :
    (∑ i : I, ∑ j : I, f (motionVote cost i j)) =
      upPairs cost * (f (some false) + f (some true)) +
      ((Fintype.card I : ℝ)^2 - 2*upPairs cost)*f none := by
  have e (i j : I) : f (motionVote cost i j) =
      (if cost i < cost j then (1:ℝ) else 0) * (f (some false) - f none) +
      (if cost j < cost i then (1:ℝ) else 0) * (f (some true) - f none) + f none := by
    rcases lt_trichotomy (cost i) (cost j) with h|h|h
    · simp [motionVote,h,not_lt.mpr h.le]
    · simp [motionVote,h]
    · simp [motionVote,h,not_lt.mpr h.le]
  simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rw [motion_balance cost]
  unfold upPairs
  ring

/-- On the support of strict comparisons, a pair of independent votes
gives exactly the four cases of the retry kernel. -/
theorem strict_pair_kernel (a b : I) (h : cost a ≠ cost b) (active : Bool)
    (f : ℕ → ℝ) (k : ℕ) :
    let u := upPairs cost
    (u^2 * resolve active k f (some false) (some false) +
     u^2 * resolve active k f (some false) (some true) +
     u^2 * resolve active k f (some true) (some false) +
     u^2 * resolve active k f (some true) (some true)) / (2*u)^2 =
      (1 + f k + 2*f (k+2))/4 := by
  have hu := motion_live cost a b h
  dsimp only
  cases active <;> norm_num [resolve] <;> field_simp <;> ring

end
end Foundations.Substitutions.Bell.FaceRace
