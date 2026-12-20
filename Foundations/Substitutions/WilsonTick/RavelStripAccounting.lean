import Foundations.Substitutions.WilsonTick.RavelNormalizedStrip

/-! # Exact accounting on a strip of physically normalized differences -/
namespace Foundations.Substitutions.WilsonTick.WilsonStrip
open Finset
noncomputable section
variable {C : ℕ → ℝ} {L s : ℕ} {a : ℝ} (S : WilsonStrip C L s a)

def stripArea (N : ℕ) := a^2 * ∑ i ∈ range N, ∑ j ∈ range N,
  S.rate (max (i-j) (j-i))

def jointCharge (N : ℕ) := S.V 1 - 2*S.V (N+1) + S.V (2*N+1)

theorem jointCharge_sq (N : ℕ) :
    S.jointCharge N = ∑ i, S.prob i * S.ratio i * (1-S.ratio i ^ N)^2 := by
  simp only [jointCharge,V,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_one,pow_succ,pow_succ (S.ratio i) (2*N),mul_comm 2 N,pow_mul]
  ring

theorem jointCharge_nn (N : ℕ) : 0 ≤ S.jointCharge N := by
  rw [jointCharge_sq]
  exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (S.prob_nn i) (S.ratio_nn i)) (sq_nonneg _)

theorem jointCharge_le {N : ℕ} (fit : 2*(s+2*N+1) ≤ L) :
    S.jointCharge N ≤ S.V 1 - S.V (N+1) := by
  have h := S.decreasing (i := N+1) (by omega) (show 2*(s+(2*N+1)) ≤ L by omega)
  unfold jointCharge
  linarith

theorem strip_eq (N : ℕ) :
    S.stripArea N = ∑ i ∈ range N, ∑ j ∈ range N, S.second (max (i-j) (j-i)) := by
  rw [stripArea]
  simp only [Finset.mul_sum,rate,mul_div_cancel₀ _ (sq_pos_of_pos S.mesh).ne']

private theorem edge_sum (N : ℕ) :
    (∑ i ∈ range N, S.second (max (N-i) (i-N))) =
      S.V 1 - S.V 2 - (S.V (N+1)-S.V (N+2)) := by
  have eq := Finset.sum_range_sub' (fun j => S.V (j+1)-S.V (j+2)) N
  apply Eq.trans _ eq
  rw [← Finset.sum_range_reflect (fun i => (S.V (i+1)-S.V (i+2)) -
    (S.V (i+1+1)-S.V (i+1+2))) N]
  apply Finset.sum_congr rfl
  intro i hi
  have ht := mem_range.mp hi
  rw [second,show max (N-i) (i-N) = N-i by omega,
    show N-1-i+1 = N-i by omega,show N-1-i+2 = N-i+1 by omega]
  ring

theorem area_succ (N : ℕ) : S.stripArea (N+1) =
    S.stripArea N + 1 - S.V 2 - 2*(S.V (N+1)-S.V (N+2)) := by
  rw [strip_eq,strip_eq,sum_range_succ]
  simp_rw [sum_range_succ (f := fun j => S.second (max (_-j) (j-_))) N]
  rw [sum_add_distrib]
  have e : (∑ i ∈ range N, S.second (max (i-N) (N-i))) =
      ∑ i ∈ range N, S.second (max (N-i) (i-N)) :=
    sum_congr rfl fun i _ => by rw [max_comm]
  rw [e,edge_sum,Nat.sub_self,max_self,second,S.start_one]
  ring

/-- All interior increments cancel. Only the two end reads and a linear
diagonal contribution survive. -/
theorem area_exact (N : ℕ) :
    S.stripArea N = N * (1-S.V 2) - 2*(S.V 1 - S.V (N+1)) := by
  induction N with
  | zero => simp [stripArea]
  | succ N ih =>
    rw [area_succ,ih,Nat.cast_succ]
    ring

theorem area_glue (N : ℕ) :
    S.stripArea (2*N) = 2*S.stripArea N + 2*S.jointCharge N := by
  rw [area_exact,area_exact,jointCharge,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem area_linear {N : ℕ} (fit : 2*(s+N+1) ≤ L) :
    S.stripArea N ≤ N * (1-S.V 2) := by
  have mono := S.decreasing (i := 1) (j := N+1) (by omega) (by omega)
  rw [area_exact]
  linarith

end
end Foundations.Substitutions.WilsonTick.WilsonStrip
#print axioms Foundations.Substitutions.WilsonTick.WilsonStrip.area_glue
