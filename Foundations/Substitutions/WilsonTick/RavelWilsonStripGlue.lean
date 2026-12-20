import Foundations.Substitutions.WilsonTick.RavelStripAccounting

/-! # The Pisot gluing and physical strip estimates on the Wilson spectrum -/
namespace Foundations.Substitutions.WilsonTick.WilsonStrip
open Finset Foundations.Spectral.PhysicalTimeDecay
noncomputable section
variable {C : ℕ → ℝ} {L s : ℕ} {a : ℝ} (S : WilsonStrip C L s a)

theorem area_nn (n : ℕ) : 0 ≤ S.stripArea n := by
  rw [strip_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => S.second_nn _

theorem seam_bound {N : ℕ} (fit : 2*(s+2*N+1) ≤ L) :
    S.stripArea (2*N) ≤ 2*S.stripArea N + 2*S.V 1 := by
  rw [area_glue]
  linarith [S.jointCharge_le fit,S.V_nn (N+1)]

/-- Stop doubling when the requested finite strip has been reached. This
keeps the gluing law on the correct half of the periodic covariance. -/
theorem dyadic_strip {k b : ℕ} (fit : 2*(s+2^k*b+1) ≤ L) :
    S.stripArea (2^k*b) ≤ (2:ℝ)^k * (S.stripArea b + 2*S.V 1) - 2*S.V 1 := by
  let area := fun j : ℕ => S.stripArea (2^min j k*b)
  have glue (j) : area (j+1) ≤ 2 * area j + 2*S.V 1 := by
    by_cases hj : j < k
    · have h : 2^(j+1)*b ≤ 2^k*b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)
      rw [pow_succ',mul_assoc] at h
      unfold area
      rw [min_eq_left hj,min_eq_left hj.le,pow_succ',mul_assoc]
      exact S.seam_bound (by omega)
    · have h := not_lt.mp hj
      unfold area
      rw [min_eq_right (by omega : k ≤ j+1),min_eq_right h]
      linarith [S.area_nn (2^k*b),S.V_nn 1]
  simpa [area] using dyadic_seam_budget area glue k

/-- The N×N cross terms are the squared separation of two translated
reads. There is no factor of N in the final charge. -/
theorem cross_exact (N : ℕ) :
    a^2 * (∑ i ∈ range N, ∑ j ∈ range N, S.rate (i+j+1)) = S.jointCharge N := by
  simp only [Finset.mul_sum,rate,mul_div_cancel₀ _ (sq_pos_of_pos S.mesh).ne']
  have row (i : ℕ) :
      (∑ j ∈ range N, S.second (i+j+1)) =
        (S.V (i+1)-S.V (i+2)) - (S.V (i+N+1)-S.V (i+N+2)) := by
    refine Eq.trans ?_ (Finset.sum_range_sub' (fun j => S.V (i+j+1)-S.V (i+j+2)) N)
    apply sum_congr rfl
    intro j _
    rw [second,show i+(j+1)+1=i+j+1+1 by omega,show i+(j+1)+2=i+j+1+2 by omega,show i+j+2=i+j+1+1 by omega]
    linarith
  simp_rw [row]
  rw [sum_sub_distrib]
  have one := sum_range_sub' (fun i => S.V (i+1)) N
  have two := sum_range_sub' (fun i => S.V (i+N+1)) N
  simp only [show ∀ i : ℕ, i+1+N+1 = i+N+2 by intro; omega] at two
  simp only [show ∀ i : ℕ, i+1+1 = i+2 by intro; omega] at one
  rw [one,two,jointCharge,two_mul N,zero_add N,zero_add]
  linarith

theorem cross_budget {N : ℕ} (fit : 2*(s+2*N+1) ≤ L) :
    (a*N)^2 * S.rate (2*N) ≤ S.jointCharge N ∧
      S.jointCharge N ≤ S.V 1 - S.V (N+1) := by
  refine ⟨?_,S.jointCharge_le fit⟩
  rw [← cross_exact,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _ = ∑ _ ∈ range N, ∑ _ ∈ range N, S.rate (2*N) := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun i hi => sum_le_sum fun j hj =>
      S.rate_decreasing (by have := mem_range.mp hi; have := mem_range.mp hj; omega) fit

/-- The same charge gives a lower bound for the original read. -/
theorem shared_retention {N : ℕ} (fit : 2*(s+2*N+1) ≤ L) :
    S.V 1 - S.jointCharge N ≤ 2*S.V (N+1) ∧
      S.V (N+1) ≤ S.V 1 - S.jointCharge N := by
  have h := S.jointCharge_le fit
  have e : S.jointCharge N = S.V 1 - 2*S.V (N+1) + S.V (2*N+1) := rfl
  constructor <;> linarith [S.V_nn (2*N+1)]

private theorem rate_area_lower {N : ℕ} (fit : 2*(s+N+1) ≤ L) :
    (a*N)^2 * S.rate (N-1) ≤ S.stripArea N := by
  let f := fun j => S.rate (min j N)
  have anti : Antitone f := fun _ j le => S.rate_decreasing (min_le_min_right N le)
    (by have := min_le_right j N; omega)
  have h := strip_area_lower f anti N
  have eq : (∑ i ∈ range N, ∑ j ∈ range N, f (max (i-j) (j-i))) =
      ∑ i ∈ range N, ∑ j ∈ range N, S.rate (max (i-j) (j-i)) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have := mem_range.mp hi
    have := mem_range.mp hj
    unfold f
    rw [min_eq_left (by omega : max (i-j) (j-i) ≤ N)]
  rw [eq,show f (N-1) = S.rate (N-1) by simp [f]] at h
  rw [stripArea,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem physical_strip {N : ℕ} (fit : 2*(s+N+1) ≤ L) :
    (a*N)^2 * S.rate (N-1) ≤ S.stripArea N ∧
      S.stripArea N ≤ (a*N)*((1-S.V 2)/a) := by
  refine ⟨S.rate_area_lower fit,(S.area_linear fit).trans_eq ?_⟩
  have := S.mesh
  field_simp

end
end Foundations.Substitutions.WilsonTick.WilsonStrip
#print axioms Foundations.Substitutions.WilsonTick.WilsonStrip.dyadic_strip
#print axioms Foundations.Substitutions.WilsonTick.WilsonStrip.physical_strip

#print axioms Foundations.Substitutions.WilsonTick.WilsonStrip.cross_budget
