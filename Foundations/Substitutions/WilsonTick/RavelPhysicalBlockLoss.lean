import Foundations.Substitutions.WilsonTick.RavelWilsonStripGlue

/-! # Reanchoring the normalized strip and paying the first layer only once -/
namespace Foundations.Substitutions.WilsonTick.WilsonStrip
open Finset Foundations.Spectral.PhysicalTimeDecay
noncomputable section
variable {C : ℕ → ℝ} {L s : ℕ} {a : ℝ} (S : WilsonStrip C L s a)

/-- Compare two strips on the same periodic law. No agreement between
their choices of spectral coordinates is needed. -/
theorem reanchor {k n : ℕ} (T : WilsonStrip C L (s+k) a)
    (fit : s+k+n+3 ≤ L) :
    S.V k * T.V n = S.V (k+n) := by
  rw [S.read_ratio (by omega),T.read_ratio fit,S.read_ratio (by omega),← add_assoc]
  have z := T.base
  have p := S.base
  field_simp

theorem one_step_down {i j : ℕ} (le : i ≤ j) :
    S.V j - S.V (j+1) ≤ S.V i - S.V (i+1) := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h := S.second_nn j
    unfold second at h
    linarith

/-- Summing over all possible earlier cuts replaces an inverse mesh
factor by an inverse physical duration. -/
theorem two_step_price (k : ℕ) (fit : 2*(s+1) ≤ L) :
    (k:ℝ) * (S.V k - S.V (k+2)) ≤ 2 := by
  have step (i : ℕ) (hi : i ∈ range k) :
      S.V k - S.V (k+2) ≤ (S.V i-S.V (i+1)) + (S.V (i+1)-S.V (i+2)) := by
    have le := (mem_range.mp hi).le
    linarith [S.one_step_down le,S.one_step_down (Nat.succ_le_succ le)]
  have q := sum_le_sum step
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_range_sub' S.V] at q
  have e := sum_range_sub' (fun i => S.V (i+1)) k
  simp only [show ∀ i : ℕ, i+1+1 = i+2 by intro; omega,zero_add] at e
  rw [e,S.start_one] at q
  have h := S.decreasing (i := 0) (j := 1) (by omega) fit
  rw [S.start_one] at h
  linarith [S.V_nn k,S.V_nn (k+1)]

theorem physical_area {k N : ℕ} (T : WilsonStrip C L (s+k) a)
    (hk : 0 < k) (hn : 0 < N) (fit : 2*(s+k+N+1) ≤ L) :
    S.V k * T.stripArea N ≤ (2 / (a*k)) * (a*N) := by
  have h := mul_le_mul_of_nonneg_left (T.area_linear fit) (S.V_nn k)
  rw [mul_left_comm,mul_sub,mul_one,S.reanchor T (by have := S.start; omega)] at h
  apply h.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by have := S.mesh; positivity)]
  have b := mul_le_mul_of_nonneg_left (S.two_step_price k (by omega))
    (mul_nonneg S.mesh.le (Nat.cast_nonneg (α := ℝ) N))
  linarith

/-- The blocked estimate is applied to the difference read. The genuine
covariance factor at the new cut is retained on both sides. -/
theorem physical_rate {k N : ℕ} (T : WilsonStrip C L (s+k) a)
    (hk : 0 < k) (hn : 0 < N) (fit : 2*(s+k+N+1) ≤ L) :
    (a*k)*(a*N) * (S.V k * T.rate (N-1)) ≤ 2 := by
  have lo := mul_le_mul_of_nonneg_left (T.physical_strip fit).1 (S.V_nn k)
  have h := lo.trans (S.physical_area T hk hn fit)
  have hp := S.mesh
  have m : 0 < a*(k:ℝ) := by positivity
  have n : 0 < a*(N:ℝ) := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ m] at h
  apply le_of_mul_le_mul_right _ n
  linarith

/-- The gluing charges at consecutive dyadic cuts have a finite total
when measured against the same starting norm. -/
theorem charge_moved {k N : ℕ} (T : WilsonStrip C L (s+k) a)
    (fit : 2*(s+k+2*N+1) ≤ L) :
    S.V k * T.jointCharge N ≤ S.V (k+1) - S.V (k+N+1) := by
  have h := mul_le_mul_of_nonneg_left (T.jointCharge_le fit) (S.V_nn k)
  have := S.start
  rw [mul_sub,S.reanchor T (by omega),S.reanchor T (by omega),← add_assoc] at h
  exact h

theorem charge_series (b J : ℕ)
    (T : ∀ j : Fin J, WilsonStrip C L (s+2^j.val*b) a)
    (fit : ∀ j : Fin J, 2*(s+2^j.val*b+2*(2^j.val*b)+1) ≤ L) :
    (∑ j : Fin J, S.V (2^j.val*b) * (T j).jointCharge (2^j.val*b)) ≤
      S.V (b+1) - S.V (2^J*b+1) := by
  let f := fun j : ℕ => S.V (2^j*b+1)
  have e : (∑ j : Fin J, (f j.val - f (j.val+1))) = f 0 - f J := by
    rw [← Finset.sum_range_sub' f,Finset.sum_range]
  have z : S.V (b+1) = f 0 := by simp [f]
  rw [z,show S.V (2^J*b+1) = f J from rfl,← e]
  apply Finset.sum_le_sum
  intro j _
  apply (S.charge_moved (T j) (fit j)).trans_eq
  unfold f
  rw [pow_succ' (2:ℕ),mul_assoc,two_mul]

end
end Foundations.Substitutions.WilsonTick.WilsonStrip
#print axioms Foundations.Substitutions.WilsonTick.WilsonStrip.physical_rate
#print axioms Foundations.Substitutions.WilsonTick.WilsonStrip.charge_series
