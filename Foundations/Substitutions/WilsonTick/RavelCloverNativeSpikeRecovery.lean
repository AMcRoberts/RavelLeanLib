import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpikeJet

/-! # Recovering a large insertion from short signed means at every order -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem spike_recovery {f : ℕ → ℝ} {t W : ℕ} {A : ℝ}
    (ha : 0 ≤ A) (tp : 0 < t) (wp : W ≤ N+2) (fit : 8*((k+1)*t) ≤ W)
    (prim : ∀ i t : ℕ, i+t ≤ W → 8*t ≤ N+2 → i+t ≤ N+2 →
       |prefixSum f i t| ≤ 2*((N:ℝ)+2)*A*Real.sqrt (f 0))
    (reach : 4*2^k*A*((N:ℝ)+2) ≤ t * Real.sqrt (f 0))
    (pos : 0 < f 0) :
    ∃ j ≤ W, f 0 ≤ 2*(t:ℝ)^k * |traceDiff f k j| := by
  rw [Nat.succ_mul k t] at fit
  have dt : 0 < (t:ℝ) := by positivity
  have h := recovery_stable tp (meanAt t f) k 0
    (B := 2*((N:ℝ)+2)*A*Real.sqrt (f 0)/t) (by
      intro j hj
      rw [meanAt,abs_div,abs_of_pos dt]
      exact div_le_div_of_nonneg_right (prim _ _ (by omega) (by omega) (by omega)) dt.le)
  rw [recovery_identity] at h
  have u := mul_le_mul_of_nonneg_right reach (Real.sqrt_nonneg (f 0))
  rw [mul_assoc (t:ℝ),Real.mul_self_sqrt pos.le] at u
  have low : f 0 / 2 ≤ |remainder t f k 0| := by
    have aux : (2^k-1)*(2*((N:ℝ)+2)*A*Real.sqrt (f 0)/t) ≤ f 0 / 2 := by
      rw [← mul_div_assoc,div_le_iff₀ dt]
      linarith only [u,show 0 ≤ 2*((N:ℝ)+2)*A*Real.sqrt (f 0) by positivity]
    linarith only [(le_abs_self _).trans (h.trans aux),le_abs_self (remainder t f k 0)]
  obtain ⟨j,hj,maxi⟩ := Finset.exists_max_image (Finset.range (k*t+1))
    (fun i => |traceDiff f k i|) (by simp)
  have gain := remainder_gain tp f k 0 (abs_nonneg (traceDiff f k j)) (by
    intro a ha
    exact maxi _ (Finset.mem_range.mpr (by omega)))
  refine ⟨j,by have := Finset.mem_range.mp hj; omega,?_⟩
  linarith only [low,gain]

theorem spike_power {X E C v z : ℝ} (xp : 0 < X) (vp : 0 ≤ v)
    (hv : v*X ≤ C*z) (lo : X^2 ≤ 2*v^k * |E|) :
    (X^2)^(k+2) ≤ 4*C^(2*k)*(z^(2*k)*E^2) := by
  have u := mul_le_mul_of_nonneg_right lo (pow_nonneg xp.le k)
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv k) (abs_nonneg E)
  rw [mul_pow,mul_pow] at b
  have h : X^(k+2) ≤ 2*(C^k*z^k*|E|) := by
    rw [pow_add]
    linarith only [u,b]
  rw [← pow_mul,mul_comm 2 (k+2),pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
  rw [mul_pow,mul_pow, sq_abs,mul_pow,← pow_mul,← pow_mul,mul_comm k 2]
  ring

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
