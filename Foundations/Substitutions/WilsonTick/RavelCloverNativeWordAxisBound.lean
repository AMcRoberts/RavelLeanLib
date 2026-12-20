import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordMass

/-! # A fixed order of differences pays the full Wilson normalization -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


def sweepingRead (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n)
    (y : Sites g slope N p b) (i : ℕ) :=
  (moment g slope N p (join (advance x i) y)).re

theorem traceDiff_remove_constant (f : ℕ → ℝ) (c : ℝ)
    {k : ℕ} (hk : 0 < k) (i : ℕ) :
    traceDiff (fun j => f j - c) k i = traceDiff f k i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [traceDiff.eq_2,traceDiff.eq_2]
    rcases k with _|k
    · simp only [traceDiff.eq_1]; ring
    · rw [ih (Nat.succ_pos _) i,ih (Nat.succ_pos _) (i+1)]

theorem power_payment {D C δ z : ℝ} {k n s L : ℕ}
    (dp : 0 < D) (hc : 1 ≤ C) (hp : 0 < δ) (le : δ*D ≤ (L:ℝ))
    (order : k = 4*n+s)
    (b : (L:ℝ)^(2*k) * z^2 ≤ 2 * (C * D^8)^n) :
    |z| ≤ (Real.sqrt (2*C^n) / δ^k) / D^s := by
  have cp := zero_lt_one.trans_le hc
  apply (le_div_iff₀ (pow_pos dp _)).mpr
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  have b' := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) le (2*k)) (sq_nonneg z)).trans b
  apply le_of_mul_le_mul_right _ (pow_pos dp (8*n))
  rw [mul_pow C,← pow_mul] at b'
  rw [mul_pow δ,show 2*k = 2*s + 8*n by omega,pow_add D] at b'
  rw [mul_pow,mul_pow,sq_abs,← pow_mul,← pow_mul]
  rw [show 2*s+8*n=k*2 by omega] at b'
  rw [Nat.mul_comm s 2]
  linarith only [b']

theorem fixed_order_gain (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n b m, ∀ x : Sites g slope N p n,
      ∀ y : Sites g slope N p b, Room g slope N p x m → Fits g slope N p y →
      ∀ δ : ℝ, 0 < δ → ∀ s : ℕ, 0 < 4*(n+b)+s →
      let k := 4*(n+b)+s
      let L := ⌈δ * ((N:ℝ)+2)⌉₊
      ∀ i : ℕ, L*k < i → i+L*k < m →
      |traceDiff (sweepingRead g slope N p x y) k i| ≤
        (Real.sqrt (2*C^(n+b)) / δ^k) * (family g slope).mesh N ^ s := by
  obtain ⟨C,hc,bd⟩ := mixed_gain hg hs
  refine ⟨C,hc,?_⟩
  filter_upwards [bd] with N h p n b m x y rx fy δ hp s hk k L i lo hi
  have ry : Room g slope N p y 0 := by simpa only [Room,Fits,add_zero] using fy
  have hL : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  have q := h p n b m 0 x y rx ry L k i 0 hL lo hi le_rfl
  rw [Nat.add_zero] at q
  change (L:ℝ)^(2*k) * (traceDiff (fun j => sweepingRead g slope N p x y j -
    (moment g slope N p x).re * (moment g slope N p y).re) k i)^2 ≤ _ at q
  rw [traceDiff_remove_constant _ _ hk] at q
  have bnd := power_payment (D := (N:ℝ)+2) (by positivity) hc hp
    (show δ*((N:ℝ)+2) ≤ (L:ℝ) from Nat.le_ceil _) (n := n+b) (s := s) (k := k) rfl q
  have mesh : (family g slope).mesh N = ((N:ℝ)+2)⁻¹ := by
    change (((N+2:ℕ):ℝ))⁻¹ = _
    push_cast
    rfl
  rw [mesh,inv_pow,← div_eq_mul_inv]
  exact bnd

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.fixed_order_gain
