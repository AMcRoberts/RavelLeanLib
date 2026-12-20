import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordMeans

/-! # A common centered cut for the full time reconstruction -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


theorem recoverMean_congr (M k i : ℕ) {f g : ℕ → ℝ}
    (h : ∀ j ≤ k*M, f (i+j) = g (i+j)) :
    recoverMean M f k i = recoverMean M g k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have a (j : ℕ) (hj : j ≤ M) : recoverMean M f k (i+j) = recoverMean M g k (i+j) := by
      apply ih
      intro u hu
      rw [Nat.add_assoc]
      exact h _ (by omega)
    have z := a 0 (by omega)
    have q := h 0 (by omega)
    simp only [Nat.add_zero] at z q
    rw [recoverMean.eq_2,recoverMean.eq_2,z,q]
    unfold meanAt
    have e := Finset.sum_congr (s₁ := Finset.range M) (s₂ := Finset.range M)
      rfl (fun j hj => a j (Finset.mem_range.mp hj).le)
    rw [e]

theorem twice_congr (M k i : ℕ) {f g : ℕ → ℝ}
    (h : ∀ j ≤ 2*k*M, f (i+j) = g (i+j)) : twice M k f i = twice M k g i := by
  apply recoverMean_congr
  intro j hj
  apply recoverMean_congr
  intro l hl
  rw [Nat.add_assoc]
  exact h _ (by rw [show 2*k*M=k*M+k*M by ring]; omega)

def cutRead (g : GaugeGroup) (slope : ℝ) (N p M : ℕ) (x : Sites g slope N p n)
    (y : Sites g slope N p b) (i : ℕ) :=
  pairing g slope N p (meanHalf g slope N p M x i) (meanHalf g slope N p M y 0)

theorem transfer_means {x : Sites g slope N p n} {y : Sites g slope N p b}
    {m M k i : ℕ} (hz : 0 < traceNormalization g slope N)
    (rx : Room g slope N p x m) (ry : Room g slope N p y M) (hi : i+(2*k+1)*M ≤ m) :
    twice M k (meanAt M (meanAt M (cross g slope N p x y))) i =
      twice M k (cutRead g slope N p M x y) i := by
  apply twice_congr
  intro j hj
  unfold cutRead
  rw [two_averages hz rx ry (by rw [Nat.add_mul,one_mul] at hi; omega) (by omega),Nat.add_zero]

theorem connected_recovery (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n b m, ∀ x : Sites g slope N p n,
      ∀ y : Sites g slope N p b, Room g slope N p x m → Room g slope N p y (width N) →
      ∀ δ : ℝ, 0 < δ →
      let k := stencilOrder (n+b)
      let L := ⌈δ * ((N:ℝ)+2)⌉₊
      let M := width N
      ∀ i : ℕ, L*k < i → i+(2*k+1)*M+L*k < m →
      |cross g slope N p x y i - twice M k (cutRead g slope N p M x y) i| ≤
        2^k * (Real.sqrt (2*C^(n+b)) / δ^k) * (family g slope).mesh N := by
  obtain ⟨C,hc,bound⟩ := fixed_order_gain hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,hc,?_⟩
  filter_upwards [bound,env] with N h e p n b m x y rx ry δ hp k L M i lo hi
  have fy : Fits g slope N p y := by
    intro z
    have a := ry z
    omega
  have mesh : (family g slope).mesh N = ((N:ℝ)+2)⁻¹ := by
    change (((N+2:ℕ):ℝ))⁻¹ = _
    push_cast
    rfl
  have ev : ∀ j ≤ (2*k+1)*M, |traceDiff (cross g slope N p x y) k (i+j)| ≤
      (Real.sqrt (2*C^(n+b)) / δ^k) * (family g slope).mesh N ^ (4*(n+b)+2) := by
    intro j hj
    have eq := h p n b m x y rx fy δ hp (4*(n+b)+2) (by omega)
    dsimp only at eq
    rw [show 4*(n+b)+(4*(n+b)+2)=k by unfold k stencilOrder; ring] at eq
    have kp : 0 < k := by unfold k stencilOrder; omega
    rw [show cross g slope N p x y = fun j => sweepingRead g slope N p x y j -
      (moment g slope N p x).re * (moment g slope N p y).re from rfl,traceDiff_remove_constant _ _ kp]
    unfold L at lo hi
    exact eq (i+j) (by omega) (by omega)
  rw [← transfer_means e.2.2.1 rx ry (show i+(2*k+1)*M ≤ m by omega)]
  rw [mesh] at ev ⊢
  refine (twice_error (width_pos N) _ k i (by positivity) ev).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (scale_balance (by positivity) (width_sq N) (n+b)
    (by positivity)) (by positivity)

end
end Foundations.Substitutions.WilsonTick.CloverNative
