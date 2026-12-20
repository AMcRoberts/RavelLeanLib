import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordReconstruct

/-! # Uniformly stable passage from Wilson time averages to points -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}



def width (N : ℕ) := Nat.sqrt (N+2)
def stencilOrder (d : ℕ) := 8*d+2

theorem width_pos (N : ℕ) : 0 < width N := Nat.sqrt_pos.mpr (by omega)
theorem width_sq (N : ℕ) : (width N:ℝ)^2 ≤ (N:ℝ)+2 := by
  exact_mod_cast Nat.sqrt_le' (N+2)

theorem diff_mean (f : ℕ → ℝ) (M k i : ℕ) :
    traceDiff (meanAt M f) k i = meanAt M (traceDiff f k) i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [traceDiff.eq_2,ih,ih]
    unfold meanAt
    rw [← sub_div,← Finset.sum_sub_distrib]
    apply congrArg (· / (M:ℝ))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [traceDiff.eq_2,show i+1+j=i+j+1 by omega]

def twice (M k : ℕ) (a : ℕ → ℝ) := recoverMean M (recoverMean M a k) k

theorem twice_error {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ) (k i : ℕ)
    {B : ℝ} (bp : 0 ≤ B) (h : ∀ j ≤ (2*k+1)*M, |traceDiff f k (i+j)| ≤ B) :
    |f i - twice M k (meanAt M (meanAt M f)) i| ≤ 2^k * ((M:ℝ)^k * B) := by
  rw [show (2*k+1)*M=k*M+k*M+M by ring] at h
  refine (recovery_error hM f _ k i bp (fun j hj => h j (by omega))
    (ε := (M:ℝ)^k * B) ?_).trans_eq (by ring)
  intro j hj
  rw [recovery_identity,sub_sub_cancel]
  apply remainder_gain hM _ _ _ bp
  intro a ha
  rw [diff_mean]
  apply meanAt_bound hM
  intro b hb
  rw [show i+j+a+b = i+(j+a+b) by omega]
  exact h _ (by omega)

theorem twice_stable {M : ℕ} (hM : 0 < M) (a : ℕ → ℝ) (k i : ℕ)
    {B : ℝ} (h : ∀ j ≤ 2*k*M, |a (i+j)| ≤ B) :
    |twice M k a i| ≤ (2^k-1)^2 * B := by
  rw [sq,mul_assoc]
  apply recovery_stable hM
  intro j hj
  apply recovery_stable hM
  intro l hl
  rw [Nat.add_assoc]
  exact h _ (by rw [show 2*k*M = k*M+k*M by ring]; omega)

theorem stable_lattice_recovery (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N in atTop, ∀ p n b m, ∀ x : Sites g slope N p n,
      ∀ y : Sites g slope N p b, Room g slope N p x m → Fits g slope N p y →
      ∀ δ : ℝ, 0 < δ →
      let k := stencilOrder (n+b)
      let L := ⌈δ * ((N:ℝ)+2)⌉₊
      let M := width N
      let f := sweepingRead g slope N p x y
      ∀ i : ℕ, L*k < i → i+(2*k+1)*M+L*k < m →
      |f i - twice M k (meanAt M (meanAt M f)) i| ≤
        2^k * (Real.sqrt (2*C^(n+b)) / δ^k) * (family g slope).mesh N := by
  obtain ⟨C,hc,bound⟩ := fixed_order_gain hg hs
  refine ⟨C,hc,?_⟩
  filter_upwards [bound] with N h p n b m x y rx fy δ hp k L M f i lo hi
  have mesh : (family g slope).mesh N = ((N:ℝ)+2)⁻¹ := by
    change (((N+2:ℕ):ℝ))⁻¹ = _
    push_cast
    rfl
  have ev : ∀ j ≤ (2*k+1)*M, |traceDiff f k (i+j)| ≤
      (Real.sqrt (2*C^(n+b)) / δ^k) * (family g slope).mesh N ^ (4*(n+b)+2) := by
    intro j hj
    have eq := h p n b m x y rx fy δ hp (4*(n+b)+2) (by omega)
    dsimp only at eq
    rw [show 4*(n+b)+(4*(n+b)+2)=k by unfold k stencilOrder; ring] at eq
    unfold L at lo hi
    exact eq (i+j) (by omega) (by omega)
  rw [mesh] at ev ⊢
  refine (twice_error (width_pos N) f k i (by positivity) ev).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (scale_balance (by positivity) (width_sq N) (n+b)
    (by positivity)) (by positivity)

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.stable_lattice_recovery
