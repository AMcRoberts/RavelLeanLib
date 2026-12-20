import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordPrediction

/-! # A shrinking physical source interval for the full mixed sweep -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


theorem depth_log {C : ℝ} (hc : 1 ≤ C) (N n : ℕ) :
    (depth C N n:ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (spreadCap C N n) := by
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have a := cap_one hc N n
  cases e : depth C N n with
  | zero => simpa using add_nonneg lp.le (Real.log_nonneg a)
  | succ j =>
    have h : j < Nat.clog 2 ⌈spreadCap C N n⌉₊ := by
      change j < depth C N n
      omega
    have b : (((2:ℕ)^j:ℕ):ℝ) < spreadCap C N n :=
      Nat.lt_ceil.mp (Nat.pow_lt_of_lt_clog h)
    push_cast at b
    have l := Real.log_le_log (by positivity) b.le
    rw [Real.log_pow] at l
    push_cast
    linarith

theorem depth_shrinks {C : ℝ} (hc : 1 ≤ C) (n : ℕ) :
    Tendsto (fun N : ℕ => 2 * (depth C N n:ℝ) / ((N:ℝ)+2)) atTop (𝓝 0) := by
  let D := fun N : ℕ => (N:ℝ)+2
  have top : Tendsto D atTop atTop := tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have l : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  let K := 2*Real.log 2 + (n:ℝ)*Real.log C
  have const : Tendsto (fun N => K / D N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  have h := ((const.add ((l.comp top).const_mul (8*(n:ℝ)+1))).const_mul 2).div_const (Real.log 2)
  simp only [mul_zero,add_zero,zero_div,Function.comp_apply] at h
  refine squeeze_zero (fun i => by positivity) (fun N => ?_) h
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  have b := depth_log hc N n
  rw [cap_eq hc] at b
  unfold K D
  field_simp
  linarith

theorem sweep_from_source (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ n : ℕ, Tendsto (fun N : ℕ => 2 * (depth C N n:ℝ) / ((N:ℝ)+2)) atTop (𝓝 0)) ∧
      ∀ᶠ N in atTop, ∀ p n b m, ∀ x : Sites g slope N p n,
      Room g slope N p x (8*m+2) → ∀ y : Sites g slope N p b, Fits g slope N p y →
      ∀ f : ℕ → ℝ, (∀ i < depth C N (n+b), f i = (sweep g slope N p m x y i).re) →
      ∀ k ≤ m, ‖sweep g slope N p m x y k - (predict (depth C N (n+b)) f k : ℂ)‖ ≤
        (family g slope).mesh N := by
  obtain ⟨C,hc,h⟩ := predict_sweep hg hs
  refine ⟨C,hc,depth_shrinks hc,?_⟩
  filter_upwards [h] with N e p n b m x room y hy f eq k hk
  let J := depth C N (n+b)
  let D := (N:ℝ)+2
  let F := sweep g slope N p m x y
  have z := e p n b m x room y hy J k hk
  rw [predict_congr _ (g := fun i => (F i).re) eq k]
  change ‖F k - (predict J (fun i => (F i).re) k : ℂ)‖ ≤ (((N+2:ℕ):ℝ))⁻¹
  push_cast
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^J)
  refine z.trans ?_
  have hD : 0 < D := by unfold D; positivity
  have bnd : D * (2*sourceCap C N (n+b)) ≤ 2^J := by
    rw [mul_left_comm,← mul_assoc]
    exact depth_pays C N (n+b)
  exact (le_inv_mul_iff₀ hD).mpr bnd

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.sweep_from_source
