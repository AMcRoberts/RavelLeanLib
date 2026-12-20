import Foundations.Substitutions.WilsonTick.RavelSlowPlacements

/-! # Normalized comparison with a moving endpoint level -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology FramedPlacements
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M r : ℕ} {s : ℝ}

def groupsAt (r m M : ℕ) : ℕ := 2^(M-m-40*r)

/-- Reserve one contact site and provide 40r complete, equally sized blocks. -/
theorem moving_fit (h : 40*r ≤ M-m) :
    40*r * groupsAt r m M + 1 ≤ 2^(M-m) := by
  let n := groupsAt r m M
  have a : 0 < n := by unfold n groupsAt; positivity
  have b : 40*r + 1 ≤ 2^(40*r) := Nat.lt_two_pow_self
  have e : 2^(M-m) = 2^(40*r)*n := by
    unfold n groupsAt
    rw [← pow_add,Nat.add_sub_of_le h]
  rw [e]
  have t := Nat.mul_le_mul_right n b
  rw [Nat.succ_mul] at t
  change _ * n + _ ≤ _
  omega

theorem moving_ratio (hs : 0 < s) (v : g.image)
    (small : 48*((r:ℝ)*s)*(gaugeCore g).price v ≤ 1) (hr : 0 < r)
    (deep : M ≤ r*(M-m-40*r)) :
    let q := scoreFactor (levelCoupling s M) v (groupsAt r m M)
    0 ≤ q ∧ q ≤ 1 ∧ q^(40*r) * ((2:ℝ)^M)^18 ≤ 1 / ((2:ℝ)^M)^2 := by
  intro q
  let j := M-m-40*r
  let n := (2:ℝ)^j
  let D := (2:ℝ)^M
  have dp : 0 < D := by unfold D; positivity
  have np : 0 < n := by unfold n; positivity
  have n1 : 1 ≤ n := one_le_pow₀ (by norm_num)
  have en : (groupsAt r m M:ℝ) = n := by simp [groupsAt,n,j]
  let z := (gaugeCore g).price v
  have exp : Real.exp (24*levelCoupling s M*z) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Real.exp_pos _).le (by positivity),← Real.exp_nat_mul]
    have eq : Real.exp ((j:ℝ)*Real.log 2) = n := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [← eq,Real.exp_le_exp,levelCoupling_eq]
    have h : (M:ℝ) ≤ r*(j:ℝ) := by exact_mod_cast deep
    have p := Real.log_pos (by norm_num : (1:ℝ)<2)
    have b := mul_le_mul_of_nonneg_right small (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) p.le)
    push_cast
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : (0:ℝ)<r)
    unfold z
    linarith [mul_le_mul_of_nonneg_right h p.le]
  have q0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (mul_nonneg (by norm_num) (levelCoupling_pos hs M))
      ((gaugeCore g).price_range _).1))) (by positivity)
  have fact : q ≤ 1 / Real.sqrt n := by
    unfold q scoreFactor
    rw [en]
    apply (div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans exp) np.le).trans_eq
    rw [div_eq_div_iff np.ne' (Real.sqrt_pos.mpr np).ne',← sq,Real.sq_sqrt np.le,one_mul]
  refine ⟨q0,fact.trans ((one_div_le_one_div_of_le zero_lt_one (Real.one_le_sqrt.mpr n1)).trans
    (by norm_num)),?_⟩
  have b : q^2 ≤ 1/n := by
    apply (pow_le_pow_left₀ q0 fact 2).trans_eq
    rw [div_pow,one_pow,Real.sq_sqrt np.le]
  have de : D ≤ n^r := by
    unfold D n
    rw [← pow_mul,Nat.mul_comm j]
    exact pow_le_pow_right₀ (by norm_num) deep
  have p : q^(2*r) ≤ 1/D := by
    rw [pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) b r).trans
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le dp de
  change q^(40*r) * D^18 ≤ 1 / D^2
  rw [show 40*r = (2*r)*20 by ring,pow_mul]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg q0 _) p 20) (pow_nonneg dp.le 18)).trans_eq
  rw [div_pow,one_pow]
  field_simp

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.moving_ratio
