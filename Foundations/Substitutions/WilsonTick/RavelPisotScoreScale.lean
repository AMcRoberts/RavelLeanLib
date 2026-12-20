import Foundations.Substitutions.WilsonTick.RavelPisotScoreTransfer

/-! # Paying the polynomial insertion cost after normalized blocking -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology FramedPlacements
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M : ℕ} {s : ℝ}

def placementCount (m M : ℕ) : ℕ := 2^(M-(m+6))

theorem placements_fit (deep : m+6 ≤ M) :
    48 * placementCount m M + 1 ≤ 2^(M-m) := by
  have eq : 2^(M-m) = 64 * placementCount m M := by
    unfold placementCount
    rw [show 64 = (2:ℕ)^6 by decide,← pow_add,show 6+(M-(m+6))=M-m by omega]
  rw [eq]
  have p : 0 < placementCount m M := by unfold placementCount; positivity
  omega

theorem paid_ratio (hs : 0 < s) (v : g.image) (small : 48*s*(gaugeCore g).price v ≤ 1)
    (deep : 2*(m+6) ≤ M) :
    let q := scoreFactor (levelCoupling s M) v (placementCount m M)
    0 ≤ q ∧ q ≤ 1 ∧ q^48 * ((2:ℝ)^M)^18 ≤ ((2:ℝ)^(m+6))^48 / ((2:ℝ)^M)^6 := by
  intro q
  let D := (2:ℝ)^M
  let B := (2:ℝ)^(m+6)
  have dp : 0 < D := by unfold D; positivity
  have bp : 0 < B := by unfold B; positivity
  have n : (placementCount m M:ℝ) = D/B := by
    unfold D B placementCount
    rw [Nat.cast_pow,Nat.cast_ofNat,eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
  have q0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (mul_nonneg (mul_nonneg (by norm_num) (levelCoupling_pos hs M))
      ((gaugeCore g).price_range _).1))) (by positivity)
  have fact : q ≤ B / Real.sqrt D := by
    unfold q scoreFactor
    rw [n]
    apply (div_le_div_of_nonneg_right ((sub_le_self _ zero_le_one).trans (exponential_payment small M))
      (by positivity : 0 ≤ D/B)).trans_eq
    rw [div_div_eq_mul_div,div_eq_div_iff dp.ne' (Real.sqrt_pos.mpr dp).ne',
      mul_right_comm,← sq,Real.sq_sqrt dp.le,mul_comm]
  have b : B^2 ≤ D := by
    unfold B D
    rw [← pow_mul,mul_comm (m+6)]
    exact pow_le_pow_right₀ (by norm_num) deep
  refine ⟨q0,fact.trans ((div_le_one (by positivity)).mpr ((Real.le_sqrt bp.le dp.le).mpr b)),?_⟩
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q0 fact 48) (pow_nonneg dp.le 18)).trans_eq
  change (B / Real.sqrt D)^48 * D^18 = B^48 / D^6
  rw [div_pow,show Real.sqrt D ^ 48 = D^24 by
    rw [show (48:ℕ) = 2*24 by decide,pow_mul,Real.sq_sqrt dp.le]]
  field_simp

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.paid_ratio
