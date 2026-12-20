import Foundations.Substitutions.WilsonTick.RavelWilsonLocalScore

/-! # Complete groups pay the cost of arbitrary finite polynomial growth -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology FramedPlacements
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M n k : ℕ} {s β : ℝ}


namespace LocalBlocking
variable {D r : ℕ}


theorem enough (S : Finset ℕ) (size : S.card ≤ D) (dr : D ≤ r) (deep : 40*r ≤ M-m) :
    40*r*D * groupsAt r m M + 1 + S.card ≤ 2^(M-m) := by
  let n := groupsAt r m M
  have np : 1 ≤ n := by unfold n groupsAt; exact Nat.one_le_two_pow
  have b : 20*r+1 ≤ 2^(20*r) := Nat.lt_two_pow_self
  have a : 40*r*D + 1 + S.card ≤ 2^(40*r) := by
    rw [show 40*r=20*r+20*r by omega,pow_add]
    refine le_trans ?_ (Nat.mul_le_mul b b)
    nlinarith [Nat.mul_le_mul_left r dr]
  have e : 2^(M-m) = 2^(40*r)*n := by
    unfold n groupsAt
    rw [← pow_add,Nat.add_sub_of_le deep]
  rw [e]
  refine le_trans ?_ (Nat.mul_le_mul_right n a)
  change _ * n + _ + _ ≤ _
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  have c : S.card ≤ S.card*n := Nat.le_mul_of_pos_right _ np
  omega

theorem pay (hs : 0 < s) (v : g.image)
    (small : 48*((r:ℝ)*s)*(gaugeCore g).price v ≤ 1) (hr : 0 < r)
    (deep : M ≤ r*(M-m-40*r)) (dp : 1 ≤ D) :
    let q := scoreFactor (levelCoupling s M) v (groupsAt r m M)
    q^(40*r*D) * ((2:ℝ)^M)^(18*D) ≤ 1/((2:ℝ)^M)^2 := by
  intro q
  obtain ⟨_,_,bd⟩ := moving_ratio hs v small hr deep
  rw [pow_mul,pow_mul _ 18,← mul_pow]
  have b : 1/((2:ℝ)^M)^2 ≤ 1 := div_le_one_of_le₀
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) (by positivity)
  refine le_trans (pow_le_pow_left₀ ?_ bd D) ?_
  · exact mul_nonneg (pow_nonneg (moving_ratio hs v small hr deep).1 _) (by positivity)
  exact (pow_le_pow_of_le_one (by positivity) b dp).trans_eq (pow_one _)

def Away (S : Finset ℕ) (F : Configuration g (dyadicLen L M) → ℝ) :=
  ∀ x : Site (dyadicLen L M), (x 0).val ∉ S → ∀ u U, F (editLink (axisLink x) u U) = F U

theorem local_gain (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (hs : 0 < s) (v : g.image) (small : 48*((r:ℝ)*s)*(gaugeCore g).price v ≤ 1)
    (len : ∀ j, 1 < (dyadicLen L j).val)
    (dp : 1 ≤ D) (dr : D ≤ r) (deep : M ≤ r*(M-m-40*r)) (pos : 0 < M)
    {S : Finset ℕ} (size : S.card ≤ D)
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F) (away : Away S F)
    {A : ℝ} (ap : 0 < A)
    (cost : (∫ U, F U^2 ∂fineLaw haar L s M) ≤ ((2:ℝ)^M)^(18*D) * A)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H)
    {W : ℝ} (bound : ∀ V, ‖H V‖ ≤ W) :
    (∫ U, F U * linkDifference v H (40*r*D) (dyadicDown L m M U) ∂fineLaw haar L s M)^2 ≤
      A*W^2 / ((2:ℝ)^M)^2 := by
  have h : 40*r < M-m := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h,mul_zero] at deep
    omega
  have h2 : (∫ U, H (dyadicDown L m M U)^2 ∂fineLaw haar L s M) ≤ W^2 := by
    have c := ch.comp (dyadicDown_continuous L m M)
    have qb (U) : H (dyadicDown L m M U)^2 ≤ W^2 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (bound (dyadicDown L m M U)) 2
    have a := integral_mono (μ := fineLaw haar L s M) (wilsonRealInt (c.pow 2)) (integrable_const (W^2)) qb
    simpa [fineLaw] using a
  obtain ⟨P⟩ := framed_placements g L m len M (by omega)
  have hr : 0 < r := by omega
  obtain ⟨q0,q1,_⟩ := moving_ratio hs v small hr deep
  have step := P.free_block_bound haar v cf S (fun j hj => away (P.x j) hj)
    (len M) (levelCoupling_pos hs M) (by unfold groupsAt; positivity : 0 < groupsAt r m M)
    q1 (enough S size dr h.le) ch
  apply step.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left cost (pow_nonneg q0 _)) h2
    (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (pow_nonneg q0 _) (by positivity))).trans
  apply le_trans _ (le_of_eq (show 1 / ((2:ℝ)^M)^2 * (A*W^2) = A*W^2 / ((2:ℝ)^M)^2 by ring))
  rw [← mul_assoc,mul_assoc _ A]
  exact mul_le_mul_of_nonneg_right (pay hs v small hr deep dp) (by positivity)

end LocalBlocking

end
end Foundations.Substitutions.WilsonTick
