import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordSource

/-! # Absolute error on the true mixed Wilson moment -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

open scoped InnerProductSpace
variable {d m b : ℕ} {C : ℝ}

def mixedCap (C : ℝ) (N n : ℕ) := spreadCap C N n * ((N:ℝ)+2)

theorem mixed_one (hc : 1 ≤ C) (N n : ℕ) : 1 ≤ mixedCap C N n :=
  one_le_mul_of_one_le_of_one_le (cap_one hc _ _) (by linarith [Nat.cast_nonneg (α := ℝ) N])

theorem mixed_log (hc : 1 ≤ C) (N n : ℕ) :
    Real.log (mixedCap C N n) = Real.log 2 + n * Real.log C +
      (8*(n:ℝ)+2)*Real.log ((N:ℝ)+2) := by
  have pos := zero_lt_one.trans_le (cap_one hc N n)
  rw [mixedCap,Real.log_mul pos.ne' (by positivity),cap_eq hc]
  ring

theorem source_cost (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (y : Sites g slope N p b) :
    pairing g slope N p (word g slope N p y) (word g slope N p y) =
      costAt g slope N p y 0 := by
  have eq : advance y 0 = y := by
    funext i d
    let l := ravelLattice g slope N p
    change y i d + (Pi.single timeAxis ((0:ℕ) : ZMod l.val) : Site l) d = _
    rw [Pi.single_apply]
    have z : (if d = timeAxis then ((0:ℕ) : ZMod l.val) else 0) = 0 := by simp
    exact (congrArg (fun a : ZMod l.val => y i d + a) z).trans (add_zero (y i d))
  rw [costAt,eq]

theorem fast_payment (hc : 1 ≤ C)
    {r w : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (first : (∑ i, w i) ≤ sourceCap C N n)
    (last : (∑ i, w i * r i ^ (4*m)) ≤ sourceCap C N n)
    {u : EuclideanSpace ℝ (Fin d)} (un : ‖u‖^2 ≤ sourceCap C N b)
    {j : ℕ} (lo : m ≤ 2*j) (hi : 2*j ≤ 3*m) :
    |⟪u,fastFeature m (mixedCap C N (n+b)) r w j⟫_ℝ| ≤ ((N:ℝ)+2)⁻¹ := by
  let A := mixedCap C N (n+b)
  let V := fastFeature m A r w j
  have ha : 1 ≤ A := mixed_one hc _ _
  have fast : A * ‖V‖^2 ≤ sourceCap C N n + sourceCap C N n := by
    unfold V
    rw [fast_norm m A r w hw]
    exact (discarded ha hr hw lo hi).2.trans (add_le_add first last)
  apply (abs_real_inner_le_norm u V).trans
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ha)
  calc
    A * (‖u‖ ^ 2 * ‖V‖ ^ 2) = ‖u‖ ^ 2 * (A * ‖V‖ ^ 2) := by ring
    _ ≤ sourceCap C N b * (sourceCap C N n + sourceCap C N n) :=
      mul_le_mul un fast (mul_nonneg (zero_le_one.trans ha) (sq_nonneg _))
        ((sq_nonneg _).trans un)
    _ = A * (((N:ℝ)+2)⁻¹)^2 := by
      have e : sourceCap C N (n+b) = sourceCap C N n * sourceCap C N b :=
        pow_add _ _ _
      unfold A mixedCap spreadCap
      rw [e]
      field_simp
      ring

end
end Foundations.Substitutions.WilsonTick.CloverNative
