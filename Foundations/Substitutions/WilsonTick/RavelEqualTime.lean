import Foundations.Substitutions.WilsonTick.RavelNormalTaylor

/-! # The four even normal coefficients of the equal-time plane -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped ContDiff
noncomputable section

def timeNormal : Points 2 := WithLp.toLp 2 fun i => WithLp.toLp 2 fun d =>
  if d = timeAxis then (if i = 0 then -(1/2:ℝ) else 1/2) else 0

def signedClock (x : Points 2) := x 1 timeAxis - x 0 timeAxis
def clockCenter (x : Points 2) := x - signedClock x • timeNormal

theorem signedClock_smooth : ContDiff ℝ ∞ signedClock := by
  unfold signedClock
  fun_prop

theorem center_smooth : ContDiff ℝ ∞ clockCenter :=
  contDiff_id.sub (signedClock_smooth.smul contDiff_const)

theorem center_zero (x : Points 2) : signedClock (clockCenter x) = 0 := by
  change (x 1 timeAxis - signedClock x * (1/2:ℝ)) -
    (x 0 timeAxis - signedClock x * (-(1/2:ℝ))) = 0
  unfold signedClock
  ring

theorem swapClock_eq (x : Points 2) :
    swapClock x = clockCenter x + (-signedClock x) • timeNormal := by
  apply WithLp.ofLp_injective
  funext i
  apply WithLp.ofLp_injective
  funext d
  change (if d = timeAxis then x (Equiv.swap 0 1 i) d else x i d) =
    x i d - signedClock x * timeNormal i d + -signedClock x * timeNormal i d
  by_cases hd : d = timeAxis
  · subst d
    fin_cases i <;> simp [timeNormal,signedClock] <;> ring
  · simp [hd,timeNormal]

theorem swapClock_smooth : ContDiff ℝ ∞ swapClock := by
  rw [funext swapClock_eq]
  exact center_smooth.add (signedClock_smooth.neg.smul contDiff_const)

theorem swapClock_twice : Function.Involutive swapClock := by
  intro x
  apply WithLp.ofLp_injective
  funext i
  apply WithLp.ofLp_injective
  funext d
  by_cases h : d = timeAxis <;> simp [swapClock,h]

def ZeroEvenData (f : Points 2 → ℂ) : Prop :=
  ∀ y, signedClock y = 0 → ∀ k : ℕ, k < 4 → normalD f timeNormal (2*k) y = 0

theorem paired_terms_zero {f : Points 2 → ℂ} (van : ZeroEvenData f)
    {y : Points 2} (hy : signedClock y = 0) (d : ℝ) :
    (∑ k ∈ Finset.range 8, normalTerm f timeNormal y d k) +
      (∑ k ∈ Finset.range 8, normalTerm f timeNormal y (-d) k) = 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  by_cases even : Even k
  · obtain ⟨j,rfl⟩ := even
    have a : normalD f timeNormal (j+j) y = 0 := by
      rw [← two_mul]
      exact van y hy j (by have := Finset.mem_range.mp hk; omega)
    simp [normalTerm,a]
  · have odd := Nat.not_even_iff_odd.mp even
    simp [normalTerm,odd.neg_pow]

theorem even_factor {f : Points 2 → ℂ} (hf : ContDiff ℝ ∞ f) (van : ZeroEvenData f) :
    ∃ u : Points 2 → ℂ, Continuous u ∧ ∀ x,
      f x + f (swapClock x) = u x * (clockDistance x : ℂ)^8 := by
  let U := fun x => normalRest f timeNormal (clockCenter x) (signedClock x)
  let V := fun x => normalRest f timeNormal (clockCenter x) (-signedClock x)
  have c := normalRest_cont timeNormal hf
  have cu : Continuous U := by
    simpa only [U,Function.comp_def] using c.comp (center_smooth.continuous.prodMk signedClock_smooth.continuous)
  have cv : Continuous V := by
    simpa only [V,Function.comp_def,Pi.neg_apply] using c.comp (center_smooth.continuous.prodMk signedClock_smooth.continuous.neg)
  refine ⟨fun x => U x + V x,cu.add cv,fun x => ?_⟩
  have a := normal_expansion timeNormal hf (clockCenter x) (signedClock x)
  have b := normal_expansion timeNormal hf (clockCenter x) (-signedClock x)
  rw [show clockCenter x + signedClock x • timeNormal = x from sub_add_cancel _ _] at a
  rw [← swapClock_eq] at b
  have p : clockDistance x ^ 8 = signedClock x ^ 8 :=
    Even.pow_abs (by decide : Even 8) _
  rw [a,b,add_add_add_comm,paired_terms_zero van (center_zero x),zero_add,
    show (-signedClock x)^8 = signedClock x ^ 8 from Even.neg_pow (by decide : Even 8) _,
    ← smul_add,← Complex.ofReal_pow,p]
  rw [Complex.real_smul,mul_comm]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.even_factor
