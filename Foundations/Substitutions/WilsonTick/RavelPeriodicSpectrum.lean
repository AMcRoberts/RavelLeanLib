import Foundations.Substitutions.WilsonTick.RavelWilsonHankel

/-! # Exact periodic energy spectrum of the Wilson trace at finite mesh -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

/-- Folding a growth mode across the periodic midpoint. A zero eigenvalue
is already absent from every separated moment represented below. -/
private theorem fold_atom {a r w : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hw : 0 ≤ w) (L : ℕ) :
    ∃ E b : ℝ, 0 ≤ E ∧ 0 ≤ b ∧ ∀ n : ℕ, 3 ≤ n → n+3 ≤ L →
      w * r^(n-2) + w * r^(L-n-2) =
        2 * (b * (Real.exp (-(n*a)*E) + Real.exp (-((L-n:ℕ)*a)*E))) := by
  rcases hr.eq_or_lt with z|p
  · subst r
    refine ⟨0,0,le_rfl,le_rfl,fun n hn hL => ?_⟩
    simp [zero_pow (by omega : n-2 ≠ 0),zero_pow (by omega : L-n-2 ≠ 0)]
  have direct (k : ℕ) :
      Real.exp (-(k*a)*(-Real.log r/a)) = r^k := by
    rw [show -(k*a)*(-Real.log r/a) = k*Real.log r by field_simp,
      Real.exp_nat_mul,Real.exp_log p]
  rcases le_total r 1 with lo|hi
  · refine ⟨-Real.log r/a,w/(2*r^2),div_nonneg (neg_nonneg.mpr (Real.log_nonpos hr lo)) ha.le,
      by positivity,fun n hn hL => ?_⟩
    rw [direct,direct]
    have eq (j : ℕ) (h : 2 ≤ j) : r^(j-2) = r^j / r^2 := by
      rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel h]
    rw [eq n (by omega),eq (L-n) (by omega)]
    field_simp
  · refine ⟨Real.log r/a,w*r^(L-2)/2,div_nonneg (Real.log_nonneg hi) ha.le,by positivity,
      fun n hn hL => ?_⟩
    have inv (k : ℕ) : Real.exp (-(k*a)*(Real.log r/a)) = (r^k)⁻¹ := by
      rw [← direct,← Real.exp_neg]
      congr 1
      ring
    rw [inv,inv]
    have eq (j : ℕ) (h : j+2 ≤ L) : r^(L-2) * (r^j)⁻¹ = r^(L-j-2) := by
      rw [← div_eq_mul_inv,div_eq_iff (by positivity),← pow_add,show L-j-2+j=L-2 by omega]
    have t := eq (L-n) (by omega)
    rw [Nat.sub_sub_self (by omega : n ≤ L)] at t
    linear_combination -w * (eq n (by omega)) - w * t

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

theorem periodic_trace_spectrum (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (hl : l.val = 2*h) (hh : 3 ≤ h) (hb : 0 ≤ β)
    {a : ℝ} (ha : 0 < a) (Z : ℝ) :
    let C := sliceF (wilsonLaw g l β haar)
    ∃ d : ℕ, ∃ E b : Fin d → ℝ, (∀ i, 0 ≤ E i) ∧ (∀ i, 0 ≤ b i) ∧
      ∀ n : ℕ, 3 ≤ n → n+3 ≤ l.val →
        Z^2 * C n = ∑ i, b i * (Real.exp (-(n*a)*E i) +
          Real.exp (-((l.val-n:ℕ)*a)*E i)) := by
  intro C
  obtain ⟨d,r,w,hr,hw,q⟩ := wilson_quadrature haar hl (by omega) hb hh
  choose E b hE hB e using fun i => fold_atom ha (hr i) (hw i) l.val
  refine ⟨d,E,fun i => Z^2 * b i,hE,fun i => mul_nonneg (sq_nonneg _) (hB i),fun n hn hL => ?_⟩
  have shift (k : ℕ) (lo : 3 ≤ k) (hi : k+3 ≤ l.val) :
      C k = ∑ i, w i * r i ^ (k-2) := by
    have m := q (k-3) (by omega)
    rw [Nat.sub_add_cancel lo,show k-3+1 = k-2 by omega] at m
    exact m
  have sym : C (l.val-n) = C n := sliceF_symm (β := β) haar (by omega)
  have both : C n + C n = 2 * ∑ i, b i * (Real.exp (-(n*a)*E i) +
      Real.exp (-((l.val-n:ℕ)*a)*E i)) := by
    conv_lhs => rhs; rw [← sym,shift (l.val-n) (by omega) (by omega)]
    rw [shift n hn hL,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => e i n hn hL
  simp only [mul_assoc,← Finset.mul_sum]
  exact congrArg (Z^2 * ·) (by linarith)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.periodic_trace_spectrum
