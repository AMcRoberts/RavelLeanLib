import Foundations.Substitutions.WilsonTick.RavelCloverNativeCloverExponential

/-! # Order-independent thermal control of the centered clover products -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Masks
variable {l : ℕ+} {h : ℕ} {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]

variable [haar.IsHaarMeasure]

theorem thermal_product :
    ∃ D > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val:ℝ) → ∀ n : ℕ, ∀ x : Fin n → Site l,
        Function.Injective x →
        let μ := wilsonLaw g l β haar
        (∫ U, ∏ i, |β/12 * (cloverEnergy (x i) U - sliceMean μ)| ∂μ) ≤ D^n := by
  obtain ⟨K,kp,all⟩ := clover_set haar
  refine ⟨Real.exp K * Real.exp K,by positivity,fun l h hl hh β hb len n x hx => ?_⟩
  let μ := wilsonLaw g l β haar
  let a := β/12
  have ap : 0 < a := by unfold a; linarith
  have mn : 0 ≤ sliceMean μ := integral_nonneg fun U => symE_nonnegative _ _
  have avg : a * sliceMean μ ≤ Real.exp K := by
    have b := all l h hl hh β hb len 1 (fun _ => 0) (fun _ _ _ => Subsingleton.elim _ _)
    simp only [Fin.sum_univ_one,Nat.cast_one,mul_one] at b
    have e : (∫ U, cloverEnergy 0 U ∂μ) = sliceMean μ := clover_mean haar hl hh 0
    rw [← e,← integral_const_mul]
    refine le_trans ?_ b
    have c := (clover_cont (g := g) (0:Site l)).const_mul a
    refine integral_mono (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((Real.continuous_exp.comp c).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ?_
    intro U
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have single (i) (U : Configuration g l) :
      |a * (cloverEnergy (x i) U - sliceMean μ)| ≤ Real.exp K * Real.exp (a * cloverEnergy (x i) U) := by
    have z := mul_nonneg ap.le (clover_range (x i) U).1
    have l := le_mul_of_one_le_right (Real.exp_pos K).le (Real.one_le_exp z)
    have r := le_mul_of_one_le_left (Real.exp_pos (a * cloverEnergy (x i) U)).le
      (Real.one_le_exp kp.le)
    have q := Real.add_one_le_exp (a * cloverEnergy (x i) U)
    rw [mul_sub,abs_le]
    constructor <;> linarith [mul_nonneg ap.le mn]
  have c1 : Continuous (fun U : Configuration g l => ∏ i, |a * (cloverEnergy (x i) U - sliceMean μ)|) :=
    continuous_finsetProd _ fun i _ => (((clover_cont (x i)).sub continuous_const).const_mul _).abs
  have c2 : Continuous (fun U : Configuration g l => Real.exp K ^ n *
      Real.exp (a * ∑ i, cloverEnergy (x i) U)) :=
    (Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ => clover_cont (x i)).const_mul _)).const_mul _
  refine le_trans (b := ∫ U, Real.exp K ^ n *
      Real.exp (a * ∑ i, cloverEnergy (x i) U) ∂μ) ?_ ?_
  · refine integral_mono (c1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (c2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    intro U
    refine (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => single i U)).trans_eq ?_
    simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← Real.exp_sum,Finset.mul_sum]
  · rw [integral_const_mul,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (all l h hl hh β hb len n x hx).trans_eq (by rw [mul_comm,Real.exp_nat_mul])

end Masks

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Masks.thermal_product
