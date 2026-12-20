import Foundations.Substitutions.WilsonTick.RavelCloverNativeMaskCost

/-! # An exponential moment for distinct clover insertions, uniform in the order -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Masks
variable {l : ℕ+} {h : ℕ} {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]

abbrev Corner := AxisBits × Directions

theorem corner_total {n : ℕ} (x : Fin n → Site l) (U : Configuration g l) :
    (∑ b : Corner, ∑ i, plaqEnergy (cornerBase (x i) b.2 b.1) b.2 U) =
      16 * ∑ i, cloverEnergy (x i) U := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,cloverEnergy,mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]
  rfl

theorem corner_inj {n : ℕ} (x : Fin n → Site l) (hx : Function.Injective x) (b : Corner) :
    Function.Injective (fun i => cornerBase (x i) b.2 b.1) := by
  intro i j e
  apply hx
  funext a
  have f := congrFun e a
  simp only [cornerBase] at f
  simpa using f

theorem average_exp (f : Corner → ℝ) :
    Real.exp ((∑ i, f i) / 96) ≤ (∑ i, Real.exp (f i)) / 96 := by
  have card : Fintype.card Corner = 96 := by
    rw [Fintype.card_prod,show Fintype.card AxisBits = 16 by decide,
      show Fintype.card Directions = 6 by decide]
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Corner => (96:ℝ)⁻¹)
    (p := f) (fun _ _ => by norm_num) (by simp [card]) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,← Finset.mul_sum] at h
  simpa only [div_eq_inv_mul] using h

variable [haar.IsHaarMeasure]

theorem clover_set :
    ∃ D > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val:ℝ) → ∀ n : ℕ, ∀ x : Fin n → Site l,
        Function.Injective x →
        (∫ U, Real.exp (β/12 * ∑ i, cloverEnergy (x i) U) ∂wilsonLaw g l β haar) ≤
          Real.exp (D*n) := by
  obtain ⟨D,dp,all⟩ := arbitrary_sites haar
  refine ⟨D,dp,fun l h hl hh β hb len n x hx => ?_⟩
  let μ := wilsonLaw g l β haar
  let a := fun (b : Corner) (U : Configuration g l) =>
    β/2 * ∑ i, plaqEnergy (cornerBase (x i) b.2 b.1) b.2 U
  have bd (b : Corner) : (∫ U, Real.exp (a b U) ∂μ) ≤ Real.exp (D*n) := by
    have e := all l h hl hh β hb len b.2 (Finset.univ.image fun i => cornerBase (x i) b.2 b.1)
    simp only [Finset.card_image_of_injective _ (corner_inj x hx b),
      Finset.card_univ,Fintype.card_fin,Finset.sum_image (corner_inj x hx b).injOn] at e
    exact e
  have hi (b : Corner) : Integrable (fun U => Real.exp (a b U)) μ :=
    (Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ =>
      plaqEnergy_continuous (cornerBase (x i) b.2 b.1) b.2).const_mul (β/2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ci : Continuous (fun U : Configuration g l => Real.exp (β/12 * ∑ i, cloverEnergy (x i) U)) :=
    Real.continuous_exp.comp ((continuous_finsetSum _ fun i _ => clover_cont (x i)).const_mul _)
  refine le_trans (b := ∫ U, (∑ b, Real.exp (a b U))/96 ∂μ) ?_ ?_
  · apply integral_mono (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((integrable_finsetSum _ fun i _ => hi i).div_const _)
    intro U
    refine le_trans (le_of_eq ?_) (average_exp (fun b => a b U))
    apply congrArg Real.exp
    unfold a
    rw [← Finset.mul_sum,corner_total]
    ring
  · rw [integral_div,integral_finsetSum _ fun i _ => hi i]
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => bd i))
      (by norm_num : (0:ℝ) ≤ 96)).trans_eq ?_
    have card : Fintype.card Corner = 96 := by
      rw [Fintype.card_prod,show Fintype.card AxisBits = 16 by decide,
        show Fintype.card Directions = 6 by decide]
    simp only [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
    push_cast
    ring

end Masks

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Masks.clover_set
