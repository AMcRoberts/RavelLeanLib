import Foundations.Substitutions.WilsonTick.RavelBlockEdit

/-! # Multiplicity gain from distinct fine placements under the full Wilson law -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ}

theorem score_square (hl : 2 ≤ l.val) (hb : 0 ≤ β) (x : Site l) (u : g.image) :
    (∫ U, linkScore β (axisLink x) u U ^ 2 ∂wilsonLaw g l β haar) ≤
      Real.exp (24*β*(gaugeCore g).price u) - 1 := by
  let μ := wilsonLaw g l β haar
  let e := axisLink x
  let c := Real.exp (24*β*(gaugeCore g).price u)
  let R := linkRatio β e u
  let S := linkScore β e u
  have r : Continuous R := linkRatio_continuous _ _ _
  have s : Continuous S := linkScore_continuous _ _ _
  have pt (U) : R (editLink e u⁻¹ U) ≤ c*R U := by
    have a : linkActionChange e u (editLink e u⁻¹ U) = -linkActionChange e u⁻¹ U := by
      have cancel : editLink e u (editLink e u⁻¹ U) = U := by
        simpa only [inv_inv] using editLink_inverse e u⁻¹ U
      rw [linkActionChange_eq,linkActionChange_eq,cancel,neg_sub]
    have h : linkActionChange e u U + linkActionChange e u⁻¹ U ≤ 24*(gaugeCore g).price u :=
      first_axis_pair_cost hl x u U
    unfold R c linkRatio
    rw [a,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h hb]
  have sm : (∫ U, S U ∂μ) = 0 := linkScore_mean_zero haar β e u
  have ri : Integrable R μ := wilsonRealInt r
  have mass : (∫ U, R U ∂μ) = 1 := by
    have eq : (∫ U, R U - 1 ∂μ) = 0 := sm
    rw [integral_sub ri (integrable_const _),integral_const,probReal_univ,one_smul] at eq
    exact sub_eq_zero.mp eq
  have bound : (∫ U, R U * R U ∂μ) ≤ c := by
    rw [show (∫ U, R U * R U ∂μ) = ∫ U, R (editLink e u⁻¹ U) ∂μ from link_response haar β e u r]
    apply (integral_mono (wilsonRealInt (r.comp (editLink_continuous e u⁻¹)))
      (ri.const_mul c) pt).trans_eq
    rw [integral_const_mul,mass,mul_one]
  have e1 (U) : S U ^ 2 = (R U * R U - R U) - S U := by
    change (R U-1)^2 = _ - (R U-1)
    ring
  have irr : Integrable (fun U => R U * R U) μ := wilsonRealInt (r.mul r)
  have ir : Integrable (fun U => R U*R U - R U) μ := irr.sub ri
  change (∫ U, S U^2 ∂μ) ≤ c-1
  simp_rw [e1]
  rw [integral_sub ir (wilsonRealInt s),sm,sub_zero,integral_sub irr ri,mass]
  linarith

theorem collective_score {I : Type} [Fintype I] (x : I → Site l)
    (inj : Function.Injective (fun i => x i 0)) (hl : 2 ≤ l.val) (hb : 0 ≤ β)
    (u : g.image) :
    (∫ U, (∑ i, linkScore β (axisLink (x i)) u U)^2 ∂wilsonLaw g l β haar) ≤
      Fintype.card I * (Real.exp (24*β*(gaugeCore g).price u) - 1) := by
  classical
  let μ := wilsonLaw g l β haar
  let S (i : I) := linkScore β (axisLink (x i)) u
  have c (i) : Continuous (S i) := linkScore_continuous _ _ _
  have hi (i j) : Integrable (fun U => S i U * S j U) μ := wilsonRealInt ((c i).mul (c j))
  have row (i) : (∫ U, ∑ j, S i U * S j U ∂μ) ≤ Real.exp (24*β*(gaugeCore g).price u) - 1 := by
    rw [integral_finsetSum _ fun j _ => hi i j,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simpa only [sq] using score_square haar hl hb (x i) u
    · intro j _ hj
      exact linkScore_orthogonal haar β _ _ u u (axis_separated (fun h => hj (inj h.symm)))
  change (∫ U, (∑ i, S i U)^2 ∂μ) ≤ _
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact (Finset.sum_le_sum fun i _ => row i).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.collective_score
