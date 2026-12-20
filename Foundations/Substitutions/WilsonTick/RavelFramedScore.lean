import Foundations.Substitutions.WilsonTick.RavelFramedResponse
import Foundations.Substitutions.WilsonTick.RavelPrefixEdit

/-! # The common score for one oriented displacement of an ordered product -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {β : ℝ} (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem varying_score_bound (hl : 2 ≤ l.val) (hb : 0 ≤ β)
    (x : Site l) (u : Configuration g l → g.image) (cu : Continuous u)
    (fix : ∀ a U, u (editLink (axisLink x) a U) = u U)
    (z : ℝ) (cost : ∀ U, (gaugeCore g).price (u U) = z) :
    (∫ U, varyingScore β (axisLink x) u U ^ 2 ∂wilsonLaw g l β haar) ≤
      Real.exp (24*β*z) - 1 := by
  let μ := wilsonLaw g l β haar
  let e := axisLink x
  let c := Real.exp (24*β*z)
  let R := varyingRatio β e u
  let S := varyingScore β e u
  have cr : Continuous R := varyingRatio_continuous β e cu
  have cs : Continuous S := cr.sub continuous_const
  have sv : (∫ U, S U ∂μ) = 0 := by
    simpa only [mul_one,sub_self] using
      varying_score_response haar β cu fix (F := fun _ => 1) continuous_const
  have mass : (∫ U, R U ∂μ) = 1 := by
    simpa only [mul_one,integral_const,probReal_univ,one_smul] using
      varying_response haar β cu fix (F := fun _ => 1) continuous_const
  have pt (U) : S (editLink e (u U)⁻¹ U) ≤ c*R U - 1 := by
    have f : u (editLink e (u U)⁻¹ U) = u U := fix _ _
    have a : linkActionChange e (u U) (editLink e (u U)⁻¹ U) =
        -linkActionChange e (u U)⁻¹ U := by
      have cancel : editLink e (u U) (editLink e (u U)⁻¹ U) = U := by
        simpa only [inv_inv] using editLink_inverse e (u U)⁻¹ U
      rw [linkActionChange_eq,linkActionChange_eq,cancel,neg_sub]
    have h : linkActionChange e (u U) U + linkActionChange e (u U)⁻¹ U ≤ 24*z :=
      (first_axis_pair_cost hl x (u U) U).trans_eq (by rw [cost])
    change R _ - 1 ≤ _
    apply sub_le_sub _ le_rfl
    unfold R c varyingRatio linkRatio
    rw [f,a,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h hb]
  have j : Integrable (fun U => S (editLink e (u U)⁻¹ U)) μ :=
    wilsonRealInt (cs.comp (continuous_edit e cu.inv continuous_id))
  change (∫ U, S U ^ 2 ∂μ) ≤ c-1
  simp_rw [sq]
  rw [show (∫ U, S U * S U ∂μ) = (∫ U, S (editLink e (u U)⁻¹ U) ∂μ) - ∫ U, S U ∂μ from
    varying_score_response haar β cu fix cs,sv,sub_zero]
  have h' := integral_mono j (((wilsonRealInt cr).const_mul c).sub (integrable_const _)) pt
  simp only [Pi.sub_apply] at h'
  rw [integral_sub ((wilsonRealInt cr).const_mul c) (integrable_const _),integral_const_mul,
    mass,mul_one,integral_const,probReal_univ,one_smul] at h'
  exact h'

namespace FramedPlacements
variable {L : ℕ+} {m M : ℕ} (P : FramedPlacements g L m M)

def oriented (v : g.image) (i : P.I) (U : Configuration g (dyadicLen L M)) :=
  (P.frame i U)⁻¹ * v⁻¹ * P.frame i U

def score (β : ℝ) (v : g.image) (i : P.I) :=
  varyingScore β (axisLink (P.x i)) (P.oriented v i)

theorem oriented_cont (v : g.image) (i : P.I) : Continuous (P.oriented v i) :=
  ((P.cont i).inv.mul continuous_const).mul (P.cont i)

theorem score_cont (β : ℝ) (v : g.image) (i : P.I) : Continuous (P.score β v i) :=
  (varyingRatio_continuous β _ (P.oriented_cont v i)).sub continuous_const

theorem oriented_fixed (v : g.image) (i : P.I) (a U) :
    P.oriented v i (editLink (axisLink (P.x i)) a U) = P.oriented v i U := by
  simp only [oriented,P.fixed i i le_rfl]

theorem score_later (v : g.image) {i j : P.I} (ne : i ≠ j)
    (le : (P.x i 0).val ≤ (P.x j 0).val) (a U) :
    P.score β v i (editLink (axisLink (P.x j)) a U) = P.score β v i U := by
  have sep := axis_separated (show P.x j 0 ≠ P.x i 0 from fun h => ne (P.inj h.symm))
  have z := sharedFaceChange_eq (axisLink (P.x j)) (axisLink (P.x i)) a⁻¹ (P.oriented v i U) U
  rw [inv_inv,sharedFaceChange,Finset.disjoint_iff_inter_eq_empty.mp sep,Finset.sum_empty] at z
  have f : P.oriented v i (editLink (axisLink (P.x j)) a U) = P.oriented v i U := by
    simp only [oriented,P.fixed i j le]
  simp only [score,varyingScore,varyingRatio,linkRatio,f,sub_eq_zero.mp z.symm]

theorem score_pair (β : ℝ) (v : g.image) (i j : P.I) (ne : i ≠ j) :
    (∫ U, P.score β v i U * P.score β v j U ∂wilsonLaw g (dyadicLen L M) β haar) = 0 := by
  let μ := wilsonLaw g (dyadicLen L M) β haar
  have step (i j : P.I) (h : i ≠ j) (le : (P.x i 0).val ≤ (P.x j 0).val) :
      (∫ U, P.score β v j U * P.score β v i U ∂μ) = 0 := by
    have z := varying_score_response haar β (P.oriented_cont v j)
      (P.oriented_fixed v j) (P.score_cont β v i)
    simp only [P.score_later v h le,sub_self] at z
    exact z
  rcases le_total (P.x i 0).val (P.x j 0).val with h|h
  · simp_rw [mul_comm (P.score β v i _)]
    exact step i j ne h
  · exact step j i ne.symm h

theorem score_square (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (v : g.image) (i : P.I) :
    (∫ U, P.score β v i U ^ 2 ∂wilsonLaw g (dyadicLen L M) β haar) ≤
      Real.exp (24*β*(gaugeCore g).price v)-1 := by
  apply varying_score_bound haar hl hb _ _ (P.oriented_cont v i) (P.oriented_fixed v i)
  intro U
  let G := gaugeCore g
  have e (a b : G.El) : G.price (a⁻¹ * b⁻¹ * a) = G.price b := by
    simpa only [inv_inv,G.price_inv] using G.price_conj a⁻¹ b⁻¹
  exact e _ _

end FramedPlacements
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.FramedPlacements.score_pair
#print axioms Foundations.Substitutions.WilsonTick.FramedPlacements.score_square
