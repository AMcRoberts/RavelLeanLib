import Foundations.Substitutions.WilsonTick.RavelOrderedSpectrum

/-! # Orthogonal score estimates with an earlier signed insertion -/
namespace Foundations.Substitutions.WilsonTick.FramedPlacements
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  (P : FramedPlacements g L m M)

def avoids (i : P.I) (F : Configuration g (dyadicLen L M) → ℝ) :=
  ∀ u U, F (editLink (axisLink (P.x i)) u U) = F U

theorem score_away (β : ℝ) (v : g.image) (i : P.I)
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F) (fix : P.avoids i F) :
    (∫ U, P.score β v i U * F U ∂wilsonLaw g (dyadicLen L M) β haar) = 0 := by
  have e := varying_score_response haar β (P.oriented_cont v i) (P.oriented_fixed v i) cf
  unfold avoids at fix
  simp only [fix,sub_self] at e
  exact e

theorem weighted_score (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (v : g.image) (i : P.I)
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F) (fix : P.avoids i F)
    (nn : ∀ U, 0 ≤ F U) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    (∫ U, P.score β v i U ^ 2 * F U ∂μ) ≤
      (Real.exp (24*β*(gaugeCore g).price v)-1) * ∫ U, F U ∂μ := by
  intro μ
  let u := P.oriented v i
  let e := axisLink (P.x i)
  let R := varyingRatio β e u
  let S := P.score β v i
  let c := Real.exp (24*β*(gaugeCore g).price v)
  have cr : Continuous R := varyingRatio_continuous β e (P.oriented_cont v i)
  have cs : Continuous S := P.score_cont β v i
  have ff (U) : F (editLink e (u U)⁻¹ U) = F U := fix _ _
  have us (U) : u (editLink e (u U)⁻¹ U) = u U := P.oriented_fixed v i _ _
  have pt (U) : S (editLink e (u U)⁻¹ U) ≤ c*R U - 1 := by
    have a : linkActionChange e (u U) (editLink e (u U)⁻¹ U) =
        -linkActionChange e (u U)⁻¹ U := by
      have cancel : editLink e (u U) (editLink e (u U)⁻¹ U) = U := by
        simpa only [inv_inv] using editLink_inverse e (u U)⁻¹ U
      rw [linkActionChange_eq,linkActionChange_eq,cancel,neg_sub]
    have cost : (gaugeCore g).price (u U) = (gaugeCore g).price v := by
      have k (G : YM.Gauge) (a b : G.El) : G.price (a⁻¹*b⁻¹*a) = G.price b := by
        simpa only [inv_inv,G.price_inv] using G.price_conj a⁻¹ b⁻¹
      exact k (gaugeCore g) (P.frame i U) v
    have h : linkActionChange e (u U) U + linkActionChange e (u U)⁻¹ U ≤
        24*(gaugeCore g).price v := (first_axis_pair_cost hl (P.x i) (u U) U).trans_eq
          (congrArg (24 * ·) cost)
    change R _ - 1 ≤ _
    apply sub_le_sub _ le_rfl
    unfold R c varyingRatio linkRatio
    rw [us,a,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h hb]
  have eq : (∫ U, S U ^ 2 * F U ∂μ) = ∫ U, S (editLink e (u U)⁻¹ U) * F U ∂μ := by
    have k := varying_score_response haar β (P.oriented_cont v i) (P.oriented_fixed v i)
      (show Continuous (fun U => S U * F U) from cs.mul cf)
    change (∫ U, S U * (S U * F U) ∂μ) =
      (∫ U, S (editLink e (u U)⁻¹ U) * F (editLink e (u U)⁻¹ U) ∂μ) -
        ∫ U, S U * F U ∂μ at k
    have z : (∫ U, S U * F U ∂μ) = 0 := P.score_away haar β v i cf fix
    simpa only [ff,z,sub_zero,← mul_assoc,← sq] using k
  change (∫ U, S U ^ 2 * F U ∂μ) ≤ (c-1) * ∫ U, F U ∂μ
  rw [eq]
  have j : Continuous (fun U => S (editLink e (u U)⁻¹ U) * F U) :=
    (cs.comp (continuous_edit e (P.oriented_cont v i).inv continuous_id)).mul cf
  have mass : (∫ U, R U * F U ∂μ) = ∫ U, F U ∂μ := by
    refine (varying_response haar β (P.oriented_cont v i) (P.oriented_fixed v i) cf).trans ?_
    exact integral_congr_ae (Eventually.of_forall ff)
  have ir : Integrable (fun U => R U * F U) μ := wilsonRealInt (cr.mul cf)
  have ic : Integrable (fun U => (c*R U - 1)*F U) μ :=
    wilsonRealInt (((cr.const_mul c).sub continuous_const).mul cf)
  apply (integral_mono (wilsonRealInt j) ic (fun U => mul_le_mul_of_nonneg_right (pt U) (nn U))).trans_eq
  simp only [sub_mul,one_mul,mul_assoc]
  rw [integral_sub (ir.const_mul _) (wilsonRealInt cf),integral_const_mul,mass]

theorem weighted_collective {n : ℕ} (idx : Fin n → P.I) (inj : Function.Injective idx)
    (hl : 2 ≤ (dyadicLen L M).val) (hb : 0 ≤ β) (v : g.image)
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F)
    (fix : ∀ j, P.avoids (idx j) F) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    (∫ U, ((∑ j, P.score β v (idx j) U) * F U)^2 ∂μ) ≤
      n * (Real.exp (24*β*(gaugeCore g).price v)-1) * ∫ U, F U^2 ∂μ := by
  intro μ
  let S := fun j => P.score β v (idx j)
  let A := fun j U => S j U * F U
  have c (j) : Continuous (S j) := P.score_cont _ _ _
  have ca (j) : Continuous (A j) := (c j).mul cf
  have cross (i j : Fin n) (ne : i ≠ j)
      (le : (P.x (idx i) 0).val ≤ (P.x (idx j) 0).val) :
      (∫ U, A i U * A j U ∂μ) = 0 := by
    have z : P.avoids (idx j) (fun U => S i U * F U ^ 2) := by
      intro a U
      simp only [fix j a U]
      exact congrArg (· * F U^2) (P.score_later v (inj.ne ne) le a U)
    have h := P.score_away haar β v (idx j) ((c i).mul (cf.pow 2)) z
    apply Eq.trans _ h
    apply integral_congr_ae
    filter_upwards with U
    change S i U * F U * (S j U * F U) = S j U * (S i U * F U ^ 2)
    ring
  have hi (i j) : Integrable (fun U => A i U * A j U) μ := wilsonRealInt ((ca i).mul (ca j))
  have row (i) : (∫ U, ∑ j, A i U * A j U ∂μ) ≤
      (Real.exp (24*β*(gaugeCore g).price v)-1) * ∫ U, F U^2 ∂μ := by
    rw [integral_finsetSum _ fun j _ => hi i j,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have z : P.avoids (idx i) (fun U => F U ^ 2) := by
        intro a U
        simp only [fix i a U]
      have h := P.weighted_score haar hl hb v (idx i) (cf.pow 2) z (fun _ => sq_nonneg _)
      simp only [← sq,A,mul_pow]
      exact h
    · intro j _ hj
      rcases le_total (P.x (idx i) 0).val (P.x (idx j) 0).val with le|le
      · exact cross i j hj.symm le
      · simp_rw [mul_comm (A i _)]
        exact cross j i hj le
  have eq (U) : (∑ j, P.score β v (idx j) U) * F U = ∑ j, A j U := by
    rw [Finset.sum_mul]
  simp_rw [eq,sq]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  apply (Finset.sum_le_sum fun i _ => row i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end Foundations.Substitutions.WilsonTick.FramedPlacements
#print axioms Foundations.Substitutions.WilsonTick.FramedPlacements.weighted_collective
