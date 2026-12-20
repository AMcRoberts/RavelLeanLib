import Foundations.Substitutions.WilsonTick.RavelScoreDifference

/-! # Consecutive blocks of ordered edit positions -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {L : ℕ+} {m M : ℕ} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

def linkDiff (v : g.image) (H : Configuration g (dyadicLen L m) → ℝ)
    (V : Configuration g (dyadicLen L m)) :=
  H (editLink (0,0) v V) - H V

namespace FramedPlacements
variable (P : FramedPlacements g L m M)

theorem ordered_slots {q : ℕ} (fit : q ≤ 2^(M-m)) :
    ∃ slot : Fin q → P.I, StrictMono (fun j => (P.x (slot j) 0).val) := by
  classical
  let f := fun i => (P.x i 0).val
  have inj : Function.Injective f := fun i j e => P.inj (ZMod.val_injective _ e)
  let S := Finset.univ.image f
  have size : S.card = 2^(M-m) := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,P.count]
  let y := fun i : Fin q => S.orderEmbOfFin size (Fin.castLE fit i)
  have mem (i : Fin q) : ∃ j, f j = y i := by
    have h : y i ∈ S := Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
    exact ⟨j,e⟩
  choose slot h using mem
  refine ⟨slot,?_⟩
  change StrictMono (fun i => f (slot i))
  simp_rw [h]
  exact fun _ _ le => (S.orderEmbOfFin size).strictMono le

theorem group_response {n : ℕ} (idx : Fin n → P.I) (β : ℝ) (v : g.image)
    {F : Configuration g (dyadicLen L M) → ℝ} (cf : Continuous F)
    (fix : ∀ j, P.avoids (idx j) F)
    {H : Configuration g (dyadicLen L m) → ℝ} (ch : Continuous H) :
    let μ := wilsonLaw g (dyadicLen L M) β haar
    let D := dyadicDown (g := g) L m M
    (∫ U, ((∑ j, P.score β v (idx j) U) * F U) * H (D U) ∂μ) =
      n * (∫ U, F U * linkDiff v H (D U) ∂μ) := by
  intro μ D
  let f := fun U => F U * H (D U)
  have d : Continuous D := dyadicDown_continuous _ _ _
  have c : Continuous f := cf.mul (ch.comp d)
  have e (j) : (∫ U, P.score β v (idx j) U * f U ∂μ) =
      ∫ U, F U * linkDiff v H (D U) ∂μ := by
    let i := idx j
    let R := fun U => F U * H (editLink (0,0) v (D U))
    have r : Continuous R := cf.mul (ch.comp ((editLink_continuous _ _).comp d))
    have eq (U) : f (editLink (axisLink (P.x i)) (P.oriented v i U)⁻¹ U) = R U := by
      have inv : (P.oriented v i U)⁻¹ = (P.frame i U)⁻¹ * v * P.frame i U := by
        unfold oriented
        group
      unfold f
      rw [fix j _ U,inv]
      exact congrArg (fun x => F U * H x) (P.edit i v U)
    have p := varying_score_response haar β (P.oriented_cont v i) (P.oriented_fixed v i) c
    change (∫ U, P.score β v i U * f U ∂μ) =
      (∫ U, f (editLink (axisLink (P.x i)) (P.oriented v i U)⁻¹ U) ∂μ) - ∫ U, f U ∂μ at p
    simp_rw [eq] at p
    rw [← integral_sub (wilsonRealInt r) (wilsonRealInt c)] at p
    exact p.trans (integral_congr_ae (Eventually.of_forall fun U => (mul_sub _ _ _).symm))
  have hi (j) : Integrable (fun U => P.score β v (idx j) U * f U) μ :=
    wilsonRealInt ((P.score_cont β v _).mul c)
  simp_rw [mul_assoc (∑ j, P.score β v (idx j) _) _ _, Finset.sum_mul]
  change (∫ U, ∑ j, P.score β v (idx j) U * f U ∂μ) = _
  rw [integral_finsetSum _ fun j _ => hi j]
  simp_rw [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end FramedPlacements
end
end Foundations.Substitutions.WilsonTick
