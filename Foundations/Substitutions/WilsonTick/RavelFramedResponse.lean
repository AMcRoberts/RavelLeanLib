import Foundations.Substitutions.WilsonTick.RavelBlockDensity

/-! # Wilson variation with the first part of an ordered link held fixed -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

theorem continuous_edit {X : Type} [TopologicalSpace X] (e : Site l × Axis)
    {u : X → g.image} {U : X → Configuration g l}
    (hu : Continuous u) (hc : Continuous U) :
    Continuous (fun x => editLink e (u x) (U x)) := by
  apply continuous_pi
  intro i
  by_cases h : i = e
  · subst i
    simp only [editLink,Function.update_self]
    exact hu.mul ((continuous_apply _).comp hc)
  · simp only [editLink,Function.update_of_ne h]
    exact (continuous_apply _).comp hc

theorem compose_edit (e : Site l × Axis) (a b : g.image) (U : Configuration g l) :
    editLink e a (editLink e b U) = editLink e (a*b) U := by
  simp [editLink,mul_assoc]

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

private theorem average_edit (e : Site l × Axis)
    {F : Configuration g l → ℝ} (cf : Continuous F) :
    let μ := Measure.pi fun _ : Site l × Axis => haar
    (∫ U, ∫ v, F (editLink e v U) ∂haar ∂μ) = ∫ U, F U ∂μ := by
  intro μ
  have int : Integrable (Function.uncurry (fun U v => F (editLink e v U))) (μ.prod haar) :=
    (cf.comp (continuous_edit e continuous_snd continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap int]
  have a (v : g.image) : (∫ U, F (editLink e v U) ∂μ) = ∫ U, F U ∂μ := by
    have mp := editLink_preserves haar e v
    have b := integral_map (μ := μ) mp.measurable.aemeasurable cf.aestronglyMeasurable
    rw [show μ.map (editLink e v) = μ from mp.map_eq] at b
    exact b.symm
  simp_rw [a]
  simp

variable {e : Site l × Axis} {u : Configuration g l → g.image}

theorem moving_prior (cu : Continuous u) (fix : ∀ a U, u (editLink e a U) = u U)
    {F : Configuration g l → ℝ} (cf : Continuous F) :
    let μ := Measure.pi fun _ : Site l × Axis => haar
    (∫ U, F (editLink e (u U) U) ∂μ) = ∫ U, F U ∂μ := by
  intro μ
  have h : Continuous (fun U => F (editLink e (u U) U)) :=
    cf.comp (continuous_edit e cu continuous_id)
  apply (average_edit haar e h).symm.trans
  apply Eq.trans _ (average_edit haar e cf)
  apply integral_congr_ae
  filter_upwards with U
  simp only [fix,compose_edit]
  have cv : Continuous (fun v => F (editLink e v U)) :=
    cf.comp (continuous_edit e continuous_id continuous_const)
  have mp := measurePreserving_mul_left haar (u U)
  have b := integral_map (μ := haar) mp.measurable.aemeasurable cv.aestronglyMeasurable
  rw [mp.map_eq] at b
  exact b.symm

def varyingRatio (β : ℝ) (e : Site l × Axis) (u : Configuration g l → g.image)
    (U : Configuration g l) := linkRatio β e (u U) U

theorem varyingRatio_continuous (β : ℝ) (e : Site l × Axis) (cu : Continuous u) :
    Continuous (varyingRatio β e u) := by
  unfold varyingRatio linkRatio
  simp_rw [linkActionChange_eq]
  exact Real.continuous_exp.comp (((wilsonEnergy_continuous.comp
    (continuous_edit e cu continuous_id)).sub wilsonEnergy_continuous).const_mul _)

theorem varying_response (β : ℝ) (cu : Continuous u) (fix : ∀ a U, u (editLink e a U) = u U)
    {F : Configuration g l → ℝ} (cf : Continuous F) :
    let μ := wilsonLaw g l β haar
    (∫ U, varyingRatio β e u U * F U ∂μ) =
      ∫ U, F (editLink e (u U)⁻¹ U) ∂μ := by
  let f := fun U : Configuration g l =>
    Real.exp (-β * wilsonEnergy U) / wilsonPartition l β haar * F (editLink e (u U)⁻¹ U)
  have h : Continuous f :=
    ((Real.continuous_exp.comp (wilsonEnergy_continuous.const_mul _)).div_const _).mul
      (cf.comp (continuous_edit e cu.inv continuous_id))
  intro μ
  unfold μ
  rw [integral_wilsonLaw,integral_wilsonLaw]
  apply Eq.trans _ (moving_prior haar cu fix h)
  apply integral_congr_ae
  filter_upwards with U
  dsimp only [varyingRatio,linkRatio,f]
  rw [linkActionChange_eq,fix,editLink_inverse,mul_sub,Real.exp_sub]
  have hp := Real.exp_pos (-β * wilsonEnergy U)
  field_simp

def varyingScore (β : ℝ) (e : Site l × Axis) (u : Configuration g l → g.image)
    (U : Configuration g l) := varyingRatio β e u U - 1

theorem varying_score_response (β : ℝ) (cu : Continuous u)
    (fix : ∀ a U, u (editLink e a U) = u U) {F : Configuration g l → ℝ} (cf : Continuous F) :
    let μ := wilsonLaw g l β haar
    (∫ U, varyingScore β e u U * F U ∂μ) =
      (∫ U, F (editLink e (u U)⁻¹ U) ∂μ) - ∫ U, F U ∂μ := by
  intro μ
  simp only [varyingScore,sub_mul,one_mul]
  have hi : Integrable (fun U => varyingRatio β e u U * F U) μ :=
    wilsonRealInt ((varyingRatio_continuous β e cu).mul cf)
  rw [integral_sub hi (wilsonRealInt cf),varying_response haar β cu fix cf]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.varying_score_response
