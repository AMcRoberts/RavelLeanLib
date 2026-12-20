import Foundations.Substitutions.WilsonTick.RavelFaceWitness

/-! # A moving face survives at full resolution, uniformly over contact splits -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

def liveFaceRead (μ : Measure (Configuration g l)) (n : ℕ) (x : Site l) (d : Directions)
    (S : ContactSplit (gaugeCore g)) :=
  ∫ U, (symE (tsite l n) U - sliceMean μ) * (plaqEnergy x d U - orbitPrice S x d U) ∂μ

omit [haar.IsHaarMeasure] in
theorem liveFace_cost (β : ℝ) (n : ℕ) (x : Site l) (d : Directions)
    (S : ContactSplit (gaugeCore g)) :
    let μ := wilsonLaw g l β haar
    faceRead μ n x d - liveFaceRead μ n x d S ≤ 24 * ∫ U, orbitPrice S x d U ∂μ := by
  intro μ
  let X := fun U : Configuration g l => symE (tsite l n) U - sliceMean μ
  have cx : Continuous X := (symE_continuous _).sub continuous_const
  have co := orbitPrice_continuous S x d
  have hi : Integrable (fun U => X U * orbitPrice S x d U) μ := wilsonRealInt (cx.mul co)
  have hm : 0 ≤ sliceMean μ := integral_nonneg fun U => symE_nonnegative _ _
  have hp : Integrable (fun U => X U * plaqEnergy x d U) μ := wilsonRealInt (cx.mul (plaqEnergy_continuous x d))
  unfold liveFaceRead faceRead
  simp_rw [mul_sub _ (plaqEnergy _ _ _)]
  rw [integral_sub hp hi,
    sub_sub_cancel,← integral_const_mul]
  apply integral_mono hi (wilsonRealInt (co.const_mul _))
  intro U
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ hm).trans (symE_bounded _ _))
    (residualPrice_bounds S _).1

theorem liveFace_uniform (hg : g.IsSimple) :
    ∀ᶠ β : ℝ in atTop, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 3 ≤ h → β ≤ (l.val:ℝ) →
    let μ := wilsonLaw g l β haar
    ∃ (x : Site l) (d : Directions), (x = 0 ∨ (d.val.2 = timeAxis ∧ x = 0-eT l)) ∧
      ∀ S : ContactSplit (gaugeCore g), sliceF μ 4 / 12 ≤ liveFaceRead μ 4 x d S := by
  obtain ⟨b,bp,base⟩ := uniform_four haar hg
  obtain ⟨δ,hd,D,_,bound⟩ := residualPrice_mean g haar
  have small : Tendsto (fun β : ℝ => β^2 * (24 * (2 * Real.exp (D-β/2*δ)))) atTop (𝓝 0) := by
    have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (δ/2)
      (half_pos hd)).const_mul (48 * Real.exp D)
    rw [mul_zero] at a
    refine a.congr fun y => ?_
    rw [show D-y/2*δ = D + (-(δ/2)*y) by ring,Real.exp_add,Real.rpow_two]
    ring
  filter_upwards [base,small.eventually (gt_mem_nhds (by positivity : 0 < b/12)),
    eventually_ge_atTop (2:ℝ)] with β h4 he hb l h hl hh fit
  intro μ
  obtain ⟨x,d,loc,w⟩ := faceRead_witness haar l β 4
  refine ⟨x,d,loc,fun S => ?_⟩
  have upper : β^2 * (faceRead μ 4 x d - liveFaceRead μ 4 x d S) ≤ b/12 :=
    le_trans (mul_le_mul_of_nonneg_left ((liveFace_cost haar β 4 x d S).trans
      (mul_le_mul_of_nonneg_left (bound l h hl (by omega) β hb fit x d S)
        (by norm_num))) (sq_nonneg β)) he.le
  have lower : b ≤ β^2 * sliceF μ 4 := h4 l h hl hh fit
  have cost : faceRead μ 4 x d - liveFaceRead μ 4 x d S ≤ sliceF μ 4/12 := by
    apply le_of_mul_le_mul_left _ (by have : 0 < β := by linarith
                                      exact pow_pos this 2)
    linarith
  change sliceF μ 4 / 6 ≤ faceRead μ 4 x d at w
  linarith

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.liveFace_uniform
