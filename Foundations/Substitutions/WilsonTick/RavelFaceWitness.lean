import Foundations.Substitutions.WilsonTick.RavelMovingWitness

/-! # Locating the positive four-step read on the actual incident plaquettes -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {β : ℝ}
  (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

def faceRead (μ : Measure (Configuration g l)) (n : ℕ) (x : Site l) (d : Directions) :=
  ∫ U, (symE (tsite l n) U - sliceMean μ) * plaqEnergy x d U ∂μ

omit [haar.IsHaarMeasure] in
theorem faceRead_sum (l : ℕ+) (β : ℝ) (n : ℕ) :
    let μ := wilsonLaw g l β haar
    sliceF μ n = ∑ d : Directions, if d.val.2 = timeAxis then
      (faceRead μ n 0 d + faceRead μ n (0-eT l) d)/2 else faceRead μ n 0 d := by
  intro μ
  let X := fun U : Configuration g l => symE (tsite l n) U - sliceMean μ
  have cx : Continuous X := (symE_continuous _).sub continuous_const
  have z : (∫ U, X U ∂μ) = 0 := by
    unfold X
    rw [integral_sub (wilsonRealInt (symE_continuous _)) (integrable_const _),
      integral_const,probReal_univ,one_smul,sliceMean_eq,sub_self]
  let P := fun (x : Site l) d (U : Configuration g l) => X U * plaqEnergy x d U
  have hi (x d) : Integrable (P x d) μ := wilsonRealInt (cx.mul (plaqEnergy_continuous _ _))
  let Y := fun (d : Directions) (U : Configuration g l) =>
    if d.val.2 = timeAxis then (P 0 d U + P (0-eT l) d U)/2 else P 0 d U
  have hy (d) : Integrable (Y d) μ := by
    unfold Y
    split_ifs
    · exact ((hi _ _).add (hi _ _)).div_const _
    · exact hi _ _
  have eq (U : Configuration g l) :
      (symE 0 U - sliceMean μ)*X U = (∑ d, Y d U) - X U * sliceMean μ := by
    rw [mul_comm,mul_sub]
    congr 1
    unfold symE spatialE temporalE
    rw [← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    unfold Y P
    split_ifs <;> ring
  change (∫ U, (symE 0 U - sliceMean μ)*X U ∂μ) = _
  simp_rw [eq]
  rw [integral_sub (integrable_finsetSum _ fun d _ => hy d)
    ((wilsonRealInt cx).mul_const _),integral_mul_const,z,zero_mul,sub_zero,
    integral_finsetSum _ fun d _ => hy d]
  apply Finset.sum_congr rfl
  intro d _
  unfold Y
  split_ifs
  · rw [integral_div, integral_add (hi _ _) (hi _ _)]
    rfl
  · rfl

omit [haar.IsHaarMeasure] in
theorem faceRead_witness (l : ℕ+) (β : ℝ) (n : ℕ) :
    let μ := wilsonLaw g l β haar
    ∃ (x : Site l) (d : Directions), (x = 0 ∨ (d.val.2 = timeAxis ∧ x = 0-eT l)) ∧
      sliceF μ n / 6 ≤ faceRead μ n x d := by
  intro μ
  by_contra! h
  have bad : sliceF μ n < ∑ _ : Directions, sliceF μ n / 6 := by
    conv => lhs; rw [faceRead_sum haar l β n]
    apply Finset.sum_lt_sum_of_nonempty ⟨baseFace,Finset.mem_univ _⟩
    intro d _
    split_ifs with hd
    · exact by linarith [h 0 d (.inl rfl),h (0-eT l) d (.inr ⟨hd,rfl⟩)]
    · exact h 0 d (.inl rfl)
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide,
    nsmul_eq_mul] at bad
  norm_num at bad
  linarith

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.faceRead_witness
