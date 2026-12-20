import Foundations.Substitutions.WilsonTick.RavelCloverSignal

/-! # Exact agreement at zero spatial momentum, before taking any limit -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

/-- Pulling a temporal test through a corner choice uses only its time bit. -/
theorem corner_test (w : ZMod l.val → ℝ) (U : Configuration g l) (b c : AxisBits)
    (h : b timeAxis = c timeAxis) :
    ∑ x : Site l, w (x timeAxis) * cornerAction x b U =
      ∑ x : Site l, w (x timeAxis) * cornerAction x c U := by
  unfold cornerAction
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun x d =>
    w (x timeAxis) * plaqEnergy (cornerBase x d c) d U)]
  refine Finset.sum_congr rfl fun d _ => ?_
  let z : Site l := cornerBase 0 d b - cornerBase 0 d c
  have tz : z timeAxis = 0 := by simp [z,cornerBase,h]
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => ?_
  have e : cornerBase (x+z) d c = cornerBase x d b := by
    funext i
    simp only [cornerBase,Pi.add_apply,z,Pi.sub_apply]
    abel
  change _ = w ((x+z) timeAxis) * plaqEnergy (cornerBase (x+z) d c) d U
  rw [e,Pi.add_apply,tz,add_zero]

theorem signed_zero_mode (w : ZMod l.val → ℝ) (U : Configuration g l) (b : AxisBits) :
    ∑ x : Site l, w (x timeAxis) * signedSlice b x U =
      ∑ x : Site l, w (x timeAxis) * symE x U := by
  let o := fun _ : Axis => false
  simp_rw [← signedSlice_front,signedSlice,← mul_div_assoc,mul_add]
  rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib]
  cases e : b timeAxis with
  | false =>
    rw [corner_test w U b o (by exact e),
      corner_test w U (turnBit timeAxis b) (turnBit timeAxis o) (by simp [turnBit,e,o])]
  | true =>
    rw [corner_test w U b (turnBit timeAxis o) (by simp [turnBit,e,o]),
      corner_test w U (turnBit timeAxis b) o (by simp [turnBit,e,o]),add_comm]

theorem clover_zero_mode (w : ZMod l.val → ℝ) (U : Configuration g l) :
    ∑ x : Site l, w (x timeAxis) * cloverEnergy x U =
      ∑ x : Site l, w (x timeAxis) * symE x U := by
  simp_rw [clover_as_slices,← mul_div_assoc,Finset.mul_sum]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [signed_zero_mode]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card AxisBits = 16 by decide,
    nsmul_eq_mul]
  push_cast
  ring

def timeProjection (μ : Measure (Configuration g l)) (Z : ℝ)
    (A : Site l → Configuration g l → ℝ) (w : ZMod l.val → ℝ) (U : Configuration g l) :=
  ∑ x : Site l, w (x timeAxis) * (Z * (A x U - sliceMean μ))

theorem projected_trace_eq (μ : Measure (Configuration g l)) (Z : ℝ) (w : ZMod l.val → ℝ)
    (U : Configuration g l) :
    timeProjection μ Z cloverEnergy w U = timeProjection μ Z symE w U := by
  unfold timeProjection
  simp_rw [mul_left_comm (w _) Z,mul_sub (w _)]
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    clover_zero_mode]

theorem projected_moments {ι : Type*} [Fintype ι] (μ : Measure (Configuration g l))
    (Z : ℝ) (w : ι → ZMod l.val → ℝ) (F : Configuration g l → ℝ) :
    (∫ U, F U * ∏ i, timeProjection μ Z cloverEnergy (w i) U ∂μ) =
      ∫ U, F U * ∏ i, timeProjection μ Z symE (w i) U ∂μ := by
  simp_rw [projected_trace_eq]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.projected_moments
