import Foundations.Substitutions.WilsonTick.FieldContinuumBlockMatch
import Foundations.Substitutions.WilsonTick.FieldContinuumSymmetricRotation

/-! Wilson child matching paid by the signed actions of the genuine
child laws. The rapid fluctuations are inside the average, and the
comparison charges the combination of the two assignments. -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin

noncomputable section

variable {a : Axis} {n : Side}

/-- The mixed seam action averaged over the two direct child rows. -/
def temporalParentMeanAction (β : ℝ) (X W : Leaf SUtwo a n) : ℝ :=
  ∫ p : Leaf SUtwo a n × Leaf SUtwo a n,
    (temporalRow β X p.1 * temporalRow β W p.2) *
      (β * stripContact X W p.1 p.2) ∂((trans n SUtwo a).prod (trans n SUtwo a))

theorem nonneg_density_exp_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d v : Ω → ℝ} (d0 : ∀ p, 0 ≤ d p)
    (iD : Integrable d μ) (iV : Integrable (fun p => d p * v p) μ)
    (iE : Integrable (fun p => d p * Real.exp (-v p)) μ)
    (mass : (∫ p, d p ∂μ) = 1) :
    Real.exp (-(∫ p, d p * v p ∂μ)) ≤ ∫ p, d p * Real.exp (-v p) ∂μ := by
  let M := ∫ p, d p * v p ∂μ
  have point (p : Ω) : Real.exp (-M) * ((1+M)*d p - d p*v p) ≤
      d p * Real.exp (-v p) := by
    have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (M-v p)) (Real.exp_pos (-M)).le
    rw [← Real.exp_add, show -M + (M-v p) = -v p by ring] at t
    calc
      _ = d p * (Real.exp (-M) * (M-v p+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t (d0 p)
  have I : (∫ p, Real.exp (-M) * ((1+M)*d p - d p*v p) ∂μ) ≤ _ :=
    integral_mono (((iD.const_mul (1+M)).sub iV).const_mul (Real.exp (-M))) iE point
  rw [integral_const_mul, integral_sub (iD.const_mul (1+M)) iV, integral_const_mul, mass,
    mul_one] at I
  change Real.exp (-M) * (1+M-M) ≤ _ at I
  rwa [add_sub_cancel_right, mul_one] at I

/-- The temporal law has a common child of mass at least one half of
the exponential of minus half the mean signed mixed action. -/
theorem temporal_parent_common_from_mean_action {β : ℝ} (hβ : 0 ≤ β)
    (X W : Leaf SUtwo a n) :
    Real.exp (-temporalParentMeanAction β X W / 2) / 2 ≤
      ∫ Y, min (temporalRow β X Y) (temporalRow β W Y) ∂trans n SUtwo a := by
  let ν := trans n SUtwo a
  let p := temporalRow β X
  let q := temporalRow β W
  let d (z : Leaf SUtwo a n × Leaf SUtwo a n) := p z.1 * q z.2
  let c (z : Leaf SUtwo a n × Leaf SUtwo a n) := p z.2 * q z.1
  let v (z : Leaf SUtwo a n × Leaf SUtwo a n) := β * stripContact X W z.1 z.2 / 2
  let affinity Y := Real.sqrt (p Y * q Y)
  have B := temporal_kernel_bounds (a := a) (n := n) hβ
  have G := temporal_kernel_ground (a := a) (n := n) hβ
  have col (s : Leaf SUtwo a n) : BM (temporalRow β s) :=
    Replica.bm_comp (temporal_row_bm_joint (a := a) (n := n) hβ)
      (φ := fun Y => (s,Y)) (measurable_const.prodMk measurable_id)
  have row0 (U Y : Leaf SUtwo a n) : 0 ≤ temporalRow β U Y := by
    rw [temporal_row_ground_density]
    exact B.rowDensity_nonneg G.weight U Y
  have pn : (∫ Y, p Y ∂ν) = 1 := by
    unfold p
    simp_rw [temporal_row_ground_density]
    exact B.rowDensity_one G.weight X
  have qn : (∫ Y, q Y ∂ν) = 1 := by
    unfold q
    simp_rw [temporal_row_ground_density]
    exact B.rowDensity_one G.weight W
  have dm : (∫ z, d z ∂(ν.prod ν)) = 1 := by unfold d; rw [integral_prod_mul p q,pn,qn,mul_one]
  have d0 (z : Leaf SUtwo a n × Leaf SUtwo a n) : 0 ≤ d z :=
    mul_nonneg (row0 _ _) (row0 _ _)
  have db : BM d :=
    (Replica.bm_comp (col X) measurable_fst).mul (Replica.bm_comp (col W) measurable_snd)
  have vi (z : Leaf SUtwo a n × Leaf SUtwo a n) :
      v z = (β / 2) * stripContact z.1 z.2 X W := by
    unfold v stripContact
    simp_rw [real_inner_comm]
    ring
  have vb : BM v := by
    rw [show v = _ from funext vi]
    exact stripContact_bm (β/2) X W
  have ab : BM affinity := by
    have b := (col X).mul (col W)
    obtain ⟨C,hC⟩ := b.2
    refine ⟨b.1.sqrt,Real.sqrt C,fun Y => ?_⟩
    change |Real.sqrt (p Y*q Y)| ≤ Real.sqrt C
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self (p Y*q Y)).trans (hC Y))
  have transfer (z : Leaf SUtwo a n × Leaf SUtwo a n) :
      d z * Real.exp (-(v z)) = affinity z.1 * affinity z.2 := by
    have e : c z = Real.exp (-β * stripContact X W z.1 z.2) * d z :=
      temporal_cross_cost β X W z.1 z.2
    have sqrt_eq : Real.sqrt (d z * c z) = d z * Real.exp (-(v z)) := by
      rw [e, show d z * (Real.exp (-β * stripContact X W z.1 z.2) * d z) =
        Real.exp (-β * stripContact X W z.1 z.2) * (d z)^2 by ring,
        Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq (d0 z), ← Real.exp_half]
      unfold v
      rw [show (-β * stripContact X W z.1 z.2) / 2 = -(β * stripContact X W z.1 z.2 / 2) by ring]
      exact mul_comm _ _
    rw [← sqrt_eq, show d z*c z = (p z.1*q z.1)*(p z.2*q z.2) by unfold d c; ring]
    exact Real.sqrt_mul (mul_nonneg (row0 _ _) (row0 _ _)) _
  have iE : Integrable (fun z => d z * Real.exp (-(v z))) (ν.prod ν) := by
    simp_rw [transfer]
    exact ab.int.mul_prod ab.int
  have J := nonneg_density_exp_mean d0 (db.int (μ := ν.prod ν)) (db.mul vb).int iE dm
  have mean : (∫ z, d z * v z ∂(ν.prod ν)) = temporalParentMeanAction β X W / 2 := by
    unfold v temporalParentMeanAction
    simp only [← mul_div_assoc,integral_div]
    rfl
  rw [mean] at J
  simp_rw [transfer] at J
  rw [integral_prod_mul affinity affinity, ← pow_two] at J
  have low : Real.exp (-temporalParentMeanAction β X W / 4) ≤ ∫ Y, affinity Y ∂ν := by
    apply le_of_sq_le_sq _ (integral_nonneg fun Y => Real.sqrt_nonneg _)
    rw [pow_two, ← Real.exp_add]
    have e : -temporalParentMeanAction β X W / 4 + -temporalParentMeanAction β X W / 4 =
        -temporalParentMeanAction β X W / 2 := by ring
    rw [e]
    simpa only [neg_div] using J
  have h := common_mass_of_affinity p q (Real.exp_pos (-temporalParentMeanAction β X W / 4))
    (row0 X) (row0 W) (col X).int (col W).int ab.int pn qn (by simpa only [mul_one] using low)
  rw [pow_two, ← Real.exp_add, mul_one,
    show -temporalParentMeanAction β X W / 4 + -temporalParentMeanAction β X W / 4 =
      -temporalParentMeanAction β X W / 2 by ring] at h
  exact h

end
end Foundations.Substitutions.WilsonTick
