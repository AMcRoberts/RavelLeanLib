import Foundations.Substitutions.WilsonTick.RavelConditionalForce

/-! # Recover a preceding temporal face from a complete signed row -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def rawPrice (x : Site l) (i j : Axis) (U : Configuration g l) :=
  (gaugeCore g).price (plaquette U x i j)

theorem raw_cont (x : Site l) (i j : Axis) : Continuous (rawPrice (g := g) x i j) :=
  (gaugeCore g).continuous_price.comp (plaquette_continuous x i j)

theorem raw_pos (x : Site l) (i j : Axis) (U : Configuration g l) : 0 ≤ rawPrice x i j U :=
  ((gaugeCore g).price_range _).1

theorem raw_flip (x : Site l) (i j : Axis) (U : Configuration g l) :
    rawPrice x j i U = rawPrice x i j U := by
  have e : plaquette U x j i = (plaquette U x i j)⁻¹ := by unfold plaquette; group
  unfold rawPrice
  rw [e]
  exact (gaugeCore g).price_inv _

theorem field_sq (x : Site l) (i j : Axis) (U : Configuration g l) :
    ‖faceField U i j x‖^2 ≤ 2*rawPrice x i j U :=
  (pow_le_pow_left₀ (norm_nonneg _) ((gaugeCore g).curvature_norm (plaquette U x i j)) 2).trans_eq
    ((gaugeCore g).chord_price _)

def transverseCharge (x : Site l) (d : Directions) (U : Configuration g l) :=
  ((g.n+1:ℕ):ℝ) * transverseSize (framePlaquette x d U)^2

theorem transverse_control (x : Site l) (d : Directions) (U : Configuration g l) :
    2 * rawPrice x d.val.1 d.val.2 U ≤
      ‖faceField U d.val.1 d.val.2 x‖^2 + transverseCharge x d U := by
  have eq : framePlaquette x d U = rootFrame U x * plaquette U x d.val.1 d.val.2 * (rootFrame U x)⁻¹ := by
    simp only [framePlaquette,plaquette,gaugeAct]
    rw [add_right_comm x (Pi.single d.val.1 1) (Pi.single d.val.2 1)]
    group
  let G := gaugeCore g
  have e : ‖G.curvature (framePlaquette x d U)‖ = ‖faceField U d.val.1 d.val.2 x‖ := by
    rw [eq]
    exact (congrArg norm (G.curvature_conjugate _ _)).trans (G.norm_adjoint _ _)
  have b := (curvature_loss (framePlaquette x d U)).2
  change 2 * holonomyEnergy (framePlaquette x d U) - ‖G.curvature (framePlaquette x d U)‖^2 ≤
    transverseCharge x d U at b
  rw [e,show holonomyEnergy (framePlaquette x d U) = rawPrice x d.val.1 d.val.2 U from
    plaqEnergy_gauge x d (rootFrame U) U] at b
  linarith

private theorem norm2_add {V : Type} [NormedAddCommGroup V] (a b : V) :
    ‖a+b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,sq_nonneg (‖a‖-‖b‖)]

private theorem back_sq (x : Site l) (i j : Axis) (U : Configuration g l) :
    ‖covBack U j (faceField U i j) x‖^2 ≤
      4 * (rawPrice x i j U + rawPrice (x-Pi.single j 1) i j U) := by
  let y := x-Pi.single j 1
  let G := gaugeCore g
  have a := norm2_add (faceField U i j x) (-(G.adjoint (U (y,j))⁻¹ (faceField U i j y)))
  rw [norm_neg] at a
  have eq : ‖G.adjoint (U (y,j))⁻¹ (faceField U i j y)‖ = ‖faceField U i j y‖ := G.norm_adjoint _ _
  rw [eq] at a
  change ‖faceField U i j x - G.adjoint (U (y,j))⁻¹ (faceField U i j y)‖^2 ≤ _
  rw [sub_eq_add_neg]
  apply a.trans
  change _ ≤ 4 * (rawPrice x i j U + rawPrice y i j U)
  linarith [field_sq x i j U,field_sq y i j U]

def sidePrice (x : Site l) (i : Axis) (U : Configuration g l) :=
  ∑ j ∈ Finset.univ.erase timeAxis, (rawPrice x i j U + rawPrice (x-Pi.single j 1) i j U)

theorem temporal_bill (x : Site l) (i : Axis) (hi : i < timeAxis) (U : Configuration g l) :
    let y := x + eT l
    2 * rawPrice x i timeAxis U ≤
      8 * rawPrice y i timeAxis U + 64 * sidePrice y i U +
        2 * ‖curvatureDivergence (y,i) U‖^2 + transverseCharge x ⟨(i,timeAxis),hi⟩ U := by
  intro y
  let G := gaugeCore g
  let A := faceField U i timeAxis y
  let B := G.adjoint (U (x,timeAxis))⁻¹ (faceField U i timeAxis x)
  let D := curvatureDivergence (y,i) U
  let f := fun j => covBack U j (faceField U i j) y
  let J := Finset.univ.erase timeAxis
  let S := ∑ j ∈ J, f j
  have eq : D = S + (A-B) := by
    have a : f timeAxis = A-B := by
      change faceField U i timeAxis y - G.adjoint (U (y-eT l,timeAxis))⁻¹
        (faceField U i timeAxis (y-eT l)) = _
      rw [show y-eT l = x from add_sub_cancel_right _ _]
    rw [← a]
    exact (curvatureDivergence_eq U y i).trans
      (Finset.sum_erase_add _ f (Finset.mem_univ timeAxis)).symm
  have sum : ‖S‖^2 ≤ 16 * sidePrice y i U := by
    have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J f) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := J) (f := fun j => ‖f j‖))
    have c : (J.card:ℝ) ≤ 4 := by
      exact_mod_cast (Finset.card_le_univ J).trans_eq (show Fintype.card Axis = 4 from Fintype.card_fin _)
    apply h.trans
    apply (mul_le_mul c (Finset.sum_le_sum (s := J) (fun j _ => back_sq y i j U))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans_eq
    rw [← Finset.mul_sum]
    unfold sidePrice J
    ring
  have b : ‖B‖^2 ≤ 8*rawPrice y i timeAxis U + 64*sidePrice y i U + 2*‖D‖^2 := by
    have a := norm2_add (A+S) (-D)
    rw [norm_neg,show A+S + -D = B by rw [eq]; abel] at a
    have t : ‖A‖^2 ≤ 2*rawPrice y i timeAxis U := field_sq _ _ _ _
    linarith [norm2_add A S]
  have z : ‖B‖ = ‖faceField U i timeAxis x‖ := G.norm_adjoint _ _
  rw [z] at b
  exact (transverse_control x ⟨(i,timeAxis),hi⟩ U).trans (add_le_add b le_rfl)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.temporal_bill
