import Foundations.Substitutions.WilsonTick.RavelSeparatedSignal

/-! # Transport of a spatial boundary defect into time-symmetric trace reads -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

theorem five_faces (G : YM.Gauge) (a b c d e f : G.El) (eq : a*b*c = d*e*f) :
    G.price a ≤ 5*(G.price b + G.price c + G.price d + G.price e + G.price f) := by
  have h : G.chord a ≤ G.chord d + G.chord e + G.chord f + G.chord c + G.chord b := by
    have er : a = d*e*f*c⁻¹*b⁻¹ := by rw [← eq]; group
    rw [er]
    have q := G.chord_triangle (d*e*f*c⁻¹) b⁻¹
    have r := G.chord_triangle (d*e*f) c⁻¹
    rw [G.chord_inv] at q r
    linarith [G.chord_triangle (d*e) f,G.chord_triangle d e]
  have sq := pow_le_pow_left₀ (G.chord_nonneg _) h 2
  nlinarith [G.chord_price a,G.chord_price b,G.chord_price c,G.chord_price d,G.chord_price e,
    G.chord_price f,sq_nonneg (G.chord b-G.chord c),sq_nonneg (G.chord b-G.chord d),
    sq_nonneg (G.chord b-G.chord e),sq_nonneg (G.chord b-G.chord f),
    sq_nonneg (G.chord c-G.chord d),sq_nonneg (G.chord c-G.chord e),
    sq_nonneg (G.chord c-G.chord f),sq_nonneg (G.chord d-G.chord e),
    sq_nonneg (G.chord d-G.chord f),sq_nonneg (G.chord e-G.chord f)]

private theorem pos_sp (x : Site l) (U : Configuration g l) : 0 ≤ spatialE x U :=
  Finset.sum_nonneg fun d _ => by split_ifs <;> first | exact le_rfl | exact plaqEnergy_nonneg _ _ _

private theorem pos_tm (x : Site l) (U : Configuration g l) : 0 ≤ temporalE x U :=
  Finset.sum_nonneg fun d _ => by split_ifs <;> first | exact le_rfl | exact plaqEnergy_nonneg _ _ _

theorem symE_nonnegative (x : Site l) (U : Configuration g l) : 0 ≤ symE x U :=
  add_nonneg (pos_sp _ _) (div_nonneg (add_nonneg (pos_tm _ _) (pos_tm _ _)) (by norm_num))

abbrev baseFace := spatialFace

theorem back_pay (x : Site l) (i : Axis) (hi : i < timeAxis) (U : Configuration g l) :
    (gaugeCore g).price (plaquette U x i timeAxis) ≤ 2 * symE (x + eT l) U := by
  let d : Directions := ⟨(i,timeAxis),hi⟩
  have le : plaqEnergy x d U ≤ temporalE x U := by
    have h := Finset.single_le_sum (f := fun a : Directions =>
      if a.val.2 = timeAxis then plaqEnergy x a U else 0)
      (fun _ _ => by split_ifs <;> first | exact le_rfl | exact plaqEnergy_nonneg _ _ _) (Finset.mem_univ d)
    rwa [if_pos (show d.val.2 = timeAxis from rfl)] at h
  change plaqEnergy x d U ≤ _
  rw [symE,add_sub_cancel_right]
  linarith [pos_sp (x+eT l) U,pos_tm (x+eT l) U]

private theorem top_pay (x : Site l) (U : Configuration g l) :
    (gaugeCore g).price (plaquette U x 0 1) ≤ symE x U := by
  have h := Finset.single_le_sum (f := fun a : Directions =>
      if a.val.2 = timeAxis then 0 else plaqEnergy x a U)
      (fun _ _ => by split_ifs <;> first | exact le_rfl | exact plaqEnergy_nonneg _ _ _) (Finset.mem_univ baseFace)
  rw [if_neg (by decide : baseFace.val.2 ≠ timeAxis)] at h
  exact h.trans (le_add_of_nonneg_right (div_nonneg (add_nonneg (pos_tm _ _) (pos_tm _ _)) (by norm_num)))

def capSite (l : ℕ+) : Fin 3 → Site l := ![0,Pi.single 0 1,Pi.single 1 1]

theorem cube_pays_boundary (U : Configuration g l) :
    plaqEnergy 0 baseFace U ≤ 25 * ∑ i : Fin 3, symE (capSite l i + eT l) U := by
  let G := gaugeCore g
  have h := five_faces G _ _ _ _ _ _ (cube_closure U 0 0 1 timeAxis)
  have conj (a i j : Axis) : G.price (transportedFace U 0 a i j) =
      G.price (plaquette U (0+Pi.single a 1) i j) := G.price_conj _ _
  rw [conj,conj,conj] at h
  apply h.trans
  rw [Fin.sum_univ_three]
  rw [show capSite l 0 = 0 from rfl,show capSite l 1 = Pi.single 0 1 from rfl,
    show capSite l 2 = Pi.single 1 1 from rfl]
  simp only [zero_add]
  have h0 := back_pay (0 : Site l) 0 (by decide) U
  have h1 := back_pay (0 : Site l) 1 (by decide) U
  rw [zero_add] at h0 h1
  unfold G
  rw [show (Pi.single timeAxis 1 : Site l) = eT l from rfl]
  linarith [back_pay (Pi.single 0 1) 1 (by decide) U,back_pay (Pi.single 1 1) 0 (by decide) U,
    top_pay (eT l) U,symE_nonnegative (Pi.single 0 1 + eT l) U,
    symE_nonnegative (Pi.single 1 1 + eT l) U]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.cube_pays_boundary
