import Foundations.Substitutions.WilsonTick.RavelTraceModes

/-! # A volume-independent two-sided Wilson edit -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

section Matrix
open scoped Matrix.Norms.Frobenius
attribute [local instance] YM.Gauge.frobInner

theorem pair_price (G : YM.Gauge) (u P : G.El) :
    G.price (u*P) + G.price (u⁻¹*P) - 2*G.price P ≤ 2*G.price u := by
  let A := G.mat u - 1
  let d : ℝ := G.repDim
  have hd : 0 < d := Nat.cast_pos.mpr G.dimPos
  have h := real_inner_le_norm (A * G.mat P) A
  rw [YM.Gauge.frob_mul_eq _ _ (G.mat_mul_star P),← sq] at h
  have ch := G.chord_price u
  change (‖A‖/Real.sqrt d)^2 = _ at ch
  rw [div_pow,Real.sq_sqrt hd.le,div_eq_iff hd.ne'] at ch
  rw [ch] at h
  have eq : inner ℝ (A * G.mat P) A =
      2*(G.mat P).trace.re - (G.mat (u*P)).trace.re - (G.mat (u⁻¹*P)).trace.re := by
    change (A * G.mat P * star A).trace.re = _
    rw [Matrix.trace_mul_comm,← mul_assoc,show star A * A = 1+1-G.mat u-G.mat u⁻¹ by
      unfold A
      rw [star_sub,star_one,sub_mul,mul_sub,one_mul,G.mat_star_mul,mul_one,G.mat_inv]
      abel]
    simp only [sub_mul,add_mul,one_mul,Matrix.trace_sub,Matrix.trace_add,
      Complex.sub_re,Complex.add_re,G.mat_mul]
    ring
  rw [eq] at h
  apply le_of_mul_le_mul_right _ hd
  unfold YM.Gauge.price at *
  unfold d at *
  have pos : (0:ℝ) < G.repDim := Nat.cast_pos.mpr G.dimPos
  field_simp at h ⊢
  linarith

end Matrix

theorem price_rotate (G : YM.Gauge) (a b c d : G.El) :
    G.price (a*(b*(c⁻¹*d⁻¹))) = G.price (c*(b⁻¹*(a⁻¹*d))) := by
  rw [← G.price_inv (a * _),← G.price_conj d⁻¹ (_⁻¹)]
  congr 1
  group

variable {g : GaugeGroup} {l : ℕ+}

theorem first_axis_pair_cost (hl : 2 ≤ l.val) (x : Site l) (u : g.image) (U : Configuration g l) :
    linkActionChange (x,0) u U + linkActionChange (x,0) u⁻¹ U ≤ 24*(gaugeCore g).price u := by
  let G := gaugeCore g
  let V := fun v => editLink (x,0) v U
  let c := 2*G.price u
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (G.price_range _).1
  have sp (v : g.image) (y : Site l) (j : Axis) (hj : j ≠ 0) : V v (y,j) = U (y,j) := by
    simp [V,editLink,hj]
  have tm (v : g.image) (y : Site l) (hy : y ≠ x) : V v (y,0) = U (y,0) := by
    simp [V,editLink,hy]
  have own (v : g.image) : V v (x,0) = v * U (x,0) := by simp [V,editLink]
  have : Fact (1 < l.val) := ⟨hl⟩
  have step (j : Axis) : x + Pi.single j 1 ≠ x := by
    intro eq
    have h := congrFun (add_left_cancel (eq.trans (add_zero x).symm)) j
    simp at h
  let delta (y : Site l) (d : Directions) :=
    plaqEnergy y d (V u) - plaqEnergy y d U + (plaqEnergy y d (V u⁻¹) - plaqEnergy y d U)
  have per (d : Directions) (y : Site l) : delta y d ≤
      (if y=x then c else 0) + (if y=x-Pi.single d.val.2 1 then c else 0) := by
    have hj : d.val.2 ≠ 0 := (by decide : ∀ d : Directions, d.val.2 ≠ 0) d
    by_cases hi : d.val.1 = 0
    · change G.price (plaquette (V u) y d.val.1 d.val.2) - G.price (plaquette U y d.val.1 d.val.2) +
        (G.price (plaquette (V u⁻¹) y d.val.1 d.val.2) - G.price (plaquette U y d.val.1 d.val.2)) ≤ _
      rw [hi]
      have paid (p : g.image) : G.price (u*p) - G.price p + (G.price (u⁻¹*p) - G.price p) ≤ c := by
        dsimp [c]
        rw [show G.price (u*p) - G.price p + (G.price (u⁻¹*p) - G.price p) =
          G.price (u*p) + G.price (u⁻¹*p) - 2*G.price p by ring]
        exact pair_price G u p
      by_cases hy : y=x
      · subst y
        simp only [plaquette,sp _ _ _ hj,tm _ _ (step _),own,mul_assoc,if_true]
        apply le_trans _ (le_add_of_nonneg_right (by split <;> positivity))
        exact paid _
      rw [if_neg hy,zero_add]
      simp only [plaquette,sp _ _ _ hj,tm _ _ hy]
      by_cases hz : y=x-Pi.single d.val.2 1
      · rw [if_pos hz,eq_sub_iff_add_eq.mp hz,own,own]
        have turn (v : g.image) : G.price (U (y,0) * (U (y+Pi.single 0 1,d.val.2) *
            (v⁻¹ * (U (y,d.val.2))⁻¹))) = G.price (v * ((U (y+Pi.single 0 1,d.val.2))⁻¹ *
              ((U (y,0))⁻¹ * U (y,d.val.2)))) := price_rotate G _ _ _ _
        simp only [turn]
        simp only [mul_assoc]
        exact paid _
      · simp only [tm _ _ (fun e => hz (eq_sub_iff_add_eq.mpr e)),sub_self,add_zero,if_neg hz,le_refl]
    · have eq (v) : plaqEnergy y d (V v) = plaqEnergy y d U := by
        apply plaqEnergy_congr
        simp only [plaquette,sp _ _ _ hi,sp _ _ _ hj]
      unfold delta
      rw [eq,eq,sub_self,add_zero]
      split_ifs <;> positivity
  have row (d : Directions) : ∑ y, delta y d ≤ 2*c := by
    apply (Finset.sum_le_sum fun y _ => per d y).trans_eq
    rw [Finset.sum_add_distrib]
    simp [two_mul]
  rw [linkActionChange_eq,linkActionChange_eq,wilsonEnergy_eq_sum,wilsonEnergy_eq_sum,
    wilsonEnergy_eq_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    Fintype.sum_prod_type,Finset.sum_comm]
  apply (Finset.sum_le_sum fun d _ => row d).trans_eq
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide,nsmul_eq_mul]
  unfold c G
  push_cast
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.first_axis_pair_cost
