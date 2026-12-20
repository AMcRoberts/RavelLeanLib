import Foundations.Substitutions.WilsonTick.RavelWilsonResponse

/-! # Local action cost of a temporal link resampling -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

private theorem price_increment (G : YM.Gauge) (a b : G.El) :
    G.price (a*b) - G.price b ≤ 2 * G.chord a := by
  have t := G.chord_triangle a b
  have e := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr t)
    (add_nonneg (G.chord_nonneg (a*b)) (G.chord_nonneg b))
  have f := mul_le_mul_of_nonneg_left (add_le_add (G.chord_le_two (a*b))
    (G.chord_le_two b)) (G.chord_nonneg a)
  nlinarith [G.chord_price (a*b),G.chord_price b]

private theorem price_middle (G : YM.Gauge) (a b c d u : G.El) :
    G.price (a * (u*b * (c⁻¹*d⁻¹))) - G.price (a * (b * (c⁻¹*d⁻¹))) ≤ 2 * G.chord u := by
  have e := price_increment G (a*u*a⁻¹) (a * (b * (c⁻¹*d⁻¹)))
  rw [G.chord_conj,show (a*u*a⁻¹)*(a*(b*(c⁻¹*d⁻¹))) = a*(u*b*(c⁻¹*d⁻¹)) by group] at e
  exact e

private theorem price_last (G : YM.Gauge) (a b c d u : G.El) :
    G.price (a * (b * (c⁻¹*(u*d)⁻¹))) - G.price (a * (b * (c⁻¹*d⁻¹))) ≤ 2 * G.chord u := by
  have e := price_increment G u (a*(b*(c⁻¹*d⁻¹)))⁻¹
  rw [G.price_inv,← G.price_inv (u * _),
      show (u * (a*(b*(c⁻¹*d⁻¹)))⁻¹)⁻¹ = a*(b*(c⁻¹*(u*d)⁻¹)) by group] at e
  exact e

theorem temporal_link_cost (hl : 2 ≤ l.val) (x : Site l) (u : g.image) (U : Configuration g l) :
    wilsonEnergy (editLink (x,timeAxis) u U) - wilsonEnergy U ≤ 24 * (gaugeCore g).chord u := by
  let G := gaugeCore g
  let V := editLink (x,timeAxis) u U
  let c := G.chord u
  have hc : 0 ≤ c := G.chord_nonneg u
  have sp (y : Site l) (j : Axis) (hj : j ≠ timeAxis) : V (y,j) = U (y,j) := by
    simp [V,editLink,hj]
  have tm (y : Site l) (hy : y ≠ x) : V (y,timeAxis) = U (y,timeAxis) := by
    simp [V,editLink,hy]
  have own : V (x,timeAxis) = u * U (x,timeAxis) := by simp [V,editLink]
  have : Fact (1 < l.val) := ⟨hl⟩
  have step (j : Axis) : x + Pi.single j 1 ≠ x := by
    intro eq
    have h := congrFun (add_left_cancel (eq.trans (add_zero x).symm)) j
    simp at h
  have per (d : Directions) (y : Site l) :
      plaqEnergy y d V - plaqEnergy y d U ≤
        (if y=x then 2*c else 0) + (if y=x-Pi.single d.val.1 1 then 2*c else 0) := by
    have hi := directions_fst_ne d
    by_cases hj : d.val.2 = timeAxis
    · change G.price (plaquette V y d.val.1 d.val.2) - G.price (plaquette U y d.val.1 d.val.2) ≤ _
      rw [hj,plaquette,plaquette,sp _ _ hi,sp _ _ hi]
      by_cases hy : y=x
      · subst y
        rw [tm _ (step _),own,if_pos rfl]
        refine (price_last G (U (x,d.val.1)) (U (x+Pi.single d.val.1 1,timeAxis))
          (U (x+Pi.single timeAxis 1,d.val.1)) (U (x,timeAxis)) u).trans ?_
        exact le_add_of_nonneg_right (by split <;> positivity)
      · rw [tm _ hy,if_neg hy,zero_add]
        by_cases hz : y=x-Pi.single d.val.1 1
        · rw [if_pos hz, (eq_sub_iff_add_eq.mp hz),own]
          exact price_middle G (U (y,d.val.1)) (U (x,timeAxis))
            (U (y+Pi.single timeAxis 1,d.val.1)) (U (y,timeAxis)) u
        · rw [tm _ (fun e => hz (eq_sub_iff_add_eq.mpr e)),if_neg hz,sub_self]
    · have eq : plaqEnergy y d V = plaqEnergy y d U := by
        apply plaqEnergy_congr
        simp only [plaquette,sp _ _ hj,sp _ _ hi]
      rw [eq,sub_self]
      split_ifs <;> positivity
  have row (d : Directions) :
      ∑ y, (plaqEnergy y d V - plaqEnergy y d U) ≤ 4*c := by
    apply (Finset.sum_le_sum fun y _ => per d y).trans_eq
    rw [Finset.sum_add_distrib]
    simp
    ring
  change wilsonEnergy V - wilsonEnergy U ≤ _
  rw [wilsonEnergy_eq_sum,wilsonEnergy_eq_sum,← Finset.sum_sub_distrib,
    Fintype.sum_prod_type,Finset.sum_comm]
  apply (Finset.sum_le_sum fun d _ => row d).trans_eq
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Directions = 6 by decide,nsmul_eq_mul]
  unfold c G
  push_cast
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.temporal_link_cost
