import Foundations.Substitutions.WilsonTick.RavelWilsonCutTransfer
import Foundations.Substitutions.WilsonTick.RavelTraceModes

/-! # Moving the full crossing square with the trace maximum -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ} {ρ : Measure ℝ}
  {r : ℕ → ℝ} {hs : 0 < slope}

theorem PeakLimit.moving_address (L : PeakLimit g slope hs N p r ρ)
    (hN : Tendsto N atTop atTop) (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (shrinks : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) (j : ℕ → ℕ)
    (tu : Tendsto (fun i => (j i:ℝ) * (resolution (N i) (r i))⁻¹) atTop (𝓝 t)) :
    Tendsto (fun i => scaledTrace g slope (N i) (p i) (r i) (j i))
      atTop (𝓝 (energyRead ρ t)) := by
  let u := fun i => (j i:ℝ) * (resolution (N i) (r i))⁻¹
  have c := L.moving t ht u tu
  have b := (((tu.mul shrinks).const_add 1).mul c)
  rw [mul_zero,add_zero,one_mul] at b
  have small := tu.mul shrinks
  rw [mul_zero] at small
  have low := tu.pos_mul_atTop ht mesh
  have bounds : ∀ᶠ i in atTop, let m := cooled (scaledLaw g hs (N i) (p i) (r i)) (u i)
      let X := scaledTrace g slope (N i) (p i) (r i) (j i)
      m ≤ X ∧ X ≤ (1+u i*r i)*m := by
    filter_upwards [hr,hN.eventually_ge_atTop 1,small.eventually (gt_mem_nhds zero_lt_one),
      low.eventually_ge_atTop 3] with i ri hn lt high
    have hp := ri.1
    have rp : 0 < resolution (N i) (r i) := by unfold resolution; positivity
    rw [mul_assoc,inv_mul_cancel₀ rp.ne',mul_one] at high
    have lo : 3 ≤ j i := by exact_mod_cast high
    have le : (j i:ℝ) ≤ (N i:ℝ)+2 := by
      unfold resolution at lt
      field_simp at lt
      linarith
    have fit : 2*j i ≤ (ravelLattice g slope (N i) (p i)).val := by
      rw [show (ravelLattice g slope (N i) (p i)).val = _ from ravel_lattice_even slope _ _]
      exact Nat.mul_le_mul_left _ (le_trans (by exact_mod_cast le : j i ≤ N i + 2)
        (le_mul_of_one_le_left (by omega) (by omega)))
    have e := scaledLaw_eq g hs hn ri.1 _ lo fit
    refine ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (cooled_nonneg _ _))⟩
    have eq : ((ravelLattice g slope (N i) (p i)).val:ℝ) * (resolution (N i) (r i))⁻¹ =
        2 * ((p i:ℝ)+1) / r i := by
      rw [show (ravelLattice g slope (N i) (p i)).val = _ from ravel_lattice_even slope _ _]
      unfold resolution
      push_cast
      have := ri.1
      field_simp
    rw [eq]
    have hp := ri.1
    change 2*u i / (2*((p i:ℝ)+1)/r i) ≤ u i*r i
    rw [div_div_eq_mul_div,mul_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    have ui : 0 ≤ u i := by unfold u resolution; positivity
    exact div_le_self (by positivity) (by simp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' c b (bounds.mono fun i h => h.1)
    (bounds.mono fun i h => h.2)


theorem PeakLimit.square (L : PeakLimit g slope hs N p r ρ)
    (hN : Tendsto N atTop atTop) (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (shrinks : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => meshSquare g slope (N i) (p i) (r i*t))
      atTop (𝓝 (t^8 * localSquare (energyRead ρ) t)) := by
  let j := fun i => oddAddress (N i) (r i*t)
  let k := fun i => oddAddress (N i) (r i*(2*t))
  let u := fun i => j i + 2*(k i-j i)
  have ps := hr.mono fun _ h => h.1
  have a := scaled_address_limit ps mesh ht
  have b := scaled_address_limit ps mesh (by positivity : 0 < 2*t)
  have c : Tendsto (fun i => (u i:ℝ) * (resolution (N i) (r i))⁻¹) atTop (𝓝 (3*t)) := by
    rw [show 3*t = 2*(2*t)-t by ring]
    refine ((b.const_mul 2).sub a).congr' ?_
    filter_upwards [ps] with i hi
    have le : j i ≤ k i := by
      unfold j k oddAddress
      have e : t ≤ 2*t := by linarith
      have q : oddScale (r i*t) (N i) ≤ oddScale (r i*(2*t)) (N i) := Nat.floor_le_floor (by gcongr)
      omega
    unfold u
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub le]
    push_cast
    unfold j k
    ring
  have first := L.scaled_read hN hr mesh shrinks ht
  have second := L.scaled_read hN hr mesh shrinks (by positivity : 0 < 2*t)
  have third := L.moving_address hN hr mesh shrinks (by positivity : 0 < 3*t) u c
  refine ((zoom_scale_ratio hr shrinks ht).mul (first.sub ((second.const_mul 2).sub third))).congr' ?_
  filter_upwards [hr] with i hi
  have z := zoomWeight_pos hi.1 (hi.2.trans_lt radius_lt)
  simp only [scaledTrace,meshSquare,stripTrace,u,j,k,
    show 2*(r i*t) = r i*(2*t) by ring]
  field_simp
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.PeakLimit.square
