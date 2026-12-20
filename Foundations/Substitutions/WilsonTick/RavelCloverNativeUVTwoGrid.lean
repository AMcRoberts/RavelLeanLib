import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRounding

/-! # Comparison on a common physical interval for two Wilson laws -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


def pairedRead (g : GaugeGroup) (slope : ℝ) (N p A B : ℕ) (s t : ℝ) :=
  zoomWeight s * (atTime g slope N p t - atTime g slope A B t)

theorem paired_shift (hs : 0 < slope)
    (left : Regular g slope N p) (right : Regular g slope A B) (le : N ≤ A)
    (sm : s ∈ Ioc (0:ℝ) traceRadius) (st : s ≤ t) (fit : t ≤ traceRadius)
    (wide : 8 ≤ s*((N:ℝ)+2)) :
    |pairedRead g slope N p A B s s - pairedRead g slope N p A B s t| ≤
      driftPrice N s t := by
  have sp := sm.1
  have cmp : s*((N:ℝ)+2) ≤ s*((A:ℝ)+2) := by gcongr
  obtain ⟨lo,hi⟩ := shift_cost hs left sm st fit wide
  obtain ⟨lo',hi'⟩ := shift_cost hs right sm st fit (wide.trans cmp)
  have pc : driftPrice A s t ≤ driftPrice N s t := by
    unfold driftPrice
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [cmp]
  unfold pairedRead
  exact abs_le.mpr ⟨by linarith only [lo,hi',pc], by linarith only [lo',hi]⟩

theorem paired_panel (hs : 0 < slope)
    (left : Regular g slope N p) (right : Regular g slope A B) (le : N ≤ A)
    (sm : s ∈ Ioc (0:ℝ) traceRadius) (st : s ≤ t) (fit : t ≤ traceRadius)
    (wide : 8 ≤ s*((N:ℝ)+2)) :
    |(t-s)*pairedRead g slope N p A B s s -
      ∫ x in s..t, pairedRead g slope N p A B s x| ≤
        (t-s)*driftPrice N s t := by
  have sp := sm.1
  have mono (a b : ℕ) (h : N ≤ a) : AntitoneOn (atTime g slope a b) (uIcc s t) := by
    rw [uIcc_of_le st]
    intro x hx y hy xy
    have fit' : 2*oddScale y a+1 ≤ (b+1)*(a+2) :=
      (address_fit (sp.trans_le hy.1) (hy.2.trans fit)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))

    · have c : s*((N:ℝ)+2) ≤ x*((a:ℝ)+2) := by have xp := sp.trans_le hx.1; gcongr; exact hx.1
      have l : 1 ≤ oddScale x a := by
        apply Nat.le_floor
        push_cast
        linarith
      have m : oddScale x a ≤ oddScale y a := Nat.floor_le_floor (by gcongr)
      exact (read_order hs.le a b l m fit').2

  let f := pairedRead g slope N p A B s
  have ic : IntervalIntegrable f volume s t :=
    ((mono N p le_rfl).intervalIntegrable.sub (mono A B le).intervalIntegrable).const_mul _
  have e (x) (hx : x ∈ Icc s t) : |f s-f x| ≤ driftPrice N s t := by
    apply (paired_shift hs left right le sm hx.1 (hx.2.trans fit) wide).trans
    unfold driftPrice
    gcongr
    exact hx.2
  have a := intervalIntegral.integral_mono_on st
    (intervalIntegrable_const (c := f s-driftPrice N s t)) ic
    (fun x h => sub_le_comm.mp (abs_le.mp (e x h)).2)
  have b := intervalIntegral.integral_mono_on st ic
    (intervalIntegrable_const (c := f s+driftPrice N s t))
    (fun x h => show f x ≤ f s+driftPrice N s t by linarith only [(abs_le.mp (e x h)).1])
  simp only [intervalIntegral.integral_const,smul_eq_mul] at a b
  change |(t-s)*f s - ∫ x in s..t, f x| ≤ _
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.paired_panel
