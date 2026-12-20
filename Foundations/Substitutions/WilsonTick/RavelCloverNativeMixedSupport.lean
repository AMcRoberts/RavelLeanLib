import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedComparison

/-! # Temporal support margins at every suitable box and uniformly in the volume limit -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


variable {t : WilsonFamily.SeparatedTest 2}

theorem radius_floor (t : WilsonFamily.SeparatedTest 2) (w : Points 2 → ℝ)
    (c : Continuous w) (pos : ∀ x ∈ tsupport t, 0 < w x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧ ∀ x ∈ tsupport t, r ≤ w x := by
  by_cases h : (tsupport t).Nonempty
  · obtain ⟨x,hx,lo⟩ := t.hasCompactSupport.isCompact.exists_isMinOn h c.continuousOn
    exact ⟨min traceRadius (w x),lt_min radius_pos (pos x hx),min_le_left _ _,
      fun _ hy => (min_le_right _ _).trans (lo hy)⟩
  exact ⟨traceRadius,radius_pos,le_rfl,fun x hx => (h ⟨x,hx⟩).elim⟩

theorem fixed_floor (ht : apartTime t) (fit : (family g slope).suitable p t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧ ∀ x ∈ tsupport t, r ≤ clockRadius p x := by
  apply radius_floor _ _ (radius_continuous p)
  intro x hx
  have e := (box_iff g slope t p).mp fit x hx
  have m : clockDistance x < 2*((p:ℝ)+1) := abs_lt.mpr
    ⟨by linarith [e 0 timeAxis,e 1 timeAxis],by linarith [e 0 timeAxis,e 1 timeAxis]⟩
  exact lt_min radius_pos (half_pos (lt_min (ht x hx) (sub_pos.mpr m)))

theorem outer_floor (ht : apartTime t) (ho : StrictMono o) :
    ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧
      ∀ᶠ i in atTop, ∀ x ∈ tsupport t, r ≤ clockRadius (o i) x := by
  obtain ⟨r,rp,fit,gap⟩ := radius_floor t (fun x => clockDistance x / 2)
    (clock_continuous.div_const _) (fun x hx => half_pos (ht x hx))
  obtain ⟨B,b⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    clock_continuous.continuousOn
  refine ⟨r,rp,fit,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop.comp ho.tendsto_atTop).eventually_gt_atTop B]
    with i hi x hx
  have u := (le_abs_self _).trans (show |clockDistance x| ≤ B from b x hx)
  change B < (o i:ℝ) at hi
  rw [clockRadius,min_eq_left
    (show clockDistance x ≤ 2*((o i:ℝ)+1)-clockDistance x by linarith)]
  exact le_min fit (gap x hx)

theorem support_gap {r : ℝ} (fl : ∀ y ∈ tsupport t, r ≤ clockRadius p y)
    {z : Sites g slope N p 2} (nz : Recut.testWeights g slope t N p z ≠ 0) :
    Gap N r (z 1) (z 0) := by
  have h : t (pairPlace (criticalFamily g slope) N p z) ≠ 0 := by
    intro zero
    apply nz
    exact mul_eq_zero_of_right _ zero
  have a := fl _ (subset_tsupport _ h)
  rw [radius_at_pair (g := g) (slope := slope) (N := N) (p := p) z] at a
  exact (le_div_iff₀' (by positivity : 0 < 2*((N:ℝ)+2))).mp (a.trans (min_le_right _ _))

theorem mixed_cap (hg : g.IsSimple) (hs : 0 < slope) (v : Letters 2)
    (canon : ∀ i, v i ≠ some none) (someScaled : ∃ i, Scaled (v i))
    {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    ∃ B : ℝ, ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p 2,
      Gap N r (z 1) (z 0) → ‖entry g slope v N p z‖ ≤ B := by
  obtain ⟨B,_,h⟩ := mixed_strip hg hs rp fit
  refine ⟨B,?_⟩
  filter_upwards [h] with N cap p z gap
  have eq : entry g slope v N p z = duo g slope N p (v 0) (v 1) (z 0) (z 1) := by
    unfold duo
    rw [show ![v 0,v 1] = v by funext j; fin_cases j <;> rfl,
      show ![z 0,z 1] = z by funext j; fin_cases j <;> rfl]
  rw [eq]
  obtain ⟨i,hv⟩ := someScaled
  fin_cases i
  · rw [duo_swap]
    exact cap _ _ _ (canon _) hv _ _ gap
  · unfold Gap at gap
    rw [ticks_reverse] at gap
    exact cap _ _ _ (canon _) hv _ _ gap

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
