import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileSpan

/-! # Uniform periodic clearance from a distinguished insertion on the whole support -/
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


variable {i : Fin d} {v : Letters d} {t : WilsonFamily.SeparatedTest d}


def ClearSlot (i : Fin d) (t : WilsonFamily.SeparatedTest d) :=
  ∀ y ∈ tsupport t, ∀ j ≠ i, y j timeAxis ≠ y i timeAxis

def SafeSpan (i : Fin d) (p : ℕ) (t : WilsonFamily.SeparatedTest d) :=
  ∀ y ∈ tsupport t, Span i p y 0

theorem clear_end (edge : EndSupport i t) : ClearSlot i t := by
  intro y hy j ne
  rcases edge y hy with e|e
  · exact (e j ne).ne'
  exact (e j ne).ne

theorem reserve_floor (fit : (family g slope).suitable p t) (clear : ClearSlot i t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧ 2*r ≤ (p:ℝ)+1 ∧
      ∀ y ∈ tsupport t, Reserve i p y r r := by
  have each (j : Fin d) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ tsupport t, j ≠ i →
      r+r ≤ offset i p y j ∧ offset i p y j+r+r ≤ 2*((p:ℝ)+1) := by
    by_cases eq : j = i
    · exact Eventually.of_forall fun _ _ _ ne => (ne eq).elim
    by_cases e : (tsupport t).Nonempty
    · let H := 2*((p:ℝ)+1)
      let f := fun y : Points d => min |deltaTime i j y| (H - |deltaTime i j y|)
      have c : Continuous f := by unfold f deltaTime; fun_prop
      obtain ⟨x,hx,lo⟩ := t.hasCompactSupport.isCompact.exists_isMinOn e c.continuousOn
      have b := (box_iff g slope t p).mp fit x hx
      have pos : 0 < f x := by
        refine lt_min (abs_pos.mpr (sub_ne_zero.mpr (clear x hx j eq))) (sub_pos.mpr ?_)
        unfold deltaTime H
        exact abs_lt.mpr ⟨by linarith [b i timeAxis,b j timeAxis],
          by linarith [b i timeAxis,b j timeAxis]⟩
      filter_upwards [Ioc_mem_nhdsGT (half_pos pos)] with r hr y hy _
      have bnd : 2*r ≤ f y := (by linarith [hr.2] : 2*r ≤ f x).trans (lo hy)
      obtain ⟨l,h⟩ := le_min_iff.mp bnd
      unfold H at h
      unfold offset turn
      split
      · next neg =>
        rw [abs_of_neg neg] at l h
        push_cast
        constructor <;> linarith
      · next non =>
        rw [abs_of_nonneg (le_of_not_gt non)] at l h
        push_cast
        constructor <;> linarith
    exact Eventually.of_forall fun _ _ hy _ => (e ⟨_,hy⟩).elim
  obtain ⟨r,⟨rp,upper⟩,bounds⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 (min traceRadius (1/2))
    from Ioc_mem_nhdsGT (lt_min radius_pos (by norm_num))).and (eventually_all.mpr each)).exists
  exact ⟨r,rp,upper.trans (min_le_left _ _),
    by linarith [upper.trans (min_le_right _ _),Nat.cast_nonneg (α := ℝ) p],
    fun y hy j => bounds j y hy⟩

theorem pad_small {r : ℝ} (rp : 0 < r) : ∀ᶠ N in atTop, 0 < tickPad N ∧ 2*tickPad N < r := by
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have zero : Tendsto tickPad atTop (𝓝 0) := tendsto_const_nhds.div_atTop far
  filter_upwards [zero.eventually (gt_mem_nhds (half_pos rp))] with N h
  exact ⟨by unfold tickPad; positivity,by linarith⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
