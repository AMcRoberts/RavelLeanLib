import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileUniform

/-! # From pointwise physical placements to a common clearance by compactness -/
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


theorem cut_shrink {x : Points d} {r s : ℝ} (le : s ≤ r) (h : AnyCut v i p r x) :
    AnyCut v i p s x := by
  obtain ⟨a,ha,b,lo,hi,q⟩ := h
  refine ⟨a,ha,b,le.trans lo,by linarith,fun j ne => ?_⟩
  obtain ⟨k,h₁,h₂⟩ := q j ne
  exact ⟨k,by linarith,by linarith⟩

theorem cut_near {x : Points d} {r : ℝ} (rp : 0 < r) (h : AnyCut v i p r x) :
    ∀ᶠ y in 𝓝 x, AnyCut v i p (r/2) y := by
  obtain ⟨a,ha,b,lo,hi,q⟩ := h
  have slot (j : Fin d) : ∀ᶠ y in 𝓝 x, j ≠ i → ∃ k : ℤ,
      b+r/2 ≤ y j a - y i a + k*(2*((p:ℝ)+1)) ∧
      y j a - y i a + k*(2*((p:ℝ)+1)) + r/2 ≤ b+((p:ℝ)+1) := by
    by_cases eq : j = i
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    obtain ⟨k,u,w⟩ := q j eq
    rw [along_time,along_time] at u w
    let f (y : Points d) := y j a - y i a + k*(2*((p:ℝ)+1))
    have c : Continuous f := by unfold f; fun_prop
    have left : b+r/2 < f x := by unfold f; linarith
    have right : f x < b+((p:ℝ)+1)-r/2 := by unfold f; linarith
    filter_upwards [c.continuousAt.eventually (Ioo_mem_nhds left right)] with y hy _
    exact ⟨k,hy.1.le,le_sub_iff_add_le.mp hy.2.le⟩
  filter_upwards [eventually_all.mpr slot] with y good
  refine ⟨a,ha,b,by linarith,by linarith,fun j ne => ?_⟩
  simp only [along_time]
  exact good j ne

def FitsCut (v : Letters d) (i : Fin d) (p : ℕ) (x : Points d) :=
  ∃ r : ℝ, 0 < r ∧ AnyCut v i p r x

theorem compact_cut (h : ∀ x ∈ tsupport t, FitsCut v i p x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧ ∀ x ∈ tsupport t, AnyCut v i p r x := by
  apply t.hasCompactSupport.isCompact.induction_on
    (p := fun S => ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧ ∀ x ∈ S, AnyCut v i p r x)
  · exact ⟨traceRadius,radius_pos,le_rfl,by simp⟩
  · rintro s u sub ⟨r,rp,fit,all⟩
    exact ⟨r,rp,fit,fun x hx => all x (sub hx)⟩
  · rintro s u ⟨r,rp,fit,all⟩ ⟨a,ap,_,other⟩
    refine ⟨min r a,lt_min rp ap,(min_le_left _ _).trans fit,fun x hx => ?_⟩
    exact hx.elim (fun e => cut_shrink (min_le_left _ _) (all x e))
      (fun e => cut_shrink (min_le_right _ _) (other x e))
  · intro x hx
    obtain ⟨r,rp,cut⟩ := h x hx
    exact ⟨{y | AnyCut v i p (r/2) y},mem_nhdsWithin_of_mem_nhds (cut_near rp cut),
      min (r/2) traceRadius,lt_min (half_pos rp) radius_pos,min_le_right _ _,
      fun _ e => cut_shrink (min_le_left _ _) e⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
