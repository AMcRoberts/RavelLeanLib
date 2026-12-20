import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVMoving

/-! # Sharp transfer of recurrent peaks and a uniform separation from saturation -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

theorem recurrent_half (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius)
    (hit : Recurrent g slope m o r) : 1/2 ≤ zoomWeight r * G r := by
  by_contra! small
  obtain ⟨_,ha,U,hU,upper⟩ := eventually_prod_iff.mp
    ((moving_signal hg hs L R rp fit).eventually (gt_mem_nhds small))
  obtain ⟨a,⟨s,mem,band⟩,good⟩ := ((hit {s | U s} hU).and_eventually ha).exists
  exact band.2.2.2.1.not_ge (upper good mem).le

theorem sharp (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (occ : Occupied g slope m o)
    {A : ℝ} (lim : UVRead G A) : 1/2 ≤ A := by
  by_contra! low
  obtain ⟨δ,dp,close⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (lim.eventually (gt_mem_nhds low))
  obtain ⟨r,⟨rp,w⟩,hit⟩ := occ (min (δ/2) traceRadius) (lt_min (half_pos dp) radius_pos)
  obtain ⟨rd,fit⟩ := le_min_iff.mp w
  have a : zoomWeight r * G r < 1/2 := close (show r ∈ Ioo 0 δ from ⟨rp,by linarith⟩)
  exact a.not_ge (recurrent_half hg hs L R rp fit hit)

theorem compact_ceiling (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {S : Set ℝ} (compact : IsCompact S)
    (range : S ⊆ Ioc (0:ℝ) traceRadius) {b : ℝ}
    (avoid : ∀ r ∈ S, zoomWeight r * G r < b) :
    ∃ c < b, ∀ᶠ a in nested, ∀ r ∈ S, zoomWeight r * sample g slope m o a r ≤ c := by
  apply compact.induction_on
    (p := fun T => ∃ c < b, ∀ᶠ a in nested, ∀ r ∈ T, zoomWeight r * sample g slope m o a r ≤ c)
  · exact ⟨b-1,by linarith,by simp⟩
  · rintro s t st ⟨c,cb,h⟩
    exact ⟨c,cb,h.mono (fun _ p r hr => p r (st hr))⟩
  · rintro s t ⟨c,cb,h⟩ ⟨d,db,k⟩
    refine ⟨max c d,max_lt cb db,?_⟩
    filter_upwards [h,k] with a u v r hr
    exact hr.elim (fun e => (u r e).trans (le_max_left _ _))
      (fun e => (v r e).trans (le_max_right _ _))
  · intro r hr
    obtain ⟨c,rc,cb⟩ := exists_between (avoid r hr)
    obtain ⟨_,ha,U,hU,upper⟩ := eventually_prod_iff.mp
      ((moving_signal hg hs L R (range hr).1 (range hr).2).eventually (gt_mem_nhds rc))
    exact ⟨{s | U s},mem_nhdsWithin_of_mem_nhds hU,c,cb,
      ha.mono (fun _ e _ h => (upper e h).le)⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
