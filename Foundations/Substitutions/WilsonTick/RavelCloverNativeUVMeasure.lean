import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVHankel

/-! # A positive tangent measure from the native clover insertion itself -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {N p : ℕ → ℕ} {r : ℕ → ℝ}


theorem ultralimit (hg : g.IsSimple) (hs : 0 < slope) (h : Run g slope N p r)
    (U : Ultrafilter ℕ) (fine : (U : Filter ℕ) ≤ atTop) :
    ∃ G : ℝ → ℝ, ∀ t : ℝ, 0 < t →
      Tendsto (fun i => profile g slope N p r i t) (U : Filter ℕ) (𝓝 (G t)) := by
  classical
  have ex (t : ℝ) : ∃ z : ℝ, 0 < t →
      Tendsto (fun i => profile g slope N p r i t) (U : Filter ℕ) (𝓝 z) := by
    by_cases tp : 0 < t
    · obtain ⟨v,_,hv⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2/t^8)).ultrafilter_le_nhds
        (U.map (fun i => profile g slope N p r i t)) (by
          change Filter.map (fun i => profile g slope N p r i t) (U : Filter ℕ) ≤ 𝓟 (Icc 0 (2/t^8))
          rw [le_principal_iff]
          exact Filter.eventually_map.mpr (fine ((profile_cap h hg hs tp).mono
            fun _ a => ⟨a.1,a.2.1⟩)))
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun e => (tp e).elim⟩
  exact Classical.axiomOfChoice ex

theorem tangent_measure (hg : g.IsSimple) (hs : 0 < slope) (h : Run g slope N p r)
    {U : Filter ℕ} [U.NeBot] (fine : U ≤ atTop)
    (lim : ∀ t : ℝ, 0 < t → Tendsto (fun i => profile g slope N p r i t) U (𝓝 (G t))) :
    ∃ ν : Measure ℝ, IsFiniteMeasureOnCompacts ν ∧ TraceTouch ν ∧
      ∀ t : ℝ, 0 < t → G t = energyRead ν t := by
  have nn (t : ℝ) (tp : 0 < t) : 0 ≤ G t :=
    ge_of_tendsto (lim t tp) (fine ((profile_cap h hg hs tp).mono fun _ b => b.1))
  have down : AntitoneOn G (Ioi 0) := fun _ sx _ sy le =>
    le_of_tendsto_of_tendsto (lim _ sy) (lim _ sx) (fine (profile_order h hs sx le))
  obtain ⟨ν,vc,vn,eq⟩ := trace_kernel_laplace_measure G nn down (hankel hg hs h fine lim)
  have cut : HasEnergyCutoffs ν := by
    intro t ht
    rw [eq t ht]
    exact ENNReal.ofReal_lt_top
  have read (t : ℝ) (ht : 0 < t) : G t = energyRead ν t := by
    rw [energyRead_eq cut ht,eq t ht,ENNReal.toReal_ofReal (nn t ht)]
  refine ⟨ν,vc,⟨vn,cut,?_,?_⟩,read⟩
  · rw [← read 1 one_pos]
    apply tendsto_nhds_unique (lim 1 one_pos)
    simpa only [profile,atTime,mul_one,signal] using (h.peak.mono_left fine)
  intro t ht
  rw [← read t ht]
  have ratio := (zoom_scale_ratio (Eventually.of_forall h.domain) h.small ht).mono_left fine
  exact le_of_tendsto (ratio.mul (lim t ht))
    (fine ((profile_cap h hg hs ht).mono fun _ b => b.2.2))

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
