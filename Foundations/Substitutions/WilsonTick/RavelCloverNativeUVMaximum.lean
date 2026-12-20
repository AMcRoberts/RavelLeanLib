import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSharp

/-! # Exact survival of near-maximizers on a compact physical scale range -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

def attainable (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (S : Set ℝ) (b : ℝ) :=
  ∀ c < b, ∃ᶠ a in nested, ∃ s ∈ S, c < zoomWeight s * sample g slope m o a s

theorem exact_range (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {S : Set ℝ} (compact : IsCompact S)
    (range : S ⊆ Ioc (0:ℝ) traceRadius) (b : ℝ) :
    attainable g slope m o S b ↔ ∃ s ∈ S, b ≤ zoomWeight s * G s := by
  constructor
  · intro high
    by_contra! no
    obtain ⟨c,cb,lim⟩ := compact_ceiling hg hs L R compact range no
    obtain ⟨a,⟨s,mem,up⟩,low⟩ := ((high c cb).and_eventually lim).exists
    exact up.not_ge (low s mem)
  rintro ⟨s,mem,high⟩ c cb
  have lim := (fixed L (range mem).1 ((range mem).2.trans_lt radius_lt)).const_mul (zoomWeight s)
  exact ((lim.eventually (lt_mem_nhds (cb.trans_le high))).mono
    fun a e => ⟨s,mem,e⟩).frequently

def escaping (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∃ c < (1:ℝ), ∀ b < (1:ℝ), ∀ᶠ a in nested,
    (∃ r ∈ Ioc (0:ℝ) traceRadius, r < δ ∧ 1 ≤ oddScale r (m a.2) ∧
      b < zoomWeight r * sample g slope m o a r) ∧
    (∀ r ∈ Icc δ traceRadius, zoomWeight r * sample g slope m o a r ≤ c)

theorem ceiling_escape (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    escaping g slope m o ↔ ∀ s ∈ Ioc (0:ℝ) traceRadius, zoomWeight s * G s < 1 := by
  constructor
  · intro e s mem
    obtain ⟨c,cb,limit⟩ := e s mem.1
    have lim := (fixed L mem.1 (mem.2.trans_lt radius_lt)).const_mul (zoomWeight s)
    exact lt_of_le_of_lt (le_of_tendsto lim ((limit 0 zero_lt_one).mono
      fun a h => h.2 s ⟨le_rfl,mem.2⟩)) cb
  intro low δ dp
  have range : Icc δ traceRadius ⊆ Ioc (0:ℝ) traceRadius :=
    fun _ h => ⟨dp.trans_le h.1,h.2⟩
  obtain ⟨c,cb,uniform⟩ := compact_ceiling hg hs L R isCompact_Icc range
    (fun s h => low s (range h))
  refine ⟨c,cb,fun b bp => ?_⟩
  filter_upwards [uniform,(L.meshMono.tendsto_atTop.comp nested_mesh).eventually
    (scale_exact hg hs)] with a u peak
  obtain ⟨s,sp,fit,k,h⟩ := (peak (o a.1)).2 (max b c) (max_lt bp cb)
  change max b c < zoomWeight s * sample g slope m o a s at h
  have small : s < δ := lt_of_not_ge (fun ge =>
    (max_lt_iff.mp h).2.not_ge (u s ⟨ge,fit⟩))
  exact ⟨⟨s,⟨sp,fit⟩,small,k,(max_lt_iff.mp h).1⟩,u⟩

theorem maximum (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    (∃ s ∈ Ioc (0:ℝ) traceRadius, zoomWeight s * energyRead ρ s = 1) ↔
      ¬ escaping g slope m o := by
  have e := ceiling_escape hg hs L R
  obtain ⟨_,_,_,_,read,_⟩ := R
  rw [e]
  push Not
  constructor
  · rintro ⟨s,mem,h⟩
    exact ⟨s,mem,by rw [read s mem.1,h]⟩
  rintro ⟨s,mem,h⟩
  exact ⟨s,mem,by rw [← read s mem.1]; exact le_antisymm (limit_cap L mem.1 mem.2 hg hs) h⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.maximum
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.exact_range
