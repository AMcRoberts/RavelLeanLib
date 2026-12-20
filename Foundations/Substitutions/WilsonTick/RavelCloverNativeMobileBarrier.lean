import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobilePoint

/-! # No admissible separating axis survives at the same concentration point -/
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


open CloverSplit (nested nested_mesh nested_volume)

theorem no_cut (hg : g.IsSimple) (hs : 0 < slope)
    {F : Filter (ℕ × ℕ)} (fine : Tendsto Prod.fst F atTop)
    {x : Points d} (persist : PersistentAt g slope v t F x)
    (single : SingleScale (promote ∘ v) i)
    (place : ∀ᶠ a : ℕ × ℕ in F, a.2 = p ∨ (p ≤ a.2 ∧ Roomy p t)) :
    ¬ FitsCut (promote ∘ v) i p x := by
  rintro ⟨r,rp,cut⟩
  let s := min (r/2) traceRadius
  have sp : 0 < s := lt_min (half_pos rp) radius_pos
  have fit : s ≤ traceRadius := min_le_right _ _
  have nh : {y | AnyCut (promote ∘ v) i p s y} ∈ 𝓝 x :=
    (cut_near rp cut).mono fun _ h => cut_shrink (min_le_left _ _) h
  obtain ⟨B,b⟩ := any_bound hg hs single sp fit
  obtain ⟨a,⟨z,hz,nz,hu⟩,⟨hp,cap,hc⟩⟩ :=
    ((no_local_cap persist nh B).and_eventually
      (place.and ((fine.eventually b).and (fine.eventually (compression hg hs v))))).exists
  have ok : AnyCut (promote ∘ v) i a.2 s (locate (family g slope) a.1 a.2 z) := by
    rcases hp with eq|⟨le,roomy⟩
    · rw [← eq] at hz
      exact hz
    exact grow_cut sp fit roomy (subset_tsupport _ nz) hz le
  exact hu.not_ge ((hc a.2 z).trans (cap a.2 z ok))

def Pinned (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Letters d) (t : WilsonFamily.SeparatedTest d) :=
  ∃ x ∈ tsupport t, Function.Injective x.ofLp ∧
    ((∃ p, (family g slope).suitable p t ∧ PersistentAt g slope v t (fixedOrder m p) x ∧
      ∀ i, SingleScale (promote ∘ v) i → ¬ FitsCut (promote ∘ v) i p x) ∨
     (PersistentAt g slope v t (volumeOrder m o) x ∧
      ∀ P, Roomy P t → ∀ i, SingleScale (promote ∘ v) i → ¬ FitsCut (promote ∘ v) i P x))

theorem pin_loss (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (loss : ¬ Tight g slope m o v t) : Pinned g slope m o v t := by
  obtain ⟨x,hx,h⟩ := point_iff.mp loss
  refine ⟨x,hx,t.tsupport_subset hx,?_⟩
  rcases h with ⟨p,hp,here⟩|here
  · have fine : Tendsto Prod.fst (fixedOrder m p) atTop := by
      rw [fixedOrder,tendsto_map'_iff]
      exact hm.tendsto_atTop
    refine .inl ⟨p,hp,here,fun i single => no_cut hg hs fine here single ?_⟩
    rw [fixedOrder,eventually_map]
    exact Eventually.of_forall fun _ => .inl rfl
  · have fine : Tendsto Prod.fst (volumeOrder m o) atTop := by
      rw [volumeOrder,tendsto_map'_iff]
      exact hm.tendsto_atTop.comp nested_mesh
    refine .inr ⟨here,fun P roomy i single => no_cut hg hs fine here single ?_⟩
    rw [volumeOrder,eventually_map]
    exact ((ho.tendsto_atTop.comp nested_volume).eventually_ge_atTop P).mono
      fun _ le => .inr ⟨le,roomy⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
