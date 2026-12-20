import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPositive

/-! # Which positive bands survive the ordered mesh and volume limits -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_mesh nested_limit)

def BandAt (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (a : ℕ × ℕ) (r : ℝ) :=
  PeakBand g slope (m a.2) (o a.1) r

def Recurrent (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (r : ℝ) :=
  ∀ U ∈ 𝓝 r, ∃ᶠ a in nested, ∃ s ∈ U, BandAt g slope m o a s

theorem recurrent_of_compact {S : Set ℝ} (compact : IsCompact S)
    (h : ∃ᶠ a in nested, ∃ s ∈ S, BandAt g slope m o a s) :
    ∃ r ∈ S, Recurrent g slope m o r := by
  by_contra! no
  have avoid : ∀ᶠ a in nested, ∀ s ∈ S, ¬ BandAt g slope m o a s := by
    apply compact.induction_on
      (p := fun T => ∀ᶠ a in nested, ∀ s ∈ T, ¬ BandAt g slope m o a s)
    · simp
    · exact fun _ _ sub e => e.mono fun _ q s hs => q s (sub hs)
    · exact fun _ _ q w => (q.and w).mono fun _ e s hs =>
        hs.elim (fun u => e.1 s u) (fun u => e.2 s u)
    · intro x hx
      obtain ⟨U,mem,ban⟩ := not_forall.mp (no x hx) |>.imp fun _ => Classical.not_imp.mp
      refine ⟨U,mem_nhdsWithin_of_mem_nhds mem,?_⟩
      exact (not_frequently.mp ban).mono fun a b s hs e => b ⟨s,hs,e⟩
  obtain ⟨a,⟨s,mem,high⟩,q⟩ := (h.and_eventually avoid).exists
  exact q s mem high

theorem surviving_band (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {r : ℝ} (recurs : Recurrent g slope m o r) {t : ℝ} (tp : 0 < t) (fit : 3*t ≤ traceRadius)
    (lo : 4*r/7 < t) (hi : t < 3*r/5) :
    floorValue ≤ zoomWeight t * lattice g slope m o t := by
  obtain ⟨mesh,vol,eq⟩ := ordered hg hs L tp fit
  let X := fun i j => charge (atTime g slope (m j) (o i)) t
  have lim : Tendsto (fun a : ℕ × ℕ => X a.1 a.2) nested (𝓝 (charge G t)) :=
    nested_limit (X := X) (Eventually.of_forall fun i => mesh (o i)) vol
  rw [eq]
  by_contra! bad
  have near : ∀ᶠ s in 𝓝 r, 4*s/7 < t ∧ t < 3*s/5 :=
    ((show Continuous (fun s : ℝ => 4*s/7) by fun_prop).continuousAt.eventually (gt_mem_nhds lo)).and
      ((show Continuous (fun s : ℝ => 3*s/5) by fun_prop).continuousAt.eventually (lt_mem_nhds hi))
  obtain ⟨a,⟨s,mem,h⟩,small⟩ := ((recurs {s | 4*s/7 < t ∧ t < 3*s/5} near).and_eventually
    ((lim.const_mul (zoomWeight t)).eventually (gt_mem_nhds bad))).exists
  exact (h.2.2.2.2 t ⟨mem.1.le,mem.2.le⟩).not_ge small.le

def Occupied (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∃ r ∈ Ioc (0:ℝ) δ, Recurrent g slope m o r

theorem occupied_lower (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (occ : Occupied g slope m o) :
    ∃ᶠ t in 𝓝[>] (0:ℝ), floorValue ≤ zoomWeight t * lattice g slope m o t := by
  by_contra bad
  obtain ⟨δ,dp,e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (not_frequently.mp bad)
  obtain ⟨r,⟨rp,small⟩,hr⟩ := occ (min δ (traceRadius/2)) (lt_min dp (half_pos radius_pos))
  obtain ⟨a,b⟩ := le_min_iff.mp small
  let t := 7*r/12
  have tp : 0 < t := by unfold t; positivity
  have ht : t < δ := by unfold t; linarith
  exact e (show t ∈ Ioo 0 δ from ⟨tp,ht⟩)
    (surviving_band hg hs L hr tp (by unfold t; linarith)
      (by unfold t; linarith) (by unfold t; linarith))

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.occupied_lower
