import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVOrdered

/-! # Physical recurrence and the precise alternative to persistent charge -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_mesh)

def EmptyAnnuli (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ a in nested,
    (∃ r, BandAt g slope m o a r) ∧
    ∀ r, BandAt g slope m o a r → r < ε ∨ δ < r

theorem bands_or_escape (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (o : ℕ → ℕ) :
    Occupied g slope m o ∨ EmptyAnnuli g slope m o := by
  by_cases h : Occupied g slope m o
  · exact .inl h
  unfold Occupied at h
  push Not at h
  obtain ⟨δ,dp,absent⟩ := h
  refine .inr ⟨δ,dp,fun ε ep => ?_⟩
  have no : ¬ ∃ᶠ a in nested, ∃ r ∈ Icc ε δ, BandAt g slope m o a r := by
    intro frequent
    obtain ⟨r,⟨lo,hi⟩,hit⟩ := recurrent_of_compact isCompact_Icc frequent
    exact absent r ⟨ep.trans_le lo,hi⟩ hit
  filter_upwards [not_frequently.mp no,(hm.tendsto_atTop.comp nested_mesh).eventually
    (positive_band hg hs)] with a none existsBand
  refine ⟨existsBand (o a.1),fun r h => ?_⟩
  by_contra! inside
  exact none ⟨r,inside,h⟩

theorem physical_positive (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {t : ℝ} (tp : 0 < t) (fit : 3*t ≤ traceRadius) :
    gain * G (2*t) ≤ lattice g slope m o t ∧
      lattice g slope m o t ≤ Real.log 2 * G t := by
  rw [(ordered hg hs L tp fit).2.2]
  have shape := trace_shape hg hs L R
  exact interval_charge tp (by linarith) le_rfl fun u v lo uv _ =>
    ⟨shape.2.2.1 _ ((tp.trans_le lo).trans_le uv),
      shape.2.1 (tp.trans_le lo) ((tp.trans_le lo).trans_le uv) uv⟩

theorem survival (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {b : ℝ} (lim : UVRead (lattice g slope m o) b) :
    (floorValue ≤ b ∧ ∃ c : ℝ, 0 < c ∧
      (∀ᶠ N in atTop, ∀ p n, (8*b/squareFraction)*axial g slope c N p n =
         target g * read g slope N p n) ∧ UVRead (fun t => c^2*G t) (target g)) ∨
    EmptyAnnuli g slope m o := by
  rcases bands_or_escape hg hs L.meshMono o with occ|empty
  · have bp : floorValue ≤ b := by
      by_contra! small
      exact (occupied_lower hg hs L occ) (lim.eventually (gt_mem_nhds small) |>.mono
        fun _ h => not_le.mpr h)
    exact .inl ⟨bp,lattice_calibration hg hs L R (floorValue_pos.trans_le bp) lim⟩
  exact .inr empty

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.survival
