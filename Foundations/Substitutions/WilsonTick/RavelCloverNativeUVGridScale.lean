import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVTailLaw

/-! # A single refinement with summable transfer errors for all positive radii -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

namespace Recut
variable {d : ℝ} {k n : ℕ} {X Y : ℝ → ℝ}

def radius (i : ℕ) := ((i:ℝ)+1)⁻¹
def allowance (i : ℕ) := radius i ^ 2

theorem radius_positive (i : ℕ) : 0 < radius i := by unfold radius; positivity
theorem allowance_positive (i : ℕ) : 0 < allowance i := pow_pos (radius_positive i) _
theorem radius_small : Tendsto radius atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
theorem budget_sum : Summable allowance := by
  unfold allowance radius
  simpa only [inv_pow,Real.rpow_two,one_div,sq_abs] using
    (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)

structure Schedule (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) where
  volume : ℕ → ℕ
  mesh : ℕ → ℕ
  volumes : StrictMono volume
  meshes : StrictMono mesh
  stable : ∀ i, Stable g slope m o (radius i) (allowance i) (volume i,mesh i)

theorem schedules (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) : Nonempty (Schedule g slope m o) := by
  obtain ⟨a,b,h,k,fit⟩ := choose_grid hg hs L R radius allowance radius_positive allowance_positive
  exact ⟨a,b,h,k,fit⟩

namespace Schedule
variable (P : Schedule g slope m o)
def row (i : ℕ) := finiteRead g slope m o (P.volume i,P.mesh i)
def panel (i : ℕ) (s : ℝ) := value (P.row i) s (allowance i)
def observed (s : ℝ) := P.panel ⌊s⁻¹⌋₊ s

theorem all_radii (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (i : ℕ) (low : radius i ≤ s) (hi : 2*s ≤ traceRadius) :
    |P.panel i s - zoomWeight s * G s| ≤ 1025 * allowance i := by
  have sp := (radius_positive i).trans_le low
  have sm : allowance i ≤ 1 := pow_le_one₀ (radius_positive i).le
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i] : 1 ≤ (i:ℝ)+1))
  have fit := stable_fits hg hs L (radius_positive i) (P.stable i)
  have pos := allowance_positive i
  exact (estimate hg hs L fit pos.le pos sp low (by nlinarith)).trans_eq (by ring)

theorem observed_cost (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (sp : 0 < s) (hi : 2*s ≤ traceRadius) :
    |P.observed s - zoomWeight s * G s| ≤ 1025*s^2 := by
  have r : radius ⌊s⁻¹⌋₊ ≤ s := by
    rw [radius,inv_le_comm₀ (by positivity) sp]
    exact (Nat.lt_floor_add_one _).le
  exact (P.all_radii hg hs L _ r hi).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_positive _).le r 2) (by norm_num))

theorem track (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    Tendsto (fun s => P.observed s - zoomWeight s * G s) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have b := (h.pow 2).const_mul 1025
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at b
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ b
  filter_upwards [Ioc_mem_nhdsGT (half_pos radius_pos)] with s sm
  rw [Real.norm_eq_abs]
  exact P.observed_cost hg hs L sm.1 (by linarith [sm.2])

end Schedule

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Schedule.track
