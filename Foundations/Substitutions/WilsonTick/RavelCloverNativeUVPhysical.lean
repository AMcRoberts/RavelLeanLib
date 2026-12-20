import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVJoint

/-! # Ultraviolet profiles of the physical limit before imposing a trace coefficient -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


def blowup (G : ℝ → ℝ) (t r : ℝ) := zoomWeight r * G (t*r)

def Physical (G : ℝ → ℝ) (U : Ultrafilter ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasureOnCompacts ν ∧ ν (Iio 0) = 0 ∧ HasEnergyCutoffs ν ∧
  (∀ t : ℝ, 0 < t → t^8 * energyRead ν t ≤ 1) ∧
  (∀ t : ℝ, 0 < t → Tendsto (blowup G t) (U : Filter ℝ) (𝓝 (energyRead ν t)))

theorem zoom_ratio {t : ℝ} (tp : 0 < t) :
    Tendsto (fun r : ℝ => zoomWeight r / zoomWeight (t*r)) (𝓝[>] 0) (𝓝 (1/t^8)) := by
  have base : UVRead (fun r => 1 / zoomWeight r) 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with r hr
    exact (mul_one_div_cancel (zoomWeight_pos hr.1 hr.2).ne').symm
  simpa only [UVRead,← mul_div_assoc,mul_one] using uv_dilate base tp

theorem physical_bounds (shape : Shape G) {t : ℝ} (tp : 0 < t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ blowup G t r ∧
      blowup G t r ≤ zoomWeight r / zoomWeight (t*r) := by
  filter_upwards [Ioc_mem_nhdsGT (lt_min radius_pos (div_pos radius_pos tp))] with r hr
  obtain ⟨rp,hi⟩ := hr
  obtain ⟨fit,sm⟩ := le_min_iff.mp hi
  have tr := (le_div_iff₀' tp).mp sm
  have wp := zoomWeight_pos rp (fit.trans_lt radius_lt)
  have up := mul_pos tp rp
  have cp := zoomWeight_pos up (tr.trans_lt radius_lt)
  refine ⟨mul_nonneg wp.le (shape.2.2.1 _ up),?_⟩
  rw [blowup,le_div_iff₀ cp,mul_assoc,mul_comm (G _)]
  exact mul_le_of_le_one_right wp.le (shape.2.2.2 _ up tr)

theorem physical_profile (shape : Shape G) (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ H : ℝ → ℝ, (∀ t : ℝ, 0 < t → Tendsto (blowup G t) (U : Filter ℝ) (𝓝 (H t))) ∧
      AntitoneOn H (Ioi 0) ∧ ∀ t : ℝ, 0 < t → 0 ≤ H t ∧ t^8 * H t ≤ 1 := by
  have ex (t : ℝ) : ∃ z, 0 < t → Tendsto (blowup G t) (U : Filter ℝ) (𝓝 z) := by
    by_cases tp : 0 < t
    · have b := (zoom_ratio tp).eventually (gt_mem_nhds (lt_add_one (1/t^8)))
      obtain ⟨v,_,hv⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1/t^8+1)).ultrafilter_le_nhds
        (U.map (blowup G t)) (by
          change Filter.map (blowup G t) (U : Filter ℝ) ≤ 𝓟 (Icc 0 (1/t^8+1))
          rw [le_principal_iff]
          exact Filter.eventually_map.mpr (fine (((physical_bounds shape tp).and b).mono
            fun _ h => ⟨h.1.1,h.1.2.trans h.2.le⟩)))
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun e => (tp e).elim⟩
  choose H lim using ex
  refine ⟨H,lim,?_,?_⟩
  · intro x xp y yp le
    apply le_of_tendsto_of_tendsto (lim _ yp) (lim _ xp)
    filter_upwards [fine self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    change 0 < x at xp
    change 0 < y at yp
    exact mul_le_mul_of_nonneg_left (shape.2.1 (mul_pos xp hr) (mul_pos yp hr)
      (mul_le_mul_of_nonneg_right le (show 0 < r from hr).le))
      (by unfold zoomWeight; positivity)
  intro t tp
  have b := (physical_bounds shape tp).filter_mono fine
  exact ⟨ge_of_tendsto (lim _ tp) (b.mono fun _ h => h.1),
    (le_div_iff₀' (by positivity : 0 < t^8)).mp
      (le_of_tendsto_of_tendsto (lim _ tp) ((zoom_ratio tp).mono_left fine)
        (b.mono fun _ h => h.2))⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
