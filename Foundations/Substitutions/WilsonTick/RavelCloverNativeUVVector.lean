import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVAnnihilator

/-! # A linear carrier of the actual signed spectral difference -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


open scoped InnerProductSpace ENNReal
variable {μ : Measure ℝ}


variable [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]

theorem signed_vector (a : TraceTouch ν) (b : Physical G U μ)
    (cut : HasEnergyCutoffs (ν+μ)) :
    ∃ x : TraceSpace (ν+μ), (∀ s : ℝ, ∀ sp : 0 < s,
      ⟪traceState cut sp,x⟫_ℂ = ((energyRead ν (s+1/2) - energyRead μ (s+1/2) : ℝ) : ℂ)) ∧
      (x = 0 ↔ ν = μ) := by
  have l : ν ≤ ν+μ := by intro s; rw [Measure.add_apply]; exact le_add_right le_rfl
  have r : μ ≤ ν+μ := by intro s; rw [Measure.add_apply]; exact le_add_left le_rfl
  have tp : 0 < (1/2:ℝ) := by norm_num
  let x := piece l cut tp - piece r cut tp
  have read (s : ℝ) (sp : 0 < s) :
      ⟪traceState cut sp,x⟫_ℂ = ((energyRead ν (s+1/2) - energyRead μ (s+1/2) : ℝ) : ℂ) := by
    unfold x
    rw [inner_sub_right,piece_read,piece_read,Complex.ofReal_sub]
  refine ⟨x,read,?_,?_⟩
  · intro z
    apply CloverSplit.energy_ext a.cut b.2.2.1 a.supported b.2.1
    intro n
    have val := read ((n:ℝ)+1/2) (by positivity)
    rw [z,inner_zero_right,show (n:ℝ)+1/2+1/2=n+1 by ring] at val
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp val.symm)
  · intro eq
    apply probe_zero (common_support a.supported b.2.1) cut one_pos
    intro n
    rw [read,eq,sub_self,Complex.ofReal_zero]

omit [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ] in
theorem excludes_conservation (a : TraceTouch ν) (b : Physical G U μ)
    (cut : HasEnergyCutoffs (ν+μ)) (hn : (ν+μ) (Iio 0) = 0)
    (x : TraceSpace (ν+μ)) {u : ℝ} (up : 0 < u) :
    ‖evolve hn up.le x‖ = ‖x‖ ↔ x = 0 := by
  rw [conserved_iff hn up]
  exact ⟨fun h => fixed_free hn cut (paired_ceiling a b) (fixed_all hn up h),
    fun h => by rw [h,map_zero]⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
