import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVReturn

/-! # The recut signal for the actual paired Wilson fields -/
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


variable {N p A B : ℕ → ℕ} {r : ℕ → ℝ}

theorem carrier_cut (run : Run g slope N p r)
    (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (x : TraceSpace ρ) (f : ℕ → ℕ → ℝ)
    (read : ∀ n : ℕ, Tendsto (f n) atTop
      (𝓝 (⟪traceState cut (show 0 < (n:ℝ)+1/2 by positivity),x⟫_ℂ).re)) (u n : ℕ) :
    Tendsto (cutRead r f u n) atTop
      (𝓝 (⟪traceState cut (show 0 < (n:ℝ)+1/2 by positivity),x-leg hn u x⟫_ℂ).re) := by
  have e := (read n).sub ((leg_limit run u).mul (read (n+u)))
  rw [inner_sub_right,leg,inner_smul_right,← evolve_symm,evolve_trace,Complex.sub_re,
    Complex.re_ofReal_mul]
  have same : (u:ℝ)+(n+1/2) = ((n+u:ℕ):ℝ)+1/2 := by push_cast; ring
  unfold cutRead
  simp only [same]
  exact e

theorem second_read (run : Run g slope N p r) (tan : Tangent g slope N p r ν)
    (fine : Finer g slope G r A B) (zero : UVRead G 0) :
    Tendsto (residual g slope N p A B r 1) atTop (𝓝 (energyRead ν 2)) := by
  have z : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨run.small,Eventually.of_forall fun i => (run.domain i).1⟩
  have scaled := uv_dilate zero (by norm_num : (0:ℝ)<2)
  have base : Tendsto (fun i => blowup G 2 (r i)) atTop (𝓝 0) := by
    unfold UVRead at scaled
    rw [zero_div] at scaled
    exact scaled.comp z
  have e := (fine_error run fine (by norm_num : (1:ℝ) ≤ 2)).add base
  rw [zero_add] at e
  have b : Tendsto (fun i => profile g slope A B r i 2) atTop (𝓝 0) :=
    e.congr fun _ => sub_add_cancel _ _
  have h := (tan.moving _ (by norm_num : (0:ℝ)<2) _ tendsto_const_nhds).sub b
  rw [sub_zero] at h
  refine h.congr fun i => ?_
  norm_num [residual]

theorem peak_cut (run : Run g slope N p r) (tan : Tangent g slope N p r ν)
    (fine : Finer g slope G r A B) (zero : UVRead G 0) :
    let f := residual g slope N p A B r
    Tendsto (cutRead r f 1 0) atTop (𝓝 (1 - 81 * energyRead ν 2)) ∧
      175/256 ≤ 1 - 81 * energyRead ν 2 := by
  have h := (zero_defect run fine zero).sub
    ((leg_limit run 1).mul (second_read run tan fine zero))
  norm_num at h
  refine ⟨h,?_⟩
  linarith only [tan.touch.cap 2 (by norm_num)]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.peak_cut
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.carrier_cut
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.finite_recovery
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.same_leg
