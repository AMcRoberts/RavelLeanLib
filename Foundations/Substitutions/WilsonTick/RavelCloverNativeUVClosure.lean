import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVVector

/-! # The common carrier of coarse and fine Wilson readings is detected by closed differences -/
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


def Closed (f : ℕ → ℕ → ℝ) (q k : ℕ) :=
  ∀ n : ℕ, Tendsto (fun i => f (n+q+1) i - f (n+q+1+k) i) atTop (𝓝 0)

theorem paired_detection [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ]
    (a : TraceTouch ν) (b : Physical G U μ)
    (f : ℕ → ℕ → ℝ)
    (lim : ∀ n, Tendsto (f n) atTop
        (𝓝 (energyRead ν ((n:ℝ)+1) - energyRead μ ((n:ℝ)+1)))) :
    ∃ cut : HasEnergyCutoffs (ν+μ), ∃ hn : (ν+μ) (Iio 0) = 0,
      ∃ x : TraceSpace (ν+μ),
        (∀ n : ℕ, Tendsto (f n) atTop
          (𝓝 (⟪traceState cut (show 0 < (n:ℝ)+1/2 by positivity),x⟫_ℂ).re)) ∧
        (x = 0 ↔ ν = μ) ∧
        (∀ t : ℝ, ∀ tp : 0 < t, ‖evolve hn tp.le x‖ = ‖x‖ ↔ ν = μ) ∧
        (∀ q k : ℕ, 0 < k → (Closed f q k ↔ ν = μ)) := by
  let cut := common_cut a.cut b.2.2.1
  let hn := common_support a.supported b.2.1
  obtain ⟨x,read,nz⟩ := signed_vector a b cut
  refine ⟨cut,hn,x,?_,nz,fun t tp => (excludes_conservation a b cut hn x tp).trans nz,?_⟩
  · intro n
    rw [read,Complex.ofReal_re,show (n:ℝ)+1/2+1/2=n+1 by ring]
    exact lim n
  intro q k kp
  constructor
  · intro vanish
    have shift : 0 < (q:ℝ)+1/2 := by positivity
    have step : 0 < (k:ℝ) := by positivity
    apply nz.mp
    apply (closed_detect hn cut (paired_ceiling a b) shift step x).mp
    intro n
    have e := sub_eq_zero.mp (tendsto_nhds_unique
      ((lim (n+q+1)).sub (lim (n+q+1+k))) (vanish n))
    unfold increment
    dsimp only
    rw [inner_sub_left,evolve_trace,read,read,
      show (n:ℝ)+1+(q+1/2)+1/2 = ((n+q+1:ℕ):ℝ)+1 by push_cast; ring,
      show (k:ℝ)+(n+1+(q+1/2))+1/2 = ((n+q+1+k:ℕ):ℝ)+1 by push_cast; ring,e,sub_self]
  intro eq n
  have h := (lim (n+q+1)).sub (lim (n+q+1+k))
  rw [eq,sub_self,sub_self,sub_zero] at h
  exact h

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.paired_detection
