import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSelect

/-! # An ordinary spectral limit with protected mass between energies four and twelve -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {N p : ℕ → ℕ} {r : ℕ → ℝ}


structure Tangent (g : GaugeGroup) (slope : ℝ) (N p : ℕ → ℕ) (r : ℕ → ℝ)
    (ν : Measure ℝ) : Prop where
  finite : IsFiniteMeasureOnCompacts ν
  touch : TraceTouch ν
  moving : ∀ t : ℝ, 0 < t → ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) →
    Tendsto (fun i => profile g slope N p r i (u i)) atTop (𝓝 (energyRead ν t))
  mass : 1/2 ≤ ∫ E in Icc (4:ℝ) 12, Real.exp (-E) ∂ν
  mean : (∫ E, E * Real.exp (-E) ∂ν) = 8
  variance : (∫ E, (E-8)^2 * Real.exp (-E) ∂ν) ≤ 8

theorem tangent (hg : g.IsSimple) (hs : 0 < slope) (h : Run g slope N p r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure ℝ,
      Tangent g slope (N ∘ φ) (p ∘ φ) (r ∘ φ) ν := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have fine : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨G,lim⟩ := ultralimit hg hs h U fine
  obtain ⟨ν,finite,touch,eq⟩ := tangent_measure hg hs h fine lim
  have limits (t) (tp : 0 < t) : Tendsto (fun i => profile g slope N p r i t)
      (U : Filter ℕ) (𝓝 (energyRead ν t)) := by rw [← eq _ tp]; exact lim _ tp
  obtain ⟨φ,hφ,ql⟩ := rational_times fine limits
  exact ⟨φ,hφ,ν,finite,touch,fun t tp =>
    moving_times hs h hφ ql tp (energyRead_continuous touch.supported touch.cut tp),
    touch.middle_mass,touch.mean_eight,touch.variance_bound⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.tangent
