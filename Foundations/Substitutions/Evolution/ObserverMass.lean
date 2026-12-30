/- Ravel Project, various models -/
import Foundations.Substitutions.WilsonTick.RavelCloverNativeParity
import Foundations.Substitutions.WilsonTick.RavelCloverNativeFamily
import Foundations.Substitutions.Model.MassGeometryResponse
import Foundations.Substitutions.Model.TraceLens

/-! YM-backed local observer mass, calibration, and gravity-lensing readout,
replacing legacy finite track-mass ratios with `CloverNative` + `MassGeometryResponse`
+ `TraceLens`. -/
namespace Foundations.Substitutions.Evolution.ObserverMass

open Foundations.Substitutions.WilsonTick
open Foundations.Substitutions.WilsonTick.CloverNative
open Foundations.Substitutions.Model
open MeasureTheory Filter _root_.YangMills

noncomputable section

/-- Calibrated YM observer ratio: multiplying the axial readout by `scaleA` recovers the
universal Lie-algebra continuum amplitude `CloverNative.target g * CloverNative.read`. -/
theorem ym_calibrated_readout (g : GaugeGroup) (hg : g.IsSimple) {slope : ℝ} (hs : 0 < slope)
    {scaleA : ℝ} (hScale : 0 < scaleA) :
    ∃ c > 0, ∀ᶠ N in atTop, ∀ p n,
      scaleA * CloverNative.axial g slope c N p n =
        CloverNative.target g * CloverNative.read g slope N p n :=
  CloverNative.calibrated hg hs hScale

/-- Uniform screened-Laplacian gravitational susceptibility under YM screening
`μ := CloverNative.target g > 0`. -/
theorem ym_uniform_gravity_readout {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (g : GaugeGroup) (hg : g.IsSimple)
    (source target : E → V) (weight : E → ℝ) (coupling density : ℝ) :
    (geometryOperator source target weight (CloverNative.target g)).mulVec
        (fun _ => gravitationalSusceptibility coupling (CloverNative.target g) * density) =
      (fun _ => coupling * density) :=
  geometry_uniform_response source target weight (CloverNative.target g)
    (Wick.amplitude_positive hg).ne' coupling density

/-- Flat-clock degenerate routes break identically under any positive scaled potential
`m • Φ` (`0 < m`). -/
theorem ym_lens_tie_break {V E : Type*} (source target : E → V) (weight : E → ℝ)
    (Φ : V → ℝ) (p q : List E)
    (tie : traceCost source target weight 0 p = traceCost source target weight 0 q)
    {m : ℝ} (hm : 0 < m) :
    traceCost source target weight (m • Φ) p < traceCost source target weight (m • Φ) q ↔
      traceCost source target weight Φ p < traceCost source target weight Φ q :=
  positive_drive_order source target weight Φ p q tie hm

/-- Common positive calibration invariance of positive energy/response ratios. -/
theorem ratio_cancel (a b scale : ℝ) (positive : 0 < scale) :
    (scale * a) / (scale * b) = a / b :=
  mul_div_mul_left _ _ positive.ne'

end

end Foundations.Substitutions.Evolution.ObserverMass
