import Foundations.Substitutions.WilsonTick.RavelTraceTarget
import Foundations.Substitutions.WilsonTick.RavelBlockDrift

/-!
# The trace law from per-block data

`ravelTraceLaw_of_blocks`: the trace-law target holds once the continuum two-point function has
the per-block form `G r = A r / (r^8 · x r ^ 2)`, with the inverse coupling `x` drifting by `c > 0`
per dyadic block and the leading amplitude `A → A₀`, normalized so `A₀ (log 2)^2 / c^2 = 3 dim g / π⁴`.
This is the YM echo of the PC block bookkeeping (`PhysicalTimeDecay.blocked_decay`).
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills Filter Topology

variable {g : GaugeGroup}

/-- **The trace law from per-block data.** -/
theorem ravelTraceLaw_of_blocks {slope : ℝ} {Z : ℕ → ℝ} {Gp : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hM : MeshLimits (g := g) slope Z Gp) (hV : VolumeLimits Gp G)
    (x A : ℝ → ℝ) {c A₀ : ℝ} (hc : 0 < c) (hx : AntitoneOn x (Set.Ioi 0))
    (hdrift : Tendsto (fun r => x (r / 2) - x r) (𝓝[>] 0) (𝓝 c))
    (hA : Tendsto A (𝓝[>] 0) (𝓝 A₀))
    (hG : ∀ r, 0 < r → r < 1 → G r = A r / (r ^ 8 * x r ^ 2))
    (hnorm : A₀ * Real.log 2 ^ 2 / c ^ 2 = 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4) :
    RavelTraceLaw g slope :=
  ⟨Z, Gp, G, hM, hV, hnorm ▸ log_law_of_drift x A G hc hx hdrift hA hG⟩

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.ravelTraceLaw_of_blocks
