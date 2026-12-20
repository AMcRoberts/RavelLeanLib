import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVMesh

/-! # An exact short-distance criterion using the original ordered lattice measurements -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

def lattice (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (t : ℝ) :=
  limUnder atTop fun i => limUnder atTop fun j => charge (atTime g slope (m j) (o i)) t

theorem ordered (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {t : ℝ} (ht : 0 < t) (fit : 3*t ≤ traceRadius) :
    (∀ p, Tendsto (fun j => charge (atTime g slope (m j) p) t)
      atTop (𝓝 (charge (F p) t))) ∧
    Tendsto (fun i => charge (F (o i)) t) atTop (𝓝 (charge G t)) ∧
    lattice g slope m o t = charge G t := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have cmp := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)
  obtain ⟨a,b⟩ := panel_order hg hs L ht fit le_rfl h₂.le cmp
  obtain ⟨c,e⟩ := panel_order hg hs L ht fit h₂.le cmp le_rfl
  have row (p) : Tendsto (fun j => charge (atTime g slope (m j) p) t)
      atTop (𝓝 (charge (F p) t)) := (a p).sub (c p)
  have vol : Tendsto (fun i => charge (F (o i)) t) atTop (𝓝 (charge G t)) := b.sub e
  refine ⟨row,vol,?_⟩
  unfold lattice
  exact (vol.congr fun i => (row (o i)).limUnder_eq.symm).limUnder_eq

theorem lattice_law (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (A : ℝ) :
    UVRead G A ↔ UVRead (lattice g slope m o) (squareFraction * (A/8)) := by
  rw [criterion hg hs L R A]
  have eq : (fun t => zoomWeight t * lattice g slope m o t) =ᶠ[𝓝[>] (0:ℝ)]
      (fun t => zoomWeight t * charge G t) := by
    filter_upwards [Ioc_mem_nhdsGT (div_pos radius_pos (by norm_num : (0:ℝ) < 3))]
      with t h
    rw [(ordered hg hs L h.1 (by linarith [h.2])).2.2]
  exact tendsto_congr' eq.symm

theorem lattice_calibration (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {b : ℝ} (bp : 0 < b)
    (lim : UVRead (lattice g slope m o) b) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ N in atTop, ∀ p n, (8*b/squareFraction)*axial g slope c N p n =
         target g * read g slope N p n) ∧ UVRead (fun t => c^2*G t) (target g) := by
  apply calibrate hg hs L R bp
  unfold UVRead at *
  refine lim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (div_pos radius_pos (by norm_num : (0:ℝ) < 3))]
    with t h
  rw [(ordered hg hs L h.1 (by linarith [h.2])).2.2]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.lattice_law
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.lattice_calibration
