import Foundations.Substitutions.WilsonTick.RavelSolenoidOS

/-!
# From the Wilson lattice laws to the continuum OS systems

Starting from nothing but the public `wilsonLaw` at couplings `β p M ≥ 0` on the dyadic tori of
half-lengths `2^M h₀ p` (`h₀ p → ∞`):

* one subsequence of meshes and one of volumes,
* a consistent family of infinite-volume continuum measures `ρ m` (one per refinement level),
* for every level, an `OSSystem` with `μ = ρ m`, hence an OS Hilbert space and a self-adjoint
  contraction transfer operator (`transferOp_symm`, `transferOp_contraction`).

Positivity, reflection invariance and translation invariance are all derived here, not assumed.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology BoundedContinuousFunction

noncomputable section

variable {g : GaugeGroup}

/-- **Translation invariance of every solenoid level.** -/
theorem solenoid_shift_invariant {L₀ : ℕ+} (β : ℕ → ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ∀ m, ProbabilityMeasure (Configuration g (dyadicLen L₀ m))}
    (hlim : ∀ m, Tendsto (fun j => (dyadicWilsonTower g L₀ β).readAt haar (φ j) m) atTop (𝓝 (ν m)))
    (m : ℕ) (y : Site (dyadicLen L₀ m)) :
    (ν m).toMeasure.map (shiftConf (g := g) y) = ν m := by
  have hlim' : Tendsto (fun j => ((dyadicWilsonTower g L₀ β).readAt haar (φ j) m :
      ProbabilityMeasure (Configuration g (dyadicLen L₀ m)))) atTop (𝓝 (ν m)) := hlim m
  have hc := (ProbabilityMeasure.continuous_map (shiftConf_continuous (g := g) y)).continuousAt.tendsto.comp hlim'
  have hsame : (ν m).map (shiftConf_continuous (g := g) y).measurable.aemeasurable = ν m := by
    refine tendsto_nhds_unique hc ?_
    refine hlim'.congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop m] with j hj
    let rj : ProbabilityMeasure (Configuration g (dyadicLen L₀ m)) :=
      (dyadicWilsonTower g L₀ β).readAt haar (φ j) m
    apply ProbabilityMeasure.toMeasure_injective
    symm
    change (rj.map (shiftConf_continuous (g := g) y).measurable.aemeasurable).toMeasure = rj.toMeasure
    rw [ProbabilityMeasure.toMeasure_map]
    have hread : rj.toMeasure =
        (wilsonLaw g (dyadicLen L₀ (φ j)) (β (φ j)) haar).map (dyadicDown L₀ m (φ j)) :=
      ProbabilityMeasure.toMeasure_map ((dyadicWilsonTower g L₀ β).law haar (φ j))
        (dyadicDown_continuous L₀ m (φ j)).measurable.aemeasurable
    rw [hread, Measure.map_map (shiftConf_continuous y).measurable
      (dyadicDown_continuous L₀ m (φ j)).measurable]
    obtain ⟨y', hy'⟩ := dyadicDown_shiftConf (g := g) L₀ m (φ j) hj y
    have hfun : shiftConf (g := g) y ∘ dyadicDown (g := g) L₀ m (φ j) =
        dyadicDown (g := g) L₀ m (φ j) ∘ shiftConf (g := g) y' :=
      funext fun U => (hy' U).symm
    rw [hfun, ← Measure.map_map (dyadicDown_continuous L₀ m (φ j)).measurable
      (shiftConf_continuous y').measurable, wilsonLaw_map_shiftConf]
  rw [← ProbabilityMeasure.toMeasure_map (ν m) (shiftConf_continuous (g := g) y).measurable.aemeasurable,
    hsame]

/-- Tori of half-length `h₀ p` at volume `p`. -/
def torusBase (h₀ : ℕ → ℕ) (hh₀ : ∀ p, 0 < h₀ p) (p : ℕ) : ℕ+ := ⟨2 * h₀ p, by have := hh₀ p; omega⟩

/-- **The continuum OS systems of the Wilson laws.** -/
theorem wilson_continuum_OS (g : GaugeGroup) (h₀ : ℕ → ℕ) (hh₀ : ∀ p, 0 < h₀ p)
    (hgrow : Tendsto h₀ atTop atTop) (β : ℕ → ℕ → ℝ) (hβ : ∀ p M, 0 ≤ β p M)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ ν : ∀ p m, ProbabilityMeasure (Configuration g (dyadicLen (torusBase h₀ hh₀ p) m)),
      ∃ ρ : ℕ → ProbabilityMeasure (ZConf g),
        (∀ p m, Tendsto (fun j => (dyadicWilsonTower g (torusBase h₀ hh₀ p) (β p)).readAt haar (φ j) m)
          atTop (𝓝 (ν p m))) ∧
        (∀ m, Tendsto (fun k => zMeasure ν (ψ k) m) atTop (𝓝 (ρ m))) ∧
        (∀ m, (ρ (m + 1)).map zStepDown_continuous.measurable.aemeasurable = ρ m) ∧
        ∀ m, ∃ S : OSSystem (ZConf g), S.μ = ρ m := by
  set L₀ := torusBase h₀ hh₀
  have hL₀ : ∀ p, (L₀ p : ℕ) = 2 * h₀ p := fun p => rfl
  obtain ⟨φ, hφ, ν, hlim, hcons⟩ := towers_limit (fun p => dyadicWilsonTower g (L₀ p) (β p)) haar
  obtain ⟨ψ, hψ, ρ, hρ, hρcons⟩ := infinite_solenoid ν hcons
  refine ⟨φ, hφ, ψ, hψ, ν, ρ, hlim, hρ, hρcons, fun m => ⟨infiniteOS hL₀ hgrow ν
    (fun p m G hG hloc => solenoid_reflection_positive (hL₀ p) (hh₀ p) (β p) (hβ p) haar hφ
      (hlim p) m hG hloc)
    (fun p m => (solenoid_reflConf_invariant (hL₀ p) (hh₀ p) (β p) haar hφ (hlim p) m).map_eq)
    (fun p m y => solenoid_shift_invariant (β p) haar hφ (hlim p) m y)
    hψ hρ m, rfl⟩⟩

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.wilson_continuum_OS
