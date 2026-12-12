import Foundations.Substitutions.WilsonTick.RavelWilsonTower

/-!
# One subsequence for every volume

`JointExistence` asks for mesh limits at every volume along one fixed choice of denominators.
So the solenoid extraction must be common to all volumes: the product over (volume, level) of
the probability-measure spaces is still compact and metrizable, and one subsequence converges
in every coordinate.

* `towers_limit`: a common subsequence and consistent continuum families at every volume.
* `dyadic_towers_limit_integral`: the dyadic instance, base lattice `L₀ p` at volume `p`.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology BoundedContinuousFunction

noncomputable section

variable {g : GaugeGroup}

/-- **One subsequence for a whole family of towers.** -/
theorem towers_limit (T : ℕ → WilsonTower g) (haar : Measure g.image) [IsProbabilityMeasure haar] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : ∀ p m, ProbabilityMeasure (Configuration g ((T p).L m)),
      (∀ p m, Tendsto (fun j => (T p).readAt haar (φ j) m) atTop (𝓝 (ν p m))) ∧
      (∀ p m, (ν p (m + 1)).map ((T p).down_cont m (m + 1)).measurable.aemeasurable = ν p m) := by
  obtain ⟨a, φ, hφ, hlim⟩ :=
    CompactSpace.tendsto_subseq (fun M => fun (q : ℕ × ℕ) => (T q.1).readAt haar M q.2)
  have hm : ∀ p m, Tendsto (fun j => (T p).readAt haar (φ j) m) atTop (𝓝 (a (p, m))) :=
    fun p m => (continuous_apply (p, m)).continuousAt.tendsto.comp hlim
  refine ⟨φ, hφ, fun p m => a (p, m), hm, fun p m => ?_⟩
  have hc := (ProbabilityMeasure.continuous_map ((T p).down_cont m (m + 1))).continuousAt.tendsto.comp
    (hm p (m + 1))
  refine tendsto_nhds_unique hc ?_
  refine (hm p m).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop m] with j hj
  exact (T p).readAt_step haar hj

/-- **Dyadic towers at every volume, one subsequence.** -/
theorem dyadic_towers_limit_integral (g : GaugeGroup) (L₀ : ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ∀ p m, ProbabilityMeasure (Configuration g (dyadicLen (L₀ p) m)),
        (∀ p m, (ν p (m + 1)).map
          (dyadicDown_continuous (L₀ p) m (m + 1)).measurable.aemeasurable = ν p m) ∧
        ∀ p m (F : Configuration g (dyadicLen (L₀ p) m) →ᵇ ℝ),
          Tendsto (fun j => ∫ U, F (dyadicDown (L₀ p) m (φ j) U)
              ∂wilsonLaw g (dyadicLen (L₀ p) (φ j)) (β p (φ j)) haar)
            atTop (𝓝 (∫ U, F U ∂(ν p m : Measure (Configuration g (dyadicLen (L₀ p) m))))) := by
  obtain ⟨φ, hφ, ν, hlim, hcons⟩ :=
    towers_limit (fun p => dyadicWilsonTower g (L₀ p) (β p)) haar
  refine ⟨φ, hφ, ν, hcons, fun p m F => ?_⟩
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim p m)) F
  exact this.congr fun j => (dyadicWilsonTower g (L₀ p) (β p)).readAt_integral haar (φ j) m F

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.dyadic_towers_limit_integral
