import Foundations.Substitutions.WilsonTick.RavelWilsonMoments
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The Wilson solenoid: continuum measures on the refinement tower

The Wilson twin of `CompanionSolenoidHaar`. A refinement tower is a sequence of lattices with
continuous coarsening maps (a coarse link reads the ordered product of its fine links).
Each lattice Wilson law pushes forward to every coarser level. Every level is a compact space,
so its probability measures form a compact metrizable space (Prokhorov). One subsequence of the
tower then converges at every level simultaneously, and the limits are consistent under
coarsening: a projective family of continuum measures, the measure on the Wilson solenoid.

* `tower_limit`: existence of the consistent continuum family along one subsequence.
* `tower_limit_integral`: every bounded continuous observable of a coarse level (any physical
  scale) converges along that subsequence.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology BoundedContinuousFunction

noncomputable section

variable {g : GaugeGroup}

instance configuration_borel (l : ℕ+) : BorelSpace (Configuration g l) := Pi.borelSpace

/-- A refinement tower of lattices with coarsening maps. -/
structure WilsonTower (g : GaugeGroup) where
  L : ℕ → ℕ+
  β : ℕ → ℝ
  down (m M : ℕ) : Configuration g (L M) → Configuration g (L m)
  down_cont (m M : ℕ) : Continuous (down m M)
  down_step (m M : ℕ) : m < M → down m M = down m (m + 1) ∘ down (m + 1) M

namespace WilsonTower

variable (T : WilsonTower g) (haar : Measure g.image) [IsProbabilityMeasure haar]

/-- The Wilson law at tower level `M`, as a probability measure. -/
def law (M : ℕ) : ProbabilityMeasure (Configuration g (T.L M)) :=
  ⟨wilsonLaw g (T.L M) (T.β M) haar, inferInstance⟩

/-- The level-`M` law read at level `m`. -/
def readAt (M m : ℕ) : ProbabilityMeasure (Configuration g (T.L m)) :=
  (T.law haar M).map (T.down_cont m M).measurable.aemeasurable

theorem readAt_step {m M : ℕ} (h : m < M) :
    T.readAt haar M m = (T.readAt haar M (m + 1)).map (T.down_cont m (m + 1)).measurable.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [readAt, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (T.down_cont m (m + 1)).measurable (T.down_cont (m + 1) M).measurable,
    ← T.down_step m M h]

/-- Integrals against a read-out law are integrals of the coarsened observable. -/
theorem readAt_integral (M m : ℕ) (F : Configuration g (T.L m) →ᵇ ℝ) :
    ∫ U, F U ∂(T.readAt haar M m : Measure (Configuration g (T.L m))) =
      ∫ U, F (T.down m M U) ∂wilsonLaw g (T.L M) (T.β M) haar := by
  have hmap : (T.readAt haar M m : Measure (Configuration g (T.L m))) =
      (wilsonLaw g (T.L M) (T.β M) haar).map (T.down m M) :=
    ProbabilityMeasure.toMeasure_map (T.law haar M) (T.down_cont m M).measurable.aemeasurable
  rw [hmap, integral_map (T.down_cont m M).measurable.aemeasurable F.continuous.aestronglyMeasurable]

/-- **The Wilson solenoid measure.** Along one subsequence of the tower, the Wilson laws converge
at every coarse level, and the limits form a consistent family under coarsening. -/
theorem tower_limit :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : ∀ m, ProbabilityMeasure (Configuration g (T.L m)),
      (∀ m, Tendsto (fun j => T.readAt haar (φ j) m) atTop (𝓝 (ν m))) ∧
      (∀ m, (ν (m + 1)).map (T.down_cont m (m + 1)).measurable.aemeasurable = ν m) := by
  obtain ⟨a, φ, hφ, hlim⟩ :=
    CompactSpace.tendsto_subseq (fun M => fun m => T.readAt haar M m)
  have hm : ∀ m, Tendsto (fun j => T.readAt haar (φ j) m) atTop (𝓝 (a m)) :=
    fun m => (continuous_apply m).continuousAt.tendsto.comp hlim
  refine ⟨φ, hφ, a, hm, fun m => ?_⟩
  have hc := (ProbabilityMeasure.continuous_map (T.down_cont m (m + 1))).continuousAt.tendsto.comp
    (hm (m + 1))
  refine tendsto_nhds_unique hc ?_
  refine (hm m).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop m] with j hj
  exact T.readAt_step haar hj

/-- **Convergence of every coarse observable.** -/
theorem tower_limit_integral :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : ∀ m, ProbabilityMeasure (Configuration g (T.L m)),
      (∀ m, (ν (m + 1)).map (T.down_cont m (m + 1)).measurable.aemeasurable = ν m) ∧
      ∀ m (F : Configuration g (T.L m) →ᵇ ℝ),
        Tendsto (fun j => ∫ U, F (T.down m (φ j) U) ∂wilsonLaw g (T.L (φ j)) (T.β (φ j)) haar)
          atTop (𝓝 (∫ U, F U ∂(ν m : Measure (Configuration g (T.L m))))) := by
  obtain ⟨φ, hφ, ν, hlim, hcons⟩ := T.tower_limit haar
  refine ⟨φ, hφ, ν, hcons, fun m F => ?_⟩
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim m)) F
  refine this.congr fun j => ?_
  have hmap : (T.readAt haar (φ j) m : Measure (Configuration g (T.L m))) =
      (wilsonLaw g (T.L (φ j)) (T.β (φ j)) haar).map (T.down m (φ j)) :=
    ProbabilityMeasure.toMeasure_map (T.law haar (φ j)) (T.down_cont m (φ j)).measurable.aemeasurable
  rw [hmap, integral_map (T.down_cont m (φ j)).measurable.aemeasurable
    F.continuous.aestronglyMeasurable]

end WilsonTower

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.WilsonTower.tower_limit_integral
