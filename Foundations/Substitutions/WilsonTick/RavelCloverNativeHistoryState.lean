import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryPhase

/-! # The Wilson observation state before and after vacuum weighting -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {row : ℕ → Law} {ν : Law}


def actual (T : Family g slope) (N p : ℕ) : Law :=
  ProbabilityMeasure.map (⟨law g slope N p, law_prob g slope N p⟩ : ProbabilityMeasure (Config g slope N p))
    (sample T N p).continuous.measurable.aemeasurable

theorem actual_integral (T : Family g slope) {N : ℕ} (hn : 0 < N) (p : ℕ)
    (f : C(Cube,ℝ)) :
    (∫ x, f x ∂(actual T N p : Measure Cube)) =
      ∫ x, vacuum x * f x ∂(wilson (source T) N p : Measure Cube) := by
  change (∫ x, f x ∂(law g slope N p).map (sample T N p)) = _
  rw [integral_map
    (sample T N p).continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact (sample_identity T hn p f).symm

theorem physical_integral (ν : Law) (u : vacuumMass ν = 1)
    (f : C(Cube,ℝ)) : (∫ x, f x ∂(physical ν u : Measure Cube)) =
      ∫ x, vacuum x * f x ∂(ν : Measure Cube) := by
  change (∫ x, f x ∂(ν : Measure Cube).withDensity (fun x => ENNReal.ofReal (vacuum x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul vacuum_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (vacuum_nn _),smul_eq_mul]

theorem physical_limit {ι : Type} {l : Filter ι} {A B : ι → Law}
    (h : Tendsto A l (𝓝 ν)) (u : vacuumMass ν = 1)
    (e : ∀ᶠ i in l, ∀ f : C(Cube,ℝ),
      (∫ x, f x ∂(B i : Measure Cube)) = ∫ x, vacuum x * f x ∂(A i : Measure Cube)) :
    Tendsto B l (𝓝 (physical ν u)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let f' : C(Cube,ℝ) := ⟨f,f.continuous⟩
  let v := BoundedContinuousFunction.mkOfCompact
    (⟨fun x => vacuum x * f x, vacuum_cont.mul f.continuous⟩ : C(Cube,ℝ))
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h v
  change Tendsto (fun i => ∫ x, f' x ∂(B i : Measure Cube)) l
    (𝓝 (∫ x, f' x ∂(physical ν u : Measure Cube)))
  rw [physical_integral]
  exact ht.congr' (e.mono fun i eq => (eq f').symm)

theorem row_mass {T : Family g slope} (hm : StrictMono m)
    (r : ∀ p, Tendsto (fun k => wilson (source T) (m k) p) atTop (𝓝 (row p)))
    (p : ℕ) : vacuumMass (row p) = 1 := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (r p)
    (BoundedContinuousFunction.mkOfCompact (⟨vacuum,vacuum_cont⟩ : C(Cube,ℝ)))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [hm.tendsto_atTop.eventually_gt_atTop 0] with k hk
  have e := actual_integral T hk p (1 : C(Cube,ℝ))
  simpa using e

theorem actual_ordered {T : Family g slope} (hm : StrictMono m)
    (v : Ordered (wilson (source T)) m o row ν) :
    Ordered (actual T) m o (fun p => physical (row p) (row_mass hm v.mesh p))
      (physical ν (unit_mass hm v)) := by
  constructor
  · intro p
    apply physical_limit (v.mesh p)
    filter_upwards [hm.tendsto_atTop.eventually_gt_atTop 0] with k hk f
    exact actual_integral T hk p f
  · apply physical_limit v.vol
    exact Eventually.of_forall fun i f => physical_integral _ _ f

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.History.actual_ordered
