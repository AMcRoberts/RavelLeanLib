import Foundations.Substitutions.WilsonTick.RavelWilsonFamily
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Uniform moment bounds for our Wilson family

* `wilsonLaw` is a probability measure (public form of the normalized Wilson law);
* plaquette traces are bounded by `n + 1`;
* every `k`-point lattice moment of our tokens is bounded by `(n + 1) ^ k`, uniformly in the
  mesh, the volume and the coupling.

These are the uniform bounds the compactness step of Wilson convergence runs on.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter

noncomputable section

variable {g : GaugeGroup}

instance matrix_secondCountable (m : ℕ) : SecondCountableTopology (Matrix (Fin m) (Fin m) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin m → ℂ))

instance unitaryRep_secondCountable (m : ℕ) : SecondCountableTopology (UnitaryRepresentation m) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance gaugeImage_secondCountable (g : GaugeGroup) : SecondCountableTopology g.image :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance pnat_val_neZero (l : ℕ+) : NeZero l.val := ⟨l.ne_zero⟩

instance configuration_opensMeasurable (l : ℕ+) : OpensMeasurableSpace (Configuration g l) :=
  Pi.opensMeasurableSpace

instance gaugeImage_compact (g : GaugeGroup) : CompactSpace g.image :=
  inferInstanceAs (CompactSpace (gaugeCore g).El)

/-- Plaquette holonomies depend continuously on the configuration. -/
theorem plaquette_continuous {l : ℕ+} (x : Site l) (i j : Axis) :
    Continuous fun U : Configuration g l => plaquette U x i j := by
  unfold plaquette
  have hv : ∀ e : Site l × Axis, Continuous fun U : Configuration g l => U e :=
    fun e => continuous_apply e
  fun_prop

theorem wilsonEnergy_continuous {l : ℕ+} :
    Continuous (wilsonEnergy : Configuration g l → ℝ) := by
  unfold wilsonEnergy
  refine continuous_finset_sum _ fun p _ => ?_
  have hm : Continuous fun A : g.image => ((A : UnitaryRepresentation g.n)).val :=
    continuous_subtype_val.comp continuous_subtype_val
  exact continuous_const.sub
    ((Complex.continuous_re.comp ((hm.comp (plaquette_continuous _ _ _)).matrix_trace)).div_const _)

/-- The public Wilson law is a probability measure. -/
instance wilsonLaw_isProbability (l : ℕ+) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] : IsProbabilityMeasure (wilsonLaw g l β haar) where
  measure_univ := by
    let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
    let D : Configuration g l → ℝ := fun U => Real.exp (-β * wilsonEnergy U)
    have hD : Continuous D := Real.continuous_exp.comp (continuous_const.mul wilsonEnergy_continuous)
    have hint : Integrable D prior :=
      hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpos : 0 < ∫ V, D V ∂prior := by
      apply (integral_pos_iff_support_of_nonneg (fun U => (Real.exp_pos _).le) hint).mpr
      have hs : Function.support D = Set.univ :=
        Set.eq_univ_of_forall fun x => (Real.exp_pos _).ne'
      rw [hs, measure_univ]; exact zero_lt_one
    have hfin : Integrable (fun U => D U / ∫ V, D V ∂prior) prior := hint.div_const _
    change (prior.withDensity fun U => ENNReal.ofReal (D U / ∫ V, D V ∂prior)) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfin
        (Eventually.of_forall fun U => (div_pos (Real.exp_pos _) hpos).le),
      integral_div, div_self hpos.ne', ENNReal.ofReal_one]

/-- Plaquette traces are bounded by the matrix size. -/
theorem plaqTrace_norm_le {l : ℕ+} (d : Directions) (x : Site l) (U : Configuration g l) :
    ‖plaqTrace d x U‖ ≤ g.n + 1 := by
  unfold plaqTrace
  set A := ((plaquette U x d.val.1 d.val.2 : g.image) : UnitaryRepresentation g.n)
  calc ‖A.val.trace‖ = ‖∑ i, A.val i i‖ := rfl
    _ ≤ ∑ i, ‖A.val i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (g.n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary A.2 i i
    _ = g.n + 1 := by simp

/-- **Uniform moment bound.** Every `k`-point lattice moment of our tokens is bounded by
`(n + 1) ^ k`, uniformly in mesh, volume and coupling. -/
theorem ravel_finiteMoment_norm_le (slope : ℝ) (N p : ℕ) {k : ℕ}
    (v : Fin k → Directions)
    (x : Fin k → Site ((ravelWilsonFamily g slope).period p *
      (ravelWilsonFamily g slope).denominator N)) :
    ‖(ravelWilsonFamily g slope).finiteMoment N p v x‖ ≤ ((g.n : ℝ) + 1) ^ k := by
  unfold WilsonFamily.finiteMoment
  haveI : IsProbabilityMeasure (ravelWilsonFamily g slope).haar :=
    (ravelWilsonFamily g slope).probability
  have hb : ∀ U, ‖∏ i, (ravelWilsonFamily g slope).insertion N p (v i) (x i) U‖ ≤
      ((g.n : ℝ) + 1) ^ k := by
    intro U
    rw [norm_prod]
    calc ∏ i, ‖(ravelWilsonFamily g slope).insertion N p (v i) (x i) U‖
        ≤ ∏ _i : Fin k, ((g.n : ℝ) + 1) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => plaqTrace_norm_le _ _ _
      _ = ((g.n : ℝ) + 1) ^ k := by simp
  calc ‖∫ U, ∏ i, (ravelWilsonFamily g slope).insertion N p (v i) (x i) U ∂_‖
      ≤ ((g.n : ℝ) + 1) ^ k * (wilsonLaw g _ _ _ Set.univ).toReal :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hb)
    _ = ((g.n : ℝ) + 1) ^ k := by simp

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.ravel_finiteMoment_norm_le
