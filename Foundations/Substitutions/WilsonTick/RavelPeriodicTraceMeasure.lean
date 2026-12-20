import Foundations.Substitutions.WilsonTick.RavelPeriodicSpectrum
import Foundations.Substitutions.WilsonTick.RavelTraceMeasureLimit

/-! # Positive finite measures for the actual periodic Wilson trace -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set
open scoped ENNReal NNReal
noncomputable section

def traceAtom (E : ℝ) (h : 0 ≤ E) : TraceEnergyCoordinate :=
  ⟨Real.exp (-E),(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)⟩

def energyAtom (E : ℝ) (h : 0 ≤ E) : FiniteMeasure TraceEnergyCoordinate :=
  ⟨Measure.dirac (traceAtom E h),inferInstance⟩

def atomLaw {d : ℕ} (E w : Fin d → ℝ) (he : ∀ i, 0 ≤ E i) :
    FiniteMeasure TraceEnergyCoordinate :=
  ∑ i, (w i).toNNReal • energyAtom (E i) (he i)

theorem atomLaw_mass {d : ℕ} (E w : Fin d → ℝ) (he : ∀ i, 0 ≤ E i) (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} (ht : 0 ≤ t) :
    ((traceTilt (atomLaw E w he) ht).mass : ℝ) = ∑ i, w i * Real.exp (-t*E i) := by
  rw [← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass]
  change (Measure.withDensity (atomLaw E w he : Measure TraceEnergyCoordinate)
    (traceWeight t) univ).toReal = _
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,atomLaw,FiniteMeasure.toMeasure_sum]
  simp_rw [FiniteMeasure.toMeasure_smul,show ∀ i,
      (energyAtom (E i) (he i) : Measure TraceEnergyCoordinate) = Measure.dirac (traceAtom (E i) (he i))
      from fun _ => rfl]
  rw [lintegral_finsetSum_measure]
  have eq (i) : traceWeight t (traceAtom (E i) (he i)) = ENNReal.ofReal (Real.exp (-t*E i)) := by
    change ENNReal.ofReal (Real.exp (-E i)) ^ t = _
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht,Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,neg_mul,neg_mul,mul_comm (E i) t]
  simp_rw [lintegral_smul_measure,lintegral_dirac,eq,ENNReal.smul_def,smul_eq_mul]
  rw [ENNReal.toReal_sum (fun i _ => by finiteness)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,Real.coe_toNNReal _ (hw i),
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- A single finite measure gives both orientations and every separated
index at this period. Its weights include the actual trace normalization. -/
theorem ravel_periodic_measure {g : GaugeGroup} {slope : ℝ} (hs : 0 ≤ slope)
    (Z : ℕ → ℝ) (N p : ℕ) (hn : 1 ≤ N) :
    let L := (ravelLattice g slope N p).val
    let a := ((N:ℝ)+2)⁻¹
    ∃ μ : FiniteMeasure TraceEnergyCoordinate, ∀ n : ℕ, 3 ≤ n → n+3 ≤ L →
      Z N^2 * ravelTwoPoint g slope N p n =
        ((traceTilt μ (show 0 ≤ n*a by unfold a; positivity)).mass : ℝ) +
        ((traceTilt μ (show 0 ≤ ((L-n:ℕ):ℝ)*a by unfold a; positivity)).mass : ℝ) := by
  intro L a
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨d,E,b,he,hb,h⟩ := periodic_trace_spectrum W.haar
    (ravel_lattice_even slope N p) (by nlinarith) (ravel_beta_nonneg hs N p)
    (show 0 < a by unfold a; positivity) (Z N)
  refine ⟨atomLaw E b he,fun n lo hi => ?_⟩
  rw [atomLaw_mass E b he hb,atomLaw_mass E b he hb,← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  exact h n lo hi

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ravel_periodic_measure
