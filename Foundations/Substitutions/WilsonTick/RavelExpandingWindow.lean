import Foundations.Substitutions.WilsonTick.RavelPhysicalEnergy

/-! # A common expanding energy interval across all Wilson volumes -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped ENNReal
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

theorem native_count_le (g : GaugeGroup) (hs : 0 < slope) (N p : ℕ) (R : ℝ)
    {t : ℝ} (ht : 0 < t) :
    (nativeEnergy g hs N p).real (Icc 0 R) * Real.exp (-t*R) ≤
      energyRead (nativeEnergy g hs N p) t := by
  let μ := nativeEnergy g hs N p
  have : IsFiniteMeasureOnCompacts μ := (finite_energy_read _).1
  have hi := energyRead_integrable (native_specs g hs N p).2.1 ht
  have lo (E : ℝ) (h : E ∈ Icc 0 R) : Real.exp (-t*R) ≤ Real.exp (-t*E) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.2 (neg_nonpos.mpr ht.le))
  exact (setIntegral_ge_of_const_le measurableSet_Icc
    (isCompact_Icc.measure_lt_top (μ := μ)).ne lo hi.integrableOn).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => (Real.exp_pos _).le))

theorem uniform_count_loss (hs : 0 < slope) (loss : ¬ PhysicalTraceSignal g slope)
    (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p, (nativeEnergy g hs N p).real (Icc 0 R) < ε := by
  let t := traceRadius
  have ht : 0 < t := radius_pos
  have c := mul_pos he (Real.exp_pos (-(2*t)*R))
  have small : ∀ᶠ N : ℕ in atTop, ∀ p, ravelTraceSample g slope (traceNormalization g slope)
      N p t < ε * Real.exp (-(2*t)*R) := by
    by_contra h
    apply loss
    refine ⟨t,ht,le_rfl,_,c,?_⟩
    intro q
    exact h (q.mono fun N b p => lt_of_not_ge fun e => b ⟨p,e⟩)
  have clock : Tendsto (fun N => readTime N t) atTop (𝓝 t) := by
    simpa only [readTime,wilsonTime,oddAddress,div_eq_mul_inv] using oddScale_tendsto ht.le
  filter_upwards [small,clock.eventually (gt_mem_nhds (by linarith : t < 2*t)),
    eventually_ge_atTop (1:ℕ),oddScale_eventually ht (p := 0) (by simpa using radius_lt)]
    with N a b hn lo p
  have fit : 2*oddAddress N t ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope _ _]
    exact Nat.mul_le_mul_left _ ((address_fit ht le_rfl).trans
      (le_mul_of_one_le_left (by omega) (by omega)))
  apply lt_of_mul_lt_mul_right _ (Real.exp_pos (-(2*t)*R)).le
  apply lt_of_le_of_lt (native_count_le g hs N p R (by positivity : 0 < 2*t))
  rw [(native_specs _ _ _ _).2.2 _ (by positivity)]
  exact ((cooled_anti _ b.le).trans (spectralLaw_bounds hs.le _ hn
    (by unfold oddAddress; omega) fit).1).trans_lt (a p)

/-- The interval grows at a rate chosen by the law. Its loss tolerance
can be prescribed before choosing any volumes. -/
theorem expanding_window (hs : 0 < slope) (loss : ¬ PhysicalTraceSignal g slope)
    (ε : ℕ → ℝ) (he : ∀ k, 0 < ε k) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, ∀ p, (nativeEnergy g hs N p).real (Icc 0 (K N : ℝ)) < ε (K N) := by
  classical
  let P := fun (N k : ℕ) => ∀ p, (nativeEnergy g hs N p).real (Icc 0 (k:ℝ)) < ε k
  have a (k : ℕ) : ∀ᶠ N in atTop, P N k := uniform_count_loss hs loss k (he k)
  refine ⟨fun N => Nat.findGreatest (P N) N,tendsto_atTop.2 fun k => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop k,a k] with N h le using Nat.le_findGreatest h le
  · filter_upwards [a 0] with N h using Nat.findGreatest_spec (Nat.zero_le N) h

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.expanding_window
