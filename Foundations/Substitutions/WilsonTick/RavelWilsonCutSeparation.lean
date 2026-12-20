import Foundations.Substitutions.WilsonTick.RavelWilsonAnnulus

/-! # Separation of every sublinear energy cutoff from the moving band -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Set Topology YangMills
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def cutoffFraction (g : GaugeGroup) (hs : 0 < slope) (N p : ℕ) (R : ℝ) :=
  let D := (N:ℝ)+2
  Real.log D ^ 2 * wilsonCount g hs.le (traceNormalization g slope) N p R / D^8

theorem cutoff_fraction_zero (hg : g.IsSimple) (hs : 0 < slope)
    (p : ℕ → ℕ) {R : ℕ → ℝ} (h : Tendsto (fun n => R n / ((n:ℝ)+2)) atTop (𝓝 0)) :
    Tendsto (fun n => cutoffFraction g hs n (p n) (R n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := min 1 (ε/2 / Real.exp 3)
  have dp : 0 < δ := by unfold δ; positivity
  have du : δ ≤ 1 := min_le_left ..
  have pay : Real.exp 3 * δ^8 ≤ ε/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp
      ((pow_le_of_le_one dp.le du (by decide : (8:ℕ) ≠ 0)).trans (min_le_right ..))
  filter_upwards [fractional_cutoff hg hs dp du,h.eventually (gt_mem_nhds dp)] with N hn small
  let D := (N:ℝ)+2
  let law := spectralLaw g hs.le (traceNormalization g slope) N (p N)
  let μ := traceEnergyMeasure law
  have loc : IsFiniteMeasureOnCompacts μ := (finite_energy_read law).1
  have dh : 0 < D := by unfold D; positivity
  have le : R N ≤ δ*D := ((div_lt_iff₀ dh).mp small).le
  have cmp : μ.real (Icc 0 (R N)) ≤ μ.real (Icc 0 (δ*D)) :=
    measureReal_mono (Icc_subset_Icc_right le) isCompact_Icc.measure_lt_top.ne
  change dist (Real.log D ^ 2 * μ.real (Icc 0 (R N)) / D^8) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [div_le_iff₀ (by positivity)]
  exact ((mul_le_mul_of_nonneg_left cmp (sq_nonneg _)).trans (hn (p N))).trans
    (mul_le_mul_of_nonneg_right pay (by positivity))

/-- The same arbitrary sublinear cutoffs give vanishing reads on the
inverse-mesh scale. No bound on the volume order or the time index. -/
theorem low_signal_zero (hg : g.IsSimple) (hs : 0 < slope)
    (p : ℕ → ℕ) {R : ℕ → ℝ} (h : Tendsto (fun n => R n / ((n:ℝ)+2)) atTop (𝓝 0))
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) :
    Tendsto (fun n : ℕ =>
      let D := (n:ℝ)+2
      let μ := traceEnergyMeasure (spectralLaw g hs.le (traceNormalization g slope) n (p n))
      Real.log D ^ 2 * (∫ E in Icc 0 (R n), Real.exp (-t n * E) ∂μ) / D^8)
        atTop (𝓝 0) := by
  refine squeeze_zero (fun n => ?_) (fun n => ?_) (cutoff_fraction_zero hg hs p h)
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => Real.exp_nonneg _))
      (by positivity)
  let law := spectralLaw g hs.le (traceNormalization g slope) n (p n)
  let μ := traceEnergyMeasure law
  have loc : IsFiniteMeasureOnCompacts μ := (finite_energy_read law).1
  have est : (∫ E in Icc 0 (R n), Real.exp (-t n * E) ∂μ) ≤ μ.real (Icc 0 (R n)) := by
    have c : Continuous (fun E : ℝ => Real.exp (-t n * E)) := by fun_prop
    have b := setIntegral_mono_on (μ := μ) (s := Icc 0 (R n)) (c.continuousOn.integrableOn_compact isCompact_Icc)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
      (fun E hE => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ht n)) hE.1))
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using b
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left est (sq_nonneg _)) (by positivity)

/-- The two spectra and the finite moving annulus coexist in the dimension-four
branch. In the other branches the original positive signal is retained. -/
theorem spectral_alternatives (hg : g.IsSimple) (hs : 0 < slope) :
    (DimensionFourScale g slope ∧ WilsonAnnulus g slope hs ∧ CloverSplit.InteriorSpectrum g slope) ∨
      PhysicalTraceSignal g slope ∨ TangentTraceSignal g slope hs :=
  (trace_modes hg hs).imp_left fun h =>
    ⟨h,annulus_of_dimension hg hs h,CloverSplit.native_interior hg hs (native_of_dimension hg hs h)⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.spectral_alternatives
#print axioms Foundations.Substitutions.WilsonTick.low_signal_zero
