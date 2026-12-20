import Foundations.Substitutions.WilsonTick.RavelSeparatedEnergy

/-! # A physical spectral limit underneath the moving cut, for arbitrary volumes -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
open scoped NNReal ENNReal
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ} {ρ : Measure ℝ}
  {r R : ℕ → ℝ} {hs : 0 < slope}

structure NativeLimit (g : GaugeGroup) {slope : ℝ} (hs : 0 < slope)
    (N p : ℕ → ℕ) (ρ : Measure ℝ) : Prop where
  localFinite : IsFiniteMeasureOnCompacts ρ
  pos : ρ (Iio 0) = 0
  cut : HasEnergyCutoffs ρ
  cap : TraceControlled ρ
  vague : ∀ f : C_c(ℝ, ℝ), Tendsto (fun i => ∫ E, f E ∂nativeEnergy g hs (N i) (p i))
    atTop (𝓝 (∫ E, f E ∂ρ))
  moving : ∀ t : ℝ, 0 < t → ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) →
    Tendsto (fun i => cooled (spectralLaw g hs.le (traceNormalization g slope) (N i) (p i))
      (u i)) atTop (𝓝 (energyRead ρ t))

theorem native_limit (hg : g.IsSimple) (hs : 0 < slope) (hN : Tendsto N atTop atTop)
    (p : ℕ → ℕ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Measure ℝ,
    NativeLimit g hs (N ∘ φ) (p ∘ φ) ρ := by
  let law := fun i => spectralLaw g hs.le (traceNormalization g slope) (N i) (p i)
  have tight : ∀ t : ℝ, ∀ ht : 0 < t, ∃ C : ℝ≥0,
      ∀ᶠ i in atTop, (traceTilt (law i) ht.le).mass ≤ C := by
    intro t ht
    obtain ⟨C,b⟩ := native_bound hg hs hN p ht
    refine ⟨C.toNNReal,?_⟩
    filter_upwards [b] with i hi
    rw [(native_specs _ _ _ _).2.2 t ht,cooled_eq _ ht.le] at hi
    exact_mod_cast hi.trans (Real.le_coe_toNNReal C)
  obtain ⟨φ,hφ,ρ,hc,hn,hcut,hl,hv⟩ := trace_measure_subsequence law tight
  have conv (t) (ht : 0 < t) : Tendsto (fun i => cooled (law (φ i)) t) atTop (𝓝 (energyRead ρ t)) := by
    simp_rw [cooled_eq _ ht.le,energyRead_eq hcut ht]
    exact hl t ht
  have h := hN.comp hφ.tendsto_atTop
  refine ⟨φ,hφ,ρ,hc,hn,hcut,?_,hv,fun _ ht _ lim => cooled_moving hn hcut conv ht lim⟩
  intro t ht tr
  have clock : Tendsto (fun i => readTime (N (φ i)) t) atTop (𝓝 t) := by
    simpa only [readTime,wilsonTime,oddAddress,Function.comp_def,div_eq_mul_inv] using
      (oddScale_tendsto ht.le).comp h
  apply le_of_tendsto ((cooled_moving hn hcut conv ht clock).const_mul _)
  filter_upwards [h.eventually (envelope_exact hg hs),h.eventually_ge_atTop 1,
    h.eventually (oddScale_eventually ht (p := 0) (by simpa using tr.trans_lt radius_lt))]
    with i env hi lo
  simp only [Function.comp_apply] at lo hi
  have fit : 2*oddAddress (N (φ i)) t ≤ (ravelLattice g slope (N (φ i)) (p (φ i))).val := by
    rw [show (ravelLattice g slope (N (φ i)) (p (φ i))).val = _ from ravel_lattice_even slope _ _]
    exact Nat.mul_le_mul_left _ ((address_fit ht tr).trans
      (le_mul_of_one_le_left (by omega) (by omega)))
  exact (mul_le_mul_of_nonneg_left
    (spectralLaw_bounds hs.le _ hi (by unfold oddAddress; omega) fit).1
    (zoomWeight_pos ht (tr.trans_lt radius_lt)).le).trans (env.1 _ _ ht tr lo.1)

theorem NativeLimit.low_signal (L : NativeLimit g hs N p ρ)
    (hg : g.IsSimple) (hN : Tendsto N atTop atTop)
    (far : Tendsto R atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => lowRead (nativeEnergy g hs (N i) (p i)) (R i) t)
      atTop (𝓝 (energyRead ρ t)) := by
  have b := (L.moving t ht (fun _ => t) tendsto_const_nhds).sub
    (native_high_zero hg hs hN p far ht)
  rw [sub_zero] at b
  refine b.congr fun i => ?_
  rw [← (native_specs g hs (N i) (p i)).2.2 t ht,
    ← split_read (native_specs _ _ _ _).2.1 (R i) ht,add_sub_cancel_right]

theorem NativeLimit.signal (L : NativeLimit g hs N p ρ)
    (hN : Tendsto N atTop atTop) {t : ℝ} (ht : 0 < t) (hi : t ≤ traceRadius)
    (pos : 0 < energyRead ρ t) : PhysicalTraceSignal g slope := by
  have clock : Tendsto (fun i => readTime (N i) t) atTop (𝓝 t) := by
    simpa only [readTime,wilsonTime,oddAddress,Function.comp_def,div_eq_mul_inv] using
      (oddScale_tendsto ht.le).comp hN
  refine ⟨t,ht,hi,_,half_pos pos,hN.frequently (Eventually.frequently ?_)⟩
  filter_upwards [hN.eventually_ge_atTop 1,
    hN.eventually (oddScale_eventually ht (p := 0) (by simpa using hi.trans_lt radius_lt)),
    (L.moving t ht _ clock).eventually (lt_mem_nhds (half_lt_self pos))] with i hn lo b
  have fit : 2*oddAddress (N i) t ≤ (ravelLattice g slope (N i) (p i)).val := by
    rw [show (ravelLattice g slope (N i) (p i)).val = _ from ravel_lattice_even slope _ _]
    exact Nat.mul_le_mul_left _ ((address_fit ht hi).trans
      (le_mul_of_one_le_left (by omega) (by omega)))
  exact ⟨p i,b.le.trans (spectralLaw_bounds hs.le _ hn (by unfold oddAddress; omega) fit).1⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.native_limit
#print axioms Foundations.Substitutions.WilsonTick.NativeLimit.low_signal
#print axioms Foundations.Substitutions.WilsonTick.NativeLimit.signal
