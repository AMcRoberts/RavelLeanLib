import Foundations.Substitutions.WilsonTick.RavelCommonEnergy

/-! # Separation on one Wilson spectral law at arbitrary intermediate energies -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ} {ρ : Measure ℝ}
  {r R : ℕ → ℝ} {hs : 0 < slope}

theorem PeakLimit.low_zero (L : PeakLimit g slope hs N p r ρ) (touch : TraceTouch ρ)
    (hN : Tendsto N atTop atTop) (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (sh : Tendsto r atTop (𝓝 0)) (sep : Tendsto (fun i => r i*R i) atTop (𝓝 0))
    {v : ℕ → ℝ} (hv : ∀ᶠ i in atTop, 0 < v i) :
    Tendsto (fun i => zoomWeight (r i) *
      lowRead (nativeEnergy g hs (N i) (p i)) (R i) (v i)) atTop (𝓝 0) := by
  apply zoom_low_vanish (fun i => (native_specs g hs (N i) (p i)).2.1)
    (fun i => (native_specs g hs (N i) (p i)).1)
    (hr.mono fun _ hi => (zoomWeight_pos hi.1 (hi.2.trans_lt radius_lt)).le) hv
  intro ε he
  obtain ⟨t,h1,large⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((tendsto_pow_atTop (by decide : 8 ≠ 0) (α := ℝ)).eventually_gt_atTop (1/ε))).exists
  have ht : 0 < t := zero_lt_one.trans h1
  have lt : energyRead ρ t < ε := by
    apply lt_of_mul_lt_mul_left _ (pow_nonneg ht.le 8)
    exact (touch.cap t ht).trans_lt ((div_lt_iff₀ he).mp large)
  refine ⟨fun i => readTime (N i) (r i*t),_,lt,Eventually.of_forall fun _ =>
    readTime_pos _ _,?_,L.native hN hr mesh sh ht⟩
  have z := (relative_clock (hr.mono fun _ h => h.1) mesh ht).mul sep
  rw [mul_zero] at z
  refine z.congr' ?_
  filter_upwards [hr] with i h
  rw [← mul_assoc,div_mul_cancel₀ _ h.1.ne']

theorem PeakLimit.high_signal (L : PeakLimit g slope hs N p r ρ) (touch : TraceTouch ρ)
    (hN : Tendsto N atTop atTop) (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (sh : Tendsto r atTop (𝓝 0)) (sep : Tendsto (fun i => r i*R i) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => zoomWeight (r i) *
      highRead (nativeEnergy g hs (N i) (p i)) (R i) (readTime (N i) (r i*t)))
      atTop (𝓝 (energyRead ρ t)) := by
  have z := (L.native hN hr mesh sh ht).sub (L.low_zero touch hN hr mesh sh sep
    (Eventually.of_forall fun i => readTime_pos (N i) (r i*t)))
  rw [sub_zero] at z
  refine z.congr fun i => ?_
  rw [← mul_sub,← split_read (native_specs _ _ _ _).2.1 (R i) (readTime_pos _ _),
    add_sub_cancel_left]

theorem native_bound (hg : g.IsSimple) (hs : 0 < slope) (hN : Tendsto N atTop atTop)
    (p : ℕ → ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ᶠ i in atTop, energyRead (nativeEnergy g hs (N i) (p i)) t ≤ C := by
  let u := min (t/2) traceRadius
  have hu : 0 < u := lt_min (half_pos ht) radius_pos
  have hi : u ≤ traceRadius := min_le_right _ _
  have w := zoomWeight_pos hu (hi.trans_lt radius_lt)
  have lim : Tendsto (fun i => readTime (N i) u) atTop (𝓝 u) := by
    simpa only [readTime,wilsonTime,oddAddress,div_eq_mul_inv,Function.comp_def] using
      (oddScale_tendsto hu.le).comp hN
  refine ⟨1/zoomWeight u,?_⟩
  filter_upwards [hN.eventually (envelope_exact hg hs),hN.eventually_ge_atTop 1,
    hN.eventually (oddScale_eventually hu (p := 0) (by simpa using hi.trans_lt radius_lt)),
    lim.eventually (gt_mem_nhds ((min_le_left _ _).trans_lt (half_lt_self ht) : u < t))]
    with i env hn lo le
  have fit : 2*oddAddress (N i) u ≤ (ravelLattice g slope (N i) (p i)).val := by
    rw [show (ravelLattice g slope (N i) (p i)).val = _ from ravel_lattice_even slope _ _]
    exact Nat.mul_le_mul_left _ ((address_fit hu hi).trans
      (le_mul_of_one_le_left (by omega) (by omega)))
  rw [(native_specs _ _ _ _).2.2 _ ht]
  apply ((cooled_anti _ le.le).trans (spectralLaw_bounds hs.le _
    hn (by unfold oddAddress; omega) fit).1).trans
  rw [le_div_iff₀ w,mul_comm]
  exact env.1 _ u hu hi lo.1

theorem native_high_zero (hg : g.IsSimple) (hs : 0 < slope) (hN : Tendsto N atTop atTop)
    (p : ℕ → ℕ) (far : Tendsto R atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => highRead (nativeEnergy g hs (N i) (p i)) (R i) t) atTop (𝓝 0) := by
  obtain ⟨_,bound⟩ := native_bound hg hs hN p (half_pos ht)
  exact physical_high_vanish (s := fun _ => t/2)
    (fun i => (native_specs _ _ _ _).2.1)
    (Eventually.of_forall fun _ => ⟨half_pos ht,half_le_self ht.le⟩)
    (far.const_mul_atTop (sub_pos.mpr (half_lt_self ht))) bound

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.PeakLimit.high_signal
#print axioms Foundations.Substitutions.WilsonTick.native_high_zero
