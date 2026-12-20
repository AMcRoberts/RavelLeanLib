import Foundations.Substitutions.WilsonTick.RavelPeakRescale

/-! # Spectral limits at measured trace maxima -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology CompactlySupported
open scoped NNReal ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ → ℕ} {r : ℕ → ℝ}

def peakValue (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) :=
  scaledTrace g slope N p r (oddAddress N r)

/-- One law, in the units picked by the measured radius, for all moving
time addresses on the selected subsequence. -/
structure PeakLimit (g : GaugeGroup) (slope : ℝ) (hs : 0 < slope)
    (N p : ℕ → ℕ) (r : ℕ → ℝ) (ρ : Measure ℝ) : Prop where
  localFinite : IsFiniteMeasureOnCompacts ρ
  supported : ρ (Iio 0) = 0
  cut : HasEnergyCutoffs ρ
  vague : ∀ f : C_c(ℝ, ℝ), Tendsto
    (fun i => ∫ E, f E ∂traceEnergyMeasure (scaledLaw g hs (N i) (p i) (r i))) atTop
    (𝓝 (∫ E, f E ∂ρ))
  moving : ∀ t : ℝ, 0 < t → ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) →
    Tendsto (fun i => cooled (scaledLaw g hs (N i) (p i) (r i)) (u i)) atTop (𝓝 (energyRead ρ t))

theorem extract_peak_law (hg : g.IsSimple) (hs : 0 < slope)
    (hN : Tendsto N atTop atTop)
    (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop) (p : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Measure ℝ, PeakLimit g slope hs (N ∘ φ) (p ∘ φ) (r ∘ φ) ρ := by
  let μ := fun i => scaledLaw g hs (N i) (p i) (r i)
  have bound : ∀ t : ℝ, ∀ ht : 0 < t, ∃ C : ℝ≥0, ∀ᶠ i in atTop, (traceTilt (μ i) ht.le).mass ≤ C := by
    intro t ht
    refine ⟨⟨(min (t/2) 1 ^ 8)⁻¹,by positivity⟩,?_⟩
    filter_upwards [scaled_cutoff (p := p) hg hs hN hr mesh t ht] with i b
    rw [cooled_eq _ ht.le] at b
    exact b
  obtain ⟨φ,hφ,ρ,hc,hn,cut,limit,vague⟩ := trace_measure_subsequence μ bound
  refine ⟨φ,hφ,ρ,hc,hn,cut,vague,fun t ht u hu => ?_⟩
  have conv (s) (hs' : 0 < s) : Tendsto (fun i => cooled (μ (φ i)) s) atTop (𝓝 (energyRead ρ s)) := by
    simp_rw [cooled_eq _ hs'.le,energyRead_eq cut hs']
    exact limit s hs'
  exact cooled_moving hn cut conv ht hu

variable {hs : 0 < slope} {ρ : Measure ℝ}

theorem PeakLimit.nonvanishing (L : PeakLimit g slope hs N p r ρ)
    (hN : Tendsto N atTop atTop) (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (peak : Tendsto (fun i => peakValue g slope (N i) (p i) (r i)) atTop (𝓝 1)) :
    1/2 ≤ energyRead ρ 1 ∧ ρ ≠ 0 := by
  have h := scaled_address_limit (hr.mono fun _ h => h.1) mesh zero_lt_one
  simp only [mul_one] at h
  have c := L.moving 1 zero_lt_one _ h
  have lower : 1 ≤ 2 * energyRead ρ 1 := by
    apply le_of_tendsto_of_tendsto peak (c.const_mul _)
    filter_upwards [hr,hN.eventually_ge_atTop 1,mesh.eventually_ge_atTop 2] with i ri hn hi
    obtain ⟨lo,fit⟩ := scaled_address_fit (g := g) (slope := slope) (p := p i)
      ri.1 zero_lt_one (by simpa using ri.2) (by simpa using hi)
    simp only [mul_one] at lo fit
    have e := scaledLaw_eq g hs hn ri.1 _ (by unfold oddAddress; omega) fit
    apply e.2.trans
    apply mul_le_mul_of_nonneg_right _ (cooled_nonneg _ _)
    let a := (resolution (N i) (r i))⁻¹
    have ap : 0 < a := inv_pos.mpr (lt_of_lt_of_le (by norm_num) hi)
    have len : 0 < ((ravelLattice g slope (N i) (p i)).val:ℝ) :=
      Nat.cast_pos.mpr (ravelLattice g slope (N i) (p i)).pos
    have ne := (div_le_one (mul_pos len ap)).mpr
      (show 2*((oddAddress (N i) (r i):ℝ)*a) ≤ _ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fit) ap.le)
    exact (add_le_add_right ne 1).trans_eq (by norm_num)
  refine ⟨by linarith,fun e => ?_⟩
  rw [e,energyRead] at lower
  norm_num at lower

theorem PeakLimit.scaled_read (L : PeakLimit g slope hs N p r ρ)
    (hN : Tendsto N atTop atTop) (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (shrinks : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => scaledTrace g slope (N i) (p i) (r i) (oddAddress (N i) (r i*t)))
      atTop (𝓝 (energyRead ρ t)) := by
  let j := fun i => oddAddress (N i) (r i*t)
  let u := fun i => (j i:ℝ) * (resolution (N i) (r i))⁻¹
  have tu : Tendsto u atTop (𝓝 t) := scaled_address_limit (hr.mono fun _ h => h.1) mesh ht
  have c := L.moving t ht u tu
  have b := (((tu.mul shrinks).const_add 1).mul c)
  rw [mul_zero,add_zero,one_mul] at b
  have st := shrinks.mul_const t
  rw [zero_mul] at st
  have bounds : ∀ᶠ i in atTop, let m := cooled (scaledLaw g hs (N i) (p i) (r i)) (u i)
      let X := scaledTrace g slope (N i) (p i) (r i) (j i)
      m ≤ X ∧ X ≤ (1+u i*r i)*m := by
    filter_upwards [hr,hN.eventually_ge_atTop 1,st.eventually (gt_mem_nhds radius_pos),
      mesh.eventually_ge_atTop (2/t)] with i ri hn small high
    obtain ⟨lo,fit⟩ := scaled_address_fit (g := g) (slope := slope) (p := p i) ri.1 ht small.le high
    have e := scaledLaw_eq g hs hn ri.1 _ (by unfold oddAddress; omega) fit
    refine ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (cooled_nonneg _ _))⟩
    have eq : ((ravelLattice g slope (N i) (p i)).val:ℝ) * (resolution (N i) (r i))⁻¹ =
        2 * ((p i:ℝ)+1) / r i := by
      rw [show (ravelLattice g slope (N i) (p i)).val = _ from ravel_lattice_even slope _ _]
      unfold resolution
      push_cast
      have := ri.1
      field_simp
    rw [eq]
    have hp := ri.1
    change 2*u i / (2*((p i:ℝ)+1)/r i) ≤ u i*r i
    rw [div_div_eq_mul_div,mul_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    have ui : 0 ≤ u i := by unfold u resolution; positivity
    exact div_le_self (by positivity) (by simp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' c b (bounds.mono fun i h => h.1)
    (bounds.mono fun i h => h.2)

theorem zoom_scale_ratio (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (shrinks : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => zoomWeight (r i*t) / zoomWeight (r i)) atTop (𝓝 (t^8)) := by
  have pos := hr.mono fun _ h => h.1
  have z : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨shrinks,pos⟩
  have lg := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp z)
  have lim : Tendsto (fun i => Real.log t / Real.log (r i)⁻¹) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lg
  have a := (((lim.const_sub 1).pow 2).const_mul (t^8))
  rw [sub_zero,one_pow,mul_one] at a
  refine a.congr' ?_
  filter_upwards [hr] with i h
  have hl := Real.log_pos (one_lt_inv_iff₀.mpr ⟨h.1,h.2.trans_lt radius_lt⟩)
  have hp := h.1
  rw [zoomWeight,zoomWeight,mul_inv,Real.log_mul (by positivity) (by positivity),Real.log_inv t]
  generalize Real.log (r i)⁻¹ = x at hl ⊢
  field_simp
  ring

theorem PeakLimit.touch (L : PeakLimit g slope hs N p r ρ)
    (hg : g.IsSimple) (hN : Tendsto N atTop atTop)
    (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (shrinks : Tendsto r atTop (𝓝 0))
    (peak : Tendsto (fun i => peakValue g slope (N i) (p i) (r i)) atTop (𝓝 1)) :
    energyRead ρ 1 = 1 ∧ ∀ t : ℝ, 0 < t → t^8 * energyRead ρ t ≤ 1 := by
  constructor
  · have h := L.scaled_read hN hr mesh shrinks zero_lt_one
    simp only [mul_one] at h
    exact tendsto_nhds_unique h peak
  intro t ht
  have a := (zoom_scale_ratio hr shrinks ht).mul (L.scaled_read hN hr mesh shrinks ht)
  apply le_of_tendsto a
  have rt := shrinks.mul_const t
  rw [zero_mul] at rt
  filter_upwards [hN.eventually (envelope_exact hg hs),hr,mesh.eventually_ge_atTop (2/t),
    rt.eventually (gt_mem_nhds radius_pos)] with i env h m c
  have hj := (scaled_address_fit (g := g) (slope := slope) (p := p i) h.1 ht c.le m).1
  have w := zoomWeight_pos h.1 (h.2.trans_lt radius_lt)
  rw [scaledTrace,← mul_assoc,div_mul_cancel₀ _ w.ne']
  exact env.1 _ _ (mul_pos h.1 ht) c.le hj

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.PeakLimit.nonvanishing
#print axioms Foundations.Substitutions.WilsonTick.PeakLimit.touch
