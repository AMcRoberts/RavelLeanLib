import Foundations.Substitutions.WilsonTick.RavelExpandingWindow

/-! # Simultaneous physical and resolved limits of a single sequence of Wilson laws -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

theorem two_scale_wilson (hg : g.IsSimple) (hs : 0 < slope)
    (z : TangentTraceSignal g slope hs) :
    ∃ (N p : ℕ → ℕ) (r : ℕ → ℝ) (ν ρ : Measure ℝ),
    StrictMono N ∧ Tendsto r atTop (𝓝[>] 0) ∧
    Tendsto (fun i => resolution (N i) (r i)) atTop atTop ∧
    NativeLimit g hs N p ν ∧ TraceTouch ρ ∧
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → Tendsto (fun i => r i * R i) atTop (𝓝 0) →
    ∀ t : ℝ, 0 < t →
      let μ := fun i => nativeEnergy g hs (N i) (p i)
      let u := fun i => readTime (N i) (r i*t)
      Tendsto (fun i => lowRead (μ i) (R i) t) atTop (𝓝 (energyRead ν t)) ∧
      Tendsto (fun i => highRead (μ i) (R i) t) atTop (𝓝 0) ∧
      Tendsto (fun i => zoomWeight (r i) * lowRead (μ i) (R i) (u i)) atTop (𝓝 0) ∧
      Tendsto (fun i => zoomWeight (r i) * highRead (μ i) (R i) (u i))
        atTop (𝓝 (energyRead ρ t)) ∧
      Real.exp (-12*t)/2 ≤ energyRead ρ t := by
  obtain ⟨N,p,r,ρ,hN,hr,sh,mesh,L,touch,_⟩ := z
  obtain ⟨φ,hφ,ν,P⟩ := native_limit hg hs hN.tendsto_atTop p
  have a := hφ.tendsto_atTop
  have b := hN.comp hφ
  have pos := a.eventually hr
  have s := sh.comp a
  have m := mesh.comp a
  have L' : PeakLimit g slope hs (N ∘ φ) (p ∘ φ) (r ∘ φ) ρ :=
    ⟨L.localFinite,L.supported,L.cut,fun f => (L.vague f).comp a,
      fun t ht u hu => cooled_moving L.supported L.cut
        (fun v hv => (L.moving v hv (fun _ => v) tendsto_const_nhds).comp a) ht hu⟩
  refine ⟨N ∘ φ,p ∘ φ,r ∘ φ,ν,ρ,b,tendsto_nhdsWithin_iff.mpr
    ⟨s,pos.mono fun _ h => h.1⟩,m,P,touch,fun R far sep t ht => ?_⟩
  exact ⟨P.low_signal hg b.tendsto_atTop far ht,
    native_high_zero hg hs b.tendsto_atTop _ far ht,
    L'.low_zero touch b.tendsto_atTop pos m s sep (Eventually.of_forall fun _ => readTime_pos _ _),
    L'.high_signal touch b.tendsto_atTop pos m s sep ht,touch.positive_all ht⟩

theorem intermediate_energy {r : ℕ → ℝ} (h : Tendsto r atTop (𝓝[>] 0)) :
    Tendsto (fun i => (Real.sqrt (r i))⁻¹) atTop atTop ∧
      Tendsto (fun i => r i * (Real.sqrt (r i))⁻¹) atTop (𝓝 0) := by
  obtain ⟨z,pos⟩ := tendsto_nhdsWithin_iff.mp h
  have a := z.sqrt
  rw [Real.sqrt_zero] at a
  refine ⟨tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨a,
    pos.mono fun i hi => Real.sqrt_pos.mpr hi⟩),a.congr' ?_⟩
  filter_upwards [pos] with i hi
  change 0 < r i at hi
  rw [← div_eq_mul_inv,eq_div_iff (Real.sqrt_pos.mpr hi).ne',Real.mul_self_sqrt hi.le]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.two_scale_wilson
#print axioms Foundations.Substitutions.WilsonTick.intermediate_energy
