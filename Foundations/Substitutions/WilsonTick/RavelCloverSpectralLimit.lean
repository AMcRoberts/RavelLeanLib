import Foundations.Substitutions.WilsonTick.RavelCloverSplitMeasure

/-! # The original axial law is the sum of the two positive spectral laws -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
namespace CloverSplit
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : Bool → ℕ → ℝ → ℝ} {G : Bool → ℝ → ℝ}

theorem split_total (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {ρ τ : Measure ℝ} (hr : Represents (G true) ρ) (ht : Represents (G false) τ) :
    HasEnergyCutoffs (ρ + τ) ∧ (ρ + τ) (Iio 0) = 0 ∧
    (ρ + τ).HasTemperateGrowth ∧
    (∀ t : ℝ, 0 < t → energyRead (ρ + τ) t = G true t + G false t) ∧
    (∀ t : ℝ, 0 < t → t ≤ traceRadius → zoomWeight t * energyRead (ρ + τ) t ≤ 1) ∧
    (∀ t : ℝ, 0 < t → Tendsto (fun i => F true (o i) t + F false (o i) t)
      atTop (𝓝 (energyRead (ρ + τ) t))) := by
  obtain ⟨c,e,cρ,_,r,_⟩ := hr
  obtain ⟨d,f,cτ,_,s,_⟩ := ht
  have : IsFiniteMeasureOnCompacts (ρ+τ) := by
    constructor
    intro K hk
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hk.measure_lt_top,hk.measure_lt_top⟩
  have cut : HasEnergyCutoffs (ρ + τ) := by
    intro t h
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨c t h,d t h⟩
  have read (t : ℝ) (h : 0 < t) : energyRead (ρ + τ) t = G true t + G false t := by
    rw [r t h,s t h]
    exact integral_add_measure (energyRead_integrable c h) (energyRead_integrable d h)
  have vol (t : ℝ) (h : 0 < t) : Tendsto (fun i => F true (o i) t + F false (o i) t)
      atTop (𝓝 (energyRead (ρ + τ) t)) := by
    rw [read t h]
    exact (L.volume true t h).add (L.volume false t h)
  have cap (t : ℝ) (h : 0 < t) (fit : t ≤ traceRadius) :
      zoomWeight t * energyRead (ρ + τ) t ≤ 1 := by
    apply le_of_tendsto ((vol t h).const_mul _)
    refine Eventually.of_forall fun i => ?_
    have hi : t ∈ timeRange (o i) :=
      ⟨h,by linarith [fit.trans_lt radius_lt,Nat.cast_nonneg (α := ℝ) (o i)]⟩
    have b (a) := L.mesh a _ _ hi _ ((oddScale_tendsto h.le).comp L.meshMono.tendsto_atTop)
    apply le_of_tendsto (((b true).add (b false)).const_mul _)
    filter_upwards [L.meshMono.tendsto_atTop.eventually (envelope_exact hg hs),
      L.meshMono.tendsto_atTop.eventually (oddScale_eventually h hi.2)] with n hN z
    simp only [value_total]
    exact hN.1 (o i) t h fit z.1
  exact ⟨cut,by simp [Measure.add_apply,e,f],trace_temperate_scaled cut cap,read,cap,vol⟩

theorem mesh_total (L : Joint g slope m o F G) (p : ℕ) (t : ℝ) (h : t ∈ timeRange p)
    (k : ℕ → ℕ) (hk : Tendsto (fun i => oddTraceTime (m i) (k i)) atTop (𝓝 t)) :
    Tendsto (fun i => traceNormalization g slope (m i)^2 *
      ravelTwoPoint g slope (m i) p (2*k i+1)) atTop (𝓝 (F true p t + F false p t)) := by
  simpa only [value_total] using
    (L.mesh true p t h k hk).add (L.mesh false p t h k hk)

/-- Choose the mesh first, then take both limits of the axial decomposition
and the separated tests on the original clover family on that choice. -/
theorem spectral_limit (hg : g.IsSimple) (hs : 0 < slope) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ, ∃ M : Bool → ℕ → ℝ → ℝ,
      WilsonRegularity (refineWilsonMesh (cloverFamily g slope) (φ ∘ ψ) (hφ.comp hψ)) ∧
      SplitMesh g slope (φ ∘ ψ) M ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        (∃ H, CloverPairLimit g slope (φ ∘ ψ) (hφ.comp hψ) (p ∘ q) H) ∧
        ∃ A : Bool → ℝ → ℝ, ∃ ρ τ : Measure ℝ,
          Joint g slope (φ ∘ ψ) (p ∘ q) M A ∧
          Represents (A true) ρ ∧ Represents (A false) τ ∧
          HasEnergyCutoffs (ρ+τ) ∧ (ρ+τ) (Iio 0) = 0 ∧ (ρ+τ).HasTemperateGrowth ∧
          (∀ t : ℝ, 0 < t → energyRead (ρ+τ) t = A true t + A false t) ∧
          (∀ t : ℝ, 0 < t → t ≤ traceRadius → zoomWeight t * energyRead (ρ+τ) t ≤ 1) ∧
          (∀ t : ℝ, 0 < t → Tendsto (fun i => M true (p (q i)) t + M false (p (q i)) t)
            atTop (𝓝 (energyRead (ρ+τ) t))) := by
  obtain ⟨u,hu,M,hM,volume⟩ := limits hg hs hφ
  obtain ⟨v,hv,reg,full⟩ := clover_limits hg hs (hφ.comp hu)
  have mesh : SplitMesh g slope (φ ∘ (u ∘ v)) M := by
    have base (a : Bool) (p : ℕ) (t : ℝ) (ht : t ∈ timeRange p) :=
      (hM a p t ht _ ((oddScale_tendsto ht.1.le).comp (hφ.comp hu).tendsto_atTop)).comp
        hv.tendsto_atTop
    exact moving hg hs (hφ.comp (hu.comp hv)) base
  refine ⟨u ∘ v,hu.comp hv,M,reg,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,A,_,vol⟩ := volume p hp
  obtain ⟨z,hz,H,hH⟩ := full (p ∘ q) (hp.comp hq)
  have L : Joint g slope (φ ∘ (u ∘ v)) (p ∘ (q ∘ z)) M A :=
    ⟨hφ.comp (hu.comp hv),hp.comp (hq.comp hz),mesh,
      fun a t ht => (vol a t ht).comp hz.tendsto_atTop⟩
  obtain ⟨ρ,hr⟩ := measure L hg hs true
  obtain ⟨τ,ht⟩ := measure L hg hs false
  exact ⟨q ∘ z,hq.comp hz,⟨H,hH⟩,A,ρ,τ,L,hr,ht,split_total hg hs L hr ht⟩

end CloverSplit
end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.spectral_limit
