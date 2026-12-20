import Foundations.Substitutions.WilsonTick.RavelEnvelopeLimit

/-! # Convergence of the spectral read at moving physical times -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section

theorem cooled_anti (μ : FiniteMeasure TraceEnergyCoordinate) : Antitone (cooled μ) := by
  intro s t le
  unfold cooled
  rw [NNReal.coe_le_coe,← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass]
  change (μ : Measure TraceEnergyCoordinate).withDensity (traceWeight (max 0 t)) univ ≤
    (μ : Measure TraceEnergyCoordinate).withDensity (traceWeight (max 0 s)) univ
  rw [withDensity_apply _ MeasurableSet.univ,withDensity_apply _ MeasurableSet.univ]
  apply lintegral_mono
  intro x
  exact ENNReal.rpow_le_rpow_of_exponent_ge (by
    have hb := ENNReal.ofReal_le_ofReal x.2.2
    simpa only [ENNReal.ofReal_one] using hb) (max_le_max le_rfl le)

def energyRead (ρ : Measure ℝ) (t : ℝ) := ∫ E, Real.exp (-t * E) ∂ρ

def HasEnergyCutoffs (ρ : Measure ℝ) :=
  ∀ t : ℝ, 0 < t → (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) < ∞

theorem energyRead_integrable {ρ : Measure ℝ} (h : HasEnergyCutoffs ρ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun E => Real.exp (-t * E)) ρ :=
  ⟨(show Continuous (fun E : ℝ => Real.exp (-t * E)) from by fun_prop).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.exp_nonneg _)).mpr (h t ht)⟩

theorem energyRead_eq {ρ : Measure ℝ} (h : HasEnergyCutoffs ρ) {t : ℝ} (ht : 0 < t) :
    energyRead ρ t = (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ).toReal := by
  rw [← ofReal_integral_eq_lintegral_ofReal (energyRead_integrable h ht)
    (Eventually.of_forall fun _ => Real.exp_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.exp_nonneg _)]
  rfl

theorem energyRead_continuous {ρ : Measure ℝ} (hn : ρ (Iio 0) = 0) (h : HasEnergyCutoffs ρ)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (energyRead ρ) t := by
  have hae : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  refine continuousAt_of_dominated (F := fun s E => Real.exp (-s*E)) ?_ ?_
    (energyRead_integrable h (half_pos ht)) ?_
  · exact Eventually.of_forall fun s =>
      (show Continuous (fun E : ℝ => Real.exp (-s*E)) by fun_prop).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (half_lt_self ht)] with s hs
    filter_upwards [hae] with E he
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs.le) he)
  · exact Eventually.of_forall fun E => by fun_prop

theorem cooled_moving {μ : ℕ → FiniteMeasure TraceEnergyCoordinate} {ρ : Measure ℝ}
    (hn : ρ (Iio 0) = 0) (h : HasEnergyCutoffs ρ)
    (conv : ∀ t : ℝ, 0 < t → Tendsto (fun i => cooled (μ i) t) atTop (𝓝 (energyRead ρ t)))
    {s : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun i => cooled (μ i) (s i)) atTop (𝓝 (energyRead ρ t)) := by
  have ct := (energyRead_continuous hn h ht).tendsto
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have e := (ct.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] t) _).eventually
      (lt_mem_nhds hb)
    obtain ⟨u,hu,hu'⟩ := (e.and self_mem_nhdsWithin).exists
    have htu : t < u := hu'
    filter_upwards [(conv u (ht.trans htu)).eventually (lt_mem_nhds hu),
      hs.eventually (gt_mem_nhds htu)] with i hi le
    exact hi.trans_le (cooled_anti _ le.le)
  · intro b hb
    have e := (ct.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] t) _).eventually
      (gt_mem_nhds hb)
    have ep : ∀ᶠ u in 𝓝[<] t, 0 < u := (lt_mem_nhds ht : ∀ᶠ u in 𝓝 t, 0 < u).filter_mono
      nhdsWithin_le_nhds
    obtain ⟨u,hu,hp,hu'⟩ := (e.and (ep.and self_mem_nhdsWithin)).exists
    have hut : u < t := hu'
    filter_upwards [(conv u hp).eventually (gt_mem_nhds hu),
      hs.eventually (lt_mem_nhds hut)] with i hi le
    exact (cooled_anti _ le.le).trans_lt hi

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.cooled_moving
