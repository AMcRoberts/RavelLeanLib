import Foundations.Substitutions.WilsonTick.RavelSpectralMeasure
import Foundations.Substitutions.WilsonTick.RavelTraceSandwich

/-!
# Limits of renormalized transfer measures

Use the compact energy coordinate `x = exp (-E)`. At positive time `t`, the
finite measure with density `x ^ t` carries the trace two-point function.
The positive-time limits glue by the exact multiplication of time weights.
Undoing the weight gives one measure, which may have infinite total mass.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Set Topology CompactlySupported
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

/-- The compact energy coordinate with zero representing infinite energy. -/
abbrev TraceEnergyCoordinate := Icc (0 : ℝ) 1

def traceWeight (t : ℝ) (x : TraceEnergyCoordinate) : ℝ≥0∞ :=
  ENNReal.ofReal (x : ℝ) ^ t

private theorem traceWeight_measurable (t : ℝ) : Measurable (traceWeight t) :=
  ENNReal.continuous_rpow_const.measurable.comp
    (ENNReal.continuous_ofReal.measurable.comp continuous_subtype_val.measurable)

private theorem traceWeight_le_one {t : ℝ} (ht : 0 ≤ t) (x : TraceEnergyCoordinate) :
    traceWeight t x ≤ 1 := by
  rw [traceWeight, ← ENNReal.one_rpow t]
  have hbase := ENNReal.ofReal_le_ofReal x.2.2
  rw [ENNReal.ofReal_one] at hbase
  exact ENNReal.rpow_le_rpow hbase ht

def traceTilt (μ : FiniteMeasure TraceEnergyCoordinate) {t : ℝ} (ht : 0 ≤ t) :
    FiniteMeasure TraceEnergyCoordinate := by
  let m : Measure TraceEnergyCoordinate := μ
  haveI : IsFiniteMeasure m := μ.2
  refine ⟨m.withDensity (traceWeight t), isFiniteMeasure_withDensity ?_⟩
  have h := lintegral_mono (μ := m)
    (show ∀ x, traceWeight t x ≤ (fun _ => (1 : ℝ≥0∞)) x from traceWeight_le_one ht)
  rw [lintegral_const, one_mul] at h
  exact ne_top_of_le_ne_top (measure_ne_top m univ) h


private theorem traceTilt_add (μ : FiniteMeasure TraceEnergyCoordinate) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    traceTilt μ (add_nonneg hs ht) = traceTilt (traceTilt μ hs) ht := by
  apply Subtype.ext
  change (μ : Measure TraceEnergyCoordinate).withDensity (traceWeight (s + t)) =
    ((μ : Measure TraceEnergyCoordinate).withDensity (traceWeight s)).withDensity (traceWeight t)
  rw [← withDensity_mul _ (traceWeight_measurable s) (traceWeight_measurable t)]
  congr 1
  funext x
  exact ENNReal.rpow_add_of_nonneg _ _ hs ht

private theorem traceTilt_tendsto {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure TraceEnergyCoordinate} {ν : FiniteMeasure TraceEnergyCoordinate}
    (h : Tendsto μ l (𝓝 ν)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => traceTilt (μ i) ht) l (𝓝 (traceTilt ν ht)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let w : TraceEnergyCoordinate → ℝ≥0 :=
    fun x => ⟨(x : ℝ) ^ t, Real.rpow_nonneg x.2.1 _⟩
  have hw : Continuous w :=
    ((Real.continuous_rpow_const ht).comp continuous_subtype_val).subtype_mk _
  let wf : TraceEnergyCoordinate →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (w x : ℝ) * f x, (NNReal.continuous_coe.comp hw).mul f.continuous⟩
  have eq (η : FiniteMeasure TraceEnergyCoordinate) :
      ∫ x, f x ∂(traceTilt η ht : Measure TraceEnergyCoordinate) =
        ∫ x, wf x ∂(η : Measure TraceEnergyCoordinate) := by
    change ∫ x, f x ∂((η : Measure TraceEnergyCoordinate).withDensity (traceWeight t)) = _
    have hweight : traceWeight t = fun x => (w x : ℝ≥0∞) := by
      funext x
      rw [traceWeight, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_rpow_of_nonneg x.2.1 ht
    rw [hweight, integral_withDensity_eq_integral_smul hw.measurable]
    rfl
  simp_rw [eq]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h wf

/-- A common limit for the positive-time cutoffs. Use the same ultrafilter
for all times, so the exact time-weight identity descends to the limits. -/
theorem trace_tilted_limits (μ : ℕ → FiniteMeasure TraceEnergyCoordinate)
    (bound : ∀ t : ℝ, ∀ ht : 0 < t, ∃ C : ℝ≥0,
      ∀ᶠ i : ℕ in atTop, (traceTilt (μ i) ht.le).mass ≤ C) :
    ∃ (𝒰 : Ultrafilter ℕ) (_ : (𝒰 : Filter ℕ) ≤ atTop)
      (ν : ℝ → FiniteMeasure TraceEnergyCoordinate),
      (∀ t (ht : 0 < t),
        Tendsto (fun i => traceTilt (μ i) ht.le) (𝒰 : Filter ℕ) (𝓝 (ν t))) ∧
      (∀ s t (_hs : 0 < s) (hst : s ≤ t), traceTilt (ν s) (sub_nonneg.mpr hst) = ν t) := by
  classical
  let 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have limitAt (t : ℝ) (ht : 0 < t) : ∃ ν,
      Tendsto (fun i => traceTilt (μ i) ht.le) (𝒰 : Filter ℕ) (𝓝 ν) := by
    obtain ⟨C, hC⟩ := bound t ht
    obtain ⟨ν, _, hv⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace
      (E := TraceEnergyCoordinate) C).ultrafilter_le_nhds
        (𝒰.map (fun i => traceTilt (μ i) ht.le)) (by
          change Filter.map _ (𝒰 : Filter ℕ) ≤ _
          rw [le_principal_iff]
          exact h𝒰 hC)
    exact ⟨ν, hv⟩
  let ν (t : ℝ) := if ht : 0 < t then (limitAt t ht).choose else 0
  have hν (t : ℝ) (ht : 0 < t) :
      Tendsto (fun i => traceTilt (μ i) ht.le) (𝒰 : Filter ℕ) (𝓝 (ν t)) := by
    simpa only [ν, dif_pos ht] using (limitAt t ht).choose_spec
  refine ⟨𝒰, h𝒰, ν, hν, fun s t hs hst => ?_⟩
  have ht := hs.trans_le hst
  have hsub := sub_nonneg.mpr hst
  have step (i : ℕ) : traceTilt (traceTilt (μ i) hs.le) hsub = traceTilt (μ i) ht.le := by
    rw [← traceTilt_add]
    congr 1
    ring
  exact tendsto_nhds_unique (by simpa only [step] using traceTilt_tendsto (hν s hs) hsub)
    (hν t ht)

private theorem traceWeight_zero {t : ℝ} (ht : 0 < t) {x : TraceEnergyCoordinate}
    (hx : (x : ℝ) = 0) : traceWeight t x = 0 := by
  rw [traceWeight, hx, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos ht]

private def traceUnweight (x : TraceEnergyCoordinate) : ℝ≥0∞ :=
  ENNReal.ofReal ((x : ℝ)⁻¹)

private theorem traceUnweight_measurable : Measurable traceUnweight :=
  ENNReal.continuous_ofReal.measurable.comp continuous_subtype_val.measurable.inv

private theorem traceUnweight_eq {x : TraceEnergyCoordinate} (hx : (x : ℝ) ≠ 0) :
    traceUnweight x = traceWeight (-1) x := by
  rw [traceUnweight, traceWeight, ENNReal.ofReal_rpow_of_pos (lt_of_le_of_ne x.2.1 (Ne.symm hx)),
    Real.rpow_neg_one]

private theorem trace_glue_weight {r s : ℝ} (hs : s < 1) (hsr : s < r)
    (x : TraceEnergyCoordinate) :
    traceWeight (1 - s) x * traceUnweight x * traceWeight r x = traceWeight (r - s) x := by
  by_cases hx : (x : ℝ) = 0
  · rw [traceWeight_zero (sub_pos.mpr hs) hx, zero_mul, zero_mul]
    rw [traceWeight_zero (sub_pos.mpr hsr) hx]
  · have hp : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx)
    have hne : ENNReal.ofReal (x : ℝ) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp)
    rw [traceUnweight_eq hx]
    unfold traceWeight
    rw [← ENNReal.rpow_add _ _ hne ENNReal.ofReal_ne_top,
      ← ENNReal.rpow_add _ _ hne ENNReal.ofReal_ne_top,
      show 1 - s + -1 + r = r - s by ring]

private def traceEnergy (x : TraceEnergyCoordinate) : ℝ := -Real.log (x : ℝ)

private theorem traceEnergy_measurable : Measurable traceEnergy :=
  (Real.measurable_log.comp continuous_subtype_val.measurable).neg

/-- The ordinary energy measure of a compactified measure. An atom at
the zero coordinate has infinite energy and is omitted. -/
def traceEnergyMeasure (m : Measure TraceEnergyCoordinate) : Measure ℝ :=
  (m.restrict {x | (x : ℝ) ≠ 0}).map traceEnergy

/-- Recover the energy measure from its time-one cutoff. -/
def traceUncooledMeasure (m : Measure TraceEnergyCoordinate) : Measure ℝ :=
  (m.withDensity traceUnweight).map traceEnergy

private theorem trace_deweight (m : FiniteMeasure TraceEnergyCoordinate) :
    traceUncooledMeasure (traceTilt m (show (0 : ℝ) ≤ 1 by norm_num)) =
      traceEnergyMeasure m := by
  change (((m : Measure TraceEnergyCoordinate).withDensity (traceWeight 1)).withDensity
    traceUnweight).map traceEnergy = _
  rw [← withDensity_mul _ (traceWeight_measurable _) traceUnweight_measurable,
    traceEnergyMeasure, ← withDensity_indicator_one]
  · congr 2
    funext x
    by_cases hx : (x : ℝ) = 0
    · rw [Set.indicator_of_notMem (show x ∉ {x : TraceEnergyCoordinate | (x : ℝ) ≠ 0} from
        fun h => h hx)]
      simp [traceWeight, hx, traceUnweight]
    · rw [Pi.mul_apply, traceUnweight_eq hx]
      change ENNReal.ofReal (x : ℝ) ^ (1 : ℝ) * ENNReal.ofReal (x : ℝ) ^ (-1 : ℝ) =
        Set.indicator {x : TraceEnergyCoordinate | (x : ℝ) ≠ 0} 1 x
      rw [← ENNReal.rpow_add _ _ (ne_of_gt (ENNReal.ofReal_pos.mpr
        (lt_of_le_of_ne x.2.1 (Ne.symm hx)))) ENNReal.ofReal_ne_top]
      rw [Set.indicator_of_mem (show x ∈ {x : TraceEnergyCoordinate | (x : ℝ) ≠ 0} from hx)]
      simp
  · exact (measurableSet_singleton 0).compl.preimage continuous_subtype_val.measurable

/-- Compactly supported observations of energy can be read from the
time-one cutoff. The inverse weight is zero near the infinite-energy end
after multiplication by the test function. -/
private theorem traceUncooled_tendsto {ι : Type*} {l : Filter ι}
    {m : ι → FiniteMeasure TraceEnergyCoordinate} {ν : FiniteMeasure TraceEnergyCoordinate}
    (h : Tendsto m l (𝓝 ν)) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun i => ∫ E, f E ∂traceUncooledMeasure (m i)) l
      (𝓝 (∫ E, f E ∂traceUncooledMeasure ν)) := by
  let F (x : TraceEnergyCoordinate) := (x : ℝ)⁻¹ * f (traceEnergy x)
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (x : ℝ) = 0
    · obtain ⟨B, hB⟩ := f.hasCompactSupport.bddAbove
      have near : ∀ᶠ z : TraceEnergyCoordinate in 𝓝 x, (z : ℝ) < Real.exp (-B) :=
        continuous_subtype_val.continuousAt.eventually (gt_mem_nhds (by rw [hx]; positivity))
      have hv : F =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [near] with z hz
        by_cases hz0 : (z : ℝ) = 0
        · simp [F, hz0]
        have zpos : 0 < (z : ℝ) := lt_of_le_of_ne z.2.1 (Ne.symm hz0)
        have hg := Real.log_lt_log zpos hz
        rw [Real.log_exp] at hg
        have hfz : f (traceEnergy z) = 0 := by
          by_contra hn
          have hzB : B < traceEnergy z := by unfold traceEnergy; linarith
          exact (not_le_of_gt hzB)
            (hB (subset_tsupport (f : ℝ → ℝ) hn))
        simp [F, hfz]
      exact continuousAt_const.congr hv.symm
    · exact (continuous_subtype_val.continuousAt.inv₀ hx).mul
        (f.continuous.continuousAt.comp
          ((Real.continuousAt_log hx).comp continuous_subtype_val.continuousAt).neg)
  let F' := BoundedContinuousFunction.mkOfCompact (⟨F, hF⟩ : C(TraceEnergyCoordinate, ℝ))
  have read (m' : FiniteMeasure TraceEnergyCoordinate) :
      ∫ E, f E ∂traceUncooledMeasure m' =
        ∫ x, F' x ∂(m' : Measure TraceEnergyCoordinate) := by
    unfold traceUncooledMeasure
    rw [integral_map (f := fun E : ℝ => f E) traceEnergy_measurable.aemeasurable
      (show Continuous (fun E : ℝ => f E) from f.continuous).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul traceUnweight_measurable
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (traceUnweight x).toReal * f (traceEnergy x) = F x
      rw [traceUnweight, ENNReal.toReal_ofReal (inv_nonneg.mpr x.2.1)]
  simp_rw [read]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h F'

/-- Undo a single reference cutoff after gluing all positive-time cutoffs.
The resulting energy measure has the prescribed Laplace transforms. -/
theorem trace_measure_of_consistent_tilts
    (ν : ℝ → FiniteMeasure TraceEnergyCoordinate)
    (glue : ∀ s t (_hs : 0 < s) (hst : s ≤ t),
      traceTilt (ν s) (sub_nonneg.mpr hst) = ν t) :
    let μ := traceUncooledMeasure (ν 1)
    IsFiniteMeasureOnCompacts μ ∧ μ (Iio 0) = 0 ∧
      ∀ t : ℝ, 0 < t →
        (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂μ) =
          (ν t : Measure TraceEnergyCoordinate) univ := by
  let raw := (ν 1 : Measure TraceEnergyCoordinate).withDensity traceUnweight
  let μ := raw.map traceEnergy
  change IsFiniteMeasureOnCompacts μ ∧ μ (Iio 0) = 0 ∧ _
  have redens (t : ℝ) (ht : 0 < t) :
      raw.withDensity (traceWeight t) = (ν t : Measure TraceEnergyCoordinate) := by
    let s := min t 1 / 2
    have hs : 0 < s := div_pos (lt_min ht zero_lt_one) (by norm_num)
    have hst : s < t := (half_lt_self (lt_min ht zero_lt_one)).trans_le (min_le_left _ _)
    have hs1 : s < 1 := (half_lt_self (lt_min ht zero_lt_one)).trans_le (min_le_right _ _)
    have first : (ν 1 : Measure TraceEnergyCoordinate) =
        (ν s : Measure TraceEnergyCoordinate).withDensity (traceWeight (1 - s)) :=
      congrArg FiniteMeasure.toMeasure (glue s 1 hs hs1.le).symm
    have last : (ν t : Measure TraceEnergyCoordinate) =
        (ν s : Measure TraceEnergyCoordinate).withDensity (traceWeight (t - s)) :=
      congrArg FiniteMeasure.toMeasure (glue s t hs hst.le).symm
    dsimp only [raw]
    rw [first, last, ← withDensity_mul _ traceUnweight_measurable (traceWeight_measurable _),
      ← withDensity_mul _ (traceWeight_measurable _)
        (traceUnweight_measurable.mul (traceWeight_measurable _))]
    congr 1
    funext x
    change traceWeight (1 - s) x * (traceUnweight x * traceWeight t x) = _
    rw [← mul_assoc]
    exact trace_glue_weight hs1 hst x
  have hzero : raw {x | (x : ℝ) = 0} = 0 := by
    let s : ℝ := 1 / 2
    have he : (ν 1 : Measure TraceEnergyCoordinate) =
        (ν s : Measure TraceEnergyCoordinate).withDensity (traceWeight (1 - s)) :=
      congrArg FiniteMeasure.toMeasure (glue s 1 (by norm_num [s]) (by norm_num [s])).symm
    have hmeas : MeasurableSet {x : TraceEnergyCoordinate | (x : ℝ) = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage continuous_subtype_val.measurable
    apply withDensity_absolutelyContinuous _ _
    rw [he, withDensity_apply _ hmeas]
    calc
      _ = ∫⁻ _x in {x : TraceEnergyCoordinate | (x : ℝ) = 0}, (0 : ℝ≥0∞)
          ∂(ν s : Measure TraceEnergyCoordinate) :=
        setLIntegral_congr_fun hmeas fun x hx => traceWeight_zero (by norm_num [s]) hx
      _ = 0 := by simp
  have support : μ (Iio 0) = 0 := by
    dsimp only [μ]
    rw [Measure.map_apply traceEnergy_measurable measurableSet_Iio]
    have he : traceEnergy ⁻¹' Iio 0 = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have hn := Real.log_nonpos x.2.1 x.2.2
      exact (not_lt_of_ge (neg_nonneg.mpr hn)) hx
    rw [he, measure_empty]
  have laplace (t : ℝ) (ht : 0 < t) :
      (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂μ) =
        (ν t : Measure TraceEnergyCoordinate) univ := by
    have hmeas : Measurable (fun E : ℝ => ENNReal.ofReal (Real.exp (-t * E))) :=
      ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
    dsimp only [μ]
    rw [lintegral_map hmeas traceEnergy_measurable, ← redens t ht,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    apply lintegral_congr_ae
    have hoff : ∀ᵐ (x : TraceEnergyCoordinate) ∂raw, (x : ℝ) ≠ 0 := ae_iff.mpr (by simpa only [not_not] using hzero)
    filter_upwards [hoff] with x hx
    have hp : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx)
    rw [traceEnergy, traceWeight, ENNReal.ofReal_rpow_of_nonneg hp.le ht.le, Real.rpow_def_of_pos hp]
    congr 2
    ring
  refine ⟨⟨fun K hK => ?_⟩, support, laplace⟩
  obtain ⟨R, hR⟩ := hK.bddAbove
  have hlow : ENNReal.ofReal (Real.exp (-R)) * μ K ≤
      ∫⁻ E, ENNReal.ofReal (Real.exp (-1 * E)) ∂μ := by
    rw [← setLIntegral_const]
    refine (lintegral_mono_ae ((ae_restrict_mem hK.measurableSet).mono fun E hE => ?_)).trans
      (lintegral_mono_fn' Measure.restrict_le_self (fun _ => le_rfl))
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hR hE]))
  have hf := hlow.trans_lt (by rw [laplace 1 zero_lt_one]; exact measure_lt_top _ _)
  by_contra! hKinf
  rw [top_le_iff.mp hKinf, ENNReal.mul_top (ne_of_gt (by positivity))] at hf
  exact (not_lt_of_ge le_top) hf

/-- Exact spectral support and positive-time read for a finite input law.
A possible atom at the infinite-energy coordinate has zero positive-time weight. -/
theorem finite_trace_read (m : FiniteMeasure TraceEnergyCoordinate) :
    let ρ := traceEnergyMeasure m
    IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧
      ∀ t : ℝ, ∀ ht : 0 < t, (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) =
        (traceTilt m ht.le : Measure TraceEnergyCoordinate) univ := by
  let ν := fun t : ℝ => traceTilt m (le_max_left 0 t)
  have atTime (t : ℝ) (ht : 0 < t) : ν t = traceTilt m ht.le := by
    unfold ν
    simp only [max_eq_right ht.le]
  have glue (s t : ℝ) (hs : 0 < s) (le : s ≤ t) :
      traceTilt (ν s) (sub_nonneg.mpr le) = ν t := by
    rw [atTime s hs,atTime t (hs.trans_le le),← traceTilt_add]
    congr 1
    ring
  obtain ⟨hc,hn,h⟩ := trace_measure_of_consistent_tilts ν glue
  rw [atTime _ zero_lt_one,trace_deweight] at hc hn h
  exact ⟨hc,hn,fun t ht => (h t ht).trans (by rw [atTime t ht])⟩

/-- Extract the locally finite energy measure using a common limit of the
cooled measures. Its positive-time two-point function is the limit of their masses. -/
theorem trace_measure_limit_full (μ : ℕ → FiniteMeasure TraceEnergyCoordinate)
    (bound : ∀ t : ℝ, ∀ ht : 0 < t, ∃ C : ℝ≥0,
      ∀ᶠ i : ℕ in atTop, (traceTilt (μ i) ht.le).mass ≤ C) :
    ∃ (𝒰 : Ultrafilter ℕ) (_ : (𝒰 : Filter ℕ) ≤ atTop) (ρ : Measure ℝ),
      IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧
      (∀ t : ℝ, 0 < t → (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) < ∞) ∧
      (∀ t (ht : 0 < t),
        Tendsto (fun i => ((traceTilt (μ i) ht.le).mass : ℝ))
          (𝒰 : Filter ℕ) (𝓝 ((∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ).toReal))) ∧
      (∀ f : C_c(ℝ, ℝ), Tendsto (fun i => ∫ E, f E ∂traceEnergyMeasure (μ i))
        (𝒰 : Filter ℕ) (𝓝 (∫ E, f E ∂ρ))) := by
  obtain ⟨𝒰, h𝒰, ν, hν, hg⟩ := trace_tilted_limits μ bound
  obtain ⟨hρ, hs, hL⟩ := trace_measure_of_consistent_tilts ν hg
  refine ⟨𝒰, h𝒰, traceUncooledMeasure (ν 1), hρ, hs, ?_, ?_, ?_⟩
  · intro t ht
    rw [hL t ht]
    exact measure_lt_top _ _
  · intro t ht
    rw [hL t ht, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    let f : FiniteMeasure TraceEnergyCoordinate → ℝ := fun m => (m.mass : ℝ)
    have hf : Continuous f := NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
    exact (hf.tendsto (ν t)).comp (hν t ht)
  · intro f
    simpa only [trace_deweight] using traceUncooled_tendsto (hν 1 zero_lt_one) f

/-- Extract the locally finite energy measure using a common limit of the
cooled measures. Its positive-time two-point function is the limit of their masses. -/
theorem trace_measure_limit (μ : ℕ → FiniteMeasure TraceEnergyCoordinate)
    (bound : ∀ t : ℝ, ∀ ht : 0 < t, ∃ C : ℝ≥0,
      ∀ᶠ i : ℕ in atTop, (traceTilt (μ i) ht.le).mass ≤ C) :
    ∃ (𝒰 : Ultrafilter ℕ) (_ : (𝒰 : Filter ℕ) ≤ atTop) (ρ : Measure ℝ),
      IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧
      (∀ t (ht : 0 < t),
        Tendsto (fun i => ((traceTilt (μ i) ht.le).mass : ℝ))
          (𝒰 : Filter ℕ) (𝓝 ((∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ).toReal))) ∧
      (∀ f : C_c(ℝ, ℝ), Tendsto (fun i => ∫ E, f E ∂traceEnergyMeasure (μ i))
        (𝒰 : Filter ℕ) (𝓝 (∫ E, f E ∂ρ))) := by
  obtain ⟨𝒰,h𝒰,ρ,hρ,hs,_,ht,hf⟩ := trace_measure_limit_full μ bound
  exact ⟨𝒰,h𝒰,ρ,hρ,hs,ht,hf⟩

/-- A single ordinary subsequence, chosen by cooling at the countable
times 1/(j+1), gives both all positive-time masses and vague convergence. -/
theorem trace_measure_subsequence (μ : ℕ → FiniteMeasure TraceEnergyCoordinate)
    (bound : ∀ t : ℝ, ∀ ht : 0 < t, ∃ C : ℝ≥0,
      ∀ᶠ i : ℕ in atTop, (traceTilt (μ i) ht.le).mass ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ : Measure ℝ,
      IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧
      (∀ t : ℝ, 0 < t → (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) < ∞) ∧
      (∀ t (ht : 0 < t),
        Tendsto (fun i => ((traceTilt (μ (φ i)) ht.le).mass : ℝ))
          atTop (𝓝 ((∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ).toReal))) ∧
      (∀ f : C_c(ℝ, ℝ), Tendsto (fun i => ∫ E, f E ∂traceEnergyMeasure (μ (φ i)))
        atTop (𝓝 (∫ E, f E ∂ρ))) := by
  obtain ⟨U,hU,ν,hν,hg⟩ := trace_tilted_limits μ bound
  let s (j : ℕ) := 1 / ((j:ℝ)+1)
  have hs (j) : 0 < s j := by unfold s; positivity
  let seq (i j : ℕ) := traceTilt (μ i) (hs j).le
  classical
  let encode (j : ℕ) (m : FiniteMeasure TraceEnergyCoordinate) :=
    (m.mass, if ν (s j) = 0 then (ν (s j)).normalize else m.normalize)
  let obs (i j : ℕ) := encode j (seq i j)
  let target (j : ℕ) := encode j (ν (s j))
  have conv : Tendsto obs (U : Filter ℕ) (𝓝 target) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have c : Tendsto (fun i => seq i j) (U : Filter ℕ) (𝓝 (ν (s j))) := hν _ (hs j)
    unfold obs target encode
    split_ifs with hz
    · exact c.mass.prodMk_nhds tendsto_const_nhds
    · exact c.mass.prodMk_nhds (FiniteMeasure.tendsto_normalize_of_tendsto c hz)
  have hne : NeBot (𝓝 target ⊓ Filter.map obs atTop) :=
    Filter.neBot_of_le (le_inf conv (Filter.map_mono hU))
  obtain ⟨φ,hφ,hlim⟩ := Filter.subseq_tendsto_of_neBot hne
  have along (j) : Tendsto (fun i => seq (φ i) j) atTop (𝓝 (ν (s j))) := by
    have a := tendsto_pi_nhds.mp hlim j
    have mass : Tendsto (fun i => (seq (φ i) j).mass) atTop (𝓝 (ν (s j)).mass) := (Prod.tendsto_iff _ _).mp a |>.1
    by_cases hz : ν (s j) = 0
    · rw [hz] at mass ⊢
      exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass mass
    apply (FiniteMeasure.tendsto_normalize_iff_tendsto hz).mp
    refine ⟨?_,mass⟩
    simpa only [Function.comp_apply,obs,target,encode,if_neg hz] using ((Prod.tendsto_iff _ _).mp a).2
  have all (t : ℝ) (ht : 0 < t) :
      Tendsto (fun i => traceTilt (μ (φ i)) ht.le) atTop (𝓝 (ν t)) := by
    obtain ⟨j,hj⟩ := exists_nat_gt (1/t)
    have le : s j ≤ t := (div_le_iff₀ (by positivity)).mpr (by
      nlinarith [(div_lt_iff₀ ht).mp hj])
    have sub := sub_nonneg.mpr le
    have a : Tendsto (fun i => traceTilt (μ (φ i)) (hs j).le) atTop (𝓝 (ν (s j))) :=
      along j
    have e (i) : traceTilt (traceTilt (μ (φ i)) (hs j).le) sub = traceTilt (μ (φ i)) ht.le := by
      rw [← traceTilt_add]
      congr 1
      ring
    simpa only [e,hg _ _ (hs j) le] using traceTilt_tendsto a sub
  obtain ⟨hρ,hsupp,hL⟩ := trace_measure_of_consistent_tilts ν hg
  refine ⟨φ,hφ,traceUncooledMeasure (ν 1),hρ,hsupp,?_,?_,?_⟩
  · intro t ht
    rw [hL t ht]
    exact measure_lt_top _ _
  · intro t ht
    rw [hL t ht,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
    exact ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp (all t ht)
  · intro f
    simpa only [trace_deweight] using traceUncooled_tendsto (all 1 zero_lt_one) f

/-- The earlier positive-time cutoff pays the entire high-energy tail at
a later time. This estimate does not require finite total spectral mass. -/
theorem trace_laplace_tail_le (ρ : Measure ℝ) {s t : ℝ} (hst : s ≤ t) (R : ℝ) :
    (∫⁻ E in Ioi R, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) ≤
      ENNReal.ofReal (Real.exp (-(t - s) * R)) *
        ∫⁻ E, ENNReal.ofReal (Real.exp (-s * E)) ∂ρ := by
  let k := ENNReal.ofReal (Real.exp (-(t - s) * R))
  have hm : Measurable (fun E : ℝ => ENNReal.ofReal (Real.exp (-s * E))) :=
    ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
  calc
    _ ≤ ∫⁻ E in Ioi R, k * ENNReal.ofReal (Real.exp (-s * E)) ∂ρ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
      rw [show -t * E = -(t - s) * E + -s * E by ring, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
      have hk : ENNReal.ofReal (Real.exp (-(t - s) * E)) ≤ k :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hE.le (neg_nonpos.mpr (sub_nonneg.mpr hst))))
      exact mul_le_mul' hk le_rfl
    _ = k * ∫⁻ E in Ioi R, ENNReal.ofReal (Real.exp (-s * E)) ∂ρ :=
      lintegral_const_mul _ hm
    _ ≤ _ := by
      dsimp only [k]
      gcongr
      exact Measure.restrict_le_self

/-- A finite energy measure can only give the zero trace coefficient.
In particular the spectral measure of one fixed Hilbert vector is insufficient. -/
theorem finite_trace_laplace_zoom_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : ρ (Iio 0) = 0) :
    Tendsto (fun r : ℝ => zoomWeight r *
      (∫⁻ E, ENNReal.ofReal (Real.exp (-r * E)) ∂ρ).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hz : Tendsto zoomWeight (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero
      (show (0 : ℝ) < 4 by norm_num)).pow 2
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h
    refine h.congr fun r => ?_
    rw [zoomWeight, Real.log_inv, Real.rpow_ofNat]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hz.mul_const (ρ univ).toReal) ?_ ?_
  · exact Eventually.of_forall fun r => mul_nonneg
      (mul_nonneg (by positivity : 0 ≤ r ^ 8) (sq_nonneg _)) ENNReal.toReal_nonneg
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hpos : 0 < r := hr
    have ha : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
      apply ae_iff.mpr
      rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
      exact hρ
    have hL : (∫⁻ E, ENNReal.ofReal (Real.exp (-r * E)) ∂ρ) ≤ ρ univ := by
      rw [← lintegral_one]
      apply lintegral_mono_ae
      filter_upwards [ha] with E hE
      have h : Real.exp (-r * E) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) hE)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) hL)
      (mul_nonneg (by positivity : 0 ≤ r ^ 8) (sq_nonneg _))

/-- A transfer spectral value \(u\) at mesh \(a\) has compact energy
coordinate \(|u|^{1/a}\). The use of absolute value corresponds to even time. -/
def traceTransferCoordinate (a : ℝ) (ha : 0 < a) (u : Sym1) : TraceEnergyCoordinate :=
  ⟨|(u : ℝ)| ^ a⁻¹, Real.rpow_nonneg (abs_nonneg _) _,
    Real.rpow_le_one (abs_nonneg _) (abs_le.mpr u.2) (inv_nonneg.mpr ha.le)⟩

private theorem traceTransferCoordinate_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (traceTransferCoordinate a ha) :=
  ((Real.continuous_rpow_const (inv_nonneg.mpr ha.le)).comp
    continuous_subtype_val.abs).subtype_mk _

section Transfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Transfer measure of the renormalized insertion. The underlying vector
and its normalization can both vary with the regulator. -/
def renormalizedTraceMeasure (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (hT1 : ‖T‖ ≤ 1) {a : ℝ} (ha : 0 < a) (Z : ℝ) (G : H) :
    FiniteMeasure TraceEnergyCoordinate := by
  let m := specMeasure T hT hT1 ((Z : ℂ) • G)
  haveI : IsFiniteMeasure m := by unfold m specMeasure; infer_instance
  exact ⟨m.map (traceTransferCoordinate a ha), Measure.isFiniteMeasure_map _ _⟩

/-- At a native even separation the cooled mass is the actual transfer
matrix element, with exactly the squared normalization of the two insertions. -/
theorem renormalizedTraceMeasure_even_mass (T : H →L[ℂ] H)
    (hT : IsSelfAdjoint T) (hT1 : ‖T‖ ≤ 1) {a : ℝ} (ha : 0 < a) (Z : ℝ) (G : H)
    (n : ℕ) :
    ((traceTilt (renormalizedTraceMeasure T hT hT1 ha Z G)
        (show 0 ≤ 2 * n * a from by positivity)).mass : ℝ) =
      Z ^ 2 * RCLike.re ⟪G, (T ^ (2 * n)) G⟫_ℂ := by
  rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
  change (Measure.withDensity
    ((specMeasure T hT hT1 ((Z : ℂ) • G)).map (traceTransferCoordinate a ha))
    (traceWeight (2 * n * a)) univ).toReal = _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [lintegral_map (traceWeight_measurable _) (traceTransferCoordinate_continuous ha).measurable]
  have e (x : Sym1) : traceWeight (2 * n * a) (traceTransferCoordinate a ha x) =
      ENNReal.ofReal ((x : ℝ) ^ (2 * n)) := by
    have ht : 0 ≤ (2 * (n : ℝ) * a) := by positivity
    have hx : 0 ≤ (traceTransferCoordinate a ha x : ℝ) := (traceTransferCoordinate a ha x).2.1
    rw [traceWeight, ENNReal.ofReal_rpow_of_nonneg hx ht]
    change ENNReal.ofReal ((|(x : ℝ)| ^ a⁻¹) ^ (2 * n * a)) = _
    rw [← Real.rpow_mul (abs_nonneg _),
      show a⁻¹ * (2 * (n : ℝ) * a) = ((2 * n : ℕ) : ℝ) by push_cast; field_simp,
      Real.rpow_natCast, Even.pow_abs ⟨n, by omega⟩]
  simp_rw [e]
  let : IsFiniteMeasure (specMeasure T hT hT1 ((Z : ℂ) • G)) := by
    unfold specMeasure
    infer_instance
  have hcont : Continuous (fun x : Sym1 => (x : ℝ) ^ (2 * n)) := continuous_subtype_val.pow _
  have hint := hcont.integrable_of_hasCompactSupport
    (μ := specMeasure T hT hT1 ((Z : ℂ) • G)) (HasCompactSupport.of_compactSpace _)
  have hpos (x : Sym1) : 0 ≤ (x : ℝ) ^ (2 * n) := by rw [pow_mul]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hpos),
    ENNReal.toReal_ofReal (integral_nonneg hpos),
    specMeasure_moments]
  rw [ContinuousLinearMap.map_smul, inner_smul_right, inner_smul_left]
  simp only [Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  change (Complex.ofReal (Z * Z) * _).re = Z ^ 2 * (_ : ℂ).re
  rw [Complex.re_ofReal_mul, pow_two]

section Family

variable {H' : ℕ → Type*} [∀ i, NormedAddCommGroup (H' i)]
  [∀ i, InnerProductSpace ℂ (H' i)] [∀ i, CompleteSpace (H' i)]

/-- A spectral measure for the varying insertions. A bound at a native time
at or below each positive time controls that entire positive-time cutoff. -/
theorem renormalized_trace_measure_limit (a Z : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (T : ∀ i, H' i →L[ℂ] H' i) (hT : ∀ i, IsSelfAdjoint (T i))
    (hT1 : ∀ i, ‖T i‖ ≤ 1) (G : ∀ i, H' i)
    (bound : ∀ t : ℝ, 0 < t → ∃ (j : ℕ → ℕ) (C : ℝ≥0), ∀ᶠ i : ℕ in atTop,
      2 * (j i : ℝ) * a i ≤ t ∧
      Z i ^ 2 * RCLike.re ⟪G i, (T i ^ (2 * j i)) (G i)⟫_ℂ ≤ (C : ℝ)) :
    ∃ (𝒰 : Ultrafilter ℕ) (_ : (𝒰 : Filter ℕ) ≤ atTop) (ρ : Measure ℝ),
      IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧
      (∀ t (ht : 0 < t),
        Tendsto (fun i =>
          ((traceTilt (renormalizedTraceMeasure (T i) (hT i) (hT1 i) (ha i) (Z i) (G i))
            ht.le).mass : ℝ))
          (𝒰 : Filter ℕ) (𝓝 ((∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ).toReal))) ∧
      (∀ f : C_c(ℝ, ℝ), Tendsto (fun i =>
        ∫ E, f E ∂traceEnergyMeasure (renormalizedTraceMeasure (T i) (hT i) (hT1 i)
          (ha i) (Z i) (G i)))
        (𝒰 : Filter ℕ) (𝓝 (∫ E, f E ∂ρ))) := by
  apply trace_measure_limit
  intro t ht
  obtain ⟨j, C, hC⟩ := bound t ht
  refine ⟨C, hC.mono fun i hi => ?_⟩
  let M := renormalizedTraceMeasure (T i) (hT i) (hT1 i) (ha i) (Z i) (G i)
  have ht' : 0 ≤ 2 * (j i : ℝ) * a i :=
    mul_nonneg (by positivity) (ha i).le
  have hsmall : (traceTilt M ht').mass ≤ C := by
    exact_mod_cast (renormalizedTraceMeasure_even_mass
      (T i) (hT i) (hT1 i) (ha i) (Z i) (G i) (j i)).trans_le hi.2
  refine le_trans ?_ hsmall
  change (traceTilt M ht.le).mass ≤ (traceTilt M ht').mass
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
  change (M : Measure TraceEnergyCoordinate).withDensity (traceWeight t) univ ≤
    (M : Measure TraceEnergyCoordinate).withDensity (traceWeight (2 * (j i : ℝ) * a i)) univ
  rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ]
  apply lintegral_mono
  intro x
  exact ENNReal.rpow_le_rpow_of_exponent_ge (by
    have hb := ENNReal.ofReal_le_ofReal x.2.2
    simpa only [ENNReal.ofReal_one] using hb) hi.1

end Family

end Transfer

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.trace_measure_limit
#print axioms Foundations.Substitutions.WilsonTick.renormalizedTraceMeasure_even_mass
#print axioms Foundations.Substitutions.WilsonTick.renormalized_trace_measure_limit
#print axioms Foundations.Substitutions.WilsonTick.finite_trace_laplace_zoom_zero
#print axioms Foundations.Substitutions.WilsonTick.trace_laplace_tail_le
