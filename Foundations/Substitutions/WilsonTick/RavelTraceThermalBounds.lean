import Foundations.Substitutions.WilsonTick.RavelReflectionTiling
import Foundations.Substitutions.WilsonTick.RavelTraceCompactness

/-!
# Connected trace bounds at the action scale

Dissemination controls the second moments of the native insertion.
Centering uses the actual finite-volume Wilson expectation.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter Topology
open scoped NNReal ENNReal

noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

/-- Whole-site energy on the two slices used by the native trace insertion. -/
private def twoSliceEnergy (x : Site l) (U : Configuration g l) : ℝ :=
  ∑ d : Directions, (plaqEnergy x d U + plaqEnergy (x - eT l) d U)

private theorem symE_le_twoSliceEnergy (x : Site l) (U : Configuration g l) :
    0 ≤ symE x U ∧ symE x U ≤ twoSliceEnergy x U := by
  have sp (y : Site l) : 0 ≤ spatialE y U := by
    unfold spatialE
    exact Finset.sum_nonneg fun d _ => by split_ifs <;> simp [plaqEnergy_nonneg]
  have te (y : Site l) : 0 ≤ temporalE y U := by
    unfold temporalE
    exact Finset.sum_nonneg fun d _ => by split_ifs <;> simp [plaqEnergy_nonneg]
  have split (x : Site l) : spatialE x U + temporalE x U = ∑ d, plaqEnergy x d U := by
    unfold spatialE temporalE
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  have tb : temporalE (x - eT l) U ≤ ∑ d, plaqEnergy (x - eT l) d U := by
    rw [← split]
    exact le_add_of_nonneg_left (sp _)
  rw [twoSliceEnergy, Finset.sum_add_distrib, ← split x]
  unfold symE
  constructor <;> linarith [sp x, te x, te (x - eT l)]


/-- All powers of the full insertion, before centering. The maximum in the
proof is over precisely the two plaquette rows at the chosen site. -/
theorem wilson_slice_moments (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ D > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2 * h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) → ∀ (x : Site l) (k : ℕ),
        ∫ U, ((β / 2) * symE x U) ^ k ∂wilsonLaw g l β haar ≤
          12 ^ k * (12 * ((k.factorial : ℝ) * Real.exp D)) := by
  obtain ⟨D, hD, bound⟩ := wilson_plaquette_inverse_coupling_moments g haar
  refine ⟨D, hD, fun l h hl hh β hβ hβl x k => ?_⟩
  let μ := wilsonLaw g l β haar
  let q (i : Bool × Directions) (U : Configuration g l) :=
    β / 2 * plaqEnergy (if i.1 then x else x - eT l) i.2 U
  have card : Fintype.card (Bool × Directions) = 12 := by decide
  have hi (i : Bool × Directions) : Integrable (fun U => q i U ^ k) μ :=
    (((plaqEnergy_continuous _ _).const_mul (β / 2)).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => (β / 2 * symE x U) ^ k) μ :=
    (((symE_continuous x).const_mul (β / 2)).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq (U : Configuration g l) : ∑ i, q i U = β / 2 * twoSliceEnergy x U := by
    simp [q, twoSliceEnergy, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  calc
    _ ≤ ∫ U, (12 : ℝ) ^ k * ∑ i, q i U ^ k ∂μ := by
      apply integral_mono hj ((integrable_finsetSum _ fun i _ => hi i).const_mul _)
      intro U
      have ne : (Finset.univ : Finset (Bool × Directions)).Nonempty :=
        ⟨(true, ⟨(0,1), by decide⟩), Finset.mem_univ _⟩
      obtain ⟨j, hj', hm⟩ := Finset.exists_max_image _ (fun i => q i U) ne
      have qpos (i) : 0 ≤ q i U := mul_nonneg (by linarith) (plaqEnergy_nonneg _ _ _)
      have hmax : β / 2 * symE x U ≤ 12 * q j U := by
        calc
          _ ≤ β / 2 * twoSliceEnergy x U :=
            mul_le_mul_of_nonneg_left (symE_le_twoSliceEnergy x U).2 (by linarith)
          _ = ∑ i, q i U := (eq U).symm
          _ ≤ ∑ _ : Bool × Directions, q j U := Finset.sum_le_sum hm
          _ = _ := by simp [card]
      have hp := pow_le_pow_left₀ (mul_nonneg (by linarith) (symE_le_twoSliceEnergy x U).1) hmax k
      rw [mul_pow (12 : ℝ)] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i => q i U ^ k) (fun i _ => pow_nonneg (qpos i) _) hj')
        (by positivity : 0 ≤ (12 : ℝ) ^ k))
    _ = 12 ^ k * ∑ i, ∫ U, q i U ^ k ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
    _ ≤ 12 ^ k * ∑ _ : Bool × Directions, (k.factorial : ℝ) * Real.exp D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        bound l h hl hh β hβ hβl _ i.2 k) (by positivity)
    _ = _ := by simp [card]

/-- Native connected two-point functions obey the inverse-square thermal
bound at every lattice separation. The two-slice supports are kept intact. -/
theorem wilson_trace_action_covariance_bound (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2 * h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) → ∀ x y : Site l,
        (β / 2) ^ 2 * sliceTwo (wilsonLaw g l β haar) x y ≤ K := by
  obtain ⟨D, _, hD⟩ := wilson_plaquette_inverse_coupling_moments g haar
  let K := 288 * Real.exp D
  refine ⟨K, by dsimp [K]; positivity, fun l h hl hh β hβ hβl x y => ?_⟩
  let μ := wilsonLaw g l β haar
  let F (z : Site l) (U : Configuration g l) := (β / 2) * symE z U
  let m := (β / 2) * sliceMean μ
  have fcont (z : Site l) : Continuous (F z) := (symE_continuous z).const_mul _
  have mint (z : Site l) : ∫ U, F z U ∂μ = m := by
    unfold F m
    rw [integral_const_mul, sliceMean_eq haar z]
  have fint (z : Site l) : Integrable (F z) μ :=
    (fcont z).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fsq (z : Site l) : Integrable (fun U => (F z U) ^ 2) μ :=
    ((fcont z).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mom (z : Site l) : ∫ U, (F z U) ^ 2 ∂μ ≤ K := by
    let q (i : Bool × Directions) (U : Configuration g l) :=
      (β / 2) * plaqEnergy (if i.1 then z else z - eT l) i.2 U
    have hq (i : Bool × Directions) : Continuous (q i) :=
      (plaqEnergy_continuous _ _).const_mul _
    have hq0 (i : Bool × Directions) (U : Configuration g l) : 0 ≤ q i U :=
      mul_nonneg (by linarith) (plaqEnergy_nonneg _ _ _)
    have hFsum (U : Configuration g l) : F z U ≤ ∑ i : Bool × Directions, q i U := by
      have hs := symE_le_twoSliceEnergy z U
      have eq : (∑ i : Bool × Directions, q i U) = (β / 2) * twoSliceEnergy z U := by
        simp [q, twoSliceEnergy, Fintype.sum_prod_type, Finset.mul_sum,
          Finset.sum_add_distrib, mul_add]
      rw [eq]
      exact mul_le_mul_of_nonneg_left hs.2 (by linarith)
    have hsq (U : Configuration g l) :
        (F z U) ^ 2 ≤ 12 * ∑ i : Bool × Directions, (q i U) ^ 2 := by
      have hc : Fintype.card (Bool × Directions) = 12 := by decide
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Bool × Directions => q i U)
      rw [Finset.card_univ, hc] at h
      exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (symE_le_twoSliceEnergy z U).1)
        (hFsum U) 2).trans h
    have hsum : ∀ i : Bool × Directions, Integrable (fun U => (q i U) ^ 2) μ :=
      fun i => ((hq i).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint :
        Integrable (fun U => 12 * ∑ i : Bool × Directions, (q i U) ^ 2) μ :=
      (integrable_finsetSum _ (fun i _ => hsum i)).const_mul _
    calc
      _ ≤ ∫ U, 12 * ∑ i : Bool × Directions, (q i U) ^ 2 ∂μ :=
        integral_mono (fsq z) hint hsq
      _ = 12 * ∑ i : Bool × Directions, ∫ U, (q i U) ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hsum i]
      _ ≤ 12 * ∑ _i : Bool × Directions, (2 : ℝ) * Real.exp D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        exact hD l h hl hh β hβ hβl _ i.2 2
      _ = K := by
        simp [K, Finset.sum_const, nsmul_eq_mul, show Fintype.card (Bool × Directions) = 12 by decide]
        ring
  have centred (z : Site l) : Integrable (fun U => (F z U - m) ^ 2) μ :=
    ((fcont z).sub continuous_const |>.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have var (z : Site l) : ∫ U, (F z U - m) ^ 2 ∂μ ≤ K := by
    have e (U : Configuration g l) : (F z U - m) ^ 2 = ((F z U) ^ 2 - (2 * m) * F z U) + m ^ 2 := by ring
    simp_rw [e]
    have hfm := (fint z).const_mul (2 * m)
    have hh := integral_add ((fsq z).sub hfm) (g := fun _ => m ^ 2) (integrable_const _)
    simp only [Pi.sub_apply] at hh
    rw [hh, integral_sub (fsq z) hfm, integral_const_mul, mint, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    linarith [mom z, sq_nonneg m]
  change (β / 2) ^ 2 * (∫ U, (symE x U - sliceMean μ) * (symE y U - sliceMean μ) ∂μ) ≤ K
  rw [← integral_const_mul]
  have e (U : Configuration g l) :
      (β / 2) ^ 2 * ((symE x U - sliceMean μ) * (symE y U - sliceMean μ)) =
        (F x U - m) * (F y U - m) := by dsimp [F, m]; ring
  simp_rw [e]
  have hc : Continuous (fun U => (F x U - m) * (F y U - m)) :=
    ((fcont x).sub continuous_const).mul ((fcont y).sub continuous_const)
  have hint : Integrable (fun U => (F x U - m) * (F y U - m)) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : Integrable (fun U => ((F x U - m) ^ 2 + (F y U - m) ^ 2) / 2) μ :=
    ((centred x).add (centred y)).div_const _
  calc
    _ ≤ ∫ U, ((F x U - m) ^ 2 + (F y U - m) ^ 2) / 2 ∂μ :=
      integral_mono hint hsum fun U => by nlinarith [sq_nonneg ((F x U - m) - (F y U - m))]
    _ = ((∫ U, (F x U - m) ^ 2 ∂μ) + (∫ U, (F y U - m) ^ 2 ∂μ)) / 2 := by
      rw [integral_div, integral_add (centred x) (centred y)]
    _ ≤ K := by linarith [var x, var y]

/-- The native trace satisfies the positive-time cutoff condition at the
action scale `β/2`. -/
theorem ravel_trace_uniform_action_cutoff {g : GaugeGroup} {slope : ℝ} (hs : 0 < slope) :
    ∃ K : ℝ≥0,
      RavelTraceCutoffBound g slope (fun N => slope * Real.log ((N : ℝ) + 2) / 2) (fun _ => K) := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  obtain ⟨K, hK, bound⟩ := wilson_trace_action_covariance_bound g C.haar
  refine ⟨K.toNNReal, fun s hs0 => ?_⟩
  have hmesh : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hcoupling : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hmesh).const_mul_atTop hs
  have hsmall : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hratio : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero, Function.comp_apply] using (hsmall.comp hmesh).const_mul slope
  filter_upwards [hcoupling.eventually_ge_atTop 2, hratio.eventually (gt_mem_nhds zero_lt_one)] with
    N hN hr p hp
  have hβ : slope * Real.log ((N : ℝ) + 2) ≤ (N : ℝ) + 2 :=
    (div_le_one (by positivity)).1 hr.le
  let l := ravelLattice g slope N p
  have hlen : (N : ℝ) + 2 ≤ (l.val : ℝ) := by
    change (N : ℝ) + 2 ≤ ((C.period p * C.denominator N).val : ℝ)
    have hcp : 1 ≤ (C.period p).val := (C.period p).pos
    have hdn : (C.denominator N).val = N + 2 := rfl
    rw [PNat.mul_coe, hdn]
    exact_mod_cast le_mul_of_one_le_left (Nat.zero_le (N + 2)) hcp
  have h := bound l ((p + 1) * (N + 2)) (ravel_lattice_even slope N p) (ravel_h_ge N p)
    (slope * Real.log ((N : ℝ) + 2)) hN (hβ.trans hlen) 0 (tsite l (2 * oddScale s N + 1))
  rw [Real.coe_toNNReal _ hK.le]
  exact h

theorem ravel_trace_action_cutoff {g : GaugeGroup} {slope : ℝ} (hs : 0 < slope) :
    ∃ B : ℝ → ℝ≥0,
      RavelTraceCutoffBound g slope (fun N => slope * Real.log ((N : ℝ) + 2) / 2) B := by
  obtain ⟨K, hK⟩ := ravel_trace_uniform_action_cutoff (g := g) hs
  exact ⟨fun _ => K, hK⟩

/-- A uniform positive-time Laplace bound controls the total energy mass. -/
private theorem trace_mass_of_uniform_laplace (ρ : Measure ℝ) (K : ℝ≥0)
    (bound : ∀ t : ℝ, 0 < t →
      (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) ≤ (K : ℝ≥0∞)) :
    ρ Set.univ ≤ (K : ℝ≥0∞) := by
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let f (n : ℕ) (E : ℝ) := ENNReal.ofReal (Real.exp (-r n * E))
  have hr : Tendsto r atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have step (E : ℝ) : Tendsto (fun n => f n E) atTop (𝓝 1) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hr.neg.mul_const E).rexp
    simpa [f, Function.comp_def] using h
  calc
    ρ Set.univ = ∫⁻ E, liminf (fun n => f n E) atTop ∂ρ := by
      simp_rw [(step _).liminf_eq]
      simp
    _ ≤ liminf (fun n => ∫⁻ E, f n E ∂ρ) atTop :=
      lintegral_liminf_le fun n => by unfold f; fun_prop
    _ ≤ K := liminf_le_of_frequently_le' (Frequently.of_forall fun n =>
      bound (r n) (by unfold r; positivity))

/-- Action-scale native trace measures along one common mesh refinement,
with a finite mass bound uniform in the requested volume order. -/
theorem ravel_action_trace_laplace {g : GaugeGroup} {slope : ℝ} (hs : 0 < slope) :
    ∃ (K : ℝ≥0) (φ : ℕ → ℕ), StrictMono φ ∧ ∃ Gp : ℕ → ℝ → ℝ,
      TraceMeshLimitsAlong g slope (fun N => slope * Real.log ((N : ℝ) + 2) / 2) φ Gp ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ G : ℝ → ℝ,
        (∀ t : ℝ, 0 < t → Tendsto (fun n => Gp (p (q n)) t) atTop (𝓝 (G t))) ∧
        ∃ ρ : Measure ℝ, ρ Set.univ ≤ (K : ℝ≥0∞) ∧ ρ (Set.Iio 0) = 0 ∧
          ∀ t, 0 < t → (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) = ENNReal.ofReal (G t) := by
  let Z (N : ℕ) := slope * Real.log ((N : ℝ) + 2) / 2
  obtain ⟨K, hK⟩ := ravel_trace_uniform_action_cutoff (g := g) hs
  obtain ⟨φ, hφ, Gp, hm, hv⟩ := ravel_trace_laplace_of_cutoff_bound hs.le hK
  refine ⟨K, φ, hφ, Gp, hm, fun p hp => ?_⟩
  obtain ⟨q, hq, G, hG, ρ, _, hsupp, hρ⟩ := hv p hp
  refine ⟨q, hq, G, hG, ρ, ?_, hsupp, hρ⟩
  apply trace_mass_of_uniform_laplace
  intro t ht
  rw [hρ t ht, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have eventually_large : ∀ᶠ n : ℕ in atTop, t < ((p (q n) : ℕ) : ℝ) + 1 := by
    have h : Tendsto (fun n : ℕ => (p (q n) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hp.comp hq).tendsto_atTop
    exact (h.eventually_gt_atTop t).mono fun n hn => by linarith
  apply le_of_tendsto (hG t ht)
  filter_upwards [eventually_large] with i hi
  have hlimit : Tendsto (fun n => ravelTraceSample g slope Z (φ n) (p (q i)) t) atTop
      (𝓝 (Gp (p (q i)) t)) :=
    hm (p (q i)) t ht hi (fun n => oddScale t (φ n)) ((oddScale_tendsto ht.le).comp hφ.tendsto_atTop)
  exact le_of_tendsto hlimit ((hφ.tendsto_atTop.eventually (hK t ht)).mono
    fun n hn => hn (p (q i)) hi)


/-- Separate the exact coefficient of each insertion from its fluctuation.
A plaquette combination carries its coefficient norm, a trace insertion
carries its normalization relative to the action. -/
def traceTokenScale (g : GaugeGroup) (β z : ℝ) : RavelTraceToken → ℝ
  | .plaquette c => ∑ d, ‖c d‖ * ((g.n : ℝ) + 1)
  | .trace c => ‖c‖ * (|z| / (β / 2))
  | .zeroInDegree _ => 0

private theorem prod_by_largest {k : ℕ} (a b : Fin k → ℝ) (M : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hM : 1 ≤ M) :
    ∏ i, (a i * max M (b i)) ≤ (∏ i, a i) * (M ^ k + ∑ i, b i ^ k) := by
  rw [Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => ha i)
  by_cases h : ∀ i, b i ≤ M
  · simp_rw [max_eq_left (h _)]
    simpa using (Finset.sum_nonneg (s := Finset.univ) (f := fun i => b i ^ k)
      fun i _ => pow_nonneg (hb i) k)
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image Finset.univ b ⟨i, Finset.mem_univ i⟩
  calc
    _ ≤ ∏ _ : Fin k, b j := Finset.prod_le_prod
      (fun t _ => (hb t).trans (le_max_right _ _))
      (fun t ht => max_le (hi.le.trans (hm i (Finset.mem_univ _))) (hm t ht))
    _ = b j ^ k := by simp
    _ ≤ _ := le_add_of_nonneg_of_le (pow_nonneg (by linarith) _)
      (Finset.single_le_sum (f := fun i => b i ^ k) (fun t _ => pow_nonneg (hb t) _) hj)

/-- One volume-independent bound at every order and all placements, including
coincident placements. All powers of the chosen trace normalization remain
visible in the product of the insertion scales. -/
theorem ravel_mixed_trace_moments (g : GaugeGroup) (slope : ℝ) :
    ∃ K : ℕ → ℝ, ∀ (Z : ℕ → ℝ) (N p : ℕ),
      let β := (ravelWilsonFamily g slope).beta N p
      2 ≤ β → β ≤ ((ravelLattice g slope N p).val : ℝ) →
      ∀ (k : ℕ) (v : Fin k → RavelTraceToken) (x : Fin k → Site (ravelLattice g slope N p)),
        ‖(ravelTraceWilsonFamily g slope Z).finiteMoment N p v x‖ ≤
          (∏ i, traceTokenScale g β (Z N) (v i)) * K k := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  obtain ⟨D,hD,bound⟩ := wilson_slice_moments g C.haar
  let B (k : ℕ) : ℝ := 12 ^ k * (12 * ((k.factorial : ℝ) * Real.exp D))
  let M := max 1 (B 1)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨fun k => M ^ k + k * B k, fun Z N p => ?_⟩
  intro β hβ hL k v x
  let L := ravelLattice g slope N p
  let μ := wilsonLaw g L β C.haar
  let F (y : Site L) (U : Configuration g L) := β / 2 * symE y U
  let m := β / 2 * sliceMean μ
  let a (i : Fin k) := traceTokenScale g β (Z N) (v i)
  have hb := bound L ((p+1)*(N+2)) (ravel_lattice_even slope N p) (ravel_h_ge N p) β hβ hL
  have hpos : 0 < β / 2 := by linarith
  have pos (y : Site L) (U : Configuration g L) : 0 ≤ F y U :=
    mul_nonneg hpos.le (symE_le_twoSliceEnergy y U).1
  have mean : (∫ U, F 0 U ∂μ) = m := by unfold F; rw [integral_const_mul]; rfl
  have hm0 : 0 ≤ m := by rw [← mean]; exact integral_nonneg (pos 0)
  have hm : m ≤ M := by
    have h : (∫ U, F 0 U ^ 1 ∂μ) ≤ B 1 := hb 0 1
    simp only [pow_one, mean] at h
    exact h.trans (le_max_right _ _)
  have ha (i : Fin k) : 0 ≤ a i := by
    unfold a
    cases v i <;> simp only [traceTokenScale] <;> positivity
  let I (i : Fin k) (U : Configuration g L) :=
    (ravelTraceWilsonFamily g slope Z).insertion N p (v i) (x i) U
  have hi (i : Fin k) (U : Configuration g L) :
      ‖I i U‖ ≤ a i * max M (F (x i) U) := by
    have hmax : 1 ≤ max M (F (x i) U) := hM.trans (le_max_left _ _)
    unfold I a
    cases v i with
    | zeroInDegree => change ‖(0 : ℂ)‖ ≤ 0 * _; simp
    | plaquette c =>
      change ‖∑ d, c d * plaqTrace d (x i) U‖ ≤
        (∑ d, ‖c d‖ * ((g.n : ℝ) + 1)) * _
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hmax)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (plaqTrace_norm_le d (x i) U) (norm_nonneg _)
    | trace c =>
      change ‖c * Complex.ofReal (Z N * (symE (x i) U - sliceMean μ))‖ ≤
        ‖c‖ * (|Z N| / (β / 2)) * _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hdiff : |F (x i) U - m| ≤ max M (F (x i) U) := by
        rw [abs_le]
        constructor <;> linarith [le_max_left M (F (x i) U), le_max_right M (F (x i) U), pos (x i) U]
      rw [show F (x i) U - m = β / 2 * (symE (x i) U - sliceMean μ) by
        unfold F m; ring, abs_mul, abs_of_pos hpos] at hdiff
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      exact (show _ = |Z N| * (β / 2 * |symE (x i) U - sliceMean μ|) by ring).trans_le
        (mul_le_mul_of_nonneg_left hdiff (abs_nonneg (Z N)))
  have fi (i : Fin k) : Integrable (fun U => F (x i) U ^ k) μ :=
    (((symE_continuous _).const_mul _).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ii : Integrable (fun U => ‖∏ i, I i U‖) μ := by
    have hc (i : Fin k) : Continuous (I i) := by
      unfold I
      cases v i with
      | zeroInDegree => exact continuous_const
      | plaquette c => exact continuous_finsetSum Finset.univ fun d _ =>
          (plaqTrace_continuous (g := g) d (x i)).const_mul (c d)
      | trace c => exact (Complex.continuous_ofReal.comp
          (((symE_continuous _).sub continuous_const).const_mul _)).const_mul c
    exact (continuous_finsetProd _ fun i _ => hc i).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have si := integrable_finsetSum Finset.univ (fun i _ => fi i)
  change ‖∫ U, ∏ i, I i U ∂μ‖ ≤ (∏ i, a i) * _
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ U, (∏ i, a i) * (M ^ k + ∑ i, F (x i) U ^ k) ∂μ := by
      apply integral_mono ii (((integrable_const _).add si).const_mul _)
      intro U
      simp only [Pi.add_apply, norm_prod]
      exact (Finset.prod_le_prod (fun i _ => norm_nonneg (I i U)) (fun i _ => hi i U)).trans
        (prod_by_largest a (fun i => F (x i) U) M ha (fun i => pos _ _) hM)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (integrable_const _) si, integral_const,
        integral_finsetSum _ fun i _ => fi i]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => ha i)
      apply add_le_add_right
      calc
        _ ≤ ∑ _i : Fin k, B k := Finset.sum_le_sum fun i _ => hb (x i) k
        _ = _ := by simp

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_action_cutoff
#print axioms Foundations.Substitutions.WilsonTick.ravel_action_trace_laplace

#print axioms Foundations.Substitutions.WilsonTick.ravel_mixed_trace_moments
