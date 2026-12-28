import research.CausalCylinderPhysicalTube

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source.PhysicalTube
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime Connected Hierarchy
open Foundations.Substitutions.YangMills.Spectral (wave wave_unit)
open scoped Classical InnerProductSpace ENNReal
noncomputable section

def tests (f : Fin 2 → TestFunction) (p : Spacetime) : ℂ :=
  star (transform (conjugateTest (f 0)) p) * transform (f 1) p

def dampedTests (f : Fin 2 → TestFunction) (h : Fin 2 → ℝ) (r : ℝ) (p : Spacetime) :=
  (Real.exp (-(r*(h 1-h 0))*time p) : ℂ) * tests f p

theorem tensor_integrable (f : Fin 2 → TestFunction) :
    Integrable (tensorTest f) volume := by
  apply (join_volume.integrable_comp_emb joinPoints.measurableEmbedding).mp
  simp only [Function.comp_def,tensorTest,Fin.prod_univ_two]
  exact (f 0).integrable.mul_prod (f 1).integrable

theorem wave_continuous (x : OPEPoints 2 × Spacetime → Spacetime) (c : Continuous x) :
    Continuous fun y => wave (x y) y.2 :=
  (Complex.continuous_ofReal.comp (continuous_snd.inner c)).mul_const Complex.I |>.cexp

variable {μ : Measure Spacetime} (cut : HasEnergyCutoffs (μ.map time))
include cut in
theorem paired_integrable [SFinite μ] (f : Fin 2 → TestFunction)
    {h : Fin 2 → ℝ} (inc : StrictMono h) {r : ℝ} (rp : 0 < r) :
    Integrable (Function.uncurry (fun x p => shifted h r x p * tensorTest f x)) (volume.prod μ) := by
  have pos := mul_pos rp (sub_pos.mpr (inc (show (0:Fin 2) < 1 by decide)))
  have law := (energyRead_integrable cut pos).comp_measurable Energy.time_measurable
  have ct : Continuous (Function.uncurry (fun x p => shifted h r x p * tensorTest f x)) := by
    simp only [shift_formula,tensorTest,Fin.prod_univ_two]
    have a := wave_continuous (fun y => y.1 0) (by fun_prop)
    have b := wave_continuous (fun y => y.1 1) (by fun_prop)
    exact ((Complex.continuous_ofReal.comp
      (continuous_const.mul (time_cont.comp continuous_snd)).rexp).mul (a.star.mul b)).mul
        (((f 0).continuous.comp (by fun_prop : Continuous (fun y : OPEPoints 2 × Spacetime => y.1 0))).mul
         ((f 1).continuous.comp (by fun_prop : Continuous (fun y : OPEPoints 2 × Spacetime => y.1 1))))
  apply ((tensor_integrable f).norm.mul_prod law).mono' ct.aestronglyMeasurable
  filter_upwards with z
  simp only [Function.uncurry,shift_formula,norm_mul,norm_star,wave_unit,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Function.comp_apply]
  exact le_of_eq (mul_comm _ _)

include cut in
theorem exchange [SFinite μ] (f : Fin 2 → TestFunction)
    {h : Fin 2 → ℝ} (inc : StrictMono h) {r : ℝ} (rp : 0 < r) :
    (∫ x : OPEPoints 2, pair μ (complexShift r h x) (spatialPoints x) * tensorTest f x) =
    ∫ p, dampedTests f h r p ∂μ := by
  have ex := integral_integral_swap (paired_integrable cut f inc rp)
  simp_rw [integral_mul_const] at ex
  refine ex.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun p => test_factor f h r p

#print axioms exchange

theorem damping_boundary (hn : (μ.map time) (Set.Iio 0) = 0)
    (f : Fin 2 → TestFunction) (ok : Integrable (tests f) μ)
    {h : Fin 2 → ℝ} (inc : StrictMono h) :
    Tendsto (fun r => ∫ p, dampedTests f h r p ∂μ) (𝓝[>] 0) (𝓝 (∫ p, tests f p ∂μ)) := by
  have nonneg : ∀ᵐ p ∂μ, 0 ≤ time p := by
    apply ae_of_ae_map Energy.time_measurable.aemeasurable
    rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
    exact hn
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖tests f p‖) ?_ ?_ ok.norm ?_
  · refine Eventually.of_forall fun r => ?_
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.mul time_cont).rexp)).aestronglyMeasurable.mul ok.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r rp
    filter_upwards [nonneg] with p hp
    rw [dampedTests,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_pos (show 0 < r from rp)
          (sub_pos.mpr (inc (show (0:Fin 2) < 1 by decide)))).le) hp))
  refine Eventually.of_forall fun p => ?_
  have ct : Continuous (fun r => dampedTests f h r p) := by unfold dampedTests; fun_prop
  have lim := ct.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  simpa only [ContinuousWithinAt,dampedTests,zero_mul,neg_zero,Real.exp_zero,
    Complex.ofReal_one,one_mul] using lim

theorem weighted_test (f : Fin 2 → TestFunction) {p : Spacetime} (pos : 0 ≤ time p) :
    (ENNReal.ofReal ((1 + |time p|)^8)).toReal • tests f p =
      ⟪weight p * transform (conjugateTest (f 0)) p, weight p * transform (f 1) p⟫_ℂ := by
  rw [ENNReal.toReal_ofReal (by positivity),abs_of_nonneg pos,Complex.real_smul,
    RCLike.inner_apply,tests,weight]
  simp only [Complex.star_def,map_mul,map_pow,map_add,map_one,Complex.conj_ofReal,
    Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_one]
  ring

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < slope)

local notation "R" => SpaceTime.translations (native B Q)
local notation "D" => dynamics R
local notation "P" => Frequency.law D (vector B Q hg hs)

theorem positive : ∀ᵐ p ∂P, 0 ≤ time p := by
  rw [ae_iff,show {p : Spacetime | ¬ 0 ≤ time p} = time ⁻¹' Set.Iio 0 from
    Set.ext fun p => not_le]
  change (Frequency.joint D).diagonal (vector B Q hg hs) (time ⁻¹' Set.Iio 0) = 0
  rw [← Measure.map_apply Energy.time_measurable measurableSet_Iio,
    Frequency.native_marginal B Q hs,spectrumPositive]

theorem restore_tests [IsFiniteMeasure μ] (positiveTime : ∀ᵐ p ∂μ, 0 ≤ time p)
    (f : Fin 2 → TestFunction) :
    Integrable (tests f) (restoreJoint μ) ∧
    (∫ p, tests f p ∂restoreJoint μ) =
      ∫ p, ⟪weight p * transform (conjugateTest (f 0)) p,
        weight p * transform (f 1) p⟫_ℂ ∂μ := by
  let w := fun p : Spacetime => ENNReal.ofReal ((1+|time p|)^8)
  have meas : Measurable w := by
    unfold w
    exact (continuous_const.add time_cont.abs |>.pow 8).measurable.ennreal_ofReal
  have fin : ∀ᵐ p ∂μ, w p < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold restoreJoint
  rw [integrable_withDensity_iff_integrable_smul' meas fin,
    integral_withDensity_eq_integral_toReal_smul meas fin]
  constructor
  · refine (L2.integrable_inner (𝕜 := ℂ) (packet μ (conjugateTest (f 0))) (packet μ (f 1))).congr ?_
    filter_upwards [packet_ae μ (conjugateTest (f 0)), packet_ae μ (f 1),positiveTime]
      with p left right pos
    rw [left,right]
    exact (weighted_test f pos).symm
  exact integral_congr_ae (positiveTime.mono fun _ h => weighted_test f h)

theorem native_tests (f : Fin 2 → TestFunction) :
    Integrable (tests f) (momentum B Q hg hs) ∧
    (∫ p, tests f p ∂momentum B Q hg hs) =
      ⟪letter B Q hg hs (conjugateTest (f 0)),letter B Q hg hs (f 1)⟫_ℂ := by
  obtain ⟨int,eq⟩ := restore_tests (positive B Q hg hs) f
  exact ⟨int,eq.trans (smear_pair D (vector B Q hg hs) _ _).symm⟩

#print axioms native_tests

theorem scale_pair {H : HilbertSpace} (x y : H.carrier) (c : ℝ) :
    ⟪(c:ℂ) • x,(c:ℂ) • y⟫_ℂ = (c:ℂ)^2 * ⟪x,y⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← sq]

set_option maxHeartbeats 700000 in
theorem native_boundary (c : ℝ) (f : Fin 2 → TestFunction)
    {h : Fin 2 → ℝ} (inc : StrictMono h) :
    Tendsto (fun r => ∫ x : OPEPoints 2,
      continuation B Q hg hs c (complexShift r h x) (spatialPoints x) * tensorTest f x)
      (𝓝[>] 0) (𝓝 ⟪(c:ℂ) • letter B Q hg hs (conjugateTest (f 0)),
                    (c:ℂ) • letter B Q hg hs (f 1)⟫_ℂ) := by
  let : SFinite (momentum B Q hg hs) := by unfold momentum restoreJoint; infer_instance
  obtain ⟨int,eq⟩ := native_tests B Q hg hs f
  have lim := (damping_boundary (forward B Q hg hs) f int inc).const_mul ((c:ℂ)^2)
  rw [scale_pair (H := space R),← eq]
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r rp
  rw [← exchange (cutoffs B Q hg hs) f inc (show 0 < r from rp),← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)

#print axioms native_boundary

theorem twice_test (f : TestFunction) : conjugateTest (conjugateTest f) = f := by
  ext x
  exact star_star (f x)

section ScalarWords
open Words
variable {L : FieldLabels} {J : Labels L} {H : HilbertSpace} {T : TranslationAction H}
    {probe : Probe T} (X : Scalar probe J)

theorem empty_read (f : TestFunction) : X.value [(X.trace,f)] = 0 := by
  have e := X.pair [] [(X.trace,f)]
  rw [X.vacuum,X.single,probe.centered] at e
  exact e.symm

theorem two_read (f k : TestFunction) :
    X.value [(X.J X.trace,f),(X.trace,k)] =
      ⟪probe.single (conjugateTest f),probe.single k⟫_ℂ := by
  have e := X.pair [(X.trace,conjugateTest f)] [(X.trace,k)]
  rw [X.single,X.single,reverse_cons,twice_test] at e
  exact e.symm

end ScalarWords

open NativePisotInterface.Singular.Past.Wilson (pairMoments)
variable {L : FieldLabels} {J : Words.Labels L} {c : ℝ} (cp : 0 < c)
    (X : Scalar (calibrated (probeData B Q hg hs) c cp) J)

theorem centered_boundary (f : Fin 1 → TestFunction) :
    (pairMoments B Q hg hs cp X).readings.theory.fields.vacuumExpectation
      (fun _ => X.trace) f = 0 := by
  rw [Words.Moments.boundary]
  simp only [List.ofFn_succ,List.ofFn_zero]
  exact empty_read X (f 0)

set_option maxHeartbeats 700000 in
theorem field_boundary (f : Fin 2 → TestFunction)
    {h : Fin 2 → ℝ} (inc : StrictMono h) :
    Tendsto (fun r => ∫ x : OPEPoints 2,
      continuation B Q hg hs c (complexShift r h x) (spatialPoints x) * tensorTest f x)
      (𝓝[>] 0) (𝓝 ((pairMoments B Q hg hs cp X).readings.theory.fields.vacuumExpectation
        ![X.J X.trace,X.trace] f)) := by
  rw [Words.Moments.boundary]
  simp only [List.ofFn_succ,List.ofFn_zero]
  change Tendsto _ _ (𝓝 (X.value [(X.J X.trace,f 0),(X.trace,f 1)]))
  rw [two_read]
  exact native_boundary B Q hg hs c f inc

#print axioms field_boundary
#print axioms centered_boundary
end
end PhysicalTube
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
