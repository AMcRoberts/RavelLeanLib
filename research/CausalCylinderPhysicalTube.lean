import research.CausalCylinderDirectJoint

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime Connected
open scoped Classical InnerProductSpace ENNReal
noncomputable section
namespace PhysicalTube

def restoreJoint (μ : Measure Spacetime) : Measure Spacetime :=
  μ.withDensity (fun p => ENNReal.ofReal ((1+|time p|)^8))

theorem restore_time (μ : Measure Spacetime) :
    (restoreJoint μ).map time = restore (μ.map time) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply Energy.time_measurable hs,restoreJoint,restore,
    withDensity_apply _ (Energy.time_measurable hs),withDensity_apply _ hs,
    Measure.restrict_map Energy.time_measurable hs,
    lintegral_map (by fun_prop) Energy.time_measurable]

def phase (x : YangMills.Space) (p : Spacetime) :=
  Complex.exp ((⟪spatial p,x⟫_ℝ : ℂ) * Complex.I)

theorem phase_unit (x : YangMills.Space) (p : Spacetime) : ‖phase x p‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem time_cont : Continuous time := by unfold time; fun_prop
theorem space_cont : Continuous spatial := by
  unfold spatial
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => by fun_prop

theorem phase_cont (x : YangMills.Space) : Continuous (phase x) :=
  (Complex.continuous_ofReal.comp (space_cont.inner continuous_const)).mul_const Complex.I |>.cexp

def kernel (x : YangMills.Space) (z : ℂ) (p : Spacetime) :=
  Complex.exp (-z * (time p : ℂ)) * phase x p

theorem kernel_norm (x : YangMills.Space) (z : ℂ) (p : Spacetime) :
    ‖kernel x z p‖ = Real.exp (-z.re * time p) := by
  rw [kernel,norm_mul,phase_unit,mul_one,Complex.norm_exp,Complex.re_mul_ofReal,Complex.neg_re]

theorem kernel_cont (x : YangMills.Space) (z : ℂ) : Continuous (kernel x z) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp time_cont)).cexp.mul (phase_cont x)

def laplace (μ : Measure Spacetime) (x : YangMills.Space) (z : ℂ) := ∫ p, kernel x z p ∂μ

def pair (μ : Measure Spacetime) (z : Hierarchy.OPEComplexTimes 2) (x : Hierarchy.OPESpacePoints 2) :=
  laplace μ (x 1 - x 0) (-Complex.I * (z 1-z 0))

theorem at_origin (μ : Measure Spacetime) (z : Hierarchy.OPEComplexTimes 2) :
    pair μ z 0 = timeTube (μ.map time) z := by
  rw [pair,Pi.zero_apply,Pi.zero_apply,sub_zero,laplace,timeTube,timeLaplace,
    integral_map Energy.time_measurable.aemeasurable (by fun_prop)]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp [kernel,phase])

variable {μ : Measure Spacetime} (cut : HasEnergyCutoffs (μ.map time))
  (support : (μ.map time) (Set.Iio 0) = 0)

include cut in
theorem kernel_integrable (x : YangMills.Space) {z : ℂ} (zp : 0 < z.re) :
    Integrable (kernel x z) μ := by
  have h := (energyRead_integrable cut zp).comp_measurable Energy.time_measurable
  exact h.mono' (kernel_cont x z).aestronglyMeasurable
    (Eventually.of_forall fun p => (kernel_norm x z p).le)

def slice (μ : Measure Spacetime) (f : Spacetime → ℝ) :=
  (μ.withDensity fun p => ENNReal.ofReal (f p)).map time

theorem slice_le {f : Spacetime → ℝ} (h : ∀ p, f p ≤ 1) :
    slice μ f ≤ μ.map time := by
  apply Measure.map_mono _ Energy.time_measurable
  calc
    _ ≤ μ.withDensity 1 := withDensity_mono (Eventually.of_forall fun p =>
      (ENNReal.ofReal_le_ofReal (h p)).trans_eq ENNReal.ofReal_one)
    _ = _ := withDensity_one

def component (μ : Measure Spacetime) (f : Spacetime → ℝ) (z : ℂ) :=
  ∫ p, (f p : ℂ) * Complex.exp (-z * (time p : ℂ)) ∂μ

theorem slice_exact {f : Spacetime → ℝ} (hc : Continuous f) (pos : ∀ p, 0 ≤ f p)
    (z : ℂ) : component μ f z = timeLaplace (slice μ f) z := by
  rw [timeLaplace,slice,integral_map Energy.time_measurable.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (pos p),Complex.real_smul]

include cut support in
theorem positive_component {f : Spacetime → ℝ} (hc : Continuous f)
    (pos : ∀ p, 0 ≤ f p) (one : ∀ p, f p ≤ 1) :
    DifferentiableOn ℂ (component μ f) rightHalf := by
  have le : slice μ f ≤ μ.map time := slice_le one
  have hn : slice μ f (Set.Iio 0) = 0 := le_antisymm ((le _).trans_eq support) bot_le
  have cu : HasEnergyCutoffs (slice μ f) := fun s sp =>
    (lintegral_mono' le le_rfl).trans_lt (cut s sp)
  rw [show component μ f = timeLaplace (slice μ f) from funext (slice_exact hc pos)]
  exact trace_laplace_holomorphic _ hn cu

include cut in
theorem component_int {f : Spacetime → ℝ} (hc : Continuous f) (one : ∀ p, |f p| ≤ 1)
    {z : ℂ} (zp : 0 < z.re) :
    Integrable (fun p => (f p : ℂ) * Complex.exp (-z * (time p : ℂ))) μ := by
  apply ((energyRead_integrable cut zp).comp_measurable Energy.time_measurable).mono'
    ((Complex.continuous_ofReal.comp hc).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp time_cont)).cexp).aestronglyMeasurable
  filter_upwards with p
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,Complex.re_mul_ofReal,
    Complex.neg_re]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (one p)

include cut support in
theorem signed_component {f : Spacetime → ℝ} (hc : Continuous f) (one : ∀ p, |f p| ≤ 1) :
    DifferentiableOn ℂ (component μ f) rightHalf := by
  let g := fun p => max (f p) 0
  let h := fun p => max (-f p) 0
  have cg : Continuous g := hc.max continuous_const
  have ch : Continuous h := hc.neg.max continuous_const
  have pg (p) : 0 ≤ g p := le_max_right _ _
  have ph (p) : 0 ≤ h p := le_max_right _ _
  have ug (p) : g p ≤ 1 := max_le ((le_abs_self _).trans (one p)) zero_le_one
  have uh (p) : h p ≤ 1 := max_le ((neg_le_abs _).trans (one p)) zero_le_one
  refine ((positive_component cut support cg pg ug).sub
    (positive_component cut support ch ph uh)).congr ?_
  intro z hz
  change component μ f z = component μ g z - component μ h z
  rw [component,component,component,← integral_sub
    (component_int cut cg (fun p => (abs_of_nonneg (pg p)).trans_le (ug p)) hz)
    (component_int cut ch (fun p => (abs_of_nonneg (ph p)).trans_le (uh p)) hz)]
  apply integral_congr_ae
  filter_upwards with p
  rw [← sub_mul,← Complex.ofReal_sub,show g p - h p = f p by
    unfold g h
    exact max_zero_sub_max_neg_zero_eq_self _]

include cut support in
theorem analytic (x : YangMills.Space) :
    DifferentiableOn ℂ (laplace μ x) rightHalf := by
  have cr : Continuous (fun p => (phase x p).re) := Complex.continuous_re.comp (phase_cont x)
  have ci : Continuous (fun p => (phase x p).im) := Complex.continuous_im.comp (phase_cont x)
  have ar (p) := (Complex.abs_re_le_norm (phase x p)).trans_eq (phase_unit x p)
  have ai (p) := (Complex.abs_im_le_norm (phase x p)).trans_eq (phase_unit x p)
  refine ((signed_component cut support cr ar).add
    ((signed_component cut support ci ai).mul_const Complex.I)).congr ?_
  intro z hz
  change laplace μ x z = component μ _ z + component μ _ z * Complex.I
  have i := component_int cut ci ai (show 0 < z.re from hz)
  rw [component,component,← integral_mul_const,← integral_add (component_int cut cr ar hz)
    (i.mul_const _)]
  apply integral_congr_ae
  filter_upwards with p
  unfold kernel
  rw [show ∀ a b c : ℂ, a*b + c*b*Complex.I = b*(a+c*Complex.I) from
    fun _ _ _ => by ring,Complex.re_add_im]

include cut support in
theorem ordered (x : Hierarchy.OPESpacePoints 2) :
    DifferentiableOn ℂ (fun z => pair μ z x) (Hierarchy.orderedTube 2) := by
  let d := fun z : Fin 2 → ℂ => -Complex.I * (z 1 - z 0)
  have hd : Differentiable ℂ d := by unfold d; fun_prop
  apply (analytic cut support (x 1 - x 0)).comp hd.differentiableOn
  intro z hz
  have u : (z 0).im < (z 1).im := hz (show (0:Fin 2) < 1 by decide)
  change 0 < (d z).re
  simp [d,sub_pos.mpr u]

#print axioms restore_time
#print axioms ordered

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < slope)

local notation "R" => SpaceTime.translations (native B Q)
local notation "D" => dynamics R

def momentum := restoreJoint (Frequency.law D (vector B Q hg hs))

theorem momentum_time : (momentum B Q hg hs).map time = restore (marginal B Q hg hs) :=
  restore_time _

theorem below_record : (momentum B Q hg hs).map time ≤ S.spectrum := by
  rw [momentum_time,← Source.spectrum B Q hg hs]
  exact le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)

theorem cutoffs : HasEnergyCutoffs ((momentum B Q hg hs).map time) :=
  fun t ht => (lintegral_mono' (below_record B Q hg hs) le_rfl).trans_lt (B.E.cut t ht)

theorem forward : ((momentum B Q hg hs).map time) (Set.Iio 0) = 0 :=
  le_antisymm ((below_record B Q hg hs _).trans_eq B.E.hn) bot_le

def continuation (c : ℝ) (z : Hierarchy.OPEComplexTimes 2) (x : Hierarchy.OPESpacePoints 2) :=
  (c:ℂ)^2 * pair (momentum B Q hg hs) z x

theorem native_analytic (c : ℝ) (x : Hierarchy.OPESpacePoints 2) :
    DifferentiableOn ℂ (fun z => continuation B Q hg hs c z x) (Hierarchy.orderedTube 2) :=
  (ordered (cutoffs B Q hg hs) (forward B Q hg hs) x).const_mul _

theorem imaginary (c : ℝ) (u v : ℝ) (x : Hierarchy.OPESpacePoints 2) :
    continuation B Q hg hs c ![(u:ℂ)*Complex.I,(v:ℂ)*Complex.I] x =
      (c:ℂ)^2 * ∫ p, (Real.exp (-(v-u)*time p) : ℂ) * phase (x 1-x 0) p
        ∂momentum B Q hg hs := by
  rw [continuation,pair,laplace]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [kernel,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [show -Complex.I * ((v:ℂ)*Complex.I-(u:ℂ)*Complex.I) = ((v-u:ℝ):ℂ) by
    rw [← sub_mul,Complex.ofReal_sub]
    linear_combination -(v-u)*Complex.I_sq,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

theorem native_axis (c t : ℝ) :
    continuation B Q hg hs c (Hierarchy.imaginaryTimes (Hierarchy.timePair t))
      (Hierarchy.spatialPoints (Hierarchy.timePair t)) =
      (c:ℂ)^2 * (observed B Q hg hs t : ℂ) := by
  rw [continuation,ray_times,ray_space,at_origin,momentum_time,LocalHull.ray_real]
  rfl

theorem sample_balance (c : ℝ) (n : ℕ) :
    continuation B Q hg hs c (Hierarchy.imaginaryTimes (Hierarchy.timePair (sampleTime n)))
      (Hierarchy.spatialPoints (Hierarchy.timePair (sampleTime n))) +
        (c:ℂ)^2 * ((stationaryWeight B Q hg hs + omitted B Q hg hs (sampleTime n) : ℝ) : ℂ) =
      (c:ℂ)^2 * (History.decode K.law (2*n+1) 1 : ℂ) := by
  have gram : History.decode K.law (2*n+1) 1 = S.timeRead (sampleTime n) := K.gram n 0
  rw [native_axis,← mul_add,← Complex.ofReal_add,← add_assoc,
    clock_identity B Q hg hs (sampleTime_pos n),gram]

#print axioms native_analytic
#print axioms imaginary
#print axioms sample_balance

open Foundations.Substitutions.YangMills.Spectral (wave wave_unit)
open Hierarchy

def twoSpace : WithLp 2 (Spacetime × Spacetime) ≃ₗᵢ[ℝ] OPEPoints 2 where
  toFun e := WithLp.toLp 2 ![e.fst,e.snd]
  invFun e := WithLp.toLp 2 (e 0,e 1)
  left_inv _ := rfl
  right_inv e := by ext i j; fin_cases i <;> rfl
  map_add' x y := by ext i j; fin_cases i <;> rfl
  map_smul' c x := by ext i j; fin_cases i <;> rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      PiLp.inner_apply,Fin.sum_univ_two,WithLp.prod_inner_apply]
    rfl

def joinPoints : Spacetime × Spacetime ≃ᵐ OPEPoints 2 :=
  (MeasurableEquiv.toLp 2 (Spacetime × Spacetime)).trans twoSpace.toHomeomorph.toMeasurableEquiv

theorem join_volume : MeasurePreserving joinPoints (volume.prod volume) volume :=
  twoSpace.measurePreserving.comp (WithLp.volume_preserving_toLp Spacetime Spacetime)

theorem test_wave (f : TestFunction) (p : Spacetime) :
    transform f p = ∫ x, wave x p * f x := by
  rw [transformed,SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,wave]
  have eq : -2*Real.pi*⟪x,frequencyScale p⟫_ℝ = ⟪p,x⟫_ℝ := by
    change -2*Real.pi*⟪x, (-(2*Real.pi)⁻¹) • p⟫_ℝ = _
    rw [real_inner_smul_right,← mul_assoc,neg_mul,neg_mul_neg,
        mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero),one_mul,real_inner_comm]
  rw [eq]

def shifted (h : Fin 2 → ℝ) (r : ℝ) (x : OPEPoints 2) (p : Spacetime) :=
  kernel (spatial (x 1) - spatial (x 0))
    (-Complex.I * (complexShift r h x 1 - complexShift r h x 0)) p

theorem shift_formula (h : Fin 2 → ℝ) (r : ℝ) (x : OPEPoints 2) (p : Spacetime) :
    shifted h r x p = (Real.exp (-(r*(h 1-h 0))*time p) : ℂ) *
      (star (wave (x 0) p) * wave (x 1) p) := by
  simp only [shifted,kernel,phase,wave,complexShift,Frequency.Boost.split_inner,
    inner_sub_right,Complex.star_def,← Complex.exp_conj,Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul,map_add,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_neg]
  linear_combination (r:ℂ) * ((h 1 : ℂ) - h 0) * (time p : ℂ) * Complex.I_sq

theorem test_factor (f : Fin 2 → TestFunction) (h : Fin 2 → ℝ) (r : ℝ) (p : Spacetime) :
    (∫ x, shifted h r x p * tensorTest f x) =
      (Real.exp (-(r*(h 1-h 0))*time p) : ℂ) *
        (star (transform (conjugateTest (f 0)) p) * transform (f 1) p) := by
  rw [← join_volume.integral_comp joinPoints.measurableEmbedding,test_wave,test_wave,
      Complex.star_def,← integral_conj,← integral_prod_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [shift_formula,tensorTest,Fin.prod_univ_two]
  change _ * (star (wave x.1 p) * wave x.2 p) * (f 0 x.1 * f 1 x.2) =
    _ * (star (wave x.1 p * star (f 0 x.1)) * (wave x.2 p * f 1 x.2))
  rw [star_mul,star_star]
  ring

#print axioms join_volume
#print axioms shift_formula
#print axioms test_factor
