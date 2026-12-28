import research.CausalCylinderScalarReadings

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills FourierTransform SchwartzMap
open Foundations.Substitutions.YangMills.Spectral
  (Motion testMove slide test_formula dualChange Lorentz Frame coordinates wave mat_cont wave_unit)
open scoped Classical InnerProductSpace ENNReal
noncomputable section

theorem frame_volume (A : Lorentz) : MeasurePreserving A.val.val volume volume := by
  refine ⟨A.val.val.continuous.measurable,?_⟩
  change Measure.map A.val.val.toLinearMap volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (A.property.1.trans_ne one_ne_zero),
    A.property.1,inv_one,abs_one,ENNReal.ofReal_one,one_smul]

def turn (A : Lorentz) (f : TestFunction) : TestFunction := testMove ⟨A,0⟩ f

theorem turn_at (A : Lorentz) (f : TestFunction) (p : Spacetime) :
    turn A f (A.val.val p) = f p := by
  rw [turn,test_formula]
  change f ((A.val⁻¹).val (A.val.val p - 0)) = _
  rw [sub_zero,show (A.val⁻¹).val (A.val.val p) = p from DFunLike.congr_fun (Units.inv_mul A.val) p]

theorem turn_frequency (A : Lorentz) (f : TestFunction) (p : Spacetime) :
    transform (turn A f) p = transform f ((dualChange A).mat p) := by
  have emb : MeasurableEmbedding A.val.val :=
    (ContinuousLinearEquiv.ofUnit A.val).toHomeomorph.measurableEmbedding
  rw [transformed,transformed,fourier_coe,fourier_coe,Real.fourier_eq,Real.fourier_eq,
    ← (frame_volume A).integral_comp emb]
  apply integral_congr_ae
  filter_upwards with x
  simp only [turn_at]
  have eq : ⟪A.val.val x,frequencyScale p⟫_ℝ =
      ⟪x,frequencyScale ((dualChange A).mat p)⟫_ℝ := by
    change ⟪A.val.val x, (-(2*Real.pi)⁻¹) • p⟫_ℝ =
      ⟪x, (-(2*Real.pi)⁻¹) • A.val.val.adjoint p⟫_ℝ
    rw [real_inner_smul_right,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  rw [eq]

theorem move_frequency (g : Motion) (f : TestFunction) (p : Spacetime) :
    transform (testMove g f) p = wave g.shift p * transform f ((dualChange g.frame).mat p) := by
  have eq : testMove g f = testMove (slide g.shift) (turn g.frame f) := by
    ext x
    rw [test_formula,test_formula]
    change _ = turn g.frame f (((1:Frameˣ)⁻¹).val (x-g.shift))
    rw [inv_one,turn,test_formula]
    change _ = f ((g.frame.val⁻¹).val (x-g.shift-0))
    rw [sub_zero]
  rw [eq,translate_test,turn_frequency]

def integrand (f : TestFunction) (g : Motion) (p : Spacetime) :=
  weight p * transform (testMove g f) p

theorem point_cont (f : TestFunction) (p : Spacetime) :
    Continuous fun g => integrand f g p := by
  simp only [integrand,move_frequency]
  have a : Continuous fun g : Motion => wave g.shift p :=
    (Foundations.Substitutions.YangMills.Spectral.wave_cont p).comp coordinates.continuous.snd
  exact continuous_const.mul (a.mul ((transform f).continuous.comp
    (mat_cont.clm_apply continuous_const)))

theorem rev_cont : Continuous fun g : Motion => (dualChange g.frame).revMat := by
  have c : Continuous fun g : Motion => (g.frame.val⁻¹).val :=
    Units.continuous_val.comp (continuous_subtype_val.comp coordinates.continuous.fst).inv
  exact ContinuousLinearMap.adjoint.continuous.comp c


theorem local_control (f : TestFunction) (g : Motion) :
    ∃ C : ℝ, ∀ᶠ h in 𝓝 g, ∀ p, ‖integrand f h p‖ ≤ C := by
  let B := ‖(dualChange g.frame).revMat‖ + 1
  have one : 1 ≤ B := le_add_of_nonneg_left (norm_nonneg _)
  have decay : ∃ k : ℝ, ∀ x, (1+‖x‖)^4 * ‖transform f x‖ ≤ k := by
    refine ⟨2^4 * (Finset.Iic ((4,0) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) (transform f),fun x => ?_⟩
    have eq := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4,0)) (le_refl 4) (le_refl 0) (transform f) x
    rw [norm_iteratedFDeriv_zero] at eq
    exact eq
  obtain ⟨k,cap⟩ := decay
  refine ⟨B^4 * k,?_⟩
  have near : ∀ᶠ h in 𝓝 g, ‖(dualChange h.frame).revMat‖ < B :=
    (rev_cont.norm.tendsto g).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [near] with h hh p
  let a := dualChange h.frame
  have back : a.revMat (a.mat p) = p := DFunLike.congr_fun a.left p
  have le : ‖p‖ ≤ B * ‖a.mat p‖ :=
    (congrArg norm back).symm.le.trans ((a.revMat.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)))
  have upper : ‖(1:ℂ)+(time p:ℂ)‖ ≤ B * (1+‖a.mat p‖) := by
    rw [mul_add,mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rwa [norm_one]
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le p timeAxis).trans le
  rw [integrand,move_frequency,norm_mul,norm_mul,wave_unit,one_mul,weight,norm_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) upper 4)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (cap (a.mat p)) (by positivity)

theorem packet_cont (μ : Measure Spacetime) [IsFiniteMeasure μ] (f : TestFunction) :
    Continuous fun g => packet μ (testMove g f) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨C,near⟩ := local_control f g
  let diff := fun h p => ‖integrand f h p - integrand f g p‖^2
  have eq (h : Motion) :
      ‖packet μ (testMove h f)-packet μ (testMove g f)‖^2 = ∫ p, diff h p ∂μ := by
    rw [Foundations.Substitutions.YangMills.Spectral.norm_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (packet μ (testMove h f)) (packet μ (testMove g f)),
      packet_ae μ (testMove h f),packet_ae μ (testMove g f)] with p a b c
    rw [a,Pi.sub_apply,b,c]
    rfl
  have limit : Tendsto (fun h => ∫ p, diff h p ∂μ) (𝓝 g) (𝓝 (∫ _ : Spacetime, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C+C)^2) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun h => ?_
      have c : Continuous (diff h) := by unfold diff integrand weight time; fun_prop
      exact c.aestronglyMeasurable
    · filter_upwards [near] with h hh
      exact Eventually.of_forall fun p => by
        unfold diff
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hh p) (near.self_of_nhds p))) 2
    refine Eventually.of_forall fun p => ?_
    have c : Continuous fun h => diff h p :=
      ((point_cont f p).sub continuous_const).norm.pow 2
    simpa only [show diff g p = 0 by simp [diff]] using c.tendsto g
  rw [integral_zero] at limit
  have lim := limit.sqrt
  rw [Real.sqrt_zero] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact lim.congr fun h => by rw [← eq,Real.sqrt_sq (norm_nonneg _)]

open Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime Connected
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


variable (hg : g.IsSimple) (hs : 0 < slope)
local notation "R" => SpaceTime.translations (native B Q)

theorem continuous_letter (f : TestFunction) :
    Continuous fun g => (probeData B Q hg hs).single (testMove g f) :=
  (Frequency.embed (dynamics R) (vector B Q hg hs)).continuous.comp
    (packet_cont (Frequency.law (dynamics R) (vector B Q hg hs)) f)

variable {L : FieldLabels} {J : Words.Labels L}
    (data : Scalar (probeData B Q hg hs) J)

def measured : Words.Moments (dynamics R) J := data.data (continuous_letter B Q hg hs)

theorem measured_vacuum :
    (measured B Q hg hs data).v [] = unitWord R := data.vacuum

theorem measured_trace (f : TestFunction) :
    (measured B Q hg hs data).v [(data.trace,f)] = letter B Q hg hs f :=
  data.single f

#print axioms packet_cont
#print axioms measured_trace

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source

