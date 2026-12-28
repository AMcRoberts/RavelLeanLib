import research.CausalCylinderSeparatedRows
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)
local notation "G" => native B Q
local notation "R" => SpaceTime.translations G
local notation "X" => TraceSpace S.spectrum
local notation "E" => CrossTime.sectorSpace B

open Set
variable (hg : g.IsSimple)
def block (x : ℝ) : X :=
  indicatorConstLp 2 measurableSet_Iic (finite_below B.E.cut x) (1 : ℂ)

theorem block_ae (x : ℝ) :
    ∀ᵐ e ∂S.spectrum, block B x e = (Iic x).indicator (fun _ => (1 : ℂ)) e :=
  indicatorConstLp_coeFn

theorem block_norm (x : ℝ) : ‖block B x‖^2 = S.spectrum.real (Iic x) := by
  rw [UV.trace_norm_integral]
  have eq : (∫ e, ‖block B x e‖^2 ∂S.spectrum) = ∫ e, oneBelow x e ∂S.spectrum := by
    apply integral_congr_ae
    filter_upwards [block_ae B x] with e he
    rw [he,oneBelow]
    by_cases h : e ∈ Iic x <;> simp [h]
  rw [eq]
  unfold oneBelow
  rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one]

def multiplier (x : ℝ) := (Iic x).indicator (fun e : ℝ => (1+|e|)^4)

theorem undo (x : ℝ) :
    ∀ᵐ e ∂S.spectrum, block B x e = (multiplier x e:ℂ) • Source.seed (S := S) hg hs e := by
  filter_upwards [block_ae B x, UV.source_ae
    (UV.critical_energy hg hs S.pair.axial S.pair.spectral)] with e he se
  rw [he,multiplier,Source.seed,se,UV.kernelFour]
  by_cases h : e ∈ Iic x
  · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul,← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity),Complex.ofReal_one]
  rw [indicator_of_notMem h,indicator_of_notMem h,Complex.ofReal_zero,zero_smul]

theorem hidden_block (x : ℝ) :
    Energy.law B hs (rest B Q 0 (block B x)) = (hidden B Q hg hs).restrict (Iic x) := by
  let z := Source.seed (S := S) hg hs
  have e : Source.unresolved B Q hg hs = Energy.law B hs (lost B Q z) := rfl
  have d := (integrable B Q z).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have w : Measurable (fun e : ℝ => ENNReal.ofReal ((1+|e|)^8)) := by fun_prop
  change Energy.law B hs (lost B Q (block B x)) = _
  rw [lost_law,hidden,Source.restore,e,lost_law,← withDensity_mul₀ d w.aemeasurable,
    restrict_withDensity measurableSet_Iic,← withDensity_indicator measurableSet_Iic]
  apply withDensity_congr_ae
  filter_upwards [density_scale B Q hs z (block B x) _ (undo B hs hg x)] with p hp
  rw [hp,multiplier]
  by_cases inside : p ∈ Iic x
  · rw [indicator_of_mem inside,indicator_of_mem inside,Pi.mul_apply,← pow_mul,
      ENNReal.ofReal_mul (by positivity),mul_comm]
  rw [indicator_of_notMem inside,indicator_of_notMem inside,zero_pow (by decide : 2 ≠ 0),
    zero_mul,ENNReal.ofReal_zero]

theorem hidden_norm (x : ℝ) :
    (hidden B Q hg hs).real (Iic x) = ‖rest B Q 0 (block B x)‖^2 := by
  have eq := Energy.total B hs (rest B Q 0 (block B x))
  rw [hidden_block B Q hs hg,Measure.real,Measure.restrict_apply_univ] at eq
  exact eq

theorem kept_norm (x : ℝ) :
    ‖kept B Q 0 (block B x)‖^2 = (visible B Q hg hs + fixed B Q hg hs).real (Iic x) := by
  have eq := split_size B Q 0 (block B x)
  rw [block_norm,← hidden_norm B Q hs hg] at eq
  have fin := finite_below B.E.cut x
  rw [← partition B Q hg hs] at fin
  have total : S.spectrum.real (Iic x) =
      (visible B Q hg hs + fixed B Q hg hs).real (Iic x) + (hidden B Q hg hs).real (Iic x) := by
    rw [← partition B Q hg hs,measureReal_add_apply
      (ne_top_of_le_ne_top fin (Measure.le_add_right le_rfl _))
      (ne_top_of_le_ne_top fin (Measure.le_add_left le_rfl _))]
  exact add_right_cancel (eq.trans total)

def crossed (n : ℕ) (x : ℝ) := (⟪includeAt B 0 (block B x),
  includeAt B (approach n) (block B x)⟫_ℂ).re

theorem crossed_limit (x : ℝ) :
    Tendsto (fun n => crossed B n x) atTop
      (𝓝 ((visible B Q hg hs + fixed B Q hg hs).real (Iic x))) := by
  rw [← kept_norm B Q hs hg]
  have h := (Complex.continuous_re.tendsto _).comp (separate_limit B Q hs (block B x) (block B x))
  rw [inner_self_eq_norm_sq_to_K] at h
  have e : (↑‖kept B Q 0 (block B x)‖^2 : ℂ).re = ‖kept B Q 0 (block B x)‖^2 :=
    congrArg Complex.re (Complex.ofReal_pow _ _).symm
  rw [← e]; exact h

#print axioms hidden_block
#print axioms crossed_limit

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

