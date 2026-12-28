import research.CausalCylinderFullTrace
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverSplit (nested nested_mesh nested_volume)
open scoped Classical InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
variable {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)

local notation "G" => native B Q

open Foundations.Substitutions.YangMills.Spectral (projection)
local notation "X" => TraceSpace S.spectrum
local notation "E" => CrossTime.sectorSpace B

def lost (x : X) : E := Source.remainder G (includeAt B 0 x)
def pull (x : X) : X := (includeAt B 0).toContinuousLinearMap.adjoint (lost B Q x)

variable {s : Set ℝ}

theorem pull_inner (x y : X) :
    ⟪pull B Q x,y⟫_ℂ = ⟪lost B Q x,includeAt B 0 y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem restricted_inner (h : MeasurableSet s) (x y : X) :
    (∫ e in s, ⟪x e,y e⟫_ℂ ∂S.spectrum) = ⟪x,projection S.spectrum s y⟫_ℂ := by
  rw [← integral_indicator h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Foundations.Substitutions.YangMills.Spectral.read S.spectrum h y] with e he
  rw [he]
  by_cases mem : e ∈ s
  · rw [Set.indicator_of_mem mem,Set.indicator_of_mem mem]
  rw [Set.indicator_of_notMem mem,Set.indicator_of_notMem mem,inner_zero_right]

include hs in
theorem mixed (h : MeasurableSet s) (x y : X) :
    (∫ e in s, ⟪pull B Q x e,y e⟫_ℂ ∂S.spectrum) =
    ⟪lost B Q x,band B s (lost B Q y)⟫_ℂ := by
  rw [restricted_inner h,pull_inner,← band_at B hs h]
  have zero := Source.orth G (includeAt B 0 x)
    (energy B Q hs s (Source.continuousPart G (includeAt B 0 y)))
  rw [read_energy B Q hs h] at zero
  have off : ⟪lost B Q x,band B s (Source.continuousPart G (includeAt B 0 y)).val⟫_ℂ = 0 :=
    (inner_conj_symm (𝕜 := ℂ) (lost B Q x) (band B s (Source.continuousPart G (includeAt B 0 y)).val)).symm.trans ((congrArg star zero).trans (star_zero ℂ))
  have diff : lost B Q y = includeAt B 0 y - (Source.continuousPart G (includeAt B 0 y)).val := rfl
  rw [diff,map_sub,inner_sub_right,off,sub_zero]

include hs in
theorem pointwise (x y : X) :
    ∀ᵐ e ∂S.spectrum, ⟪pull B Q x e,y e⟫_ℂ = ⟪x e,pull B Q y e⟫_ℂ := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L2.integrable_inner (𝕜 := ℂ) _ _)
    (L2.integrable_inner (𝕜 := ℂ) _ _) ?_
  intro s h _
  rw [mixed B Q hs h]
  have eq := congrArg (starRingEnd ℂ) (mixed B Q hs h y x)
  rw [← integral_conj,inner_conj_symm (𝕜 := ℂ) (band B s (lost B Q x)) (lost B Q y),← ContinuousLinearMap.adjoint_inner_right,
    Energy.band_adjoint] at eq
  exact eq.symm.trans (integral_congr_ae (Eventually.of_forall fun e => inner_conj_symm _ _))

def density (x : X) (e : ℝ) := (⟪pull B Q x e,x e⟫_ℂ).re

theorem integrable (x : X) : Integrable (density B Q x) S.spectrum :=
  (L2.integrable_inner (𝕜 := ℂ) (pull B Q x) x).re

theorem mass (h : MeasurableSet s) (x : X) :
    ∫ e in s, density B Q x e ∂S.spectrum = (Energy.law B hs (lost B Q x)).real s := by
  have e := (mixed B Q hs h x x).trans (Energy.diagonal_identity B hs (lost B Q x) h).symm
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) (pull B Q x) x).integrableOn).trans
    ((congrArg Complex.re e).trans (Complex.ofReal_re _))

include hs in
theorem nonnegative (x : X) : 0 ≤ᵐ[S.spectrum] density B Q x := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (integrable B Q x)
  intro s h _
  rw [mass B Q hs h]
  exact ENNReal.toReal_nonneg

theorem lost_law (x : X) : Energy.law B hs (lost B Q x) =
    S.spectrum.withDensity (fun e => ENNReal.ofReal (density B Q x e)) := by
  apply Measure.ext
  intro s h
  rw [← ofReal_measureReal,← mass B Q hs h,withDensity_apply _ h]
  exact ofReal_integral_eq_lintegral_ofReal (integrable B Q x).integrableOn
    (ae_restrict_of_ae (nonnegative B Q hs x))


include hs in
theorem density_scale (x y : X) (w : ℝ → ℝ)
    (rel : ∀ᵐ e ∂S.spectrum, y e = (w e:ℂ) • x e) :
    ∀ᵐ e ∂S.spectrum, density B Q y e = w e ^ 2 * density B Q x e := by
  filter_upwards [pointwise B Q hs x y,pointwise B Q hs y y,rel] with e cross same eq
  rw [density,density,same,eq,inner_smul_left,Complex.conj_ofReal,← cross,
    eq,inner_smul_right,Complex.re_ofReal_mul,Complex.re_ofReal_mul,sq,mul_assoc]

def factor (t e : ℝ) := (1+|e|)^4 * Real.exp (-(t/2)*e)

theorem factor_sq (t e : ℝ) :
    factor t e ^ 2 = (1+|e|)^8 * Real.exp (-t*e) := by
  rw [factor,mul_pow,← pow_mul,sq (Real.exp _),← Real.exp_add]
  rw [show -(t/2)*e + -(t/2)*e = -t*e by ring]

variable (hg : g.IsSimple)

theorem factor_read {t : ℝ} (pos : 0 < t) :
    ∀ᵐ e ∂S.spectrum, traceState B.E.cut (half_pos pos) e =
      (factor t e : ℂ) • Source.seed (S := S) hg hs e := by
  filter_upwards [traceState_ae B.E.cut (half_pos pos),
    UV.source_ae (UV.critical_energy hg hs S.pair.axial S.pair.spectral)] with e a b
  rw [a,Source.seed,b,timeFactor,factor,UV.kernelFour,smul_eq_mul,← Complex.ofReal_mul,
    mul_comm _ (Real.exp _),mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

theorem heat_loss {t : ℝ} (pos : 0 < t) :
    Source.omitted B Q hg hs t =
      ‖lost B Q (traceState B.E.cut (half_pos pos))‖^2 := by
  let x := Source.seed (S := S) hg hs
  let y := traceState B.E.cut (half_pos pos)
  have z : Source.unresolved B Q hg hs = Energy.law B hs (lost B Q x) := rfl
  have d := (integrable B Q x).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have w : Measurable (fun e : ℝ => ENNReal.ofReal ((1+|e|)^8)) := by fun_prop
  have total := mass B Q hs MeasurableSet.univ y
  rw [setIntegral_univ,Energy.total] at total
  rw [Source.omitted,energyRead,Source.restore,z,lost_law,
    integral_withDensity_eq_integral_toReal_smul w (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ d (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans (integral_congr_ae ?_) total
  filter_upwards [density_scale B Q hs x y (factor t) (factor_read B hs hg pos),
    nonnegative B Q hs x] with e eq nn
  rw [eq,factor_sq,ENNReal.toReal_ofReal nn,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,smul_eq_mul,mul_comm]

open UV.Recut (radius radius_positive)
theorem jump_formula (i : ℕ) :
    Tendsto (fun n => S.timeRead (radius i) -
      (S.kernel (positions 0 (approach n) (2*i) (2*i))).re) atTop
      (𝓝 (Source.omitted B Q hg hs (radius i))) := by
  rw [heat_loss B Q hs hg (radius_positive i)]
  have lim := diagonal_jump B Q hs i
  rw [trace_sample] at lim
  exact lim

#print axioms jump_formula

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

