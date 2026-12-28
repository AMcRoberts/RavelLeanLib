import research.CausalCylinderSharedTangent
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverNative.UV (Physical)
open scoped Classical ENNReal
noncomputable section

def profile (a : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0:ℝ))).withDensity
    (fun e => ENNReal.ofReal (a / 5040 * e^7))

theorem supported (a : ℝ) : profile a (Set.Iio 0) = 0 := by
  rw [profile,withDensity_apply _ measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi,Set.Ioo_self,Measure.restrict_empty]
  simp

variable {a : ℝ} (pos : 0 < a)

include pos in
theorem laplace {t : ℝ} (tp : 0 < t) : energyRead (profile a) t = a / t^8 := by
  have gamma : Real.Gamma 8 = 5040 := by
    norm_num [Nat.factorial]
  have base : (∫ e : ℝ in Set.Ioi 0, e^7 * Real.exp (-(t*e))) = (1/t)^8 * 5040 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 8) (by norm_num) tp
    rw [gamma,show (8:ℝ)-1=7 by norm_num] at h
    simpa only [Real.rpow_ofNat] using h
  rw [energyRead,profile,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ e : ℝ in Set.Ioi 0, a/5040 * (e^7 * Real.exp (-(t*e))) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with e he
      change 0 < e at he
      rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_assoc,neg_mul]
    _ = _ := by rw [integral_const_mul,base,div_pow,one_pow];ring

include pos in
theorem cut : HasEnergyCutoffs (profile a) := by
  intro t tp
  have ok : Integrable (fun e : ℝ => Real.exp (-t * e)) (profile a) := by
    by_contra miss
    have h := laplace pos tp
    rw [energyRead,integral_undef miss] at h
    exact (div_pos pos (pow_pos tp 8)).ne h
  rw [← ofReal_integral_eq_lintegral_ofReal ok (Eventually.of_forall fun _ => Real.exp_nonneg _)]
  exact ENNReal.ofReal_lt_top

include pos in
theorem cumulative {x : ℝ} (xp : 0 ≤ x) :
    (profile a).real (Set.Iic x) = a * x^8 / 40320 := by
  have h : IntegrableOn (fun e : ℝ => a/5040 * e^7) (Set.Ioc 0 x) volume :=
    (show Continuous (fun e : ℝ => a/5040 * e^7) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [Measure.real,profile,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,Set.inter_comm,Set.Ioi_inter_Iic]
  have nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 x)] fun e : ℝ => a/5040 * e^7 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with e he
    have := he.1
    change 0 ≤ a/5040 * e^7
    positivity
  rw [← integral_eq_lintegral_of_nonneg_ae nn h.aestronglyMeasurable,integral_const_mul,
    ← intervalIntegral.integral_of_le xp,integral_pow]
  norm_num
  ring

theorem limit_iff {G : ℝ → ℝ} {U : Ultrafilter ℝ} {μ : Measure ℝ} (ap : 0 < a)
    (h : Physical G U μ) :
    μ = profile a ↔ ∀ t : ℝ, 0 < t → energyRead μ t = a/t^8 := by
  refine ⟨fun eq t tp => eq.symm ▸ laplace ap tp,fun law => ?_⟩
  apply CloverSplit.energy_ext h.2.2.1 (cut ap) h.2.1 (supported a)
  intro n
  have p : 0 < (n:ℝ)+1 := by positivity
  exact (law _ p).trans (laplace ap p).symm


def rescale (μ : Measure ℝ) (t : ℝ) :=
  ENNReal.ofReal (t^8) • μ.map (fun x => t*x)

variable {μ : Measure ℝ} {t : ℝ}

theorem rescale_read (tp : 0 < t) {s : ℝ} (_sp : 0 < s) :
    energyRead (rescale μ t) s = t^8 * energyRead μ (s*t) := by
  rw [energyRead,rescale,integral_smul_measure,ENNReal.toReal_ofReal (pow_pos tp 8).le,
    integral_map (by fun_prop) (by fun_prop),smul_eq_mul,energyRead]
  simp only [neg_mul,mul_assoc]

theorem rescale_cut (tp : 0 < t) (c : HasEnergyCutoffs μ) : HasEnergyCutoffs (rescale μ t) := by
  intro s sp
  rw [rescale,lintegral_smul_measure,lintegral_map (by fun_prop) (by fun_prop)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  simpa only [neg_mul,mul_assoc] using c (s*t) (mul_pos sp tp)

theorem rescale_support (tp : 0 < t) (zero : μ (Set.Iio 0) = 0) :
    rescale μ t (Set.Iio 0) = 0 := by
  have h : (fun x => t*x) ⁻¹' Set.Iio 0 = Set.Iio 0 := by
    ext x
    change t*x < 0 ↔ x < 0
    constructor
    · intro lt
      exact lt_of_not_ge fun ge => lt.not_ge (mul_nonneg tp.le ge)
    exact mul_neg_of_pos_of_neg tp
  rw [rescale,Measure.smul_apply,Measure.map_apply (by fun_prop) measurableSet_Iio,h,zero,smul_zero]

theorem rescale_mass (tp : 0 < t) :
    (rescale μ t).real (Set.Iic 1) = t^8 * μ.real (Set.Iic t⁻¹) := by
  have h : (fun x => t*x) ⁻¹' Set.Iic 1 = Set.Iic t⁻¹ := by
    ext x
    change t*x ≤ 1 ↔ x ≤ t⁻¹
    rw [← le_div_iff₀' tp,one_div]
  rw [Measure.real,rescale,Measure.smul_apply,Measure.map_apply (by fun_prop) measurableSet_Iic,
    h,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos tp 8).le]
  rfl

variable {G : ℝ → ℝ} {U : Ultrafilter ℝ}

theorem scaled_fine (tp : 0 < t) (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) :
    (U.map (fun r => t*r) : Filter ℝ) ≤ 𝓝[>] 0 := by
  have z : Tendsto (fun r : ℝ => r) (U : Filter ℝ) (𝓝 0) :=
    tendsto_id.mono_left (fine.trans nhdsWithin_le_nhds)
  have lim := z.const_mul t
  rw [mul_zero] at lim
  exact (show Tendsto (fun r => t*r) (U : Filter ℝ) (𝓝[>] 0) from
    tendsto_nhdsWithin_iff.mpr ⟨lim,by
      filter_upwards [fine self_mem_nhdsWithin] with r hr
      exact mul_pos tp (show 0 < r from hr)⟩)

theorem rescale_unique (tp : 0 < t) (fine : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (h : Physical G U μ) {ν : Measure ℝ} (k : Physical G (U.map (fun r => t*r)) ν) :
    ν = rescale μ t := by
  apply CloverSplit.energy_ext k.2.2.1 (rescale_cut tp h.2.2.1) k.2.1 (rescale_support tp h.2.1)
  intro n
  let s := (n:ℝ)+1
  have sp : 0 < s := by unfold s; positivity
  have lim := k.2.2.2.2 s sp
  change Tendsto _ (Filter.map (fun r => t*r) (U : Filter ℝ)) _ at lim
  rw [tendsto_map'_iff] at lim
  have ratio := (UV.zoom_ratio tp).mono_left fine
  have den := ratio.inv₀ (one_div_ne_zero (pow_pos tp 8).ne')
  rw [one_div,inv_inv] at den
  rw [rescale_read tp sp]
  refine tendsto_nhds_unique lim ((den.mul (h.2.2.2.2 (s*t) (mul_pos sp tp))).congr' ?_)
  filter_upwards [fine (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1))] with r hr
  simp only [UV.blowup,Function.comp_apply]
  rw [inv_div,← mul_assoc,div_mul_cancel₀ _ (zoomWeight_pos hr.1 hr.2).ne',
    mul_assoc]


theorem profile_finite (a x : ℝ) : profile a (Set.Iic x) ≠ ∞ := by
  have h : IntegrableOn (fun e : ℝ => a/5040 * e^7) (Set.Ioc 0 x) volume :=
    (show Continuous (fun e : ℝ => a/5040 * e^7) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [profile,withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm,Set.Ioi_inter_Iic]
  refine ne_of_lt ((lintegral_mono (fun e => ENNReal.ofReal_le_ofReal (le_abs_self (a/5040 * e^7)))).trans_lt ?_)
  have eq := ofReal_integral_eq_lintegral_ofReal h.abs (Eventually.of_forall fun e => abs_nonneg _)
  rw [← eq]
  exact ENNReal.ofReal_lt_top

theorem left_finite (h : Physical G U μ) (x : ℝ) : μ (Set.Iic x) ≠ ∞ := by
  have : IsFiniteMeasureOnCompacts μ := h.1
  have sub : Set.Iic x ⊆ Set.Iio (0:ℝ) ∪ Set.Icc 0 x :=
    fun y hy => (lt_or_ge y 0).imp_right fun le => ⟨le,hy⟩
  refine (lt_of_le_of_lt ((measure_mono sub).trans (measure_union_le _ _)) ?_).ne
  rw [h.2.1,zero_add]
  exact measure_Icc_lt_top

theorem identify (h : Physical G U μ) (ap : 0 < a)
    (mass : ∀ x : ℝ, 0 < x → μ.real (Set.Iic x) = a*x^8/40320) :
    μ = profile a := by
  have all (x : ℝ) : μ (Set.Iic x) = profile a (Set.Iic x) := by
    rw [← ofReal_measureReal (left_finite h x),← ofReal_measureReal (profile_finite a x)]
    apply congrArg
    rcases lt_trichotomy x 0 with neg|eq|positive
    · have sub : Set.Iic x ⊆ Set.Iio (0:ℝ) := fun _ le => lt_of_le_of_lt le neg
      rw [Measure.real,Measure.real,measure_mono_null sub h.2.1,measure_mono_null sub (supported a)]
    · subst x
      rw [cumulative ap le_rfl,zero_pow (by decide : 8 ≠ 0),mul_zero,zero_div]
      apply le_antisymm _ ENNReal.toReal_nonneg
      have lim : Tendsto (fun x : ℝ => a*x^8/40320) (𝓝[>] 0) (𝓝 0) := by
        have c : Continuous (fun x : ℝ => a*x^8/40320) := by fun_prop
        simpa using (c.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
      apply ge_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← mass t ht]
      exact measureReal_mono (Set.Iic_subset_Iic.mpr (le_of_lt ht)) (left_finite h _)
    rw [mass x positive,cumulative ap positive.le]
  apply Measure.ext_of_Ioc' μ _ (fun _ _ _ => measure_ne_top_of_subset Set.Ioc_subset_Iic_self
    (left_finite h _))
  intro x y xy
  rw [← Set.Iic_sdiff_Iic,measure_sdiff (Set.Iic_subset_Iic.mpr xy.le)
    measurableSet_Iic.nullMeasurableSet (left_finite h x),
    measure_sdiff (Set.Iic_subset_Iic.mpr xy.le) measurableSet_Iic.nullMeasurableSet
      (profile_finite a x),all x,all y]

def UnitMass (G : ℝ → ℝ) (a : ℝ) :=
  ∀ ν : Measure ℝ, UV.LimitMeasure G ν → ν.real (Set.Iic 1) = a / 40320

def HasLimits (G : ℝ → ℝ) :=
  ∀ V : Ultrafilter ℝ, (V : Filter ℝ) ≤ 𝓝[>] 0 → ∃ ν, Physical G V ν

theorem unit_identifies (ap : 0 < a) (all : HasLimits G) (mass : UnitMass G a)
    (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) (h : Physical G U μ) :
    μ = profile a := by
  apply identify h ap
  intro x xp
  have tp := inv_pos.mpr xp
  have f := scaled_fine tp fine
  obtain ⟨ν,k⟩ := all _ f
  have e := mass ν ⟨_,f,k⟩
  rw [rescale_unique tp fine h k,rescale_mass tp,inv_inv,inv_pow,inv_mul_eq_div] at e
  exact ((div_eq_iff (pow_pos xp 8).ne').mp e).trans (by ring)

theorem criterion (ap : 0 < a) (all : HasLimits G) :
    UVRead G a ↔ UnitMass G a := by
  constructor
  · rintro lim ν ⟨V,fine,h⟩
    have eq := (limit_iff ap h).mpr fun t tp =>
      tendsto_nhds_unique (h.2.2.2.2 t tp) ((uv_dilate lim tp).mono_left fine)
    rw [eq,cumulative ap zero_le_one,one_pow,mul_one]
  intro mass
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro V fine
  obtain ⟨ν,h⟩ := all V fine
  have lim := h.2.2.2.2 1 one_pos
  rw [unit_identifies ap all mass fine h,laplace ap one_pos,one_pow,div_one] at lim
  exact lim.congr fun r => by simp only [UV.blowup,one_mul]

#print axioms criterion
#print axioms unit_identifies

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

