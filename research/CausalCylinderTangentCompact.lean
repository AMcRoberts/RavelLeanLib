import research.CausalCylinderTangentProfile
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverNative.UV (Physical)
open scoped Classical ENNReal
noncomputable section

open Set
variable {ρ : Measure ℝ}
def coord (e : ℝ) : Sym1 :=
  ⟨Real.exp (-max e 0), (neg_nonpos.mpr zero_le_one).trans (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

theorem measurable_coord : Measurable coord :=
  ((show Continuous (fun e : ℝ => Real.exp (-max e 0)) by fun_prop).subtype_mk _).measurable

def tilt (e : ℝ) := ENNReal.ofReal (Real.exp (-e))
theorem tilt_meas : Measurable tilt := by unfold tilt; fun_prop

def compact (c : HasEnergyCutoffs ρ) : FiniteMeasure Sym1 := by
  have : IsFiniteMeasure (ρ.withDensity tilt) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simpa only [tilt,neg_mul,one_mul] using c 1 zero_lt_one
  exact ⟨(ρ.withDensity tilt).map coord,Measure.isFiniteMeasure_map _ _⟩

theorem compact_read (c : HasEnergyCutoffs ρ)
    (f : BoundedContinuousFunction Sym1 ℝ) :
    (∫ x, f x ∂(compact c : Measure Sym1)) =
      ∫ e, Real.exp (-e) * f (coord e) ∂ρ := by
  change (∫ x, f x ∂(ρ.withDensity tilt).map coord) = _
  rw [integral_map measurable_coord.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul tilt_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [tilt,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

def power (n : ℕ) : BoundedContinuousFunction Sym1 ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x : Sym1 => (x:ℝ)^n,continuous_subtype_val.pow n⟩

theorem moments (c : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) (n : ℕ) :
    (∫ x, (x:ℝ)^n ∂(compact c : Measure Sym1)) = energyRead ρ ((n:ℝ)+1) := by
  change (∫ x, power n x ∂(compact c : Measure Sym1)) = _
  rw [compact_read c,energyRead]
  have pos : ∀ᵐ e ∂ρ, 0 ≤ e := by
    rw [ae_iff, show {e : ℝ | ¬ 0 ≤ e} = Iio 0 from Set.ext fun _ => not_le]
    exact hn
  apply integral_congr_ae
  filter_upwards [pos] with e he
  change Real.exp (-e) * (Real.exp (-max e 0))^n = _
  rw [max_eq_left he,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

theorem compact_mass (c : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) :
    ((compact c).mass : ℝ) = energyRead ρ 1 := by
  have e := moments c hn 0
  simp only [pow_zero,integral_const,smul_eq_mul,mul_one,
    Nat.cast_zero,zero_add] at e
  exact e

theorem compact_limit {U : Ultrafilter ℝ} (μ : ℝ → Measure ℝ)
    (c : ∀ r, HasEnergyCutoffs (μ r)) (hn : ∀ r, μ r (Iio 0) = 0)
    (cut : HasEnergyCutoffs ρ) (zero : ρ (Iio 0) = 0)
    (lim : ∀ t : ℝ, 0 < t → Tendsto (fun r => energyRead (μ r) t)
      (U : Filter ℝ) (𝓝 (energyRead ρ t))) :
    Tendsto (fun r => compact (c r)) (U : Filter ℝ) (𝓝 (compact cut)) := by
  let C := (compact cut).mass + 1
  have bound : ∀ᶠ r in (U : Filter ℝ), (compact (c r)).mass ≤ C := by
    have last := lim 1 one_pos
    rw [← compact_mass cut zero] at last
    filter_upwards [last.eventually (gt_mem_nhds (lt_add_one _))] with r h
    change (compact (c r)).mass ≤ (compact cut).mass + 1
    exact_mod_cast (show ((compact (c r)).mass:ℝ) ≤ ((compact cut).mass:ℝ)+1 by
      rw [compact_mass _ (hn r)]; exact h.le)
  obtain ⟨ν,_,h⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace
    (E := Sym1) C).ultrafilter_le_nhds
      (U.map (fun r => compact (c r))) (by
        rw [le_principal_iff]
        exact bound)
  have seq : Tendsto (fun r => compact (c r)) (U : Filter ℝ) (𝓝 ν) := h
  have eq : (ν : Measure Sym1) = (compact cut : Measure Sym1) := by
    apply measure_eq_of_moments
    intro n
    rw [moments cut zero]
    have hit := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp seq (power n)
    exact tendsto_nhds_unique hit ((lim _ (by positivity : 0 < (n:ℝ)+1)).congr
      fun r => (moments (c r) (hn r) n).symm)
  have same : ν = compact cut := Subtype.ext eq
  rw [← same]; exact seq

def ramp (s t : ℝ) : BoundedContinuousFunction Sym1 ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : Sym1 => max 0 (min 1 (((x:ℝ) - Real.exp (-t)) /
        (Real.exp (-s) - Real.exp (-t))) ) / max (Real.exp (-t)) (x:ℝ),
      Continuous.div (continuous_const.max (continuous_const.min
        ((continuous_subtype_val.sub continuous_const).div_const _)))
        (continuous_const.max continuous_subtype_val)
        (fun _ => (lt_max_of_lt_left (Real.exp_pos _)).ne')⟩

def oneBelow (t e : ℝ) := (Iic t).indicator (fun _ => (1:ℝ)) e

theorem ramp_order {s t e : ℝ} (lt : s < t) (ep : 0 ≤ e) :
    oneBelow s e ≤ Real.exp (-e) * ramp s t (coord e) ∧
      Real.exp (-e) * ramp s t (coord e) ≤ oneBelow t e := by
  let x := Real.exp (-e)
  let a := Real.exp (-s)
  let b := Real.exp (-t)
  have xp : 0 < x := Real.exp_pos _
  have ba : b < a := Real.exp_lt_exp.mpr (neg_lt_neg lt)
  have den := sub_pos.mpr ba
  have val : (coord e : ℝ) = x := by simp [coord,x,max_eq_left ep]
  unfold oneBelow
  change _ ≤ x * (max 0 (min 1 (((coord e : ℝ)-b)/(a-b))) / max b (coord e : ℝ)) ∧
    x * (max 0 (min 1 (((coord e : ℝ)-b)/(a-b))) / max b (coord e : ℝ)) ≤ _
  rw [val]
  by_cases et : e ≤ t
  · have bx : b ≤ x := Real.exp_le_exp.mpr (neg_le_neg et)
    rw [max_eq_right bx,mul_div_cancel₀ _ xp.ne',indicator_of_mem (mem_Iic.mpr et)]
    refine ⟨?_,max_le zero_le_one (min_le_left _ _)⟩
    by_cases es : e ≤ s
    · have ax : a ≤ x := Real.exp_le_exp.mpr (neg_le_neg es)
      have le := (one_le_div den).mpr (sub_le_sub_right ax b)
      rw [indicator_of_mem (mem_Iic.mpr es),min_eq_left le,max_eq_right zero_le_one]
    rw [indicator_of_notMem (mt mem_Iic.mp es)]
    exact le_max_left _ _
  have xb : x ≤ b := Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge et))
  have low := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xb) den.le
  rw [max_eq_left ((min_le_right _ _).trans low),zero_div,mul_zero,
    indicator_of_notMem (mt mem_Iic.mp et),indicator_of_notMem
      (mt mem_Iic.mp (fun h => et (h.trans lt.le)))]
  exact ⟨le_rfl,le_rfl⟩

theorem below_integrable (c : HasEnergyCutoffs ρ) (t : ℝ) : Integrable (oneBelow t) ρ := by
  refine ((energyRead_integrable c one_pos).const_mul (Real.exp t)).mono'
    (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable ?_
  filter_upwards with e
  unfold oneBelow
  rw [← Real.exp_add,neg_one_mul]
  by_cases he : e ≤ t
  · rw [indicator_of_mem (mem_Iic.mpr he),norm_one]
    exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr he)
  rw [indicator_of_notMem (mt mem_Iic.mp he),norm_zero]
  exact (Real.exp_pos _).le

theorem sandwich (c : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) {s t : ℝ} (lt : s < t) :
    ρ.real (Iic s) ≤ (∫ x, ramp s t x ∂(compact c : Measure Sym1)) ∧
    (∫ x, ramp s t x ∂(compact c : Measure Sym1)) ≤ ρ.real (Iic t) := by
  have mass (a : ℝ) : ∫ e, oneBelow a e ∂ρ = ρ.real (Iic a) := by
    unfold oneBelow
    rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one]
  let f := fun e => Real.exp (-e) * ramp s t (coord e)
  have order : ∀ᵐ e ∂ρ, oneBelow s e ≤ f e ∧ f e ≤ oneBelow t e := by
    have pos : ∀ᵐ e ∂ρ, 0 ≤ e := by rw [ae_iff]; simpa only [not_le] using! hn
    exact pos.mono fun e h => ramp_order lt h
  have int : Integrable f ρ := by
    refine (below_integrable c t).mono' ((by fun_prop : Measurable fun e : ℝ =>
      Real.exp (-e)).mul ((ramp s t).continuous.measurable.comp measurable_coord)).aestronglyMeasurable ?_
    filter_upwards [order] with e h
    rw [Real.norm_of_nonneg ((indicator_nonneg (fun _ _ => zero_le_one) e).trans h.1)]
    exact h.2
  rw [compact_read c,← mass,← mass]
  exact ⟨integral_mono_ae (below_integrable c s) int (order.mono fun _ h => h.1),
    integral_mono_ae int (below_integrable c t) (order.mono fun _ h => h.2)⟩

#print axioms compact_limit
#print axioms sandwich

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

