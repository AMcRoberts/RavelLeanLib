import research.CausalCylinderTangentCompact
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverNative.UV (Physical)
open scoped Classical ENNReal
noncomputable section

open Set
variable {ρ ν : Measure ℝ} {U : Ultrafilter ℝ} {a : ℝ}

def window (ρ : Measure ℝ) (r : ℝ) : Measure ℝ :=
  if 0 < r then ENNReal.ofReal (zoomWeight r) • ρ.map (fun x => r*x) else 0

theorem window_cut (c : HasEnergyCutoffs ρ) (r : ℝ) : HasEnergyCutoffs (window ρ r) := by
  intro t tp
  rw [window]
  split
  next rp =>
    rw [lintegral_smul_measure,lintegral_map (by fun_prop) (by fun_prop)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    simpa only [neg_mul,mul_assoc] using c (t*r) (mul_pos tp rp)
  simp

theorem window_zero (h : ρ (Iio 0) = 0) (r : ℝ) : window ρ r (Iio 0) = 0 := by
  rw [window]
  split
  next rp =>
    have eq : (fun x => r*x) ⁻¹' Iio 0 = Iio 0 := by
      ext x
      change r*x < 0 ↔ x < 0
      exact ⟨fun lt => lt_of_not_ge fun ge => lt.not_ge (mul_nonneg rp.le ge),
        mul_neg_of_pos_of_neg rp⟩
    rw [Measure.smul_apply,Measure.map_apply (by fun_prop) measurableSet_Iio,eq,h,smul_zero]
  simp

theorem window_read {r : ℝ} (rp : 0 < r) (t : ℝ) :
    energyRead (window ρ r) t = UV.blowup (energyRead ρ) t r := by
  rw [energyRead,window,if_pos rp,integral_smul_measure,ENNReal.toReal_ofReal
      (show 0 ≤ zoomWeight r by unfold zoomWeight; positivity),
    integral_map (by fun_prop) (by fun_prop),smul_eq_mul,UV.blowup,energyRead]
  simp only [neg_mul,mul_assoc]

theorem window_below {r : ℝ} (rp : 0 < r) (x : ℝ) :
    (window ρ r).real (Iic x) = zoomWeight r * ρ.real (Iic (x/r)) := by
  have eq : (fun y => r*y) ⁻¹' Iic x = Iic (x/r) := by
    ext y
    exact (le_div_iff₀' rp).symm
  rw [Measure.real,window,if_pos rp,Measure.smul_apply,
    Measure.map_apply (by fun_prop) measurableSet_Iic,eq,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ zoomWeight r by unfold zoomWeight; positivity)]
  rfl

variable (c : HasEnergyCutoffs ρ) (zero : ρ (Iio 0) = 0)
    (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) (h : Physical (energyRead ρ) U ν)

include fine zero in
theorem weak :
    Tendsto (fun r => compact (window_cut c r)) (U : Filter ℝ) (𝓝 (compact h.2.2.1)) := by
  apply compact_limit _ _ (window_zero zero) _ h.2.1
  intro t tp
  refine (h.2.2.2.2 t tp).congr' ?_
  filter_upwards [fine self_mem_nhdsWithin] with r rp
  exact (window_read (show 0 < r from rp) t).symm

def count (ρ : Measure ℝ) (r : ℝ) := zoomWeight r * ρ.real (Iic r⁻¹)

include c zero fine h in
theorem sharp (ap : 0 < a) (exactLaw : ν = profile a) :
    Tendsto (count ρ) (U : Filter ℝ) (𝓝 (a/40320)) := by
  have limit := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (weak c zero fine h)
  have mass {x : ℝ} (xp : 0 < x) : ν.real (Iic x) = a*x^8/40320 :=
    exactLaw.symm ▸ cumulative ap xp.le
  have cont : Continuous (fun x : ℝ => a*x^8/40320) := by fun_prop
  have atOne := cont.tendsto 1
  rw [one_pow,mul_one] at atOne
  apply tendsto_order.mpr
  constructor
  · intro b low
    have left : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨x,hx,lt⟩ := (left.and
      ((atOne.eventually (lt_mem_nhds low)).filter_mono nhdsWithin_le_nhds)).exists
    have hit := (mass hx.1).symm.trans_le (sandwich h.2.2.1 h.2.1 hx.2).1
    filter_upwards [fine self_mem_nhdsWithin,
      (limit (ramp x 1)).eventually (lt_mem_nhds (lt.trans_le hit))] with r rp k
    have q := k.trans_le (sandwich (window_cut c r) (window_zero zero r) hx.2).2
    rwa [window_below (show 0 < r from rp),one_div] at q
  intro b high
  have right : ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Ioi 1 := self_mem_nhdsWithin
  obtain ⟨x,hx,lt⟩ := (right.and
    ((atOne.eventually (gt_mem_nhds high)).filter_mono nhdsWithin_le_nhds)).exists
  change 1 < x at hx
  have hit := (sandwich h.2.2.1 h.2.1 hx).2.trans_eq (mass (zero_lt_one.trans hx))
  filter_upwards [fine self_mem_nhdsWithin,
    (limit (ramp 1 x)).eventually (gt_mem_nhds (hit.trans_lt lt))] with r rp k
  have q := (sandwich (window_cut c r) (window_zero zero r) hx).1.trans_lt k
  rwa [window_below (show 0 < r from rp),one_div] at q


theorem scaled_count (lim : Tendsto (count ρ) (𝓝[>] 0) (𝓝 (a/40320)))
    {x : ℝ} (xp : 0 < x) :
    Tendsto (fun r => (window ρ r).real (Iic x)) (𝓝[>] 0) (𝓝 (a*x^8/40320)) := by
  have scale : Tendsto (fun r => x⁻¹*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have id : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using id.const_mul x⁻¹
    filter_upwards [self_mem_nhdsWithin] with r rp
    exact mul_pos (inv_pos.mpr xp) (show 0 < r from rp)
  have h := (UV.zoom_ratio (inv_pos.mpr xp)).mul (lim.comp scale)
  rw [inv_pow,one_div,inv_inv,show x^8*(a/40320) = a*x^8/40320 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,scale.eventually (Ioo_mem_nhdsGT zero_lt_one)] with r rp a
  have nz := (zoomWeight_pos a.1 a.2).ne'
  rw [window_below (show 0 < r from rp),Function.comp_apply,count,
    ← mul_assoc,div_mul_cancel₀ _ nz,mul_inv_rev,inv_inv,div_eq_mul_inv,mul_comm x]

include c zero fine h in
theorem from_counts (lim : Tendsto (count ρ) (𝓝[>] 0) (𝓝 (a/40320))) :
    ν.real (Iic 1) = a/40320 := by
  have limit := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (weak c zero fine h)
  have cont : Continuous (fun x : ℝ => a*x^8/40320) := by fun_prop
  have atOne := cont.tendsto 1
  rw [one_pow,mul_one] at atOne
  apply le_antisymm
  · apply ge_of_tendsto (atOne.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    have lt : 1 < x := hx
    refine (sandwich h.2.2.1 h.2.1 lt).1.trans ?_
    exact le_of_tendsto_of_tendsto (limit (ramp 1 x))
      ((scaled_count lim (zero_lt_one.trans lt)).mono_left fine)
      (Eventually.of_forall fun r => (sandwich (window_cut c r) (window_zero zero r) lt).2)
  apply le_of_tendsto (atOne.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with x hx
  refine le_trans ?_ (sandwich h.2.2.1 h.2.1 hx.2).2
  exact le_of_tendsto_of_tendsto ((scaled_count lim hx.1).mono_left fine)
    (limit (ramp x 1)) (Eventually.of_forall fun r =>
      (sandwich (window_cut c r) (window_zero zero r) hx.2).1)

include c zero in
theorem sharp_iff (ap : 0 < a) (all : HasLimits (energyRead ρ)) :
    UVRead (energyRead ρ) a ↔ Tendsto (count ρ) (𝓝[>] 0) (𝓝 (a/40320)) := by
  rw [criterion ap all]
  constructor
  · intro mass
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro V lt
    obtain ⟨τ,law⟩ := all V lt
    exact sharp c zero lt law ap (unit_identifies ap all mass lt law)
  rintro lim τ ⟨V,lt,law⟩
  exact from_counts c zero lt law lim

#print axioms sharp_iff

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

