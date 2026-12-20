import Foundations.Substitutions.WilsonTick.RavelTraceRatio
import Foundations.Substitutions.WilsonTick.RavelClockSeam

/-! # Excluding concentration on the equal-time plane after four-axis normalization -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {p : ℕ}

def dampPair (t : PairTest) (p k : ℕ) : PairTest where
  toFun x := t x / ((1 + (k:ℝ)*clockRadius p x^8 : ℝ) : ℂ)
  continuous_toFun := t.continuous.div (Complex.continuous_ofReal.comp
    (continuous_const.add ((radius_continuous p).pow 8 |>.const_mul _)))
    (fun _ => Complex.ofReal_ne_zero.mpr (by positivity))
  hasCompactSupport' := by
    apply HasCompactSupport.intro t.hasCompactSupport.isCompact
    intro x h
    simp [image_eq_zero_of_notMem_tsupport h]

def outgoingPair (t : PairTest) (p k : ℕ) : PairTest where
  toFun x := (k:ℂ) * (boxWeight p x : ℂ) * dampPair t p k x
  continuous_toFun := (continuous_const.mul
    (Complex.continuous_ofReal.comp (boxWeight_cont p))).mul (dampPair t p k).continuous
  hasCompactSupport' := by
    apply HasCompactSupport.intro (dampPair t p k).hasCompactSupport.isCompact
    intro x h
    simp [image_eq_zero_of_notMem_tsupport h]

theorem damp_box {t : PairTest} (hp : inBox p t) (k : ℕ) :
    inBox p (dampPair t p k) ∧ inBox p (outgoingPair t p k) := by
  have a : tsupport (dampPair t p k) ⊆ tsupport t := by
    apply closure_minimal _ (isClosed_tsupport t)
    intro x hx
    by_contra e
    apply hx
    simp [dampPair,image_eq_zero_of_notMem_tsupport e]
  have b : tsupport (outgoingPair t p k) ⊆ tsupport (dampPair t p k) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra e
    apply hx
    simp [outgoingPair,image_eq_zero_of_notMem_tsupport e]
  exact ⟨fun x h => hp x (a h),fun x h => hp x (a (b h))⟩

theorem damp_limit {t : PairTest} (hp : inBox p t) :
    Tendsto (fun k => ‖∫ x, ((‖dampPair t p k x‖ : ℝ) : ℂ)‖) atTop (𝓝 0) := by
  have a : Tendsto (fun k => ∫ x, ((‖dampPair t p k x‖ : ℝ) : ℂ)) atTop
      (𝓝 (∫ _ : Points 2, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖t x‖) ?_ ?_
      (t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport).norm ?_
    · exact Eventually.of_forall fun k =>
        (Complex.continuous_ofReal.comp (dampPair t p k).continuous.norm).aestronglyMeasurable
    · refine Eventually.of_forall fun k => Eventually.of_forall fun x => ?_
      rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
      change ‖t x / ((1+(k:ℝ)*clockRadius p x^8 : ℝ):ℂ)‖ ≤ _
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right (by positivity))
    filter_upwards [openClock_nonzero_ae] with x h
    by_cases hx : x ∈ tsupport t
    · have nz : clockWeight p x ≠ 0 := by
        rw [clock_split]
        exact mul_ne_zero h (seam_ne hp x hx)
      have pos : 0 < clockRadius p x^8 := lt_of_le_of_ne (by positivity)
        (by intro e; exact nz (by rw [clockWeight,← e,Complex.ofReal_zero]))
      have d := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const pos
      have l := tendsto_atTop_add_const_left _ 1 d
      have v := (tendsto_const_nhds (x := ‖t x‖)).div_atTop l
      rw [← Complex.ofReal_zero]
      refine (Complex.continuous_ofReal.tendsto _ |>.comp v).congr fun k => ?_
      change _ = (↑‖t x / ((1+(k:ℝ)*clockRadius p x^8 : ℝ):ℂ)‖ : ℂ)
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      rfl
    · simp [dampPair,image_eq_zero_of_notMem_tsupport hx]
  simpa using a.norm

theorem damp_identity (g : GaugeGroup) (slope : ℝ) (N p k : ℕ) (t : PairTest) :
    let A := boxPair g slope (balancedZ g slope)
    kernelSmear A N p t = kernelSmear A N p (dampPair t p k) +
      (pairRatio g slope N:ℂ) * clockSmear g slope N p (outgoingPair t p k) := by
  intro A
  unfold clockSmear kernelSmear
  dsimp only
  rw [mul_left_comm (pairRatio g slope N:ℂ),← mul_add]
  congr 1
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  let y := pairPlace (criticalFamily g slope) N p x
  let V := (criticalFamily g slope).finiteMoment N p traceLabels x
  have e : A N p x = (boxWeight p y:ℂ) * ((pairRatio g slope N:ℂ)*V) :=
    congrArg ((boxWeight p y:ℂ) * ·) (ratio_moment (g := g) (slope := slope) (N := N) (p := p) x)
  rw [e]
  let d := 1 + (k:ℝ) * clockRadius p y^8
  have dn : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold d; positivity)
  change t y * _ = (t y/(d:ℂ)) * _ + (pairRatio g slope N:ℂ) *
    ((k:ℂ)*(boxWeight p y:ℂ)*(t y/(d:ℂ)) * (clockWeight p y * V))
  field_simp
  unfold d clockWeight
  push_cast
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.damp_identity
#print axioms Foundations.Substitutions.WilsonTick.damp_limit
