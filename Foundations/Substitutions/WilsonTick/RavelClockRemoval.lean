import Foundations.Substitutions.WilsonTick.RavelClockDensity

/-! # Exact removal of the clock weight on temporally separated tests -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def apartTime (t : WilsonFamily.SeparatedTest 2) : Prop :=
  ∀ x ∈ tsupport t, 0 < clockDistance x

def openClock (x : Points 2) : ℂ := (((min traceRadius (clockDistance x/2))^8 : ℝ) : ℂ)

theorem openClock_cont : Continuous openClock :=
  Complex.continuous_ofReal.comp ((continuous_const.min (clock_continuous.div_const _)).pow _)

theorem clockWeight_cont (p : ℕ) : Continuous (clockWeight p) :=
  Complex.continuous_ofReal.comp ((radius_continuous p).pow _)

theorem clockWeight_ne {p : ℕ} {t : WilsonFamily.SeparatedTest 2}
    (ht : apartTime t) (hp : (criticalFamily g slope).suitable p t)
    (x : Points 2) (hx : x ∈ tsupport t) : clockWeight p x ≠ 0 := by
  have b (i : Fin 2) : -((p:ℝ)+1) < x i timeAxis ∧ x i timeAxis < (p:ℝ)+1 := by
    have h := hp hx i timeAxis
    have eq : (((criticalFamily g slope).period p).val:ℝ)/2 = (p:ℝ)+1 := by
      change ((2*p+2:ℕ):ℝ)/2 = _
      push_cast
      ring
    rwa [eq] at h
  have u : clockDistance x < 2*((p:ℝ)+1) :=
    abs_lt.mpr ⟨by linarith [b 0,b 1],by linarith [b 0,b 1]⟩
  have r : 0 < clockRadius p x := lt_min radius_pos
    (half_pos (lt_min (ht x hx) (sub_pos.mpr u)))
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ r.ne')

theorem openClock_ne {t : WilsonFamily.SeparatedTest 2} (ht : apartTime t)
    (x : Points 2) (hx : x ∈ tsupport t) : openClock x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (lt_min radius_pos (half_pos (ht x hx))).ne')

def dividedTest (t : WilsonFamily.SeparatedTest 2) (w : Points 2 → ℂ) (cw : Continuous w)
    (nz : ∀ x ∈ tsupport t, w x ≠ 0) : PairTest where
  toFun x := t x / w x
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ tsupport t
    · exact t.continuous.continuousAt.div cw.continuousAt (nz x h)
    · have e : (fun y => t y / w y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport t).isOpen_compl.mem_nhds h] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy,zero_div]
      exact continuousAt_const.congr e.symm
  hasCompactSupport' := by
    apply HasCompactSupport.intro t.hasCompactSupport.isCompact
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_div]

theorem divided_box (t : WilsonFamily.SeparatedTest 2) (w : Points 2 → ℂ) (cw : Continuous w)
    (nz : ∀ x ∈ tsupport t, w x ≠ 0) {p : ℕ} (hp : (criticalFamily g slope).suitable p t) :
    inBox p (dividedTest t w cw nz) := by
  have sub : tsupport (dividedTest t w cw nz) ⊆ tsupport t := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    apply hx
    change t x / w x = 0
    rw [image_eq_zero_of_notMem_tsupport h,zero_div]
  intro x hx i d
  have e := hp (sub hx) i d
  have eq : (((criticalFamily g slope).period p).val:ℝ)/2 = (p:ℝ)+1 := by
    change ((2*p+2:ℕ):ℝ)/2 = _
    push_cast
    ring
  rwa [eq] at e

theorem clock_smear_exact {p : ℕ} (N : ℕ) {t : WilsonFamily.SeparatedTest 2}
    (ht : apartTime t) (hp : (criticalFamily g slope).suitable p t) :
    clockSmear g slope N p
      (dividedTest t _ (clockWeight_cont p) (clockWeight_ne ht hp)) =
    (criticalFamily g slope).smear N p traceLabels t := by
  let C := criticalFamily g slope
  unfold clockSmear kernelSmear clockKernel WilsonFamily.smear
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  let y := pairPlace C N p x
  change t y / clockWeight p y * (clockWeight p y * _) = t y * _
  by_cases h : y ∈ tsupport t
  · rw [← mul_assoc,div_mul_cancel₀ _ (clockWeight_ne ht hp _ h)]
  · rw [image_eq_zero_of_notMem_tsupport h,zero_div,zero_mul,zero_mul]

theorem clock_eventually_open (t : WilsonFamily.SeparatedTest 2) (ht : apartTime t)
    {p : ℕ → ℕ} (hp : StrictMono p) :
    ∀ᶠ j in atTop, ∀ h : (criticalFamily g slope).suitable (p j) t,
      dividedTest t _ (clockWeight_cont (p j)) (clockWeight_ne ht h) =
        dividedTest t _ openClock_cont (openClock_ne ht) := by
  obtain ⟨B,b⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    clock_continuous.continuousOn
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop).eventually_gt_atTop B]
    with j hj h
  change B < (p j:ℝ) at hj
  ext x
  change t x / clockWeight (p j) x = t x / openClock x
  by_cases hx : x ∈ tsupport t
  · have u := (le_abs_self _).trans (show |clockDistance x| ≤ B from b x hx)
    rw [clockWeight,clockRadius,min_eq_left
      (show clockDistance x ≤ 2*((p j:ℝ)+1)-clockDistance x by linarith)]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_div,zero_div]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clock_smear_exact
#print axioms Foundations.Substitutions.WilsonTick.clock_eventually_open
