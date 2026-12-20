import Foundations.Substitutions.WilsonTick.RavelClockRemoval

/-! # Removing only the periodic seam, including on the equal-time plane -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section

def seamWeight (p : ℕ) (x : Points 2) : ℂ :=
  (((min traceRadius ((2*((p:ℝ)+1)-clockDistance x)/2) / traceRadius)^8 : ℝ) : ℂ)

theorem seam_cont (p : ℕ) : Continuous (seamWeight p) :=
  Complex.continuous_ofReal.comp (((continuous_const.min
    ((continuous_const.sub clock_continuous).div_const _)).div_const _).pow _)

theorem clock_split (p : ℕ) (x : Points 2) :
    clockWeight p x = openClock x * seamWeight p x := by
  let a := clockDistance x / 2
  let b := (2*((p:ℝ)+1)-clockDistance x)/2
  have size : 2*traceRadius ≤ a + b := by
    have h : traceRadius ≤ 1/2 := by
      rw [traceRadius,Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    unfold a b
    linarith [Nat.cast_nonneg (α := ℝ) p]
  have eq : clockRadius p x = min traceRadius (min a b) := by
    unfold clockRadius a b
    rw [min_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
  have h : min traceRadius (min a b) =
      min traceRadius a * (min traceRadius b / traceRadius) := by
    rcases le_total a b with ab|ab
    · rw [min_eq_left ab,min_eq_left (by linarith : traceRadius ≤ b),
        div_self radius_pos.ne',mul_one]
    · rw [min_eq_right ab,min_eq_left (by linarith : traceRadius ≤ a),
        mul_div_cancel₀ _ radius_pos.ne']
  unfold clockWeight openClock seamWeight
  rw [eq,h,mul_pow,Complex.ofReal_mul]

theorem seam_ne {p : ℕ} {f : PairTest} (hp : inBox p f)
    (x : Points 2) (hx : x ∈ tsupport f) : seamWeight p x ≠ 0 := by
  have b := hp x hx
  have u : clockDistance x < 2*((p:ℝ)+1) := abs_lt.mpr
    ⟨by linarith [b 0 timeAxis,b 1 timeAxis],by linarith [b 0 timeAxis,b 1 timeAxis]⟩
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _
    (div_pos (lt_min radius_pos (half_pos (sub_pos.mpr u))) radius_pos).ne')

def seamTest (f : PairTest) {p : ℕ} (h : inBox p f) : PairTest where
  toFun x := f x / seamWeight p x
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport f
    · exact f.continuous.continuousAt.div (seam_cont p).continuousAt (seam_ne h x hx)
    · have e : (fun y => f y / seamWeight p y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy,zero_div]
      exact continuousAt_const.congr e.symm
  hasCompactSupport' := by
    apply HasCompactSupport.intro f.hasCompactSupport.isCompact
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_div]

theorem seam_box {f : PairTest} {p : ℕ} (h : inBox p f) : inBox p (seamTest f h) := by
  have sub : tsupport (seamTest f h) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra e
    apply hx
    change f x / seamWeight p x = 0
    rw [image_eq_zero_of_notMem_tsupport e,zero_div]
  exact fun x hx => h x (sub hx)

theorem seam_cancels {f : PairTest} {p : ℕ} (h : inBox p f) (x : Points 2) :
    seamTest f h x * clockWeight p x = f x * openClock x := by
  change f x / seamWeight p x * clockWeight p x = _
  rw [clock_split,mul_comm (openClock x),← mul_assoc]
  by_cases hx : x ∈ tsupport f
  · rw [div_mul_cancel₀ _ (seam_ne h x hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem seam_eventually_one (f : PairTest) {o : ℕ → ℕ} (ho : StrictMono o) :
    ∀ᶠ j in atTop, ∀ h : inBox (o j) f, seamTest f h = f := by
  obtain ⟨B,b⟩ := f.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    clock_continuous.continuousOn
  filter_upwards [(tendsto_natCast_atTop_atTop.comp ho.tendsto_atTop).eventually_gt_atTop B]
    with j hj h
  change B < (o j:ℝ) at hj
  ext x
  change f x / seamWeight (o j) x = f x
  by_cases hx : x ∈ tsupport f
  · have u := (le_abs_self _).trans (show |clockDistance x| ≤ B from b x hx)
    have l : traceRadius ≤ (2*((o j:ℝ)+1)-clockDistance x)/2 := by
      linarith [radius_lt,Nat.cast_nonneg (α := ℝ) (o j)]
    simp [seamWeight,min_eq_left l,radius_pos.ne']
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem openClock_nonzero_ae : ∀ᵐ x ∂(volume : Measure (Points 2)), openClock x ≠ 0 := by
  let S : Submodule ℝ (Points 2) :=
    { carrier := {x | x 1 timeAxis = x 0 timeAxis}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a 1 timeAxis = a 0 timeAxis at ha
        change b 1 timeAxis = b 0 timeAxis at hb
        change a 1 timeAxis + b 1 timeAxis = a 0 timeAxis + b 0 timeAxis
        rw [ha,hb]
      smul_mem' := by
        intro c a ha
        change a 1 timeAxis = a 0 timeAxis at ha
        change c * a 1 timeAxis = c * a 0 timeAxis
        rw [ha] }
  have proper : S ≠ ⊤ := by
    intro eq
    let x : Points 2 := WithLp.toLp 2 fun i =>
      WithLp.toLp 2 fun _ => if i = 0 then (0:ℝ) else 1
    have h : x ∈ S := eq.symm ▸ Submodule.mem_top
    change (1:ℝ) = 0 at h
    exact one_ne_zero h
  apply ae_iff.mpr
  apply measure_mono_null _ (Measure.addHaar_submodule volume S proper)
  intro x hx
  by_contra h
  change x 1 timeAxis ≠ x 0 timeAxis at h
  have pos : 0 < clockDistance x := abs_pos.mpr (sub_ne_zero.mpr h)
  exact hx (Complex.ofReal_ne_zero.mpr (pow_ne_zero _
    (lt_min radius_pos (half_pos pos)).ne'))

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.seam_cancels
#print axioms Foundations.Substitutions.WilsonTick.openClock_nonzero_ae
