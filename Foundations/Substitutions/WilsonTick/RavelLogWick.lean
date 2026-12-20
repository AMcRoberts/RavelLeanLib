import Foundations.Substitutions.WilsonTick.RavelLogCoefficient
import Foundations.Substitutions.WilsonTick.Wick.Trace

/-! # A finite Wick profile below the trace envelope loses every UV signal -/
namespace Foundations.Substitutions.WilsonTick.LogTrace
open MeasureTheory Filter Topology YangMills.Hierarchy Wick
noncomputable section

theorem wick_decay {F : ℝ → ℝ} (non : ∀ x, 0 < x → 0 ≤ F x)
    (down : AntitoneOn F (Set.Ioi 0))
    (cap : ∀ x, 0 < x → x ≤ traceRadius → zoomWeight x * F x ≤ 1)
    {terms : List (ℂ × Track)}
    (agree : F =ᶠ[past] fun x => (wickProfile terms x).re) :
    Tendsto (fun x => zoomWeight x * F x) past (𝓝 0) := by
  have d (i : ℕ) : 0 < dyadic i := by unfold dyadic; positivity
  have small : ∀ᶠ i in atTop, dyadic i < traceRadius :=
    dyadic_tendsto.eventually (nhdsWithin_le_nhds (gt_mem_nhds radius_pos))
  have lim : Tendsto (fun n => zoomWeight (dyadic n) * F (dyadic n)) atTop (𝓝 0) := by
    apply dyadic_decay ((real_profile terms 0).upon agree.symm) (C := 1)
    filter_upwards [small] with i hi
    change |zoomWeight (dyadic i) * F (dyadic i)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (zoomWeight_pos (d i) (hi.trans radius_lt)).le (non _ (d i)))]
    exact cap _ (d i) hi.le
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨I,hI⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds
    (show 0 < ε/256 by positivity)))
  filter_upwards [Ioc_mem_nhdsGT (d I)] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2.trans (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near_of_lt_one hx0 hx1
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hi : I ≤ n+1 := by
    by_contra! low
    exact h1.not_ge (hx.2.trans (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) low.le))
  let y := dyadic (n+1)
  have dy : 0 < y := d _
  have yx : y < x := h1
  have xy : x ≤ 2*y := by
    unfold y dyadic
    rw [pow_succ]
    linarith
  have logle := Real.log_le_log (inv_pos.mpr hx0) (inv_anti₀ dy yx.le)
  have weight : zoomWeight x ≤ 256 * zoomWeight y := by
    have p := pow_le_pow_left₀ hx0.le xy 8
    have q := pow_le_pow_left₀ (Real.log_nonneg (one_le_inv₀ hx0 |>.mpr hx1)) logle 2
    exact (mul_le_mul p q (sq_nonneg _) (by positivity)).trans_eq (by unfold zoomWeight; ring)
  have pos : 0 ≤ zoomWeight x := by unfold zoomWeight; positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg pos (non _ hx0))]
  have b : zoomWeight y * F y < ε/256 := hI _ hi
  refine (mul_le_mul weight (down dy hx0 yx.le) (non _ hx0) (pos.trans weight)).trans_lt ?_
  rw [mul_assoc]
  linarith

theorem positive_mean_excludes {F : ℝ → ℝ} (non : ∀ x, 0 < x → 0 ≤ F x)
    (down : AntitoneOn F (Set.Ioi 0))
    (cap : ∀ x, 0 < x → x ≤ traceRadius → zoomWeight x * F x ≤ 1)
    (cf : Continuous (fun x => zoomWeight (Real.exp (-x)) * F (Real.exp (-x))))
    {a L : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hl : Tendsto L atTop atTop)
    {A : ℝ} (hA : 0 < A)
    (lim : Tendsto (fun n => mean (fun x => zoomWeight (Real.exp (-x)) * F (Real.exp (-x)))
      (a n) (L n)) atTop (𝓝 A)) (terms : List (ℂ × Track)) :
    ¬ F =ᶠ[past] fun x => (wickProfile terms x).re := by
  intro eq
  have sh : Tendsto (fun x : ℝ => Real.exp (-x)) atTop past :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
      Eventually.of_forall fun x => Real.exp_pos _⟩
  have d := (wick_decay non down cap eq).comp sh
  have h := mean_error cf (continuous_const (y := (0:ℝ)))
    (by simpa only [sub_zero,Function.comp_def] using d) ha (hl.eventually_gt_atTop 0)
  have z : ∀ a L, mean (fun _ => 0) a L = 0 := by simp [mean]
  simp only [z,sub_zero] at h
  exact hA.ne' (tendsto_nhds_unique lim h)

end
end Foundations.Substitutions.WilsonTick.LogTrace
#print axioms Foundations.Substitutions.WilsonTick.LogTrace.positive_mean_excludes
