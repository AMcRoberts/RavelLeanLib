import Foundations.Substitutions.WilsonTick.RavelLogWindow

/-! # The physical-time profile on long logarithmic intervals -/
namespace Foundations.Substitutions.WilsonTick.LogTrace
open MeasureTheory Filter Set Topology
noncomputable section
variable {ρ : Measure ℝ} {a L : ℕ → ℝ}

def profile (ρ : Measure ℝ) (t x : ℝ) :=
  zoomWeight (Real.exp (-x)) * energyRead ρ (t * Real.exp (-x))

private theorem identity (ρ : Measure ℝ) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (h : 1 ≤ x + -Real.log t) :
    profile ρ t x = ((1 + Real.log t / (x + -Real.log t))^2 / t^8) *
      read ρ (x + -Real.log t) := by
  have he : Real.exp (-(x + -Real.log t)) = t * Real.exp (-x) := by
    rw [show -(x + -Real.log t) = Real.log t + -x by ring,Real.exp_add,Real.exp_log ht]
  have nz : x + -Real.log t ≠ 0 := by linarith
  simp only [profile,read,zoomWeight,Real.log_inv,Real.log_exp,neg_neg]
  rw [he]
  field_simp
  ring

theorem mean_error {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (e : Tendsto (fun x => f x - g x) atTop (𝓝 0))
    (ha : Tendsto a atTop atTop) (hl : ∀ᶠ n in atTop, 0 < L n) :
    Tendsto (fun n => mean f (a n) (L n) - mean g (a n) (L n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,hB⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp e _ (half_pos hε))
  filter_upwards [ha.eventually_ge_atTop B,hl] with n hn hp
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a n) (b := a n + L n) (f := fun x => f x - g x) (C := ε/2) (by
      rw [uIoc_of_le (le_add_of_nonneg_right hp.le)]
      intro x hx
      simpa only [dist_zero_right] using (hB x (hn.trans hx.1.le)).le)
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable ..) (cg.intervalIntegrable ..),
    add_sub_cancel_left,abs_of_pos hp] at hb
  rw [dist_zero_right,mean,mean,← sub_div,norm_div,Real.norm_eq_abs (L n),abs_of_pos hp]
  exact ((div_le_iff₀ hp).mpr hb).trans_lt (half_lt_self hε)

theorem dilation (hn : ρ (Iio 0) = 0) (hc : HasEnergyCutoffs ρ) (cap : TraceControlled ρ)
    (ha : Tendsto a atTop atTop) (hl : Tendsto L atTop atTop)
    {A : ℝ} (base : Tendsto (fun n => mean (read ρ) (a n) (L n)) atTop (𝓝 A))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => mean (profile ρ t) (a n) (L n)) atTop (𝓝 (A/t^8)) := by
  let u := -Real.log t
  let F := fun x => read ρ (x+u)
  have hu : Tendsto (fun x : ℝ => x + u) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have shift : Tendsto (fun n => mean F (a n) (L n) - mean (read ρ) (a n) (L n))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := 2*|u|)).div_atTop hl)
    filter_upwards [ha.eventually_ge_atTop 1,(hu.comp ha).eventually_ge_atTop 1,
      hl.eventually_gt_atTop 0] with n h1 h2 h3
    exact shift_cost hn hc cap h1 h2 h3
  have sh : Tendsto (fun n => mean F (a n) (L n)) atTop (𝓝 A) := by
    simpa only [sub_add_cancel,zero_add] using shift.add base
  let G := fun x => F x / t^8
  have cf : Continuous F := (cont hn hc).comp (continuous_id.add continuous_const)
  have cg : Continuous G := cf.div_const _
  have cp : Continuous (profile ρ t) := by
    let g := fun x : ℝ => t * Real.exp (-x)
    have c : Continuous g := by unfold g; fun_prop
    have v : Continuous (fun x => energyRead ρ (g x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (energyRead_continuous hn hc (show 0 < g x by unfold g; positivity)).comp
          (f := g) (c.continuousAt (x := x))
    exact (show Continuous (fun x : ℝ => zoomWeight (Real.exp (-x))) by
      simp only [zoomWeight,Real.log_inv,Real.log_exp,neg_neg]; fun_prop).mul v
  have err : Tendsto (fun x => profile ρ t x - G x) atTop (𝓝 0) := by
    let q := fun x : ℝ => (1 + Real.log t / (x+u))^2 / t^8 - 1/t^8
    have eq : Tendsto q atTop (𝓝 0) := by
      have z := (tendsto_const_nhds (x := Real.log t)).div_atTop hu
      have s : Tendsto (fun x : ℝ => (1 + Real.log t / (x+u))^2 / t^8)
          atTop (𝓝 ((1:ℝ)/t^8)) := by
        simpa only [add_zero,one_pow] using (((z.const_add 1).pow 2).div_const (t^8))
      have e := s.sub_const ((1:ℝ)/t^8)
      rw [sub_self] at e
      exact e
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp eq)
    filter_upwards [hu.eventually_ge_atTop 1] with x hx
    have diff : profile ρ t x - G x = q x * F x := by
      rw [identity ρ ht hx]
      unfold G q F u
      ring
    rw [diff,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (read_cap cap hx)
  have lim : Tendsto (fun n => mean G (a n) (L n)) atTop (𝓝 (A/t^8)) := by
    refine (sh.div_const _).congr fun n => ?_
    simp only [mean,G,intervalIntegral.integral_div]
    ring
  simpa only [sub_add_cancel,zero_add] using
    (mean_error cp cg err ha (hl.eventually_gt_atTop 0)).add lim

end
end Foundations.Substitutions.WilsonTick.LogTrace
