import Foundations.Substitutions.WilsonTick.RavelClockRemoval

/-! # All spatial and temporal separations, with periodic seams -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section
variable {g : GaugeGroup}

def axisGap (x : Points 2) (d : Axis) := |x 1 d - x 0 d|
def boxWeight (p : ℕ) (x : Points 2) : ℝ :=
  ∑ d : Axis, (min 1 (min (axisGap x d) |2*((p:ℝ)+1)-axisGap x d|))^8
def spaceWeight (x : Points 2) : ℝ := ∑ d : Axis, (min 1 (axisGap x d))^8

theorem boxWeight_cont (p : ℕ) : Continuous (boxWeight p) := by
  unfold boxWeight axisGap
  fun_prop

theorem spaceWeight_cont : Continuous spaceWeight := by
  unfold spaceWeight axisGap
  fun_prop

theorem boxWeight_bounds (p : ℕ) (x : Points 2) : 0 ≤ boxWeight p x ∧ boxWeight p x ≤ 4 := by
  unfold boxWeight
  refine ⟨Finset.sum_nonneg fun _ _ => by positivity,?_⟩
  apply le_trans (b := ∑ _ : Axis, (1:ℝ))
  · refine Finset.sum_le_sum fun i _ => ?_
    unfold axisGap
    exact pow_le_one₀ (by positivity) (min_le_left _ _)
  · simp [Axis]

theorem separated_axis {t : WilsonFamily.SeparatedTest 2} {x : Points 2}
    (hx : x ∈ tsupport t) : ∃ d : Axis, 0 < axisGap x d := by
  have a : Function.Injective x.ofLp := t.tsupport_subset hx
  by_contra! b
  have e : x 1 = x 0 := by
    apply WithLp.ofLp_injective
    funext d
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (b d))
  exact one_ne_zero (a e)

theorem spaceWeight_ne (t : WilsonFamily.SeparatedTest 2) :
    ∀ x ∈ tsupport t, (spaceWeight x : ℂ) ≠ 0 := by
  intro x hx
  obtain ⟨d,hd⟩ := separated_axis hx
  apply Complex.ofReal_ne_zero.mpr
  exact (Finset.sum_pos' (s := Finset.univ) (f := fun i => (min 1 (axisGap x i))^8)
    (fun _ _ => by positivity) ⟨d,Finset.mem_univ _,pow_pos (lt_min one_pos hd) _⟩).ne'

theorem boxWeight_ne {slope : ℝ} {p : ℕ} {t : WilsonFamily.SeparatedTest 2}
    (hp : (criticalFamily g slope).suitable p t) : ∀ x ∈ tsupport t, (boxWeight p x : ℂ) ≠ 0 := by
  intro x hx
  obtain ⟨d,hd⟩ := separated_axis hx
  have b (i : Fin 2) : -((p:ℝ)+1) < x i d ∧ x i d < (p:ℝ)+1 := by
    have h := hp hx i d
    have eq : (((criticalFamily g slope).period p).val:ℝ)/2 = (p:ℝ)+1 := by
      change ((2*p+2:ℕ):ℝ)/2 = _
      push_cast
      ring
    rwa [eq] at h
  have l : axisGap x d < 2*((p:ℝ)+1) :=
    abs_lt.mpr ⟨by linarith [b 0,b 1],by linarith [b 0,b 1]⟩
  apply Complex.ofReal_ne_zero.mpr
  unfold boxWeight
  apply ne_of_gt
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨d,Finset.mem_univ _,pow_pos (lt_min one_pos (lt_min hd (abs_pos.mpr (sub_pos.mpr l).ne'))) _⟩

theorem boxWeight_stable (t : WilsonFamily.SeparatedTest 2) {o : ℕ → ℕ} (ho : StrictMono o) :
    ∀ᶠ j in atTop, ∀ x ∈ tsupport t, boxWeight (o j) x = spaceWeight x := by
  have big (d : Axis) : ∀ᶠ j in atTop, ∀ x ∈ tsupport t,
      axisGap x d ≤ |2*((o j:ℝ)+1)-axisGap x d| := by
    obtain ⟨B,b⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (show Continuous (fun x => axisGap x d) by unfold axisGap; fun_prop).continuousOn
    filter_upwards [(tendsto_natCast_atTop_atTop.comp ho.tendsto_atTop).eventually_gt_atTop B]
      with j hj x hx
    change B < (o j:ℝ) at hj
    have e := (le_abs_self _).trans (show |axisGap x d| ≤ B from b x hx)
    exact le_trans (by linarith : axisGap x d ≤ 2*((o j:ℝ)+1)-axisGap x d) (le_abs_self _)
  filter_upwards [eventually_all.mpr big] with j h x hx
  exact Finset.sum_congr rfl fun d _ => by rw [min_eq_left (h d x hx)]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.boxWeight_ne
