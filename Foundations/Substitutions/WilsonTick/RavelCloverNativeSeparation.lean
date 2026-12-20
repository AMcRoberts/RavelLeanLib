import Foundations.Substitutions.WilsonTick.RavelCloverNativeJoint

/-! # All separated pair insertions controlled by one axial time -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


theorem test_gap (t : WilsonFamily.SeparatedTest 2) :
    ∃ s : ℝ, 0 < s ∧ s ≤ traceRadius ∧ ∀ x ∈ tsupport t, 4*(2*s)^8 < spaceWeight x := by
  by_cases h : (tsupport t).Nonempty
  · obtain ⟨x,hx,lo⟩ := t.hasCompactSupport.isCompact.exists_isMinOn h spaceWeight_cont.continuousOn
    have nz := Complex.ofReal_ne_zero.mp (spaceWeight_ne t x hx)
    have hp : 0 < spaceWeight x := lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ => by positivity) nz.symm
    have c : ContinuousAt (fun s : ℝ => 4*(2*s)^8) 0 := by fun_prop
    have sm := (c.continuousWithinAt (s := Ioi 0)).tendsto.eventually
      (gt_mem_nhds (by simpa using hp : 4*(2*(0:ℝ))^8 < spaceWeight x))
    obtain ⟨s,⟨sp,sl⟩,e⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc 0 traceRadius from
      Ioc_mem_nhdsGT radius_pos).and sm).exists
    exact ⟨s,sp,sl,fun y hy => lt_of_lt_of_le e (lo hy)⟩
  exact ⟨traceRadius,radius_pos,le_rfl,fun x hx => (h ⟨x,hx⟩).elim⟩

theorem support_axis {s : ℝ} {N p : ℕ}
    (x : Fin 2 → Site (ravelLattice g slope N p))
    (h : 4*(2*s)^8 < boxWeight p (pairPlace (criticalFamily g slope) N p x)) :
    ∃ i : Axis, s ≤ (axisTicks (x 1-x 0) i:ℝ)/(2*((N:ℝ)+2)) := by
  by_contra! bad
  apply h.not_ge
  unfold boxWeight
  refine le_trans (b := ∑ _ : Axis, (2*s)^8) (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [axis_at_pair]
    apply pow_le_pow_left₀ (width_bounds _ _).1
    apply (min_le_right _ _).trans
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*((N:ℝ)+2))).mp (bad i)]
  · simp [Axis]

theorem separated_pairs (hg : g.IsSimple) (hs : 0 < slope)
    {s : ℝ} (sp : 0 < s) (t : WilsonFamily.SeparatedTest 2)
    (gap : ∀ x ∈ tsupport t, 4*(2*s)^8 < spaceWeight x) {p : ℕ}
    (stable : ∀ x ∈ tsupport t, boxWeight p x = spaceWeight x) :
    ∀ᶠ N in atTop, ∀ x : Fin 2 → Site (ravelLattice g slope N p),
      pairPlace (criticalFamily g slope) N p x ∈ tsupport t →
      ‖(family g slope).finiteMoment N p (labels 1) x‖ ≤ atTime g slope N p s := by
  have far : Tendsto (fun N : ℕ => s*((N:ℝ)+2)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).const_mul_atTop sp
  filter_upwards [moment_one hg hs,far.eventually_ge_atTop 2] with N hm wide x hx
  obtain ⟨i,small⟩ := support_axis (g := g) (slope := slope) (N := N) (p := p) x
    ((gap _ hx).trans_eq (stable _ hx).symm)
  rw [hm p x,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨d,hd,eq⟩ := rotate (g := g) (slope := slope) (N := N) (p := p) (x 1) (x 0) i
  rw [eq]
  rw [← hd] at small
  have k : 1 ≤ oddScale s N := Nat.le_floor (by push_cast; linarith)
  have lo : 2*oddScale s N+1 ≤ siteTime d := by
    have v := (le_div_iff₀ (by positivity : 0 < 2*((N:ℝ)+2))).mp small
    have a := (oddScale_bounds sp.le N).2
    exact_mod_cast (by linarith : ((2*oddScale s N+1:ℕ):ℝ) ≤ siteTime d)
  have hi : siteTime d ≤ (p+1)*(N+2) := by
    have len : (ravelLattice g slope N p).val = 2*((p+1)*(N+2)) := ravel_lattice_even slope N p
    rw [hd]
    unfold axisTicks
    omega
  exact placed_half (g := g) hs.le N p k d lo hi

end
end Foundations.Substitutions.WilsonTick.CloverNative
