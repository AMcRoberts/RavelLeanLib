import Foundations.Substitutions.WilsonTick.RavelAllCutoffCount

/-! # A nonempty energy annulus for the finite Wilson spectral laws -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Set Topology YangMills
noncomputable section

variable {g : GaugeGroup} {slope : ℝ}

/-- For each fixed fraction of the inverse mesh, the common envelope
gives a bound of order eight, uniformly over physical periods. -/
theorem fractional_cutoff (hg : g.IsSimple) (hs : 0 < slope)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      let D := (N:ℝ)+2
      Real.log D ^ 2 * wilsonCount g hs.le (traceNormalization g slope) N p (δ*D)
        ≤ Real.exp 3 * δ^8 * D^8 := by
  have mesh : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have far := mesh.const_mul_atTop hd
  have small := (tendsto_const_nhds (x := (2:ℝ))).div_atTop far
  filter_upwards [all_cutoff_count hg hs,far.eventually_ge_atTop 4,
    small.eventually (gt_mem_nhds radius_pos),
    (Real.tendsto_log_atTop.comp mesh).eventually_ge_atTop
      (2*(Real.log 2 - Real.log δ))] with N cap hr fit ll p D
  have hp : 1 < D := by unfold D; linarith [Nat.cast_nonneg (α := ℝ) N]
  have dp : 0 < D := zero_lt_one.trans hp
  let R := δ*D
  let C := wilsonCount g hs.le (traceNormalization g slope) N p R
  have cn : 0 ≤ C := measureReal_nonneg
  have pos : 0 < R := mul_pos hd dp
  have e : zoomWeight (2/R) * C ≤ Real.exp 3 :=
    cap p R hr fit.le (mul_le_of_le_one_left dp.le hu)
  have log : Real.log D ≤ 2*Real.log (2/R)⁻¹ := by
    change 2*(Real.log 2 - Real.log δ) ≤ Real.log D at ll
    rw [Real.log_inv,Real.log_div (by norm_num) pos.ne',show R = δ*D from rfl,
      Real.log_mul hd.ne' dp.ne']
    linarith
  have e' := mul_le_mul_of_nonneg_right e (pow_nonneg pos.le 8)
  rw [zoomWeight,div_pow] at e'
  have eq : 2^8 * Real.log (2/R)⁻¹^2 * C ≤ Real.exp 3 * R^8 := by
    refine le_trans (le_of_eq ?_) e'
    field_simp
  have b : Real.log D ^ 2 ≤ 2^8 * Real.log (2/R)⁻¹^2 := by
    have q := pow_le_pow_left₀ (Real.log_pos hp).le log 2
    nlinarith [sq_nonneg (Real.log (2/R)⁻¹)]
  rw [mul_assoc (Real.exp 3),← mul_pow]
  exact (mul_le_mul_of_nonneg_right b cn).trans eq

def WilsonAnnulus (g : GaugeGroup) (slope : ℝ) (hs : 0 < slope) : Prop :=
  ∃ δ > 0, ∃ A > δ, ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
    let D := (N:ℝ)+2
    let law := spectralLaw g hs.le (traceNormalization g slope) N p
    c*D^8 ≤ Real.log D^2 * (traceEnergyMeasure law).real (Ioc (δ*D) (A*D))

theorem annulus_of_dimension (hg : g.IsSimple) (hs : 0 < slope)
    (dim : DimensionFourScale g slope) : WilsonAnnulus g slope hs := by
  obtain ⟨A,hA,b,hb,_,_,cut⟩ := moving_cutoff hg hs
  obtain ⟨c,hc,lower⟩ := dim
  let k := b*c/slope^2
  have kp : 0 < k := by unfold k; positivity
  let δ := min (min 1 (A/2)) (k/2 / Real.exp 3)
  have dp : 0 < δ := by unfold δ; positivity
  have du : δ ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have da : δ < A := lt_of_le_of_lt ((min_le_left ..).trans (min_le_right ..)) (half_lt_self hA)
  have pay : Real.exp 3 * δ^8 ≤ k/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp
      ((pow_le_of_le_one dp.le du (by decide : (8:ℕ) ≠ 0)).trans (min_le_right ..))
  refine ⟨δ,dp,A,da,k/2,half_pos kp,?_⟩
  filter_upwards [cut,lower,fractional_cutoff hg hs dp du] with N h hn hδ p D law
  let Z := traceNormalization g slope
  let μ := traceEnergyMeasure law
  have Dp : 0 < D := by unfold D; positivity
  have top : k*D^8 ≤ Real.log D^2 * μ.real (Icc 0 (A*D)) := by
    have a := (mul_le_mul_of_nonneg_left hn hb.le).trans (h p Z).1
    change b*(c*D^8) ≤ (slope*Real.log D)^2 * μ.real (Icc 0 (A*D)) at a
    unfold k
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have bottom : Real.log D^2 * μ.real (Icc 0 (δ*D)) ≤ k/2 * D^8 :=
    (hδ p).trans (mul_le_mul_of_nonneg_right pay (by positivity))
  have loc : IsFiniteMeasureOnCompacts μ := (finite_energy_read law).1
  have split : μ.real (Icc 0 (A*D)) =
      μ.real (Icc 0 (δ*D)) + μ.real (Ioc (δ*D) (A*D)) := by
    rw [← measureReal_union (by exact Set.disjoint_left.mpr fun x hx hy => hy.1.not_ge hx.2)
      measurableSet_Ioc isCompact_Icc.measure_lt_top.ne
      (measure_mono Ioc_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top |>.ne)]
    congr 1
    ext x
    simp only [mem_union,mem_Icc,mem_Ioc]
    have h1 := mul_pos dp Dp
    have h2 := mul_lt_mul_of_pos_right da Dp
    grind
  rw [split] at top
  change k/2 * D^8 ≤ Real.log D^2 * μ.real (Ioc (δ*D) (A*D))
  linarith

end
end Foundations.Substitutions.WilsonTick
