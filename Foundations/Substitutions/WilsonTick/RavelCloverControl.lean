import Foundations.Substitutions.WilsonTick.RavelCloverAxis

/-! # The original normalization pays all four coordinates of the centered scalar -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p : ℕ}

theorem clover_strip (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K > 0, ∀ᶠ N in atTop, ∀ p : ℕ, ∀ x y : Site (ravelLattice g slope N p),
      ∀ i : Axis, ∀ r : ℝ, 0 ≤ r → r ≤ traceRadius →
      r ≤ (axisTicks (x-y) i:ℝ)/(2*((N:ℝ)+2)) →
      r^8 * |cloverRead g slope N p x y| ≤ K := by
  obtain ⟨K,hK,h⟩ := normalization_upper hg hs
  refine ⟨max 1 (2^8 * K * 24^2),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [h,envelope_exact hg hs] with N bound env p x y i r hr fit small
  obtain ⟨d,hd,eq⟩ := clover_rotate (g := g) (slope := slope) (N := N) (p := p) x y i
  rw [eq]
  rw [← hd] at small
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  by_cases wide : 2 ≤ r*D
  · have pos : 0 < r := lt_of_le_of_ne hr (by intro eq; rw [← eq,zero_mul] at wide; linarith)
    have k : 1 ≤ oddScale r N := Nat.le_floor (by push_cast; change (1:ℝ) ≤ r*D/2; linarith)
    have a : (oddScale r N : ℝ) ≤ r*D/2 := Nat.floor_le (by positivity)
    have c : 2*oddScale r N+1 ≤ siteTime d := by
      have e := (le_div_iff₀ (by positivity : 0 < 2*D)).mp small
      have j : (2:ℝ)*(oddScale r N:ℝ)+1 ≤ siteTime d := by linarith
      exact_mod_cast j
    have hi : siteTime d ≤ (p+1)*(N+2) := by
      have len : (ravelLattice g slope N p).val = 2*((p+1)*(N+2)) := ravel_lattice_even slope N p
      rw [hd]
      unfold axisTicks
      omega
    have ax := clover_half (g := g) (N := N) (p := p) hs.le k d c hi
    have log : 1 ≤ Real.log r⁻¹ := by
      have j := Real.log_le_log (inv_pos.mpr radius_pos) (inv_anti₀ pos fit)
      rw [Real.log_inv,traceRadius,Real.log_exp,neg_neg] at j
      exact j
    have w : r^8 ≤ zoomWeight r := le_mul_of_one_le_right (by positivity) (one_le_pow₀ log)
    exact (mul_le_mul w ax (abs_nonneg _)
      (zoomWeight_pos pos (fit.trans_lt radius_lt)).le).trans
      ((env.1 p r pos fit k).trans (le_max_left _ _))
  · let W := ravelWilsonFamily g slope
    have : IsProbabilityMeasure W.haar := W.probability
    let μ := wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar
    have b := clover_abs μ d 0
    unfold cloverRead
    dsimp only
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),← mul_assoc]
    have z : r^8 * traceNormalization g slope N ^ 2 ≤ 2^8*K := by
      apply (mul_le_mul_of_nonneg_left bound (pow_nonneg hr 8)).trans
      change r^8*(K*D^8) ≤ _
      rw [mul_left_comm,← mul_pow,mul_comm K]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_of_not_ge wide) 8) hK.le
    exact (mul_le_mul z b (abs_nonneg _) (by positivity)).trans (le_max_right _ _)


theorem clover_all_axis (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K > 0, ∀ᶠ N in atTop, ∀ p : ℕ, ∀ x : Fin 2 → Site (ravelLattice g slope N p),
      boxWeight p (pairPlace (criticalFamily g slope) N p x) *
        |cloverRead g slope N p (x 1) (x 0)| ≤ K := by
  obtain ⟨K,hK,c⟩ := clover_strip hg hs
  let a := traceRadius/2
  have ap : 0 < a := half_pos radius_pos
  refine ⟨4*(K/a^8),by positivity,?_⟩
  filter_upwards [c] with N h p x
  rw [boxWeight,Finset.sum_mul]
  apply le_trans (b := ∑ _ : Axis, K/a^8)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [axis_at_pair]
    let n := axisTicks (x 1-x 0) i
    let w := stripWidth N n
    have e : 0 ≤ w := (width_bounds _ _).1
    have v : a*w ≤ traceRadius :=
      (mul_le_of_le_one_right ap.le (width_bounds _ _).2).trans (half_le_self radius_pos.le)
    have u : a*w ≤ (n:ℝ)/(2*((N:ℝ)+2)) := by
      have s : a ≤ 1/2 := by unfold a; linarith [radius_lt]
      apply (mul_le_mul s (min_le_right _ _) e (by norm_num)).trans_eq
      change 1/2 * ((n:ℝ)/((N:ℝ)+2)) = _
      field_simp
    rw [le_div_iff₀ (by positivity),mul_comm _ (a^8),← mul_assoc,← mul_pow]
    exact h p (x 1) (x 0) i _ (mul_nonneg ap.le e) v u
  · simp [Axis]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clover_all_axis
