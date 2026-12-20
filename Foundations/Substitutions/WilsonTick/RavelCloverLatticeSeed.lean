import Foundations.Substitutions.WilsonTick.RavelCloverSplitMeasure
import Foundations.Substitutions.WilsonTick.RavelTraceModes

/-! # Propagation of the four-step signal through the odd clover sector -/
namespace Foundations.Substitutions.WilsonTick.CloverSplit
open MeasureTheory Filter Set Topology YangMills
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def actionRead (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) :=
  let W := ravelWilsonFamily g slope
  (slope * Real.log ((N:ℝ)+2))^2 *
    cloverF (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar) n

def lattice (g : GaugeGroup) (slope : ℝ) (N p j : ℕ) :=
  actionRead g slope N p (2*j+3)

private theorem propagate {A : ℕ → ℝ} {b K : ℝ} {H : ℕ} (hb : 0 < b) (hk : 0 < K)
    (top : A 0 ≤ K) (seed : b ≤ A 1)
    (conv : ∀ i : ℕ, i+2 ≤ H → A (i+1)^2 ≤ A i * A (i+2))
    (pos : ∀ i : ℕ, i ≤ H → 0 ≤ A i) :
    ∀ j : ℕ, j+1 ≤ H → b*(b/K)^j ≤ A (j+1) ∧ b/K*A j ≤ A (j+1) := by
  have q := div_pos hb hk
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨by simpa using seed,(mul_le_mul_of_nonneg_left top q.le).trans
      ((div_mul_cancel₀ _ hk.ne').trans_le seed)⟩
  | succ j ih =>
    intro hj
    obtain ⟨p,r⟩ := ih (by omega)
    have c := conv j hj
    have a := (mul_pos hb (pow_pos q j)).trans_le p
    have z : 0 < A j := pos_of_mul_pos_left ((sq_pos_of_pos a).trans_le c) (pos _ hj)
    have step : b/K*A (j+1) ≤ A (j+2) := by
      apply le_of_mul_le_mul_left _ z
      refine le_trans ?_ c
      rw [← mul_assoc,mul_comm (A j),sq]
      exact mul_le_mul_of_nonneg_right r a.le
    refine ⟨?_,step⟩
    rw [pow_succ,← mul_assoc,mul_comm _ (b/K)]
    exact (mul_le_mul_of_nonneg_left p q.le).trans step

theorem lattice_bounds (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K > 0, ∃ b > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      let A := lattice g slope N p
      (∀ j, j ≤ N-1 → 0 ≤ A j ∧ A j ≤ K) ∧
      (∀ j, j+1 ≤ N-1 → b*(b/K)^j ≤ A (j+1) ∧ b/K*A j ≤ A (j+1)) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨c,hc,h⟩ := clover_uniform_four W.haar hg
  obtain ⟨K,hk,raw⟩ := uniform_raw_bound g hs
  refine ⟨4*K,by positivity,c^2/(4*K),by positivity,?_⟩
  have mesh : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have beta := (Real.tendsto_log_atTop.comp mesh).const_mul_atTop hs
  have small : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ratio : Tendsto (fun N : ℕ => slope * Real.log ((N:ℝ)+2) / ((N:ℝ)+2)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero,Function.comp_apply] using (small.comp mesh).const_mul slope
  filter_upwards [beta.eventually h,ratio.eventually (gt_mem_nhds zero_lt_one),raw,
    eventually_ge_atTop (4:ℕ),beta.eventually_gt_atTop 0]
    with N pay le bound hn bp
  intro p A
  let L := ravelLattice g slope N p
  let H := (p+1)*(N+2)
  let β := slope * Real.log ((N:ℝ)+2)
  change 0 < β at bp
  have hl : L.val = 2*H := ravel_lattice_even slope N p
  have hh : N+2 ≤ H := le_mul_of_one_le_left (by omega) (by omega)
  have fit : β ≤ L.val := ((div_le_one (by positivity : (0:ℝ) < (N:ℝ)+2)).mp le.le).trans
    (by exact_mod_cast (show N+2 ≤ L.val by omega))

  let μ := wilsonLaw g L β W.haar
  have same (j : ℕ) : A j = β^2 * part true μ (2*(j+1)+1) := by
    rw [show 2*(j+1)+1 = 2*j+3 by omega]
    rfl
  have bounds (j : ℕ) (hj : j ≤ N-1) : 0 ≤ A j ∧ A j ≤ 4*K := by
    rw [same]
    have nn (a : Bool) := corr_nonneg a W.haar hl (by omega) bp.le
      (j := j+1) (by omega) (by omega)
    refine ⟨mul_nonneg (sq_nonneg _) (nn true),?_⟩
    have le : part true μ (2*(j+1)+1) ≤ ravelTwoPoint g slope N p (2*(j+1)+1) :=
      sub_nonneg.mp (nn false)
    apply (mul_le_mul_of_nonneg_left le (sq_nonneg β)).trans
    unfold β
    linarith [bound p (2*(j+1)+1)]
  have cs (i j : ℕ) (hi : i+2 ≤ H) (hj : j+2 ≤ H) (il : 1 ≤ i) (jl : 1 ≤ j) :
      actionRead g slope N p (i+j+1)^2 ≤
        actionRead g slope N p (2*i+1) * actionRead g slope N p (2*j+1) := by
    have cv : cloverF μ (i+j+1)^2 ≤ cloverF μ (2*i+1)*cloverF μ (2*j+1) :=
      corr_convex true W.haar hl (by omega) bp.le il hi jl hj
    change (β^2 * cloverF μ _)^2 ≤ (β^2 * cloverF μ _)*(β^2 * cloverF μ _)
    rw [mul_pow,mul_mul_mul_comm (β^2) _ (β^2),← sq]
    exact mul_le_mul_of_nonneg_left cv (sq_nonneg _)
  have seed : c ≤ actionRead g slope N p 4 := pay L H hl (by omega) fit
  have first : c^2/(4*K) ≤ A 1 := by
    rw [div_le_iff₀ (by positivity),mul_comm (A 1)]
    have cc : actionRead g slope N p 4 ^ 2 ≤ A 0 * A 1 :=
      cs 1 2 (by omega) (by omega) (by decide) (by decide)
    exact ((pow_le_pow_left₀ hc.le seed 2).trans cc).trans
      (mul_le_mul_of_nonneg_right (bounds 0 (by omega)).2 (bounds 1 (by omega)).1)
  refine ⟨bounds,propagate (by positivity) (by positivity) (bounds 0 (by omega)).2 first
    (fun i hi => ?_) (fun i h => (bounds i h).1)⟩
  have a := cs (i+1) (i+3) (by omega) (by omega) (by omega) (by omega)
  rw [show i+1+(i+3)+1 = 2*(i+1)+3 by omega,show 2*(i+1)+1 = 2*i+3 by omega,
    show 2*(i+3)+1 = 2*(i+2)+3 by omega] at a
  exact a

end
end Foundations.Substitutions.WilsonTick.CloverSplit
