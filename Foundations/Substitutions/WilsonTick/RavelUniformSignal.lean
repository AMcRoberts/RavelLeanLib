import Foundations.Substitutions.WilsonTick.RavelUniformTrace

/-! # Uniform strength of the microscopic trace signal -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module Topology
noncomputable section

private theorem propagate_floor {C : ℕ → ℝ} {L : ℕ} {b K : ℝ}
    (hb : 0 < b) (hk : 0 < K)
    (conv : ∀ n, 2 ≤ n → n+4 ≤ L → C (n+1)^2 ≤ C n * C (n+2))
    (positive : ∀ n, 2 ≤ n → n+2 ≤ L → 0 < C n)
    (top : C 3 ≤ K) (seed : b ≤ C 4) {n : ℕ} (lo : 4 ≤ n) (fit : n+2 ≤ L) :
    b * (b/K)^(n-4) ≤ C n ∧ (b/K) * C (n-1) ≤ C n := by
  have q := div_pos hb hk
  induction n, lo using Nat.le_induction with
  | base =>
    refine ⟨by simpa using seed,?_⟩
    exact (mul_le_mul_of_nonneg_left top q.le).trans ((div_mul_cancel₀ _ hk.ne').trans_le seed)
  | succ n lo ih =>
    obtain ⟨p,r⟩ := ih (by omega)
    have cp := (mul_pos hb (pow_pos q _)).trans_le p
    have e := conv (n-1) (by omega) (by omega)
    rw [show n-1+1 = n by omega,show n-1+2 = n+1 by omega] at e
    have hp := positive (n-1) (by omega) (by omega)
    have a : b/K * C n ≤ C (n+1) := by
      apply le_of_mul_le_mul_left _ hp
      apply le_trans _ e
      rw [← mul_assoc,mul_comm (C (n-1)),sq]
      exact mul_le_mul_of_nonneg_right r cp.le
    rw [Nat.add_sub_cancel]
    refine ⟨?_,a⟩
    rw [show n+1-4 = n-4+1 by omega,pow_succ,← mul_assoc,mul_comm _ (b/K)]
    exact (mul_le_mul_of_nonneg_left p q.le).trans a

variable {g : GaugeGroup} {slope : ℝ}

/-- Both constants are independent of N, p, and the chosen separation.
The ratio is per lattice step. -/
theorem uniform_signal (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ c > 0, ∃ q > 0, ∀ᶠ N : ℕ in atTop, ∀ p,
      let C := fun n => (slope * Real.log ((N:ℝ)+2))^2 * ravelTwoPoint g slope N p n
      c ≤ C 3 ∧ ∀ n, 4 ≤ n → n+2 ≤ (ravelLattice g slope N p).val →
        c*q^(n-4) ≤ C n ∧ q*C (n-1) ≤ C n := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨c,hc,h⟩ := uniform_four W.haar hg
  obtain ⟨K,hk,raw⟩ := uniform_raw_bound g hs
  refine ⟨c,hc,c/(4*K),by positivity,?_⟩
  have mesh : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have beta := (Real.tendsto_log_atTop.comp mesh).const_mul_atTop hs
  have small : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ratio : Tendsto (fun N : ℕ => slope * Real.log ((N:ℝ)+2) / ((N:ℝ)+2)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero,Function.comp_apply] using (small.comp mesh).const_mul slope
  filter_upwards [beta.eventually h,ratio.eventually (gt_mem_nhds zero_lt_one),raw,
    ravel_trace_strict hg hs,eventually_ge_atTop (4:ℕ),beta.eventually_gt_atTop 0]
    with N pay le bound sig hn bp
  intro p C
  let L := ravelLattice g slope N p
  let H := (p+1)*(N+2)
  let β := slope * Real.log ((N:ℝ)+2)
  change 0 < β at bp
  have hl : L.val = 2*H := ravel_lattice_even slope N p
  have hh : N+2 ≤ H := le_mul_of_one_le_left (by omega) (by omega)
  have fit : β ≤ L.val := ((div_le_one (by positivity : (0:ℝ) < (N:ℝ)+2)).mp le.le).trans
    (by exact_mod_cast (show N+2 ≤ L.val by omega))
  have seed : c ≤ C 4 := pay L H hl (by omega) fit
  have pos (n : ℕ) (lo : 2 ≤ n) (hi : n+2 ≤ L.val) : 0 < C n :=
    mul_pos (sq_pos_of_pos bp) (sig p n lo hi).1
  have cv (n : ℕ) (lo : 2 ≤ n) (hi : n+4 ≤ L.val) :
      C (n+1)^2 ≤ C n * C (n+2) := by
    have e := slice_adjacent W.haar hl (by omega) bp.le lo hi
    change ravelTwoPoint g slope N p (n+1)^2 ≤ ravelTwoPoint g slope N p n *
      ravelTwoPoint g slope N p (n+2) at e
    unfold C
    rw [mul_pow,mul_mul_mul_comm ( _ ^ 2) _ (_ ^ 2),← sq]
    exact mul_le_mul_of_nonneg_left e (by positivity)
  have top : C 3 ≤ 4*K := by
    unfold C
    linarith [bound p 3]
  have down : C 5 ≤ C 3 := mul_le_mul_of_nonneg_left
    (ravel_trace_antitone (g := g) hs.le N p 1 2 (by decide) (by decide)
      (by change 5 ≤ H; omega)) (sq_nonneg _)
  have small4 : C 4 ≤ C 3 := by
    have e : C 4 ^ 2 ≤ C 3 * C 5 := cv 3 (by decide) (by omega)
    have p3 := pos 3 (by decide) (by omega)
    exact (sq_le_sq₀ (hc.trans_le seed).le p3.le).mp
      (e.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left down p3.le))
  exact ⟨seed.trans small4,fun _ lo hi =>
    propagate_floor hc (by positivity) cv pos top seed lo hi⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.uniform_signal
