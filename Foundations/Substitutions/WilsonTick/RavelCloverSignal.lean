import Foundations.Substitutions.WilsonTick.RavelCloverGate

/-! # The corner projection retains a uniform separated lattice signal -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module Topology
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem clover_uniform_four (hg : g.IsSimple) :
    ∃ c > 0, ∀ᶠ β : ℝ in atTop, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 3 ≤ h →
      β ≤ (l.val:ℝ) → c ≤ β^2 * cloverPair (wilsonLaw g l β haar) 0 (tsite l 4) := by
  obtain ⟨D,_,moment⟩ := wilson_slice_moments g haar
  let d : ℝ := Fintype.card (gaugeCore g).ColorIndex
  have dn : 0 ≤ d := Nat.cast_nonneg _
  let A := 16 * (1 + d + 288 * Real.exp D)
  have a1 : 1 ≤ A := by unfold A; linarith [Real.exp_pos D]
  have ad : d ≤ A := by unfold A; linarith [Real.exp_pos D]
  let K := 210000*A + 1
  have kp : 0 ≤ K := by unfold K; linarith
  refine ⟨gateMass K,gateMass_pos _,?_⟩
  filter_upwards [transverse_weighted haar (gateMass_pos K),gate_lower_uniform hg haar kp,
    eventually_ge_atTop (2:ℝ)] with β trans gate hb
  intro l h hl hh fit
  have hp : 0 < β := by linarith
  let μ := wilsonLaw g l β haar
  let F := faceGate (g := g) (l := l) β K
  let B := ∫ U, F U ∂μ
  let M := A*B
  have cf : Continuous F := faceGate_continuous _ _
  have nn : ∀ U, 0 ≤ F U := fun U => (gate_range _ _ _).1
  have b0 : gateMass K ≤ B := gate (by omega : 2 ≤ l.val)
  have bp := (gateMass_pos K).trans_le b0
  have mb : B ≤ M := le_mul_of_one_le_left bp.le a1
  have mp := bp.trans_le mb
  have mean : β * sliceMean μ ≤ 288 * Real.exp D := by
    have e := moment l h hl (by omega) β hb fit 0 1
    simp only [pow_one,integral_const_mul,Nat.factorial_one,Nat.cast_one,one_mul] at e
    change β / 2 * sliceMean μ ≤ _ at e
    linarith
  by_contra! bad
  have lim (x : Site l) (hx : siteTime x = 2) : WeightedBound μ β F (symE x) M := by
    refine ⟨symE_continuous _,?_⟩
    have e := clover_gate_reflection haar hl hh hp.le hx K
    change 2 * (β * (∫ U, cloverEnergy x U * F U ∂μ) - β * sliceMean μ * B) ≤
      β^2 * cloverPair μ 0 (tsite l 4) + B at e
    change β^2 * cloverPair μ 0 (tsite l 4) < gateMass K at bad
    have pay : (∫ U, symE x U * F U ∂μ) ≤ 16 * ∫ U, cloverEnergy x U * F U ∂μ := by
      rw [← integral_const_mul]
      apply integral_mono (wilsonRealInt ((symE_continuous _).mul cf))
        (wilsonRealInt (((clover_cont _).mul cf).const_mul _))
      intro U
      change symE x U * F U ≤ 16 * (cloverEnergy x U * F U)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (slice_le_clover x U) (nn U)
    have paid := mul_le_mul_of_nonneg_left pay hp.le
    unfold M A
    linarith [mul_le_mul_of_nonneg_right mean bp.le,mul_nonneg dn bp.le]
  have force (x : Site l) (hx : siteTime x = 1) (i : Axis) :
      WeightedBound μ β F (fun U => ‖curvatureDivergence (x,i) U‖^2) (6*M) := by
    refine ⟨force_sq_continuous _ _,?_⟩
    have a := weighted_force haar (by omega : 2 ≤ l.val) β x i cf nn (gate_fixed hx i)
    change _ ≤ 6*d*B at a
    exact a.trans (by unfold M; linarith [mul_le_mul_of_nonneg_right ad bp.le])
  have tr (x : Site l) (j : Directions) : WeightedBound μ β F (transverseCharge x j) M :=
    let z := trans l h hl (by omega) fit K x j
    ⟨z.cont,z.bound.trans (b0.trans mb)⟩
  have pay := (boundary_pull cf nn hp.le mp.le (by omega) lim force tr).bound
  have low : K*B ≤ β * ∫ U, plaqEnergy 0 baseFace U * F U ∂μ := by
    unfold B
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono (wilsonRealInt (cf.const_mul K))
      (wilsonRealInt (((plaqEnergy_continuous _ _).mul cf).const_mul _))
    intro U
    change K * F U ≤ β * (plaqEnergy 0 baseFace U * F U)
    rw [← mul_assoc]
    exact gate_lower β K U
  have z : K*B ≤ 210000*M := low.trans pay
  unfold M K at z
  linarith


variable {slope : ℝ}

theorem clover_normalized_four (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ b > 0, ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
      b ≤ cloverRead g slope N p 0 (tsite _ 4) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  obtain ⟨c,hc,base⟩ := clover_uniform_four W.haar hg
  obtain ⟨D,dp,h⟩ := envelope_control hg hs
  have mesh : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have beta := (Real.tendsto_log_atTop.comp mesh).const_mul_atTop hs
  have small : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ratio : Tendsto (fun N : ℕ => slope * Real.log ((N:ℝ)+2) / ((N:ℝ)+2)) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero,Function.comp_apply] using (small.comp mesh).const_mul slope
  refine ⟨c/(4*D),by positivity,?_⟩
  filter_upwards [beta.eventually base,ratio.eventually (gt_mem_nhds zero_lt_one),
    h,eventually_ge_atTop (1:ℕ)] with N a b e hn p
  let L := ravelLattice g slope N p
  let H := (p+1)*(N+2)
  let μ := wilsonLaw g L (W.beta N p) W.haar
  let X := cloverPair μ 0 (tsite L 4)
  have hl : L.val = 2*H := ravel_lattice_even slope N p
  have hh : N+2 ≤ H := le_mul_of_one_le_left (by omega) (by omega)
  have fit : slope * Real.log ((N:ℝ)+2) ≤ L.val :=
    ((div_le_one (by positivity : 0 < (N:ℝ)+2)).mp b.le).trans
      (by exact_mod_cast (show N+2 ≤ L.val by omega))
  have seed : c ≤ (slope * Real.log ((N:ℝ)+2))^2 * X := a L H hl (by omega) fit
  have xp := pos_of_mul_pos_right (hc.trans_le seed) (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  change c ≤ traceNormalization g slope N ^ 2 * X * (4*D)
  linarith [mul_le_mul_of_nonneg_right e.2.2.2 xp.le]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clover_uniform_four
#print axioms Foundations.Substitutions.WilsonTick.clover_normalized_four
