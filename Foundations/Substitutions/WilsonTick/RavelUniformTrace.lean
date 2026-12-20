import Foundations.Substitutions.WilsonTick.RavelUniformCap

/-! # A separated lower bound at the native Wilson action scale -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

theorem transverse_weighted {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h → β ≤ (l.val:ℝ) →
      ∀ (K : ℝ) (x : Site l) (d : Directions), WeightedBound (wilsonLaw g l β haar) β
        (faceGate β K) (transverseCharge x d) δ := by
  let m : ℝ := ((g.n+1:ℕ):ℝ)
  have mp : 0 < m := by unfold m; positivity
  filter_upwards [wilson_transverse_vanishes g haar (δ/m) (by positivity),
    eventually_gt_atTop (0:ℝ)] with β b hb l h hl hh fit K x d
  let μ := wilsonLaw g l β haar
  let f := fun U : Configuration g l => transverseSize (framePlaquette x d U)^2
  have cf : Continuous f := ((transverseSize_continuous g).comp (framePlaquette_continuous _ _)).pow 2
  have ct : Continuous (transverseCharge (g := g) x d) := cf.const_mul m
  refine ⟨ct,?_⟩
  have cmp : (∫ U, transverseCharge x d U * faceGate β K U ∂μ) ≤ ∫ U, m*f U ∂μ := by
    apply integral_mono (wilsonRealInt (ct.mul (faceGate_continuous _ _))) (wilsonRealInt ct)
    intro U
    exact mul_le_of_le_one_right (mul_nonneg mp.le (sq_nonneg _)) (gate_range _ _ _).2
  apply (mul_le_mul_of_nonneg_left cmp hb.le).trans
  rw [integral_const_mul,← mul_assoc,mul_comm β m,mul_assoc,mul_comm m]
  exact (le_div_iff₀ mp).mp (b l h hl hh fit x d)

theorem uniform_four (hg : g.IsSimple) :
    ∃ c > 0, ∀ᶠ β : ℝ in atTop, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 3 ≤ h →
      β ≤ (l.val:ℝ) → c ≤ β^2 * sliceF (wilsonLaw g l β haar) 4 := by
  obtain ⟨D,_,moment⟩ := wilson_slice_moments g haar
  let d : ℝ := Fintype.card (gaugeCore g).ColorIndex
  have dn : 0 ≤ d := Nat.cast_nonneg _
  let A := 1 + d + 288 * Real.exp D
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
    have e := gate_reflection haar hl hh hp.le hx K
    change 2 * (β * (∫ U, symE x U * F U ∂μ) - β * sliceMean μ * B) ≤
      β^2 * sliceF μ 4 + B at e
    change β^2 * sliceF μ 4 < gateMass K at bad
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

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.uniform_four
