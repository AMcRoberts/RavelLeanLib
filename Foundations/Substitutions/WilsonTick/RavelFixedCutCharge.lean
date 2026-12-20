import Foundations.Substitutions.WilsonTick.RavelWilsonPeakSeam

/-! # A single physical end cut for every earlier trace separation -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def endRadius := min traceRadius (1/4)
theorem end_pos : 0 < endRadius := lt_min radius_pos (by norm_num)
theorem end_small : endRadius ≤ traceRadius := min_le_left _ _
theorem end_weight : 0 < zoomWeight endRadius :=
  zoomWeight_pos end_pos (end_small.trans_lt radius_lt)

def fixedCutIndex (N : ℕ) := oddAddress N endRadius

private theorem end_fits (g : GaugeGroup) (slope : ℝ) (p N : ℕ) (hn : 4 ≤ N) :
    4 * fixedCutIndex N ≤ (ravelLattice g slope N p).val := by
  have fit : 2 * fixedCutIndex N ≤ N+2 := by
    have b : (fixedCutIndex N:ℝ) ≤ endRadius*((N:ℝ)+2)+1 := (oddScale_bounds end_pos.le N).2
    have r : endRadius ≤ 1/4 := min_le_right _ _
    have q : 2*(fixedCutIndex N:ℝ) ≤ (N:ℝ)+2 := by
      linarith [mul_le_mul_of_nonneg_right r (show 0 ≤ (N:ℝ)+2 by positivity),
        (show (4:ℝ) ≤ N by exact_mod_cast hn)]
    exact_mod_cast q
  rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
  have le : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
  omega

def stripTrace (g : GaugeGroup) (slope : ℝ) (N p n : ℕ) :=
  traceNormalization g slope N^2 * ravelTwoPoint g slope N p n

def fixedCutSquare (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) :=
  let n := oddAddress N r
  let u := fixedCutIndex N
  let C := stripTrace g slope N p
  zoomWeight r * (C n - 2*C u + C (n+2*(u-n)))

/-- The integrated crossing has an absolute endpoint budget, paid at a
fixed physical radius independent of the microscopic starting cut. -/
theorem fixed_cut_account (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, ∀ r : ℝ, 0 < r → r ≤ endRadius → 1 ≤ oddScale r N →
      let n := oddAddress N r
      let b := fixedCutIndex N - n
      let C := stripTrace g slope N p
      let Q := fixedCutSquare g slope N p r
      ∃ S : WilsonStrip C (ravelLattice g slope N p).val n ((N:ℝ)+2)⁻¹,
        Q = physicalCharge S r b ∧
        Q = zoomWeight r * C n * ‖S.readVector 0 - S.readVector b‖^2 ∧
        0 ≤ Q ∧ Q ≤ 1 ∧
        0 ≤ zoomWeight r * C n - Q ∧
        zoomWeight r * C n - Q ≤ 2 * zoomWeight r / zoomWeight endRadius := by
  obtain ⟨_,_,hc⟩ := envelope_control hg hs
  filter_upwards [ravel_strips hg hs,envelope_exact hg hs,hc,
    eventually_ge_atTop (4:ℕ)] with N strips env c hn
  intro p r hr le hj n b C Q
  let u := fixedCutIndex N
  let L := (ravelLattice g slope N p).val
  have ufit : 4*u ≤ L := end_fits g slope p N hn
  have jle : oddScale r N ≤ oddScale endRadius N := Nat.floor_le_floor (by gcongr)
  have nb : n ≤ u := by unfold n u fixedCutIndex oddAddress; omega
  have lo : 3 ≤ n := by unfold n oddAddress; omega
  have bu : n+b = u := Nat.add_sub_of_le nb
  have fit : 2*(n+2*b) ≤ L := by omega
  have zp : 0 < traceNormalization g slope N := c.2.2.1
  obtain ⟨S⟩ := strips p n lo (show 2*n ≤ L by omega) _ zp.ne'
  have wr := zoomWeight_pos hr (le.trans_lt (end_small.trans_lt radius_lt))
  have base : 0 < C n := S.base
  have v : 0 ≤ C u := by
    have e := S.V_nn b
    rw [S.read_ratio (by omega),bu] at e
    change 0 ≤ C u / C n at e
    simpa only [zero_mul] using (le_div_iff₀ base).mp e
  have eq : physicalCharge S r b = Q := by
    unfold physicalCharge
    rw [S.trace_square (by omega),bu]
    rfl
  have sq : Q = zoomWeight r * C n * S.displacement b := by
    rw [← eq,physicalCharge,S.crossing_square]
    rfl
  have bd := S.retained_area fit wr.le
  rw [bu] at bd
  change zoomWeight r*C n - 2*(zoomWeight r*C u) ≤ zoomWeight r*C n*S.displacement b ∧
    zoomWeight r*C n*S.displacement b ≤ zoomWeight r*C n - zoomWeight r*C u at bd
  rw [← sq] at bd
  have up : zoomWeight r * C n ≤ 1 := env.1 _ _ hr (le.trans end_small) hj
  have far : zoomWeight endRadius * C u ≤ 1 := env.1 _ _ end_pos end_small (hj.trans jle)
  refine ⟨S,eq.symm,sq,?_,?_,?_,?_⟩
  · rw [sq]
    exact mul_nonneg (mul_pos wr base).le (sq_nonneg _)
  · linarith [mul_nonneg wr.le v]
  · linarith [mul_nonneg wr.le v]
  · apply (show zoomWeight r * C n - Q ≤ 2*(zoomWeight r*C u) by linarith).trans
    rw [le_div_iff₀ end_weight]
    linarith [mul_le_mul_of_nonneg_left far wr.le]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.fixed_cut_account
