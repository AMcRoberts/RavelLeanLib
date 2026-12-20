import Foundations.Substitutions.WilsonTick.RavelNormalizedSeam

/-! # Normalization before the dyadic Wilson comparison -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Finset
noncomputable section

variable {g : GaugeGroup} {slope : ℝ}

def physicalCharge {C : ℕ → ℝ} {L s : ℕ} {a : ℝ}
    (S : WilsonStrip C L s a) (r : ℝ) (b : ℕ) :=
  zoomWeight r * C s * (a^2 * ∑ i ∈ range b, ∑ j ∈ range b, S.rate (i+j))

private theorem double_fits {N p : ℕ} (hn : 4 ≤ N)
    {r : ℝ} (hr : 0 < r) (small : r ≤ 1/8) (hj : 1 ≤ oddScale r N) :
    let n := oddAddress N r
    let u := oddAddress N (2*r)
    3 ≤ n ∧ n < u ∧ 2*(n+2*(u-n)) ≤ (ravelLattice g slope N p).val := by
  have h : 2*oddScale r N ≤ oddScale (2*r) N := by
    have b : (oddScale r N:ℝ) ≤ r*((N:ℝ)+2)/2 := Nat.floor_le (by positivity)
    apply Nat.le_floor
    push_cast
    linarith
  have hi : 2*oddAddress N (2*r) ≤ N+2 := by
    have b : (oddAddress N (2*r):ℝ) ≤ 2*r*((N:ℝ)+2)+1 :=
      (oddScale_bounds (by positivity : 0 ≤ 2*r) N).2
    have e : 2*(oddAddress N (2*r):ℝ) ≤ (N:ℝ)+2 := by
      nlinarith [mul_le_mul_of_nonneg_right small (show 0 ≤ (N:ℝ)+2 by positivity),
        (show (4:ℝ) ≤ N by exact_mod_cast hn)]
    exact_mod_cast e
  have le : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (by omega) (by omega)
  rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
  unfold oddAddress at *
  dsimp only
  omega

/-- At every resolved small scale the full, integrated square determines
the critically normalized trace up to a single later-time payment. -/
theorem wilson_full_charge (hg : g.IsSimple) (hs : 0 < slope) :
    let Z := traceNormalization g slope
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, ∀ r : ℝ, 0 < r → 2*r ≤ traceRadius → r ≤ 1/8 →
      1 ≤ oddScale r N →
      let C := fun n => Z N^2 * ravelTwoPoint g slope N p n
      let n := oddAddress N r
      let u := oddAddress N (2*r)
      let b := u-n
      let X := zoomWeight r * C n
      ∃ S : WilsonStrip C (ravelLattice g slope N p).val n ((N:ℝ)+2)⁻¹,
        X - physicalCharge S r b = zoomWeight r * (2*C u - C (n+2*b)) ∧
        zoomWeight r * C u ≤ X - physicalCharge S r b ∧
        X - physicalCharge S r b ≤ 1/32 ∧
        (1/2 < X → 15/32 < physicalCharge S r b) := by
  intro Z
  obtain ⟨_,_,hc⟩ := envelope_control hg hs
  filter_upwards [ravel_strips hg hs,envelope_exact hg hs,hc,ravel_trace_strict hg hs,
    eventually_ge_atTop (4:ℕ)] with N strips env c pos hn
  intro p r hr tr sm hj C n u b X
  obtain ⟨lo,lt,fit⟩ := double_fits (g := g) (slope := slope) (p := p) hn hr sm hj
  change 3 ≤ n at lo
  change n < u at lt
  let L := (ravelLattice g slope N p).val
  change 2*(n+2*b) ≤ L at fit
  have room : 2*n ≤ L := by omega
  have zp : 0 < Z N := c.2.2.1
  obtain ⟨S⟩ := strips p n lo room (Z N) zp.ne'
  have w := zoomWeight_pos hr (by linarith)
  have nb : n+b = u := Nat.add_sub_of_le lt.le
  have f : 2*u ≤ L := by omega
  have cu : 0 < C u := mul_pos (sq_pos_of_pos zp) (pos p u (by omega) (by omega)).1
  have reduced : zoomWeight r * C u ≤ 1/64 := by
    have hj' : 1 ≤ oddScale (2*r) N := by unfold u oddAddress at lt; omega
    have cap : zoomWeight (2*r) * C u ≤ 1 := env.1 p _ (by positivity) tr hj'
    linarith [mul_le_mul_of_nonneg_right (twice_weight hr (by linarith)) cu.le]
  have bounds := S.retained_area fit w.le
  rw [nb] at bounds
  have e : physicalCharge S r b = X * S.displacement b := by
    rw [physicalCharge,S.crossing_square]
  refine ⟨S,?_,?_,?_,?_⟩
  · rw [physicalCharge,S.trace_square (by omega),nb]
    unfold X
    ring
  · rw [e]
    unfold X
    linarith [bounds.2]
  · rw [e]
    unfold X
    linarith [bounds.1]
  · rw [e]
    unfold X
    intro large
    linarith [bounds.1]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_full_charge
