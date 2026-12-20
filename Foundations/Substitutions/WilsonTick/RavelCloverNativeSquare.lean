import Foundations.Substitutions.WilsonTick.RavelCloverNativeScale

/-! # A clover crossing square paid by the retained field alone -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Set Topology YangMills
open CloverSplit
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def square (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) :=
  let j := oddAddress N r
  let k := oddAddress N (2*r)
  let X := read g slope N p
  zoomWeight r * (X j - 2*X k + X (j+2*(k-j)))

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


theorem read_order (hs : 0 ≤ slope) (N p : ℕ) {k m : ℕ}
    (hk : 1 ≤ k) (le : k ≤ m) (fit : 2*m+1 ≤ (p+1)*(N+2)) :
    0 ≤ read g slope N p (2*m+1) ∧
    read g slope N p (2*m+1) ≤ read g slope N p (2*k+1) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have hl := ravel_lattice_even (g := g) slope N p
  have hh := ravel_h_ge N p
  have hb := ravel_beta_nonneg (g := g) hs N p
  exact ⟨mul_nonneg (sq_nonneg _) (corr_nonneg true W.haar hl hh hb (hk.trans le) (by omega)),
    mul_le_mul_of_nonneg_left (corr_antitone true W.haar hl hh hb hk le fit) (sq_nonneg _)⟩

private theorem gram_price {a b c w : ℝ} (c0 : 0 ≤ c) (le : c ≤ b) (ba : b ≤ a)
    (cs : b^2 ≤ a*c) (hw : 0 ≤ w) (pay : 64*w*b ≤ 1) :
    0 ≤ w*(a-2*b+c) ∧ w*(a-2*b+c) ≤ w*a ∧ w*a - w*(a-2*b+c) ≤ 1/32 := by
  have hb := c0.trans le
  have h := (sq_le_sq₀ (by positivity : 0 ≤ 2*b) (add_nonneg (hb.trans ba) c0)).mp
    (by nlinarith [sq_nonneg (a-c)])
  exact ⟨mul_nonneg hw (by linarith), mul_le_mul_of_nonneg_left (by linarith) hw,
    by linarith [mul_nonneg hw c0]⟩

theorem charge (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ p r, 0 < r → 2*r ≤ traceRadius → r ≤ 1/8 → 1 ≤ oddScale r N →
      0 ≤ square g slope N p r ∧ square g slope N p r ≤ signal g slope N p r ∧
      signal g slope N p r - square g slope N p r ≤ 1/32 := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  filter_upwards [scale_exact hg hs,eventually_ge_atTop (4:ℕ)] with N h hn p r hr tr sm hj
  obtain ⟨_,lt,fit⟩ := double_fits (g := g) (slope := slope) (p := p) hn hr sm hj
  rw [ravel_lattice_even] at fit
  let j := oddScale r N
  let k := oddScale (2*r) N
  let v := j+2*(k-j)
  have jk : j < k := by unfold oddAddress at lt; unfold j k; omega
  have kv : k ≤ v := by unfold v; omega
  have eq : oddAddress N r + 2*(oddAddress N (2*r) - oddAddress N r) = 2*v+1 := by
    unfold oddAddress v k j; omega
  rw [eq] at fit
  have vf : 2*v+1 ≤ (p+1)*(N+2) := by omega
  have w := zoomWeight_pos hr (by linarith)
  have mid := read_order (g := g) hs.le N p hj jk.le (by omega)
  have last := read_order (g := g) hs.le N p (hj.trans jk.le) kv vf
  have pay := (mul_le_mul_of_nonneg_right (twice_weight hr (by linarith)) mid.1).trans
    ((h p).1 (2*r) (by positivity) tr (hj.trans jk.le))
  let μ := wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar
  have b := corr_convex true W.haar (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs.le N p)
    (i := j) (j := v) hj (by omega) (by omega) (by omega)
  dsimp only at b
  rw [show j+v+1 = 2*k+1 by unfold v; omega] at b
  let X := read g slope N p
  have cs : X (2*k+1)^2 ≤ X (2*j+1)*X (2*v+1) := by
    unfold X read
    rw [mul_pow,mul_mul_mul_comm (_^2) _ (_^2),← sq]
    exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
  unfold square signal
  dsimp only
  rw [eq]
  exact gram_price last.1 last.2 mid.2 cs w.le pay

end
end Foundations.Substitutions.WilsonTick.CloverNative
