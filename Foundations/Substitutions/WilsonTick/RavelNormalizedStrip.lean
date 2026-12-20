import Foundations.Substitutions.WilsonTick.RavelWilsonTraceScale
import Foundations.Spectral.PhysicalTimeDecay

/-! # Centering, spectral normalization and physical time on a Wilson strip -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

/-- A measured, centered trace at a strictly positive reference separation.
The periodic spectrum is kept in full. Ratios above one are permitted since
the second half of the period is the reflected copy of the first. -/
structure WilsonStrip (C : ℕ → ℝ) (L s : ℕ) (a : ℝ) where
  mesh : 0 < a
  start : 3 ≤ s
  room : 2*s ≤ L
  base : 0 < C s
  symmetry : ∀ n, n ≤ L → C (L-n) = C n
  d : ℕ
  ratio : Fin d → ℝ
  weight : Fin d → ℝ
  ratio_nn : ∀ i, 0 ≤ ratio i
  weight_nn : ∀ i, 0 ≤ weight i
  read : ∀ n, 3 ≤ n → n+3 ≤ L → C n = ∑ i, weight i * ratio i ^ (n-2)

namespace WilsonStrip
variable {C : ℕ → ℝ} {L s : ℕ} {a : ℝ} (S : WilsonStrip C L s a)

def prob (i : Fin S.d) := S.weight i * S.ratio i ^ (s-2) / C s

def V (n : ℕ) := ∑ i, S.prob i * S.ratio i ^ n

theorem prob_nn (i) : 0 ≤ S.prob i :=
  div_nonneg (mul_nonneg (S.weight_nn i) (pow_nonneg (S.ratio_nn i) _)) S.base.le

theorem V_nn (n) : 0 ≤ S.V n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (S.prob_nn i) (pow_nonneg (S.ratio_nn i) _)

theorem read_ratio {n : ℕ} (fit : s+n+3 ≤ L) : S.V n = C (s+n) / C s := by
  have st := S.start
  rw [S.read (s+n) (by omega) fit,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prob,div_mul_eq_mul_div,mul_assoc,← pow_add,show s-2+n = s+n-2 by omega]

theorem start_one : S.V 0 = 1 := by
  have st := S.start
  have rm := S.room
  rw [S.read_ratio (by omega),add_zero,div_self S.base.ne']

theorem prob_sum : ∑ i, S.prob i = 1 := by simpa [V] using S.start_one

/-- Transfer of the same normalized vector to both cuts. -/
def readVector (n : ℕ) : EuclideanSpace ℝ (Fin S.d) :=
  WithLp.toLp 2 fun i => Real.sqrt (S.prob i) * S.ratio i ^ n

theorem read_inner (m n : ℕ) : inner ℝ (S.readVector m) (S.readVector n) = S.V (m+n) := by
  rw [PiLp.inner_apply,V]
  refine Finset.sum_congr rfl fun i _ => ?_
  change inner ℝ (Real.sqrt (S.prob i) * S.ratio i ^ m) (Real.sqrt (S.prob i) * S.ratio i ^ n) = _
  rw [Real.inner_apply,pow_add]
  calc
    _ = (Real.sqrt (S.prob i))^2 * (S.ratio i ^ m * S.ratio i ^ n) := by ring
    _ = _ := by rw [Real.sq_sqrt (S.prob_nn i)]

theorem survival (n : ℕ) : ‖S.readVector n‖^2 = S.V (2*n) := by
  rw [← real_inner_self_eq_norm_sq,read_inner,two_mul]

/-- Difference of the two matched translates, per unit physical time. -/
def velocity (n : ℕ) := a⁻¹ • (S.readVector n - S.readVector (n+1))

def second (n : ℕ) := S.V n - 2*S.V (n+1) + S.V (n+2)

def rate (n : ℕ) := S.second n / a^2

theorem velocity_inner (m n : ℕ) : inner ℝ (S.velocity m) (S.velocity n) = S.rate (m+n) := by
  rw [velocity,velocity,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
    inner_sub_right,inner_sub_right,read_inner,read_inner,read_inner,read_inner,
    show m+(n+1) = m+n+1 by omega,show m+1+n = m+n+1 by omega,
    show m+1+(n+1) = m+n+2 by omega,rate,second]
  ring

theorem second_sum (n : ℕ) :
    S.second n = ∑ i, S.prob i * S.ratio i ^ n * (1-S.ratio i)^2 := by
  simp only [second,V,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ,pow_add]
  ring

theorem second_nn (n) : 0 ≤ S.second n := by
  rw [second_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (S.prob_nn i) (pow_nonneg (S.ratio_nn i) _)) (sq_nonneg _)

theorem rate_nn (n) : 0 ≤ S.rate n := div_nonneg (S.second_nn _) (sq_nonneg _)

theorem rate_convex (n) : 2*S.rate (n+1) ≤ S.rate n + S.rate (n+2) := by
  simp only [rate,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [second_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have pos := mul_nonneg (mul_nonneg (S.prob_nn i) (pow_nonneg (S.ratio_nn i) n))
    (pow_nonneg (sq_nonneg (1-S.ratio i)) 2)
  rw [pow_succ (S.ratio i) n,pow_add]
  linarith


private theorem convex_fall (f : ℕ → ℝ) (cv : ∀ i, 2*f (i+1) ≤ f i + f (i+2))
    {i j : ℕ} (lt : i < j) (eq : f i = f j) : f (i+1) ≤ f i := by
  by_contra! h
  have rise (k : ℕ) (hk : i ≤ k) : f k < f (k+1) := by
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => linarith [cv k]
  have gt (k : ℕ) (hk : i+1 ≤ k) : f i < f k := by
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact ih.trans (rise k (by omega))
  exact (gt j lt).ne eq

theorem mirror {i j : ℕ} (sum : 2*s + i + j = L) : S.V i = S.V j := by
  have st := S.start
  rw [S.read_ratio (by omega),S.read_ratio (by omega),
    show s+i = L-(s+j) by omega,S.symmetry _ (by omega)]

theorem fall {i : ℕ} (fit : 2*(s+i) < L) : S.V (i+1) ≤ S.V i := by
  apply convex_fall S.V _ (j := L-2*s-i) (by omega) (S.mirror (by omega))
  intro j
  have h := S.second_nn j
  unfold second at h
  linarith

theorem rate_fall {i : ℕ} (fit : 2*(s+i+1) < L) : S.rate (i+1) ≤ S.rate i := by
  let j := L-2*s-i-2
  apply convex_fall S.rate S.rate_convex (j := j) (by unfold j; omega)
  have e : 2*s+i+j+2 = L := by unfold j; omega
  rw [rate,rate,second,second,S.mirror (i := i) (j := j+2) (by omega),
    S.mirror (i := i+1) (j := j+1) (by omega),S.mirror (i := i+2) (j := j) (by omega)]
  ring

theorem decreasing {i j : ℕ} (le : i ≤ j) (fit : 2*(s+j) ≤ L) : S.V j ≤ S.V i := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (S.fall (by omega : 2*(s+j)<L)).trans (ih (by omega))

theorem rate_decreasing {i j : ℕ} (le : i ≤ j) (fit : 2*(s+j+1) ≤ L) : S.rate j ≤ S.rate i := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (S.rate_fall (by omega : 2*(s+j+1)<L)).trans (ih (by omega))

end WilsonStrip

theorem ravel_strips {g : GaugeGroup} (hg : g.IsSimple) {slope : ℝ} (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop, ∀ p s, 3 ≤ s → 2*s ≤ (ravelLattice g slope N p).val →
      ∀ Z : ℝ, Z ≠ 0 → Nonempty (WilsonStrip (fun n => Z^2 * ravelTwoPoint g slope N p n)
        (ravelLattice g slope N p).val s ((N:ℝ)+2)⁻¹) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  filter_upwards [ravel_trace_strict hg hs,eventually_ge_atTop (1:ℕ)] with N h hn p s st fit Z hz
  let L := ravelLattice g slope N p
  have hl : L.val = 2*((p+1)*(N+2)) := ravel_lattice_even slope N p
  have hb := ravel_beta_nonneg (g := g) hs.le N p
  obtain ⟨d,r,w,hr,hw,q⟩ := wilson_quadrature W.haar hl (by nlinarith) hb (by nlinarith)
  refine ⟨⟨by positivity,st,fit,mul_pos (sq_pos_of_ne_zero hz) (h p s (by omega) (by omega)).1,
    fun n le => congrArg (Z^2 * ·) (sliceF_symm (β := W.beta N p) W.haar le),
    d,r,fun i => Z^2*w i,hr,fun i => mul_nonneg (sq_nonneg _) (hw i),?_⟩⟩
  intro n lo hi
  change n+3 ≤ L.val at hi
  have m := q (n-3) (by omega)
  rw [Nat.sub_add_cancel lo,show n-3+1 = n-2 by omega] at m
  simp only [mul_assoc,← Finset.mul_sum]
  exact congrArg (Z^2 * ·) m

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ravel_strips
