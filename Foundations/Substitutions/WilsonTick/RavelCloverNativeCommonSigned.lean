import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonInterval

/-! # A large signed average over a complete contiguous block -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


def smoothHalf (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (X : ℕ → HalfRead g slope N p)
    (t i : ℕ) : HalfRead g slope N p := fun U => meanAt t (fun j => X j U) i

theorem smooth_cont {X : ℕ → HalfRead g slope N p} (cx : ∀ j, Continuous (X j))
    (t i : ℕ) : Continuous (smoothHalf g slope N p X t i) :=
  (continuous_finsetSum _ fun j _ => cx (i+j)).div_const _

theorem signed_block (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p}
    (cx : ∀ j, Continuous (X j)) {t : ℕ} (tp : 0 < t) {B : ℝ}
    (dp : 4 ≤ cost g slope N p (X 0)) (bp : 0 ≤ B)
    (small : (t:ℝ)^10*B ≤ 1)
    (motion : ∀ j ≤ 5*t, cost g slope N p (traceDiff X 5 j) ≤ B) :
    ∃ u ≤ 5*t, cost g slope N p (X 0) < 4096 * cost g slope N p (smoothHalf g slope N p X t u) := by
  let D := cost g slope N p (X 0)
  let f := fun j => pairing g slope N p (X j) (X 0)
  have pos : 0 < D := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) dp
  have bd (j) (hj : j ≤ 5*t) : |traceDiff f 5 j| ≤ Real.sqrt (B*D) := by
    rw [show traceDiff f 5 j = _ from difference_probe cx (X 0) (cx 0) 5 j]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact ((optimal_cost hs N p (diff_continuous cx 5 j)).1.2 _ (cx 0)).trans
      (mul_le_mul_of_nonneg_right (motion j (by omega)) pos.le)
  have pay : (t:ℝ)^5 * Real.sqrt (B*D) ≤ f 0 / 2 := by
    change _ ≤ D / 2
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (mul_nonneg bp pos.le),← pow_mul]
    change (t:ℝ)^10 * (B * D) ≤ (D/2)^2
    change 4 ≤ D at dp
    nlinarith only [mul_le_mul_of_nonneg_right small pos.le,
      mul_le_mul_of_nonneg_right dp pos.le]
  have large : ∃ u ≤ 5*t, D/64 < |meanAt t f u| := by
    by_contra! all
    have recov := recovery_stable tp (meanAt t f) 5 0 (B := D/64)
      (fun j hj => by rw [zero_add]; exact all j hj)
    rw [recovery_identity] at recov
    have rem := (remainder_gain tp f 5 0 (Real.sqrt_nonneg (B*D))
      (fun j hj => by rw [zero_add]; exact bd j hj)).trans pay
    change |D - remainder t f 5 0| ≤ _ at recov
    change |remainder t f 5 0| ≤ D/2 at rem
    linarith only [pos,(abs_le.mp recov).2,(abs_le.mp rem).2]
  obtain ⟨u,hu,e⟩ := large
  refine ⟨u,hu,?_⟩
  have b := (optimal_cost hs N p (smooth_cont cx t u)).1.2 _ (cx 0)
  have eq : pairing g slope N p (smoothHalf g slope N p X t u) (X 0) = meanAt t f u :=
    pairing_mean X _ cx (cx 0) u t
  rw [eq] at b
  change meanAt t f u ^ 2 ≤ cost g slope N p (smoothHalf g slope N p X t u) * D at b
  have q := pow_lt_pow_left₀ e (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at q
  apply lt_of_mul_lt_mul_right _ pos.le
  change D * D < 4096 * cost g slope N p (smoothHalf g slope N p X t u) * D
  linarith only [q,b]

def blockRead (g : GaugeGroup) (slope : ℝ) (N p c t i : ℕ)
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p n) :=
  let Z := fun j => attach c (fun _ : Fin 1 => x) (advance y j)
  meanAt t (fun j => meanAt t (fun l => (moment g slope N p (join (Z j) (Z l))).re) i) i

theorem block_identity (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y : Sites g slope N p n} {t i : ℕ}
    (fit : ∀ j < t, Fits g slope N p (attach c (fun _ : Fin 1 => x) (advance y (i+j)))) :
    cost g slope N p (smoothHalf g slope N p (inserted g slope N p c x y) t i) =
      blockRead g slope N p c t i x y := by
  let X := inserted g slope N p c x y
  have cx (j) : Continuous (X j) := word_cont _ _ _ _ _
  have h := smooth_cont cx t i
  unfold cost blockRead
  rw [show pairing g slope N p (smoothHalf g slope N p X t i) (smoothHalf g slope N p X t i) =
    _ from pairing_mean X _ cx h i t]
  unfold meanAt
  apply congrArg (· / (t:ℝ))
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [pairing_symm (cx _) h,show pairing g slope N p (smoothHalf g slope N p X t i) (X (i+j)) = _
    from pairing_mean X _ cx (cx _) i t]
  unfold meanAt
  apply congrArg (· / (t:ℝ))
  refine Finset.sum_congr rfl fun l hl => ?_
  dsimp only
  rw [pairing_symm (cx _) (cx _),joined_moment hz (fit j (Finset.mem_range.mp hj))
    (fit l (Finset.mem_range.mp hl)),Complex.ofReal_re]
  rfl

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
