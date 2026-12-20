import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordUniform

/-! # The two averages on the common Wilson cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


variable {M m t i j : ℕ}

def meanHalf (g : GaugeGroup) (slope : ℝ) (N p M : ℕ) (x : Sites g slope N p n)
    (i : ℕ) (U : halfField g slope N p) :=
  meanAt M (fun j => movingHalf g slope N p x j U) i

theorem meanHalf_cont (g : GaugeGroup) (slope : ℝ) (N p M : ℕ)
    (x : Sites g slope N p n) (i : ℕ) :
    Continuous (meanHalf g slope N p M x i) :=
  (continuous_finsetSum _ fun j _ => moving_cont g slope N p x (i+j)).div_const _

def meanCost (g : GaugeGroup) (slope : ℝ) (N p M : ℕ) (x : Sites g slope N p n) (i : ℕ) :=
  pairing g slope N p (meanHalf g slope N p M x i) (meanHalf g slope N p M x i)

theorem pairing_mean (X : ℕ → HalfRead g slope N p) (Y : HalfRead g slope N p)
    (cx : ∀ k, Continuous (X k)) (cy : Continuous Y) (i M : ℕ) :
    pairing g slope N p (fun U => meanAt M (fun j => X j U) i) Y =
      meanAt M (fun j => pairing g slope N p (X j) Y) i := by
  have := law_prob g slope N p
  unfold pairing reflForm meanAt
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul]
  rw [integral_div,integral_finsetSum _ (fun j _ => reflForm_integrable _ (cx (i+j)) cy)]

theorem two_averages (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b}
    (rx : Room g slope N p x m) (ry : Room g slope N p y t)
    (hi : i+M ≤ m) (hj : j+M ≤ t) :
    pairing g slope N p (meanHalf g slope N p M x i) (meanHalf g slope N p M y j) =
      meanAt M (meanAt M (cross g slope N p x y)) (i+j) := by
  rw [show pairing g slope N p (meanHalf g slope N p M x i) (meanHalf g slope N p M y j) = _
    from pairing_mean _ _ (moving_cont g slope N p x) (meanHalf_cont _ _ _ _ _ _ _) i M]
  unfold meanAt
  apply congrArg (· / (M:ℝ))
  refine Finset.sum_congr rfl fun u hu => ?_
  dsimp only
  rw [pairing_symm (moving_cont _ _ _ _ _ _) (meanHalf_cont _ _ _ _ _ _ _)]
  unfold meanHalf
  rw [pairing_mean _ _ (moving_cont _ _ _ _ _) (moving_cont _ _ _ _ _ _)]
  unfold meanAt
  apply congrArg (· / (M:ℝ))
  refine Finset.sum_congr rfl fun v hv => ?_
  have a := Finset.mem_range.mp hu
  have b' := Finset.mem_range.mp hv
  dsimp only
  rw [pairing_symm (moving_cont _ _ _ _ _ _) (moving_cont _ _ _ _ _ _),
    moving_entry hz rx ry (by omega) (by omega),show i+u+(j+v) = i+j+u+v by omega]

theorem means_bound (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b}
    (rx : Room g slope N p x m) (ry : Room g slope N p y t)
    (hi : i+M ≤ m) (hj : j+M ≤ t) :
    |meanAt M (meanAt M (cross g slope N p x y)) (i+j)| ≤
      Real.sqrt (meanCost g slope N p M x i * meanCost g slope N p M y j) := by
  rw [← two_averages hz rx ry hi hj]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (optimal_cost hs N p (meanHalf_cont _ _ _ _ _ _ _)).1.2 _
    (meanHalf_cont _ _ _ _ _ _ _)

end
end Foundations.Substitutions.WilsonTick.CloverNative
