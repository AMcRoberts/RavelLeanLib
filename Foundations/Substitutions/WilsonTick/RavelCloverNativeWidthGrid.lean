import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthLaw

/-! # Exact cumulative test coordinates on two physical time intervals -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open CloverSplit (nested nested_volume nested_mesh)
open scoped ENNReal

abbrev Q := unitInterval × unitInterval
abbrev Test := C(Q,ℝ)

def cells (N : ℕ) := ⌈((N:ℝ)+2)/16⌉₊
def cut (N : ℕ) (x : unitInterval) := ⌈(x:ℝ)*(((N:ℝ)+2)/16)⌉₊

theorem cut_le (N : ℕ) (x : unitInterval) : cut N x ≤ cells N :=
  Nat.ceil_mono (mul_le_of_le_one_left (by positivity) x.property.2)

theorem cells_fit {N : ℕ} (h : 14 ≤ N) : 8*cells N ≤ N+2 := by
  have e := Nat.ceil_lt_add_one (by positivity : 0 ≤ ((N:ℝ)+2)/16)
  have b : (14:ℝ) ≤ N := by exact_mod_cast h
  unfold cells
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith

def upper (u v : ℝ) : Set Q := {z | 16*u < (z.1:ℝ) ∧ 16*v < (z.2:ℝ)}
theorem upper_meas (u v : ℝ) : MeasurableSet (upper u v) := by
  unfold upper
  exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst) |>.inter
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))).measurableSet

def cumulative (f : Test) (u v : ℝ) := ∫ z in upper u v, f z
def sampleAt (N i : ℕ) := (i:ℝ)/((N:ℝ)+2)

theorem cut_iff (N i : ℕ) (x : unitInterval) :
    i < cut N x ↔ 16*sampleAt N i < (x:ℝ) := by
  rw [cut,Nat.lt_ceil,sampleAt,← mul_div_assoc (16:ℝ),div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

def grid (N : ℕ) (F : ℕ → ℕ → ℝ) (z : Q) :=
  rectangle F (cut N z.1) (cut N z.2) / ((N:ℝ)+2)^2

theorem grid_eq (N : ℕ) (F : ℕ → ℕ → ℝ) (z : Q) :
    grid N F z = (∑ i ∈ Finset.range (cells N), ∑ j ∈ Finset.range (cells N),
      (upper (sampleAt N i) (sampleAt N j)).indicator (fun _ => F i j) z) / ((N:ℝ)+2)^2 := by
  have sub (x : unitInterval) : (Finset.range (cells N)).filter (fun k => k < cut N x) =
      Finset.range (cut N x) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    have := cut_le N x
    omega
  unfold grid rectangle
  rw [← sub z.1,Finset.sum_filter]
  apply congrArg (· / (((N:ℝ)+2)^2))
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < cut N z.1
  · rw [if_pos h,← sub z.2,Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Set.indicator,upper,Set.mem_ofPred_eq,← cut_iff,h,true_and]
  · simp [h,upper,Set.indicator,← cut_iff]

theorem grid_contained (N : ℕ) (F : ℕ → ℕ → ℝ) : Measurable (grid N F) := by
  simp_rw [funext (grid_eq N F)]
  exact (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (upper_meas _ _)).div_const _

def tested (N : ℕ) (F : ℕ → ℕ → ℝ) (f : Test) :=
  (∑ i ∈ Finset.range (cells N), ∑ j ∈ Finset.range (cells N),
    cumulative f (sampleAt N i) (sampleAt N j) * F i j) / ((N:ℝ)+2)^2

theorem tested_eq (N : ℕ) (F : ℕ → ℕ → ℝ) (f : Test) :
    tested N F f = ∫ z, f z * grid N F z := by
  let b := fun i j => upper (sampleAt N i) (sampleAt N j)
  have fi : Integrable (fun z => f z) volume :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi (i j) : Integrable (fun z => f z * (b i j).indicator (fun _ => F i j) z) volume := by
    simp_rw [← Set.indicator_mul_right]
    exact (fi.mul_const _).indicator (upper_meas _ _)
  unfold tested
  simp_rw [grid_eq,← mul_div_assoc,Finset.mul_sum]
  rw [integral_div,integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  apply congrArg (· / (((N:ℝ)+2)^2))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cumulative,← integral_indicator (upper_meas _ _),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  by_cases e : z ∈ b i j <;> simp [Set.indicator,b] at e ⊢

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
