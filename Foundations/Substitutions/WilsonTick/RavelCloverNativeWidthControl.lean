import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthOverlap

/-! # Uniform primitive estimates by subtracting two physical windows -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open CloverSplit (nested nested_volume nested_mesh)
open scoped ENNReal

variable {N p : ℕ}

def prefixSum (f : ℕ → ℝ) (i t : ℕ) := ∑ j ∈ Finset.range t, f (i+j)

theorem prefixSum_sub (f : ℕ → ℝ) (i j t : ℕ) :
    prefixSum f i j = prefixSum f i (j+t) - prefixSum f (i+j) t := by
  simp only [prefixSum,Finset.sum_range_add,Nat.add_assoc,add_sub_cancel_right]

theorem prefixSum_eq (f : ℕ → ℝ) (i t : ℕ) :
    prefixSum f i t = (t:ℝ) * meanAt t f i := by
  by_cases h : t = 0
  · simp [h,prefixSum]
  exact (mul_div_cancel₀ _ (by exact_mod_cast h : (t:ℝ) ≠ 0)).symm

def BoxBound (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (X : ℕ → HalfRead g slope N p) (A : ℝ) (t : ℕ) :=
  ∀ i ≤ N+2, cost g slope N p (smoothHalf g slope N p X t i) ≤ A^2

theorem bounded_prefixSum (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p}
    (cx : ∀ i, Continuous (X i)) {A : ℝ} (ap : 0 ≤ A)
    {t i : ℕ} (hi : i ≤ N+2) (bd : BoxBound g slope N p X A t)
    {Z : HalfRead g slope N p} (cz : Continuous Z) :
    |prefixSum (fun j => pairing g slope N p (X j) Z) i t| ≤
      t * (A * Real.sqrt (cost g slope N p Z)) := by
  rw [prefixSum_eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← pairing_mean X _ cx cz]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (show 0 ≤ cost g slope N p Z from pairing_nonneg hs N p cz)]
  exact ((optimal_cost hs N p (smooth_cont cx t i)).1.2 _ cz).trans
    (mul_le_mul_of_nonneg_right (bd i hi) (pairing_nonneg hs N p cz))

theorem primitive (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p}
    (cx : ∀ i, Continuous (X i)) {A : ℝ} (ap : 0 ≤ A)
    {i j t : ℕ} (hi : i+j ≤ N+2) (ht : j+t ≤ N+2)
    (a : BoxBound g slope N p X A t) (b : BoxBound g slope N p X A (j+t))
    {Z : HalfRead g slope N p} (cz : Continuous Z) :
    |prefixSum (fun j => pairing g slope N p (X j) Z) i j| ≤
      2*((N:ℝ)+2)*A * Real.sqrt (cost g slope N p Z) := by
  rw [prefixSum_sub _ i j t]
  refine (abs_sub _ _).trans ((add_le_add (bounded_prefixSum hs cx ap
    (by omega : i ≤ N+2) b cz) (bounded_prefixSum hs cx ap hi a cz)).trans ?_)
  rw [← add_mul]
  have le : ((j+t:ℕ):ℝ)+t ≤ 2*((N:ℝ)+2) := by exact_mod_cast (by omega : j+t+t ≤ 2*(N+2))
  exact (mul_le_mul_of_nonneg_right le (by positivity :
    0 ≤ A * Real.sqrt (cost g slope N p Z))).trans_eq (by ring)

variable {m o : ℕ → ℕ}

def PrimitiveBound (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (X : ℕ → HalfRead g slope N p) (A : ℝ) :=
  ∀ i j : ℕ, i+j ≤ N+2 → 8*j ≤ N+2 → ∀ Z : HalfRead g slope N p, Continuous Z →
    |prefixSum (fun a => pairing g slope N p (X a) Z) i j| ≤
      2*((N:ℝ)+2)*A * Real.sqrt (cost g slope N p Z)

theorem primitive_uniform (hs : 0 ≤ slope)
    (P : ∀ N p, (ℕ → HalfRead g slope N p) → Prop)
    (cont : ∀ N p X, P N p X → ∀ i, Continuous (X i))
    (each : ∀ r ∈ Ioo (0:ℝ) 1, ∃ B : ℕ, ∀ᶠ a in nested,
      ∀ X, P (m a.2) (o a.1) X →
        BoxBound g slope (m a.2) (o a.1) X B (oddScale r (m a.2))) :
    ∃ B : ℕ, ∀ᶠ a in nested, ∀ X, P (m a.2) (o a.1) X →
      PrimitiveBound g slope (m a.2) (o a.1) X B := by
  let Q := fun (a : ℕ × ℕ) (i t : ℕ) => ∀ X, P (m a.2) (o a.1) X →
    BoxBound g slope (m a.2) (o a.1) X i t
  have inc : ∀ a i j, i ≤ j → ∀ t, Q a i t → Q a j t := by
    intro a i j le t h X mem u hu
    exact (h X mem u hu).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr le) _)
  obtain ⟨B,h⟩ := paired_widths (m := m) Q inc each
  refine ⟨B,?_⟩
  filter_upwards [h] with a good X mem i j hi hj Z cz
  obtain ⟨t,ht,hu,size⟩ := good j hj
  exact primitive hs (cont _ _ _ mem) (Nat.cast_nonneg _) hi size (ht X mem) (hu X mem) cz
end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
