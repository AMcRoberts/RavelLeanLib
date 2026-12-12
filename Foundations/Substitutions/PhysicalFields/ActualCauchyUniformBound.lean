import Mathlib
import Foundations.Substitutions.PhysicalFields.ActualSubstitutionCauchyRefinement

/-! A source-uniform bound for the ACTUAL two-sided Cauchy endpoint series.
It follows from positive finite original lengths and actual tile ownership;
bounded source observables are not assumed as an analytic premise. -/
namespace ActualCauchyUniformBound
open Foundations.Substitutions.Geometry ActualCauchySummability
open ActualSubstitutionCauchyRefinement MeasureTheory
open scoped BigOperators
noncomputable section
variable {A : Type*} {ell : A → ℝ}

theorem anchor_bounds (P : LabelledIntervalPartition A ell) (L : ℝ)
    (hmax : ∀ a, ell a ≤ L) : |(anchor P).val.1| ≤ L := by
  have ha : (anchor P).val.1 ≤ 0 ∧ 0 < (anchor P).val.1+ell (anchor P).val.2 :=
    (P.cover 0).choose_spec.2
  rw [abs_of_nonpos ha.1]
  have hm := hmax (anchor P).val.2
  linarith

/-- Explicit integer Poisson majorant, uniform in all endpoint positions
satisfying the actual spacing bound relative to the zero-owning tile. -/
theorem poisson_uniform_majorant (m L y x n : ℝ) (hm : 0 < m) (hy : y ≠ 0)
    (hL : 0 ≤ L) (hsep : m*|n| ≤ |x|+L) :
    (x^2+y^2)⁻¹ ≤ ((m^2+2*L^2+2*y^2)/(m^2*y^2))*(1+n^2)⁻¹ := by
  have hsquare := (sq_le_sq₀ (mul_nonneg hm.le (abs_nonneg _))
    (add_nonneg (abs_nonneg _) hL)).mpr hsep
  have hquad : m^2*n^2 ≤ 2*x^2+2*L^2 := by
    nlinarith [sq_abs n,sq_abs x,sq_nonneg (|x|-L)]
  have hmult := mul_le_mul_of_nonneg_right hquad (sq_nonneg y)
  have hy2 : 0 < y^2 := sq_pos_of_ne_zero hy
  simp only [←one_div]
  rw [mul_one_div,div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg x),
    mul_nonneg (sq_nonneg L) (sq_nonneg x),sq_nonneg (y^2)]

/-- The same constants work for every actual partition with these ORIGINAL
lengths, independent of its chosen source point or endpoint origin. -/
theorem uniform_curvature_bound [Finite A]
    (P : LabelledIntervalPartition A ell) (weight : A → ℂ) (m L W : ℝ)
    (hm : 0 < m) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hmin : ∀ a, m ≤ ell a) (hmax : ∀ a, ell a ≤ L)
    (hweight : ∀ a, ‖weight a‖ ≤ W) (y : ℝ) (hy : y ≠ 0) :
    ‖curvature P weight 0 y‖ ≤
      (W*((m^2+2*L^2+2*y^2)/(m^2*y^2)))*(∑' n : ℤ, (1+(n:ℝ)^2)⁻¹) := by
  let C : ℝ := (m^2+2*L^2+2*y^2)/(m^2*y^2)
  have h0 := anchor_bounds P L hmax
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs := summable_int_poisson.mul_left (W*C)
  have hb (n : ℤ) : ‖weight (P.labelAt (anchor P) n)*kernel 0 y (P.endpointAt (anchor P) n)‖ ≤
      (W*C)*(1+(n:ℝ)^2)⁻¹ := by
    have hsep : m*|(n:ℝ)| ≤ |P.endpointAt (anchor P) n|+L := by
      have hd := endpoint_distance_lower P (anchor P) m hmin n
      have htri := abs_sub (P.endpointAt (anchor P) n) (P.endpointAt (anchor P) 0)
      have hz : P.endpointAt (anchor P) 0=(anchor P).val.1 := by
        simp [LabelledIntervalPartition.endpointAt,LabelledIntervalPartition.tileAt]
      rw [hz] at hd htri
      linarith
    have hp := poisson_uniform_majorant m L y (P.endpointAt (anchor P) n) (n:ℝ) hm hy hL hsep
    rw [norm_mul,kernel_norm]
    simp only [sub_zero]
    calc
      _ ≤ W*((P.endpointAt (anchor P) n)^2+y^2)⁻¹ :=
        mul_le_mul_of_nonneg_right (hweight _) (by positivity)
      _ ≤ W*(C*(1+(n:ℝ)^2)⁻¹) := mul_le_mul_of_nonneg_left hp hW
      _ = _ := by ring
  have h := tsum_of_norm_bounded hs.hasSum hb
  change ‖curvature P weight 0 y‖ ≤ _ at h
  simpa only [tsum_mul_left,C] using h

/-- Finite positive original lengths CONSTRUCT one uniform bound. No
bounded-discrepancy, Pisot/unit, or primitive-substitution premise is used. -/
theorem exists_uniform_curvature_bound [Fintype A]
    (ell : A → ℝ) (hell : ∀ a, 0 < ell a) (weight : A → ℂ) (y : ℝ) (hy : y ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : LabelledIntervalPartition A ell, ‖curvature P weight 0 y‖ ≤ B := by
  classical
  obtain ⟨m,hm,hmin⟩ := SelfReplicatingTiling.exists_pos_le_of_finite
    (Set.univ : Set A) Set.finite_univ ell (fun a _ => hell a)
  let L : ℝ := ∑ a : A, ell a
  let W : ℝ := ∑ a : A, ‖weight a‖
  have hL : 0 ≤ L := Finset.sum_nonneg (fun a _ => (hell a).le)
  have hW : 0 ≤ W := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  have hmax (a : A) : ell a ≤ L := Finset.single_le_sum (fun b _ => (hell b).le) (Finset.mem_univ a)
  have hweight (a : A) : ‖weight a‖ ≤ W :=
    Finset.single_le_sum (fun b _ => norm_nonneg _) (Finset.mem_univ a)
  let B : ℝ := (W*((m^2+2*L^2+2*y^2)/(m^2*y^2)))*(∑' n : ℤ, (1+(n:ℝ)^2)⁻¹)
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro P
  exact (uniform_curvature_bound P weight m L W hm hL hW
    (fun a => hmin a (Set.mem_univ a)) hmax hweight y hy).trans (le_abs_self B)

/-- Measurability is the explicit remaining source/Borel obligation;
finite-measure L2 integrability is DERIVED from the actual uniform bound. -/
theorem source_memLp_of_measurable {X : Type*} [MeasurableSpace X]
    [Fintype A] (mu : Measure X) [IsFiniteMeasure mu]
    (ell : A → ℝ) (hell : ∀ a, 0 < ell a)
    (P : X → LabelledIntervalPartition A ell) (weight : A → ℂ)
    (y : ℝ) (hy : y ≠ 0)
    (hMeas : AEStronglyMeasurable (fun x => curvature (P x) weight 0 y) mu) :
    MemLp (fun x => curvature (P x) weight 0 y) 2 mu := by
  obtain ⟨B,hB,hbound⟩ := exists_uniform_curvature_bound ell hell weight y hy
  exact MemLp.of_bound hMeas B (ae_of_all _ (fun x => hbound (P x)))

#print axioms anchor_bounds
#print axioms poisson_uniform_majorant
#print axioms uniform_curvature_bound
#print axioms exists_uniform_curvature_bound
#print axioms source_memLp_of_measurable
end
end ActualCauchyUniformBound
