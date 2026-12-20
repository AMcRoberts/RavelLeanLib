import Mathlib

/-!
# A finite measure attaining the native positive mass gap

External mathematical inputs are exactly the finite eigenvalue ledger of
`CompletePacket.neutralH`, its attained minimum `neutralGroundEnergy`, and
positivity of that minimum and of `NativeMass`'s `speedSquared` (as established
in Model/NeutralSpectrum.lean, Model/PisotMassGap.lean and Model/NativeMass.lean).

This is a standalone finite atomic measure construction. It does not assume
or assert a Wilson clover trace, UV calibration, a physical hierarchy, or a
Yang--Mills identification. The hypotheses are on the genuine eigenvalues,
not on a proposed measure. A count with multiplicity is used rather than an
arbitrarily placed Dirac mass at the gap.
-/
namespace NativeMassMeasure
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance classicalDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {ι : Type*} [Fintype ι]

def atomic (e : ι → ℝ) (w : ι → ℝ≥0∞) : Measure ℝ :=
  ∑ i, w i • Measure.dirac (e i)

theorem atomic_apply (e : ι → ℝ) (w : ι → ℝ≥0∞)
    (A : Set ℝ) (hA : MeasurableSet A) :
    atomic e w A = ∑ i, if e i ∈ A then w i else 0 := by
  classical
  simp only [atomic, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hA]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : e i ∈ A <;> simp [h]

theorem atomic_total (e : ι → ℝ) (w : ι → ℝ≥0∞) :
    atomic e w univ = ∑ i, w i := by
  rw [atomic_apply e w univ MeasurableSet.univ]
  simp

theorem atomic_finite (e : ι → ℝ) (w : ι → ℝ≥0∞)
    (hw : ∀ i, w i ≠ ⊤) : atomic e w univ ≠ ⊤ := by
  rw [atomic_total]
  exact ENNReal.sum_ne_top.mpr (fun i _ => hw i)

theorem atomic_below_zero (e : ι → ℝ) (w : ι → ℝ≥0∞) (m : ℝ)
    (h : ∀ i, m ≤ e i) : atomic e w (Iio m) = 0 := by
  rw [atomic_apply e w (Iio m) measurableSet_Iio]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  exact if_neg (show e i ∉ Iio m from not_lt_of_ge (h i))

theorem atomic_at_least_weight (e : ι → ℝ) (w : ι → ℝ≥0∞) (i : ι) :
    w i ≤ atomic e w {e i} := by
  classical
  rw [atomic_apply e w {e i} (measurableSet_singleton (e i))]
  let f : ι → ℝ≥0∞ := fun j => if e j ∈ ({e i} : Set ℝ) then w j else 0
  change w i ≤ ∑ j, f j
  have hi : f i = w i := by simp [f]
  have hsum : f i ≤ ∑ j, f j := by
    exact Finset.single_le_sum (f := f)
      (fun j _ => (bot_le : (0 : ℝ≥0∞) ≤ f j)) (Finset.mem_univ i)
  rw [hi] at hsum
  exact hsum

/-- Normalization and a nonzero bottom atom for any appropriate spectral weights. -/
theorem normalized_mass_measure (e : ι → ℝ) (w : ι → ℝ≥0∞)
    (E0 c2 : ℝ) (hE : 0 < E0) (hc : 0 < c2)
    (hmin : ∀ i, E0 ≤ e i) (i0 : ι) (hi : e i0 = E0)
    (hw : 0 < w i0) (hnorm : ∑ i, w i = 1) :
    ∃ μ : Measure ℝ, μ univ = 1 ∧ μ (Iio (E0/c2)) = 0 ∧
      0 < μ {E0/c2} ∧ 0 < E0/c2 := by
  let mass : ι → ℝ := fun i => e i / c2
  refine ⟨atomic mass w, ?_, ?_, ?_, div_pos hE hc⟩
  · rw [atomic_total, hnorm]
  · exact atomic_below_zero mass w (E0/c2)
      (fun i => div_le_div_of_nonneg_right (hmin i) hc.le)
  · have h := atomic_at_least_weight mass w i0
    have eq : mass i0 = E0/c2 := by simp [mass, hi]
    rw [eq] at h
    exact hw.trans_le h

/-- Count every actual eigenvalue with multiplicity; this guarantees the bottom
atom without any arbitrary choice of observable or ground-state eigenvector. -/
theorem native_counting_measure (e : ι → ℝ) (E0 c2 : ℝ)
    (hE : 0 < E0) (hc : 0 < c2) (hmin : ∀ i, E0 ≤ e i)
    (i0 : ι) (hi : e i0 = E0) :
    ∃ μ : Measure ℝ, μ univ ≠ ⊤ ∧ μ (Iio (E0/c2)) = 0 ∧
      0 < μ {E0/c2} ∧ 0 < E0/c2 := by
  let mass : ι → ℝ := fun i => e i / c2
  let w : ι → ℝ≥0∞ := fun _ => 1
  refine ⟨atomic mass w, atomic_finite mass w (fun _ => ENNReal.one_ne_top), ?_, ?_,
    div_pos hE hc⟩
  · exact atomic_below_zero mass w (E0/c2)
      (fun i => div_le_div_of_nonneg_right (hmin i) hc.le)
  · have h := atomic_at_least_weight mass w i0
    have eq : mass i0 = E0/c2 := by simp [mass, hi]
    rw [eq] at h
    exact (show 0 < w i0 by norm_num [w]).trans_le h

/-- The finite mass ledger gives the exponential decay estimate directly. -/
theorem finite_laplace_bound (e w : ι → ℝ) (m t : ℝ)
    (hm : ∀ i, m ≤ e i) (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t) :
    (∑ i, w i * Real.exp (-t * e i)) ≤
      (∑ i, w i) * Real.exp (-t * m) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hm i) (neg_nonpos.mpr ht))

end
end NativeMassMeasure

#print axioms NativeMassMeasure.atomic_apply
#print axioms NativeMassMeasure.atomic_total
#print axioms NativeMassMeasure.atomic_finite
#print axioms NativeMassMeasure.atomic_below_zero
#print axioms NativeMassMeasure.atomic_at_least_weight
#print axioms NativeMassMeasure.normalized_mass_measure
#print axioms NativeMassMeasure.native_counting_measure
#print axioms NativeMassMeasure.finite_laplace_bound
