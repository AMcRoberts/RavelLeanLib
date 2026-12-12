import Mathlib
import Foundations.Substitutions.Geometry.IntervalTilingEnumeration

/-! Actual interval-tiling endpoint Cauchy series are absolutely summable.
No Galois conjugation of the physical series is used. -/
namespace ActualCauchySummability
open Foundations.Substitutions.Geometry
open MeasureTheory

 theorem summable_int_poisson : Summable (fun n : ℤ => (1+(n:ℝ)^2)⁻¹) := by
  have hs : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa [Real.rpow_two] using
      (Real.summable_one_div_nat_add_rpow (1:ℝ) (2:ℝ)).mpr (by norm_num)
  have hn : Summable (fun n : ℕ => (1+(n:ℝ)^2)⁻¹) := by
    apply Summable.of_norm_bounded (hs.mul_left 2)
    intro n
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+(n:ℝ)^2)⁻¹)]
    rw [← one_div,mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using hn
  · simpa using hn

 theorem poisson_summable_of_separation (x : ℤ → ℝ) (minimum a y : ℝ)
    (hm : 0 < minimum) (hy : 0 < y)
    (hsep : ∀ (n : ℤ), minimum*|(n:ℝ)| ≤ |x n-x 0|) :
    Summable (fun n : ℤ => ((x n-a)^2+y^2)⁻¹) := by
  let K := minimum^2+2*(a-x 0)^2+2*y^2
  let C := K/(minimum^2*y^2)
  have hC : 0 ≤ C := by dsimp [C,K]; positivity
  apply Summable.of_norm_bounded (summable_int_poisson.mul_left C)
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((x n-a)^2+y^2)⁻¹)]
  have htriangle : minimum*|(n:ℝ)| ≤ |x n-a|+|a-x 0| := by
    apply (hsep n).trans
    calc
      _ = |(x n-a)+(a-x 0)| := by congr 1; ring
      _ ≤ _ := by simpa only [Real.norm_eq_abs] using norm_add_le (x n-a) (a-x 0)
  have hsquare := (sq_le_sq₀ (mul_nonneg hm.le (abs_nonneg _))
    (add_nonneg (abs_nonneg _) (abs_nonneg _))).mpr htriangle
  have hcross : (|x n-a|+|a-x 0|)^2 ≤ 2*(x n-a)^2+2*(a-x 0)^2 := by
    nlinarith [sq_nonneg (|x n-a|-|a-x 0|),sq_abs (x n-a),sq_abs (a-x 0)]
  have hquad : minimum^2*(n:ℝ)^2 ≤ 2*(x n-a)^2+2*(a-x 0)^2 := by
    simpa only [mul_pow,sq_abs] using hsquare.trans hcross
  simp only [← one_div]
  rw [mul_one_div]
  dsimp [C]
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hmult := mul_le_mul_of_nonneg_right hquad (sq_nonneg y)
  dsimp [K]
  nlinarith [mul_nonneg (sq_nonneg minimum) (sq_nonneg (x n-a)),
    mul_nonneg (sq_nonneg (a-x 0)) (sq_nonneg (x n-a)),sq_nonneg (y^2)]

variable {A : Type*} {ell : A → ℝ}

 theorem endpoint_distance_lower [Finite A]
    (P : LabelledIntervalPartition A ell) (origin : P.Tile) (minimum : ℝ)
    (hbound : ∀ a, minimum ≤ ell a) (n : ℤ) :
    minimum*|(n:ℝ)| ≤ |P.endpointAt origin n-P.endpointAt origin 0| := by
  have hmono := (P.endpointAt_strictMono origin).monotone
  by_cases hn : 0 ≤ n
  · have hi : (n.toNat:ℤ)=n := Int.toNat_of_nonneg hn
    have hr : (n.toNat:ℝ)=(n:ℝ) := by exact_mod_cast hi
    have hg := P.endpointAt_growth origin minimum hbound 0 n.toNat
    rw [zero_add,hi,hr] at hg
    rw [abs_of_nonneg (by exact_mod_cast hn),abs_of_nonneg (sub_nonneg.mpr (hmono hn))]
    linarith
  · have hle : n ≤ 0 := (not_le.mp hn).le
    have hi : ((-n).toNat:ℤ)=-n := Int.toNat_of_nonneg (neg_nonneg.mpr hle)
    have hr : ((-n).toNat:ℝ)=-(n:ℝ) := by exact_mod_cast hi
    have hg := P.endpointAt_growth origin minimum hbound n (-n).toNat
    rw [hi,add_neg_cancel,hr] at hg
    rw [abs_of_nonpos (by exact_mod_cast hle),abs_of_nonpos (sub_nonpos.mpr (hmono hle))]
    linarith

 theorem endpoint_poisson_summable [Finite A]
    (P : LabelledIntervalPartition A ell) (origin : P.Tile) (a y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℤ => ((P.endpointAt origin n-a)^2+y^2)⁻¹) := by
  obtain ⟨minimum,hm,hbound⟩ := P.uniform_lower_bound
  exact poisson_summable_of_separation (P.endpointAt origin) minimum a y hm hy
    (endpoint_distance_lower P origin minimum hbound)

 noncomputable def kernel (a y t : ℝ) : ℂ := (((a:ℂ)+(y:ℂ)*Complex.I-(t:ℂ))^2)⁻¹

 theorem kernel_norm (a y t : ℝ) : ‖kernel a y t‖ = ((t-a)^2+y^2)⁻¹ := by
  rw [kernel,norm_inv,norm_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,Complex.sub_im,Complex.add_im,Complex.mul_im,mul_zero,
    zero_mul,sub_zero,add_zero,mul_one,zero_add]
  congr 1
  ring

 theorem actual_weighted_curvature_summable [Finite A]
    (P : LabelledIntervalPartition A ell) (origin : P.Tile) (a y B : ℝ) (hy : 0 < y)
    (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ ≤ B) :
    Summable (fun n : ℤ => c n*kernel a y (P.endpointAt origin n)) := by
  apply Summable.of_norm_bounded ((endpoint_poisson_summable P origin a y hy).mul_left B)
  intro n
  rw [norm_mul,kernel_norm]
  exact mul_le_mul_of_nonneg_right (hc n) (inv_nonneg.mpr (by positivity))

 theorem actual_weighted_curvature_norm_summable [Finite A]
    (P : LabelledIntervalPartition A ell) (origin : P.Tile) (a y B : ℝ) (hy : 0 < y)
    (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ ≤ B) :
    Summable (fun n : ℤ => ‖c n*kernel a y (P.endpointAt origin n)‖) := by
  apply Summable.of_norm_bounded ((endpoint_poisson_summable P origin a y hy).mul_left B)
  intro n
  rw [norm_norm,norm_mul,kernel_norm]
  exact mul_le_mul_of_nonneg_right (hc n) (inv_nonneg.mpr (by positivity))

 noncomputable def labelledCurvature [Finite A]
    (P : LabelledIntervalPartition A ell) (origin : P.Tile) (weight : A → ℂ)
    (a y : ℝ) : ℂ :=
    ∑' n : ℤ, weight (P.labelAt origin n)*kernel a y (P.endpointAt origin n)

 theorem labelledCurvature_norm_summable [Finite A]
    (P : LabelledIntervalPartition A ell) (origin : P.Tile) (weight : A → ℂ)
    (a y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℤ => ‖weight (P.labelAt origin n)*kernel a y (P.endpointAt origin n)‖) := by
  classical
  letI := Fintype.ofFinite A
  apply actual_weighted_curvature_norm_summable P origin a y (∑ b, ‖weight b‖) hy
  intro n
  exact Finset.single_le_sum (fun b _ => norm_nonneg (weight b)) (Finset.mem_univ _)

/-- The full physical boundary field is independent of the arbitrary tile
chosen as index zero. The actual labelled endpoints move together. -/
 theorem labelledCurvature_origin_independent [Finite A]
    (P : LabelledIntervalPartition A ell) (origin other : P.Tile) (weight : A → ℂ)
    (a y : ℝ) :
    labelledCurvature P other weight a y = labelledCurvature P origin weight a y := by
  obtain ⟨shift,hshift⟩ := P.indexed_coordinates_change_origin origin other
  unfold labelledCurvature
  have ht (n : ℤ) : weight (P.labelAt other n)*kernel a y (P.endpointAt other n) =
      weight (P.labelAt origin (n+shift))*kernel a y (P.endpointAt origin (n+shift)) := by
    rw [(hshift n).1,(hshift n).2]
  simp_rw [ht]
  exact (Equiv.addRight shift).tsum_eq (fun n : ℤ =>
    weight (P.labelAt origin n)*kernel a y (P.endpointAt origin n))

 noncomputable def anchor (P : LabelledIntervalPartition A ell) : P.Tile :=
    ⟨(P.cover 0).choose,(P.cover 0).choose_spec.1⟩

/-- Canonical actual left-boundary curvature. Its index origin can be
changed by the theorem above. Original labels are retained by weight. -/
 noncomputable def curvature [Finite A] (P : LabelledIntervalPartition A ell)
    (weight : A → ℂ) (a y : ℝ) : ℂ := labelledCurvature P (anchor P) weight a y

#print axioms summable_int_poisson
#print axioms poisson_summable_of_separation
#print axioms endpoint_distance_lower
#print axioms endpoint_poisson_summable
#print axioms actual_weighted_curvature_summable
#print axioms actual_weighted_curvature_norm_summable
#print axioms labelledCurvature_norm_summable
#print axioms labelledCurvature_origin_independent
end ActualCauchySummability
