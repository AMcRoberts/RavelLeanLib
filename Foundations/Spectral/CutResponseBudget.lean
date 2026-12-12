import Mathlib

/-! Disjoint accounting of a residual and all its re-read directions. -/

namespace Foundations.Spectral.CutResponseBudget

open scoped BigOperators

section Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type*} [Fintype I]

def synthesis (b : I → H) (c : I → ℝ) : H := ∑ i, c i • b i

/-- The responses to a whole family of witnesses share one squared-norm
budget. The normal equations account for overlapping witness directions. -/
theorem gram_accounting (x : H) (b : I → H) (c : I → ℝ)
    (normal : ∀ i, inner ℝ (synthesis b c) (b i) = inner ℝ x (b i)) :
    ‖x‖ ^ 2 = ‖synthesis b c‖ ^ 2 + ‖x - synthesis b c‖ ^ 2 := by
  have orth : inner ℝ (x - synthesis b c) (synthesis b c) = 0 := by
    have e : synthesis b c = ∑ i, c i • b i := rfl
    calc
      _ = inner ℝ (x - synthesis b c) (∑ i, c i • b i) :=
        congrArg (fun y => inner ℝ (x - synthesis b c) y) e
      _ = ∑ i, c i * inner ℝ (x - synthesis b c) (b i) := by
        simp only [inner_sum, real_inner_smul_right]
      _ = 0 := Finset.sum_eq_zero fun i _ => by
        rw [inner_sub_left, normal i, sub_self, mul_zero]
  have h := norm_add_sq_real (x - synthesis b c) (synthesis b c)
  rw [sub_add_cancel, orth] at h
  linarith only [h]

theorem response_direction_bound (x : H) (b : I → H) (c : I → ℝ) :
    (∑ i, c i * inner ℝ x (b i)) ^ 2 ≤ ‖x‖ ^ 2 * ‖synthesis b c‖ ^ 2 := by
  have e : inner ℝ x (synthesis b c) = ∑ i, c i * inner ℝ x (b i) := by
    simp only [synthesis, inner_sum, real_inner_smul_right]
  rw [← e, ← mul_pow]
  have h := abs_real_inner_le_norm x (synthesis b c)
  rw [← sq_abs (inner ℝ x (synthesis b c))]
  gcongr

end Gram

section FiniteCuts

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Exact loss between two cuts, with the old and new masses supplied by
the same joint law. The residual is re-read by its baseline conditional
mean; zero-mass columns are allowed. -/
theorem variance_cut (J : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ)
    (read : ∀ y, (∑ x, J x y) * g y = ∑ x, J x y * f x) :
    (∑ x, (∑ y, J x y) * f x ^ 2) -
        (∑ y, (∑ x, J x y) * g y ^ 2) =
      ∑ x, ∑ y, J x y * (f x - g y) ^ 2 := by
  classical
  have expanse (x : X) (y : Y) :
      J x y * (f x - g y) ^ 2 =
        J x y * f x ^ 2 + (J x y * g y ^ 2 - (J x y * f x) * (2 * g y)) := by ring
  have sumRead (y : Y) :
      (∑ x, J x y * f x) * (2 * g y) = 2 * ((∑ x, J x y) * g y ^ 2) := by
    rw [← read y]
    ring
  simp_rw [expanse, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x y => J x y * g y ^ 2),
    Finset.sum_comm (f := fun x y => (J x y * f x) * (2 * g y))]
  simp_rw [← Finset.sum_mul, sumRead, ← Finset.mul_sum]
  ring

/-- The cut losses telescope through arbitrary branchings. The total is
charged once, to the starting residual. -/
theorem cut_losses_account (mass loss : ℕ → ℝ)
    (step : ∀ j, loss j = mass j - mass (j + 1)) (m : ℕ) :
    (∑ j ∈ Finset.range m, loss j) + mass m = mass 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, step m]
      linarith only [ih]

end FiniteCuts

section Tilt

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exp_moment_derivative (μ : Measure Ω) (a v : Ω → ℝ)
    (ha : Integrable a μ) (hv : Measurable v) {B : ℝ}
    (bounded : ∀ x, |v x| ≤ B) :
    HasDerivAt (fun t : ℝ => ∫ x, a x * Real.exp (t * v x) ∂μ)
      (∫ x, a x * v x ∂μ) 0 := by
  let slope (t : ℝ) (x : Ω) := a x * (Real.exp (t * v x) * v x)
  have hm (t : ℝ) : AEStronglyMeasurable (fun x => a x * Real.exp (t * v x)) μ :=
    ha.aestronglyMeasurable.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul hv)).aestronglyMeasurable
  have hs : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (-1 : ℝ) 1,
      ‖slope t x‖ ≤ (Real.exp B * B) * ‖a x‖ := by
    refine Eventually.of_forall fun x t ht => ?_
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have htv : t * v x ≤ B := calc
      _ ≤ |t * v x| := le_abs_self _
      _ ≤ B := by
        rw [abs_mul]
        simpa using mul_le_mul ht' (bounded x) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hexp := Real.exp_le_exp.mpr htv
    unfold slope
    rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _),
      mul_comm (Real.exp B * B)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hexp (bounded x) (abs_nonneg _) (Real.exp_nonneg _)) (norm_nonneg _)
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun z => a x * Real.exp (z * v x)) (slope t x) t := by
    refine Eventually.of_forall fun x t _ => ?_
    simpa [slope] using (((hasDerivAt_id t).mul_const (v x)).exp.const_mul (a x))
  have hzero : Integrable (fun x => a x * Real.exp ((0 : ℝ) * v x)) μ := by simpa using ha
  have hmzero : AEStronglyMeasurable (slope 0) μ := by
    simp only [slope, zero_mul, Real.exp_zero, one_mul]
    exact ha.aestronglyMeasurable.mul hv.aestronglyMeasurable
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall hm) hzero hmzero hbound
    (ha.norm.const_mul (Real.exp B * B)) hdiff
  simpa [slope] using H.2

/-- A finite endpoint edit is an exponential tilt of the middle law.
Along the tilt the response is the centered moment in the same law. -/
theorem tilt_response (μ : Measure Ω) [IsProbabilityMeasure μ] (a v : Ω → ℝ)
    (ha : Integrable a μ) (hv : Measurable v) {B : ℝ}
    (bounded : ∀ x, |v x| ≤ B) :
    HasDerivAt
      (fun t : ℝ => (∫ x, a x * Real.exp (t * v x) ∂μ) /
        (∫ x, Real.exp (t * v x) ∂μ))
      ((∫ x, a x * v x ∂μ) - (∫ x, a x ∂μ) * (∫ x, v x ∂μ)) 0 := by
  have hn := exp_moment_derivative μ a v ha hv bounded
  have hd := exp_moment_derivative μ (fun _ => 1) v (integrable_const _) hv bounded
  simp only [one_mul] at hd
  have hnz : (∫ x, Real.exp ((0 : ℝ) * v x) ∂μ) ≠ 0 := by simp
  simpa using hn.fun_div hd hnz

/-- Sharp bound for the chi-square price of a normalized, bounded change
of weight. It depends on the range of the weight on the bridge. -/
theorem tilt_price (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Ω → ℝ)
    (hq : Integrable q μ) (hq2 : Integrable (fun x => q x ^ 2) μ) {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (range : ∀ x, lo ≤ q x ∧ q x ≤ hi) :
    (∫ x, q x ^ 2 ∂μ) / (∫ x, q x ∂μ) ^ 2 - 1 ≤
      (hi - lo) ^ 2 / (4 * (lo * hi)) := by
  let m := ∫ x, q x ∂μ
  have hm : lo ≤ m := by
    have h := integral_mono (integrable_const lo) hq (fun x => (range x).1)
    simpa [m] using h
  have hm0 : 0 < m := hlo.trans_le hm
  have hp : 0 < lo * hi := mul_pos hlo (hlo.trans_le hhi)
  have hmul : (∫ x, q x ^ 2 ∂μ) ≤ (lo + hi) * m - lo * hi := by
    have h := integral_mono hq2 ((hq.const_mul (lo + hi)).sub (integrable_const (lo * hi)))
      (fun x => by
        change q x ^ 2 ≤ (lo + hi) * q x - lo * hi
        have hx := mul_nonneg (sub_nonneg.mpr (range x).1) (sub_nonneg.mpr (range x).2)
        nlinarith only [hx])
    simpa only [m, Pi.sub_apply, integral_sub (hq.const_mul (lo + hi))
      (integrable_const (lo * hi)), integral_const_mul, integral_const, probReal_univ, one_smul]
      using h
  change (∫ x, q x ^ 2 ∂μ) / m ^ 2 - 1 ≤ _
  calc
    _ ≤ ((lo + hi) * m - lo * hi) / m ^ 2 - 1 :=
      sub_le_sub_right (div_le_div_of_nonneg_right hmul (sq_nonneg _)) _
    _ ≤ _ := by
      apply (sub_le_iff_le_add).mpr
      have hden : 0 < 4 * (lo * hi) := mul_pos (by norm_num) hp
      rw [show (hi - lo) ^ 2 / (4 * (lo * hi)) + 1 =
        ((hi - lo) ^ 2 + 4 * (lo * hi)) / (4 * (lo * hi)) by
          field_simp [hlo.ne', (hlo.trans_le hhi).ne']]
      apply (div_le_div_iff₀ (sq_pos_of_pos hm0) hden).2
      nlinarith only [sq_nonneg ((lo + hi) * m - 2 * lo * hi)]

end Tilt

section Block

open MeasureTheory

variable {I X : Type*} [Fintype I] [MeasurableSpace X]
variable {E : I → Type*} [∀ i, MeasurableSpace (E i)]

/-- With the exterior fixed, separated interior links have product laws.
The density of the changed exterior enters once. Every interior link
contributes its own second likelihood moment conditional on that exterior. -/
theorem separated_block_price (ν : Measure X) (μ : (x : X) → (i : I) → Measure (E i))
    [∀ x i, SigmaFinite (μ x i)] (exterior : X → ℝ)
    (interior : X → (i : I) → E i → ℝ) :
    (∫ x, ∫ y, (exterior x * ∏ i, interior x i (y i)) ^ 2 ∂(Measure.pi (μ x)) ∂ν) =
      ∫ x, exterior x ^ 2 * ∏ i, (∫ y, interior x i y ^ 2 ∂(μ x i)) ∂ν := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [mul_pow, ← Finset.prod_pow, integral_const_mul]
    rw [integral_fintype_prod_eq_prod (fun i y => interior x i y ^ 2)]

end Block

end Foundations.Spectral.CutResponseBudget
