import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordPlacement

/-! # A single probability density carrying every observed Gram entry -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace History
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → C(Ω,ℝ))


def budget (i : ℕ) := ((1:ℝ)/2)^i / 4

theorem budget_pos (i : ℕ) : 0 < budget i := by unfold budget; positivity

def gram (i j : ℕ) := ∫ x, F i x * F j x ∂μ

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem diag_nn (i : ℕ) : 0 ≤ gram μ F i i := integral_nonneg fun _ => mul_self_nonneg _

def amp (i : ℕ) := Real.sqrt (budget i / (1 + gram μ F i i))

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem amp_pos (i : ℕ) : 0 < amp μ F i :=
  Real.sqrt_pos.mpr (div_pos (budget_pos i) (add_pos_of_pos_of_nonneg one_pos (diag_nn μ F i)))

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem amp_identity (i : ℕ) :
    amp μ F i ^ 2 + amp μ F i ^ 2 * gram μ F i i = budget i := by
  have h := add_pos_of_pos_of_nonneg one_pos (diag_nn μ F i)
  rw [← mul_one_add,amp,Real.sq_sqrt (div_pos (budget_pos i) h).le,div_mul_cancel₀ _ h.ne']

def reserve (N : ℕ) := 1 - ∑ i ∈ Finset.range N, amp μ F i ^ 2 * gram μ F i i

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem reserve_lower (N : ℕ) : 1/2 ≤ reserve μ F N := by
  have b : (∑ i ∈ Finset.range N, amp μ F i ^ 2 * gram μ F i i) ≤
      ∑ i ∈ Finset.range N, budget i := Finset.sum_le_sum fun i _ => by
    linarith only [amp_identity μ F i,sq_nonneg (amp μ F i)]
  unfold budget at b
  rw [← Finset.sum_div] at b
  unfold reserve
  linarith only [b,sum_geometric_two_le N]

def density (N : ℕ) (x : Ω) :=
  reserve μ F N + ∑ i ∈ Finset.range N, (amp μ F i * F i x)^2

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem density_cont (N : ℕ) : Continuous (density μ F N) := by
  unfold density
  fun_prop

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem density_pos (N : ℕ) (x : Ω) : 0 < density μ F N x :=
  add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num) (reserve_lower μ F N))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem mass_one (N : ℕ) : ∫ x, density μ F N x ∂μ = 1 := by
  have h (i : ℕ) : Integrable (fun x => (amp μ F i * F i x)^2) μ :=
    (((F i).continuous.const_mul _).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e (i : ℕ) : (∫ x, (amp μ F i * F i x)^2 ∂μ) = amp μ F i ^ 2 * gram μ F i i := by
    simp_rw [mul_pow, pow_two (F i _), integral_const_mul]
    rfl
  unfold density
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => h i),
    integral_finsetSum _ fun i _ => h i]
  simp only [e,integral_const,probReal_univ,one_smul,reserve,sub_add_cancel]

abbrev Cube := ℕ → Set.Icc (-1:ℝ) 1

def coord (N i : ℕ) (x : Ω) :=
  if i < N then (amp μ F i * F i x) / Real.sqrt (density μ F N x) else 0

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem coord_le (N i : ℕ) (x : Ω) : |coord μ F N i x| ≤ 1 := by
  unfold coord
  split
  next hi =>
    have p := density_pos μ F N x
    rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr p),div_le_iff₀ (Real.sqrt_pos.mpr p),one_mul]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j => (amp μ F j * F j x)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_range.mpr hi)).trans
        (le_add_of_nonneg_left ((by norm_num : (0:ℝ) ≤ 1/2).trans (reserve_lower μ F N)))
  next => simp

def encode (N : ℕ) (x : Ω) : Cube := fun i => ⟨_,abs_le.mp (coord_le μ F N i x)⟩

omit [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
theorem encode_cont (N : ℕ) : Continuous (encode μ F N) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  unfold coord
  by_cases h : i < N
  · simp only [if_pos h]
    exact ((F i).continuous.const_mul _).div (density_cont μ F N).sqrt
      (fun x => (Real.sqrt_pos.mpr (density_pos μ F N x)).ne')
  · simp only [if_neg h]
    exact continuous_const

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
