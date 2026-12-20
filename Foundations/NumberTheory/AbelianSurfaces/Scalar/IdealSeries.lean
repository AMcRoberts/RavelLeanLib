/- Ravel Project, various models
Expand the Dedekind series as a sum on integral ideals. We stay on
the real half-line to the right of the pole throughout. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
open NumberField Ideal Filter Topology Asymptotics
noncomputable section
variable (K : Type) [Field K] [NumberField K]

def count (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
def term (s : ℝ) (I : Ideal (𝓞 K)) : ℝ := ((absNorm I : ℝ)^s)⁻¹
def byNorm (s : ℝ) (n : ℕ) : ℝ := (count K n : ℝ) / (n:ℝ)^s

theorem count_limit :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (count K k : ℝ)) / (n:ℝ))
      atTop (𝓝 (dedekindZeta_residue K)) := by
  unfold count
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply,Nat.cast_le,← Nat.cast_sum]
  congr
  rw [← add_left_inj 1,← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

variable {s : ℝ} (hs : 1 < s)
include hs

theorem grouped (n : ℕ) :
    LSeries.term (fun n => (count K n : ℂ)) s n = (byNorm K s n : ℂ) := by
  rw [LSeries.term_def,byNorm]
  split
  · rename_i e
    rw [e,Nat.cast_zero,Real.zero_rpow (by linarith : s ≠ 0),div_zero,Complex.ofReal_zero]
  · rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_cpow (by positivity),
      Complex.ofReal_natCast]

theorem group_summable : Summable (byNorm K s) := by
  have h : LSeriesSummable (fun n => (count K n : ℂ)) s := by
    have e := LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n => (count K n : ℝ)) (r := 1) (s := s)
      (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
        (a := dedekindZeta_residue K) (by simpa using count_limit K))
      (fun _ => by positivity) zero_le_one (by simpa using hs)
    simpa using e
  have a : Summable (LSeries.term (fun n => (count K n : ℂ)) s) := h
  apply Complex.summable_ofReal.mp
  exact a.congr (grouped K hs)

omit hs in
theorem fiber_sum (n : ℕ) :
    (∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, term K s I.val) = byNorm K s n := by
  have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := finite_setOfPred_absNorm_eq n
  have e (I : {I : Ideal (𝓞 K) // absNorm I = n}) : term K s I.val = ((n:ℝ)^s)⁻¹ := by
    rw [term,I.property]
  simp_rw [e]
  rw [tsum_const,nsmul_eq_mul,byNorm,div_eq_mul_inv,count]

theorem summable : Summable (term K s) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  apply e.summable_iff.mp
  apply (summable_sigma_of_nonneg (fun _ => by unfold Function.comp term; positivity)).mpr
  constructor
  · intro n
    have : Finite {I : Ideal (𝓞 K) // absNorm I = n} := finite_setOfPred_absNorm_eq n
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  · exact (group_summable K hs).congr fun n => (fiber_sum K n).symm

theorem zeta :
    dedekindZeta K s = Complex.ofReal (∑' I, term K s I) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  have a : Summable (fun z => term K s (e z)) := e.summable_iff.mpr (summable K hs)
  rw [← e.tsum_eq (term K s),a.tsum_sigma]
  change _ = Complex.ofReal (∑' n : ℕ, ∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, term K s I.val)
  simp_rw [fiber_sum]
  rw [Complex.ofReal_tsum]
  exact tsum_congr (grouped K hs)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.IdealSeries
