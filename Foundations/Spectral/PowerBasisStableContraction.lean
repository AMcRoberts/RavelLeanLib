import Foundations.Substitutions.Geometry.WeightedPowerBasisStable

/-! Contraction of the projected power-basis orbit, from the method witness. -/
namespace Foundations.Spectral.RationalLyapunov

open Foundations.Substitutions Matrix Filter Topology
open scoped BigOperators

theorem companion_evaluation_iterate {rel : List ℤ} (D : GreedyMethodDomain rel)
    (v : Fin rel.length → ℝ) (i : Fin rel.length) (n : ℕ) :
    complexPowerEvaluation (D.embedding i) ((realGreedyCompanion rel).mulVec^[n] v) =
      D.embedding i^n*complexPowerEvaluation (D.embedding i) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := companion_evaluation_eigen rel D.pos (D.embedding i) (D.roots i)
      ((realGreedyCompanion rel).mulVec^[n] v)
    change complexPowerEvaluation (D.embedding i)
      ((realGreedyCompanion rel).mulVec ((realGreedyCompanion rel).mulVec^[n] v)) = _ at h
    rw [Function.iterate_succ_apply',h,ih,pow_succ]
    ring

theorem powerEvaluations_tendsto_zero {rel : List ℤ}
    (D : GreedyMethodDomain rel) (s : ℕ → Fin rel.length → ℝ)
    (ht : Tendsto (fun n i => complexPowerEvaluation (D.embedding i) (s n))
      atTop (nhds 0)) : Tendsto s atTop (nhds 0) := by
  classical
  let t := fun n i => complexPowerEvaluation (D.embedding i) (s n)
  change Tendsto t atTop (nhds 0) at ht
  let V : Matrix (Fin rel.length) (Fin rel.length) ℂ := Matrix.vandermonde D.embedding
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr D.injective
  have hV (n : ℕ) : V.mulVec (fun j => (s n j : ℂ)) = t n := by
    funext i
    simp only [V,Matrix.vandermonde_apply,Matrix.mulVec,dotProduct,t,complexPowerEvaluation]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hinv (n : ℕ) : V⁻¹.mulVec (t n) = (fun j => (s n j : ℂ)) := by
    rw [← hV n,Matrix.mulVec_mulVec,V.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hcont : Continuous V⁻¹.mulVec :=
    LinearMap.continuous_of_finiteDimensional V⁻¹.mulVecLin
  have hcast : Tendsto (fun n j => (s n j : ℂ)) atTop (nhds 0) := by
    have h := (hcont.tendsto 0).comp ht
    simpa only [Function.comp_def,hinv,Matrix.mulVec_zero] using h
  have hre : Continuous (fun z : Fin rel.length → ℂ => fun j => (z j).re) := by fun_prop
  have h := (hre.tendsto 0).comp hcast
  convert h using 1
  · funext n j
    exact (Complex.ofReal_re (s n j)).symm
  · congr 1

/-- Uniform contraction also applies to a varying sequence of power-basis
vectors, provided its nonprincipal evaluations have uniform bounds. This is
the form needed for discrepancies between noncoalescing hierarchy ancestors. -/
theorem powerBasisStableProjection_varying_iterates_tendsto_zero {rel : List ℤ}
    (D : GreedyMethodDomain rel) (hlaw : GreedyMethod.InternalLaw rel)
    (v : ℕ → Fin rel.length → ℝ) (C : ℝ)
    (hb : ∀ n i, i ≠ D.principal → ‖complexPowerEvaluation (D.embedding i) (v n)‖ ≤ C) :
    Tendsto (fun n => powerBasisStableProjection D ((realGreedyCompanion rel).mulVec^[n] (v n)))
      atTop (nhds 0) := by
  let s := fun n => powerBasisStableProjection D ((realGreedyCompanion rel).mulVec^[n] (v n))
  let t := fun n i => complexPowerEvaluation (D.embedding i) (s n)
  have he (n : ℕ) (i : Fin rel.length) : t n i =
      if i = D.principal then 0 else D.embedding i^n*complexPowerEvaluation (D.embedding i) (v n) := by
    dsimp [t,s]
    rw [powerBasisStableProjection_eval D hlaw,companion_evaluation_iterate]
  apply powerEvaluations_tendsto_zero D s
  change Tendsto t atTop (nhds 0)
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : i = D.principal
  · simpa only [he,hi,if_pos,Pi.zero_apply] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))
  · have hnorm : Tendsto (fun n => ‖D.embedding i^n‖*|C|) atTop (nhds 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (D.contract i hi)).norm).mul_const |C|
      simpa using h
    have hlim : Tendsto (fun n => D.embedding i^n*complexPowerEvaluation (D.embedding i) (v n))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hnorm
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hb n i hi).trans (le_abs_self C)) (norm_nonneg _)
    simpa only [he,hi,if_false,Pi.zero_apply] using hlim

theorem powerBasisStableProjection_iterates_tendsto_zero {rel : List ℤ}
    (D : GreedyMethodDomain rel) (hlaw : GreedyMethod.InternalLaw rel)
    (v : Fin rel.length → ℝ) :
    Tendsto (fun n => powerBasisStableProjection D ((realGreedyCompanion rel).mulVec^[n] v))
      atTop (nhds 0) := by
  classical
  let C := ∑ i : Fin rel.length, ‖complexPowerEvaluation (D.embedding i) v‖
  apply powerBasisStableProjection_varying_iterates_tendsto_zero D hlaw (fun _ => v) C
  intro n i hi
  dsimp only [C]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (complexPowerEvaluation (D.embedding j) v))
    (Finset.mem_univ i)

theorem real_kernel_iterates_tendsto_zero {rel : List ℤ}
    (D : GreedyMethodDomain rel) (hlaw : GreedyMethod.InternalLaw rel)
    (v : Fin rel.length → ℝ) (hv : realEvaluation D.β v = 0) :
    Tendsto (fun n => (realGreedyCompanion rel).mulVec^[n] v) atTop (nhds 0) := by
  have hcomm (n : ℕ) : powerBasisStableProjection D
      ((realGreedyCompanion rel).mulVec^[n] v) =
      (realGreedyCompanion rel).mulVec^[n] (powerBasisStableProjection D v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',powerBasisStableProjection_commutes D hlaw,ih,
        Function.iterate_succ_apply']
  have he (n : ℕ) : powerBasisStableProjection D
      ((realGreedyCompanion rel).mulVec^[n] v) = (realGreedyCompanion rel).mulVec^[n] v := by
    rw [hcomm,powerBasisStableProjection_fixes_kernel D v hv]
  have h := powerBasisStableProjection_iterates_tendsto_zero D hlaw v
  simpa only [he] using h

end Foundations.Spectral.RationalLyapunov
