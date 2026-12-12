import Foundations.Spectral.PowerBasisStableContraction

/-! Summability of actual substitution-prefix digits in the beta-conjugate
power-basis space. No letter-space cyclotomic direction is retained. -/
namespace Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution
open Matrix
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem summable_of_power_evaluations {rel : List ℤ} (D : GreedyMethodDomain rel)
    (v : ℕ → Fin rel.length → ℝ)
    (hv : ∀ i, Summable (fun k => complexPowerEvaluation (D.embedding i) (v k))) :
    Summable v := by
  classical
  let V := Matrix.vandermonde D.embedding
  let E := fun k i => complexPowerEvaluation (D.embedding i) (v k)
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr D.injective)
  have he (k : ℕ) : V.mulVec (fun i => (v k i : ℂ)) = E k := by
    funext i
    simp [V,E,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,complexPowerEvaluation,mul_comm]
  have hi (k : ℕ) : V⁻¹.mulVec (E k) = fun i => (v k i : ℂ) := by
    rw [← he k,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul V hdet,Matrix.one_mulVec]
  have hE : Summable E := by
    exact Pi.summable.mpr hv
  have hL := (LinearMap.continuous_of_finiteDimensional V⁻¹.mulVecLin)
  let L : (Fin rel.length → ℂ) →L[ℂ] (Fin rel.length → ℂ) := ⟨V⁻¹.mulVecLin,hL⟩
  have hc : Summable (fun k i => (v k i : ℂ)) := by
    have hh := L.summable hE
    change Summable (fun k => V⁻¹.mulVec (E k)) at hh
    exact hh.congr hi
  let R : (Fin rel.length → ℂ) →L[ℝ] (Fin rel.length → ℝ) :=
    { toLinearMap :=
        { toFun := fun z i => (z i).re
          map_add' := by intros; ext i; simp
          map_smul' := by intros; ext i; simp }
      cont := by fun_prop }
  simpa [R,Function.comp_def] using R.summable hc

theorem stable_prefix_series_summable {rel : List ℤ} (D : GreedyMethodDomain rel)
    (hlaw : GreedyMethod.InternalLaw rel) {B : Type} [Fintype B] [DecidableEq B]
    (AT : AlphabetTable B) (σ : Substitution B) (weight : B → ZVector)
    (e : ℕ → PrefixSuffixStep B) (he : ∀ k, (e k).Valid σ) :
    Summable (fun k => powerBasisStableProjection D
      ((realGreedyCompanion rel).mulVec^[k]
        (vectorReal ⟨rel.length,rel.map Neg.neg⟩ ((e k).powerBasisDigit rel.length weight)))) := by
  apply summable_of_power_evaluations D
  intro i
  by_cases hi : i = D.principal
  · simp only [powerBasisStableProjection_eval D hlaw,if_pos hi]
    exact summable_zero
  · simp only [powerBasisStableProjection_eval D hlaw,if_neg hi,companion_evaluation_iterate]
    have hg := (summable_geometric_of_lt_one (norm_nonneg (D.embedding i)) (D.contract i hi)).mul_right
      (edgeEmbeddingBound D AT σ weight i)
    apply hg.of_norm_bounded
    intro k
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (edgeEmbedding_le D AT σ weight i (e k) (he k))
      (pow_nonneg (norm_nonneg _) _)

end Foundations.Spectral.RationalLyapunov
