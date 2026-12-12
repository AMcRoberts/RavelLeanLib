import Foundations.Substitutions.MethodPrincipalDerivative

/-! # Projection onto the beta-conjugate stable part of the power basis

The right eigenvector is the coefficient vector of p/(X-beta). Its
evaluation at beta is p'(beta), and its evaluation at every other root is
zero. This gives a real projection without selecting conjugate pairs.
-/

namespace Foundations.Spectral.RationalLyapunov

open Polynomial Matrix Foundations.Substitutions Foundations.RootIsolation
open scoped BigOperators

noncomputable def realEvaluation {n : ℕ} (beta : ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, v i*beta^i.val

theorem complexPowerEvaluation_real {n : ℕ} (beta : ℝ) (v : Fin n → ℝ) :
    complexPowerEvaluation (beta : ℂ) v = (realEvaluation beta v : ℂ) := by
  unfold complexPowerEvaluation realEvaluation
  push_cast
  rfl

theorem complexPowerEvaluation_sub_smul {n : ℕ} (z : ℂ) (v r : Fin n → ℝ) (c : ℝ) :
    complexPowerEvaluation z (v-c • r) =
      complexPowerEvaluation z v-(c : ℂ)*complexPowerEvaluation z r := by
  simp [complexPowerEvaluation,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

noncomputable def principalQuotient {rel : List ℤ} (D : GreedyMethodDomain rel) : Polynomial ℝ :=
  (quotientRelationPolynomial rel).toRealPolynomial /ₘ (X-C D.β)

theorem principalQuotient_factor {rel : List ℤ} (D : GreedyMethodDomain rel) :
    (X-C D.β)*principalQuotient D = (quotientRelationPolynomial rel).toRealPolynomial := by
  apply Polynomial.mul_divByMonic_eq_iff_isRoot.mpr
  rw [Polynomial.IsRoot.def,← PolyQ.eval_eq_toRealPolynomial_eval]
  exact quotientRelationPolynomial_eval₂_zero_of_root rel D.β D.root

theorem principalQuotient_degree {rel : List ℤ} (D : GreedyMethodDomain rel) :
    (principalQuotient D).natDegree < rel.length := by
  have hm : (principalQuotient D).Monic := (monic_X_sub_C D.β).of_mul_monic_left
    ((principalQuotient_factor D).symm ▸ (quotientRelationPolynomial_monic rel).map _)
  have h := congrArg Polynomial.natDegree (principalQuotient_factor D)
  rw [Polynomial.natDegree_mul (monic_X_sub_C D.β).ne_zero hm.ne_zero,
    Polynomial.natDegree_X_sub_C,PolyQ.toRealPolynomial,Polynomial.natDegree_map,
    quotientRelationPolynomial_natDegree] at h
  omega

noncomputable def principalRight {rel : List ℤ} (D : GreedyMethodDomain rel) : Fin rel.length → ℝ :=
  fun i => (principalQuotient D).coeff i.val

theorem principalRight_eval {rel : List ℤ} (D : GreedyMethodDomain rel) (z : ℂ) :
    complexPowerEvaluation z (principalRight D) =
      (principalQuotient D).eval₂ (algebraMap ℝ ℂ) z := by
  rw [Polynomial.eval₂_eq_sum_range' _ (principalQuotient_degree D)]
  rw [← Fin.sum_univ_eq_sum_range]
  simp [complexPowerEvaluation,principalRight,Complex.coe_algebraMap]

theorem principalRight_eval_beta {rel : List ℤ} (D : GreedyMethodDomain rel) :
    realEvaluation D.β (principalRight D) =
      (quotientRelationPolynomial rel).toRealPolynomial.derivative.eval D.β := by
  have he := congrArg (fun p : Polynomial ℝ => p.derivative.eval D.β) (principalQuotient_factor D)
  simp only [Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.derivative_sub,Polynomial.derivative_X,Polynomial.derivative_C,
    sub_zero,Polynomial.eval_one,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,sub_self,zero_mul,one_mul,add_zero] at he
  rw [← he,Polynomial.eval_eq_sum_range' (principalQuotient_degree D),← Fin.sum_univ_eq_sum_range]
  rfl

theorem realPolynomial_eval_complex_root {rel : List ℤ} (D : GreedyMethodDomain rel) (i : Fin rel.length) :
    (quotientRelationPolynomial rel).toRealPolynomial.eval₂ (algebraMap ℝ ℂ) (D.embedding i) = 0 := by
  have h := quotientRelationPolynomial_eval₂_zero_of_root rel (D.embedding i) (D.roots i)
  simpa only [PolyQ.toRealPolynomial,Polynomial.eval₂_map,← RingHom.comp_apply,
    ← IsScalarTower.algebraMap_eq ℚ ℝ ℂ] using h

theorem principalRight_eval_other {rel : List ℤ} (D : GreedyMethodDomain rel)
    (i : Fin rel.length) (hi : i ≠ D.principal) :
    complexPowerEvaluation (D.embedding i) (principalRight D) = 0 := by
  rw [principalRight_eval]
  have h := congrArg (fun p : Polynomial ℝ => p.eval₂ (algebraMap ℝ ℂ) (D.embedding i))
    (principalQuotient_factor D)
  rw [Polynomial.eval₂_mul,Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C,
    realPolynomial_eval_complex_root] at h
  have hn : D.embedding i-(D.β : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [← D.principal_eq]
    exact fun he => hi (D.injective he)
  exact (mul_eq_zero.mp h).resolve_left hn

noncomputable def powerBasisStableProjection {rel : List ℤ} (D : GreedyMethodDomain rel) :
    (Fin rel.length → ℝ) →ₗ[ℝ] (Fin rel.length → ℝ) where
  toFun v := v-(realEvaluation D.β v / realEvaluation D.β (principalRight D)) • principalRight D
  map_add' v w := by
    ext i
    simp [realEvaluation,Finset.sum_add_distrib,add_mul,add_div]
    ring
  map_smul' c v := by
    have he : realEvaluation D.β (c • v) = c*realEvaluation D.β v := by
      simp only [realEvaluation,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    ext i
    change c*v i-(realEvaluation D.β (c • v)/realEvaluation D.β (principalRight D))*principalRight D i =
      c*(v i-(realEvaluation D.β v/realEvaluation D.β (principalRight D))*principalRight D i)
    rw [he]
    ring

theorem powerBasisStableProjection_eval {rel : List ℤ} (D : GreedyMethodDomain rel)
    (hlaw : GreedyMethod.InternalLaw rel) (v : Fin rel.length → ℝ) (i : Fin rel.length) :
    complexPowerEvaluation (D.embedding i) (powerBasisStableProjection D v) =
      if i = D.principal then 0 else complexPowerEvaluation (D.embedding i) v := by
  change complexPowerEvaluation (D.embedding i)
    (v-(realEvaluation D.β v/realEvaluation D.β (principalRight D)) • principalRight D) = _
  rw [complexPowerEvaluation_sub_smul]
  by_cases hi : i = D.principal
  · subst i
    rw [if_pos rfl,D.principal_eq,complexPowerEvaluation_real,complexPowerEvaluation_real]
    have hd : realEvaluation D.β (principalRight D) ≠ 0 := by
      rw [principalRight_eval_beta]
      exact ne_of_gt (GreedyMethod.principal_derivative_pos rel hlaw D)
    have hz : realEvaluation D.β v -
        (realEvaluation D.β v/realEvaluation D.β (principalRight D))*realEvaluation D.β (principalRight D) = 0 := by
      rw [div_mul_cancel₀ _ hd,sub_self]
    exact_mod_cast hz
  · rw [if_neg hi,principalRight_eval_other D i hi,mul_zero,sub_zero]

theorem powerBasisStableProjection_commutes {rel : List ℤ} (D : GreedyMethodDomain rel)
    (hlaw : GreedyMethod.InternalLaw rel) (v : Fin rel.length → ℝ) :
    powerBasisStableProjection D ((realGreedyCompanion rel).mulVec v) =
      (realGreedyCompanion rel).mulVec (powerBasisStableProjection D v) := by
  apply complexPowerEvaluation_injective D.embedding D.injective
  funext i
  change complexPowerEvaluation (D.embedding i) (powerBasisStableProjection D ((realGreedyCompanion rel).mulVec v)) =
    complexPowerEvaluation (D.embedding i) ((realGreedyCompanion rel).mulVec (powerBasisStableProjection D v))
  have he := companion_evaluation_eigen rel D.pos (D.embedding i) (D.roots i) (powerBasisStableProjection D v)
  calc
    _ = if i = D.principal then 0 else complexPowerEvaluation (D.embedding i) ((realGreedyCompanion rel).mulVec v) :=
      powerBasisStableProjection_eval D hlaw _ i
    _ = D.embedding i*(if i = D.principal then 0 else complexPowerEvaluation (D.embedding i) v) := by
      by_cases hi : i = D.principal
      · simp [hi]
      · simp only [if_neg hi]
        exact companion_evaluation_eigen rel D.pos (D.embedding i) (D.roots i) v
    _ = D.embedding i*complexPowerEvaluation (D.embedding i) (powerBasisStableProjection D v) :=
      congrArg (D.embedding i * ·) (powerBasisStableProjection_eval D hlaw v i).symm
    _ = _ := he.symm

theorem powerBasisStableProjection_kernel {rel : List ℤ} (D : GreedyMethodDomain rel)
    (hlaw : GreedyMethod.InternalLaw rel) (v : Fin rel.length → ℝ) :
    realEvaluation D.β (powerBasisStableProjection D v) = 0 := by
  have h := powerBasisStableProjection_eval D hlaw v D.principal
  rw [D.principal_eq,complexPowerEvaluation_real,if_pos rfl] at h
  exact_mod_cast h

theorem powerBasisStableProjection_fixes_kernel {rel : List ℤ} (D : GreedyMethodDomain rel)
    (v : Fin rel.length → ℝ) (hv : realEvaluation D.β v = 0) :
    powerBasisStableProjection D v = v := by
  change v-(realEvaluation D.β v/realEvaluation D.β (principalRight D)) • principalRight D = v
  simp [hv]

theorem powerBasisStableProjection_idempotent {rel : List ℤ} (D : GreedyMethodDomain rel)
    (hlaw : GreedyMethod.InternalLaw rel) (v : Fin rel.length → ℝ) :
    powerBasisStableProjection D (powerBasisStableProjection D v) = powerBasisStableProjection D v :=
  powerBasisStableProjection_fixes_kernel D _ (powerBasisStableProjection_kernel D hlaw v)

theorem complexPowerEvaluation_smul {n : ℕ} (z : ℂ) (c : ℝ) (v : Fin n → ℝ) :
    complexPowerEvaluation z (c • v) = (c : ℂ)*complexPowerEvaluation z v := by
  simp [complexPowerEvaluation,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem principalRight_eigen {rel : List ℤ} (D : GreedyMethodDomain rel) :
    (realGreedyCompanion rel).mulVec (principalRight D) = D.β • principalRight D := by
  apply complexPowerEvaluation_injective D.embedding D.injective
  funext i
  change complexPowerEvaluation (D.embedding i) ((realGreedyCompanion rel).mulVec (principalRight D)) =
    complexPowerEvaluation (D.embedding i) (D.β • principalRight D)
  calc
    _ = D.embedding i*complexPowerEvaluation (D.embedding i) (principalRight D) :=
      companion_evaluation_eigen rel D.pos (D.embedding i) (D.roots i) _
    _ = (D.β : ℂ)*complexPowerEvaluation (D.embedding i) (principalRight D) := by
      by_cases hi : i = D.principal
      · subst i;rw [D.principal_eq]
      · rw [principalRight_eval_other D i hi];simp
    _ = _ := (complexPowerEvaluation_smul _ _ _).symm

end Foundations.Spectral.RationalLyapunov
