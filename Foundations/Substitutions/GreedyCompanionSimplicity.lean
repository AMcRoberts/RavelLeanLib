import Foundations.Substitutions.GreedyCertificateSoundness

/-! Law-free synthetic-division facts for the power-basis companion. -/
namespace Foundations.Substitutions

open Foundations.RootIsolation Foundations.Spectral.RationalLyapunov Polynomial Matrix
open scoped BigOperators

theorem real_relation_coeff (rel : List ℤ) (i : Fin rel.length) :
    (quotientRelationPolynomial rel).toRealPolynomial.coeff i.val =
      -(rel.getD i.val 0 : ℝ) := by
  unfold PolyQ.toRealPolynomial
  rw [Polynomial.coeff_map,quotientRelationPolynomial_eq]
  simp only [Polynomial.coeff_sub,Polynomial.coeff_X_pow,if_neg (ne_of_lt i.isLt),
    Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  have hs : (∑ j : Fin rel.length,
      if i.val = j.val then (rel.getD j.val 0 : ℚ) else 0) = (rel.getD i.val 0 : ℚ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [show i.val ≠ j.val from fun h => hji (Fin.ext h.symm)]
    · simp
  rw [hs]
  simp

theorem real_companion_row (rel : List ℤ) (hn : 0 < rel.length)
    (v : Fin rel.length → ℝ) (i : Fin rel.length) :
    (realGreedyCompanion rel).mulVec v i =
      (rel.getD i.val 0 : ℝ)*v ⟨rel.length-1,by omega⟩ +
        ∑ j : Fin rel.length, if i.val = j.val+1 then v j else 0 := by
  have he (j : Fin rel.length) : realGreedyCompanion rel i j * v j =
      (if j.val = rel.length-1 then (rel.getD i.val 0 : ℝ)*v j else 0) +
      (if i.val = j.val+1 then v j else 0) := by
    simp only [realGreedyCompanion,rationalMatrixReal,greedyBoundMatrix_entry]
    split_ifs <;> norm_num at * <;> omega
  simp only [Matrix.mulVec,dotProduct]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (⟨rel.length-1,by omega⟩ : Fin rel.length)]
  · simp
  · intro j hj hne
    simp [show j.val ≠ rel.length-1 from fun h => hne (Fin.ext h)]
  · simp

theorem synthetic_quotient_eigenvector (rel : List ℤ) (hn : 0 < rel.length)
    (beta : ℝ) (q : Polynomial ℝ)
    (hf : (X-C beta)*q = (quotientRelationPolynomial rel).toRealPolynomial) :
    let r : Fin rel.length → ℝ := fun i => q.coeff i.val
    r ≠ 0 ∧ (realGreedyCompanion rel).mulVec r = beta • r ∧
      realEvaluation beta r =
        (quotientRelationPolynomial rel).toRealPolynomial.derivative.eval beta := by
  have hmonic : q.Monic := (monic_X_sub_C beta).of_mul_monic_left
    (hf.symm ▸ (quotientRelationPolynomial_monic rel).map _)
  have hdeg : q.natDegree+1 = rel.length := by
    have h := congrArg Polynomial.natDegree hf
    rw [Polynomial.natDegree_mul (monic_X_sub_C beta).ne_zero hmonic.ne_zero,
      Polynomial.natDegree_X_sub_C,PolyQ.toRealPolynomial,Polynomial.natDegree_map,
      quotientRelationPolynomial_natDegree] at h
    omega
  have hlast : q.coeff (rel.length-1) = 1 := by
    have h : rel.length-1 = q.natDegree := by omega
    rw [h,Polynomial.coeff_natDegree,hmonic.leadingCoeff]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro h
    have h0 := congrFun h (⟨rel.length-1,by omega⟩ : Fin rel.length)
    simp [hlast] at h0
  · funext i
    rw [real_companion_row rel hn,hlast,mul_one]
    change _ = beta*q.coeff i.val
    have hp := congrArg (fun p : Polynomial ℝ => p.coeff i.val) hf
    rw [real_relation_coeff] at hp
    by_cases hi : i.val = 0
    · have hz : (∑ j : Fin rel.length,
          if i.val = j.val+1 then q.coeff j.val else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [hi]
      rw [hz,add_zero]
      simp [hi,sub_mul] at hp
      simp only [hi]
      change (rel.getD 0 0 : ℝ) = beta*q.coeff 0
      change beta*q.coeff 0 = (rel.getD 0 0 : ℝ) at hp
      nlinarith
    · have hpred : i.val-1 < rel.length := by omega
      have hs : (∑ j : Fin rel.length,
          if i.val = j.val+1 then q.coeff j.val else 0) = q.coeff (i.val-1) := by
        rw [Finset.sum_eq_single (⟨i.val-1,hpred⟩ : Fin rel.length)]
        · rw [if_pos (show i.val = (⟨i.val-1,hpred⟩ : Fin rel.length).val+1 from by
            change i.val = i.val-1+1
            omega)]
        · intro j hj hne
          have hjne : i.val ≠ j.val+1 := by
            intro h
            apply hne
            apply Fin.ext
            change j.val = i.val-1
            omega
          rw [if_neg hjne]
        · simp
      rw [hs]
      have hnxt : i.val = (i.val-1)+1 := by omega
      rw [hnxt,Polynomial.coeff_X_sub_C_mul] at hp
      have hcoeff : q.coeff (i.val-1+1) = q.coeff i.val := by rw [← hnxt]
      rw [hcoeff] at hp
      rw [← hnxt] at hp
      linarith
  · have hd := congrArg (fun p : Polynomial ℝ => p.derivative.eval beta) hf
    simp only [Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.derivative_sub,Polynomial.derivative_X,Polynomial.derivative_C,
      sub_zero,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self,
      zero_mul,one_mul,add_zero] at hd
    rw [← hd,Polynomial.eval_eq_sum_range' (show q.natDegree < rel.length by omega),
      ← Fin.sum_univ_eq_sum_range]
    rfl

theorem GreedyBoundCertificate.principal_derivative_ne_zero {rel : List ℤ}
    (C : GreedyBoundCertificate rel) (hc : C.check = true) (beta : ℝ) (hb1 : 1 < beta)
    (hb : (C.slab.lower : ℝ) ≤ beta ∧ beta ≤ (C.slab.upper : ℝ))
    (hroot : (quotientRelationPolynomial rel).toRealPolynomial.eval beta = 0) :
    (quotientRelationPolynomial rel).toRealPolynomial.derivative.eval beta ≠ 0 := by
  let q := (quotientRelationPolynomial rel).toRealPolynomial /ₘ (X-Polynomial.C beta)
  have hf : (X-Polynomial.C beta)*q = (quotientRelationPolynomial rel).toRealPolynomial :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  obtain ⟨hv,he,heval⟩ := synthetic_quotient_eigenvector rel (C.checked hc).1 beta q hf
  intro h
  exact C.no_expanding_kernel_eigenvector hc beta hb1 hb _ hv he (heval.trans h)

end Foundations.Substitutions
