import Foundations.Substitutions.GreedyRealSteinExistence

namespace Foundations.Substitutions

open Matrix Foundations.Spectral.RationalLyapunov
open scoped BigOperators

noncomputable def rationalMatrixReal {n : ℕ} (K : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (K i j : ℝ)

/-- One symmetric rational approximation preserves both strict margins,
including the Stein defect (whose perturbation includes the companion). -/
theorem rational_stein_slab_approximation {n : ℕ}
    (A H : Matrix (Fin n) (Fin n) ℝ) (beta tau mu nu : ℝ)
    (hH : H.transpose = H) (hmu : 0 < mu) (hnu : 0 < nu)
    (hdef : ∀ v, mu*realSquareNorm v ≤ realMatrixEnergy (H-A.transpose*H*A) v)
    (hslab : ∀ v, nu*realSquareNorm v ≤ realMatrixEnergy (H+tau • realPrincipalGram n beta) v) :
    ∃ K : Matrix (Fin n) (Fin n) ℚ, K.transpose = K ∧
      (∀ v, (mu/2)*realSquareNorm v ≤
        realMatrixEnergy (rationalMatrixReal K-A.transpose*rationalMatrixReal K*A) v) ∧
      (∀ v, (nu/2)*realSquareNorm v ≤
        realMatrixEnergy (rationalMatrixReal K+tau • realPrincipalGram n beta) v) := by
  classical
  let B : ℝ := ∑ i, ∑ j, |A i j|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have hA : ∀ i j, |A i j| ≤ B := by
    intro i j
    exact (Finset.single_le_sum (fun k _ => abs_nonneg (A i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg (A k l)))
        (Finset.mem_univ i))
  let E := 1+(n : ℝ)^2*B^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨d1,hd1,h1⟩ := exists_pos_mul_lt (show 0 < mu/2 by positivity) ((n : ℝ)^2*E)
  obtain ⟨d2,hd2,h2⟩ := exists_pos_mul_lt (show 0 < nu/2 by positivity) ((n : ℝ)^2)
  let delta := min d1 d2
  have hd : 0 < delta := lt_min hd1 hd2
  have hdd : (n : ℝ)^2*E*delta ≤ mu/2 :=
    (mul_le_mul_of_nonneg_left (min_le_left d1 d2) (mul_nonneg (sq_nonneg _) hE)).trans h1.le
  have hds : (n : ℝ)^2*delta ≤ nu/2 :=
    (mul_le_mul_of_nonneg_left (min_le_right d1 d2) (sq_nonneg _)).trans h2.le
  obtain ⟨K,hK,hclose⟩ := exists_rational_symmetric_approximation H hH delta hd
  have hclose' : ∀ i j, |rationalMatrixReal K i j-H i j| ≤ delta := fun i j => (hclose i j).le
  refine ⟨K,hK,?_,?_⟩
  · apply real_energy_perturbation_lower (H-A.transpose*H*A)
      (rationalMatrixReal K-A.transpose*rationalMatrixReal K*A) (mu/2) (E*delta)
    · exact mul_nonneg hE hd.le
    · exact stein_defect_entrywise_perturbation A H (rationalMatrixReal K) B delta hB hd.le hA hclose'
    · simpa only [mul_assoc] using hdd
    · intro v
      convert hdef v using 1 <;> ring
  · apply real_energy_perturbation_lower (H+tau • realPrincipalGram n beta)
      (rationalMatrixReal K+tau • realPrincipalGram n beta) (nu/2) delta hd.le
    · intro i j
      simp only [Matrix.add_apply]
      convert hclose' i j using 1 <;> ring
    · exact hds
    · intro v
      convert hslab v using 1 <;> ring

/-- The Law now supplies a rational symmetric form retaining two uniform
real margins. The only remaining certificate assembly is choosing the
rational margins and a sufficiently narrow principal-root bracket. -/
theorem Law.irreduciblePisot_rational_stein_form (rel : List ℤ) (hlaw : Law.irreduciblePisot rel) :
    ∃ D : GreedyMethodDomain rel, ∃ K : Matrix (Fin rel.length) (Fin rel.length) ℚ,
      ∃ tau : ℚ, 0 < tau ∧ K.transpose = K ∧
      ∃ mu nu : ℝ, 0 < mu ∧ 0 < nu ∧
        (∀ v, mu*realSquareNorm v ≤ realMatrixEnergy
          (rationalMatrixReal K-(realGreedyCompanion rel).transpose*rationalMatrixReal K*realGreedyCompanion rel) v) ∧
        (∀ v, nu*realSquareNorm v ≤ realMatrixEnergy
          (rationalMatrixReal K+(tau : ℝ) • realPrincipalGram rel.length D.β) v) := by
  obtain ⟨D,H,tau,htau,hH,mu,nu,hmu,hnu,hdef,hslab⟩ := Law.irreduciblePisot_real_stein_form rel hlaw
  obtain ⟨K,hK,hKd,hKs⟩ := rational_stein_slab_approximation
    (realGreedyCompanion rel) H D.β (tau : ℝ) mu nu hH hmu hnu hdef hslab
  exact ⟨D,K,tau,htau,hK,mu/2,nu/2,by positivity,by positivity,hKd,hKs⟩

end Foundations.Substitutions
