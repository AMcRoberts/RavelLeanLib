import Foundations.Substitutions.GreedyRationalSteinExistence
import Foundations.Substitutions.GreedyBoundCertificateAssembly

namespace Foundations.Substitutions

open Matrix Foundations.Spectral.RationalLyapunov
open scoped BigOperators Topology

theorem rationalMatrixReal_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℚ) :
    rationalMatrixReal (M+N) = rationalMatrixReal M+rationalMatrixReal N := by ext i j;simp [rationalMatrixReal]
theorem rationalMatrixReal_sub {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℚ) :
    rationalMatrixReal (M-N) = rationalMatrixReal M-rationalMatrixReal N := by ext i j;simp [rationalMatrixReal]
theorem rationalMatrixReal_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℚ) :
    rationalMatrixReal (M*N) = rationalMatrixReal M*rationalMatrixReal N := by
  ext i j;simp [rationalMatrixReal,Matrix.mul_apply]
theorem rationalMatrixReal_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    rationalMatrixReal M.transpose = (rationalMatrixReal M).transpose := rfl
theorem rationalMatrixReal_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (a : ℚ) :
    rationalMatrixReal (a • M) = (a : ℝ) • rationalMatrixReal M := by ext i j;simp [rationalMatrixReal]
theorem rationalMatrixReal_one (n : ℕ) :
    rationalMatrixReal (1 : Matrix (Fin n) (Fin n) ℚ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [rationalMatrixReal,Matrix.one_apply,h]
theorem rationalMatrixReal_powerGram (n : ℕ) (a : ℚ) :
    rationalMatrixReal (powerGram n a) = realPrincipalGram n (a : ℝ) := by
  ext i j;simp [rationalMatrixReal,powerGram,realPrincipalGram,Matrix.vecMulVec_apply,pow_add]

theorem rational_psd_of_margin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (a : ℚ)
    (hM : M.transpose = M)
    (hbound : ∀ v, (a : ℝ)*realSquareNorm v ≤ realMatrixEnergy (rationalMatrixReal M) v) :
    (M-a • (1 : Matrix (Fin n) (Fin n) ℚ)).PosSemidef := by
  apply rational_posSemidef_of_real_energy
  · simp [Matrix.transpose_sub,Matrix.transpose_smul,hM]
  · intro v
    change 0 ≤ realMatrixEnergy (rationalMatrixReal (M-a • (1 : Matrix (Fin n) (Fin n) ℚ))) v
    rw [rationalMatrixReal_sub,rationalMatrixReal_smul,rationalMatrixReal_one,
      real_energy_sub,real_energy_smul]
    have hi : realMatrixEnergy (1 : Matrix (Fin n) (Fin n) ℝ) v = realSquareNorm v := by
      simp [realMatrixEnergy,realSquareNorm,dotProduct,pow_two]
    rw [hi]
    exact sub_nonneg.mpr (hbound v)

/-- The slab margin persists on a whole neighborhood of the principal
parameter, before selecting rational endpoints or their midpoint. -/
theorem principal_gram_local_margin {n : ℕ} (K : Matrix (Fin n) (Fin n) ℚ)
    (beta tau nu : ℝ) (hnu : 0 < nu)
    (hbound : ∀ v, nu*realSquareNorm v ≤
      realMatrixEnergy (rationalMatrixReal K+tau • realPrincipalGram n beta) v) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, |c-beta| < r → ∀ v,
      (nu/2)*realSquareNorm v ≤ realMatrixEnergy (rationalMatrixReal K+tau • realPrincipalGram n c) v := by
  obtain ⟨delta,hd,hsmall⟩ := exists_pos_mul_lt (show 0 < nu/2 by positivity) ((n : ℝ)^2)
  have he : ∀ i j : Fin n, ∀ᶠ c : ℝ in nhds beta,
      |tau*(c^(i.val+j.val)-beta^(i.val+j.val))| < delta := by
    intro i j
    have hc : ContinuousAt (fun c : ℝ => |tau*(c^(i.val+j.val)-beta^(i.val+j.val))|) beta := by fun_prop
    apply hc.eventually_lt continuousAt_const
    simpa using hd
  have hall : ∀ᶠ c : ℝ in nhds beta, ∀ i j : Fin n,
      |tau*(c^(i.val+j.val)-beta^(i.val+j.val))| < delta := by
    exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => he i j))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨r,hr,?_⟩
  intro c hc
  apply real_energy_perturbation_lower
    (rationalMatrixReal K+tau • realPrincipalGram n beta)
    (rationalMatrixReal K+tau • realPrincipalGram n c) (nu/2) delta hd.le
  · intro i j
    have h := (hball (by simpa [Real.dist_eq] using hc)) i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,realPrincipalGram,
      Matrix.vecMulVec_apply]
    convert h.le using 1 <;> (first | rfl | (congr 1; simp only [pow_add]; ring))
  · exact hsmall.le
  · intro v
    convert hbound v using 1 <;> ring

theorem powerLipschitzSum_mono (n : ℕ) (R S : ℚ) (hR : 0 ≤ R) (hRS : R ≤ S) :
    powerLipschitzSum n R ≤ powerLipschitzSum n S := by
  unfold powerLipschitzSum
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  gcongr

theorem powerLipschitzSum_nonneg (n : ℕ) (R : ℚ) (hR : 0 ≤ R) :
    0 ≤ powerLipschitzSum n R := by
  unfold powerLipschitzSum
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  positivity

end Foundations.Substitutions
