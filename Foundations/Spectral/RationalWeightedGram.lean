import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Foundations.Spectral.RationalLyapunov
import Foundations.Spectral.RationalSlabCoercivity

/-!
# Rational weighted Gram existence

Proof-only completeness machinery. Mathlib's orthogonal-basis theorem
already handles degenerate forms, so no new LDL implementation or
zero-pivot algorithm is needed. All factor entries and weights are rational;
no rational square roots are requested.
-/

namespace Foundations.Spectral.RationalLyapunov

open Matrix

/-- Every symmetric positive-semidefinite rational matrix has a rational
weighted Gram factorization, including singular and zero matrices. -/
theorem rational_weighted_gram {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : M.PosSemidef) :
    ∃ F : Matrix (Fin n) (Fin n) ℚ, ∃ w : Fin n → ℚ,
      (∀ i, 0 ≤ w i) ∧ M = F.transpose * Matrix.diagonal w * F := by
  classical
  let B := M.toBilin'
  have hsym : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (by
    simpa [Matrix.IsHermitian,Matrix.IsSymm] using hM.isHermitian)
  have hex : ∃ b : Module.Basis (Fin n) ℚ (Fin n → ℚ), B.IsOrthoᵢ b := by
    have hd : Module.finrank ℚ (Fin n → ℚ) = n := Module.finrank_fin_fun ℚ
    have hx := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
      (LinearMap.BilinForm.isSymm_iff.mp hsym)
    rw [hd] at hx
    exact hx
  obtain ⟨b,hb⟩ := hex
  let w : Fin n → ℚ := fun i => B (b i) (b i)
  let F := b.toMatrix (Pi.basisFun ℚ (Fin n))
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    simpa [w,B,Matrix.toBilin'_apply',star_trivial] using hM.dotProduct_mulVec_nonneg (b i)
  have hd : LinearMap.BilinForm.toMatrix b B = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j; simp [w]
    · simpa [hij] using hb hij
  have he := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b (Pi.basisFun ℚ (Fin n)) B
  rw [hd,LinearMap.BilinForm.toMatrix_basisFun] at he
  change F.transpose * Matrix.diagonal w * F = LinearMap.BilinForm.toMatrix' (M.toBilin') at he
  rw [LinearMap.BilinForm.toMatrix'_toBilin'] at he
  exact ⟨F,w,hw,he.symm⟩

/-- The weighted-Gram part of the existing executable Stein checker is
complete as soon as a rational symmetric form with a positive defect
margin has been established. -/
theorem stein_certificate_of_rational_defect {n : ℕ}
    (A H : Matrix (Fin n) (Fin n) ℚ) (epsilon : ℚ)
    (hH : H.transpose = H) (he : 0 < epsilon)
    (hdef : (H-A.transpose*H*A-epsilon • (1 : Matrix (Fin n) (Fin n) ℚ)).PosSemidef) :
    ∃ C : SteinCertificate n, C.form = H ∧ C.margin = epsilon ∧ C.check A = true := by
  obtain ⟨F,w,hw,hgram⟩ := rational_weighted_gram _ hdef
  refine ⟨⟨H,F,w,epsilon⟩,rfl,rfl,?_⟩
  apply decide_eq_true
  refine ⟨hH,he,hw,?_⟩
  change H-A.transpose*H*A = epsilon • (1 : Matrix (Fin n) (Fin n) ℚ) +
    F.transpose * Matrix.diagonal w * F
  rw [← hgram]
  abel

/-- The slab checker's weighted-Gram clause is likewise complete given
a rational midpoint margin and the explicit interval-width estimate. -/
theorem slab_certificate_of_rational_center {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℚ) (lo hi tau eta : ℚ)
    (hH : H.transpose = H) (horder : lo ≤ hi) (htau : 0 ≤ tau) (heta : 0 < eta)
    (hcenter : (H + tau • powerGram n ((lo+hi)/2) -
      (2*eta) • (1 : Matrix (Fin n) (Fin n) ℚ)).PosSemidef)
    (hwidth : tau*(hi-lo)*powerLipschitzSum n (intervalRadius lo hi) ≤ eta) :
    ∃ S : SlabCoercivityCertificate n,
      S.lower = lo ∧ S.upper = hi ∧ S.tau = tau ∧ S.margin = eta ∧ S.check H = true := by
  obtain ⟨F,w,hw,hgram⟩ := rational_weighted_gram _ hcenter
  let S : SlabCoercivityCertificate n := ⟨lo,hi,tau,eta,F,w⟩
  have hsym : (H+tau • powerGram n ((lo+hi)/2)).transpose =
      H+tau • powerGram n ((lo+hi)/2) := by
    rw [Matrix.transpose_add,Matrix.transpose_smul,hH]
    congr 1
    ext i j
    simp [powerGram,Nat.add_comm]
  have hcheck : (S.centerWitness H).check 0 = true := by
    apply decide_eq_true
    refine ⟨hsym,by change 0 < 2*eta; positivity,hw,?_⟩
    change (H+tau • powerGram n ((lo+hi)/2)) -
      (0 : Matrix (Fin n) (Fin n) ℚ).transpose * (H+tau • powerGram n ((lo+hi)/2)) * 0 =
      (2*eta) • (1 : Matrix (Fin n) (Fin n) ℚ) + F.transpose * Matrix.diagonal w * F
    simp only [Matrix.transpose_zero,zero_mul,mul_zero,sub_zero]
    rw [← hgram]
    abel
  refine ⟨S,rfl,rfl,rfl,rfl,?_⟩
  apply decide_eq_true
  exact ⟨horder,htau,heta,hcheck,hwidth⟩

end Foundations.Spectral.RationalLyapunov
