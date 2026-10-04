import Foundations.Spectral.CompanionEvaluationBasis
import Foundations.Substitutions.Laws.GreedyAdmission

namespace Foundations.Substitutions

open Matrix Foundations.Spectral.RationalLyapunov
open scoped BigOperators

noncomputable def realPrincipalGram (n : ℕ) (beta : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (fun i => beta^i.val) (fun i => beta^i.val)

noncomputable def realGreedyCompanion (rel : List ℤ) : Matrix (Fin rel.length) (Fin rel.length) ℝ :=
  fun i j => (greedyBoundMatrix rel i j : ℝ)

theorem real_energy_congruence {n : ℕ} (H A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : realMatrixEnergy (A.transpose*H*A) v = realMatrixEnergy H (A.mulVec v) := by
  unfold realMatrixEnergy
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm]

theorem real_energy_sub {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    realMatrixEnergy (H-K) v = realMatrixEnergy H v-realMatrixEnergy K v := by
  simp [realMatrixEnergy,Matrix.sub_mulVec,dotProduct_sub]

theorem real_energy_add {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    realMatrixEnergy (H+K) v = realMatrixEnergy H v+realMatrixEnergy K v := by
  simp [realMatrixEnergy,Matrix.add_mulVec,dotProduct_add]

theorem real_energy_smul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : Fin n → ℝ) :
    realMatrixEnergy (c • H) v = c*realMatrixEnergy H v := by
  simp [realMatrixEnergy,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem realPrincipalGram_energy {n : ℕ} (beta : ℝ) (v : Fin n → ℝ) :
    realMatrixEnergy (realPrincipalGram n beta) v = Complex.normSq (complexPowerEvaluation (beta : ℂ) v) := by
  have he : complexPowerEvaluation (beta : ℂ) v = ((∑ i, v i*beta^i.val : ℝ) : ℂ) := by
    unfold complexPowerEvaluation
    push_cast
    rfl
  rw [he,Complex.normSq_ofReal]
  simp only [realMatrixEnergy,realPrincipalGram,Matrix.mulVec,dotProduct,
    Matrix.vecMulVec_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The Law supplies an actual real symmetric Stein form with uniform
positive defect and principal-slab margins. The slab coefficient can
already be chosen rational. No rationalized form is assumed here. -/
theorem Law.irreduciblePisot_real_stein_form (rel : List ℤ) (hlaw : Law.irreduciblePisot rel) :
    ∃ D : GreedyMethodDomain rel, ∃ H : Matrix (Fin rel.length) (Fin rel.length) ℝ,
      ∃ tau : ℚ, 0 < tau ∧ H.transpose = H ∧
      ∃ mu nu : ℝ, 0 < mu ∧ 0 < nu ∧
        (∀ v, mu*realSquareNorm v ≤ realMatrixEnergy
          (H-(realGreedyCompanion rel).transpose*H*realGreedyCompanion rel) v) ∧
        (∀ v, nu*realSquareNorm v ≤ realMatrixEnergy
          (H+(tau : ℝ) • realPrincipalGram rel.length D.β) v) := by
  classical
  obtain ⟨D⟩ := Law.irreduciblePisot_greedySupported rel hlaw
  let f := D.embedding
  let L : Fin rel.length → (Fin rel.length → ℝ) → ℂ := fun i => complexPowerEvaluation (f i)
  let A : Matrix (Fin rel.length) (Fin rel.length) ℝ := fun i j => (greedyBoundMatrix rel i j : ℝ)
  let H := evaluationGram f (fun i => spectralSteinWeight (f i))
  have hzero : ∀ i, L i 0 = 0 := by intro i; simp [L,complexPowerEvaluation]
  have hinj : Function.Injective (fun v => fun i => L i v) := complexPowerEvaluation_injective f D.injective
  have hz : ∀ i, Complex.normSq (f i) ≠ 1 := by
    intro i
    by_cases hi : i = D.principal
    · subst i
      dsimp [f]
      rw [D.principal_eq,Complex.normSq_ofReal]
      nlinarith [D.one_lt]
    · have h := D.contract i hi
      rw [Complex.normSq_eq_norm_sq]
      have hn := norm_nonneg (f i)
      nlinarith
  have hL : ∀ i v, L i (A.mulVec v) = f i*L i v :=
    fun i v => companion_evaluation_eigen rel D.pos (f i) (D.roots i) v
  have he : ∀ v, realMatrixEnergy H v = spectralSteinEnergy f L v := by
    intro v
    exact evaluationGram_energy f _ v
  have hdef : ∀ v, v ≠ 0 → 0 < realMatrixEnergy (H-A.transpose*H*A) v := by
    intro v hv
    rw [real_energy_sub,real_energy_congruence,he,he,spectralSteinEnergy_defect f L (A.mulVec) hz hL]
    exact spectral_defect_positive L hzero hinj v hv
  obtain ⟨tau,htau⟩ := exists_rat_gt (max 0 (-spectralSteinWeight (f D.principal)))
  have htp : 0 < (tau : ℝ) := (le_max_left _ _).trans_lt htau
  have hprincipal : 0 < spectralSteinWeight (f D.principal)+(tau : ℝ) := by
    have h := (le_max_right _ _).trans_lt htau
    linarith
  have hstable : ∀ i, i ≠ D.principal → 0 < spectralSteinWeight (f i) :=
    fun i hi => spectralSteinWeight_positive_of_contracting (f i) (D.contract i hi)
  have haug : ∀ v, v ≠ 0 → 0 < realMatrixEnergy (H+(tau : ℝ) • realPrincipalGram rel.length D.β) v := by
    intro v hv
    rw [real_energy_add,real_energy_smul,realPrincipalGram_energy,he]
    have h := spectralSteinEnergy_augmented_positive f L D.principal (tau : ℝ)
      hstable hprincipal hzero hinj v hv
    simpa [L,f,D.principal_eq] using h
  obtain ⟨mu,hmu,hmb⟩ := real_quadratic_positive_margin D.pos _ hdef
  obtain ⟨nu,hnu,hnb⟩ := real_quadratic_positive_margin D.pos _ haug
  exact ⟨D,H,tau,by exact_mod_cast htp,evaluationGram_symmetric _ _,mu,nu,hmu,hnu,hmb,hnb⟩

end Foundations.Substitutions
