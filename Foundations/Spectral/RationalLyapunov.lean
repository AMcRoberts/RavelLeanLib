import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Exact rational identities for strict Stein certificates

These are arithmetic building blocks, not yet dominant-contracting certificates. The form
`H` may be indefinite. The exact checker certifies a positive Stein defect
by a weighted sum-of-squares identity. Mathlib rational arithmetic is used
as the project primitive; no project-level classical selection is used.
-/

namespace Foundations.Spectral.RationalLyapunov

open scoped Matrix BigOperators

def energy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : ℚ :=
  dotProduct v (H.mulVec v)

/-- A weighted rational Gram factorization avoids irrational square roots
in a Cholesky factor. Zero weights are allowed. -/
structure SteinCertificate (n : ℕ) where
  form : Matrix (Fin n) (Fin n) ℚ
  factor : Matrix (Fin n) (Fin n) ℚ
  weights : Fin n → ℚ
  margin : ℚ

def SteinCertificate.check {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  decide (C.form.transpose = C.form ∧ 0 < C.margin ∧ (∀ i, 0 ≤ C.weights i) ∧
    C.form - A.transpose * C.form * A =
      C.margin • (1 : Matrix (Fin n) (Fin n) ℚ) +
        C.factor.transpose * Matrix.diagonal C.weights * C.factor)

theorem energy_congruence {n : ℕ} (H A : Matrix (Fin n) (Fin n) ℚ)
    (v : Fin n → ℚ) : energy (A.transpose * H * A) v = energy H (A.mulVec v) := by
  unfold energy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

theorem weighted_gram_energy {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ)
    (w v : Fin n → ℚ) :
    energy (S.transpose * Matrix.diagonal w * S) v =
      ∑ i, w i * (S.mulVec v i)^2 := by
  rw [energy_congruence]
  simp only [energy, Matrix.mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem SteinCertificate.energy_identity {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hcheck : C.check A = true) (v : Fin n → ℚ) :
    energy C.form v - energy C.form (A.mulVec v) =
      C.margin * (∑ i, (v i)^2) + ∑ i, C.weights i * (C.factor.mulVec v i)^2 := by
  have hc := of_decide_eq_true hcheck
  have he := congrArg (fun H => energy H v) hc.2.2.2
  have hg := weighted_gram_energy C.factor C.weights v
  simp only [energy, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul] at he
  have ht := energy_congruence C.form A v
  unfold energy at ht hg
  rw [ht] at he
  rw [hg] at he
  have hv : dotProduct v v = ∑ i, (v i)^2 := by
    simp only [dotProduct, pow_two]
  simpa only [energy, ← Matrix.mulVec_mulVec, hv, smul_eq_mul] using he

theorem SteinCertificate.energy_decrease {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hcheck : C.check A = true) (v : Fin n → ℚ) :
    C.margin * (∑ i, (v i)^2) ≤ energy C.form v - energy C.form (A.mulVec v) := by
  rw [C.energy_identity A hcheck v]
  have hc := of_decide_eq_true hcheck
  have hs : 0 ≤ ∑ i, C.weights i * (C.factor.mulVec v i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hc.2.2.1 i) (sq_nonneg _))
  linarith

/-! The reciprocal-unit example `X² - 3X + 1`. Its standard reciprocal
Bezoutian vanishes, but it has the following strict rational Stein form. -/

def reciprocalUnitCompanion : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 3]

def reciprocalUnitStein : SteinCertificate 2 where
  form := !![1, 1/3; 1/3, 0]
  factor := !![1, 1; 0, 0]
  weights := ![2/3, 0]
  margin := 1/3

theorem reciprocalUnitStein_checked : reciprocalUnitStein.check reciprocalUnitCompanion = true := by
  change decide _ = true
  apply decide_eq_true
  simp only [reciprocalUnitStein, reciprocalUnitCompanion]
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem reciprocalUnitStein_indefinite :
    reciprocalUnitStein.form 0 0 * reciprocalUnitStein.form 1 1 -
      reciprocalUnitStein.form 0 1 * reciprocalUnitStein.form 1 0 = -1/9 := by
  norm_num [reciprocalUnitStein]

/-- Uniform rational coercivity after adding the principal slab square,
on the isolating interval `[2,3]`. This is a polynomial inequality, not an
evaluation at an approximate algebraic root. -/
theorem reciprocalUnit_coercivity (b u v : ℚ) (hb : 2 ≤ b) (hb' : b ≤ 3) :
    (1/10 : ℚ) * (u^2 + v^2) ≤ u^2 + (2/3)*u*v + (u+b*v)^2 := by
  have hbsq : 4 ≤ b^2 := by nlinarith [sq_nonneg (b-2)]
  have hdet : 0 ≤ (19/10 : ℚ)*(b^2-1/10) - (b+1/3)^2 := by
    nlinarith
  have hs := sq_nonneg ((19/10 : ℚ)*u+(b+1/3)*v)
  have hd := mul_nonneg hdet (sq_nonneg v)
  nlinarith

#print axioms SteinCertificate.check
#print axioms SteinCertificate.energy_identity
#print axioms SteinCertificate.energy_decrease
#print axioms reciprocalUnitStein_checked
#print axioms reciprocalUnit_coercivity

-- #eval (reciprocalUnitStein.check reciprocalUnitCompanion,
--   reciprocalUnitStein.check (1 : Matrix (Fin 2) (Fin 2) ℚ))
-- #eval (energy reciprocalUnitStein.form (![1,0] : Fin 2 → ℚ),
--   energy reciprocalUnitStein.form (reciprocalUnitCompanion.mulVec ![1,0]))
-- #eval (List.finRange 2).map fun i => (List.finRange 2).map fun j => reciprocalUnitCompanion i j
-- #eval (reciprocalUnitStein.margin,
--   (List.finRange 2).map fun i => (List.finRange 2).map fun j => reciprocalUnitStein.form i j)
-- 
end Foundations.Spectral.RationalLyapunov
