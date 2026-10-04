import Mathlib

/-! # Proof-only entrywise perturbation estimates

These lemmas belong to the classical completeness bridge. They introduce
no computational replacement for the project's rational arithmetic.
-/

namespace Foundations.Spectral.RationalLyapunov

open Matrix
open scoped BigOperators

noncomputable def realSquareNorm {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, (v i)^2
noncomputable def realMatrixEnergy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : ℝ := v ⬝ᵥ H.mulVec v

theorem real_energy_entrywise_bound {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (delta : ℝ) (hd : 0 ≤ delta) (hE : ∀ i j, |E i j| ≤ delta) (v : Fin n → ℝ) :
    |realMatrixEnergy E v| ≤ (n : ℝ)^2 * delta * realSquareNorm v := by
  have hpair : ∀ i j : Fin n, |v i * v j| ≤ realSquareNorm v := by
    intro i j
    have hi : (v i)^2 ≤ realSquareNorm v :=
      Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)
    have hj : (v j)^2 ≤ realSquareNorm v :=
      Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
    rw [abs_mul]
    nlinarith [sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j)]
  have he : realMatrixEnergy E v = ∑ i, ∑ j, E i j * (v i*v j) := by
    simp only [realMatrixEnergy,Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  calc
    |∑ i, ∑ j, E i j * (v i*v j)| ≤ ∑ i, ∑ j, |E i j * (v i*v j)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, delta*realSquareNorm v := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (hE i j) (hpair i j) (abs_nonneg _) hd
    _ = _ := by simp; ring

theorem real_energy_perturbation_lower {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℝ)
    (epsilon delta : ℝ) (hd : 0 ≤ delta)
    (hclose : ∀ i j, |K i j-H i j| ≤ delta)
    (hmargin : (n : ℝ)^2*delta ≤ epsilon)
    (hH : ∀ v, (2*epsilon)*realSquareNorm v ≤ realMatrixEnergy H v) :
    ∀ v, epsilon*realSquareNorm v ≤ realMatrixEnergy K v := by
  intro v
  have he := real_energy_entrywise_bound (K-H) delta hd hclose v
  have hn : 0 ≤ realSquareNorm v := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hmul := mul_le_mul_of_nonneg_right hmargin hn
  have hid : realMatrixEnergy (K-H) v = realMatrixEnergy K v-realMatrixEnergy H v := by
    simp [realMatrixEnergy,Matrix.sub_mulVec,dotProduct_sub]
  rw [hid] at he
  have hh := hH v
  have hlo := neg_abs_le (realMatrixEnergy K v-realMatrixEnergy H v)
  linarith

/-- Perturbing the form by delta entrywise perturbs its Stein defect by
at most `(1+n² B²) delta`, where B bounds the companion's entries. -/
theorem stein_defect_entrywise_perturbation {n : ℕ}
    (A H K : Matrix (Fin n) (Fin n) ℝ) (B delta : ℝ)
    (hB : 0 ≤ B) (hd : 0 ≤ delta)
    (hA : ∀ i j, |A i j| ≤ B) (hclose : ∀ i j, |K i j-H i j| ≤ delta) :
    ∀ i j, |(K-A.transpose*K*A) i j-(H-A.transpose*H*A) i j| ≤
      (1+(n : ℝ)^2*B^2)*delta := by
  intro i j
  let E := K-H
  have he : (A.transpose*E*A) i j =
      ∑ k, ∑ l, A l i * E l k * A k j := by
    simp [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  have hb : |(A.transpose*E*A) i j| ≤ (n : ℝ)^2*B^2*delta := by
    rw [he]
    calc
      |∑ k, ∑ l, A l i * E l k * A k j| ≤ ∑ k, ∑ l, |A l i * E l k * A k j| := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        exact Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _k : Fin n, ∑ _l : Fin n, B*delta*B := by
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul,abs_mul]
        exact mul_le_mul (mul_le_mul (hA l i) (hclose l k) (abs_nonneg _) hB)
          (hA k j) (abs_nonneg _) (mul_nonneg hB hd)
      _ = _ := by simp; ring
  have hm : (K-A.transpose*K*A)-(H-A.transpose*H*A) = E-A.transpose*E*A := by
    dsimp [E]
    simp only [Matrix.mul_sub,Matrix.sub_mul]
    abel
  have hh := congrArg (fun M => M i j) hm
  simp only [Matrix.sub_apply] at hh
  simp only [Matrix.sub_apply]
  rw [hh]
  have hdij : |E i j| ≤ delta := hclose i j
  calc
    |E i j-(A.transpose*E*A) i j| ≤ |E i j|+|(A.transpose*E*A) i j| := abs_sub _ _
    _ ≤ delta+(n : ℝ)^2*B^2*delta := add_le_add hdij hb
    _ = _ := by ring

/-- Rational symmetric matrices are entrywise dense in real symmetric
matrices. Symmetry is preserved by choosing one rational per unordered
coordinate pair, not by independent approximation of both halves. -/
theorem exists_rational_symmetric_approximation {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.transpose = H)
    (delta : ℝ) (hd : 0 < delta) :
    ∃ K : Matrix (Fin n) (Fin n) ℚ, K.transpose = K ∧
      ∀ i j, |(K i j : ℝ)-H i j| < delta := by
  classical
  have hrat : ∀ i j, ∃ q : ℚ, |(q : ℝ)-H i j| < delta := by
    intro i j
    obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn (show H i j-delta < H i j+delta by linarith)
    exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  choose q hq using hrat
  let K : Matrix (Fin n) (Fin n) ℚ := fun i j => if i ≤ j then q i j else q j i
  refine ⟨K,?_,?_⟩
  · ext i j
    change (if j ≤ i then q j i else q i j) = (if i ≤ j then q i j else q j i)
    by_cases hij : i ≤ j
    · by_cases hji : j ≤ i
      · have he := le_antisymm hij hji; subst j; simp
      · simp [hij,hji]
    · have hji := le_of_not_ge hij; simp [hij,hji]
  · intro i j
    dsimp [K]
    split
    · exact hq i j
    · have hs : H j i = H i j := congrArg (fun M => M i j) hH
      rw [← hs]
      exact hq j i

/-- A real quadratic inequality on the cast of a rational symmetric
matrix supplies exactly the rational PSD premise used by weighted Gram. -/
theorem rational_posSemidef_of_real_energy {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℚ) (hM : M.transpose = M)
    (hbound : ∀ v : Fin n → ℝ, 0 ≤ realMatrixEnergy (fun i j => (M i j : ℝ)) v) :
    M.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change M.conjTranspose = M
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial]
    exact congrArg (fun N => N i j) hM
  · intro v
    have h := hbound (fun i => (v i : ℝ))
    have he : realMatrixEnergy (fun i j => (M i j : ℝ)) (fun i => (v i : ℝ)) =
        ((v ⬝ᵥ M.mulVec v : ℚ) : ℝ) := by
      simp [realMatrixEnergy,Matrix.mulVec,dotProduct]
    rw [he] at h
    simpa only [star_trivial] using (show (0 : ℚ) ≤ v ⬝ᵥ M.mulVec v by exact_mod_cast h)

end Foundations.Spectral.RationalLyapunov
