/- Ravel Project, various models
The rational execution of the joint separator uses the same certified
Faddeev–LeVerrier calculation as the substitution spectral machine. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticFibre
import Foundations.Spectral.ExactQCharpoly
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Polynomial Foundations.Spectral

variable {T : Type} [Fintype T] {n : ℕ}
def rationalSeparator (C : Matrix (Fin n) (Fin n) ℚ) (one : T → ℚ)
    (table : T → T → ℚ) (j : T) : ℚ :=
  let coeff := qCharpoly n C
  ∑ i ∈ Finset.range (n+1), coeff.getD i 0 * (next table)^[i] one j

theorem rationalSeparator_eq (C : Matrix (Fin n) (Fin n) ℚ) (one : T → ℚ)
    (table : T → T → ℚ) :
    rationalSeparator C one table = evalWords one table C.charpoly := by
  funext j
  unfold rationalSeparator evalWords
  have deg : C.charpoly.natDegree = n := by rw [charpoly_natDegree_eq_dim,Fintype.card_fin]
  have inc : C.charpoly.support ⊆ Finset.range (n+1) := by
    intro i hi
    rw [Finset.mem_range,← deg]
    exact Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hi))
  rw [Finset.sum_subset inc (by
    intro i _ hi
    rw [notMem_support_iff.mp hi,zero_mul])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases hn : 0 < n
  · rw [qCharpoly_getD_eq_charpoly_coeff n C hn i le]
  · have z : n = 0 := by omega
    subst n
    have zi : i = 0 := by omega
    subst i
    simp [qCharpoly]

theorem rational_kills (C : Matrix (Fin n) (Fin n) ℚ) (one : T → ℚ)
    (table : T → T → ℚ) (s : T → Matrix (Fin n) (Fin n) ℚ)
    (id : combine s one = 1) (mul : ∀ i, combine s (table i) = C * s i) :
    combine s (rationalSeparator C one table) = 0 := by
  rw [rationalSeparator_eq,evalWords_eq _ _ _ _ id mul,Matrix.aeval_self_charpoly]
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
