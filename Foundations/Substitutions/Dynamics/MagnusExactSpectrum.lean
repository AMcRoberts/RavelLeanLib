import Foundations.Substitutions.Dynamics.SubstitutionMagnusSpectrum
import Foundations.FaddeevLeVerrierQ

/-! An executable exact characteristic-polynomial calculation, connected
to the existing Faddeev--LeVerrier proof. Array materialization shares matrix
entries; it does not change the mathematical matrix.
-/

namespace Foundations.Substitutions.Dynamics.SubstitutionMagnus

variable {n : ℕ}

/-- The recursive state is data, so computing one entry cannot trigger
recomputation of an entire previous function-valued matrix. -/
def matrixData (M : Matrix (Fin n) (Fin n) ℚ) : Array (Array ℚ) :=
  Array.ofFn (fun i => Array.ofFn (fun j => M i j))

def dataMatrix (rows : Array (Array ℚ)) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (rows[i.val]?.getD #[])[j.val]?.getD 0

@[simp] theorem dataMatrix_matrixData (M : Matrix (Fin n) (Fin n) ℚ) :
    dataMatrix (matrixData M) = M := by
  funext i j
  simp [dataMatrix, matrixData, i.isLt, j.isLt]

def flvData (M : Matrix (Fin n) (Fin n) ℚ) : ℕ → Array (Array ℚ)
  | 0 => matrixData (0 : Matrix (Fin n) (Fin n) ℚ)
  | 1 => matrixData M
  | k + 2 =>
    let rows := flvData M (k + 1)
    let B : Matrix (Fin n) (Fin n) ℚ := dataMatrix rows
    matrixData (M * (B + (-Matrix.trace B / ((k + 1 : ℕ) : ℚ)) • 1))

def flvSequence (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  dataMatrix (flvData M k)

def flvCoefficient (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : ℚ :=
  -Matrix.trace (flvSequence M k) / (k : ℚ)

theorem flvCoefficient_correct (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    flvCoefficient M k = M.charpoly.coeff (n - k) := by
  apply (Foundations.FaddeevLeVerrierQ.flv_abstract_correctness M (by omega)
    (flvSequence M) (flvCoefficient M) ?_ ?_ ?_ ?_ k hk hkn).1
  · simp [flvSequence, flvData]
  · simp [flvCoefficient]
  · intro j hj
    cases j with
    | zero => omega
    | succ j => simp only [flvSequence, flvData, dataMatrix_matrixData, flvCoefficient]
  · intro j _
    rfl

/-- Ascending coefficient index, including the leading coefficient and
all coefficients beyond the degree. -/
def exactCoefficient (M : Matrix (Fin n) (Fin n) ℚ) (i : ℕ) : ℚ :=
  if i < n then flvCoefficient M (n - i) else if i = n then 1 else 0

theorem exactCoefficient_correct (M : Matrix (Fin n) (Fin n) ℚ) (i : ℕ) :
    exactCoefficient M i = M.charpoly.coeff i := by
  unfold exactCoefficient
  by_cases hi : i < n
  · rw [if_pos hi, flvCoefficient_correct M (n - i) (by omega) (by omega)]
    congr 1
    omega
  · rw [if_neg hi]
    by_cases he : i = n
    · subst i
      rw [if_pos rfl]
      have h := M.charpoly_monic.coeff_natDegree
      simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using h.symm
    · rw [if_neg he]
      symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      omega

def exactCoefficients (M : Matrix (Fin n) (Fin n) ℚ) : List ℚ :=
  (List.range (n + 1)).map (exactCoefficient M)

theorem exactCoefficients_correct (M : Matrix (Fin n) (Fin n) ℚ) :
    exactCoefficients M = (List.range (n + 1)).map M.charpoly.coeff := by
  apply List.map_congr_left
  intro i _
  exact exactCoefficient_correct M i

#print axioms exactCoefficients_correct

end Foundations.Substitutions.Dynamics.SubstitutionMagnus
