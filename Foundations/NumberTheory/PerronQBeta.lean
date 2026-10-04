import Mathlib
import Foundations.WordSubstitution

namespace Foundations.NumberTheory.PerronQBeta

open Foundations.WordSubstitution

abbrev Elem (d : ℕ) := Fin d → ℚ

structure Ring (d : ℕ) where
  charpoly : Fin (d + 1) → ℤ
  monic : charpoly ⟨d, Nat.lt_succ_self d⟩ = 1

def basis (d k : ℕ) (hk : k < d) : Elem d :=
  fun i => if i.1 = k then 1 else 0

def add {d : ℕ} (x y : Elem d) : Elem d := fun i => x i + y i
def sub {d : ℕ} (x y : Elem d) : Elem d := fun i => x i - y i
def neg {d : ℕ} (x : Elem d) : Elem d := fun i => -x i

def zero (d : ℕ) : Elem d := fun _ => 0
def one (d : ℕ) : Elem d := fun i => if i.1 = 0 then 1 else 0

def convolution {d : ℕ} (x y : Elem d) : Fin (2 * d + 1) → ℚ :=
  fun k => ∑ i : Fin d, ∑ j : Fin d,
    if i.1 + j.1 = k.1 then x i * y j else 0

def reduceAt {d : ℕ} (R : Ring d)
    (v : Fin (2 * d + 1) → ℚ) (k : ℕ) : Fin (2 * d + 1) → ℚ :=
  if hk : d ≤ k ∧ k < 2 * d then
    let lead := v ⟨k, by omega⟩
    fun n =>
      if n.1 = k then 0
      else v n - lead *
        ∑ i : Fin d,
          if n.1 = k - d + i.1 then
            (R.charpoly (Fin.castSucc i) : ℚ)
          else 0
  else v

def reduce {d : ℕ} (R : Ring d)
    (v : Fin (2 * d + 1) → ℚ) : Fin (2 * d + 1) → ℚ :=
  ((List.range (2 * d)).reverse).foldl (reduceAt R) v

def mul {d : ℕ} (R : Ring d) (x y : Elem d) : Elem d :=
  fun i => reduce R (convolution x y) ⟨i.1, by omega⟩

def replaceColumn {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (b : Fin n → ℚ) (column : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if j = column then b i else M i j

def rationalCramerSolve {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (b : Fin n → ℚ) : Option (Fin n → ℚ) :=
  let denominator := M.det
  if h : denominator = 0 then none
  else some (fun j => (replaceColumn M b j).det / denominator)

theorem rationalCramerSolve_of_det_ne_zero
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (b : Fin n → ℚ) (hdet : M.det ≠ 0) :
    ∃ x, rationalCramerSolve M b = some x ∧ M.mulVec x = b := by
  unfold rationalCramerSolve
  simp only [hdet, ↓reduceDIte]
  let x : Fin n → ℚ := (M.det)⁻¹ • Matrix.cramer M b
  have hx : x = fun j =>
      (replaceColumn M b j).det / M.det := by
    funext j
    simp [x, Matrix.cramer_apply, div_eq_mul_inv]
    have hreplace : replaceColumn M b j = M.updateCol j b := by
      ext i k
      by_cases h : k = j <;> simp [replaceColumn, Matrix.updateCol, h, eq_comm]
    rw [hreplace]
    ring
  refine ⟨x, ?_, ?_⟩
  · exact congrArg some hx.symm
  · rw [show x = (M.det)⁻¹ • Matrix.cramer M b by rfl]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer]
    simp [hdet]

def multiplicationMatrix {d : ℕ} (R : Ring d)
    (a : Elem d) : Matrix (Fin d) (Fin d) ℚ :=
  fun i j => mul R a (basis d j.1 j.isLt) i

def inverse {d : ℕ} (R : Ring d) (a : Elem d) : Option (Elem d) :=
  (rationalCramerSolve (multiplicationMatrix R a) (one d)).map id

def cramerSolve {d n : ℕ} (R : Ring d)
    (M : Matrix (Fin n) (Fin n) (Elem d))
    (b : Fin n → Elem d) : Option (Fin n → Elem d) :=
  let denominator :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
      let term := (List.ofFn (fun i : Fin n => M i (σ i))).foldl
        (fun acc entry => mul R acc entry) (one d)
      if σ.sign = 1 then term else neg term)
  if h : denominator = zero d then none
  else inverse R denominator |>.map (fun inverseDenom =>
    fun j =>
      let numerator :=
        (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
          let term := (List.ofFn (fun i : Fin n =>
              if σ i = j then b i else M i (σ i))).foldl
            (fun acc entry => mul R acc entry) (one d)
          if σ.sign = 1 then term else neg term)
      mul R numerator inverseDenom)

structure SolveResult (d : ℕ) where
  solved : Bool
  vector : Fin d → Elem d

def constant {d : ℕ} (z : ℤ) : Elem d :=
  fun i => if i.1 = 0 then (z : ℚ) else 0

def beta {d : ℕ} : Elem d :=
  fun i => if i.1 = 1 then 1 else 0

def shiftEntry {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (i j : Fin d) : Elem d :=
  if i = j then sub beta (constant (M i j))
  else neg (constant (M i j))

def reducedIndex {d : ℕ} (i : Fin (d - 1)) : Fin d :=
  ⟨i.1, by omega⟩

def reducedShiftMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
  (hd : 1 ≤ d) : Matrix (Fin (d - 1)) (Fin (d - 1)) (Elem d) :=
  fun i j => shiftEntry M (reducedIndex i) (reducedIndex j)

def reducedShiftRhs {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (hd : 1 ≤ d) : Fin (d - 1) → Elem d :=
  fun i => neg (constant (M (reducedIndex i) ⟨d - 1, by omega⟩))

def normalizeLast {d : ℕ} (hd : 1 ≤ d)
    (x : Fin (d - 1) → Elem d) : Fin d → Elem d :=
  fun i => if h : i.1 < d - 1 then x ⟨i.1, h⟩ else one d

def rightCramer {d : ℕ} (R : Ring d)
    (M : Matrix (Fin d) (Fin d) ℤ)
    (hd : 2 ≤ d) : Option (Fin d → Elem d) :=
  (cramerSolve
    R
    (reducedShiftMatrix M (by omega))
    (reducedShiftRhs M (by omega))).map
      (normalizeLast (by omega))

def leftCramer {d : ℕ} (R : Ring d)
    (M : Matrix (Fin d) (Fin d) ℤ)
    (hd : 2 ≤ d) : Option (Fin d → Elem d) :=
  rightCramer R (fun i j => M j i) hd

def incidenceIntegerMatrix {n : ℕ}
    (σ : Foundations.WordSubstitution.Substitution (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => incidenceMatrix σ i j

def substitutionRightCramer {n : ℕ}
    (R : Ring n)
    (σ : Foundations.WordSubstitution.Substitution (Fin n))
    (hn : 2 ≤ n) : Option (Fin n → Elem n) :=
  rightCramer R (incidenceIntegerMatrix σ) hn

def substitutionLeftCramer {n : ℕ}
    (R : Ring n)
    (σ : Foundations.WordSubstitution.Substitution (Fin n))
    (hn : 2 ≤ n) : Option (Fin n → Elem n) :=
  leftCramer R (incidenceIntegerMatrix σ) hn
end Foundations.NumberTheory.PerronQBeta

