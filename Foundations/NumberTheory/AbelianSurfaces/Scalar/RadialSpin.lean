/- Ravel Project, various models
Root-free rank-four radial Hecke equations. Shift subsets move the
strictly increasing exponents, with zero assigned to collisions.
This module concerns the algebraic radial model only. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSpin
import Foundations.CompanionCharpoly
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
open Matrix Betti
abbrev FourByFour (K : Type) := Matrix (Fin 4) (Fin 4) K
abbrev Exponents := Fin 4 → ℕ
def origin : Exponents := fun i => i.val

variable {K : Type} [CommRing K]

def advance (S : Finset (Fin 4)) (n : Exponents) : Exponents :=
  fun i => if i ∈ S then n i+1 else n i

def row (C : FourByFour K) : ℕ → Fin 4 → K
  | 0 => ![1,0,0,0]
  | k+1 => row C k ᵥ* C

def rows (C : FourByFour K) (n : Exponents) : FourByFour K := Matrix.of fun i => row C (n i)
def value (C : FourByFour K) (n : Exponents) : K := (rows C n).det

theorem wall (C : FourByFour K) (n : Exponents) {i j : Fin 4} (ne : i ≠ j)
    (eq : n i = n j) : value C n = 0 := by
  apply Matrix.det_zero_of_row_eq ne
  exact congrArg (row C) eq

theorem advance_row (C : FourByFour K) (n : Exponents) (i : Fin 4) (j : Fin 4) :
    (rows C n * C) i j = row C (n i+1) j := by
  simp only [rows,Matrix.mul_apply,of_apply,row,vecMul,dotProduct]

theorem split_rows (A B : FourByFour K) :
    (A+B).det = ∑ S : Finset (Fin 4), (Matrix.of (S.piecewise A B)).det :=
  (Matrix.detRowAlternating.toMultilinearMap.map_add_univ A B)

def factor (S : Finset (Fin 4)) (t : K) (i : Fin 4) := if i ∈ S then -1 else t

theorem factor_prod (S : Finset (Fin 4)) (t : K) :
    ∏ i, factor S t i = (-1:K)^S.card * t^(4-S.card) := by
  unfold factor
  rw [Finset.prod_ite (fun _ => (-1:K)) (fun _ => t)]
  have l : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  have r : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by ext; simp
  rw [l,r,Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

theorem row_term (C : FourByFour K) (n : Exponents) (t : K) (S : Finset (Fin 4)) :
    (Matrix.of (S.piecewise (-(rows C n * C)) (t • rows C n))).det =
      (-1:K)^S.card * t^(4-S.card) * value C (advance S n) := by
  rw [← factor_prod,value,← Matrix.det_mul_column]
  congr 1
  ext i j
  by_cases h : i ∈ S
  · simp [Finset.piecewise,h,factor,advance_row]
    simp [rows,advance,h]
  · simp [Finset.piecewise,h,factor,rows,advance]

def pencil (w : Exponents → K) (n : Exponents) (t : K) :=
  ∑ S : Finset (Fin 4), (-1:K)^S.card * t^(4-S.card) * w (advance S n)

theorem pencil_eq (C : FourByFour K) (n : Exponents) (t : K) :
    pencil (value C) n t = value C n * C.charpoly.eval t := by
  unfold pencil
  simp_rw [← row_term]
  rw [← split_rows,Matrix.eval_charpoly,value,← det_mul]
  have eq : Matrix.scalar (Fin 4) t = t • (1:FourByFour K) := by
    ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply,h]
  rw [Matrix.mul_sub,eq,Matrix.mul_smul,Matrix.mul_one,sub_eq_neg_add]

def companion (a b c d : K) : FourByFour K :=
  Matrix.reindex Fin.revPerm Fin.revPerm
    (Foundations.CompanionCharpoly.RingModel.companion ![-d,c,-b,a])

theorem companion_entries (a b c d : K) :
    companion a b c d = !![0,1,0,0;0,0,1,0;0,0,0,1;-d,c,-b,a] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem frame_one (a b c d : K) : rows (companion a b c d) origin = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [origin,rows,row,vecMul,dotProduct,Fin.sum_univ_succ,companion_entries]

theorem normalized (a b c d : K) : value (companion a b c d) origin = 1 := by
  rw [value,frame_one,det_one]

set_option maxHeartbeats 1000000 in
theorem companion_char (a b c d t : K) :
    (companion a b c d).charpoly.eval t = t^4-a*t^3+b*t^2-c*t+d := by
  rw [companion,Matrix.charpoly_reindex,Foundations.CompanionCharpoly.RingModel.companion_charpoly]
  simp [Fin.sum_univ_succ]
  ring

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
