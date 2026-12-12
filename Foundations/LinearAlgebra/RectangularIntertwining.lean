import Mathlib

/-!
# Rectangular matrix intertwining

Generic finite-dimensional algebra for a rectangular factorization.  The
identities are independent of any paper, substitution, or dynamical system.
-/

namespace Foundations

section RectangularFactor

variable {ι κ R : Type*}
variable [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]
variable [CommSemiring R]

def occurrenceMatrix (U : Matrix ι κ R) (V : Matrix κ ι R) : Matrix ι ι R := U * V

def substitutionMatrix (U : Matrix ι κ R) (V : Matrix κ ι R) : Matrix κ κ R := V * U

theorem occurrence_pow_succ (U : Matrix ι κ R) (V : Matrix κ ι R) :
    ∀ n : ℕ, (U * V) ^ (n + 1) = U * (V * U) ^ n * V := by
  intro n
  induction n with
  | zero =>
      change (U * V) ^ 1 = U * (1 : Matrix κ κ R) * V
      rw [pow_one, Matrix.mul_one]
  | succ n ih =>
      calc
        (U * V) ^ (Nat.succ n + 1)
            = (U * V) ^ (n + 1) * (U * V) := by
                rw [show Nat.succ n + 1 = (n + 1) + 1 by omega, pow_succ]
        _ = (U * (V * U) ^ n * V) * (U * V) := by rw [ih]
        _ = U * ((V * U) ^ n * (V * U)) * V := by
              calc
                (U * (V * U) ^ n * V) * (U * V) =
                    (U * (V * U) ^ n) * (V * (U * V)) := Matrix.mul_assoc _ _ _
                _ = (U * (V * U) ^ n) * ((V * U) * V) := by
                      rw [← Matrix.mul_assoc V U V]
                _ = U * ((V * U) ^ n * ((V * U) * V)) := Matrix.mul_assoc _ _ _
                _ = U * (((V * U) ^ n * (V * U)) * V) := by
                      rw [← Matrix.mul_assoc ((V * U) ^ n) (V * U) V]
                _ = U * ((V * U) ^ n * (V * U)) * V := by
                      rw [← Matrix.mul_assoc U ((V * U) ^ n * (V * U)) V]
        _ = U * (V * U) ^ (Nat.succ n) * V := by rw [pow_succ]

theorem substitution_pow_succ (U : Matrix ι κ R) (V : Matrix κ ι R) :
    ∀ n : ℕ, (V * U) ^ (n + 1) = V * (U * V) ^ n * U := by
  intro n
  induction n with
  | zero =>
      change (V * U) ^ 1 = V * (1 : Matrix ι ι R) * U
      rw [pow_one, Matrix.mul_one]
  | succ n ih =>
      calc
        (V * U) ^ (Nat.succ n + 1)
            = (V * U) ^ (n + 1) * (V * U) := by
                rw [show Nat.succ n + 1 = (n + 1) + 1 by omega, pow_succ]
        _ = (V * (U * V) ^ n * U) * (V * U) := by rw [ih]
        _ = V * ((U * V) ^ n * (U * V)) * U := by
              calc
                (V * (U * V) ^ n * U) * (V * U) =
                    (V * (U * V) ^ n) * (U * (V * U)) := Matrix.mul_assoc _ _ _
                _ = (V * (U * V) ^ n) * ((U * V) * U) := by
                      rw [← Matrix.mul_assoc U V U]
                _ = V * ((U * V) ^ n * ((U * V) * U)) := Matrix.mul_assoc _ _ _
                _ = V * (((U * V) ^ n * (U * V)) * U) := by
                      rw [← Matrix.mul_assoc ((U * V) ^ n) (U * V) U]
                _ = V * ((U * V) ^ n * (U * V)) * U := by
                      rw [← Matrix.mul_assoc V ((U * V) ^ n * (U * V)) U]
        _ = V * (U * V) ^ (Nat.succ n) * U := by rw [pow_succ]

theorem occurrenceMatrix_pow_succ (U : Matrix ι κ R) (V : Matrix κ ι R) (n : ℕ) :
    occurrenceMatrix U V ^ (n + 1) = U * substitutionMatrix U V ^ n * V := by
  simpa [occurrenceMatrix, substitutionMatrix] using occurrence_pow_succ U V n

theorem substitutionMatrix_pow_succ (U : Matrix ι κ R) (V : Matrix κ ι R) (n : ℕ) :
    substitutionMatrix U V ^ (n + 1) = V * occurrenceMatrix U V ^ n * U := by
  simpa [occurrenceMatrix, substitutionMatrix] using substitution_pow_succ U V n

end RectangularFactor
end Foundations
