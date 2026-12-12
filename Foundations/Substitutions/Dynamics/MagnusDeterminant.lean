import Foundations.Substitutions.Dynamics.SubstitutionMagnusSpectrum

/-! The determinant appears inside the same ordered hierarchy at degree
equal to the alphabet size. Unit, non-unit and singular matrices share one
identity. No spectral splitting or invertibility is assumed.
-/

namespace Foundations.Substitutions.Dynamics.SubstitutionMagnus

open Foundations.WordSubstitution

variable {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]

def selector (v : A → A) : Matrix A A R := fun i j => if v i = j then 1 else 0

/-- The alternating coordinate of the tensor action has multiplier det M.
This is an exact source-matrix identity in arbitrary dimension. -/
theorem tensor_determinant_coordinate (M : Matrix A A R) (v : A → A) :
    (∑ u : A → A, (selector u : Matrix A A R).det * ∏ i, M (u i) (v i)) =
      M.det * (selector v : Matrix A A R).det := by
  let F := (Matrix.detRowAlternating : (A → R) [⋀^A]→ₗ[R] R).toMultilinearMap
  let e : A → A → R := fun a => Pi.single a 1
  have h := F.map_sum (fun i a => M a (v i) • e a)
  have he : (fun i => ∑ a, M a (v i) • e a) = selector v * M.transpose := by
    funext i j
    simp [e, selector, Matrix.mul_apply, Pi.single_apply, eq_comm]
  rw [he] at h
  have ht : ∀ u : A → A, F (fun i => M (u i) (v i) • e (u i)) =
      (∏ i, M (u i) (v i)) * (selector u : Matrix A A R).det := by
    intro u
    exact Matrix.det_mul_column _ _
  simp_rw [ht] at h
  change (selector v * M.transpose).det = _ at h
  rw [Matrix.det_mul, Matrix.det_transpose] at h
  calc
    (∑ u : A → A, (selector u : Matrix A A R).det * ∏ i, M (u i) (v i)) =
        ∑ u : A → A, (∏ i, M (u i) (v i)) * (selector u : Matrix A A R).det := by
          apply Finset.sum_congr rfl
          intro u _
          exact mul_comm _ _
    _ = (selector v : Matrix A A R).det * M.det := h.symm
    _ = _ := mul_comm _ _

theorem selector_identity : (selector (id : A → A) : Matrix A A R) = 1 := by
  ext i j
  simp [selector, Matrix.one_apply]

/-- The alternating coordinate is explicitly nonzero at the identity word. -/
theorem determinant_coordinate_at_identity :
    (selector (id : A → A) : Matrix A A R).det = 1 := by
  rw [selector_identity, Matrix.det_one]

/-- Specialization to the actual incidence counts and the already-proved
degree-n diagonal block. The multiplier is the source determinant D. -/
theorem substitution_determinant_coordinate {n : ℕ} (σ : Substitution (Fin n))
    (v : Fin n → Fin n) :
    (∑ u : Fin n → Fin n, (selector u : Matrix (Fin n) (Fin n) ℤ).det *
      tensorBlock σ n u v) =
      (Matrix.of (fun a b : Fin n => ((σ b).count a : ℤ))).det *
        (selector v : Matrix (Fin n) (Fin n) ℤ).det :=
  tensor_determinant_coordinate (Matrix.of (fun a b : Fin n => ((σ b).count a : ℤ))) v

#print axioms tensor_determinant_coordinate
#print axioms substitution_determinant_coordinate

end Foundations.Substitutions.Dynamics.SubstitutionMagnus
