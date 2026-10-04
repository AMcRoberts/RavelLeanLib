import Foundations.Substitutions.ParameterizedSubstitutionConstructor

/-!
# The Perron datum's eigenvalue is the canonical incidence root

A positive left eigenvector with eigenvalue `λ` of a nonnegative matrix bounds
every real eigenvalue by `λ`. So the `λ` of any `PerronData` is the largest
real root of the incidence characteristic polynomial above one, which is
`canonicalPerronRoot`.
-/

namespace Foundations.Substitutions

open Foundations.Spectral Foundations.WordSubstitution

/-- A positive left eigenvector bounds every real eigenvalue of a nonnegative
matrix. -/
theorem eigenvalue_le_of_pos_left_eigen {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (hM : ∀ i j, 0 ≤ M i j) (x : A → ℝ) (hx : ∀ i, 0 < x i)
    (β : ℝ) (hleft : ∀ j, ∑ i, M i j * x i = β * x j)
    (μ : ℝ) (u : A → ℝ) (hu : u ≠ 0) (hMu : ∀ i, ∑ j, M i j * u j = μ * u i) :
    μ ≤ β := by
  have hW : 0 < ∑ i, x i * |u i| := by
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hx i).le (abs_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hx j) (abs_pos.mpr hj)⟩
  have h1 : ∀ i, |μ| * |u i| ≤ ∑ j, M i j * |u j| := by
    intro i
    rw [← abs_mul, ← hMu i]
    calc |∑ j, M i j * u j| ≤ ∑ j, |M i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, M i j * |u j| :=
          Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hM i j)]
  have h2 : |μ| * ∑ i, x i * |u i| ≤ β * ∑ i, x i * |u i| := by
    calc |μ| * ∑ i, x i * |u i| = ∑ i, x i * (|μ| * |u i|) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, x i * ∑ j, M i j * |u j| :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hx i).le
      _ = ∑ j, |u j| * ∑ i, M i j * x i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = β * ∑ i, x i * |u i| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [hleft j]; ring
  exact (le_abs_self μ).trans (le_of_mul_le_mul_right h2 hW)

/-- **The eigenvalue of a Perron datum is the canonical Perron root.** -/
theorem PerronData.lam_eq_canonicalPerronRoot {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} (P : PerronData σ) :
    P.lam = canonicalPerronRoot σ := by
  have C := CanonicalPerronRootCertificate.ofPerronData P
  have hne : P.omega ≠ 0 := by
    intro h
    have hneuniv : (Finset.univ : Finset A).Nonempty := by
      by_contra hh
      have hu := P.omega_unit
      rw [Finset.not_nonempty_iff_eq_empty.mp hh] at hu
      simp at hu
    obtain ⟨a, _⟩ := hneuniv
    have := P.omega_pos a
    rw [h] at this
    simp at this
  have hmul : (incidenceRealMatrix σ).mulVec P.omega = P.lam • P.omega := by
    funext i
    simpa [incidenceRealMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] using P.eigen_omega i
  have hdet : (perronShiftMatrix σ P.lam).det = 0 := by
    apply (Matrix.exists_mulVec_eq_zero_iff).mp
    refine ⟨P.omega, hne, ?_⟩
    rw [perronShiftMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul,
      sub_self]
  have hle : P.lam ≤ C.lam := C.largest_root P.lam_gt_one hdet
  obtain ⟨u, hu0, hu⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr C.determinant_zero
  have hMu : ∀ i, ∑ j, incidenceRealMatrix σ i j * u j = C.lam * u i := by
    intro i
    have h := congrFun hu i
    rw [perronShiftMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have h' : ∑ j, incidenceRealMatrix σ i j * u j = (incidenceRealMatrix σ).mulVec u i := rfl
    have hl : C.lam = canonicalPerronRoot σ := rfl
    rw [h', hl]
    linarith
  have hge : C.lam ≤ P.lam :=
    eigenvalue_le_of_pos_left_eigen (incidenceRealMatrix σ)
      (fun i j => by unfold incidenceRealMatrix; exact Nat.cast_nonneg _)
      P.omega_dual P.omega_dual_pos P.lam
      (fun j => by simpa [incidenceRealMatrix, Matrix.map_apply] using P.eigen_omega_dual j)
      C.lam u hu0 hMu
  exact (hge.antisymm hle).symm ▸ (CanonicalPerronRootCertificate.lam_eq_canonical C).symm

end Foundations.Substitutions
