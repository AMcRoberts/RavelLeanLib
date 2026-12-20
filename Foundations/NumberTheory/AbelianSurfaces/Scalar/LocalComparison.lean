/- Ravel Project, various models
Finite-word local comparison, simultaneously over all based local groups.
See docs/ScalarReturn.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Transport
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GramSelection

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix Topology
noncomputable section

variable {K R : Type} [Field K] [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- On any fibre of the common chart, compare the two collections of
local matrices. Here Λ indexes the places. The generating family,
the precision and the representatives in the finite quotients may
vary. The conjugator and the similitude scalar are common. -/
theorem compare_places {Λ : Type} {G : Λ → Type}
    [∀ l, Group (G l)] [∀ l, TopologicalSpace (G l)]
    (φ : R →+* K) (J : Ideal R) (proper : J ≠ ⊤)
    (A B : Fin 16 → M4 R) (good : (gram fun i => (A i).map φ).det ≠ 0)
    (pair : ∀ i j, finiteMatch J (A i*A j) (B i*B j))
    (triple : ∀ i j k, finiteMatch J (A i*A j*A k) (B i*B j*B k))
    (invert : ∀ i, IsUnit ((A i).map φ)) (S T : M4 K)
    (s : IsUnit S) (t : IsUnit T) (μ : Fin 16 → K)
    (left : ∀ i, ((A i).map φ)ᵀ * S * (A i).map φ = μ i • S)
    (right : ∀ i, ((B i).map φ)ᵀ * T * (B i).map φ = μ i • T)
    (ρ σ : ∀ l, G l →* M4 R)
    (hr : ∀ l, Continuous (fun g => (ρ l g).map φ))
    (hs : ∀ l, Continuous (fun g => (σ l g).map φ))
    (gen : ∀ l, Set (G l))
    (dense : ∀ l, Dense (Subgroup.closure (gen l) : Set (G l)))
    (mixed : ∀ l, ∀ g ∈ gen l, ∀ i, finiteMatch J (ρ l g * A i) (σ l g * B i)) :
    ∃ (P : (M4 K)ˣ) (c : K), c ≠ 0 ∧ P.valᵀ * T * P.val = c • S ∧
      ∀ l g, (σ l g).map φ * P.val = P.val * (ρ l g).map φ := by
  obtain ⟨P,test,localEq⟩ := integral_frame φ J proper A B (by decide) good pair triple
  have tr (i) : ((A i).map φ)ᵀ * P.valᵀ = P.valᵀ * ((B i).map φ)ᵀ := by
    rw [← transpose_mul,← transpose_mul,test]
  have change (i) : ((A i).map φ)ᵀ * (P.valᵀ*T*P.val) * (A i).map φ =
      μ i • (P.valᵀ*T*P.val) := by
    calc
      _ = ((A i).map φ)ᵀ * P.valᵀ * T * (P.val * (A i).map φ) := by simp only [Matrix.mul_assoc]
      _ = P.valᵀ * (((B i).map φ)ᵀ * T * (B i).map φ) * P.val := by
        rw [tr,← test i]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [right,mul_smul_comm,smul_mul_assoc]
  obtain ⟨c,nz,form⟩ := form_unique _ (by decide) good invert S _ s
    ((((isUnit_transpose _).mpr P.isUnit).mul t).mul P.isUnit) μ left change
  refine ⟨P,c,nz,form,fun l => ?_⟩
  let f : M4 R →* M4 K := (φ.mapMatrix : M4 R →+* M4 K).toMonoidHom
  exact local_group (f.comp (ρ l)) (f.comp (σ l)) (hr l) (hs l) P.val (gen l)
    (dense l) (fun g hg => localEq _ _ (mixed l g hg))

omit [TopologicalSpace K] [T2Space K] [IsTopologicalRing K] in
/-- The transported form respects orthogonality in both directions.
This is the orthogonal-complement step needed before passing to the
symplectic middle quotient. -/
theorem orthogonal_iff {n : Type} [Fintype n] [DecidableEq n]
    (P S T : Matrix n n K) {c : K} (nz : c ≠ 0)
    (form : Pᵀ*T*P = c • S) (v w : n → K) :
    (P *ᵥ v) ⬝ᵥ T *ᵥ P *ᵥ w = 0 ↔ v ⬝ᵥ S *ᵥ w = 0 := by
  rw [dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,
    dotProduct_mulVec,vecMul_vecMul,form,vecMul_smul,smul_dotProduct,
    smul_eq_mul,mul_eq_zero]
  simp [nz,dotProduct_mulVec]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
