/- Ravel Project, various models
The commutant branch of `positive_branch` collapses over an algebraically closed field.

A nonscalar matrix that commutes with a multiplicative family has an eigenvalue over an
algebraically closed field. Its eigenspace is a proper nonzero invariant subspace. The
Gram determinant of a 16-word frame commutes with any field embedding. So a frame
over `ℚ_p` exists exactly when the family spans the full matrix algebra over the
extension. A family that spans everything has no proper invariant subspace. Hence
`uniformFrames` is equivalent to absolute irreducibility of the Tate representation
restricted to every finite-index subgroup (`frames_iff_absolute`). Positive `r` produces
one proper nonzero invariant subspace over `\bar ℚ_p` (`positive_absolute`). The
commutant branch is gone. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeepDensity
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
noncomputable section

variable {G n K F : Type} [Monoid G] [Fintype n] [DecidableEq n] [Field K] [Field F]

/-- The family transported along a field embedding. -/
def mapFamily (f : K →+* F) (ρ : G →* Matrix n n K) : G →* Matrix n n F :=
  (f.mapMatrix : Matrix n n K →+* Matrix n n F).toMonoidHom.comp ρ

theorem map_family_apply (f : K →+* F) (ρ : G →* Matrix n n K) (g : G) :
    mapFamily f ρ g = (ρ g).map f := rfl

omit [DecidableEq n] in
/-- The Gram matrix commutes with field embeddings. -/
theorem gram_map {I : Type} [Fintype I] (f : K →+* F) (a : I → Matrix n n K) :
    gram (fun i => (a i).map f) = (gram a).map f := by
  ext i j
  simp [gram, Matrix.trace, ← Matrix.map_mul, map_sum]

omit [DecidableEq n] in
/-- The Gram determinant is nonzero over `K` exactly when it is nonzero over `F`. -/
theorem gram_det_map {I : Type} [Fintype I] [DecidableEq I] (f : K →+* F)
    (a : I → Matrix n n K) :
    (gram (fun i => (a i).map f)).det ≠ 0 ↔ (gram a).det ≠ 0 := by
  rw [gram_map, show ((gram a).map f).det = f (gram a).det from (RingHom.map_det f (gram a)).symm]
  exact (map_ne_zero f)

/-- **The commutant branch dies.** Over an algebraically closed field, a nonscalar
matrix commuting with the family has an eigenspace that is a proper nonzero invariant
subspace. -/
theorem commutant_eigenspace [IsAlgClosed F] [Nonempty n] (ρ : G →* Matrix n n F)
    (X : Matrix n n F) (comm : ∀ g, X * ρ g = ρ g * X) (ns : ∀ c : F, X ≠ scalar n c) :
    ∃ W : Submodule F (n → F), W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g, ∀ w ∈ W, ρ g *ᵥ w ∈ W := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  have mem (w : n → F) : w ∈ Module.End.eigenspace (Matrix.toLin' X) c ↔ X *ᵥ w = c • w := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  refine ⟨_, Module.End.hasEigenvalue_iff.mp hc, fun top => ns c ?_, fun g w hw => ?_⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv := (mem v).mp (top ▸ Submodule.mem_top)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hv, Matrix.scalar_apply,
      ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
  · rw [mem] at hw ⊢
    rw [mulVec_mulVec, comm, ← mulVec_mulVec, hw, mulVec_smul]

/-- A subspace invariant under a spanning family is trivial. -/
theorem spanning_irreducible {I : Type} [Fintype I] (A : I → Matrix n n F)
    (onto : Function.Surjective (synth A)) (W : Submodule F (n → F))
    (inv : ∀ i, ∀ w ∈ W, A i *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨w, hw, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra none
    push Not at none
    exact ne (funext none)
  have all (M : Matrix n n F) : M *ᵥ w ∈ W := by
    obtain ⟨c, rfl⟩ := onto M
    change (∑ i, c i • A i) *ᵥ w ∈ W
    rw [sum_mulVec]
    exact W.sum_mem fun i _ => by rw [smul_mulVec]; exact W.smul_mem _ (inv i w hw)
  rw [eq_top_iff]
  intro v _
  have e : vecMulVec v (Pi.single j (w j)⁻¹) *ᵥ w = v := by
    rw [vecMulVec_mulVec, single_dotProduct, inv_mul_cancel₀ hj]
    simp
  exact e ▸ all _

/-- **Dichotomy over an algebraically closed extension.** A multiplicative family over
`K` has a full-rank Gram frame over `K`, or its transport to an algebraically closed
extension stabilizes a proper nonzero subspace. -/
theorem absolute_dichotomy [IsAlgClosed F] [Nonempty n] (f : K →+* F) (ρ : G →* Matrix n n K) :
    (∃ a : Fin (Fintype.card n * Fintype.card n) → G, (gram (ρ ∘ a)).det ≠ 0) ∨
    ∃ W : Submodule F (n → F), W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g, ∀ w ∈ W, mapFamily f ρ g *ᵥ w ∈ W := by
  rcases span_trichotomy (mapFamily f ρ) with s | w | ⟨X, comm, ns⟩
  · left
    obtain ⟨a, ha⟩ := select_words (mapFamily f ρ) s
    exact ⟨a, (gram_det_map f (ρ ∘ a)).mp ha⟩
  · exact Or.inr w
  · exact Or.inr (commutant_eigenspace _ X comm ns)

/-- A full-rank Gram frame over `K` kills every proper invariant subspace over `F`. -/
theorem frame_irreducible {I : Type} [Fintype I] [DecidableEq I] (f : K →+* F)
    (ρ : G →* Matrix n n K) (a : I → G) (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (good : (gram (ρ ∘ a)).det ≠ 0) (W : Submodule F (n → F))
    (inv : ∀ g, ∀ w ∈ W, mapFamily f ρ g *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ :=
  spanning_irreducible (fun i => mapFamily f ρ (a i))
    (full _ size ((gram_det_map f (ρ ∘ a)).mpr good)).2 W fun i => inv (a i)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti Spin TraceComparison CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))

local notation "Qbar" => AlgebraicClosure ℚ_[p]

/-- The Tate representation of `H`, over the algebraic closure of `ℚ_p`. -/
abbrev absoluteAction (H : Subgroup Galois) : H →* Matrix Index Index Qbar :=
  mapFamily (algebraMap ℚ_[p] Qbar) (restrictAction A b H)

/-- **`uniformFrames` is absolute irreducibility.** The frame condition holds exactly
when, for every finite-index subgroup, the Tate representation over `\bar ℚ_p` has no
proper nonzero invariant subspace. No nonscalar-commutant alternative remains. -/
theorem frames_iff_absolute :
    uniformFrames A b ↔ ∀ H : Subgroup Galois, H.FiniteIndex →
      ∀ W : Submodule Qbar (Index → Qbar),
        (∀ g : H, ∀ w ∈ W, absoluteAction A b H g *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro frames H fin W inv
    obtain ⟨a, ha⟩ := frames H fin
    exact frame_irreducible _ (restrictAction A b H) a (by simp [Index]) ha W inv
  · intro irr H fin
    rcases absolute_dichotomy (algebraMap ℚ_[p] Qbar) (restrictAction A b H) with
      ⟨a, ha⟩ | ⟨W, bot, top, inv⟩
    · have sel : ∃ a : Fin (Fintype.card Index * Fintype.card Index) → H,
          (gram (restrictAction A b H ∘ a)).det ≠ 0 := ⟨a, ha⟩
      rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at sel
      exact sel
    · rcases irr H fin W inv with h | h
      · exact absurd h bot
      · exact absurd h top

/-- **The positive branch, one shape.** If `r > 0` then some finite-index subgroup fixes a
proper nonzero subspace of `V_p ⊗ \bar ℚ_p`. -/
theorem positive_absolute (h : ¬ uniformFrames A b) :
    ∃ H : Subgroup Galois, H.FiniteIndex ∧ ∃ W : Submodule Qbar (Index → Qbar),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g : H, ∀ w ∈ W, absoluteAction A b H g *ᵥ w ∈ W := by
  rw [frames_iff_absolute] at h
  push Not at h
  obtain ⟨H, fin, W, inv, ne⟩ := h
  exact ⟨H, fin, W, ne.1, ne.2, inv⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
