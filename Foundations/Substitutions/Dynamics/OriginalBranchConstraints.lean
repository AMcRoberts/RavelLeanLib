import Foundations.Substitutions.Dynamics.NativeOriginalLift

/-!
# Original branch constraints, before any complementary-factor projection

All edges remain indexed. The arithmetic unknown is one ORIGINAL count vector
per core vertex. A finite outgoing graph and an injective expanding length map
force uniqueness of a solution of all branch equations. No determinant-one
hypothesis is used. Integral solvability remains a separate, exact image test.
-/

namespace PisotSpec.OriginalBranchConstraints

open scoped BigOperators
open Classical

section FiniteExpansion

variable {V A : Type*} [Fintype V] [AddCommGroup A]

/-- An expanding injective coordinate cannot support a nonzero homogeneous
assignment on a finite graph with an outgoing edge at every vertex. -/
theorem homogeneous_zero (step : A → A) (height : A →+ ℝ)
    (injective : Function.Injective height) (β : ℝ) (expands : 1 < β)
    (scale : ∀ x, height (step x) = β * height x)
    (edge : V → V → Prop) (outgoing : ∀ v, ∃ w, edge v w)
    (D : V → A) (transport : ∀ v w, edge v w → D w = step (D v)) :
    D = 0 := by
  funext v
  obtain ⟨u, _, maximal⟩ := Finset.univ.exists_max_image
    (fun w => |height (D w)|) ⟨v, Finset.mem_univ _⟩
  obtain ⟨w, huw⟩ := outgoing u
  have hmax := maximal w (Finset.mem_univ _)
  rw [transport u w huw, scale, abs_mul,
    abs_of_pos (lt_trans zero_lt_one expands)] at hmax
  have hz : |height (D u)| = 0 := by
    have := abs_nonneg (height (D u))
    nlinarith
  have hv := maximal v (Finset.mem_univ _)
  rw [hz] at hv
  have hv0 : height (D v) = 0 := abs_eq_zero.mp (le_antisymm hv (abs_nonneg _))
  apply injective
  simpa using hv0

end FiniteExpansion

section Indexed

variable {K A V E : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- Each row is the constraint at one original indexed child edge. -/
def branchMap (M : A →ₗ[K] A) (src dst : E → V) :
    (V → A) →ₗ[K] (E → A) where
  toFun D e := D (dst e) - M (D (src e))
  map_add' D F := by ext e; simp; abel
  map_smul' c D := by ext e; simp [smul_sub]

theorem branchMap_injective [Fintype V]
    (M : A →ₗ[K] A) (height : A →+ ℝ)
    (injective : Function.Injective height) (β : ℝ) (expands : 1 < β)
    (scale : ∀ x, height (M x) = β * height x)
    (src dst : E → V) (outgoing : Function.Surjective src) :
    Function.Injective (branchMap M src dst) := by
  intro D F equal
  have transport : ∀ v w, (∃ e, src e = v ∧ dst e = w) →
      (D - F) w = M ((D - F) v) := by
    rintro v w ⟨e, rfl, rfl⟩
    have he := congrFun equal e
    change D (dst e) - M (D (src e)) = F (dst e) - M (F (src e)) at he
    change D (dst e) - F (dst e) = M (D (src e) - F (src e))
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp he
  have out : ∀ v, ∃ w, ∃ e, src e = v ∧ dst e = w := by
    intro v
    obtain ⟨e, he⟩ := outgoing v
    exact ⟨dst e, e, he, rfl⟩
  exact sub_eq_zero.mp (homogeneous_zero M height injective β expands scale
    (fun v w => ∃ e, src e = v ∧ dst e = w) out (D - F) transport)

/-- Solvability of all integral branch equations is zero in the ORIGINAL
cokernel. This condition is present even if the complementary-factor group is zero. -/
theorem solvable_iff_quotient_zero (M : A →ₗ[K] A) (src dst : E → V) (digits : E → A) :
    (∃ D, branchMap M src dst D = digits) ↔
      (LinearMap.range (branchMap M src dst)).mkQ digits = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

end Indexed

/-- Specialization to the ORIGINAL matrix and length map of an irreducible
source. All dimensions, image lengths, and nonunit determinants are allowed. -/
theorem original_branchMap_injective {n : ℕ} {V E : Type*} [Fintype V]
    (σ : Subst n) (hirr : Irreducible (σ.mat.charpoly.map (Int.castRingHom ℚ)))
    (β : ℝ) (hβ : 1 < β) (ℓ : Fin n → ℝ) (lengths : σ.LengthVec β ℓ)
    (src dst : E → V) (outgoing : Function.Surjective src) :
    Function.Injective (branchMap (σ.mat.map (Int.castRingHom ℚ)).mulVecLin src dst) := by
  let height : (Fin n → ℚ) →+ ℝ := {
    toFun := Lam ℓ
    map_zero' := by simp [Lam]
    map_add' := Lam_add ℓ }
  apply branchMap_injective _ height
    (Lam_injective_of_irreducible σ hirr β ℓ lengths) β hβ
    (fun x => Lam_mulVec σ.mat β ℓ lengths.2 x) src dst outgoing

end PisotSpec.OriginalBranchConstraints
