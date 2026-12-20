/- Ravel Project, various models
Modularity of abelian surfaces over Q, dmt:identify.
Transport of the actual middle subquotient. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.LocalComparison
import Foundations.NumberTheory.AbelianSurfaces.Scalar.JointTests
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]

def frameMap (P : (Matrix n n K)ˣ) : (n → K) ≃ₗ[K] (n → K) where
  toFun x := P.val *ᵥ x
  invFun x := (↑P⁻¹ : Matrix n n K) *ᵥ x
  map_add' := mulVec_add _
  map_smul' := fun c x => mulVec_smul _ _ _
  left_inv x := by simp [mulVec_mulVec]
  right_inv x := by simp [mulVec_mulVec]

def perpSpace (S : Matrix n n K) (L : Submodule K (n → K)) : Submodule K (n → K) where
  carrier := {w | ∀ v ∈ L, v ⬝ᵥ S *ᵥ w = 0}
  zero_mem' := by intro v _; simp
  add_mem' := by
    intro x y hx hy v hv
    rw [mulVec_add,dotProduct_add,hx v hv,hy v hv,zero_add]
  smul_mem' := by
    intro c x hx v hv
    rw [mulVec_smul,dotProduct_smul,hx v hv,smul_zero]

abbrev moved (P : (Matrix n n K)ˣ) (L : Submodule K (n → K)) :=
  L.map (frameMap P).toLinearMap

theorem move_perp (P : (Matrix n n K)ˣ) (S T : Matrix n n K) {c : K}
    (nz : c ≠ 0) (form : P.valᵀ*T*P.val = c • S) (L : Submodule K (n → K)) :
    moved P (perpSpace S L) = perpSpace T (moved P L) := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (orthogonal_iff P.val S T nz form y x).mpr (hx y hy)
  · intro hw
    obtain ⟨x,rfl⟩ := (frameMap P).surjective w
    refine ⟨x,?_,rfl⟩
    intro y hy
    exact (orthogonal_iff P.val S T nz form y x).mp (hw _ ⟨y,hy,rfl⟩)

theorem move_isotropic (P : (Matrix n n K)ˣ) (S T : Matrix n n K) {c : K}
    (nz : c ≠ 0) (form : P.valᵀ*T*P.val = c • S) (L : Submodule K (n → K))
    (iso : L ≤ perpSpace S L) : moved P L ≤ perpSpace T (moved P L) := by
  rw [← move_perp P S T nz form L]
  exact Submodule.map_mono iso

abbrev middle (S : Matrix n n K) (L : Submodule K (n → K)) :=
  ↥(perpSpace S L) ⧸ L.comap (perpSpace S L).subtype

/-- The formula also works for a non-isotropic subspace. In that case
the denominator is the intersection of L with its perpendicular. -/
def middleMap (P : (Matrix n n K)ˣ) (S T : Matrix n n K) {c : K}
    (nz : c ≠ 0) (form : P.valᵀ*T*P.val = c • S) (L : Submodule K (n → K)) :
    middle S L ≃ₗ[K] middle T (moved P L) := by
  let e := (frameMap P).ofSubmodules _ _ (move_perp P S T nz form L)
  apply Submodule.Quotient.equiv _ _ e
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,rfl⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨z,rfl⟩ := e.surjective y
    have he : frameMap P x = frameMap P z.val := h
    have hz := (frameMap P).injective he
    exact ⟨z,show z.val ∈ L from hz ▸ hx,rfl⟩

theorem middleMap_mk (P : (Matrix n n K)ˣ) (S T : Matrix n n K) {c : K}
    (nz : c ≠ 0) (form : P.valᵀ*T*P.val = c • S) (L : Submodule K (n → K))
    (x : perpSpace S L) :
    middleMap P S T nz form L (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((frameMap P).ofSubmodules _ _ (move_perp P S T nz form L) x) :=
  rfl
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
