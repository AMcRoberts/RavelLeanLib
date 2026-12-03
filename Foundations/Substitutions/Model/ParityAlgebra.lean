import Mathlib

/-! The algebraic part of sheet parity. The packet must separately provide
an actual free sheet-swap and indexed-edge compatibility. -/
namespace Foundations.Substitutions.Model

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def pairedAction (R S : Module.End K V) : Module.End K (V × V) where
  toFun x := (R x.1+S x.2,S x.1+R x.2)
  map_add' x y := by ext <;> simp [map_add] <;> abel
  map_smul' c x := by ext <;> simp [map_smul,smul_add]

def parityDiagonal (R S : Module.End K V) : Module.End K (V × V) where
  toFun x := (R x.1+S x.1,R x.2-S x.2)
  map_add' x y := by ext <;> simp [map_add] <;> abel
  map_smul' c x := by ext <;> simp [map_smul,smul_add,smul_sub]

def parityEquiv : (V × V) ≃ₗ[K] (V × V) where
  toFun x := (x.1+x.2,x.1-x.2)
  invFun x := ((1/2:K) • (x.1+x.2),(1/2:K) • (x.1-x.2))
  left_inv x := by
    ext <;> simp only [Prod.fst,Prod.snd] <;> module
  right_inv x := by
    ext <;> simp only [Prod.fst,Prod.snd] <;> module
  map_add' x y := by ext <;> simp <;> abel
  map_smul' c x := by ext <;> simp [smul_add,smul_sub]

/-- The complete two-sheet action decomposes into its even R+S and odd
R-S actions. This does not manufacture a swap for an unsymmetric packet. -/
theorem parity_block_intertwines (R S : Module.End K V) (x : V × V) :
    (parityEquiv (K := K)) (pairedAction R S x)=parityDiagonal R S ((parityEquiv (K := K)) x) := by
  apply Prod.ext <;> simp [parityEquiv,pairedAction,parityDiagonal,map_add,map_sub] <;> abel

theorem parity_block_conjugacy (R S : Module.End K V) (x : V × V) :
    (parityEquiv (K := K)).symm (parityDiagonal R S ((parityEquiv (K := K)) x))=pairedAction R S x := by
  rw [← parity_block_intertwines,LinearEquiv.symm_apply_apply]

/-- Exact boundary determinant factorization; no numerical spectral
approximation or unverified extra polynomial factor is involved. -/
theorem parity_boundary_determinant [FiniteDimensional K V] (R S : Module.End K V) :
    ((1 : Module.End K (V × V))-pairedAction R S).det =
      ((1 : Module.End K V)-(R+S)).det * ((1 : Module.End K V)-(R-S)).det := by
  let E : (V × V) ≃ₗ[K] (V × V) := parityEquiv
  let B : Module.End K (V × V) := 1-pairedAction R S
  have decomposition : E.toLinearMap.comp (B.comp E.symm.toLinearMap)=
      (((1 : Module.End K V)-(R+S)).prodMap ((1 : Module.End K V)-(R-S))) := by
    apply LinearMap.ext
    intro x
    change E (E.symm x-pairedAction R S (E.symm x))=_
    rw [map_sub,parity_block_intertwines,LinearEquiv.apply_symm_apply]
    rfl
  have determinant := LinearMap.det_conj B E
  rw [decomposition,LinearMap.det_prodMap] at determinant
  exact determinant.symm

end Foundations.Substitutions.Model
