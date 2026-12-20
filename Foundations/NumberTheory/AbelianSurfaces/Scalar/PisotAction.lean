/- Ravel Project, various models
Transfer of the Pisot irreducibility argument to a matrix algebra over
an arbitrary characteristic-zero coefficient field. The cyclic argument
is carried out over Q on both sides of a rank-one operator. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitIsogenyScheme
import Foundations.Substitutions.Dynamics.PisotIrreducible
import Foundations.Substitutions.ComponentActions.IrreducibleOperator
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix Foundations.Substitutions.ComponentActions
noncomputable section
namespace PisotAction
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
  (M : Matrix I I K) (S : Subalgebra K (Matrix I I K))

theorem cyclic (irr : Irreducible M.charpoly) (V : Submodule K (I → K))
    (stable : ∀ v ∈ V, M *ᵥ v ∈ V) {x} (mem : x ∈ V) (ne : x ≠ 0) : V = ⊤ := by
  have e : Irreducible (Matrix.toLin' M).charpoly := by rwa [Matrix.charpoly_toLin']
  rcases invariant_subspace_trivial_of_irreducible_charpoly _ e V stable with h|h
  · exact False.elim (ne (by rwa [h,Submodule.mem_bot] at mem))
  exact h

theorem spread (irr : Irreducible M.charpoly) (hm : M ∈ S)
    {x y : I → K} (nx : x ≠ 0) (ny : y ≠ 0) (one : vecMulVec x y ∈ S) :
    ∀ u v : I → K, vecMulVec u v ∈ S := by
  let L : Submodule K (I → K) := {
    carrier := {z | vecMulVec z y ∈ S}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      change vecMulVec (a+b) y ∈ S
      rw [add_vecMulVec]; exact S.add_mem ha hb
    smul_mem' := fun c a ha => by
      change vecMulVec (c • a) y ∈ S
      rw [smul_vecMulVec]; exact S.toSubmodule.smul_mem _ ha }
  have left : L = ⊤ := cyclic M irr L (by
    intro a ha
    change vecMulVec (M *ᵥ a) y ∈ S
    rw [← mul_vecMulVec]; exact S.mul_mem hm ha) one nx
  intro u v
  let R : Submodule K (I → K) := {
    carrier := {z | vecMulVec u z ∈ S}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      change vecMulVec u (a+b) ∈ S
      rw [vecMulVec_add]; exact S.add_mem ha hb
    smul_mem' := fun c a ha => by
      change vecMulVec u (c • a) ∈ S
      rw [vecMulVec_smul]; exact S.toSubmodule.smul_mem _ ha }
  have h : y ∈ R := show u ∈ L by rw [left]; trivial
  have right : R = ⊤ := cyclic Mᵀ (by rwa [charpoly_transpose]) R (by
    intro a ha
    change vecMulVec u (Mᵀ *ᵥ a) ∈ S
    rw [mulVec_transpose,← vecMulVec_mul]; exact S.mul_mem ha hm) h ny
  change v ∈ R
  rw [right]; trivial

variable [CharZero K]
def extendQ : Matrix I I ℚ →ₐ[ℚ] Matrix I I K where
  __ := (algebraMap ℚ K).mapMatrix
  commutes' q := by
    ext i j
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one,h]

theorem pisot_generates (T : Matrix I I ℤ) (β : ℝ)
    (pisot : PisotSpec.IsPisotPoly T.charpoly β) (det : T.det ≠ 0)
    (embedded : T.map (Int.castRingHom K) ∈ S)
    {x y : I → ℚ} (nx : x ≠ 0) (ny : y ≠ 0)
    (rankOne : (vecMulVec x y).map (algebraMap ℚ K) ∈ S) : S = ⊤ := by
  have c : T.charpoly.coeff 0 ≠ 0 := by
    intro h; apply det; rw [Matrix.det_eq_sign_charpoly_coeff,h,mul_zero]
  let N := T.map (Int.castRingHom ℚ)
  have irr : Irreducible N.charpoly := by
    unfold N; rw [Matrix.charpoly_map]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      pisot.1.isPrimitive).mp (PisotSpec.irreducible_of_pisot pisot c)
  let P := (S.restrictScalars ℚ).comap (extendQ (I := I) (K := K))
  have hm : N ∈ P := by
    change (T.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) ∈ S
    have e : (T.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) = T.map (Int.castRingHom K) := by
      ext i j; simp
    rw [e]; exact embedded
  have all := spread N P irr hm nx ny rankOne
  have units (i j : I) : Matrix.single i j (1 : K) ∈ S := by
    have a : Matrix.single i j (1 : ℚ) ∈ P := by
      rw [single_eq_single_vecMulVec_single]; exact all _ _
    change (Matrix.single i j (1 : ℚ)).map (algebraMap ℚ K) ∈ S at a
    simpa using a
  apply top_unique
  intro Z _
  change Z ∈ S.toSubmodule
  rw [Matrix.matrix_eq_sum_single Z]
  apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro j _
  simpa [Matrix.smul_single] using S.toSubmodule.smul_mem (Z i j) (units i j)
end PisotAction
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
