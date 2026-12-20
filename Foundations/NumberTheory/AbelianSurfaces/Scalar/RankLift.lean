/- Ravel Project, various models
Reference: dac:main, rank calculation on a possibly nonreduced
coefficient image. The argument applies to every finite rank. -/
import Mathlib

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix Polynomial Finset
noncomputable section

variable {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]

theorem scalar_col (a : R) (v : ι → R) :
    (algebraMap R (Matrix ι ι R) a) *ᵥ v = a • v := by
  rw [Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]

/-- Reduce a polynomially transformed vector before computing it in the
residue eigenbasis. -/
theorem eval_col (φ : R →+* K) (M : Matrix ι ι R) (r : R) (v : ι → R)
    (eig : M.map φ *ᵥ (φ ∘ v) = φ r • (φ ∘ v)) (P : R[X]) :
    φ ∘ (aeval M P *ᵥ v) = φ (P.eval r) • (φ ∘ v) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,scalar_col,eval_C]
    funext i
    simp
  | add p q hp hq =>
    rw [map_add,add_mulVec,eval_add,map_add,add_smul,← hp,← hq]
    funext i
    simp
  | monomial n a ih =>
    rw [show C a * X^(n+1) = X * (C a * X^n) by ring,
      map_mul,aeval_X,← mulVec_mulVec,eval_mul,eval_X,map_mul φ, mul_comm (φ r),mul_smul]
    have lift (u : ι → R) : φ ∘ (M *ᵥ u) = M.map φ *ᵥ (φ ∘ u) :=
      funext (φ.map_mulVec M u)
    rw [lift,ih,mulVec_smul,eig]

/-- A polynomial identity on the entire infinitesimal matrix and a
simple residue spectrum force the characteristic polynomial on the
entire ring. The entries of the lifted eigenbasis are constructed
without dividing by any eigenvalue difference. -/
theorem rank_lift (φ : R →+* K) (unit : ∀ a : R, φ a ≠ 0 → IsUnit a)
    (M : Matrix ι ι R) (r : ι → R)
    (sep : Function.Injective (φ ∘ r))
    (ann : aeval M (∏ i, (X - C (r i))) = 0)
    (V : Matrix ι ι R) (basis : (V.map φ).det ≠ 0)
    (eig : ∀ j, M.map φ *ᵥ (fun i => φ (V i j)) = φ (r j) • fun i => φ (V i j)) :
    M.charpoly = ∏ i, (X - C (r i)) := by
  let P := fun j => ∏ i ∈ univ.erase j, (X - C (r i))
  let v := fun j i => V i j
  let W : Matrix ι ι R := Matrix.of fun i j => (aeval M (P j) *ᵥ v j) i
  let d := fun j => φ ((P j).eval (r j))
  have nonzero (j : ι) : d j ≠ 0 := by
    simp only [d,P,eval_prod,eval_sub,eval_X,eval_C,map_prod,map_sub]
    refine prod_ne_zero_iff.mpr fun i m => sub_ne_zero.mpr ?_
    exact fun h => (mem_erase.mp m).1 (sep h.symm)
  have red : W.map φ = V.map φ * diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact (congrFun (eval_col φ M (r j) (v j) (eig j) (P j)) i).trans (mul_comm _ _)
  have inv : IsUnit W := by
    apply (isUnit_iff_isUnit_det W).mpr
    apply unit
    rw [RingHom.map_det]
    change (W.map φ).det ≠ 0
    rw [red,det_mul,det_diagonal]
    exact mul_ne_zero basis (prod_ne_zero_iff.mpr fun j _ => nonzero j)
  have rel : M * W = W * diagonal r := by
    ext i j
    have h : aeval M ((X-C (r j))*P j) = 0 := by
      unfold P
      rw [Finset.mul_prod_erase univ (fun i => X-C (r i)) (mem_univ j),ann]
    rw [map_mul,map_sub,aeval_X,aeval_C] at h
    have h' := congrArg (fun A : Matrix ι ι R => A *ᵥ v j) h
    simp only [← mulVec_mulVec,sub_mulVec,scalar_col,zero_mulVec,sub_eq_zero] at h'
    rw [Matrix.mul_diagonal]
    exact (congrFun h' i).trans (mul_comm _ _)
  obtain ⟨U,eq⟩ := inv
  rw [← eq] at rel
  have conj : M = U.val * diagonal r * U.val⁻¹ := by
    rw [← rel,Matrix.mul_assoc]
    simp
  rw [conj,charpoly_units_conj,charpoly_diagonal]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
