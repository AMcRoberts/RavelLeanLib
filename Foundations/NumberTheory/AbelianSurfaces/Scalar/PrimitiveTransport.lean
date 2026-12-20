/- Ravel Project, various models
Modularity of abelian surfaces over Q, dmt:identify.
The primitive exterior square, including nonsimple bivectors. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FrameSolver
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]

def alternatingPair (S : Matrix n n K) (alt : ∀ x, x ⬝ᵥ S *ᵥ x = 0) :
    AlternatingMap K (n → K) K (Fin 2) where
  toFun v := v 0 ⬝ᵥ S *ᵥ v 1
  map_update_add' v i a b := by
    fin_cases i <;> simp [Function.update,add_dotProduct,mulVec_add,dotProduct_add]
  map_update_smul' v i a b := by
    fin_cases i <;> simp [Function.update,smul_dotProduct,mulVec_smul,dotProduct_smul]
  map_eq_zero_of_eq' v i j eq ne := by
    fin_cases i <;> fin_cases j <;> simp at eq ne
    · rw [eq]; exact alt _
    · rw [eq]; exact alt _

noncomputable def contraction (S : Matrix n n K) (alt : ∀ x, x ⬝ᵥ S *ᵥ x = 0) :
    ⋀[K]^2 (n → K) →ₗ[K] K := exteriorPower.alternatingMapLinearEquiv (alternatingPair S alt)

noncomputable def exteriorFrame (P : (Matrix n n K)ˣ) :
    ⋀[K]^2 (n → K) ≃ₗ[K] ⋀[K]^2 (n → K) where
  toLinearMap := exteriorPower.map 2 (frameMap P).toLinearMap
  invFun := exteriorPower.map 2 (frameMap P).symm.toLinearMap
  left_inv x := by
    change exteriorPower.map 2 _ (exteriorPower.map 2 _ x) = x
    rw [← LinearMap.comp_apply,← exteriorPower.map_comp,show (frameMap P).symm.toLinearMap.comp (frameMap P).toLinearMap = LinearMap.id by ext v i; simp,
      exteriorPower.map_id]; rfl
  right_inv x := by
    change exteriorPower.map 2 _ (exteriorPower.map 2 _ x) = x
    rw [← LinearMap.comp_apply,← exteriorPower.map_comp,show (frameMap P).toLinearMap.comp (frameMap P).symm.toLinearMap = LinearMap.id by ext v i; simp,
      exteriorPower.map_id]; rfl

theorem contraction_frame (P : (Matrix n n K)ˣ) (S T : Matrix n n K) {c : K}
    (form : P.valᵀ*T*P.val = c • S)
    (sa : ∀ x, x ⬝ᵥ S *ᵥ x = 0) (ta : ∀ x, x ⬝ᵥ T *ᵥ x = 0) :
    (contraction T ta).comp (exteriorFrame P).toLinearMap = c • contraction S sa := by
  apply exteriorPower.linearMap_ext
  ext v
  change contraction T ta (exteriorPower.map 2 (frameMap P).toLinearMap
    (exteriorPower.ιMulti K 2 v)) = c • contraction S sa (exteriorPower.ιMulti K 2 v)
  rw [exteriorPower.map_apply_ιMulti,contraction,contraction,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change (P.val *ᵥ v 0) ⬝ᵥ T *ᵥ P.val *ᵥ v 1 = c • (v 0 ⬝ᵥ S *ᵥ v 1)
  rw [dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,dotProduct_mulVec,
    vecMul_vecMul,form,vecMul_smul,smul_dotProduct,dotProduct_mulVec]

noncomputable def primitiveFrame (P : (Matrix n n K)ˣ) (S T : Matrix n n K) {c : K}
    (nz : c ≠ 0) (form : P.valᵀ*T*P.val = c • S)
    (sa : ∀ x, x ⬝ᵥ S *ᵥ x = 0) (ta : ∀ x, x ⬝ᵥ T *ᵥ x = 0) :
    LinearMap.ker (contraction S sa) ≃ₗ[K] LinearMap.ker (contraction T ta) := by
  apply (exteriorFrame P).ofSubmodules
  have transport (x) : contraction T ta (exteriorFrame P x) = c * contraction S sa x :=
    LinearMap.congr_fun (contraction_frame P S T form sa ta) x
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (transport x).trans (by rw [show contraction S sa x = 0 from hx,mul_zero])
  · intro hy
    obtain ⟨x,rfl⟩ := (exteriorFrame P).surjective y
    refine ⟨x,?_,rfl⟩
    exact (mul_eq_zero.mp ((transport x).symm.trans hy)).resolve_left nz

end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
