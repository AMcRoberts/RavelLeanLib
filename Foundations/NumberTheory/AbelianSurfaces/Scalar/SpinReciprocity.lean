/- Ravel Project, various models
The full four-dimensional Euler polynomial is forced by the multiplier,
the trace, and the middle coefficient. No eigenvalue splitting required. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSpin
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiDomain
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
open Matrix Polynomial Betti
noncomputable section
variable {K : Type} [Field K]

def dilate (q : K) : Four K :=
  fromBlocks (q • (1 : Matrix (Fin 2) (Fin 2) K)) 0 0 1

theorem dilate_form (q : K) :
    (dilate q)ᵀ * Matrix.J (Fin 2) K * dilate q = q • Matrix.J (Fin 2) K := by
  rw [dilate,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp
  ext (i|i) (j|j) <;> simp

theorem dilate_det (q : K) : (dilate q).det = q^2 := by
  rw [dilate,det_fromBlocks_zero₂₁,det_one,mul_one,det_smul,det_one,mul_one,Fintype.card_fin]

theorem multiplier_det (M : Four K) (q : K) (nz : q ≠ 0)
    (law : Mᵀ * Matrix.J (Fin 2) K * M = q • Matrix.J (Fin 2) K) :
    M.det = q^2 := by
  have h : dilate q⁻¹ * M ∈ symplecticGroup (Fin 2) K := by
    rw [SymplecticGroup.mem_iff',transpose_mul]
    calc
      _ = Mᵀ * ((dilate q⁻¹)ᵀ * Matrix.J (Fin 2) K * dilate q⁻¹) * M := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [dilate_form,mul_smul_comm,smul_mul_assoc,law,inv_smul_smul₀ nz]
  have e := SymplecticGroup.det_eq_one h
  rw [det_mul,dilate_det,inv_pow,inv_mul_eq_one₀ (pow_ne_zero 2 nz)] at e
  exact e.symm

theorem multiplier_trace (M : Four K) (q : K) (nz : q ≠ 0)
    (law : Mᵀ * Matrix.J (Fin 2) K * M = q • Matrix.J (Fin 2) K) :
    q * M⁻¹.trace = M.trace := by
  have u : IsUnit M := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [multiplier_det M q nz law]; exact pow_ne_zero _ nz))
  let J := Matrix.J (Fin 2) K
  have f : J * M⁻¹ = q⁻¹ • (Mᵀ * J) := by
    have h : Mᵀ * J = q • (J * M⁻¹) := by
      rw [← smul_mul_assoc,← show Mᵀ * J * M = q • J from law,Matrix.mul_assoc,
        mul_nonsing_inv M ((isUnit_iff_isUnit_det _).mp u),mul_one]
    rw [h,inv_smul_smul₀ nz]
  have hJ : IsUnit J := (isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_J _ _)
  have e : M⁻¹ = q⁻¹ • (J⁻¹ * Mᵀ * J) := by
    calc
      _ = J⁻¹ * (J * M⁻¹) := by rw [← Matrix.mul_assoc,nonsing_inv_mul J ((isUnit_iff_isUnit_det _).mp hJ),one_mul]
      _ = _ := by rw [f,mul_smul_comm,Matrix.mul_assoc]
  rw [e,trace_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ nz,one_mul,trace_mul_cycle,
    mul_nonsing_inv J ((isUnit_iff_isUnit_det _).mp hJ),one_mul,trace_transpose]

theorem reciprocal_coeff (M : Four K) (q : K) (nz : q ≠ 0)
    (law : Mᵀ * Matrix.J (Fin 2) K * M = q • Matrix.J (Fin 2) K) :
    M.charpoly.coeff 1 = -(q*M.trace) := by
  have det := multiplier_det M q nz law
  have u : IsUnit M := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [det]; exact pow_ne_zero _ nz))
  have e := multiplier_trace M q nz law
  have card : Fintype.card Index = 4 := by simp [Index]
  rw [trace_eq_neg_charpoly_coeff M⁻¹,charpoly_inv M u,card,det,
    Ring.inverse_eq_inv,show (-1 : K[X])^4 = 1 by norm_num,one_mul,coeff_C_mul,
    ← reverse_charpoly,coeff_reverse,charpoly_natDegree_eq_dim,card] at e
  change q * -((q^2)⁻¹ * M.charpoly.coeff 1) = M.trace at e
  rw [← e]
  field_simp

theorem spin_polynomial (M : Four K) (q : K) (nz : q ≠ 0)
    (law : Mᵀ * Matrix.J (Fin 2) K * M = q • Matrix.J (Fin 2) K) (x : K) :
    M.charpoly.eval x =
      x^4 - M.trace*x^3 + M.charpoly.coeff 2*x^2 - q*M.trace*x + q^2 := by
  have card : Fintype.card Index = 4 := by simp [Index]
  have deg : M.charpoly.natDegree = 4 := by rw [charpoly_natDegree_eq_dim,card]
  have c4 := M.charpoly_monic.coeff_natDegree
  rw [deg] at c4
  have c3 := M.trace_eq_neg_charpoly_coeff
  rw [card] at c3
  have c0 := M.det_eq_sign_charpoly_coeff
  rw [card,multiplier_det M q nz law] at c0
  norm_num at c0 c3
  rw [Polynomial.eval_eq_sum_range,deg]
  norm_num [Finset.sum_range_succ,c4,reciprocal_coeff M q nz law]
  rw [← c0]
  linear_combination x^3 * c3

/-- Recover the three local tests from a similitude. -/
def tested (M : Four K) (q : K) := recoverSpin q M.trace (M.charpoly.coeff 2)

theorem spin_identification (M : Four K) (q : K) (nz : q ≠ 0)
    (law : Mᵀ * Matrix.J (Fin 2) K * M = q • Matrix.J (Fin 2) K)
    {E : Type} [Field E] (ι : K →+* E) (x : E) :
    let t := tested M q
    fullSpin (ι q) (ι t.1) (ι t.2.1) (ι t.2.2) x = (M.charpoly.map ι).eval x := by
  have inv : ι q ≠ 0 := fun h => nz (ι.injective (h.trans (map_zero ι).symm))
  rw [← Matrix.charpoly_map]
  have h := congrArg (fun X : Four K => X.map ι) law
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,Matrix.map_J] at h
  have hm : (M.map ι)ᵀ * Matrix.J (Fin 2) E * M.map ι = ι q • Matrix.J (Fin 2) E := by
    rw [h,← Matrix.map_J (Fin 2) ι]
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  rw [spin_polynomial _ _ inv hm,Matrix.charpoly_map,coeff_map,← AddMonoidHom.map_trace]
  simp only [tested,recoverSpin,fullSpin,map_inv₀,map_div₀,map_pow,map_sub,map_add,map_mul]
  field_simp
  ring
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
