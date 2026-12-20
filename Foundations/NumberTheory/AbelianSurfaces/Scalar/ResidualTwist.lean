/- Ravel Project, various models
Force the three generating lifts into the kernel of a putative self-twist
by reading nonzero traces. The extra mixing matrix is essential to
this calculation because the original exchange permutes two blocks. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ResidualPacket
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
namespace Spin
variable (K : Type) [Field K]

def mix : Four K := fromBlocks !![1,1;0,1] 0 0 !![1,0;-1,1]

theorem mix_symplectic : mix K ∈ symplecticGroup (Fin 2) K := by
  rw [SymplecticGroup.mem_iff]
  simp only [mix,Matrix.J,fromBlocks_transpose,fromBlocks_multiply,
    transpose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_one]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,vecMul,dotProduct]

set_option maxHeartbeats 900000 in
theorem mixed_traces :
    (shear K).trace = 4 ∧ (Matrix.J (Fin 2) K * shear K).trace = 1 ∧
    (mix K * (Matrix.J (Fin 2) K * shear K)).trace = 1 ∧
    (exchange K * (mix K * (Matrix.J (Fin 2) K * shear K))).trace = -1 := by
  have block : shear K = fromBlocks 1 (!![1,0;0,0] : Two K) 0 1 := by
    ext i j
    cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
      simp [shear]
  simp [block,exchange,mix,Matrix.J,fromBlocks_multiply,trace,Index,
    Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

/- The conjugate shear contributes two to the trace. In characteristic
two the new word therefore stays live even though the shear alone does not. -/
set_option maxHeartbeats 1300000 in
theorem conjugate_trace :
    (Matrix.J (Fin 2) K * shear K *
      ((mix K * exchange K) * shear K * (mix K * exchange K)⁻¹)).trace = 3 := by
  let B : Four K := fromBlocks !![1,-1;0,1] 0 0 !![1,0;1,1]
  have inv : (mix K * exchange K)⁻¹ = exchange K * B := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (mix K)]
    have e : exchange K * exchange K = 1 := by
      rw [exchange,fromBlocks_multiply]
      ext i j; cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
        simp
    rw [e,Matrix.mul_one,mix]
    unfold B
    rw [fromBlocks_multiply]
    ext i j; cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
      simp
  have block : shear K = fromBlocks 1 (!![1,0;0,0] : Two K) 0 1 := by
    ext i j
    cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
      simp [shear]
  rw [inv]
  simp [block,exchange,mix,B,Matrix.J,fromBlocks_multiply,trace,Index,
    Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

variable {K} {G E : Type} [Group G] [Field E]
theorem kernel_words (R : G →* Four K) (chi : G →* E)
    (live : ∀ g, (R g).trace ≠ 0 → chi g = 1)
    (s j t u : G) (hs : R s = exchange K) (hj : R j = Matrix.J (Fin 2) K)
    (ht : R t = shear K) (hu : R u = mix K) :
    chi s = 1 ∧ chi j = 1 ∧ chi t = 1 := by
  obtain ⟨a,b,c,d⟩ := mixed_traces K
  have ejt := live (j*t) (by rw [map_mul,hj,ht,b]; exact one_ne_zero)
  have et : chi t = 1 := by
    by_cases four : (4 : K) ≠ 0
    · exact live t (by rw [ht,a]; exact four)
    have three : (3 : K) ≠ 0 := by
      intro e
      exact one_ne_zero (α := K) (by linear_combination (not_not.mp four) - e)
    have ri : R (u*s)⁻¹ = (R (u*s))⁻¹ := (Matrix.inv_eq_right_inv (by rw [← map_mul,mul_inv_cancel,map_one])).symm
    have h := live (j*t*((u*s)*t*(u*s)⁻¹)) (by
      rw [map_mul,map_mul,map_mul,map_mul,map_mul,ri,map_mul,hu,hs,hj,ht,conjugate_trace]
      exact three)
    rw [map_mul,ejt,one_mul,map_mul,map_mul,mul_comm (chi (u*s)),mul_assoc,
      ← map_mul, mul_inv_cancel,map_one,mul_one] at h
    exact h
  have eu := live (u*(j*t)) (by rw [map_mul,map_mul,hu,hj,ht,c]; exact one_ne_zero)
  have es := live (s*(u*(j*t))) (by
    rw [map_mul,map_mul,map_mul,hs,hu,hj,ht,d]; exact neg_ne_zero.mpr one_ne_zero)
  rw [map_mul,eu,mul_one] at es
  rw [map_mul,et,mul_one] at ejt
  exact ⟨es,ejt,et⟩
end Spin

namespace Surface
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
    (F : Type) [Field F] [NumberField F] (bad : Finset (Place F))
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

omit [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] in
theorem lift_trace (emb : ℚ_[p] →+* E) (g : baseSubgroup F)
    (nz : (restrictedReduction A b (baseSubgroup F) g).trace ≠ 0) :
    (Spin.extend (baseAction F A b) emb g).trace ≠ 0 := by
  change ((integralDual b (action A) g.val).map (residueMap p)).trace ≠ 0 at nz
  change ((matrixAction b (action A) g.val).map emb).trace ≠ 0
  rw [← scalar_extension,← AddMonoidHom.map_trace,← AddMonoidHom.map_trace]
  rw [← AddMonoidHom.map_trace] at nz
  intro h
  have e := emb.injective (h.trans (map_zero _).symm)
  have f := FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (e.trans (map_zero _).symm)
  exact nz (by rw [f,map_zero])

set_option maxHeartbeats 800000 in
theorem twist_of_four (emb : ℚ_[p] →+* E) (ce : Continuous emb)
    (χ : baseSubgroup F →* E) (cc : Continuous χ) (ne : χ ≠ 1)
    (s j t u : baseSubgroup F)
    (hs : restrictedReduction A b (baseSubgroup F) s = Spin.exchange (ZMod p))
    (hj : restrictedReduction A b (baseSubgroup F) j = Matrix.J (Fin 2) (ZMod p))
    (ht : restrictedReduction A b (baseSubgroup F) t = Spin.shear (ZMod p))
    (hu : restrictedReduction A b (baseSubgroup F) u = Spin.mix (ZMod p)) :
    let ρ := Spin.extend (baseAction F A b) emb
    ∃ v : Away F p bad, (ρ (goodElement F bad v)).charpoly ≠
      (χ (goodElement F bad v) • ρ (goodElement F bad v)).charpoly := by
  classical
  intro ρ
  by_contra! eq
  have c : Continuous ρ := by
    apply continuous_matrix
    intro i j
    exact ce.comp (((continuous_rational A b).matrix_elem i j).comp continuous_subtype_val)
  have live (g : baseSubgroup F) (h : (restrictedReduction A b (baseSubgroup F) g).trace ≠ 0) :
      χ g = 1 := by
    apply mul_right_cancel₀ (lift_trace A b F emb g h)
    rw [one_mul]
    exact (matching_twist_trace F bad ρ χ c cc eq g).symm
  obtain ⟨x,y,z⟩ := Spin.kernel_words _ χ live s j t u hs hj ht hu
  let H := χ.toHomUnits.ker
  have mem (g) (e : χ g = 1) : g ∈ H := Units.ext e
  let R := ((integralDual b (action A)).comp (baseSubgroup F).subtype).comp H.subtype
  obtain ⟨a,h⟩ := Spin.three_gram (reduceFour R) ⟨s,mem s x⟩ ⟨j,mem j y⟩ ⟨t,mem t z⟩ hs hj ht
  have full : (gram (fun i => baseAction F A b (a i))).det ≠ 0 := by
    have e := lift_gram R a h
    simp only [R,MonoidHom.comp_apply,scalar_extension] at e
    exact e
  exact ne (kernel_test F bad ρ χ c cc eq
    (fun h hh => congrArg Units.val (show χ.toHomUnits h = 1 from hh))
    (Spin.tests_of_gram ρ H a (Spin.gram_preserved _ H emb a full)))
end Surface
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
