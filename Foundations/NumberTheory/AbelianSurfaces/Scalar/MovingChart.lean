/- Ravel Project, various models
Construct the symmetric graph chart at every actual real adelic frame. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MotionCharacter
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField InfinitePlace.Completion
noncomputable section

open scoped ComplexOrder in
theorem bottom_unit (X Y : Plane) (q : ℂ) (hq : q ≠ 0)
    (h : Yᴴ * X - Xᴴ * Y = q • (1:Plane)) : IsUnit Y.det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  obtain ⟨z,ne,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have e := congrArg (fun M : Plane => star z ⬝ᵥ M *ᵥ z) h
  rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,zero,mulVec_zero,sub_zero,
    dotProduct_mulVec,← star_mulVec,zero,star_zero,zero_dotProduct,smul_mulVec,one_mulVec,
    dotProduct_smul,smul_eq_mul] at e
  exact ne (dotProduct_star_self_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hq))

theorem symmetric_chart (X Y : Plane) (hy : IsUnit Y.det) (eq : Yᵀ * X = Xᵀ * Y) :
    ∃ Z B : Plane, Y * B = 1 ∧ Zᵀ = Z ∧ X = Z * Y := by
  have h := Matrix.mul_nonsing_inv Y hy
  refine ⟨X * Y⁻¹,Y⁻¹,h,?_,by rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul Y hy,mul_one]⟩
  have he := congrArg (fun M : Plane => Y⁻¹ᵀ * M * Y⁻¹) eq
  rw [← Matrix.mul_assoc,← transpose_mul,h,transpose_one,one_mul,
    Matrix.mul_assoc _ (Xᵀ * Y),Matrix.mul_assoc, h,mul_one] at he
  rw [transpose_mul,he.symm]

theorem base_pair :
    basisFrameᴴ * Matrix.J (Fin 2) ℂ * basisFrame =
      (2*Complex.I) • (1 : Plane) := by
  rw [Matrix.mul_assoc,complex_structure,Matrix.mul_smul]
  rw [basisFrame,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
  simp [smul_smul,Complex.I_mul_I,
    ← add_smul,two_mul]

theorem base_isotropic : basisFrameᵀ * Matrix.J (Fin 2) ℂ * basisFrame = 0 := by
  rw [Matrix.mul_assoc,complex_structure,Matrix.mul_smul,basisFrame,transpose_fromRows,
    fromCols_mul_fromRows]
  simp [smul_smul,Complex.I_mul_I]

variable {F : Type} [Field F] {v : InfinitePlace F}

theorem real_transpose (hv : v.IsReal) (a : Arch F) :
    (atPlace (infiniteRead v) a)ᴴ = (atPlace (infiniteRead v) a)ᵀ := by
  ext i j
  let y := (standard _ a).val j i v
  change star (extensionEmbedding v y) = extensionEmbedding v y
  rw [← extensionEmbeddingOfIsReal_apply hv]
  exact Complex.conj_ofReal _

theorem moving_chart (hv : v.IsReal) (a : Arch F) :
    ∃ Z Y B : Plane, Y*B = 1 ∧ Zᵀ = Z ∧ movingFrame a v = fromRows (Z*Y) Y := by
  let g := atPlace (infiniteRead v) a
  let q := infiniteRead v (multiplier _ a).val
  let X := (movingFrame a v).submatrix Sum.inl id
  let Y := bottom (movingFrame a v)
  have nz : q ≠ 0 := ((multiplier _ a).isUnit.map (infiniteRead v)).ne_zero
  have law : gᵀ * Matrix.J (Fin 2) ℂ * g = q • Matrix.J (Fin 2) ℂ :=
    (baseChange (infiniteRead v) a).property
  have split : movingFrame a v = fromRows X Y := by ext i j; cases i <;> rfl
  have pos : (movingFrame a v)ᴴ * Matrix.J (Fin 2) ℂ * movingFrame a v =
      (q*(2*Complex.I)) • (1:Plane) := by
    change (g * basisFrame)ᴴ * _ * (g * basisFrame) = _
    have gt : gᴴ = gᵀ := real_transpose hv a
    simp only [conjTranspose_mul,gt,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc basisFrameᴴ gᵀ,Matrix.mul_assoc basisFrameᴴ _ g,law,
      Matrix.mul_smul,Matrix.smul_mul,base_pair,smul_smul]
  have sym : (movingFrame a v)ᵀ * Matrix.J (Fin 2) ℂ * movingFrame a v = 0 := by
    change (g * basisFrame)ᵀ * _ * (g * basisFrame) = _
    simp only [transpose_mul,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc basisFrameᵀ gᵀ,Matrix.mul_assoc basisFrameᵀ _ g,law,
      Matrix.mul_smul,Matrix.smul_mul,base_isotropic,smul_zero]
  rw [split,Matrix.mul_assoc,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.J,fromBlocks_mul_fromRows,fromCols_mul_fromRows] at pos
  rw [split,Matrix.mul_assoc,transpose_fromRows,Matrix.J,fromBlocks_mul_fromRows,
    fromCols_mul_fromRows] at sym
  simp only [zero_mul,one_mul,neg_mul,add_zero,zero_add,Matrix.mul_neg] at pos sym
  rw [add_comm,← sub_eq_add_neg] at pos sym
  obtain ⟨Z,B,h,z,e⟩ := symmetric_chart X Y
    (bottom_unit X Y _ (mul_ne_zero nz (mul_ne_zero (by norm_num) Complex.I_ne_zero)) pos)
    (sub_eq_zero.mp sym)
  exact ⟨Z,Y,B,h,z,split.trans (by rw [e])⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
