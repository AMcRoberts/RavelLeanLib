import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelTheta

/-! Weight two on products of integral theta transformations.
A frame records both the transformed period and its automorphy factor. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open Matrix Complex
noncomputable section

abbrev IntegralPlane := Matrix (Fin 2) (Fin 2) ℤ

def thetaActions : Submonoid (Four ℂ) where
  carrier := {M | ∀ Z ∈ SiegelHalf, ∃ Y ∈ SiegelHalf, ∃ D : Plane, IsUnit D.det ∧
    M * fromRows Z (1 : Plane) = fromRows Y (1 : Plane) * D ∧ siegelTheta4 Y = D.det^2 * siegelTheta4 Z}
  one_mem' := by
    intro Z hZ
    exact ⟨Z,hZ,1,by simp,by simp,by simp⟩
  mul_mem' := by
    intro M N hM hN Z hZ
    obtain ⟨Y,hY,D,uD,eD,tD⟩ := hN Z hZ
    obtain ⟨X,hX,E,uE,eE,tE⟩ := hM Y hY
    refine ⟨X,hX,E*D,by rw [det_mul]; exact uE.mul uD,?_,?_⟩
    · rw [Matrix.mul_assoc,eD,← Matrix.mul_assoc M,eE,Matrix.mul_assoc]
    · rw [tE,tD,det_mul,mul_pow,mul_assoc]

theorem thetaAction_formula {M : Four ℂ} (h : M ∈ thetaActions) {Z : Plane}
    (hz : Z ∈ SiegelHalf) :
    IsUnit (blockC M * Z + blockD M).det ∧ siegelAct M Z ∈ SiegelHalf ∧
    siegelTheta4 (siegelAct M Z) = (blockC M * Z + blockD M).det^2 * siegelTheta4 Z := by
  obtain ⟨Y,hY,D,uD,eD,tD⟩ := h Z hz
  have lower := congrArg bottom eD
  have upper := congrArg top eD
  rw [bottom_four_mul,bottom_mul_plane] at lower
  rw [top_four_mul,top_mul_plane] at upper
  change blockC M * Z + blockD M * 1 = 1 * D at lower
  change blockA M * Z + blockB M * 1 = Y * D at upper
  rw [Matrix.mul_one,Matrix.one_mul] at lower
  rw [Matrix.mul_one] at upper
  rw [siegelAct,lower,upper,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ uD,Matrix.mul_one]
  exact ⟨uD,hY,tD⟩

theorem periods_of_mem {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    ∃ a b c, Z = periods a b c := by
  have sym : Z 1 0 = Z 0 1 := congrFun (congrFun hZ.1 0) 1
  refine ⟨Z 0 0,Z 0 1,Z 1 1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [periods,sym]

theorem theta_inversion : (fromBlocks 0 (-1) 1 0 : Four ℂ) ∈ thetaActions := by
  intro Z hz
  have inv : -Z⁻¹ ∈ SiegelHalf ∧ IsUnit Z.det := by
    obtain ⟨a,b,c,rfl⟩ := periods_of_mem hz
    have hp := pivot_mem hz
    refine ⟨(pivot_twice hz) ▸ pivot_mem hp,?_⟩
    have det : (periods a b c).det = (c-b^2/a)*a := by
      rw [sub_mul,div_mul_cancel₀ _ (first_ne hz)]
      simp [periods,det_fin_two]
      ring
    rw [det]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (first_ne hp) (first_ne hz))
  refine ⟨-Z⁻¹,inv.1,Z,inv.2,?_,siegelTheta4_inv hz⟩
  rw [fromBlocks_mul_fromRows,fromRows_mul]
  simp [Matrix.nonsing_inv_mul Z inv.2]

def translationBlock (B : IntegralPlane) : Four ℂ :=
  fromBlocks 1 (B.map (Int.castRingHom ℂ)) 0 1

theorem theta_translation (B : IntegralPlane) (sym : Bᵀ = B)
    (even : ∀ i, Even (B i i)) : translationBlock B ∈ thetaActions := by
  intro Z hz
  let T := B.map (Int.castRingHom ℂ)
  have t : Tᵀ = T := by
    change Bᵀ.map (Int.castRingHom ℂ) = _
    rw [sym]
  refine ⟨Z+T,⟨by rw [transpose_add,hz.1,t],?_⟩,1,by simp,?_,?_⟩
  · intro w hw
    simpa only [Matrix.add_apply,Complex.add_im,T,Matrix.map_apply,eq_intCast,
      Complex.intCast_im,add_zero] using hz.2 w hw
  · simp [translationBlock,T,fromBlocks_mul_fromRows]
  · rw [det_one,one_pow,one_mul,siegelTheta4,siegelTheta4,siegelTheta_add_evenSymm Z B sym even]

def leviBlock (U : IntegralPlaneˣ) : Four ℂ :=
  fromBlocks (U.val.map (Int.castRingHom ℂ)) 0 0 ((U⁻¹).val.map (Int.castRingHom ℂ))ᵀ

theorem levi_mem (U : IntegralPlaneˣ) (Z : Plane) (hz : Z ∈ SiegelHalf) :
    U.val.map (Int.castRingHom ℂ) * Z * (U.val.map (Int.castRingHom ℂ))ᵀ ∈ SiegelHalf := by
  refine ⟨by rw [transpose_mul,transpose_mul,transpose_transpose,hz.1,Matrix.mul_assoc],?_⟩
  intro w hw
  let R := U.val.map (Int.castRingHom ℝ)
  let v := Rᵀ *ᵥ w
  have ne : v ≠ 0 := by
    intro zero
    have back := congrArg (fun x => ((U⁻¹).val.map (Int.castRingHom ℝ))ᵀ *ᵥ x) zero
    dsimp only [v,R] at back
    rw [Matrix.mulVec_mulVec,← transpose_mul,← Matrix.map_mul,Units.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _),transpose_one,Matrix.one_mulVec,
        Matrix.mulVec_zero] at back
    exact hw back
  refine (hz.2 v ne).trans_eq ?_
  simp only [v,R,Fin.sum_univ_two,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    Matrix.transpose_apply,Matrix.map_apply,eq_intCast,Complex.add_im,Complex.add_re,
    Complex.mul_im,Complex.mul_re,Complex.intCast_re,Complex.intCast_im]
  ring

theorem theta_levi (U : IntegralPlaneˣ) : leviBlock U ∈ thetaActions := by
  intro Z hz
  let R := U.val.map (Int.castRingHom ℂ)
  let D := ((U⁻¹).val.map (Int.castRingHom ℂ))ᵀ
  have unit : Rᵀ * D = 1 := by
    unfold D R
    rw [← transpose_mul,← Matrix.map_mul,Units.inv_mul,Matrix.map_one _ (map_zero _) (map_one _),
      transpose_one]
  have d : D.det^2 = 1 := by
    rw [show D.det = (Int.castRingHom ℂ) (U⁻¹).val.det from
      (det_transpose _).trans ((Int.castRingHom ℂ).map_det _).symm]
    rcases Int.isUnit_eq_one_or (Matrix.isUnits_det_units (U⁻¹)) with e | e <;> rw [e] <;> simp
  refine ⟨R*Z*Rᵀ,levi_mem U Z hz,D,Matrix.isUnit_det_of_left_inverse unit,?_,?_⟩
  · change fromBlocks R 0 0 D * fromRows Z (1 : Plane) = _
    rw [fromBlocks_mul_fromRows,fromRows_mul,Matrix.mul_assoc (R*Z),unit]
    simp
  · rw [d,one_mul,siegelTheta4,siegelTheta4,siegelTheta_levi]

#print axioms thetaAction_formula
#print axioms theta_inversion
#print axioms theta_translation
#print axioms theta_levi

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
