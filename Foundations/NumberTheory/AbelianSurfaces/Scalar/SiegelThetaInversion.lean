import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThetaBase
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelPivot

/-! The two-variable Jacobi functional equation applied to the two
integer coordinates of the same genus-two theta series. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open Matrix Complex
open scoped UpperHalfPlane
noncomputable section

variable {a b c : ℂ}

/-- Expose a Jacobi theta function on each fibre of the lattice. -/
theorem theta_fibres (h : periods a b c ∈ SiegelHalf) :
    siegelTheta (periods a b c) =
      ∑' k : ℤ, Complex.exp ((Real.pi : ℂ)*I*k^2*c) * jacobiTheta₂ (k*b) a := by
  let e := (Equiv.prodComm ℤ ℤ).trans (finTwoArrowEquiv ℤ).symm
  let f := siegelThetaTerm (periods a b c)
  have sm : Summable (fun x : ℤ × ℤ => f (e x)) :=
    (siegelTheta_summable h).comp_injective e.injective
  refine (e.tsum_eq f).symm.trans (sm.tsum_prod.trans ?_)
  refine tsum_congr fun k => ?_
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  change siegelThetaTerm (periods a b c) ![m,k] = _
  rw [siegelThetaTerm, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  simp [quadForm,periods,Fin.sum_univ_two]
  ring

theorem periods_swap (h : periods a b c ∈ SiegelHalf) : periods c b a ∈ SiegelHalf := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_⟩
  intro w hw
  have ne : (![w 1, w 0] : Fin 2 → ℝ) ≠ 0 := by
    intro zero
    apply hw
    funext i
    fin_cases i
    · exact congrFun zero 1
    · exact congrFun zero 0
  have pos := h.2 _ ne
  simp [periods, Fin.sum_univ_two] at pos ⊢
  exact pos.trans_eq (by ring)

theorem theta_swap (a b c : ℂ) :
    siegelTheta (periods a b c) = siegelTheta (periods c b a) := by
  let e := Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl ℤ)
  refine (e.tsum_eq (siegelThetaTerm (periods a b c))).symm.trans ?_
  refine tsum_congr fun n => ?_
  rw [siegelThetaTerm,siegelThetaTerm]
  congr 2
  simp [quadForm,periods,Fin.sum_univ_two,e]
  ring

theorem theta_pivot (h : periods a b c ∈ SiegelHalf) :
    siegelTheta (pivot a b c) =
      (-I*a) ^ (1/2 : ℂ) * siegelTheta (periods a b c) := by
  have ha := first_ne h
  have nz : (-I*a) ^ (1/2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) ha))
  rw [pivot,theta_swap,theta_fibres (periods_swap (pivot_mem h)),theta_fibres h,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [jacobiTheta₂_functional_equation (k*b) a, ← mul_div_assoc]
  let r := (-I*a) ^ (1/2 : ℂ)
  let z := jacobiTheta₂ (k*b/a) (-1/a)
  let u := (Real.pi : ℂ)*I*k^2*c
  let v := -(Real.pi : ℂ)*I*(k*b)^2/a
  have split : (Real.pi : ℂ)*I*k^2*(c-b^2/a) = u + v := by
    unfold u v
    ring
  rw [split,Complex.exp_add]
  change Complex.exp u * Complex.exp v * z =
    r * (Complex.exp u * (1 / r * Complex.exp v * z))
  rw [mul_left_comm r, ← mul_assoc r, ← mul_assoc r, mul_one_div, div_self nz, one_mul, mul_assoc]

theorem theta4_pivot (h : periods a b c ∈ SiegelHalf) :
    siegelTheta4 (pivot a b c) = -(a^2) * siegelTheta4 (periods a b c) := by
  unfold siegelTheta4
  rw [theta_pivot h,mul_pow,← Complex.cpow_mul_nat]
  norm_num [mul_pow,Complex.I_sq]

theorem theta4_periods_inv (h : periods a b c ∈ SiegelHalf) :
    siegelTheta4 (-(periods a b c)⁻¹) =
      (periods a b c).det ^ 2 * siegelTheta4 (periods a b c) := by
  rw [← pivot_twice h,theta4_pivot (pivot_mem h)]
  change -((c-b^2/a)^2) * siegelTheta4 (pivot a b c) = _
  rw [theta4_pivot h,← mul_assoc,neg_mul_neg,← mul_pow]
  have de : (c-b^2/a)*a = (periods a b c).det := by
    rw [sub_mul,div_mul_cancel₀ _ (first_ne h)]
    simp [periods,Matrix.det_fin_two]
    ring
  rw [de]

/-- Weight two under inversion, including the off-diagonal period. -/
theorem siegelTheta4_inv {Z : Plane} (hZ : Z ∈ SiegelHalf) :
    siegelTheta4 (-Z⁻¹) = Z.det ^ 2 * siegelTheta4 Z := by
  have sym : Z 1 0 = Z 0 1 := congrFun (congrFun hZ.1 0) 1
  have eq : Z = periods (Z 0 0) (Z 0 1) (Z 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [periods,sym]
  rw [eq]
  exact theta4_periods_inv (eq ▸ hZ)

#print axioms pivot_mem
#print axioms pivot_twice
#print axioms theta_pivot
#print axioms siegelTheta4_inv

/-- The diagonal formula is a specialization of the full transformation. -/
theorem siegelTheta4_diag_inv (τ₁ τ₂ : ℍ) :
    siegelTheta4 (-(Matrix.diagonal ![(τ₁ : ℂ), (τ₂ : ℂ)])⁻¹) =
      (Matrix.diagonal ![(τ₁ : ℂ), (τ₂ : ℂ)]).det ^ 2 *
        siegelTheta4 (Matrix.diagonal ![(τ₁ : ℂ), (τ₂ : ℂ)]) := by
  apply siegelTheta4_inv
  refine ⟨by simp, ?_⟩
  intro w hw
  have pos : 0 < τ₁.im * (w 0)^2 + τ₂.im * (w 1)^2 := by
    by_cases h : w 0 = 0
    · have ne : w 1 ≠ 0 := by
        intro e
        apply hw
        funext i
        fin_cases i
        · exact h
        · exact e
      exact add_pos_of_nonneg_of_pos (mul_nonneg τ₁.im_pos.le (sq_nonneg _))
        (mul_pos τ₂.im_pos (sq_pos_of_ne_zero ne))
    exact add_pos_of_pos_of_nonneg (mul_pos τ₁.im_pos (sq_pos_of_ne_zero h))
      (mul_nonneg τ₂.im_pos.le (sq_nonneg _))
  refine pos.trans_eq ?_
  simp [Fin.sum_univ_two,Matrix.diagonal]
  ring

#print axioms siegelTheta4_diag_inv
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
