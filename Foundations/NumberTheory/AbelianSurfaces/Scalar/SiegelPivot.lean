import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelModularLift

/-! Invert the first variable of a symmetric genus-two period matrix and
exchange the axes. Two such operations give full symplectic inversion. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open Matrix Complex
open scoped ComplexConjugate
noncomputable section

def periods (a b c : ℂ) : Plane := !![a, b; b, c]

def pivot (a b c : ℂ) : Plane := periods (c - b^2/a) (b/a) (-1/a)

variable {a b c : ℂ}

theorem first_im_pos (h : periods a b c ∈ SiegelHalf) : 0 < a.im := by
  have pos := h.2 ![1,0] (fun bad => one_ne_zero (congrFun bad 0))
  simpa [periods, Fin.sum_univ_two] using pos

theorem first_ne (h : periods a b c ∈ SiegelHalf) : a ≠ 0 := by
  intro e
  have p := first_im_pos h
  rw [e,zero_im] at p
  exact (lt_irrefl _) p

/-- The imaginary quadratic form after a pivot is the sum of the
original form on the real and imaginary parts of the transformed vector. -/
theorem pivot_im (ha : a ≠ 0) (b c : ℂ) (x y : ℝ) :
    let z := ((x : ℂ) - b*y)/a
    (c - b^2/a).im*y^2 + 2*(b/a).im*x*y + (-1/a).im*x^2 =
      (a.im*z.re^2 + 2*b.im*z.re*y + c.im*y^2) + a.im*z.im^2 := by
  intro z
  have eq : (x : ℂ) = a*z + b*y := by
    unfold z
    rw [mul_div_cancel₀ _ ha, sub_add_cancel]
  have bar : (x : ℂ) = conj (a*z + b*y) := by rw [← eq, Complex.conj_ofReal]
  have identity : (c - b^2/a)*y^2 + 2*(b/a)*x*y + (-1/a)*x^2 =
      -(x : ℂ)*z + y*(b*z + c*y) := by
    unfold z
    field_simp
    ring
  have both : (c - b^2/a)*y^2 + 2*(b/a)*x*y + (-1/a)*x^2 =
      -conj (a*z + b*y)*z + y*(b*z + c*y) := by
    rw [identity]
    conv => lhs; rw [bar]
  have im := congrArg Complex.im both
  simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re, (show (2:ℂ).re = 2 by norm_num), (show (2:ℂ).im = 0 by norm_num),
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, mul_zero, zero_mul, add_zero, zero_add] at im
  convert im using 1 <;> ring_nf

theorem pivot_mem (h : periods a b c ∈ SiegelHalf) : pivot a b c ∈ SiegelHalf := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, ?_⟩
  intro w hw
  have ha := first_ne h
  have eq : (∑ i : Fin 2, ∑ j : Fin 2, w i * (pivot a b c i j).im * w j) =
      (c - b^2/a).im*(w 0)^2 + 2*(b/a).im*w 1*w 0 + (-1/a).im*(w 1)^2 := by
    simp [Fin.sum_univ_two,pivot,periods]
    ring
  rw [eq]
  by_cases hy : w 0 = 0
  · have hx : w 1 ≠ 0 := by
      intro bad
      apply hw
      funext i
      fin_cases i
      · exact hy
      · exact bad
    have pos : 0 < (-1/a).im := by
      rw [neg_div,one_div,neg_im,inv_im,neg_div,neg_neg]
      exact div_pos (first_im_pos h) (Complex.normSq_pos.mpr ha)
    simpa only [hy, zero_pow two_ne_zero, mul_zero,zero_add] using
      mul_pos pos (sq_pos_of_ne_zero hx)
  let z := ((w 1 : ℂ) - b*w 0)/a
  have pos := h.2 ![z.re, w 0] (fun bad => hy (congrFun bad 1))
  simp [Fin.sum_univ_two,periods] at pos
  rw [pivot_im ha]
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg (first_im_pos h).le (sq_nonneg _))
  change 0 < a.im*z.re^2 + 2*b.im*z.re*w 0 + c.im*(w 0)^2
  convert pos using 1
  ring

theorem pivot_twice (h : periods a b c ∈ SiegelHalf) :
    pivot (c-b^2/a) (b/a) (-1/a) = -(periods a b c)⁻¹ := by
  have ha := first_ne h
  have hd := first_ne (pivot_mem h)
  have hdet : -b^2 + a*c ≠ 0 := by
    rw [show -b^2 + a*c = a*(c-b^2/a) by rw [mul_sub,mul_div_cancel₀ _ ha]; ring]
    exact mul_ne_zero ha hd
  have inv : periods a b c * (-pivot (c-b^2/a) (b/a) (-1/a)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,pivot,periods] <;>
      field_simp <;> ring_nf
    all_goals field_simp [hdet]
    all_goals ring
  rw [Matrix.inv_eq_right_inv inv,neg_neg]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
