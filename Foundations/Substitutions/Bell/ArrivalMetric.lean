import Foundations.Substitutions.Bell.FaceMetric

/-! A sharper CHSH bound when the two responses on the subtracted
edge have nonnegative inner product. -/
namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

theorem path_cell (a b c d : ℝ) :
    8 * (a * (c+d) + b * (c-d)) + 4*b*d ≤
      4 * Real.sqrt 3 * (a^2+c^2) + 2 * Real.sqrt 3 * (b^2+d^2) := by
  let t := Real.sqrt 3
  have ht : t^2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : 0 ≤ t-1 := by
    have hp : 0 ≤ t := Real.sqrt_nonneg _
    nlinarith
  let x := 2*a-t*d-b
  let y := 2*c-t*b-d
  have h : 0 ≤ (t-1)*(x^2+y^2)+(x-y)^2 := by positivity
  unfold x y at h
  change _ ≤ 4*t*(a^2+c^2)+2*t*(b^2+d^2)
  linear_combination h + (-4*a*d+b^2*t-4*b*c+2*b*d+d^2*t)*ht

variable {I : Type*} [Fintype I]

theorem path_bound (a b c d : I → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hc : ∑ i, c i ^ 2 = 1) (hd : ∑ i, d i ^ 2 = 1) :
    gramScore a b c d ≤ (3 * Real.sqrt 3 - ∑ i, b i * d i) / 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => path_cell (a i) (b i) (c i) (d i))
  simp only [mul_assoc (4:ℝ) (b _), Finset.sum_add_distrib, ← Finset.mul_sum,
    ha,hb,hc,hd] at h
  unfold gramScore
  rw [Finset.sum_add_distrib]
  linarith

theorem monotone_gradient_bound (a b c d : I → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hc : ∑ i, c i ^ 2 = 1) (hd : ∑ i, d i ^ 2 = 1)
    (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (pc : ∀ i, 0 ≤ c i) (pd : ∀ i, 0 ≤ d i) :
    |gramScore a b c d| ≤ 3 * Real.sqrt 3 / 2 := by
  have h := path_bound a b c d ha hb hc hd
  have h0 : 0 ≤ ∑ i, b i*d i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (pb i) (pd i))
  have h1 : -gramScore a b c d ≤ 1 := by
    unfold gramScore
    rw [← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ i, (b i ^ 2 + d i ^ 2) / 2 := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (b i - d i), mul_nonneg (pa i) (pc i),
          mul_nonneg (pa i) (pd i), mul_nonneg (pb i) (pc i)]
      _ = 1 := by rw [← Finset.sum_div,Finset.sum_add_distrib,hb,hd]; norm_num
  have h2 : 1 ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end Foundations.Substitutions.Bell.FaceRace
