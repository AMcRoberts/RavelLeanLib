import Foundations.Substitutions.Bell.FaceExposure

/-! The time metric and the separate normalized response law. -/
namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

def diagonalTime (a b : ℝ) := Real.sqrt (a^2 + b^2)

theorem diagonal_equal (a : ℝ) (ha : 0 ≤ a) :
    diagonalTime a a = a * Real.sqrt 2 := by
  unfold diagonalTime
  rw [show a^2 + a^2 = a^2 * 2 by ring,Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem scan_equal_arms (a b c : ℝ) (ha : 0 < a) (e : b ≤ c)
    (h : c-b ≤ diagonalTime a a) :
    scan (diagonalTime a a) b c = (1 + (c-b)/(a * Real.sqrt 2))/2 := by
  have hp : 0 < diagonalTime a a := by unfold diagonalTime; positivity
  rw [scan_early hp e,min_eq_right h,diagonal_equal a ha.le]

variable {I : Type*} [Fintype I]

def gramScore (a b c d : I → ℝ) :=
  ∑ i, (a i * (c i + d i) + b i * (c i - d i))

def metricLoss (a b c d : I → ℝ) (i : I) :=
  (Real.sqrt 2 * a i - (c i + d i))^2 + (Real.sqrt 2 * b i - (c i - d i))^2

theorem gram_defect (a b c d : I → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hc : ∑ i, c i ^ 2 = 1) (hd : ∑ i, d i ^ 2 = 1) :
    ∑ i, metricLoss a b c d i =
      2 * Real.sqrt 2 * (2 * Real.sqrt 2 - gramScore a b c d) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have eq (i : I) : metricLoss a b c d i =
      2*(a i^2 + b i^2 + c i^2 + d i^2) -
      2 * Real.sqrt 2 * (a i * (c i + d i) + b i * (c i - d i)) := by
    unfold metricLoss
    linear_combination (a i^2 + b i^2) * h
  simp only [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    ha,hb,hc,hd,gramScore]
  linear_combination -4 * h

theorem gram_saturation (a b c d : I → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hc : ∑ i, c i ^ 2 = 1) (hd : ∑ i, d i ^ 2 = 1) :
    gramScore a b c d = 2 * Real.sqrt 2 ↔
      ∀ i, Real.sqrt 2 * a i = c i + d i ∧ Real.sqrt 2 * b i = c i - d i := by
  have h := gram_defect a b c d ha hb hc hd
  have nn (i : I) : 0 ≤ metricLoss a b c d i := by unfold metricLoss; positivity
  constructor
  · intro he i
    have hi := Finset.single_le_sum (f := metricLoss a b c d)
      (fun j _ => nn j) (Finset.mem_univ i)
    rw [h,he,sub_self,mul_zero] at hi
    unfold metricLoss at hi
    constructor <;> nlinarith [sq_nonneg (Real.sqrt 2 * a i - (c i + d i)),
      sq_nonneg (Real.sqrt 2 * b i - (c i - d i))]
  · intro he
    have hz : ∑ i, metricLoss a b c d i = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [metricLoss,(he i).1,(he i).2])
    rw [h] at hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))).symm


/-- On three observations forming an L in the first two binary reads,
two further non-axis binary reads cannot have opposite coefficient ratios.
The two displacement columns are measured from the common corner. -/
theorem binary_corner (c₀ c₁ c₂ d₀ d₁ d₂ : Bool)
    (x y u v : ℝ)
    (cx : spin c₁ - spin c₀ = x) (cy : spin c₂ - spin c₀ = y)
    (du : spin d₁ - spin d₀ = u) (dv : spin d₂ - spin d₀ = v)
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    x*v + y*u ≠ 0 := by
  have eq (a b c : Bool) (h : spin b - spin a ≠ 0) (k : spin c - spin a ≠ 0) :
      spin b - spin a = spin c - spin a := by
    cases a <;> cases b <;> cases c <;> simp [spin] at h k ⊢
  have hxy : x = y := by
    rw [← cx, ← cy]
    exact eq c₀ c₁ c₂ (by rwa [cx]) (by rwa [cy])
  have huv : u = v := by
    rw [← du, ← dv]
    exact eq d₀ d₁ d₂ (by rwa [du]) (by rwa [dv])
  rw [hxy,huv,← two_mul]
  exact mul_ne_zero (by norm_num) (mul_ne_zero hy hv)

end
end Foundations.Substitutions.Bell.FaceRace
