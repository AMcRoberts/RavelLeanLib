import Mathlib

/-! The best CHSH value when settings and responses are two layers of one address graph.

The responses lose one of the four pairs of settings, chosen from the outcome layer. Given the pair
of settings `c`, the outcome layer has law `P c`. Then `S = 4 - 2 ∑ P c (L = c)`. The best choice of
the lost pair gives `4 - 2 ∑ min`. If the four laws are two laws with total variation distance `t`,
both occurring, this is `2 + 2 t`. In a two-type address graph the distance is the second
eigenvalue to the number of levels. -/

namespace Foundations.Substitutions.Bell

variable {Y : Type*} [Fintype Y]

/-- The CHSH value when the outcome `y` loses the pair of settings `lose y`. -/
def chsh (P : Fin 4 → Y → ℝ) (lose : Y → Fin 4) : ℝ := ∑ c, (1 - 2*∑ y, if lose y = c then P c y else 0)

theorem chsh_eq (P : Fin 4 → Y → ℝ) (lose : Y → Fin 4) : chsh P lose = 4 - 2*∑ y, P (lose y) y := by
  simp only [chsh,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ y, ∑ c, (if lose y = c then P c y else 0) = P (lose y) y := fun y => by simp
  simp only [this]
  norm_num

/-- Independent layers give exactly 2. -/
theorem independent (P : Fin 4 → Y → ℝ) (p : Y → ℝ) (total : ∑ y, p y = 1) (same : ∀ c y, P c y = p y) (lose : Y → Fin 4) :
    chsh P lose = 2 := by
  rw [chsh_eq]
  simp only [same,total]
  norm_num

/-- No choice does better than the pointwise minimum. -/
theorem chsh_le (P : Fin 4 → Y → ℝ) (m : Y → ℝ) (hm : ∀ c y, m y ≤ P c y) (lose : Y → Fin 4) :
    chsh P lose ≤ 4 - 2*∑ y, m y := by
  rw [chsh_eq]
  have := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hm (lose y) y
  linarith

/-- Half the total variation distance of two laws. -/
noncomputable def dist (a b : Y → ℝ) : ℝ := (∑ y, |a y - b y|)/2

theorem sum_min (a b : Y → ℝ) (ha : ∑ y, a y = 1) (hb : ∑ y, b y = 1) : ∑ y, min (a y) (b y) = 1 - dist a b := by
  have e : ∀ y, min (a y) (b y) = (a y + b y - |a y - b y|)/2 := fun y => by
    rcases le_total (a y) (b y) with h | h
    · rw [min_eq_left h,abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h,abs_of_nonneg (by linarith)]; ring
  simp only [e,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,ha,hb,dist]
  ring

/-- With two laws, both occurring, the best value is `2 + 2 dist`. -/
theorem best_value (P : Fin 4 → Y → ℝ) (a b : Y → ℝ) (ha : ∑ y, a y = 1) (hb : ∑ y, b y = 1)
    (mix : ∀ c, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ y, P c y = s*a y + (1-s)*b y) (c₁ c₂ : Fin 4) (h₁ : P c₁ = a) (h₂ : P c₂ = b) :
    (∀ lose, chsh P lose ≤ 2 + 2*dist a b) ∧ ∃ lose, chsh P lose = 2 + 2*dist a b := by
  have low : ∀ c y, min (a y) (b y) ≤ P c y := by
    intro c y
    obtain ⟨s,s0,s1,e⟩ := mix c
    rw [e]
    have := min_le_left (a y) (b y)
    have := min_le_right (a y) (b y)
    nlinarith
  refine ⟨fun lose => (chsh_le P _ low lose).trans (le_of_eq (by rw [sum_min a b ha hb]; ring)),
    fun y => if a y ≤ b y then c₁ else c₂,?_⟩
  rw [chsh_eq]
  have e : ∀ y, P (if a y ≤ b y then c₁ else c₂) y = min (a y) (b y) := by
    intro y
    split_ifs with h
    · rw [h₁,min_eq_left h]
    · rw [h₂,min_eq_right (not_le.mp h).le]
  simp only [e,sum_min a b ha hb]
  ring

/-- Two types: the rows of the `k`th power of the step differ by the `k`th power of the second eigenvalue. -/
theorem rows_differ (p q : ℝ) (k : ℕ) (j : Fin 2) :
    (!![p,1-p; q,1-q] ^ k : Matrix (Fin 2) (Fin 2) ℝ) 0 j - (!![p,1-p; q,1-q] ^ k : Matrix (Fin 2) (Fin 2) ℝ) 1 j =
      (p-q)^k * (if j = 0 then 1 else -1) := by
  induction k generalizing j with
  | zero => fin_cases j <;> simp
  | succ k ih =>
    have a := ih 0
    have b := ih 1
    simp only [if_true,Fin.isValue,one_ne_zero,if_false] at a b
    rw [pow_succ,pow_succ (p-q) k]
    fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination p*a + q*b
    · linear_combination (1-p)*a + (1-q)*b

theorem rows_distance (p q : ℝ) (k : ℕ) :
    dist (fun j => (!![p,1-p; q,1-q] ^ k : Matrix (Fin 2) (Fin 2) ℝ) 0 j) (fun j => (!![p,1-p; q,1-q] ^ k : Matrix (Fin 2) (Fin 2) ℝ) 1 j) =
      |p-q|^k := by
  simp only [dist,rows_differ,Fin.sum_univ_two,abs_mul,abs_pow]
  simp

end Foundations.Substitutions.Bell
