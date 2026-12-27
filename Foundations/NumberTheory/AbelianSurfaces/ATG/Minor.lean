import Foundations.NumberTheory.AbelianSurfaces.ATG.IntegralLevel
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

/-- Ordered two by two minors. The repeated row case is zero. -/
def minor2 {w : Prime} (M : Four (At w)) (i j a b : Index) :=
  M i a * M j b - M i b * M j a

theorem minor2_mul {w : Prime} (A B : Four (At w)) (i j a b : Index) :
    minor2 (A*B) i j a b =
      ∑ k, ∑ l, A i k * A j l * minor2 B k l a b := by
  simp only [minor2,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

def Room (w : Prime) (g : FiniteG) (u : ℝ × ℝ) : Prop :=
  (∀ i j, ‖localMatrix w g i j‖ ^ 2 ≤ modulus w g * u.1) ∧
  (∀ i j a b, ‖minor2 (localMatrix w g) i j a b‖ ≤ modulus w g * u.2)

def Reached (w : Prime) (g : FiniteG) (u : ℝ × ℝ) : Prop :=
  ‖localMatrix w g (.inl 0) (.inl 0)‖ ^ 2 = modulus w g * u.1 ∧
  ‖minor2 (localMatrix w g) (.inl 0) (.inl 1) (.inl 0) (.inl 1)‖ = modulus w g * u.2

theorem room_unit (w : Prime) (g : FiniteG) (ok : IntegralAt w g) (unit : modulus w g = 1) :
    Room w g 1 := by
  unfold Room
  simp only [unit,Prod.fst_one,Prod.snd_one,one_mul]
  constructor
  · intro i j
    exact pow_le_one₀ (norm_nonneg _) (ok i j)
  · intro i j a b
    have h (k l s t : Index) :
        ‖localMatrix w g k l * localMatrix w g s t‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ok s t)).trans (ok k l)
    rw [minor2,sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le (h _ _ _ _) (h _ _ _ _)

theorem reached_one (w : Prime) : Reached w 1 1 := by
  have u : modulus w 1 = 1 := by rw [modulus,map_one]; exact norm_one
  simp [Reached,local_one,minor2,u]

theorem room_left {w : Prime} {g k : FiniteG} {u : ℝ × ℝ} (ok : IntegralAt w k)
    (unit : modulus w k = 1) (h : Room w g u) : Room w (k*g) u := by
  unfold Room
  rw [local_mul,modulus_mul,unit,one_mul]
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    have nh : 0 ≤ modulus w g * u.1 :=
      (sq_nonneg _).trans (h.1 i j)
    apply (Real.le_sqrt (norm_nonneg _) nh).mp
    apply sum_le_local _ _ (Real.sqrt_nonneg _)
    intro l
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ok i l)).trans
      ((Real.le_sqrt (norm_nonneg _) nh).mpr (h.1 _ _))
  · intro i j a b
    rw [minor2_mul]
    have nh : 0 ≤ modulus w g * u.2 := (norm_nonneg _).trans (h.2 i j a b)
    apply sum_le_local _ _ nh
    intro l
    apply sum_le_local _ _ nh
    intro r
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ (ok i l) (norm_nonneg _) (ok j r))).trans (h.2 l r a b)

def Leading (w : Prime) (t : FiniteG) (u : ℝ × ℝ) : Prop :=
  (∃ d : Index → At w, localMatrix w t = diagonal d) ∧ Room w t u ∧ Reached w t u

theorem minor_diagonal {w : Prime} (d : Index → At w) (B : Four (At w)) (i j a b : Index) :
    minor2 (diagonal d * B) i j a b = d i * d j * minor2 B i j a b := by
  simp only [minor2,diagonal_mul]
  ring

theorem diag_control {w : Prime} {g : FiniteG} {u : ℝ × ℝ}
    {d : Index → At w} (eq : localMatrix w g = diagonal d) (h : Room w g u) :
    (∀ i, ‖d i‖^2 ≤ modulus w g * u.1) ∧
    ∀ i j, i ≠ j → ‖d i * d j‖ ≤ modulus w g * u.2 := by
  constructor
  · intro i
    simpa only [eq,diagonal_apply_eq] using h.1 i i
  · intro i j ne
    simpa [minor2,eq,ne] using h.2 i j i j

theorem room_diagonal {w : Prime} {g : FiniteG} {u : ℝ × ℝ}
    {d : Index → At w} (eq : localMatrix w g = diagonal d)
    (one : ∀ i, ‖d i‖^2 ≤ modulus w g * u.1)
    (two : ∀ i j, i ≠ j → ‖d i * d j‖ ≤ modulus w g * u.2) :
    Room w g u := by
  have pos := (norm_nonneg _).trans (two (.inl 0) (.inl 1) (by decide))
  unfold Room
  rw [eq]
  constructor
  · intro i j
    by_cases h : i = j
    · subst j; rw [diagonal_apply_eq]; exact one i
    · rw [diagonal_apply_ne _ h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact (sq_nonneg _).trans (one i)
  · intro i j a b
    by_cases e : i = j
    · subst j
      rw [minor2,mul_comm _ (diagonal d i b),sub_self,norm_zero]
      exact pos
    have ub (a b : Index) : ‖diagonal d i a * diagonal d j b‖ ≤ modulus w g * u.2 := by
      by_cases f : i = a
      · subst a
        by_cases k : j = b
        · subst b
          simpa using two i j e
        · simpa [diagonal_apply_ne _ k] using pos
      · simpa [diagonal_apply_ne _ f] using pos
    rw [minor2,sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le (ub a b) (ub b a)

theorem leading_room {w : Prime} {t b : FiniteG} {u r : ℝ × ℝ} (lead : Leading w t u)
    (safe : Room w b r) : Room w (t*b) (u*r) := by
  obtain ⟨⟨d,eq⟩,h,_⟩ := lead
  obtain ⟨one,two⟩ := diag_control eq h
  unfold Room
  rw [local_mul,eq,modulus_mul]
  constructor
  · intro i j
    rw [diagonal_mul,norm_mul,mul_pow,Prod.fst_mul,mul_mul_mul_comm (modulus w t)]
    exact mul_le_mul (one i) (safe.1 i j) (sq_nonneg _) ((sq_nonneg _).trans (one i))
  · intro i j a c
    rw [minor_diagonal,norm_mul,Prod.snd_mul,mul_mul_mul_comm (modulus w t)]
    by_cases e : i = j
    · subst j
      have z : minor2 (localMatrix w b) i i a c = 0 := by unfold minor2; ring
      rw [z,norm_zero,mul_zero]
      exact mul_nonneg ((norm_nonneg _).trans (two (.inl 0) (.inl 1) (by decide)))
        ((norm_nonneg _).trans (safe.2 i i a c))
    exact mul_le_mul (two i j e) (safe.2 i j a c) (norm_nonneg _) ((norm_nonneg _).trans (two i j e))

theorem leading_reached {w : Prime} {t b : FiniteG} {u r : ℝ × ℝ} (lead : Leading w t u)
    (hit : Reached w b r) : Reached w (t*b) (u*r) := by
  obtain ⟨⟨d,eq⟩,_,a,h⟩ := lead
  rw [eq,diagonal_apply_eq] at a
  simp only [eq,minor2,diagonal_apply_eq,diagonal_apply_ne _ (by decide : (Sum.inl 0 : Index) ≠ .inl 1),
    zero_mul,sub_zero] at h
  unfold Reached
  rw [local_mul,eq,modulus_mul]
  constructor
  · rw [diagonal_mul,norm_mul,mul_pow,a,hit.1,Prod.fst_mul,mul_mul_mul_comm]
  · rw [minor_diagonal,norm_mul,h,hit.2,Prod.snd_mul,mul_mul_mul_comm]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

