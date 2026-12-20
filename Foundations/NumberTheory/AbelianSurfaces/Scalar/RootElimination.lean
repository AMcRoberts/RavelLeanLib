/- Ravel Project, various models
Elimination of the two distinguished columns near the identity. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ChartVanishing
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti
noncomputable section
abbrev e₁ : Index := Sum.inl 0
abbrev e₂ : Index := Sum.inl 1
abbrev f₁ : Index := Sum.inr 0
abbrev f₂ : Index := Sum.inr 1

theorem prod_entry (A B : Four ℝ) (i j : Index) :
    (A*B) i j = A i e₁ * B e₁ j + A i e₂ * B e₂ j +
      (A i f₁ * B f₁ j + A i f₂ * B f₂ j) := by
  simp only [mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,e₁,e₂,f₁,f₂]

def oppositeMatrix (x y z : ℝ) : Four ℝ :=
  Matrix.J (Fin 2) ℝ * rootMatrix x y z * (-Matrix.J (Fin 2) ℝ)

theorem opposite_blocks (x y z : ℝ) :
    oppositeMatrix x y z =
      fromBlocks !![1,0;y,1] 0 !![-z,-x;-x,0] !![1,-y;0,1] := by
  simp [oppositeMatrix,Matrix.J,rootMatrix,fromBlocks_multiply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

def clean (M : Four ℝ) (i : Index) (q : ℝ) :=
  ∀ j, M j i = if j = i then q else 0

theorem first_elim (M : Four ℝ) (h : M f₁ f₁ ≠ 0) :
    clean (rootMatrix (-(M e₂ f₁ / M f₁ f₁)) (-(M f₂ f₁ / M f₁ f₁))
      (-(M e₁ f₁ / M f₁ f₁)) * M) f₁ (M f₁ f₁) := by
  intro j
  rw [prod_entry]
  cases j <;> rename_i j <;> fin_cases j <;>
    simp [rootMatrix,e₁,e₂,f₁,f₂] <;> field_simp <;> ring

theorem second_elim (M : Four ℝ) (h : M e₁ e₁ ≠ 0) :
    clean (oppositeMatrix (M f₂ e₁ / M e₁ e₁) (-(M e₂ e₁ / M e₁ e₁))
      (M f₁ e₁ / M e₁ e₁) * M) e₁ (M e₁ e₁) := by
  intro j
  rw [prod_entry,opposite_blocks]
  cases j <;> rename_i j <;> fin_cases j <;>
    simp [e₁,e₂,f₁,f₂] <;> field_simp <;> ring

theorem keeps_first (M : Four ℝ) (q : ℝ) (h : clean M f₁ q) (x y z : ℝ) :
    clean (oppositeMatrix x y z * M) f₁ q := by
  intro j
  rw [prod_entry,h,h,h,h,opposite_blocks]
  cases j <;> rename_i j <;> fin_cases j <;> simp [e₁,e₂,f₁,f₂]

theorem paired_rows (M : Four ℝ) (a b μ : ℝ)
    (law : Mᵀ * Matrix.J (Fin 2) ℝ * M = μ • Matrix.J (Fin 2) ℝ)
    (p : clean M e₁ a) (q : clean M f₁ b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ j, j ≠ e₁ → M e₁ j = 0) ∧ (∀ j, j ≠ f₁ → M f₁ j = 0) := by
  unfold clean at p q
  constructor
  · intro j hj
    have r := congrArg (fun L : Four ℝ => L f₁ j) law
    change (_ * M) f₁ j = _ at r
    simp only [prod_entry,transpose_apply,q,Matrix.smul_apply,smul_eq_mul] at r
    have z : Matrix.J (Fin 2) ℝ f₁ j = 0 := by
      cases j <;> rename_i j <;> fin_cases j <;> simp [Matrix.J,e₁,f₁] at hj ⊢
    rw [z] at r
    simpa [Matrix.J,e₁,e₂,f₁,f₂,Matrix.one_apply,hb] using r
  · intro j hj
    have r := congrArg (fun L : Four ℝ => L e₁ j) law
    change (_ * M) e₁ j = _ at r
    simp only [prod_entry,transpose_apply,p,Matrix.smul_apply,smul_eq_mul] at r
    have z : Matrix.J (Fin 2) ℝ e₁ j = 0 := by
      cases j <;> rename_i j <;> fin_cases j <;> simp [Matrix.J,e₁,f₁] at hj ⊢
    rw [z] at r
    simpa [Matrix.J,e₁,e₂,f₁,f₂,Matrix.one_apply,ha] using r

theorem commutes_axis (M : Four ℝ) (a b μ : ℝ)
    (law : Mᵀ * Matrix.J (Fin 2) ℝ * M = μ • Matrix.J (Fin 2) ℝ)
    (p : clean M e₁ a) (q : clean M f₁ b) (ha : a ≠ 0) (hb : b ≠ 0)
    (c d : ℝ) :
    M * fromBlocks (axisBlock c) 0 0 (axisBlock d) =
      fromBlocks (axisBlock c) 0 0 (axisBlock d) * M := by
  obtain ⟨u,w⟩ := paired_rows M a b μ law p q ha hb
  have z1 := u e₂ (by decide)
  have z2 := u f₂ (by decide)
  have z3 := w e₂ (by decide)
  have z4 := w f₂ (by decide)
  ext i j
  rw [prod_entry,prod_entry]
  unfold clean at p q
  simp only [e₁,e₂,f₁,f₂] at p q z1 z2 z3 z4 ⊢
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp [axisBlock,p,q,z1,z2,z3,z4,mul_comm]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
