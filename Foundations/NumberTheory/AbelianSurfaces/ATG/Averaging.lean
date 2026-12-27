import Foundations.NumberTheory.AbelianSurfaces.ATG.Mixed
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {B I : Type} [Group B] (K : Subgroup B) [∀ x : B, Fintype (Sheets K x)]
    (f : B → ℂ) (right : ∀ b k, k ∈ K → f (b*k) = f b)

theorem sheet_nonzero (x : B) : (Fintype.card (Sheets K x) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

def average (x : B) : ℂ := sumAt K x f right 1 / Fintype.card (Sheets K x)

theorem card_recenter (x : B) :
    (Fintype.card (Sheets K x) : ℂ) =
      (Fintype.card (Sheets K (DoubleCoset.mk K K x).out) : ℂ) := by
  have e := sum_recenter K x (fun _ => 1) (fun _ _ _ => rfl) 1
  rw [← step_sum,← step_sum] at e
  simpa using e

theorem average_eq {x y : B} (e : DoubleCoset.mk K K x = DoubleCoset.mk K K y) :
    average K f right x = average K f right y := by
  rw [average,average,sum_recenter K x,sum_recenter K y,card_recenter K x,card_recenter K y,e]

theorem average_right (x k : B) (hk : k ∈ K) :
    average K f right (x*k) = average K f right x :=
  average_eq K f right (by simpa using shift_cell K x 1 ⟨k,hk⟩)

theorem average_left (x k : B) (hk : k ∈ K) :
    average K f right (k*x) = average K f right x :=
  average_eq K f right (by simpa using shift_cell K x ⟨k,hk⟩ 1)

theorem average_total (x : B) :
    sumAt K x (average K f right) (average_right K f right) 1 = sumAt K x f right 1 := by
  rw [← step_sum]
  have eq (s : Sheets K x) : average K f right (1 * stepAt K x s) = average K f right x := by
    rw [one_mul]
    exact average_eq K f right (step_cell K x s)
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [average,mul_div_cancel₀ _ (sheet_nonzero K x)]

/-- Averaging preserves the totals of all finite populations with
residual transport, including the full mixed refinement histories. -/
theorem average_preserves [Fintype I] (g : I → B) (h : Transport K g) :
    ∑ i, average K f right (g i) = ∑ i, f (g i) := by
  have eq := sum_tiles K g h (average K f right) (average_right K f right) 1
  simp only [average_total] at eq
  simpa only [one_mul] using eq.trans (sum_tiles K g h f right 1).symm

theorem central_average (z : B) (hz : z ∈ Subgroup.center B) :
    average K f right z = f z := by
  have := central_singleton K z hz
  let _ : Unique (Sheets K z) :=
    { default := QuotientGroup.mk (1 : K)
      uniq := fun _ => Subsingleton.elim _ _ }
  rw [average,Fintype.card_unique,Nat.cast_one,div_one,sumAt,
    Fintype.sum_subsingleton _ (QuotientGroup.mk (1 : K) : Sheets K z)]
  change f (1*(1 : K).val*z) = f z
  simp

theorem average_one : average K f right 1 = f 1 :=
  central_average K f right 1 (Subgroup.one_mem _)

theorem sheet_average (x : B) :
    ∑ s, f (stepAt K x s) = (Fintype.card (Sheets K x) : ℂ) * average K f right x := by
  simpa only [one_mul,average,mul_div_cancel₀ _ (sheet_nonzero K x)] using
    step_sum K x f right 1

theorem average_bi (x : B) (left : ∀ b k, k ∈ K → f (k*b) = f b) :
    average K f right x = f x := by
  rw [average,← step_sum]
  have eq (s : Sheets K x) : f (stepAt K x s) = f x := left x _ s.out.property
  simp only [one_mul,eq,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (sheet_nonzero K x)]

theorem average_eigen (x : B) (c : ℂ)
    (eig : ∀ b, ∑ s, f (b * stepAt K x s) = c * f b) (b : B) :
    ∑ s, average K f right (b * stepAt K x s) = c * average K f right b := by
  have both := average_preserves K f right _
    (transport_product K (step_transport K b) (step_transport K x))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at both
  have independent (s : Sheets K b) :
      ∑ j, average K f right (stepAt K b s * stepAt K x j) =
        ∑ j, average K f right (b * stepAt K x j) := by
    apply Finset.sum_congr rfl
    intro j _
    unfold stepAt
    rw [mul_assoc,average_left K f right _ _ s.out.property]
  simp only [independent,eig,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum,sheet_average K f right] at both
  apply mul_left_cancel₀ (sheet_nonzero K b)
  rw [both,mul_left_comm]

theorem average_scalar (z : B) (hz : z ∈ Subgroup.center B) (a : ℂ)
    (law : ∀ b, f b = a * f (z*b)) (b : B) :
    average K f right b = a * average K f right (z*b) := by
  let g (s : Sheets K b) := z * stepAt K b s
  have tr : Transport K g := by
    intro k
    obtain ⟨e,he⟩ := step_transport K b k
    refine ⟨e,fun s => ?_⟩
    obtain ⟨l,hl⟩ := he s
    refine ⟨l,?_⟩
    unfold g
    rw [← mul_assoc,Subgroup.mem_center_iff.mp hz,mul_assoc,hl,← mul_assoc]
  have avg (s : Sheets K b) : average K f right (g s) = average K f right (z*b) := by
    unfold g stepAt
    rw [← mul_assoc,← Subgroup.mem_center_iff.mp hz,mul_assoc,average_left K f right _ _ s.out.property]
  have sum := average_preserves K f right g tr
  simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  apply mul_left_cancel₀ (sheet_nonzero K b)
  rw [← sheet_average K f right b,mul_left_comm,sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => law _

section Rational
variable (L : Subgroup (FinitePart ℚ)) [∀ x, Fintype (Sheets L x)]
    (t : I → FinitePart ℚ) (c : I → ℂ) (h : FinitePart ℚ → ℂ)

theorem step_eq_move (i : I) (b : FinitePart ℚ) :
    ∑ s, h (b * stepAt L (t i) s) = ∑ j, h (b * move L t i j) :=
  (Equiv.sum_comp (Fintype.equivFin (Sheets L (t i))).symm
    (fun s => h (b * stepAt L (t i) s))).symm

theorem average_profile (P : FiniteProfile L t c h) :
    FiniteProfile L t c (average L h P.2.1) := by
  refine ⟨?_,average_right L h P.2.1,?_⟩
  · intro g r eq
    exact average_scalar L h P.2.1 _ (scalar_finite_central g r eq) _ (P.1 g r eq)
  · intro i b
    rw [← step_eq_move]
    exact average_eigen L h P.2.1 (t i) (c i) (fun y =>
      (step_eq_move L t h i y).trans (P.2.2 i y)) b
end Rational
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

