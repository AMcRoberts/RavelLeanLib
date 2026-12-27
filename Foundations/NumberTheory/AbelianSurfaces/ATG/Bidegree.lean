import Foundations.NumberTheory.AbelianSurfaces.ATG.Minor
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

theorem leading_diag {w : Prime} {g : FiniteG} {d : Index → At w} {u : ℝ × ℝ}
    (eq : localMatrix w g = diagonal d)
    (hi : ∀ i, ‖d i‖ ≤ ‖d (.inl 0)‖)
    (second : ∀ i, i ≠ .inl 0 → ‖d i‖ ≤ ‖d (.inl 1)‖)
    (a : ‖d (.inl 0)‖^2 = modulus w g * u.1)
    (b : ‖d (.inl 0)‖ * ‖d (.inl 1)‖ = modulus w g * u.2) : Leading w g u := by
  refine ⟨⟨_,eq⟩,room_diagonal eq ?_ ?_,?_,?_⟩
  · intro i
    rw [← a]
    exact pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
  · intro i j ne
    rw [norm_mul,← b]
    by_cases same : j = .inl 0
    · subst j
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (second i ne) (norm_nonneg _)
    exact mul_le_mul (hi i) (second j same) (norm_nonneg _) (norm_nonneg _)
  · rw [eq,diagonal_apply_eq,a]
  · simpa [eq,minor2,norm_mul] using b

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Good p bad)
def uniform := evAt (placeOf v) (localUniformizer ℚ v.val).val
def base := ‖uniform v‖⁻¹

theorem uniform_pos : 0 < ‖uniform v‖ := modulus_pos v (heckeElement ℚ p bad (v,1))

theorem uniform_lt : ‖uniform v‖ < 1 := uniformizer_small v.val

theorem base_large : 1 < base v := one_lt_inv₀ (uniform_pos v) |>.mpr (uniform_lt v)

/-- The pair of exponents for the entry and the minor, respectively. -/
def degree (i : Label p bad) : ℕ × ℕ :=
  if v = i.1 then ![(0,0),(1,1),(2,1)] i.2 else 0

def sizes (a : ℕ × ℕ) := (base v ^ a.1,base v ^ a.2)

theorem sizes_add (a b : ℕ × ℕ) : sizes v (a+b) = sizes v a * sizes v b := by
  simp [sizes,pow_add,Prod.mk_mul_mk]

theorem sizes_le (a b : ℕ × ℕ) : sizes v a ≤ sizes v b ↔ a ≤ b := by
  have m := pow_right_strictMono₀ (base_large v)
  exact and_congr m.le_iff_le m.le_iff_le

theorem central_local_matrix :
    localMatrix (placeOf v) (heckeElement ℚ p bad (v,0)) = Matrix.diagonal (fun _ => uniform v) := by
  ext i j : 1
  by_cases h : i = j <;> simp [localMatrix,coordinates,heckeElement,diagonalSimilitude_matrix,h,uniform]

theorem spin_local_matrix :
    localMatrix (placeOf v) (heckeElement ℚ p bad (v,1)) =
      Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => uniform v)) := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    rcases i with i | i <;>
      simp [localMatrix,coordinates,heckeElement,diagonalSimilitude_matrix,uniform]
  · simp [localMatrix,coordinates,heckeElement,diagonalSimilitude_matrix,h]

theorem middle_local_matrix :
    localMatrix (placeOf v) (heckeElement ℚ p bad (v,2)) =
      Matrix.diagonal (Sum.elim ![1,uniform v] ![uniform v^2,uniform v]) := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    rcases i with i | i <;> fin_cases i <;>
      simp [localMatrix,coordinates,heckeElement,diagonalSimilitude_matrix,uniform]
  · simp [localMatrix,coordinates,heckeElement,diagonalSimilitude_matrix,h]

theorem mult_central : modulus (placeOf v) (heckeElement ℚ p bad (v,0)) = ‖uniform v‖^2 := by
  rw [pow_two,← norm_mul]
  change ‖evAt (placeOf v) (multiplier _ (heckeElement ℚ p bad (v,0))).val‖ = _
  simp [heckeElement,diagonalSimilitude_multiplier,pow_two,uniform]

theorem mult_spin : modulus (placeOf v) (heckeElement ℚ p bad (v,1)) = ‖uniform v‖ := rfl

theorem mult_middle : modulus (placeOf v) (heckeElement ℚ p bad (v,2)) = ‖uniform v‖^2 := mult_central v

theorem leading_local (j : Fin 3) :
    Leading (placeOf v) (heckeElement ℚ p bad (v,j)) (sizes v (degree v (v,j))) := by
  have small := (uniform_lt v).le
  have nz := (uniform_pos v).ne'
  fin_cases j
  · refine leading_diag (central_local_matrix v) (fun _ => le_rfl) (fun _ _ => le_rfl) ?_ ?_ <;>
      simp [mult_central,sizes,degree,sq]
  · refine leading_diag (spin_local_matrix v) ?_ ?_ ?_ ?_
    · rintro (i|i) <;> simp [small]
    · rintro (i|i) _ <;> simp [small]
    · simp [mult_spin,sizes,degree,base,nz]
    · simp [mult_spin,sizes,degree,base,nz]
  · refine leading_diag (middle_local_matrix v) ?_ ?_ ?_ ?_
    · rintro (i|i) <;> fin_cases i <;> simp [norm_pow,small,pow_le_one₀ (norm_nonneg _) small]
    · rintro (i|i) ne <;> fin_cases i <;> simp [norm_pow] at ne ⊢
      rw [pow_two]
      exact mul_le_of_le_one_right (norm_nonneg _) small
    · simp [mult_middle,sizes,degree,base]
      field_simp
    · simp [mult_middle,sizes,degree,base]
      field_simp

theorem leading_every (i : Label p bad) :
    Leading (placeOf v) (heckeElement ℚ p bad i) (sizes v (degree v i)) := by
  obtain ⟨u,j⟩ := i
  by_cases hv : v = u
  · subst u; exact leading_local v j
  have off := off_place u v hv j
  have mat : localMatrix (placeOf v) (heckeElement ℚ p bad (u,j)) = 1 :=
    congrArg Prod.fst off
  have mod : modulus (placeOf v) (heckeElement ℚ p bad (u,j)) = 1 := by
    have e : (multiplier _ (heckeElement ℚ p bad (u,j))).val (placeOf v) = 1 :=
      congrArg Prod.snd off
    rw [modulus,e]; exact norm_one
  have d : sizes v (degree v (u,j)) = 1 := by simp [sizes,degree,hv,show ((1:ℝ), (1:ℝ)) = 1 from rfl]
  rw [d]
  refine ⟨⟨fun _ => 1,mat⟩,room_unit _ _ ?_ mod,?_⟩
  · intro a b
    by_cases e : a = b <;> simp [mat,e]
  · simp [Reached,minor2,mat,mod]

def totalsAt (w : List (Label p bad)) := (w.map (degree v)).sum

theorem diagonal_hit (w : List (Label p bad)) :
    Reached (placeOf v) (w.map (heckeElement ℚ p bad)).prod (sizes v (totalsAt v w)) := by
  induction w with
  | nil => simpa [totalsAt,sizes,show ((1:ℝ), (1:ℝ)) = 1 from rfl] using reached_one (placeOf v)
  | cons i w ih =>
    simp only [totalsAt,List.map_cons,List.prod_cons,List.sum_cons,sizes_add]
    exact leading_reached (leading_every v i) ih

variable (K : Subgroup FiniteG) (compact : IsCompact (K : Set FiniteG))
    (integral : K ≤ integralLevel)

include compact integral in
theorem mixed_room (w : List (Label p bad))
    (a : History K (w.map (heckeElement ℚ p bad))) (k : K) :
    Room (placeOf v) (endpoint K _ a * k.val) (sizes v (totalsAt v w)) := by
  induction w with
  | nil =>
    change Room (placeOf v) (1*k.val) (sizes v 0)
    rw [one_mul,show sizes v 0 = 1 by simp [sizes,show ((1:ℝ), (1:ℝ)) = 1 from rfl]]
    exact room_unit _ _ ((integral k.property).1 _) (compact_component K compact _ _ k.property)
  | cons i w ih =>
    let l : K := a.1.out
    change Room (placeOf v) (l.val * heckeElement ℚ p bad i * endpoint K _ a.2 * k.val) _
    rw [mul_assoc,mul_assoc]
    simp only [totalsAt,List.map_cons,List.sum_cons,sizes_add]
    exact room_left ((integral l.property).1 _) (compact_component K compact _ _ l.property)
      (leading_room (leading_every v i) (ih a.2))
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

