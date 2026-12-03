import Mathlib

/-! A face is explicitly attached to two distinct indexed paths with common
endpoints. Its ordered non-Abelian holonomy transforms by conjugation. -/
namespace Foundations.Substitutions.Model

structure IndexedDiamond {V E : Type*} (source target : E → V) where
  first : E
  second : E
  third : E
  fourth : E
  starts : source first = source third
  first_join : target first = source second
  second_join : target third = source fourth
  ends : target second = target fourth
  different : (first,second) ≠ (third,fourth)

variable {G : Type*} [Group G]

def diamondHolonomy (u₁ u₂ v₁ v₂ : G) : G := u₁*u₂*(v₁*v₂)⁻¹

theorem diamond_gauge_covariance (x y₁ y₂ z u₁ u₂ v₁ v₂ : G) :
    diamondHolonomy (x*u₁*y₁⁻¹) (y₁*u₂*z⁻¹) (x*v₁*y₂⁻¹) (y₂*v₂*z⁻¹) =
      x*diamondHolonomy u₁ u₂ v₁ v₂*x⁻¹ := by
  simp [diamondHolonomy,mul_assoc]

theorem diamond_class_function_invariant {R : Type*} (F : G → R)
    (conjugation : ∀ g u, F (g*u*g⁻¹)=F u)
    (x y₁ y₂ z u₁ u₂ v₁ v₂ : G) :
    F (diamondHolonomy (x*u₁*y₁⁻¹) (y₁*u₂*z⁻¹) (x*v₁*y₂⁻¹) (y₂*v₂*z⁻¹)) =
      F (diamondHolonomy u₁ u₂ v₁ v₂) := by
  rw [diamond_gauge_covariance,conjugation]

/-- Trace in any finite-dimensional matrix representation is invariant
under conjugacy; this includes the fundamental SU(2) representation. -/
theorem representation_trace_conjugation {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (g u : G) : Matrix.trace (ρ (g*u*g⁻¹))=Matrix.trace (ρ u) := by
  calc
    _ = Matrix.trace (ρ g*(ρ u*ρ g⁻¹)) := by rw [map_mul,map_mul,mul_assoc]
    _ = Matrix.trace ((ρ u*ρ g⁻¹)*ρ g) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (ρ u) := by rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

noncomputable def wilsonPotential (ρ : G →* Matrix (Fin 2) (Fin 2) ℂ) (u : G) : ℝ :=
  1-(Matrix.trace (ρ u)).re/2

theorem diamond_wilson_gauge_invariant (ρ : G →* Matrix (Fin 2) (Fin 2) ℂ)
    (x y₁ y₂ z u₁ u₂ v₁ v₂ : G) :
    wilsonPotential ρ (diamondHolonomy (x*u₁*y₁⁻¹) (y₁*u₂*z⁻¹)
        (x*v₁*y₂⁻¹) (y₂*v₂*z⁻¹)) =
      wilsonPotential ρ (diamondHolonomy u₁ u₂ v₁ v₂) := by
  unfold wilsonPotential
  rw [diamond_gauge_covariance,representation_trace_conjugation]

/-- Entry bounds follow from unitarity, rather than an assumed bound on
the desired Wilson potential. This also applies to the SU(2) subgroup. -/
theorem unitary_two_diagonal_re_bound (A : Matrix (Fin 2) (Fin 2) ℂ)
    (unitary : A∈Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    -1 ≤ (A i i).re ∧ (A i i).re ≤ 1 := by
  have row := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => (B i i).re) unitary.2
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Fin.sum_univ_two,Complex.add_re,starRingEnd_apply,Complex.mul_conj,Matrix.one_apply_eq,
    Complex.one_re] at row
  simp only [Complex.star_def,Complex.mul_conj,Complex.ofReal_re] at row
  have square := Complex.re_sq_le_normSq (A i i)
  have nonnegative₀ := Complex.normSq_nonneg (A i 0)
  have nonnegative₁ := Complex.normSq_nonneg (A i 1)
  fin_cases i <;> norm_num at row square nonnegative₀ nonnegative₁ ⊢ <;>
    constructor <;> nlinarith

theorem wilsonPotential_bounds (ρ : G →* Matrix (Fin 2) (Fin 2) ℂ)
    (unitary : ∀ u, ρ u∈Matrix.unitaryGroup (Fin 2) ℂ) (u : G) :
    0 ≤ wilsonPotential ρ u ∧ wilsonPotential ρ u ≤ 2 := by
  have a := unitary_two_diagonal_re_bound (ρ u) (unitary u) 0
  have b := unitary_two_diagonal_re_bound (ρ u) (unitary u) 1
  simp only [wilsonPotential,Matrix.trace,Matrix.diag,Fin.sum_univ_two,Complex.add_re]
  constructor <;> linarith

end Foundations.Substitutions.Model
