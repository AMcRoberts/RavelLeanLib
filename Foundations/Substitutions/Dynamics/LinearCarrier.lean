import Foundations.Substitutions.Dynamics.PisotResolution
import Foundations.Substitutions.Dynamics.PisotCarrier

/-! The Linear Carrier Principle, for every incidence matrix.

If the determinant is nonzero there is no real trap. If it is zero, an integer
kernel vector of the incidence matrix has length zero. The principle only asks for
some carrier: it says nothing about the holonomy of a given trap. -/

namespace PisotSpec.LinearCarrier

open Matrix Subst

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- A singular incidence matrix has a carrier, with or without a trap. -/
theorem carrier_of_singular (hβ : β ≠ 0) (lengths : σ.LengthVec β ℓ) (det : σ.mat.det = 0) :
    HasCarrier ℓ := by
  obtain ⟨δ,nonzero,kernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  refine ⟨δ,nonzero,?_⟩
  have h : β * ∑ b, ℓ b * (δ b : ℝ) = 0 := by
    calc
      _ = ∑ b, (∑ a, ℓ a * (σ.mat a b : ℝ)) * (δ b : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [← lengths.2 b]; ring
      _ = ∑ a, ℓ a * ((∑ b, σ.mat a b * δ b : ℤ) : ℝ) := by
        push_cast
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun a _ => by
        rw [show ∑ b, σ.mat a b * δ b = 0 from congrFun kernel a, Int.cast_zero, mul_zero]
  exact (mul_eq_zero.mp h).resolve_left hβ

/-- A real trap forces the incidence matrix to be singular. -/
theorem singular_of_trap (trap : σ.HasRealTrap) : σ.mat.det = 0 := by
  by_contra det
  have keep := trap
  obtain ⟨β,ℓ,pisot,_⟩ := trap
  exact Resolution.pisot_conjecture n σ ⟨det,β,pisot⟩ keep

theorem linearCarrierPrinciple : LinearCarrierPrinciple := by
  intro n σ β ℓ pisot lengths trap
  exact carrier_of_singular (zero_lt_one.trans pisot.2.1).ne' lengths
    (singular_of_trap ⟨β,ℓ,pisot,lengths,trap⟩)

end PisotSpec.LinearCarrier
