/- Ravel Project, various models
An additive map from the entire Tate module or a geometric orbit
quotient to an integral letter lattice vanishes, without continuity. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CarrierCollision
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

theorem divisible_integral_zero {G I : Type*} [AddCommGroup G] (q : ℕ) (hq : 1 < q)
    (sur : Function.Surjective (fun x : G => q • x)) (f : G →+ (I → ℤ)) :
    f = 0 := by
  have all (k : ℕ) (x : G) : ∃ y, q^k • y = x := by
    induction k generalizing x with
    | zero => exact ⟨x,by simp⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := sur x
      obtain ⟨y,hy⟩ := ih z
      exact ⟨y,by rw [pow_succ',mul_smul,hy];exact hz⟩
  ext x i
  change f x i = 0
  by_contra ne
  let k := (f x i).natAbs
  obtain ⟨y,hy⟩ := all k x
  have h : (q^k : ℕ) ∣ k := by
    change q^k ∣ (f x i).natAbs
    have e := congrArg (fun g : I → ℤ => g i) (map_nsmul f (q^k) y)
    change f (q^k • y) i = (q^k • f y) i at e
    rw [hy,Pi.smul_apply,nsmul_eq_mul] at e
    rw [e,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  exact (k.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hq k)).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) h)

variable {p : ℕ} [Fact p.Prime]
theorem adic_integral_zero {G I : Type*} [AddCommGroup G] [Module ℤ_[p] G]
    (f : G →+ (I → ℤ)) : f = 0 := by
  have hp : ‖(-(p : ℤ_[p]))‖ < 1 := by
    rw [norm_neg]
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ < 1
    simpa using Padic.norm_p_lt_one (p := p)
  have hu : IsUnit (((p+1 : ℕ) : ℤ_[p])) := by
    simpa [add_comm] using isUnit_one_sub_of_norm_lt_one hp
  apply divisible_integral_zero (p+1) (by have := (Fact.out : p.Prime).pos; omega) _ f
  obtain ⟨u,e⟩ := hu
  intro x
  refine ⟨(↑(u⁻¹) : ℤ_[p]) • x,?_⟩
  change (p+1) • ((↑(u⁻¹) : ℤ_[p]) • x) = x
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p],← e,← mul_smul,Units.mul_inv,one_smul]

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
theorem thread_integral_zero {n : ℕ} (f : (Index → Integral A p) →+ (Fin n → ℤ)) :
    f = 0 := adic_integral_zero (p := p) f

theorem quotient_integral_zero {n : ℕ} (H : Subgroup Galois) (m : ℕ)
    (f : orbitQuotient A d.basis H m →+ (Fin n → ℤ)) : f = 0 := by
  apply divisible_integral_zero p (Fact.out : p.Prime).one_lt _ f
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (orbitKernel A d.basis H m) x
  let z : Quad A := fun i => d.divide (y i)
  have e : p • z = y := funext fun i => d.right (y i)
  refine ⟨projectOrbit A d.basis H m z,?_⟩
  change p • projectOrbit A d.basis H m z = _
  rw [← map_nsmul,e]
  rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
