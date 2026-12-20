/- Ravel Project, various models
The arithmetic growth exponent is the integral rank of the compatible
carrier. The first stable layer supplies its basis. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StableCarrier
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix Betti TraceComparison Spin CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime]
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "W" => eventualKernel A d
local notation "G" => Quad A ⧸ eventualKernel A d
local notation "R" => stableRead A d
local notation "S" => stableLayer A d 1

theorem stable_first (x : G) : x ∈ (S) ↔ p • x = 0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change p^1 • y = 0 at hy
    rw [pow_one] at hy
    rw [← map_nsmul,hy,map_zero]
  · obtain ⟨y,e⟩ := QuotientAddGroup.mk'_surjective (W) x
    change (R) y = x at e
    subst x
    intro zero
    have mem : p • y ∈ (W) := (stable_zero A d _).mp (by rw [map_nsmul,zero])
    obtain ⟨z,hz,eq⟩ := stable_division A d _ mem
    refine ⟨y-z,?_,by rw [map_sub,(stable_zero A d _).mpr hz,sub_zero]⟩
    change p^1 • (y-z) = 0
    rw [pow_one,smul_sub,eq,sub_self]

theorem stable_divisible (x : G) : ∃ y, p • y = x := by
  obtain ⟨z,e⟩ := QuotientAddGroup.mk'_surjective (W) x
  refine ⟨(R) (fun i => d.divide (z i)),?_⟩
  rw [← map_nsmul,show p • (fun i => d.divide (z i)) = z from funext fun i => d.right _]
  exact e

private theorem first_basis (M : Type*) [AddCommGroup M] [Module (ZMod p) M]
    [Finite M] (r : ℕ) (size : Nat.card M = p^r) :
    Nonempty (Module.Basis (Fin r) (ZMod p) M) := by
  classical
  let := Fintype.ofFinite M
  have dim : Module.finrank (ZMod p) M = r := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card] at size
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le size
  exact ⟨Module.finBasisOfFinrankEq (ZMod p) M dim⟩

private theorem lifted_basis (M : Type*) [AddCommGroup M] (T : AddSubgroup M)
    [Module (ZMod p) T] [Finite T] (r : ℕ) (size : Nat.card T = p^r)
    (dv : ∀ x : M, ∃ y, p • y = x) (first : ∀ x : M, x ∈ T ↔ p • x = 0) :
    Nonempty (Module.Basis (Fin r) O (Tate.ModuleAt p M)) := by
  classical
  obtain ⟨b⟩ := first_basis (p:=p) ↥T r size
  let roots : Fin r → M := fun i => (b i).val
  have eval (v : Fin r → ZMod p) :
      Tate.residueSum roots v = ((b.equivFun.symm v).val : M) := by
    rw [Module.Basis.equivFun_symm_apply]
    change _ = T.subtype (∑ i, v i • b i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (v i).val • b i = v i • b i := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]
    rw [← e,map_nsmul]
    rfl
  choose div right using dv
  refine ⟨Tate.basisOfDivision div right roots (fun i => (first _).mp
    (b i).property) ?_ ?_⟩
  · intro x hx
    refine ⟨b.equivFun ⟨x,(first x).mpr hx⟩,?_⟩
    rw [eval,LinearEquiv.symm_apply_apply]
  · intro v h
    rw [eval] at h
    apply b.equivFun.symm.injective
    rw [map_zero]
    exact Subtype.ext h

theorem stable_basis (r : ℕ) (size : Nat.card (S) = p^r) :
    Nonempty (Module.Basis (Fin r) O (StableTate A d)) := by
  classical
  have killed (z : (S)) : p • z = 0 :=
    Subtype.ext ((stable_first A d z.val).mp z.property)
  let : Module (ZMod p) ↥(S) := AddCommGroup.zmodModule killed
  have fin : Finite (S) := (quad_finite A d 1).image (R)
  exact lifted_basis (p:=p) (G) (S) r size (stable_divisible A d) (stable_first A d)

theorem carrier_rank :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ (r = 0 ∨ 3 ≤ r) ∧ r ≤ 15 ∧
      (∀ m ≥ M, ∀ k, lossCount A d m k = p^(r*k)) ∧
      (∀ k, Nat.card (stableLayer A d k) = p^(r*k)) ∧
      Nonempty (Module.Basis (Fin r) O (StableTate A d)) ∧
      Nonempty (Module.Basis (Fin r) O
        (Four O ⧸ (inside (deepAlgebra (integralDual d.basis (action A))
          (principalFrame A d.basis))).toSubmodule)) := by
  obtain ⟨M,r,hr,g⟩ := exact_growth A d
  obtain ⟨N,hN⟩ := largest_absorbed A d
  have count (k : ℕ) := (stable_card A d N hN (M+N) (by omega) k).trans (g _ (by omega) k)
  obtain ⟨b⟩ := stable_basis A d r (by simpa only [mul_one] using count 1)
  obtain ⟨_,alt,cap⟩ := exponent_balance A d M r g
  exact ⟨M,r,hr,alt,cap,g,count,⟨b⟩,⟨b.map (carrierQuotient A d).symm⟩⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
