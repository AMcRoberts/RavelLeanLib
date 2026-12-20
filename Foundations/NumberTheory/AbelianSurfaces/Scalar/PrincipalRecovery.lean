/- Ravel Project, various models
Uniformity over every finite-index subgroup via the second principal
congruence subgroup. Division takes place only in the rational algebra. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PisotAction
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti IsLocalRing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "O" => ℤ_[p]
local notation "K" => ℚ_[p]

def integralCast (p : ℕ) [Fact p.Prime] : Four ℤ_[p] →ₐ[ℤ_[p]] Four ℚ_[p] where
  __ := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix
  commutes' a := by
    ext i j
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one,h]

def inside (D : Subalgebra K (Four K)) :=
  (D.restrictScalars O).comap (integralCast p)

theorem inside_cancel (D : Subalgebra K (Four K)) (X : Four O) (n : ℕ)
    (h : (p : O)^n • X ∈ inside D) : X ∈ inside D := by
  change integralCast p _ ∈ D at h
  rw [map_smul,← IsScalarTower.algebraMap_smul K ((p : O)^n),map_pow,map_natCast] at h
  have nz : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  change integralCast p X ∈ D.toSubmodule
  simpa only [inv_smul_smul₀ (pow_ne_zero n nz)] using D.toSubmodule.smul_mem (((p : K)^n)⁻¹) h

theorem recover_mod (X : Four O) (S : Subalgebra O (Four O))
    (near : ∃ Y ∈ S, ∃ Z ∈ Algebra.adjoin O ({X} : Set (Four O)), X = Y + (p : O) • Z) :
    X ∈ S := by
  let R := Algebra.adjoin O ({X} : Set (Four O))
  have approx : ∀ M ∈ R, ∃ Y ∈ S, ∃ Z ∈ R, M = Y + (p : O) • Z := by
    intro M hM
    induction hM using Algebra.adjoin_induction with
    | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact near
    | algebraMap a => exact ⟨_,S.algebraMap_mem a,0,R.zero_mem,by simp⟩
    | add x y _ _ a b =>
      obtain ⟨u,hu,v,hv,rfl⟩ := a
      obtain ⟨w,hw,z,hz,rfl⟩ := b
      exact ⟨_,S.add_mem hu hw,_,R.add_mem hv hz,by rw [smul_add]; abel⟩
    | mul x y hx hy a b =>
      obtain ⟨u,hu,v,hv,ex⟩ := a
      obtain ⟨w,hw,z,hz,ey⟩ := b
      have ur : u ∈ R := by
        have t := R.sub_mem hx (R.toSubmodule.smul_mem (p : O) hv)
        rwa [ex,add_sub_cancel_right] at t
      refine ⟨_,S.mul_mem hu hw,_,R.add_mem (R.mul_mem ur hz) (R.mul_mem hv hy),?_⟩
      rw [ex,add_mul,smul_mul_assoc,smul_add,← add_assoc,ey,mul_add,mul_smul_comm]
  have le : R.toSubmodule ≤ S.toSubmodule ⊔ maximalIdeal O • R.toSubmodule := by
    intro M hm
    obtain ⟨Y,hy,Z,hz,e⟩ := approx M hm
    exact Submodule.mem_sup.mpr ⟨Y,hy,_,Submodule.smul_mem_smul
      (show (p : O) ∈ maximalIdeal O by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl)
      hz,e.symm⟩
  exact Submodule.le_of_le_smul_of_le_jacobson_bot
    (IsNoetherian.noetherian R.toSubmodule) (maximalIdeal_le_jacobson _) le
    (Algebra.subset_adjoin (Set.mem_singleton X))

theorem power_remainder (X : Four O) (m : ℕ) :
    ∃ Y ∈ Algebra.adjoin O ({X} : Set (Four O)),
      (1 + (p : O)^2 • X)^m = 1 + (p : O)^2 • ((m : O) • X + (p : O)^2 • Y) := by
  let R := Algebra.adjoin O ({X} : Set (Four O))
  have x : X ∈ R := Algebra.subset_adjoin (Set.mem_singleton X)
  induction m with
  | zero => exact ⟨0,R.zero_mem,by simp⟩
  | succ m ih =>
    obtain ⟨Y,hY,h⟩ := ih
    let B := (m : O) • X + (p : O)^2 • Y
    have hb : B ∈ R := R.add_mem (R.toSubmodule.smul_mem _ x) (R.toSubmodule.smul_mem _ hY)
    refine ⟨Y + B * X,R.add_mem hY (R.mul_mem hb x),?_⟩
    rw [pow_succ,h,Nat.cast_succ,add_smul,one_smul]
    change (1 + (p : O)^2 • B) * _ = _
    rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm]
    unfold B
    simp only [smul_add]
    abel

theorem prime_recovery (D : Subalgebra K (Four K)) (X : Four O)
    (l : ℕ) (hl : l.Prime) (h : (1 + (p : O)^2 • X)^l ∈ inside D) :
    X ∈ inside D := by
  let R := Algebra.adjoin O ({X} : Set (Four O))
  obtain ⟨Y,hY,e⟩ := power_remainder X l
  rw [e] at h
  have a : (l : O) • X + (p : O)^2 • Y ∈ inside D := by
    apply inside_cancel D _ 2
    simpa only [add_sub_cancel_left] using (inside D).sub_mem h (inside D).one_mem
  apply recover_mod
  by_cases eq : l = p
  · subst l
    have t : X + (p : O) • Y ∈ inside D := by
      apply inside_cancel D _ 1
      rwa [pow_one,smul_add,smul_smul,← pow_two]
    exact ⟨_,t,-Y,R.neg_mem hY,by rw [smul_neg]; abel⟩
  have cop : IsCoprime (l : O) (p : O) := by
    simpa only [map_natCast] using IsCoprime.map
      (Nat.Coprime.isCoprime ((Nat.coprime_primes hl (Fact.out : p.Prime)).mpr eq)) (Int.castRingHom O)
  obtain ⟨u,v,uv⟩ := cop
  have x : X ∈ R := Algebra.subset_adjoin (Set.mem_singleton X)
  refine ⟨_,(inside D).toSubmodule.smul_mem u a,v • X - (u*(p : O)) • Y,
    R.sub_mem (R.toSubmodule.smul_mem _ x) (R.toSubmodule.smul_mem _ hY),?_⟩
  rw [smul_add,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul,
    show (p : O)*(u*p) = u*p^2 by ring,mul_comm (p : O) v]
  have z := congrArg (fun c : O => c • X) uv
  simp only [add_smul,one_smul] at z
  calc
    X = _ := z.symm
    _ = _ := by abel

theorem recover_power (D : Subalgebra K (Four K)) (m : ℕ) (nz : m ≠ 0)
    (X : Four O) (h : (1 + (p : O)^2 • X)^m ∈ inside D) : 1 + (p : O)^2 • X ∈ inside D := by
  induction m using Nat.recOnMul generalizing X with
  | zero => exact (nz rfl).elim
  | one => rwa [pow_one] at h
  | prime l hl =>
    exact (inside D).add_mem (inside D).one_mem
      ((inside D).toSubmodule.smul_mem _ (prime_recovery D X l hl h))
  | mul a b ia ib =>
    obtain ⟨Y,_,e⟩ := power_remainder X a
    apply ia (left_ne_zero_of_mul nz) X
    rw [pow_mul,e] at h
    rw [e]
    exact ib (right_ne_zero_of_mul nz) _ h
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
