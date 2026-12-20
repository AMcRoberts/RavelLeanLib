/- Ravel Project, various models
Count arithmetic kernels directly from the reduced saturated image.
Exponents one and two are impossible, including at p = 2. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StableBalance
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "R" => integralDual d.basis (action A)
local notation "S" => readable (R) (H)
local notation "P" => matrixPoints A d.basis

theorem scalar_line : p ≤ Nat.card (S) := by
  have one : (1 : Four (ZMod p)) ∈ (S) := (S).one_mem
  let f : ZMod p → (S) := fun x => ⟨x.val • (1 : Four (ZMod p)),
    (S).toAddSubgroup.nsmul_mem one _⟩
  have inj : Function.Injective f := by
    intro x y e
    let i : Index := Sum.inl 0
    have z : (x.val • (1 : Four (ZMod p))) i i = (y.val • (1 : Four (ZMod p))) i i :=
      congrArg (fun M : (S) => M.val i i) e
    simpa [nsmul_eq_mul] using z
  simpa using Nat.card_le_card_of_injective f inj

theorem exponent_balance (M r : ℕ) (g : ∀ m ≥ M, ∀ k, lossCount A d m k = p^(r*k)) :
    p^r * Nat.card (S) = p^16 ∧ (r = 0 ∨ 3 ≤ r) ∧ r ≤ 15 := by
  obtain ⟨N,hN⟩ := largest_absorbed A d
  have b := stable_balance A d
  rw [stable_card A d N hN (M+N) (by omega),g _ (by omega),mul_one] at b
  refine ⟨b,three_or_zero A d M r g,?_⟩
  have t := (Nat.mul_le_mul_left (p^r) (scalar_line A d)).trans_eq b
  rw [← pow_succ, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at t
  omega

local notation "L" => principalField A d.basis
theorem arithmetic_exponent (sc : scalarEndomorphisms A) :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧
      (p^r * Nat.card (S) = p^16 ∧ (r = 0 ∨ 3 ≤ r) ∧ r ≤ 15) ∧
      ∀ m ≥ M, ∀ k, Nat.card {x : orbitQuotient A d.basis (L).fixingSubgroup (m+k) //
        ∀ f : principalModel A d (m+k) ⟶ principalModel A d m, ∀ [IsMonHom f],
          arithRead A d (L) f x = 0} = p^(r*k) := by
  obtain ⟨M,r,hr,c⟩ := exact_growth A d
  obtain ⟨N,s,hs,a⟩ := arithmetic_growth A d (L) (principal_group A d.basis) sc
  have e : s = r := by
    have t := a (M+N) (by omega) 1
    have q : Nat.card (omitted A d (L).fixingSubgroup (M+N) 1) = p^(s*1) := by
      refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_)) t
      intro x
      constructor
      · intro hx f _
        exact read_contains A d _ (principal_group A d.basis) sc _ _ (compareMap A d (L) f) hx
      · intro all
        obtain ⟨f,i,ef⟩ := arithmetic_minimum A d (L) (principal_group A d.basis) (M+N) 1
        rw [← ef]
        exact all f
    rw [principal_group] at q
    have z := q.symm.trans (c (M+N) (by omega) 1)
    rw [mul_one,mul_one] at z
    exact (pow_right_strictMono₀ (Fact.out : p.Prime).one_lt).injective z
  subst s
  exact ⟨N,r,hr,exponent_balance A d M r c,a⟩
theorem cubic_kernel_iff (B : IntermediateField ℚ Closure) (eq : B.fixingSubgroup = principalFrame A d.basis) (sc : scalarEndomorphisms A)
    (k : ℕ) (hk : 0 < k) :
    uniformFrames A d.basis ↔ ∃ m : ℕ, ∃ f : (arithObject A d B) (m+k) ⟶ (arithObject A d B) m, ∃ _ : IsMonHom f,
      Finite (arithRead A d B f).ker ∧ Nat.card (arithRead A d B f).ker < p^(3*k) := by
  constructor
  · intro h
    obtain ⟨M,r,hr,c⟩ := exact_growth A d
    obtain ⟨f,i,e⟩ := arithmetic_minimum A d B eq M k
    refine ⟨M,f,i,?_⟩
    rw [e,eq]
    refine ⟨lost_finite A d M k,?_⟩
    change lossCount A d M k < _
    rw [c M le_rfl k,hr.mpr h,zero_mul,pow_zero]
    exact one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  · rintro ⟨m,f,i,fin,lt⟩
    by_contra h
    have sub : omitted A d B.fixingSubgroup m k ≤ (arithRead A d B f).ker :=
      read_contains A d B.fixingSubgroup eq sc m k (compareMap A d B f)
    have small := lt_of_le_of_lt (Nat.card_le_card_of_injective
      (Set.inclusion sub) (Set.inclusion_injective sub)) lt
    change Nat.card (omitted A d B.fixingSubgroup m k) < p^(3*k) at small
    rw [eq] at small
    exact (three_floor A d h m k).not_gt small
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
