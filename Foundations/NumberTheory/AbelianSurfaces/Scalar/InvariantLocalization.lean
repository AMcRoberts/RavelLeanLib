/- Ravel Project, various models
Invariant sections on principal overlaps. Clearing a common denominator
uses finiteness, never division by the order of the group. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ReverseSquares
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
variable {G R S : Type} [Group G] [Finite G] [CommRing R] [CommRing S]
  [MulSemiringAction G R] [MulSemiringAction G S] [Algebra R S]
  (r : FixedPoints.subring R G) [IsLocalization.Away r.val S]
  (equiv : ∀ (g : G) (x : R), g • algebraMap R S x = algebraMap R S (g • x))

def fixedRestriction (S : Type) [CommRing S] [MulSemiringAction G S] [Algebra R S]
    (e : ∀ (g : G) (x : R), g • algebraMap R S x = algebraMap R S (g • x)) :
    FixedPoints.subring R G →+* FixedPoints.subring S G :=
  ((algebraMap R S).comp (FixedPoints.subring R G).subtype).codRestrict _
    (fun a g => (e g a.val).trans (congrArg (algebraMap R S) (a.property g)))

include equiv in
theorem clear_fixed (s : FixedPoints.subring S G) :
    ∃ (n : ℕ) (a : FixedPoints.subring R G),
      s.val * (algebraMap R S r.val)^n = algebraMap R S a.val := by
  obtain ⟨m,b,hb⟩ := IsLocalization.Away.surj r.val s.val
  have rel (g : G) : algebraMap R S (g • b) = algebraMap R S b := by
    rw [← equiv,← hb,smul_mul',smul_pow',s.property g,equiv,r.property g]
  choose k hk using fun g => IsLocalization.Away.exists_of_eq r.val (rel g)
  let := Fintype.ofFinite G
  let N := Finset.univ.sup k
  have fixed (g : G) : g • (r.val^N * b) = r.val^N * b := by
    rw [smul_mul',smul_pow',r.property g]
    have le : k g ≤ N := Finset.le_sup (f := k) (Finset.mem_univ g)
    rw [show N = N - k g + k g from (Nat.sub_add_cancel le).symm,pow_add,mul_assoc,hk,
      mul_assoc]
  exact ⟨m+N,⟨_,fixed⟩,by
    change _ = algebraMap R S (r.val^N * b)
    rw [pow_add,← mul_assoc,hb,map_mul,map_pow,mul_comm]⟩

theorem invariant_localization :
    letI := (fixedRestriction S equiv).toAlgebra
    IsLocalization.Away r (FixedPoints.subring S G) := by
  let := (fixedRestriction S equiv).toAlgebra
  apply IsLocalization.Away.mk
  · have unit : IsUnit (algebraMap R S r.val) := IsLocalization.Away.algebraMap_isUnit _
    obtain ⟨y,hy⟩ := unit.exists_right_inv
    have fx (g : G) : g • y = y := by
      apply unit.mul_right_inj.mp
      have a := congrArg (fun t : S => g • t) hy
      change g • (algebraMap R S r.val * y) = g • (1 : S) at a
      rw [smul_mul',equiv,r.property g,smul_one] at a
      exact a.trans hy.symm
    exact IsUnit.of_mul_eq_one ⟨y,fx⟩ (Subtype.ext hy)
  · intro s
    obtain ⟨n,a,h⟩ := clear_fixed r equiv s
    exact ⟨n,a,Subtype.ext h⟩
  · intro a b h
    have e : algebraMap R S a.val = algebraMap R S b.val := congrArg Subtype.val h
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq r.val e
    exact ⟨n,Subtype.ext hn⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
