import Mathlib

/-!
# Genuine inertness of a rational prime in `AdjoinRoot f`

`levelFamily'` (`Foundations/Spectral/GeneralHNF.lean`) labels its scalar
place `n0` as an *inert* prime via `PrimeIdealPlaceKey`'s `residueDegree :=
rank`, but nothing in the executable HNF-lattice machinery checks that label
against the ring's actual arithmetic. This file supplies the missing real
number-theoretic fact: if `f mod p` is irreducible over `ZMod p`, then `p` is
genuinely inert in `AdjoinRoot f` -- `AdjoinRoot f ⧸ (p)` is a field, via the
natural surjection `AdjoinRoot f →+* AdjoinRoot (f mod p)` and identifying its
kernel as exactly `(p)`. No `IsDedekindDomain`/`KummerDedekind`/conductor
machinery is needed: `AdjoinRoot f` (not the full ring of integers) is
*exactly* `ℤ[X]/(f)`, so this is elementary quotient-ring algebra.
-/

open Polynomial

namespace Foundations
namespace Spectral

variable (f : Polynomial ℤ) (p : ℕ) [Fact p.Prime]

/-- The natural reduction map `AdjoinRoot f →+* AdjoinRoot (f mod p)`. -/
noncomputable def adjoinRootReductionMap :
    AdjoinRoot f →+* AdjoinRoot (f.map (Int.castRingHom (ZMod p))) :=
  AdjoinRoot.map (Int.castRingHom (ZMod p)) f (f.map (Int.castRingHom (ZMod p))) dvd_rfl

theorem adjoinRootReductionMap_natural (h : Polynomial ℤ) :
    adjoinRootReductionMap f p (AdjoinRoot.mk f h) =
      AdjoinRoot.mk (f.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))) := by
  induction h using Polynomial.induction_on with
  | C a => simp [adjoinRootReductionMap, AdjoinRoot.mk_C, AdjoinRoot.map_of]
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a _ =>
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_mul, map_pow, adjoinRootReductionMap, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.map_of, AdjoinRoot.map_root]

theorem adjoinRootReductionMap_surjective : Function.Surjective (adjoinRootReductionMap f p) := by
  intro y
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  obtain ⟨h, hh⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective g
  exact ⟨AdjoinRoot.mk f h, by rw [adjoinRootReductionMap_natural, hh]⟩

/-- **The kernel of the reduction map is exactly the ideal `(p)`.** The real
content: `h ↦ h mod p` vanishing in `AdjoinRoot (f mod p)` means `f mod p`
divides `h mod p`, whose integer lift differs from `h` by a multiple of `f`
plus a polynomial with every coefficient divisible by `p`. -/
theorem adjoinRootReductionMap_ker :
    RingHom.ker (adjoinRootReductionMap f p) = Ideal.span {((p : ℤ) : AdjoinRoot f)} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [RingHom.mem_ker, adjoinRootReductionMap_natural, AdjoinRoot.mk_eq_zero] at hx
    obtain ⟨k', hk'⟩ := hx
    obtain ⟨k, hk⟩ :=
      Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective k'
    have hdvd : (p : Polynomial ℤ) ∣ (h - f * k) := by
      rw [show ((p : Polynomial ℤ)) = Polynomial.C ((p : ℤ)) from (C_eq_intCast (p : ℤ)).symm,
        Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have hzero : (h - f * k).map (Int.castRingHom (ZMod p)) = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hk, ← hk', sub_self]
      have hcoeff := congrArg (fun q => Polynomial.coeff q i) hzero
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
      rw [Int.coe_castRingHom] at hcoeff
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcoeff
    obtain ⟨m, hm⟩ := hdvd
    have hheq : h = f * k + (p : Polynomial ℤ) * m := by rw [← hm]; ring
    rw [hheq, map_add]
    have h1 : AdjoinRoot.mk f (f * k) = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_mul_right f k)
    rw [h1, zero_add, map_mul]
    have h2 : AdjoinRoot.mk f (p : Polynomial ℤ) = ((p : ℤ) : AdjoinRoot f) := by
      rw [show ((p : Polynomial ℤ)) = Polynomial.C ((p : ℤ)) from (C_eq_intCast (p : ℤ)).symm,
        AdjoinRoot.mk_C]
      exact eq_intCast (AdjoinRoot.of f) (p : ℤ)
    rw [h2]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, RingHom.mem_ker]
    show adjoinRootReductionMap f p ((AdjoinRoot.of f) (p : ℤ)) = 0
    unfold adjoinRootReductionMap
    rw [AdjoinRoot.map_of]
    simp

/-- **The genuine ring isomorphism `AdjoinRoot f ⧸ (p) ≃+* AdjoinRoot (f mod p)`.** -/
noncomputable def adjoinRootQuotientEquiv :
    AdjoinRoot f ⧸ Ideal.span {((p : ℤ) : AdjoinRoot f)} ≃+*
      AdjoinRoot (f.map (Int.castRingHom (ZMod p))) :=
  (Ideal.quotEquivOfEq (adjoinRootReductionMap_ker f p)).symm.trans
    (RingHom.quotientKerEquivOfSurjective (adjoinRootReductionMap_surjective f p))

/-- **The real inertness theorem.** If `f mod p` is irreducible over `ZMod p`
(a genuine, checkable number-theoretic fact about `p`, not asserted), `p` is
genuinely inert in `AdjoinRoot f`: the quotient `AdjoinRoot f ⧸ (p)` really is
a field, not merely a numerically self-consistent label. -/
theorem adjoinRoot_isField_of_irreducible
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    IsField (AdjoinRoot f ⧸ Ideal.span {((p : ℤ) : AdjoinRoot f)}) := by
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  exact MulEquiv.isField (Field.toIsField _) (adjoinRootQuotientEquiv f p).toMulEquiv

theorem span_p_isMaximal_of_irreducible
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    (Ideal.span {((p : ℤ) : AdjoinRoot f)}).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _ (adjoinRoot_isField_of_irreducible f p hirr)

end Spectral
end Foundations
