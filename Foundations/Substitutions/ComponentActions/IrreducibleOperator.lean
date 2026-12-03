import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-! The rational operator part of the component argument. This file neither
assumes nor asserts that every geometric multiplicity obstruction supplies a
nonzero vector in an observation kernel. -/
namespace Foundations.Substitutions.ComponentActions
open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem restricted_polynomial_action (f : Module.End K V)
    (W : Submodule K V) (stable : ∀ x ∈ W, f x ∈ W)
    (p : K[X]) (x : W) :
    ((aeval (f.restrict stable) p) x : V) = (aeval f p) (x : V) := by
  have powers : ∀ n : ℕ, (((f.restrict stable) ^ n) x : V) = (f ^ n) (x : V) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply]
      change f (((f.restrict stable) ^ n) x : V) = f ((f ^ n) (x : V))
      rw [ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add]
      rw [hp, hq]
  | monomial n c =>
      simp only [aeval_monomial, Module.End.mul_apply]
      change c • (((f.restrict stable) ^ n) x : V) = c • ((f ^ n) (x : V))
      rw [powers]

/-- No proper rational component exists when the full operator polynomial
is irreducible. This applies to every realization of that operator. -/
theorem invariant_subspace_trivial_of_irreducible_charpoly
    (f : Module.End K V) (irreducible : Irreducible f.charpoly)
    (W : Submodule K V) (stable : ∀ x ∈ W, f x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases top : W = ⊤
  · exact Or.inr top
  left
  let g : Module.End K W := f.restrict stable
  have degree_lt : g.charpoly.natDegree < f.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree, LinearMap.charpoly_natDegree]
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr top)
    simpa using h
  have coprime : IsCoprime f.charpoly g.charpoly :=
    irreducible.coprime_iff_not_dvd.mpr (fun dvd =>
      (not_le_of_gt degree_lt) (Polynomial.natDegree_le_of_dvd dvd g.charpoly_monic.ne_zero))
  have annihilates : aeval g f.charpoly = 0 := by
    ext x
    change ((aeval (f.restrict stable) f.charpoly) x : V) = 0
    rw [restricted_polynomial_action, f.aeval_self_charpoly]
    rfl
  obtain ⟨a,b,bezout⟩ := coprime
  apply le_antisymm
  · intro x hx
    let y : W := ⟨x,hx⟩
    have zero : y = 0 := by
      have h := congrArg (fun p : K[X] => (aeval g p) y) bezout
      simpa [annihilates, g.aeval_self_charpoly] using h.symm
    change x = 0
    exact congrArg Subtype.val zero
  · exact bot_le

/-- A nonzero observation intertwining the full operator has no hidden
rational directions under an irreducible characteristic polynomial. -/
theorem intertwiner_injective_of_irreducible_charpoly
    {U : Type*} [AddCommGroup U] [Module K U]
    (f : Module.End K V) (g : Module.End K U)
    (observe : V →ₗ[K] U) (nonzero : observe ≠ 0)
    (commutes : ∀ x, observe (f x) = g (observe x))
    (irreducible : Irreducible f.charpoly) : Function.Injective observe := by
  have stable : ∀ x ∈ LinearMap.ker observe, f x ∈ LinearMap.ker observe := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [commutes, hx, map_zero]
  rcases invariant_subspace_trivial_of_irreducible_charpoly f irreducible
      (LinearMap.ker observe) stable with bot | top
  · exact LinearMap.ker_eq_bot.mp bot
  · exfalso
    apply nonzero
    ext x
    have hx : x ∈ LinearMap.ker observe := top ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp hx

#print axioms invariant_subspace_trivial_of_irreducible_charpoly
#print axioms intertwiner_injective_of_irreducible_charpoly
end Foundations.Substitutions.ComponentActions
