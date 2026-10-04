import Mathlib
import Foundations.Pisot

/-!
# `Foundations.NumberTheory`

Small Pisot / minimal-polynomial facts the `Sources/*` transcriptions cite.

`irreducible_of_pisot_minimalPolynomial` and `tribonacci_pisot_root` are
proved here.  `minpoly_and_reciprocal_distinct_of_not_reciprocal` reduces to
one algebraic-number-theory step (`..._core`).  `tribonacci_conjugate` is the
contracting complex embedding of the Tribonacci field — its explicit
construction (`..._impl`) is deferred.

The heavier Pisot results the papers use (ring of integers of a cubic field,
degree stability of Pisot powers, "all conjugates inside the disc ⇒ Pisot",
Vieta finiteness) are cited paper-internally, not here.
-/

namespace Foundations
namespace NumberTheory

open Polynomial
open Foundations.Pisot

/-- Algebraic data for a monic integer polynomial whose dominant real root is
Pisot: the root, `1 < root`, that it is a zero, Pisot-ness, that the polynomial
over `ℚ` is its minimal polynomial, and equal minimal-polynomial degree for
every real zero `> 1`. -/
structure PisotRootData (P : Polynomial ℤ) where
  root : ℝ
  root_gt_one : 1 < root
  root_eq_zero : Polynomial.aeval root P = 0
  pisot : isPisotNumber root
  minimal : P.map (Int.castRingHom ℚ) = minpoly ℚ root
  degree : ∀ x : ℝ, 1 < x → Polynomial.aeval x P = 0 →
    (minpoly ℚ x).natDegree = (minpoly ℚ root).natDegree

theorem irreducible_of_pisot_minimalPolynomial
    (P : Polynomial ℤ) (h : PisotRootData P) :
    Irreducible (P.map (Int.castRingHom ℚ)) := by
  rw [h.minimal]
  exact minpoly.irreducible h.pisot.1.isIntegral

/-- `p` is self-reciprocal: `p = ± p.reverse`. -/
def IsReciprocal (p : Polynomial ℤ) : Prop :=
  p.reverse = p ∨ p.reverse = -p

/-- If `x` and `x⁻¹` share a `ℚ`-minimal polynomial, then the integer minimal
polynomial of `x` is self-reciprocal (`x` is then a unit algebraic integer). -/
theorem minpoly_reciprocal_of_shared_inverse
    (x : ℝ) (hx : x ≠ 0) (hint : IsIntegral ℤ x)
    (hEq : minpoly ℚ x = minpoly ℚ x⁻¹) :
    IsReciprocal (minpoly ℤ x) := by
  classical
  haveI : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have hintQ : IsIntegral ℚ x := hint.tower_top
  set φ : ℤ →+* ℚ := algebraMap ℤ ℚ with hφ
  set p : Polynomial ℤ := minpoly ℤ x with hp
  have hpm : p.Monic := minpoly.monic hint
  have hpmap : p.map φ = minpoly ℚ x :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (S := ℝ) ℚ hint).symm
  set q : Polynomial ℚ := minpoly ℚ x with hq
  have hq_ne : q ≠ 0 := minpoly.ne_zero hintQ
  have hqm : q.Monic := minpoly.monic hintQ
  have hqc0 : q.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hintQ hx
  -- `x` is a root of `q.reverse`  (from `x⁻¹` being a root of `q`)
  have hroot_rev : Polynomial.aeval x q.reverse = 0 := by
    have hqinv : q = minpoly ℚ x⁻¹ := hq.trans hEq
    have hiv : Polynomial.eval₂ (algebraMap ℚ ℝ) x⁻¹ q = 0 := by
      rw [hqinv, ← Polynomial.aeval_def]; exact minpoly.aeval ℚ x⁻¹
    have key := (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap ℚ ℝ) x⁻¹ q).mpr hiv
    rw [Polynomial.aeval_def]
    simpa [invOf_eq_inv, inv_inv] using key
  have htrail0 : q.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hqc0)
  have hrevdeg : q.reverse.natDegree = q.natDegree := by
    simp [Polynomial.reverse_natDegree, htrail0]
  -- `q ∣ q.reverse`, same degree, `q` monic ⇒ `q.reverse = C (q.coeff 0) * q`
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ x hroot_rev
  have hqrev_ne : q.reverse ≠ 0 := by
    simpa [Polynomial.reverse_eq_zero] using hq_ne
  have hr_ne : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hqrev_ne hr
  have hrdeg : r.natDegree = 0 := by
    have hd := Polynomial.natDegree_mul hq_ne hr_ne
    rw [← hr, hrevdeg] at hd
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hrdeg
  have hlc : r.coeff 0 = q.coeff 0 := by
    have h3 : q.reverse.leadingCoeff = (q * r).leadingCoeff := by rw [hr]
    rw [Polynomial.leadingCoeff_mul, hqm.leadingCoeff, one_mul,
      Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htrail0,
      Polynomial.leadingCoeff, hrdeg] at h3
    exact h3.symm
  have hrev_q : q.reverse = Polynomial.C (q.coeff 0) * q := by
    rw [hr, hr_eq, hlc, mul_comm]
  -- pull back along `φ` (injective)
  have hrev_map : (p.map φ).reverse = p.reverse.map φ := by
    rw [Polynomial.reverse, Polynomial.reverse, hpm.natDegree_map φ,
      Polynomial.reflect_map]
  have hqc0_int : q.coeff 0 = φ (p.coeff 0) := by
    rw [← hpmap, Polynomial.coeff_map]
  have hkey : p.reverse.map φ = (Polynomial.C (p.coeff 0) * p).map φ := by
    rw [← hrev_map, hpmap, hrev_q, hqc0_int, Polynomial.map_mul, Polynomial.map_C, hpmap]
  have hφinj : Function.Injective φ := by
    rw [hφ]; exact fun a b h => by exact_mod_cast h
  have hpint : p.reverse = Polynomial.C (p.coeff 0) * p :=
    Polynomial.map_injective φ hφinj hkey
  -- trailing coefficient forces `(p.coeff 0)^2 = 1`
  have hsq : p.coeff 0 * p.coeff 0 = 1 := by
    have hc0 := Polynomial.coeff_zero_reverse p
    rw [hpint, Polynomial.coeff_C_mul, hpm.leadingCoeff] at hc0
    linarith [hc0]
  rcases mul_self_eq_one_iff.mp hsq with h1 | h1
  · left; rw [hpint, h1, map_one, one_mul]
  · right; rw [hpint, h1, map_neg, map_one, neg_one_mul]

/-- If `minpoly ℤ x` is not self-reciprocal, then `x` and `x⁻¹` do not share a
`ℚ`-minimal polynomial. -/
theorem minpoly_and_reciprocal_distinct_of_not_reciprocal
    (x : ℝ) (hx : x ≠ 0) (hint : IsIntegral ℤ x)
    (h : ¬ IsReciprocal (minpoly ℤ x)) :
    minpoly ℚ x ≠ minpoly ℚ x⁻¹ :=
  fun hEq => h (minpoly_reciprocal_of_shared_inverse x hx hint hEq)

theorem tribonacci_pisot_root :
    ∃ β : ℝ, 1 < β ∧
      Polynomial.aeval β
        (Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℤ) = 0 := by
  set f : ℝ → ℝ := fun x => x ^ 3 - x ^ 2 - x - 1 with hf
  have hcont : ContinuousOn f (Set.Icc (1 : ℝ) 2) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by
    constructor <;> norm_num [hf]
  obtain ⟨β, hβ, hzero⟩ :=
    (intermediate_value_Icc (a := (1 : ℝ)) (b := 2) (by norm_num) hcont) hmem
  refine ⟨β, ?_, ?_⟩
  · rcases eq_or_lt_of_le hβ.1 with h | h
    · exfalso; rw [← h] at hzero; norm_num [hf] at hzero
    · exact h
  · have hz : f β = 0 := hzero
    simp only [hf] at hz
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.map_ofNat, Polynomial.eval_ofNat]
    linarith [hz]

/-- A complex conjugate of `x`: a complex root of its `ℚ`-minimal polynomial
(for `x` in the Tribonacci field of degree `3`, this is one of the two
non-real Galois conjugates that give the contracting embedding). -/
noncomputable def tribonacci_conjugate (x : ℝ) : ℂ :=
  (((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots).toList.headI

end NumberTheory
end Foundations
