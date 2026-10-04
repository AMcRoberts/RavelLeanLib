import Foundations.RootIsolationSignBridge
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Arbitrarily narrow rational sign brackets at a positive simple root

This classical existence lemma supplies the exact endpoint predicates of
the bound checker. Positivity of the principal derivative must still be
derived from the irreducible Pisot law in the final completeness proof.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation
open Filter
open scoped Topology

theorem exists_rational_greedy_root_bracket (p : PolyQ) (beta width : ℝ)
    (hb : 1 < beta) (hw : 0 < width)
    (hroot : p.toRealPolynomial.eval beta = 0)
    (hderiv : 0 < p.toRealPolynomial.derivative.eval beta) :
    ∃ lo hi : ℚ, 1 < lo ∧ (lo : ℝ) < beta ∧ beta < (hi : ℝ) ∧
      (hi : ℝ)-(lo : ℝ) < width ∧ p.eval lo < 0 ∧ 0 < p.eval hi := by
  have hd : deriv (fun x => p.toRealPolynomial.eval x) beta > 0 := by
    rwa [(Polynomial.hasDerivAt p.toRealPolynomial beta).deriv]
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos hd hroot
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hs
  let e := min (min r (width/2)) ((beta-1)/2)
  have he : 0 < e := lt_min (lt_min hr (by linarith)) (by linarith)
  have her : e ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hew : e ≤ width/2 := (min_le_left _ _).trans (min_le_right _ _)
  have heb : e ≤ (beta-1)/2 := min_le_right _ _
  obtain ⟨lo,hlo,hlo'⟩ := exists_rat_btwn (show beta-e < beta by linarith)
  obtain ⟨hi,hhi,hhi'⟩ := exists_rat_btwn (show beta < beta+e by linarith)
  have hdl : dist (lo : ℝ) beta < r := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hdu : dist (hi : ℝ) beta < r := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hsl := hball hdl
  have hsu := hball hdu
  rw [sign_neg (sub_neg.mpr hlo')] at hsl
  rw [sign_pos (sub_pos.mpr hhi)] at hsu
  have hneg : p.toRealPolynomial.eval (lo : ℝ) < 0 := sign_eq_neg_one_iff.mp hsl
  have hpos : 0 < p.toRealPolynomial.eval (hi : ℝ) := sign_eq_one_iff.mp hsu
  refine ⟨lo,hi,?_,hlo',hhi,by linarith,?_,?_⟩
  · have hl : (1 : ℝ) < (lo : ℝ) := by linarith
    exact_mod_cast hl
  · rw [← p.eval_rational_cast] at hneg
    exact_mod_cast hneg
  · rw [← p.eval_rational_cast] at hpos
    exact_mod_cast hpos

end Foundations.Substitutions
