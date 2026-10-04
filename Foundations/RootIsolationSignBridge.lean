import Foundations.RootIsolationSign

/-!
# Semantic bridge for signs on certified zero-free intervals

The input is the project's existing semantic Sturm certificate, not an
unproved assumption that the executable PRS is a Sturm sequence. This file
does not manufacture that certificate from a root-count observation.
-/

namespace Foundations.RootIsolation

theorem PolyQ.eval_rational_cast (q : PolyQ) (x : ℚ) :
    (q.eval x : ℝ) = q.toRealPolynomial.eval (x : ℝ) := by
  rw [PolyQ.eval_eq_toPolynomial_eval, PolyQ.toRealPolynomial,
    Polynomial.eval_map]
  have hc : ∀ y : ℚ, (algebraMap ℚ ℝ) y = (y : ℝ) := by
    intro y
    simpa using (map_ratCast (algebraMap ℚ ℝ) y)
  simpa only [hc] using
    (Polynomial.eval₂_at_apply (p := q.toPolynomial) (algebraMap ℚ ℝ) x).symm

theorem SturmZeroFreeIntervalCertificate.beta_negative {q : PolyQ}
    (C : SturmZeroFreeIntervalCertificate q) (beta : ℝ)
    (hbeta : C.lower ≤ beta ∧ beta ≤ C.upper)
    (hlower : q.toRealPolynomial.eval C.lower < 0) :
    q.toRealPolynomial.eval beta < 0 := by
  by_contra h
  have hpos : 0 ≤ q.toRealPolynomial.eval beta := not_lt.mp h
  have hcont : ContinuousOn (fun x => q.toRealPolynomial.eval x) (Set.Icc C.lower beta) :=
    q.toRealPolynomial.continuous.continuousOn
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc hbeta.1 hcont
    (show (0 : ℝ) ∈ Set.Icc (q.toRealPolynomial.eval C.lower)
      (q.toRealPolynomial.eval beta) from ⟨hlower.le, hpos⟩)
  exact C.no_zero x hx.1 (hx.2.trans hbeta.2) hz

/-- Exact specification of the zero-free sign consumer at an isolated root.
No root approximation occurs: the root may be any point of the certified
interval. Positive semantics reuse the existing library theorem. -/
theorem zeroFreeSign_bridge (q : PolyQ) (interval : RationalInterval)
    (C : SturmZeroFreeIntervalCertificate q)
    (hl : C.lower = (interval.lower : ℝ)) (hu : C.upper = (interval.upper : ℝ))
    (beta : ℝ) (hbeta : (interval.lower : ℝ) ≤ beta ∧ beta ≤ (interval.upper : ℝ)) :
    (zeroFreeSign q interval = -1 ∧ q.toRealPolynomial.eval beta < 0) ∨
    (zeroFreeSign q interval = 1 ∧ 0 < q.toRealPolynomial.eval beta) := by
  have hmem : C.lower ≤ beta ∧ beta ≤ C.upper := by simpa [hl, hu] using hbeta
  have hne : q.eval interval.lower ≠ 0 := by
    intro h
    apply C.lower_nonroot
    rw [hl, ← q.eval_rational_cast interval.lower, h]
    simp
  rcases lt_or_gt_of_ne hne with hn | hp
  · left
    refine ⟨(rationalSign_negative_iff _).mpr hn, ?_⟩
    apply C.beta_negative beta hmem
    rw [hl, ← q.eval_rational_cast interval.lower]
    exact_mod_cast hn
  · right
    refine ⟨(rationalSign_positive_iff _).mpr hp, ?_⟩
    have hc := C.toPositiveIntervalCertificate beta hmem (by
      rw [hl, ← q.eval_rational_cast interval.lower]
      exact_mod_cast hp)
    simpa [PolyQ.toRealPolynomial] using hc.beta_positive

#print axioms zeroFreeSign_bridge

theorem PolyQ.toRealPolynomial_eq_zero_of_isZero (q : PolyQ) (h : q.isZero = true) :
    q.toRealPolynomial = 0 := by
  have hc : q.normalize.coeffs = [] := by simpa [PolyQ.isZero] using h
  simp [PolyQ.toRealPolynomial,PolyQ.toPolynomial,hc]

/-- A certificate domain, not a claim that the executable root-count
observation already constructs a semantic certificate. -/
def ZeroOrZeroFreeSignCertificate (q : PolyQ) (interval : RationalInterval) : Prop :=
  q.isZero = true ∨ ∃ C : SturmZeroFreeIntervalCertificate q,
    C.lower = (interval.lower : ℝ) ∧ C.upper = (interval.upper : ℝ)

theorem zeroOrZeroFreeSign_bridge (q : PolyQ) (interval : RationalInterval)
    (hcert : ZeroOrZeroFreeSignCertificate q interval)
    (beta : ℝ) (hbeta : (interval.lower : ℝ) ≤ beta ∧ beta ≤ (interval.upper : ℝ)) :
    (zeroOrZeroFreeSign q interval = -1 ∧ q.toRealPolynomial.eval beta < 0) ∨
    (zeroOrZeroFreeSign q interval = 0 ∧ q.toRealPolynomial.eval beta = 0) ∨
    (zeroOrZeroFreeSign q interval = 1 ∧ 0 < q.toRealPolynomial.eval beta) := by
  rcases hcert with hz | ⟨C,hl,hu⟩
  · right; left
    exact ⟨by simp [zeroOrZeroFreeSign,hz], by rw [q.toRealPolynomial_eq_zero_of_isZero hz]; simp⟩
  · have hz : q.isZero = false := by
      cases h : q.isZero with
      | false => rfl
      | true =>
          have he := q.toRealPolynomial_eq_zero_of_isZero h
          exact False.elim (C.semantic.polynomial_ne_zero he)
    have hs := zeroFreeSign_bridge q interval C hl hu beta hbeta
    rw [show zeroOrZeroFreeSign q interval = zeroFreeSign q interval by simp [zeroOrZeroFreeSign,hz]]
    rcases hs with hn | hp
    · exact Or.inl hn
    · exact Or.inr (Or.inr hp)

#print axioms zeroOrZeroFreeSign_bridge

end Foundations.RootIsolation
