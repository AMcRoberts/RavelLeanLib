import Foundations.RootIsolation

/-!
# Rational sign data for the existing zero-free Sturm-certificate route

This is the finite certificate consumer, not a replacement for proving the
generalized PRS/Tarski algorithm. `zeroFreeSign` has no precision parameter.
Its mathematical sign specification is in `RootIsolationSignBridge` and
uses the existing `SturmZeroFreeIntervalCertificate`; an executable
`rootCount = 0` observation alone is deliberately not treated as that proof.
-/

namespace Foundations.RootIsolation

def zeroFreeSign (q : PolyQ) (interval : RationalInterval) : Int :=
  rationalSign (q.eval interval.lower)

/-- The exact zero-polynomial case requires no interval reasoning. For a
nonzero polynomial the zero-free certificate route supplies the interval. -/
def zeroOrZeroFreeSign (q : PolyQ) (interval : RationalInterval) : Int :=
  if q.isZero then 0 else zeroFreeSign q interval

/-- The existing harness's exact generalized PRS computation, promoted as
an observation. The general Tarski specification remains a separate proof
obligation; the name deliberately does not claim a semantic certificate. -/
def tarskiSignObservation (p q : PolyQ) (root : RationalInterval) : Int :=
  if root.lower = root.upper then rationalSign (q.eval root.lower)
  else
    let r := p.derivative.mul q
    let chain := sturmChainAux
      (p.normalize.coeffs.length+r.normalize.coeffs.length+2) p r
    (signChanges (chain.map fun f => f.eval root.lower) : Int)-
      (signChanges (chain.map fun f => f.eval root.upper) : Int)

theorem PolyQ.eval_eq_zero_of_isZero (q : PolyQ) (h : q.isZero = true) (x : ℚ) :
    q.eval x = 0 := by
  have hc : q.normalize.coeffs = [] := by simpa [PolyQ.isZero] using h
  simp [PolyQ.eval, hc]

theorem zeroOrZeroFreeSign_native_spec (q : PolyQ) (interval : RationalInterval) :
    (q.isZero = true → zeroOrZeroFreeSign q interval = 0 ∧ ∀ x, q.eval x = 0) ∧
    (q.isZero = false → zeroOrZeroFreeSign q interval = zeroFreeSign q interval) := by
  constructor
  · intro h
    exact ⟨by simp [zeroOrZeroFreeSign,h], q.eval_eq_zero_of_isZero h⟩
  · intro h
    simp [zeroOrZeroFreeSign,h]

theorem rationalSign_negative_iff (x : ℚ) : rationalSign x = -1 ↔ x < 0 := by
  unfold rationalSign
  by_cases hn : x < 0
  · simp [hn]
  · simp [hn]
    split <;> decide

theorem rationalSign_positive_iff (x : ℚ) : rationalSign x = 1 ↔ 0 < x := by
  unfold rationalSign
  by_cases hn : x < 0
  · have hp : ¬ 0 < x := not_lt.mpr hn.le
    simp [hn, hp]
  · simp [hn]

theorem rationalSign_zero_iff (x : ℚ) : rationalSign x = 0 ↔ x = 0 := by
  unfold rationalSign
  by_cases hn : x < 0
  · have hx : x ≠ 0 := ne_of_lt hn
    simp [hn, hx]
  · by_cases hp : 0 < x
    · have hx : x ≠ 0 := ne_of_gt hp
      simp [hn, hp, hx]
    · have hx : x = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
      simp [hx]

/-- The native specification mentions only the rational certificate endpoint.
The separate bridge proves that its sign is also the sign at every point
of the certified zero-free interval, including the isolated root. -/
theorem zeroFreeSign_native_spec (q : PolyQ) (interval : RationalInterval) :
    (zeroFreeSign q interval = -1 ↔ q.eval interval.lower < 0) ∧
    (zeroFreeSign q interval = 0 ↔ q.eval interval.lower = 0) ∧
    (zeroFreeSign q interval = 1 ↔ 0 < q.eval interval.lower) :=
  ⟨rationalSign_negative_iff _, rationalSign_zero_iff _, rationalSign_positive_iff _⟩

#print axioms zeroFreeSign
#print axioms zeroFreeSign_native_spec
#print axioms zeroOrZeroFreeSign
#print axioms zeroOrZeroFreeSign_native_spec

-- Fibonacci: on [3/2,7/4], X-1 is positive and X-2 is negative.
-- #eval (zeroFreeSign (PolyQ.fromIntegerCoeffs [-1,1]) ⟨3/2,7/4⟩,
--   zeroFreeSign (PolyQ.fromIntegerCoeffs [-2,1]) ⟨3/2,7/4⟩)
-- Spectre: on [15/2,79/10], X-8 is negative and the constant 1 is positive.
-- #eval (zeroFreeSign (PolyQ.fromIntegerCoeffs [-8,1]) ⟨15/2,79/10⟩,
--   zeroFreeSign (PolyQ.fromIntegerCoeffs [1]) ⟨15/2,79/10⟩)
-- #eval zeroOrZeroFreeSign (PolyQ.fromIntegerCoeffs [0,0,0]) ⟨3/2,7/4⟩
-- 
theorem zero_polynomial_sample :
    zeroOrZeroFreeSign (PolyQ.fromIntegerCoeffs [0,0,0]) ⟨3/2,7/4⟩ = 0 := by
  decide

end Foundations.RootIsolation
