import Mathlib
import Foundations.Analysis.Polynomial.Sturm

/-!
Executable finite root-isolation observation layer.

The C++ source contract is `RootInterval` plus the generic Sturm isolator in
`math/sturm.hpp` and `exact_dominantContracting.h`.  Sturm's theorem is the mathematical
source (Sturm, 1829); polynomial pseudo-division follows Knuth II §4.6.1
and Cohen §3.1.  This file keeps every polynomial as a finite rational
coefficient list, so evaluation, division, chain construction, signs, and
bisection are all computable.  The executable result is not itself a
semantic root certificate: promotion requires `SemanticSturmCertificate`,
whose `IsSturmSequence` proof connects to the kernel-checked Sturm theorem.
-/
namespace Foundations
namespace RootIsolation

structure PolyQ where
  coeffs : List ℚ

def PolyQ.zero : PolyQ := ⟨[]⟩

def PolyQ.normalize (p : PolyQ) : PolyQ :=
  ⟨p.coeffs.reverse.dropWhile (· = 0) |>.reverse⟩

def PolyQ.coeff (p : PolyQ) (n : ℕ) : ℚ :=
  p.normalize.coeffs.getD n 0

def PolyQ.isZero (p : PolyQ) : Bool :=
  p.normalize.coeffs = []

def PolyQ.degree (p : PolyQ) : ℕ :=
  p.normalize.coeffs.length - 1

def PolyQ.leadingCoeff (p : PolyQ) : ℚ :=
  p.normalize.coeffs.getLastD 0

def PolyQ.add (p q : PolyQ) : PolyQ :=
  let n := max p.normalize.coeffs.length q.normalize.coeffs.length
  PolyQ.normalize { coeffs := (List.range n).map (fun i => p.coeff i + q.coeff i) }

def PolyQ.neg (p : PolyQ) : PolyQ :=
  PolyQ.normalize { coeffs := p.normalize.coeffs.map (-·) }

def PolyQ.sub (p q : PolyQ) : PolyQ :=
  p.add q.neg

def PolyQ.scale (p : PolyQ) (c : ℚ) : PolyQ :=
  PolyQ.normalize { coeffs := p.normalize.coeffs.map (c * ·) }

def PolyQ.shift (p : PolyQ) (n : ℕ) : PolyQ :=
  PolyQ.normalize { coeffs := List.replicate n 0 ++ p.normalize.coeffs }

def PolyQ.mul (p q : PolyQ) : PolyQ :=
  let p := p.normalize
  let q := q.normalize
  PolyQ.normalize { coeffs := (List.range (p.coeffs.length + q.coeffs.length)).map (fun n =>
      (List.range (n + 1)).foldl (fun value i =>
        value + p.coeff i * q.coeff (n - i)) 0) }

def PolyQ.derivative (p : PolyQ) : PolyQ :=
  PolyQ.normalize { coeffs :=
    (List.range (p.normalize.coeffs.length - 1)).map (fun (n : ℕ) =>
      ((n + 1 : ℕ) : ℚ) * p.coeff (n + 1 : ℕ)) }

def PolyQ.divModFuel : ℕ → PolyQ → PolyQ → PolyQ × PolyQ
  | 0, p, q => (PolyQ.zero, p.normalize)
  | fuel + 1, p, q =>
      let p := p.normalize
      let q := q.normalize
      if q.isZero then
        (PolyQ.zero, p)
      else if p.isZero || p.degree < q.degree then
        (PolyQ.zero, p)
      else
        let shift := p.degree - q.degree
        let factor := p.leadingCoeff / q.leadingCoeff
        let term := q.scale factor |>.shift shift
        let next := p.sub term
        let (quotient, remainder) := PolyQ.divModFuel fuel next q
        (quotient.add { coeffs := List.replicate shift 0 ++ [factor] }, remainder)

def PolyQ.divMod (p q : PolyQ) : PolyQ × PolyQ :=
  PolyQ.divModFuel (p.normalize.coeffs.length + q.normalize.coeffs.length + 1) p q

def PolyQ.remainder (p q : PolyQ) : PolyQ :=
  (p.divMod q).2

def PolyQ.eval (p : PolyQ) (x : ℚ) : ℚ :=
  p.normalize.coeffs.foldr (fun coefficient value => value * x + coefficient) 0

noncomputable def PolyQ.toPolynomial (p : PolyQ) : Polynomial ℚ :=
  p.normalize.coeffs.foldr
    (fun coefficient q => Polynomial.C coefficient + Polynomial.X * q) 0

theorem PolyQ.eval_eq_toPolynomial_eval (p : PolyQ) (x : ℚ) :
    p.eval x = (p.toPolynomial).eval x := by
  have aux : ∀ (cs : List ℚ) (x : ℚ),
      cs.foldr (fun coefficient value => value * x + coefficient) 0 =
        (cs.foldr
          (fun coefficient q => Polynomial.C coefficient + Polynomial.X * q) 0).eval x := by
    intro cs
    induction cs with
    | nil => intro x; simp
    | cons c cs ih =>
        intro x
        simp only [List.foldr, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [ih x]
        ring
  simpa [PolyQ.eval, PolyQ.toPolynomial] using aux p.normalize.coeffs x

private def hornerQ (x : ℚ) (cs : List ℚ) : ℚ :=
  cs.foldr (fun coefficient value => value * x + coefficient) 0

private theorem hornerQ_append_zero (x : ℚ) :
    ∀ cs : List ℚ, hornerQ x (cs ++ [0]) = hornerQ x cs := by
  intro cs
  induction cs with
  | nil => simp [hornerQ]
  | cons c cs ih =>
      simp only [hornerQ, List.cons_append, List.foldr]
      change hornerQ x (cs ++ [0]) * x + c = hornerQ x cs * x + c
      rw [ih]

private theorem hornerQ_reverse_dropWhile_zero (x : ℚ) :
    ∀ cs : List ℚ,
      hornerQ x (List.reverse (List.dropWhile (· = 0) cs)) =
        hornerQ x (List.reverse cs) := by
  intro cs
  induction cs with
  | nil => simp [hornerQ]
  | cons c cs ih =>
      by_cases hc : c = 0
      · simpa [List.dropWhile, hc, List.reverse_cons, hornerQ,
          List.foldr_append] using ih
      · simp [List.dropWhile, hc, hornerQ]

theorem PolyQ.horner_normalize (p : PolyQ) (x : ℚ) :
    hornerQ x p.normalize.coeffs = hornerQ x p.coeffs := by
  simpa [PolyQ.normalize] using
    hornerQ_reverse_dropWhile_zero x p.coeffs.reverse

private theorem hornerQ_map_scale (x c : ℚ) :
    ∀ cs : List ℚ,
      hornerQ x (cs.map (c * ·)) = c * hornerQ x cs := by
  intro cs
  induction cs with
  | nil => simp [hornerQ]
  | cons a cs ih =>
      simp only [List.map_cons, hornerQ, List.foldr]
      change hornerQ x (cs.map (c * ·)) * x + c * a =
        c * (hornerQ x cs * x + a)
      rw [ih]
      ring

theorem PolyQ.eval_scale (p : PolyQ) (c x : ℚ) :
    (p.scale c).eval x = c * p.eval x := by
  change hornerQ x (p.scale c).normalize.coeffs =
    c * hornerQ x p.normalize.coeffs
  rw [PolyQ.horner_normalize]
  change hornerQ x (PolyQ.normalize
      { coeffs := p.normalize.coeffs.map (c * ·) }).coeffs =
    c * hornerQ x p.normalize.coeffs
  rw [PolyQ.horner_normalize]
  exact hornerQ_map_scale x c p.normalize.coeffs

noncomputable def PolyQ.toRealPolynomial (p : PolyQ) : Polynomial ℝ :=
  p.toPolynomial.map (algebraMap ℚ ℝ)

theorem PolyQ.eval_eq_toRealPolynomial_eval (p : PolyQ) (x : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) x p.toPolynomial =
      (p.toRealPolynomial).eval x := by
  rw [Polynomial.eval₂_eq_eval_map]
  rfl

def PolyQ.fromIntegerCoeffs (coefficients : List ℤ) : PolyQ :=
  ⟨coefficients.map (fun c => (c : ℚ))⟩

/-- The monic relation polynomial as executable, low-to-high rational
coefficient data. Negative and zero relation coefficients are retained. -/
def quotientRelationPolynomial (rel : List ℤ) : PolyQ :=
  PolyQ.fromIntegerCoeffs (rel.map Neg.neg ++ [1])

theorem quotientRelationPolynomial_coeff_zero_cons (a : ℤ) (rel : List ℤ) :
    (quotientRelationPolynomial (a :: rel)).toPolynomial.coeff 0 = -(a : ℚ) := by
  simp [quotientRelationPolynomial, PolyQ.fromIntegerCoeffs, PolyQ.toPolynomial,
    PolyQ.normalize, List.reverse_append]

/-- Irreducibility and a nonzero root exclude a zero constant coefficient. -/
theorem polynomial_constant_ne_zero_of_irreducible_nonzero_root
    (p : Polynomial ℚ) (hirr : Irreducible p) (β : ℝ) (hβ : β ≠ 0)
    (hroot : p.eval₂ (algebraMap ℚ ℝ) β = 0) : p.coeff 0 ≠ 0 := by
  intro hzero
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hzero
  have hunit : IsUnit q :=
    (hirr.isUnit_or_isUnit hq).resolve_left Polynomial.not_isUnit_X
  have heval : IsUnit (q.eval₂ (algebraMap ℚ ℝ) β) :=
    hunit.map (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) β)
  rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hroot
  exact (mul_ne_zero hβ heval.ne_zero) hroot

theorem relation_constant_ne_zero_of_irreducible_root_gt_one
    (rel : List ℤ) (hirr : Irreducible (quotientRelationPolynomial rel).toPolynomial)
    (β : ℝ) (hβ : 1 < β)
    (hroot : (quotientRelationPolynomial rel).toPolynomial.eval₂
      (algebraMap ℚ ℝ) β = 0) : rel.getD 0 0 ≠ 0 := by
  have hc := polynomial_constant_ne_zero_of_irreducible_nonzero_root
    (quotientRelationPolynomial rel).toPolynomial hirr β
    (ne_of_gt (lt_trans zero_lt_one hβ)) hroot
  cases rel with
  | nil =>
      have hu : IsUnit (quotientRelationPolynomial []).toPolynomial := by
        simp [quotientRelationPolynomial, PolyQ.fromIntegerCoeffs,
          PolyQ.toPolynomial, PolyQ.normalize]
      exact False.elim (hirr.not_isUnit hu)
  | cons a rel =>
      intro ha
      apply hc
      rw [quotientRelationPolynomial_coeff_zero_cons]
      have ha0 : a = 0 := ha
      simp [ha0]

def sturmChainAux : ℕ → PolyQ → PolyQ → List PolyQ
  | 0, previous, current => [previous, current]
  | fuel + 1, previous, current =>
      if current.isZero then [previous]
      else
        let next := (previous.remainder current).neg
        previous :: sturmChainAux fuel current next

def sturmChain (p : PolyQ) : List PolyQ :=
  if p.isZero then []
  else sturmChainAux (p.normalize.coeffs.length + 1) p p.derivative

structure PRSObservation where
  chain : List PolyQ
  quotients : List PolyQ
  negativeRemainders : List PolyQ

def sturmPRSObservationAux : ℕ → PolyQ → PolyQ →
    List PolyQ × List PolyQ × List PolyQ
  | 0, previous, current => ([previous, current], [], [])
  | fuel + 1, previous, current =>
      if current.isZero then
        ([previous], [], [])
      else
        let division := PolyQ.divMod previous current
        let quotient := division.1
        let negativeRemainder := division.2.neg
        let tail := sturmPRSObservationAux fuel current negativeRemainder
        (previous :: tail.1, quotient :: tail.2.1, negativeRemainder :: tail.2.2)

def sturmPRSObservation (p : PolyQ) : PRSObservation :=
  if p.isZero then
    { chain := [], quotients := [], negativeRemainders := [] }
  else
    let tail := sturmPRSObservationAux
      (p.normalize.coeffs.length + 1) p p.derivative
    { chain := tail.1
      quotients := tail.2.1
      negativeRemainders := tail.2.2 }

theorem sturmPRSObservationAux_chain_eq
    (fuel : ℕ) (previous current : PolyQ) :
    (sturmPRSObservationAux fuel previous current).1 =
      sturmChainAux fuel previous current := by
  induction fuel generalizing previous current with
  | zero => rfl
  | succ fuel ih =>
      unfold sturmPRSObservationAux sturmChainAux
      by_cases hz : current.isZero
      · simp [hz]
      · simp [hz, PolyQ.remainder, ih]

theorem sturmPRSObservation_chain_eq (p : PolyQ) :
    (sturmPRSObservation p).chain = sturmChain p := by
  unfold sturmPRSObservation sturmChain
  split
  · rfl
  · simp [sturmPRSObservationAux_chain_eq]

def rationalSign (x : ℚ) : Int :=
  if x < 0 then -1 else if x > 0 then 1 else 0

def signChangesAux : Option Int → List Int → ℕ
  | previous, [] => 0
  | none, sign :: rest => signChangesAux (some sign) rest
  | some previous, sign :: rest =>
      (if sign ≠ 0 ∧ sign ≠ previous then 1 else 0) +
        signChangesAux (some sign) rest

def signChanges (values : List ℚ) : ℕ :=
  signChangesAux none (values.map rationalSign |>.filter (· ≠ 0))

def sturmVariationAt (p : PolyQ) (x : ℚ) : ℕ :=
  signChanges ((sturmChain p).map (fun q => q.eval x))

def rootCount (p : PolyQ) (lower upper : ℚ) : ℕ :=
  sturmVariationAt p lower - sturmVariationAt p upper

def rootCountIncludingEndpoints (p : PolyQ) (lower upper : ℚ) : ℕ :=
  rootCount p lower upper +
    (if p.eval lower = 0 then 1 else 0)

structure RootIsolationInput where
  coefficients : List ℤ
  lower : ℚ
  upper : ℚ
  lower_le_upper : lower ≤ upper
  precision : ℕ

structure RationalInterval where
  lower : ℚ
  upper : ℚ

def bisectStep (p : PolyQ) (interval : RationalInterval) : RationalInterval :=
  let midpoint := (interval.lower + interval.upper) / 2
  let lowerValue := p.eval interval.lower
  let midpointValue := p.eval midpoint
  if lowerValue = 0 then
    { lower := interval.lower, upper := interval.lower }
  else if midpointValue = 0 then
    { lower := midpoint, upper := midpoint }
  else if lowerValue * midpointValue ≤ 0 then
    { lower := interval.lower, upper := midpoint }
  else
    { lower := midpoint, upper := interval.upper }

def refine (p : PolyQ) : ℕ → RationalInterval → RationalInterval
  | 0, interval => interval
  | steps + 1, interval => refine p steps (bisectStep p interval)

structure RootIsolationResult where
  polynomial : PolyQ
  interval : RationalInterval
  rootCount : ℕ

def isolateRealRoot (input : RootIsolationInput) : RootIsolationResult :=
  let polynomial := PolyQ.fromIntegerCoeffs input.coefficients
  let interval := refine polynomial input.precision
    { lower := input.lower, upper := input.upper }
  { polynomial := polynomial
    interval := interval
    rootCount := rootCountIncludingEndpoints polynomial
      interval.lower interval.upper }

def hasUniqueRoot (result : RootIsolationResult) : Bool :=
  result.rootCount = 1

structure SemanticSturmCertificate (p : PolyQ) where
  sequence : List (Polynomial ℝ)
  sturm : Foundations.Analysis.Polynomial.IsSturmSequence
    p.toRealPolynomial sequence
  polynomial_ne_zero : p.toRealPolynomial ≠ 0

theorem SemanticSturmCertificate.count_roots_between
    {p : PolyQ} (C : SemanticSturmCertificate p)
    {a b : ℝ} (hab : a ≤ b) :
    (Foundations.Analysis.Polynomial.sturmVariations C.sequence a : ℤ) -
        Foundations.Analysis.Polynomial.sturmVariations C.sequence b =
      ({x : ℝ | a < x ∧ x ≤ b ∧
          p.toRealPolynomial.eval x = 0}.ncard : ℤ) := by
  exact C.sturm.count_roots_between C.polynomial_ne_zero a b hab

/-! A sign certificate for an exact rational polynomial at an isolated real
root.  The endpoint sign and zero-free interval are explicit algebraic data;
no floating-point sign decision is hidden here. -/

structure PolynomialPositiveIntervalCertificate
    (q : Polynomial ℚ) (beta : ℝ) where
  lower : ℝ
  upper : ℝ
  lower_le_upper : lower ≤ upper
  beta_mem : lower ≤ beta ∧ beta ≤ upper
  lower_positive : 0 < (q.map (algebraMap ℚ ℝ)).eval lower
  no_zero : ∀ x : ℝ, lower ≤ x → x ≤ upper →
    (q.map (algebraMap ℚ ℝ)).eval x ≠ 0

theorem PolynomialPositiveIntervalCertificate.beta_positive
    {q : Polynomial ℚ} {beta : ℝ}
    (C : PolynomialPositiveIntervalCertificate q beta) :
    0 < (q.map (algebraMap ℚ ℝ)).eval beta := by
  have hcont : ContinuousOn
      (Polynomial.eval · (q.map (algebraMap ℚ ℝ)))
      (Set.Icc C.lower beta) :=
    ((q.map (algebraMap ℚ ℝ)).continuousOn : ContinuousOn _ Set.univ).mono
      (by intro x hx; exact Set.mem_univ x)
  by_contra hnot
  have hle : (q.map (algebraMap ℚ ℝ)).eval beta ≤ 0 :=
    le_of_not_gt hnot
  have hne : (q.map (algebraMap ℚ ℝ)).eval beta ≠ 0 :=
    C.no_zero beta C.beta_mem.1 C.beta_mem.2
  have hlt : (q.map (algebraMap ℚ ℝ)).eval beta < 0 :=
    lt_of_le_of_ne hle hne
  have hcontneg : ContinuousOn
      (fun x => -(q.map (algebraMap ℚ ℝ)).eval x)
      (Set.Icc C.lower beta) := hcont.neg
  have hzero_mem : (0 : ℝ) ∈ Set.Icc
      (-(q.map (algebraMap ℚ ℝ)).eval C.lower)
      (-(q.map (algebraMap ℚ ℝ)).eval beta) := by
    exact ⟨neg_nonpos.mpr C.lower_positive.le, neg_nonneg.mpr hle⟩
  obtain ⟨x, hx, hxzero⟩ :=
    intermediate_value_Icc C.beta_mem.1 hcontneg hzero_mem
  have hxzero' : (q.map (algebraMap ℚ ℝ)).eval x = 0 := by
    linarith
  exact C.no_zero x hx.1 (le_trans hx.2 C.beta_mem.2) hxzero'

structure PolynomialSemanticSturmCertificate (q : Polynomial ℚ) where
  sequence : List (Polynomial ℝ)
  sturm : Foundations.Analysis.Polynomial.IsSturmSequence
    (q.map (algebraMap ℚ ℝ)) sequence
  polynomial_ne_zero : q.map (algebraMap ℚ ℝ) ≠ 0

theorem PolynomialSemanticSturmCertificate.count_roots_between
    {q : Polynomial ℚ} (C : PolynomialSemanticSturmCertificate q)
    {a b : ℝ} (hab : a ≤ b) :
    (Foundations.Analysis.Polynomial.sturmVariations C.sequence a : ℤ) -
        Foundations.Analysis.Polynomial.sturmVariations C.sequence b =
      ({x : ℝ | a < x ∧ x ≤ b ∧
          (q.map (algebraMap ℚ ℝ)).eval x = 0}.ncard : ℤ) := by
  exact C.sturm.count_roots_between C.polynomial_ne_zero a b hab

structure PolynomialSturmZeroFreeIntervalCertificate
    (q : Polynomial ℚ) where
  semantic : PolynomialSemanticSturmCertificate q
  lower : ℝ
  upper : ℝ
  lower_le_upper : lower ≤ upper
  lower_nonroot : (q.map (algebraMap ℚ ℝ)).eval lower ≠ 0
  equal_variations :
    (Foundations.Analysis.Polynomial.sturmVariations semantic.sequence lower : ℤ) =
      Foundations.Analysis.Polynomial.sturmVariations semantic.sequence upper

theorem PolynomialSturmZeroFreeIntervalCertificate.no_zero
    {q : Polynomial ℚ}
    (C : PolynomialSturmZeroFreeIntervalCertificate q) :
    ∀ x : ℝ, C.lower ≤ x → x ≤ C.upper →
      (q.map (algebraMap ℚ ℝ)).eval x ≠ 0 := by
  intro x hxl hxu
  by_cases hxeq : x = C.lower
  · simpa [hxeq] using C.lower_nonroot
  have hlt : C.lower < x := lt_of_le_of_ne hxl (Ne.symm hxeq)
  have hcount := C.semantic.count_roots_between C.lower_le_upper
  have hfinite : Set.Finite {y : ℝ |
      C.lower < y ∧ y ≤ C.upper ∧
        (q.map (algebraMap ℚ ℝ)).eval y = 0} := by
    apply Polynomial.finite_setOfPred_isRoot
      C.semantic.polynomial_ne_zero |>.subset
    intro y hy
    exact hy.2.2
  have hcard :
      ({y : ℝ | C.lower < y ∧ y ≤ C.upper ∧
          (q.map (algebraMap ℚ ℝ)).eval y = 0}.ncard : ℤ) = 0 := by
    rw [← hcount, C.equal_variations]
    norm_num
  have hempty : {y : ℝ | C.lower < y ∧ y ≤ C.upper ∧
      (q.map (algebraMap ℚ ℝ)).eval y = 0} = ∅ :=
    (Set.ncard_eq_zero hfinite).mp (by exact_mod_cast hcard)
  intro hxzero
  have hmem : x ∈ {y : ℝ | C.lower < y ∧ y ≤ C.upper ∧
      (q.map (algebraMap ℚ ℝ)).eval y = 0} := ⟨hlt, hxu, hxzero⟩
  rw [hempty] at hmem
  exact hmem

def PolynomialSturmZeroFreeIntervalCertificate.toPositive
    {q : Polynomial ℚ}
    (C : PolynomialSturmZeroFreeIntervalCertificate q)
    (beta : ℝ) (hbeta : C.lower ≤ beta ∧ beta ≤ C.upper)
    (hlower : 0 < (q.map (algebraMap ℚ ℝ)).eval C.lower) :
    PolynomialPositiveIntervalCertificate q beta where
  lower := C.lower
  upper := C.upper
  lower_le_upper := C.lower_le_upper
  beta_mem := hbeta
  lower_positive := hlower
  no_zero := C.no_zero

structure SturmZeroFreeIntervalCertificate (q : PolyQ) where
  semantic : SemanticSturmCertificate q
  lower : ℝ
  upper : ℝ
  lower_le_upper : lower ≤ upper
  lower_nonroot : (q.toRealPolynomial).eval lower ≠ 0
  equal_variations :
    (Foundations.Analysis.Polynomial.sturmVariations semantic.sequence lower : ℤ) =
      Foundations.Analysis.Polynomial.sturmVariations semantic.sequence upper

theorem SturmZeroFreeIntervalCertificate.no_zero
    {q : PolyQ} (C : SturmZeroFreeIntervalCertificate q) :
    ∀ x : ℝ, C.lower ≤ x → x ≤ C.upper →
      (q.toRealPolynomial).eval x ≠ 0 := by
  intro x hxl hxu
  by_cases hxeq : x = C.lower
  · simpa [hxeq] using C.lower_nonroot
  have hlt : C.lower < x := lt_of_le_of_ne hxl (Ne.symm hxeq)
  have hcount := C.semantic.count_roots_between C.lower_le_upper
  have hfinite : Set.Finite
      {y : ℝ | C.lower < y ∧ y ≤ C.upper ∧
        q.toRealPolynomial.eval y = 0} := by
    apply Polynomial.finite_setOfPred_isRoot
      C.semantic.polynomial_ne_zero |>.subset
    intro y hy
    exact hy.2.2
  have hcard :
      ({y : ℝ | C.lower < y ∧ y ≤ C.upper ∧
          q.toRealPolynomial.eval y = 0}.ncard : ℤ) = 0 := by
    rw [← hcount, C.equal_variations]
    norm_num
  have hempty : {y : ℝ | C.lower < y ∧ y ≤ C.upper ∧
      q.toRealPolynomial.eval y = 0} = ∅ :=
    (Set.ncard_eq_zero hfinite).mp (by exact_mod_cast hcard)
  intro hxzero
  have hmem : x ∈ {y : ℝ | C.lower < y ∧ y ≤ C.upper ∧
      q.toRealPolynomial.eval y = 0} := ⟨hlt, hxu, hxzero⟩
  rw [hempty] at hmem
  exact hmem

def SturmZeroFreeIntervalCertificate.toPositiveIntervalCertificate
    {q : PolyQ} (C : SturmZeroFreeIntervalCertificate q)
    (beta : ℝ) (hbeta : C.lower ≤ beta ∧ beta ≤ C.upper)
    (hlower : 0 < (q.toRealPolynomial).eval C.lower) :
    PolynomialPositiveIntervalCertificate q.toPolynomial beta where
  lower := C.lower
  upper := C.upper
  lower_le_upper := C.lower_le_upper
  beta_mem := hbeta
  lower_positive := by
    simpa [PolyQ.toRealPolynomial] using hlower
  no_zero := by
    intro x hxl hxu
    simpa [PolyQ.toRealPolynomial] using C.no_zero x hxl hxu

end RootIsolation
end Foundations
