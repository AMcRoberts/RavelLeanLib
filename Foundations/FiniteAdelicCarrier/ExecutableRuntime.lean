import Mathlib
import Foundations.FiniteAdelicCarrier.IncidenceRealization
import Foundations.FiniteAdelicCarrier.PrefixSuffixCore
import Foundations.FiniteAdelicCarrier.PrefixSuffixPath
import Foundations.AdelicPowerBasis
import Foundations.NaturalExtensionDynamics
import Foundations.RauzyAdelic
import Foundations.Spectral.PerronCoordinate

/-! Exact finite-local runtime states, displayed residue certificates, and
constructor-facing runtime interface. -/

namespace Foundations.FiniteAdelicCarrier.Executable

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open Foundations.Spectral
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

def stableLatticeRealization {σ : Substitution A}
    (P : PerronData σ) (x : StrandLattice A) : A → ℝ :=
  P.prs (latticeToReal x)

@[simp] theorem stableLatticeRealization_zero {σ : Substitution A}
    (P : PerronData σ) :
    stableLatticeRealization P (0 : StrandLattice A) = 0 := by
  unfold stableLatticeRealization latticeToReal
  funext a
  simp [PerronData.prs, PerronData.pru, PerronData.unstableCoordinate]

theorem stableLatticeRealization_add {σ : Substitution A}
    (P : PerronData σ) (x y : StrandLattice A) :
    stableLatticeRealization P (x + y) =
      stableLatticeRealization P x + stableLatticeRealization P y := by
  unfold stableLatticeRealization
  have hcast : latticeToReal (x + y) = latticeToReal x + latticeToReal y := by
    funext a
    simp [latticeToReal]
  rw [hcast, perronData_prs_add P]

/-- The semantic realization intertwines the exact integer incidence step with
the stable linear action.  The machine still computes only the left-hand
integer address. -/
theorem stableLatticeRealization_incidence {σ : Substitution A}
    (P : PerronData σ) (x : StrandLattice A) :
    stableLatticeRealization P ((incidenceMatrixInt σ).mulVec x) =
      incidenceApplyReal σ (stableLatticeRealization P x) := by
  unfold stableLatticeRealization
  rw [latticeToReal_incidence, P.prs_incidence]

@[simp] theorem stableLatticeRealization_digit {σ : Substitution A}
    (P : PerronData σ) (e : PrefixSuffixStep A) :
    stableLatticeRealization P e.digit = stablePrefixVector P e.pre := by
  rfl

/-- §18 affine recursion, certified against the exact constructor address.
This is the key constructor/certificate equation: the stored integer path
address realizes to the prefix digit plus the stable incidence image of the
tail, exactly as in Barge--Kwapisz (18.4). -/
theorem stable_pathLatticeAddress_cons {σ : Substitution A}
    (P : PerronData σ) (e : PrefixSuffixStep A)
    (tail : List (PrefixSuffixStep A)) :
    stableLatticeRealization P (pathLatticeAddress σ (e :: tail)) =
      stablePrefixVector P e.pre +
        incidenceApplyReal σ
          (stableLatticeRealization P (pathLatticeAddress σ tail)) := by
  rw [pathLatticeAddress_cons, stableLatticeRealization_add,
    stableLatticeRealization_digit, stableLatticeRealization_incidence]

/-- The paper-side affine recursion corresponding to a displayed finite
prefix--suffix path.  This is semantic/certificate data only; it is deliberately
separate from the exact integer recursion `pathLatticeAddress`. -/
def stablePathRealization {σ : Substitution A} (P : PerronData σ) :
    List (PrefixSuffixStep A) → A → ℝ
  | [] => 0
  | e :: tail =>
      stablePrefixVector P e.pre +
        incidenceApplyReal σ (stablePathRealization P tail)

/-- The exact integer path evaluator is a certified implementation of the
finite graph-directed affine Rauzy recursion. -/
theorem pathLatticeAddress_realizes_stablePath {σ : Substitution A}
    (P : PerronData σ) (path : List (PrefixSuffixStep A)) :
    stableLatticeRealization P (pathLatticeAddress σ path) =
      stablePathRealization P path := by
  induction path with
  | nil =>
      simp [stablePathRealization]
  | cons e tail ih =>
      rw [stablePathRealization, stable_pathLatticeAddress_cons, ih]

/-- Every exact finite prefix approximant already carries the stable point that
Barge--Kwapisz assigns to that prefix.  Thus rendering/projecting a constructor
level is interpretation of exact data, not a second geometric construction. -/
theorem prefixLatticeApproximation_realizes_stable
    {σ : Substitution A} (P : PerronData σ) (w : List A) :
    (prefixLatticeApproximation w).map (stableLatticeRealization P) =
      (List.range (w.length + 1)).map
        (fun k => stablePrefixVector P (w.take k)) := by
  simp [prefixLatticeApproximation, stableLatticeRealization,
    stablePrefixVector, List.map_map]

/-- Level form of the preceding theorem for a substituted letter. -/
theorem levelLatticeApproximation_realizes_stable
    {σ : Substitution A} (P : PerronData σ) (n : ℕ) (a : A) :
    (levelLatticeApproximation σ n a).map (stableLatticeRealization P) =
      (List.range ((substituteIterate σ n a).length + 1)).map
        (fun k => stablePrefixVector P ((substituteIterate σ n a).take k)) := by
  exact prefixLatticeApproximation_realizes_stable P (substituteIterate σ n a)

/-- Turn one explicitly supplied path into the exact finite-place snapshot
consumed by the constructive Rauzy pipeline.  This is evaluation of known data,
not witness search. -/
def snapshotOfPath
    (S : PrimeFamily) (precision : Precision S)
    (σ : Substitution A) (path : List (PrefixSuffixStep A)) :
    ExactReturnSnapshot A S precision :=
  snapshotOfLattice S precision (pathLatticeAddress σ path)

@[simp] theorem snapshotOfPath_lattice
    (S : PrimeFamily) (precision : Precision S)
    (σ : Substitution A) (path : List (PrefixSuffixStep A)) :
    (snapshotOfPath S precision σ path).lattice = pathLatticeAddress σ path := rfl

/-- Exact suffix co-digit attached to a prefix--suffix transition.  The
forward Rauzy recursion uses `digit = wordVector pre`; the suffix remains separate
data because reverse traversal need not be a geometric mirror image. -/

def PrefixSuffixStep.suffixDigit (e : PrefixSuffixStep A) : StrandLattice A :=
  wordVector e.suffix

/-- A valid occurrence splits the substituted parent into prefix, the selected
letter, and suffix.  This is the exact relation between the two directional
coordinates; no symmetry between prefix and suffix is asserted. -/
theorem PrefixSuffixStep.valid_balance
    {σ : Substitution A} {e : PrefixSuffixStep A} (he : e.Valid σ) :
    e.digit + basisVector e.letter + e.suffixDigit =
      (incidenceMatrixInt σ).mulVec (basisVector e.parent) := by
  have hsub := wordVector_substituteWord σ [e.parent]
  have hsub' :
      wordVector (σ e.parent) =
        (incidenceMatrixInt σ).mulVec (basisVector e.parent) := by
    simpa [substituteWord] using hsub
  unfold PrefixSuffixStep.Valid at he
  rw [he, wordVector_append, wordVector_append, wordVector_singleton] at hsub'
  simpa [PrefixSuffixStep.digit, PrefixSuffixStep.suffixDigit] using hsub'

/-- Raw data format matching a displayed strong-coincidence witness.  The
substitution depth is part of the permanent certificate: if an external
diagnostic was used to discover the witness, Lean records the answer it printed
rather than rerunning that search. -/
structure StrongCoincidenceWitnessData (A : Type*) where
  leftParent : A
  rightParent : A
  depth : ℕ
  commonLetter : A
  leftPre : List A
  leftSuffix : List A
  rightPre : List A
  rightSuffix : List A

/-- The mathematical obligation attached to one displayed coincidence witness.
The two iterated substitution words are checked literally and the matching side
is certified at the Parikh-vector level used by the definition of strong
coincidence. -/
def StrongCoincidenceWitnessData.Valid
    (σ : Substitution A) (W : StrongCoincidenceWitnessData A) : Prop :=
  substituteIterate σ W.depth W.leftParent =
      W.leftPre ++ [W.commonLetter] ++ W.leftSuffix ∧
  substituteIterate σ W.depth W.rightParent =
      W.rightPre ++ [W.commonLetter] ++ W.rightSuffix ∧
    (parikh W.leftPre = parikh W.rightPre ∨
      parikh W.leftSuffix = parikh W.rightSuffix)

omit [Fintype A] in
/-- A displayed pair witness is already the existential package occurring in
`strongCoincidence` for those two parent letters.  No search occurs in this
proof: the existential witness is exactly the stored data. -/
theorem StrongCoincidenceWitnessData.to_pair_witness
    {σ : Substitution A} {W : StrongCoincidenceWitnessData A}
    (hW : W.Valid σ) :
    ∃ k i p₁ p₂ s₁ s₂,
      substituteIterate σ k W.leftParent = p₁ ++ [i] ++ s₁ ∧
      substituteIterate σ k W.rightParent = p₂ ++ [i] ++ s₂ ∧
      (parikh p₁ = parikh p₂ ∨ parikh s₁ = parikh s₂) := by
  exact ⟨W.depth, W.commonLetter, W.leftPre, W.rightPre,
    W.leftSuffix, W.rightSuffix, hW.1, hW.2.1, hW.2.2⟩

omit [Fintype A] in
/-- The same hand-checked witness gives exact zero lattice displacement on its
matching side. -/
theorem StrongCoincidenceWitnessData.zero_displacement
    {σ : Substitution A} {W : StrongCoincidenceWitnessData A}
    (hW : W.Valid σ) :
    wordVector W.leftPre - wordVector W.rightPre = 0 ∨
      wordVector W.leftSuffix - wordVector W.rightSuffix = 0 := by
  rcases hW.2.2 with hpre | hsuf
  · left
    rw [CoincidenceWitness.wordVector_eq_of_parikh_eq hpre]
    exact sub_self _
  · right
    rw [CoincidenceWitness.wordVector_eq_of_parikh_eq hsuf]
    exact sub_self _

/-! ### Displayed bad-prime factor data and one-shot Dedekind witnesses

The rational primes dividing the constant term are only candidates.  The
representation space of a non-unit dominant-contracting substitution uses the finite primes
`𝔭 | (α)`, not an undifferentiated `p`-adic factor.  Accordingly the executable
layer records the mod-`p` factor profile separately from the proof that
`ℤ[α]` is `p`-maximal.  The latter is certified by a displayed instance of
Dedekind's criterion; no factorization or gcd search is retained in Lean. -/

/-- One displayed irreducible-factor candidate of the characteristic polynomial
modulo a rational prime.  This is residue-factor data only; by itself it is not
yet a prime ideal of the full ring of integers. -/
structure DisplayedResidueFactorData where
  multiplicity : ℕ
  residueDegree : ℕ
  polynomial : Array ℤ
  deriving DecidableEq, Repr

/-- Finite low-to-high polynomial multiplication modulo `p`. -/
def polyMulMod (p : ℕ) (a b : Array (ZMod p)) : Array (ZMod p) :=
  if a.size = 0 then #[]
  else if b.size = 0 then #[]
  else
    ((List.range (a.size + b.size - 1)).map (fun n =>
      (List.range (n + 1)).foldl (fun acc i =>
        acc + a.getD i 0 * b.getD (n - i) 0) 0)).toArray

/-- Repeated multiplication of one displayed residue factor. -/
def polyPowMod (p : ℕ) (a : Array (ZMod p)) : ℕ → Array (ZMod p)
  | 0 => #[1]
  | n + 1 => polyMulMod p (polyPowMod p a n) a

def DisplayedResidueFactorData.contributionMod (p : ℕ)
    (q : DisplayedResidueFactorData) : Array (ZMod p) :=
  polyPowMod p (polyZModP p q.polynomial) q.multiplicity

def residueFactorProductMod (p : ℕ) (qs : List DisplayedResidueFactorData) :
    Array (ZMod p) :=
  qs.foldl (fun acc q => polyMulMod p acc (q.contributionMod p)) #[1]

def displayedLocalDegreeTotal (qs : List DisplayedResidueFactorData) : ℕ :=
  qs.foldl (fun n q => n + q.multiplicity * q.residueDegree) 0

/-- A displayed factorization of the reduced characteristic polynomial.  The
finite list is supplied externally and merely checked here. -/
structure DisplayedBadPrimeFactorCertificate {n : ℕ}
    (σ : Substitution (Fin n)) where
  prime : ℕ
  prime_is_prime : Nat.Prime prime
  supported : prime ∈ determinantPrimeSupport σ
  factors : List DisplayedResidueFactorData
  factorization :
    residueFactorProductMod prime factors =
      polyZModP prime (incidenceCharpolyData σ)
  degree_conservation : displayedLocalDegreeTotal factors = n

/-- Coefficientwise polynomial equality ignoring trailing zero coefficients. -/
def polyCoeffEq {R : Type*} [Zero R] [DecidableEq R]
    (a b : Array R) : Bool :=
  (List.range (max a.size b.size)).all
    (fun i => decide (a.getD i 0 = b.getD i 0))

/-- Integer low-to-high polynomial multiplication. -/
def polyMulInt (a b : Array ℤ) : Array ℤ :=
  if a.size = 0 then #[]
  else if b.size = 0 then #[]
  else
    ((List.range (a.size + b.size - 1)).map (fun n =>
      (List.range (n + 1)).foldl (fun acc i =>
        acc + a.getD i 0 * b.getD (n - i) 0) 0)).toArray

/-- Coefficientwise integer subtraction with implicit trailing zeroes. -/
def polySubInt (a b : Array ℤ) : Array ℤ :=
  ((List.range (max a.size b.size)).map
    (fun i => a.getD i 0 - b.getD i 0)).toArray

/-- Scalar multiplication of an integer polynomial. -/
def polyScaleInt (c : ℤ) (a : Array ℤ) : Array ℤ :=
  a.map (fun x => c * x)

/-- Coefficientwise addition modulo `p`. -/
def polyAddMod (p : ℕ) (a b : Array (ZMod p)) : Array (ZMod p) :=
  ((List.range (max a.size b.size)).map
    (fun i => a.getD i 0 + b.getD i 0)).toArray

/-- A displayed witness for the finite calculation in Dedekind's `p`-maximality
criterion.  `radical` is the product of distinct mod-`p` factors, `leftover`
carries the remaining multiplicities, and `correction` is
`(f-radical*leftover)/p`.  The three Bezout polynomials witness that the
reductions of `correction`, `radical`, and `leftover` generate the unit ideal. -/
structure DedekindCriterionWitness where
  radical : Array ℤ
  leftover : Array ℤ
  correction : Array ℤ
  bezoutCorrection : Array ℤ
  bezoutRadical : Array ℤ
  bezoutLeftover : Array ℤ
  deriving Repr

/-- Finite checker for a *displayed* Dedekind-criterion witness.  It does not
compute a factorization, correction polynomial, gcd, or Bezout relation. -/
def DedekindCriterionWitness.check
    (p : ℕ) (charpoly : Array ℤ) (W : DedekindCriterionWitness) : Bool :=
  let correctionOK := polyCoeffEq
    (polySubInt charpoly (polyMulInt W.radical W.leftover))
    (polyScaleInt (p : ℤ) W.correction)
  let bF := polyMulMod p (polyZModP p W.bezoutCorrection)
    (polyZModP p W.correction)
  let bG := polyMulMod p (polyZModP p W.bezoutRadical)
    (polyZModP p W.radical)
  let bH := polyMulMod p (polyZModP p W.bezoutLeftover)
    (polyZModP p W.leftover)
  correctionOK && polyCoeffEq (polyAddMod p (polyAddMod p bF bG) bH) #[1]

/-- Residue-level test for the factor singled out by the principal ideal `(α)`:
its residue polynomial has zero constant term.  This is only a finite selector;
the interpretation as a prime above `p` still requires the mathematical
Dedekind-criterion bridge from the checked witness. -/
def DisplayedResidueFactorData.alphaResidueZero
    (p : ℕ) (q : DisplayedResidueFactorData) : Bool :=
  decide ((polyZModP p q.polynomial).getD 0 0 = 0)

/-- One explicitly selected residue factor for the representation-space finite
part.  Selection is data, not search: a diagnostic may print the factor once,
and Lean checks only membership in the displayed factor profile and that `α`
reduces to zero on it.  No claim about the completed local field is made here. -/
structure DisplayedRepresentationFactor {n : ℕ} {σ : Substitution (Fin n)}
    (C : DisplayedBadPrimeFactorCertificate σ) where
  factor : DisplayedResidueFactorData
  factor_mem : factor ∈ C.factors
  alpha_residue_zero : factor.alphaResidueZero C.prime = true

/-! ### The simplest non-unimodular example

The project research corpus records the simplest non-unit dominant-contracting substitution
`0 ↦ 001, 1 ↦ 00` (characteristic polynomial `x² - 2x - 2`).  Coincidence is
proved structurally later from the common initial letter; no serialized
pair-witness object is part of the mathematical interface. -/


/-- Re-requesting a finite-place view at a different precision never performs
an inexact conversion: the new snapshot is rebuilt from the same exact lattice
address. -/
def resnapshot
    (S : PrimeFamily) (precision' : Precision S)
    {precision : Precision S}
    (q : ExactReturnSnapshot A S precision) : ExactReturnSnapshot A S precision' :=
  snapshotOfLattice S precision' q.lattice

omit [Fintype A] [DecidableEq A] in
@[simp] theorem resnapshot_lattice
    (S : PrimeFamily) (precision' : Precision S)
    {precision : Precision S}
    (q : ExactReturnSnapshot A S precision) :
    (resnapshot S precision' q).lattice = q.lattice := rfl

def localPrecisionModulus (p precision : ℕ) : ℕ := p ^ (precision + 1)

/-- Coefficientwise reduction of an integer polynomial modulo the requested
prime power. -/
def polyZModPower (p precision : ℕ) (coeffs : Array ℤ) :
    Array (ZMod (localPrecisionModulus p precision)) :=
  coeffs.map (fun a => (Int.cast a : ZMod (localPrecisionModulus p precision)))

/-- A displayed finite-precision lift of the selected residue factor.

`localPolynomial` is the factor used by the runtime at this precision;
`cofactor` is printed by the external diagnostic together with it.  Lean checks
only the literal finite identities.  In particular, no polynomial factoring,
Hensel lifting, Ore refinement, or gcd search occurs here. -/
structure DisplayedLocalLiftCertificate {n : ℕ}
    (σ : Substitution (Fin n))
    (C : DisplayedBadPrimeFactorCertificate σ)
    (R : DisplayedRepresentationFactor C) where
  precision : ℕ
  degree : ℕ
  degree_eq : degree = R.factor.multiplicity * R.factor.residueDegree
  localPolynomial : Array ℤ
  cofactor : Array ℤ
  coefficient_count : localPolynomial.size = degree + 1
  monic : localPolynomial.getD degree 0 = 1
  residue_profile :
    polyCoeffEq (polyZModP C.prime localPolynomial)
      (R.factor.contributionMod C.prime) = true
  reconstructs_global :
    polyCoeffEq
      (polyMulMod (localPrecisionModulus C.prime precision)
        (polyZModPower C.prime precision localPolynomial)
        (polyZModPower C.prime precision cofactor))
      (polyZModPower C.prime precision (incidenceCharpolyData σ)) = true

/-- Cross-precision compatibility is itself finite data: a higher-precision
local factor must reduce coefficientwise to the earlier displayed factor.
This is checked only when the diagnostic emits two successive lifts; it is not
found by a search in the theorem prover. -/
def localLiftCompatible {n : ℕ} {σ : Substitution (Fin n)}
    {C : DisplayedBadPrimeFactorCertificate σ}
    {R : DisplayedRepresentationFactor C}
    (low high : DisplayedLocalLiftCertificate σ C R) : Bool :=
  decide (low.precision ≤ high.precision) &&
    polyCoeffEq
      (polyZModPower C.prime low.precision low.localPolynomial)
      (polyZModPower C.prime low.precision high.localPolynomial)

/-! ### Executable finite power-basis arithmetic

The permanent machine stores canonical integer representatives rather than a
dependent `Array (ZMod p^N)`.  This is still exact modular arithmetic, but it
lets several finite places (with different primes, degrees, and precisions) live
in one ordinary serializable list.  The completed local fields remain semantic
objects outside this runtime layer.
-/

structure FiniteLocalPowerBasisModel where
  prime : ℕ
  precision : ℕ
  degree : ℕ
  /-- Low-to-high coefficients `c₀,...,c_{d-1}` of the monic relation
  `X^d + c_{d-1}X^(d-1) + ... + c₀`. -/
  relation : Array ℤ
  deriving Repr, DecidableEq

namespace FiniteLocalPowerBasisModel

/-- Prime-power modulus of this finite approximation. -/
def modulus (M : FiniteLocalPowerBasisModel) : ℕ :=
  localPrecisionModulus M.prime M.precision

/-- One finite local point, represented by canonical integer residues in the
power basis.  Every public arithmetic operation below normalizes its output. -/
abbrev State (_M : FiniteLocalPowerBasisModel) := Array ℤ

/-- Canonical reduction of one integer coefficient. -/
def reduceCoeff (M : FiniteLocalPowerBasisModel) (z : ℤ) : ℤ :=
  z % (M.modulus : ℤ)

/-- Canonical zero state, normalized to the model degree. -/
def zero (M : FiniteLocalPowerBasisModel) : M.State :=
  (List.replicate M.degree 0).toArray

/-- Read an arbitrary integer coefficient array into the finite local state,
truncating/padding to the displayed local degree and reducing modulo `p^N`. -/
def ofIntCoeffs (M : FiniteLocalPowerBasisModel) (a : Array ℤ) : M.State :=
  ((List.range M.degree).map
    (fun i => M.reduceCoeff (a.getD i 0))).toArray

/-- Exact finite addition in the displayed power basis. -/
def add (M : FiniteLocalPowerBasisModel) (x y : M.State) : M.State :=
  ((List.range M.degree).map
    (fun i => M.reduceCoeff (x.getD i 0 + y.getD i 0))).toArray

/-- Exact multiplication of a finite local state by an integer scalar. -/
def intScale (M : FiniteLocalPowerBasisModel) (z : ℤ) (x : M.State) : M.State :=
  ((List.range M.degree).map
    (fun i => M.reduceCoeff (z * x.getD i 0))).toArray

/-- Multiply by the local image of `β` using the displayed monic relation.
For `x = a₀ + ... + a_{d-1} β^(d-1)`, the only reduction required after
multiplication by `β` is the top term `a_{d-1} β^d`. -/
def betaMul (M : FiniteLocalPowerBasisModel) (x : M.State) : M.State :=
  let top := x.getD (M.degree - 1) 0
  ((List.range M.degree).map (fun i =>
    M.reduceCoeff
      ((if i = 0 then 0 else x.getD (i - 1) 0) -
        top * M.relation.getD i 0))).toArray

/-- Sum displayed algebraic letter weights along a finite word.  The weights are
constructor/certificate data; this routine does not search for an eigenvector. -/
def wordDigit (M : FiniteLocalPowerBasisModel)
    (weight : A → Array ℤ) (w : List A) : M.State :=
  w.foldl (fun acc a => M.add acc (M.ofIntCoeffs (weight a))) M.zero

/-- Evaluate one explicitly supplied prefix--suffix path using the optimized
Dumont--Thomas recursion `digit(prefix) + β * tail`.  This evaluates known path
data; it does not enumerate paths or search for theorem witnesses. -/
def pathAddress (M : FiniteLocalPowerBasisModel)
    (weight : A → Array ℤ) : List (PrefixSuffixStep A) → M.State
  | [] => M.zero
  | e :: tail => M.add (M.wordDigit weight e.pre) (M.betaMul (M.pathAddress weight tail))

omit [Fintype A] [DecidableEq A] in
@[simp] theorem pathAddress_nil (M : FiniteLocalPowerBasisModel)
    (weight : A → Array ℤ) :
    M.pathAddress weight ([] : List (PrefixSuffixStep A)) = M.zero := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem pathAddress_cons (M : FiniteLocalPowerBasisModel)
    (weight : A → Array ℤ) (e : PrefixSuffixStep A)
    (tail : List (PrefixSuffixStep A)) :
    M.pathAddress weight (e :: tail) =
      M.add (M.wordDigit weight e.pre) (M.betaMul (M.pathAddress weight tail)) := rfl

/-- Apply the displayed algebraic letter weights to an *authoritative integer
lattice address*.  The explicit alphabet table fixes the enumeration order and
avoids any hidden choice of a `Fintype` ordering. -/
def latticeImage (M : FiniteLocalPowerBasisModel)
    (alphabet : List A) (weight : A → Array ℤ) (x : StrandLattice A) : M.State :=
  alphabet.foldl (fun acc a =>
    M.add acc (M.intScale (x a) (M.ofIntCoeffs (weight a)))) M.zero

/-- Reduction of a higher-precision coefficient array back into this model.
This is recomputation from exact integer representatives, not an inexact cast. -/
def reduceState (M : FiniteLocalPowerBasisModel) (x : Array ℤ) : M.State :=
  M.ofIntCoeffs x

end FiniteLocalPowerBasisModel

/-- Turn a checked displayed local lift into the finite arithmetic model.  Only
the lower coefficients of the monic local polynomial are required by `betaMul`. -/
def DisplayedLocalLiftCertificate.runtimeModel
    {n : ℕ} {σ : Substitution (Fin n)}
    {C : DisplayedBadPrimeFactorCertificate σ}
    {R : DisplayedRepresentationFactor C}
    (L : DisplayedLocalLiftCertificate σ C R) : FiniteLocalPowerBasisModel where
  prime := C.prime
  precision := L.precision
  degree := L.degree
  relation := ((List.range L.degree).map
    (fun i => L.localPolynomial.getD i 0)).toArray

/-- Serializable state of one selected finite place.  `placeId` distinguishes
several prime ideals lying above the same rational prime. -/
structure FiniteLocalPlaceState where
  placeId : ℕ
  prime : ℕ
  precision : ℕ
  degree : ℕ
  coeffs : Array ℤ
  deriving Repr, DecidableEq

/-- Runtime specification for one already-selected finite place.  The
power-basis weights are displayed constructor data. -/
structure FiniteLocalPlaceRuntime (A : Type*) where
  placeId : ℕ
  model : FiniteLocalPowerBasisModel
  weight : A → Array ℤ

namespace FiniteLocalPlaceRuntime

/-- Derive one finite-place state from the authoritative integer lattice
address.  This is the default constructor route: local coordinates are views of
exact data rather than independent mutable state. -/
def stateOfLattice (R : FiniteLocalPlaceRuntime A)
    (T : AlphabetTable A) (x : StrandLattice A) : FiniteLocalPlaceState where
  placeId := R.placeId
  prime := R.model.prime
  precision := R.model.precision
  degree := R.model.degree
  coeffs := R.model.latticeImage T.letters R.weight x

/-- Local state of an explicit Rauzy path, derived from its exact integer
address. -/
def stateOfPath (R : FiniteLocalPlaceRuntime A)
    (T : AlphabetTable A) (σ : Substitution A)
    (path : List (PrefixSuffixStep A)) : FiniteLocalPlaceState :=
  R.stateOfLattice T (pathLatticeAddress σ path)

/-- Optimized path recursion for the same displayed finite place.  A
`WeightTransportValid` certificate below is the mathematical reason this agrees
with the authoritative-lattice route. -/
def fastStateOfPath (R : FiniteLocalPlaceRuntime A)
    (path : List (PrefixSuffixStep A)) : FiniteLocalPlaceState where
  placeId := R.placeId
  prime := R.model.prime
  precision := R.model.precision
  degree := R.model.degree
  coeffs := R.model.pathAddress R.weight path

end FiniteLocalPlaceRuntime

/-- The finite condition saying the displayed letter weights intertwine the
substitution incidence action with multiplication by `β` in this local model.
The weights themselves are supplied explicitly; Lean checks this relation but
does not discover them. -/
def WeightTransportValid (σ : Substitution A)
    (R : FiniteLocalPlaceRuntime A) : Prop :=
  ∀ a : A,
    R.model.betaMul (R.model.ofIntCoeffs (R.weight a)) =
      R.model.wordDigit R.weight (σ a)

/-- Constructor state for one explicitly supplied finite Rauzy path.  The
integer lattice address is authoritative; all finite-place coordinates are
computed views of that same address.  Heterogeneous primes/degrees/precisions
therefore coexist in one ordinary list. -/
structure ExactRauzyPathState (A : Type*) where
  lattice : StrandLattice A
  finiteParts : List FiniteLocalPlaceState

/-- Evaluate a known path into its exact lattice address and all requested finite
places.  There is no path search here. -/
def exactRauzyPathState (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (path : List (PrefixSuffixStep A)) : ExactRauzyPathState A :=
  let x := pathLatticeAddress σ path
  { lattice := x
    finiteParts := places.map (fun R => R.stateOfLattice T x) }

@[simp] theorem exactRauzyPathState_lattice
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (path : List (PrefixSuffixStep A)) :
    (exactRauzyPathState T σ places path).lattice = pathLatticeAddress σ path := rfl

@[simp] theorem exactRauzyPathState_finiteParts
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (path : List (PrefixSuffixStep A)) :
    (exactRauzyPathState T σ places path).finiteParts =
      places.map (fun R => R.stateOfLattice T (pathLatticeAddress σ path)) := rfl

/-! ### Simplest non-unit smoke construction

For `0 ↦ 001, 1 ↦ 00`, the selected finite place above `2` is the whole local
factor.  The global polynomial `X² - 2X - 2` therefore serves as its lift at the
displayed precisions.  Two precision levels are retained to check coherence of
the actual finite local states produced by the machine.
-/

/-- Forget only the checker-specific packaging and expose the displayed selected
factor in the exact finite Dedekind-factor vocabulary already used by
`Foundations.RauzyAdelic`.  This is metadata conversion, not completion. -/
def DisplayedRepresentationFactor.toSiegelDedekindLocalFactor
    {n : ℕ} {σ : Substitution (Fin n)}
    {C : DisplayedBadPrimeFactorCertificate σ}
    (R : DisplayedRepresentationFactor C) : SiegelDedekindLocalFactor where
  prime := C.prime
  ramificationIndex := R.factor.multiplicity
  residueDegree := R.factor.residueDegree
  polynomial := ⟨R.factor.polynomial.toList⟩

@[simp] theorem DisplayedRepresentationFactor.toSiegelDedekindLocalFactor_prime
    {n : ℕ} {σ : Substitution (Fin n)}
    {C : DisplayedBadPrimeFactorCertificate σ}
    (R : DisplayedRepresentationFactor C) :
    R.toSiegelDedekindLocalFactor.prime = C.prime := rfl

@[simp] theorem DisplayedRepresentationFactor.toSiegelDedekindLocalFactor_ramification
    {n : ℕ} {σ : Substitution (Fin n)}
    {C : DisplayedBadPrimeFactorCertificate σ}
    (R : DisplayedRepresentationFactor C) :
    R.toSiegelDedekindLocalFactor.ramificationIndex = R.factor.multiplicity := rfl

@[simp] theorem DisplayedRepresentationFactor.toSiegelDedekindLocalFactor_residueDegree
    {n : ℕ} {σ : Substitution (Fin n)}
    {C : DisplayedBadPrimeFactorCertificate σ}
    (R : DisplayedRepresentationFactor C) :
    R.toSiegelDedekindLocalFactor.residueDegree = R.factor.residueDegree := rfl

@[simp] theorem DisplayedRepresentationFactor.toSiegelDedekindLocalFactor_degree
    {n : ℕ} {σ : Substitution (Fin n)}
    {C : DisplayedBadPrimeFactorCertificate σ}
    (R : DisplayedRepresentationFactor C) :
    siegelDedekindLocalDegree R.toSiegelDedekindLocalFactor =
      R.factor.multiplicity * R.factor.residueDegree := rfl

/-! ## 2. End-to-end exact finite Rauzy approximants -/

/-- Machine-facing output for one explicitly supplied finite prefix--suffix path.
The path is retained for inspection; the lattice address is authoritative; the
finite-place states are deterministic views of that same address. -/
structure ExactFiniteRauzyApproximant (A : Type*) where
  path : List (PrefixSuffixStep A)
  lattice : StrandLattice A
  finiteParts : List FiniteLocalPlaceState

/-- Build one exact finite Rauzy approximant.  This evaluates supplied path data;
it does not enumerate paths or discover a theorem witness. -/
def buildExactFiniteRauzyApproximant
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (path : List (PrefixSuffixStep A)) : ExactFiniteRauzyApproximant A :=
  let x := pathLatticeAddress σ path
  { path := path
    lattice := x
    finiteParts := places.map (fun R => R.stateOfLattice T x) }

@[simp] theorem buildExactFiniteRauzyApproximant_path
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (path : List (PrefixSuffixStep A)) :
    (buildExactFiniteRauzyApproximant T σ places path).path = path := rfl

@[simp] theorem buildExactFiniteRauzyApproximant_lattice
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (path : List (PrefixSuffixStep A)) :
    (buildExactFiniteRauzyApproximant T σ places path).lattice =
      pathLatticeAddress σ path := rfl

@[simp] theorem buildExactFiniteRauzyApproximant_finiteParts
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (path : List (PrefixSuffixStep A)) :
    (buildExactFiniteRauzyApproximant T σ places path).finiteParts =
      places.map (fun R => R.stateOfLattice T (pathLatticeAddress σ path)) := rfl

/-- Correctness predicate for one machine output.  Path admissibility is a
certificate supplied/hand-proved separately; all computed fields must then be
the deterministic values of that path. -/
def ExactFiniteRauzyApproximant.Valid
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (q : ExactFiniteRauzyApproximant A) : Prop :=
  PrefixSuffixPathValid σ q.path ∧
    q.lattice = pathLatticeAddress σ q.path ∧
    q.finiteParts = places.map (fun R => R.stateOfLattice T q.lattice)

/-- The builder is certified as soon as the explicitly supplied path certificate
is supplied.  No existence/search theorem occurs in this statement. -/
theorem buildExactFiniteRauzyApproximant_valid
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (path : List (PrefixSuffixStep A))
    (hpath : PrefixSuffixPathValid σ path) :
    (buildExactFiniteRauzyApproximant T σ places path).Valid T σ places := by
  refine ⟨hpath, rfl, ?_⟩
  rfl

/-- Explicit integer coordinates of the authoritative lattice address in the
caller-supplied alphabet order.  This is convenient for inspection/export and
contains no hidden `Fintype` enumeration. -/
def AlphabetTable.latticeCoordinates
    (T : AlphabetTable A) (x : StrandLattice A) : List ℤ :=
  T.letters.map x

omit [Fintype A] [DecidableEq A] in
@[simp] theorem AlphabetTable.latticeCoordinates_length
    (T : AlphabetTable A) (x : StrandLattice A) :
    (T.latticeCoordinates x).length = T.letters.length := by
  simp [AlphabetTable.latticeCoordinates]

/-- Inspectable integer coordinates of one built approximant. -/
def ExactFiniteRauzyApproximant.latticeCoordinates
    (T : AlphabetTable A) (q : ExactFiniteRauzyApproximant A) : List ℤ :=
  T.latticeCoordinates q.lattice

/-! ## 3. Semantic Archimedean interpretation, kept out of constructor state -/

/-- Semantic stable point represented by the exact lattice address.  It is
intentionally `noncomputable`: the executable object above remains entirely
integer/finite-place data. -/
noncomputable def ExactFiniteRauzyApproximant.semanticStablePoint
    {σ : Substitution A} (P : PerronData σ)
    (q : ExactFiniteRauzyApproximant A) : A → ℝ :=
  stableLatticeRealization P q.lattice

/-- End-to-end §18 certificate: the exact approximant built by the machine
realizes to the graph-directed stable Rauzy address of the supplied path. -/
theorem buildExactFiniteRauzyApproximant_realizes_stable
    {σ : Substitution A} (P : PerronData σ)
    (T : AlphabetTable A)
    (places : List (FiniteLocalPlaceRuntime A))
    (path : List (PrefixSuffixStep A)) :
    (buildExactFiniteRauzyApproximant T σ places path).semanticStablePoint P =
      stablePathRealization P path := by
  simpa [ExactFiniteRauzyApproximant.semanticStablePoint,
    buildExactFiniteRauzyApproximant] using
      pathLatticeAddress_realizes_stablePath P path

/-! ## 4. Explicit finite batches: caller supplies paths, machine evaluates them -/

/-- Batch construction is just `map` over an explicit path list.  It does not
generate or search the prefix--suffix automaton. -/
def buildExactFiniteRauzyBatch
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (paths : List (List (PrefixSuffixStep A))) :
    List (ExactFiniteRauzyApproximant A) :=
  paths.map (buildExactFiniteRauzyApproximant T σ places)

@[simp] theorem buildExactFiniteRauzyBatch_length
    (T : AlphabetTable A) (σ : Substitution A)
    (places : List (FiniteLocalPlaceRuntime A))
    (paths : List (List (PrefixSuffixStep A))) :
    (buildExactFiniteRauzyBatch T σ places paths).length = paths.length := by
  simp [buildExactFiniteRauzyBatch]

/-- Semantic interpretation of a whole explicit finite batch agrees pointwise
with the paper's graph-directed path realization. -/
theorem buildExactFiniteRauzyBatch_realizes_stable
    {σ : Substitution A} (P : PerronData σ)
    (T : AlphabetTable A)
    (places : List (FiniteLocalPlaceRuntime A))
    (paths : List (List (PrefixSuffixStep A))) :
    (buildExactFiniteRauzyBatch T σ places paths).map
        (ExactFiniteRauzyApproximant.semanticStablePoint P) =
      paths.map (stablePathRealization P) := by
  simp [buildExactFiniteRauzyBatch,
    buildExactFiniteRauzyApproximant_realizes_stable]

/-! ## 5. Concrete end-to-end non-unit smoke output -/

def latticePowerBasisVector
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (x : StrandLattice A) : ZVector :=
  T.letters.foldl
    (fun acc a => zadd rank acc (zscale rank (x a) (weight a)))
    (zzero rank)

/-- End-to-end constructor state at genuine prime-ideal-power quotients. -/
structure ExactPrimeIdealPowerRauzyState (A : Type*) where
  path : List (PrefixSuffixStep A)
  lattice : StrandLattice A
  powerBasis : ZVector
  finitePlaces : List PrimeIdealQuotientState

/-- Build a finite non-unimodular Rauzy state from one explicitly supplied path.
The path is not searched for; every local state is a view of the same exact
integer address. -/
def buildExactPrimeIdealPowerRauzyState
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (places : List PrimeIdealPowerQuotientModel)
    (path : List (PrefixSuffixStep A)) : ExactPrimeIdealPowerRauzyState A :=
  let lattice := pathLatticeAddress σ path
  let powerBasis := latticePowerBasisVector rank T weight lattice
  { path := path
    lattice := lattice
    powerBasis := powerBasis
    finitePlaces := places.map (fun M => M.stateOfVector powerBasis) }

@[simp] theorem buildExactPrimeIdealPowerRauzyState_lattice
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (places : List PrimeIdealPowerQuotientModel)
    (path : List (PrefixSuffixStep A)) :
    (buildExactPrimeIdealPowerRauzyState rank T σ weight places path).lattice =
      pathLatticeAddress σ path := rfl

/-- The Archimedean geometry remains a semantic certificate of the exact
constructor state. -/
noncomputable def ExactPrimeIdealPowerRauzyState.semanticStablePoint
    {σ : Substitution A} (P : PerronData σ)
    (q : ExactPrimeIdealPowerRauzyState A) : A → ℝ :=
  stableLatticeRealization P q.lattice

/-- Replacing the incorrect coefficientwise local states by genuine ideal-power
quotients does not change the §18 stable realization of the exact path. -/
theorem buildExactPrimeIdealPowerRauzyState_realizes_stable
    {σ : Substitution A} (P : PerronData σ)
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (places : List PrimeIdealPowerQuotientModel)
    (path : List (PrefixSuffixStep A)) :
    (buildExactPrimeIdealPowerRauzyState rank T σ weight places path).semanticStablePoint P =
      stablePathRealization P path := by
  simpa [ExactPrimeIdealPowerRauzyState.semanticStablePoint,
    buildExactPrimeIdealPowerRauzyState] using
      pathLatticeAddress_realizes_stablePath P path

def ExactPrimeIdealPowerRauzyState.localCylinders
    (q : ExactPrimeIdealPowerRauzyState A) : List PrimeIdealCylinder :=
  q.finitePlaces.map (fun s => ⟨s⟩)

/-- Serializable constructor output: exact lattice coordinates, exact integral
power-basis coordinates, and prime-ideal cylinder data.  There are no completed
real/p-adic values in this runtime payload. -/
structure SerializablePrimeIdealRauzyApproximant where
  latticeCoordinates : List ℤ
  powerBasis : ZVector
  finiteCylinders : List PrimeIdealCylinder
  deriving Repr, DecidableEq

/-- Export one exact constructor state in caller-supplied alphabet order. -/
def ExactPrimeIdealPowerRauzyState.serialize
    (T : AlphabetTable A) (q : ExactPrimeIdealPowerRauzyState A) :
    SerializablePrimeIdealRauzyApproximant where
  latticeCoordinates := T.latticeCoordinates q.lattice
  powerBasis := q.powerBasis
  finiteCylinders := q.localCylinders

/-! ## 3. Concrete ramified cylinder refinement -/


/-! ## 4. Finite projective traces

A machine generally asks for finitely many precisions at a time.  The object
below is therefore deliberately finite.  It records actual cylinders and a
Boolean refinement check between successive entries.  An abstract completed
local field should later be proved equivalent to an *infinite compatible
extension* of these traces; it is not used as runtime state here.
-/

/-! ## 1. Displayed prime-ideal precision ladders -/


/-! ## 2. End-to-end finite adelic Rauzy approximant -/

/-- The actual machine-facing non-unimodular finite approximant for one
explicit prefix--suffix path.

`lattice` is the authoritative strand-lattice address.  `powerBasis` is its
exact integral algebraic image.  `localTraces` are deterministic finite
cylinder views, grouped by selected prime ideal and precision ladder. -/
structure ExactFiniteAdelicRauzyApproximant (A : Type*) where
  path : List (PrefixSuffixStep A)
  lattice : StrandLattice A
  powerBasis : ZVector
  localTraces : List FinitePrimeIdealCylinderTrace

/-- Build a coherent finite adelic approximant from displayed arithmetic data.
No path, factor, HNF, prime-ideal, or theorem-witness search occurs here. -/
def buildExactFiniteAdelicRauzyApproximant
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (path : List (PrefixSuffixStep A)) :
    ExactFiniteAdelicRauzyApproximant A :=
  let lattice := pathLatticeAddress σ path
  let powerBasis := latticePowerBasisVector rank T weight lattice
  { path := path
    lattice := lattice
    powerBasis := powerBasis
    localTraces := ladders.map (fun L => L.trace powerBasis) }

@[simp] theorem buildExactFiniteAdelicRauzyApproximant_path
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (path : List (PrefixSuffixStep A)) :
    (buildExactFiniteAdelicRauzyApproximant rank T σ weight ladders path).path =
      path := rfl

@[simp] theorem buildExactFiniteAdelicRauzyApproximant_lattice
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (path : List (PrefixSuffixStep A)) :
    (buildExactFiniteAdelicRauzyApproximant rank T σ weight ladders path).lattice =
      pathLatticeAddress σ path := rfl

@[simp] theorem buildExactFiniteAdelicRauzyApproximant_powerBasis
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (path : List (PrefixSuffixStep A)) :
    (buildExactFiniteAdelicRauzyApproximant rank T σ weight ladders path).powerBasis =
      latticePowerBasisVector rank T weight (pathLatticeAddress σ path) := rfl

@[simp] theorem buildExactFiniteAdelicRauzyApproximant_localTraces
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (path : List (PrefixSuffixStep A)) :
    (buildExactFiniteAdelicRauzyApproximant rank T σ weight ladders path).localTraces =
      ladders.map
        (fun L => L.trace
          (latticePowerBasisVector rank T weight (pathLatticeAddress σ path))) := rfl

/-- Proof-facing correctness predicate.  The chosen path is hand-certified,
while every stored arithmetic field must be the deterministic view of that
path. -/
def ExactFiniteAdelicRauzyApproximant.Valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (q : ExactFiniteAdelicRauzyApproximant A) : Prop :=
  PrefixSuffixPathValid σ q.path ∧
  q.lattice = pathLatticeAddress σ q.path ∧
  q.powerBasis = latticePowerBasisVector rank T weight q.lattice ∧
  q.localTraces = ladders.map (fun L => L.trace q.powerBasis)

/-- Once the literal path witness is supplied, the constructor output is
correct by computation; no existential search remains in the proof. -/
theorem buildExactFiniteAdelicRauzyApproximant_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (path : List (PrefixSuffixStep A))
    (hpath : PrefixSuffixPathValid σ path) :
    (buildExactFiniteAdelicRauzyApproximant rank T σ weight ladders path).Valid
      rank T σ weight ladders := by
  refine ⟨hpath, rfl, rfl, ?_⟩
  rfl

/-- Semantic stable interpretation remains outside constructor state. -/
noncomputable def ExactFiniteAdelicRauzyApproximant.semanticStablePoint
    {σ : Substitution A} (P : PerronData σ)
    (q : ExactFiniteAdelicRauzyApproximant A) : A → ℝ :=
  stableLatticeRealization P q.lattice

/-- The exact finite adelic constructor has the same §18 stable realization as
the Barge--Kwapisz graph-directed prefix recursion. -/
theorem buildExactFiniteAdelicRauzyApproximant_realizes_stable
    {σ : Substitution A} (P : PerronData σ)
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (path : List (PrefixSuffixStep A)) :
    (buildExactFiniteAdelicRauzyApproximant
      rank T σ weight ladders path).semanticStablePoint P =
        stablePathRealization P path := by
  simpa [ExactFiniteAdelicRauzyApproximant.semanticStablePoint,
    buildExactFiniteAdelicRauzyApproximant] using
      pathLatticeAddress_realizes_stablePath P path

/-! ## 3. Concrete full precision ladder for the simplest non-unit example -/


/-! ## 1. Cheap checkers for explicitly supplied prefix–suffix data -/

/-- Boolean checker for one *supplied* prefix–suffix occurrence.  This does no
search: it compares the recorded decomposition with the actual substitution
word. -/
def PrefixSuffixStep.validB (σ : Substitution A) (e : PrefixSuffixStep A) : Bool :=
  decide (σ e.parent = e.pre ++ [e.letter] ++ e.suffix)

omit [Fintype A] in
@[simp] theorem PrefixSuffixStep.validB_eq_true_iff
    (σ : Substitution A) (e : PrefixSuffixStep A) :
    e.validB σ = true ↔ e.Valid σ := by
  simp [PrefixSuffixStep.validB, PrefixSuffixStep.Valid]

/-- Boolean graph-incidence check for two supplied consecutive steps. -/
def PrefixSuffixStep.compatibleB (e₀ e₁ : PrefixSuffixStep A) : Bool :=
  decide (e₀.letter = e₁.parent)

omit [Fintype A] in
@[simp] theorem PrefixSuffixStep.compatibleB_eq_true_iff
    (e₀ e₁ : PrefixSuffixStep A) :
    e₀.compatibleB e₁ = true ↔ e₀.Compatible e₁ := by
  simp [PrefixSuffixStep.compatibleB, PrefixSuffixStep.Compatible]

/-- Executable validity check for a supplied path.  It only checks literal
local data and consecutive adjacency; it never enumerates alternative paths. -/
def prefixSuffixPathValidB (σ : Substitution A) :
    List (PrefixSuffixStep A) → Bool
  | [] => true
  | e :: tail =>
      e.validB σ &&
        match tail with
        | [] => true
        | e' :: _ => e.compatibleB e' && prefixSuffixPathValidB σ tail

/-- Cheap validation of an externally supplied finite path batch.  This is kept
only at the serialization/development boundary: it maps the literal path checker
over already supplied data and performs no path discovery.  Proof-facing graph
levels use the structural correctness theorems below instead. -/
def suppliedPathBatchValidB (σ : Substitution A)
    (paths : List (List (PrefixSuffixStep A))) : Bool :=
  paths.all (prefixSuffixPathValidB σ)

/-! Boolean checking above is intentionally renderer/development-facing.  The
proof-facing constructor does not need a generic Boolean↔Prop equivalence: graph
paths are certified structurally below, while literal hand-supplied smoke paths
use direct hand proofs already present in the geometric theory. -/

/-! ## 2. Executable consistency check for one finite adelic point -/

/-- Pairwise checker saying that the local traces really are the displayed
prime-ideal ladders evaluated on one exact power-basis vector. -/
def localTraceListValidB (x : ZVector) :
    List DisplayedPrimeIdealPrecisionLadder →
      List FinitePrimeIdealCylinderTrace → Bool
  | [], [] => true
  | L :: Ls, T :: Ts =>
      L.validB &&
      decide (T.exactVector = x) &&
      decide (T.cylinders.map (fun C => C.state.model) = L.models) &&
      T.validB &&
      localTraceListValidB x Ls Ts
  | _, _ => false

/-- Full cheap checker for a supplied/serialized exact finite adelic Rauzy
point.  The authoritative lattice is checked through the explicit complete
alphabet table, so no function-valued quotient or hidden enumeration enters
runtime validation. -/
def ExactFiniteAdelicRauzyApproximant.checkedB
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (q : ExactFiniteAdelicRauzyApproximant A) : Bool :=
  prefixSuffixPathValidB σ q.path &&
  decide (T.latticeCoordinates q.lattice =
    T.latticeCoordinates (pathLatticeAddress σ q.path)) &&
  decide (q.powerBasis = latticePowerBasisVector rank T weight q.lattice) &&
  localTraceListValidB q.powerBasis ladders q.localTraces

/-! ## 3. Finite Rauzy patches -/

/-- A finite non-unimodular Rauzy patch is simply a caller-supplied finite path
list together with the exact adelic point computed for every listed path.  It
is the object an external renderer or exploration tool can consume. -/
structure ExactFiniteAdelicRauzyPatch (A : Type*) where
  paths : List (List (PrefixSuffixStep A))
  points : List (ExactFiniteAdelicRauzyApproximant A)

/-- Evaluate every explicitly supplied path.  This is a finite `map`, not a
prefix–suffix automaton search. -/
def buildExactFiniteAdelicRauzyPatch
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (paths : List (List (PrefixSuffixStep A))) :
    ExactFiniteAdelicRauzyPatch A where
  paths := paths
  points := paths.map
    (buildExactFiniteAdelicRauzyApproximant rank T σ weight ladders)

@[simp] theorem buildExactFiniteAdelicRauzyPatch_paths
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (paths : List (List (PrefixSuffixStep A))) :
    (buildExactFiniteAdelicRauzyPatch rank T σ weight ladders paths).paths =
      paths := rfl

@[simp] theorem buildExactFiniteAdelicRauzyPatch_points
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (paths : List (List (PrefixSuffixStep A))) :
    (buildExactFiniteAdelicRauzyPatch rank T σ weight ladders paths).points =
      paths.map
        (buildExactFiniteAdelicRauzyApproximant rank T σ weight ladders) := rfl

@[simp] theorem buildExactFiniteAdelicRauzyPatch_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (paths : List (List (PrefixSuffixStep A))) :
    (buildExactFiniteAdelicRauzyPatch rank T σ weight ladders paths).points.length =
      paths.length := by
  simp [buildExactFiniteAdelicRauzyPatch]

/-- Cheap end-to-end checker for a finite supplied patch.  It checks every
supplied path and every computed point, but never attempts to discover another
path or arithmetic witness. -/
def ExactFiniteAdelicRauzyPatch.checkedB
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (q : ExactFiniteAdelicRauzyPatch A) : Bool :=
  suppliedPathBatchValidB σ q.paths &&
  decide (q.points.length = q.paths.length) &&
  q.points.all
    (ExactFiniteAdelicRauzyApproximant.checkedB rank T σ weight ladders)

/-- Proof-facing patch correctness: all displayed paths are genuine and every
stored point is exactly the deterministic constructor result for its path. -/
def ExactFiniteAdelicRauzyPatch.Valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (q : ExactFiniteAdelicRauzyPatch A) : Prop :=
  (∀ path ∈ q.paths, PrefixSuffixPathValid σ path) ∧
  q.points = q.paths.map
    (buildExactFiniteAdelicRauzyApproximant rank T σ weight ladders)

/-- The patch builder needs only the literal path certificates; all arithmetic
fields are then deterministic computations from those paths.  Membership form is
used deliberately: it matches generated graph data directly and avoids a second
`List.Forall` adapter API. -/
theorem buildExactFiniteAdelicRauzyPatch_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (paths : List (List (PrefixSuffixStep A)))
    (hpaths : ∀ path ∈ paths, PrefixSuffixPathValid σ path) :
    (buildExactFiniteAdelicRauzyPatch rank T σ weight ladders paths).Valid
      rank T σ weight ladders := by
  exact ⟨hpaths, rfl⟩

/-- Semantic interpretation of an entire exact finite adelic patch agrees
pointwise with the paper's §18 graph-directed stable path realization.  The
constructor remains exact/finite; only this certificate enters `ℝ`. -/
theorem buildExactFiniteAdelicRauzyPatch_realizes_stable
    {σ : Substitution A} (P : PerronData σ)
    (rank : ℕ) (T : AlphabetTable A) (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (paths : List (List (PrefixSuffixStep A))) :
    (buildExactFiniteAdelicRauzyPatch rank T σ weight ladders paths).points.map
        (ExactFiniteAdelicRauzyApproximant.semanticStablePoint P) =
      paths.map (stablePathRealization P) := by
  simp [buildExactFiniteAdelicRauzyPatch,
    buildExactFiniteAdelicRauzyApproximant_realizes_stable]

/-! ## 4. Flat exact export boundary

The runtime objects above deliberately retain proof-friendly nested structures.
External renderers should not need to understand those structures.  The records
below flatten only already-computed exact data; there is no numerical embedding,
search, quotient choice, or completed local value in this interface.
-/

/-- Stable integer encoding of one alphabet symbol through the caller-supplied
complete alphabet table. -/
def AlphabetTable.symbolIndex (T : AlphabetTable A) (a : A) : ℕ :=
  T.letters.idxOf a

/-- Flat serializable prefix--suffix edge.  Full words are retained rather than
only lengths, so the exported certificate can be inspected independently. -/
structure ExportPrefixSuffixStep where
  parent : ℕ
  pre : List ℕ
  letter : ℕ
  suffix : List ℕ
  deriving Repr, DecidableEq

/-- Encode one already-supplied prefix--suffix step. -/
def AlphabetTable.exportStep (T : AlphabetTable A)
    (e : PrefixSuffixStep A) : ExportPrefixSuffixStep where
  parent := T.symbolIndex e.parent
  pre := e.pre.map T.symbolIndex
  letter := T.symbolIndex e.letter
  suffix := e.suffix.map T.symbolIndex

/-- Flat finite-place cylinder data.  The prime-ideal identity is preserved;
places above the same rational prime are never merged by serialization. -/
structure ExportPrimeIdealCylinder where
  placeId : ℕ
  prime : ℕ
  residueDegree : ℕ
  ramificationIndex : ℕ
  exponent : ℕ
  residues : ZVector
  deriving Repr, DecidableEq

/-- Forget only Lean's nested wrapper structure, not mathematical data. -/
def PrimeIdealCylinder.exportData
    (C : PrimeIdealCylinder) : ExportPrimeIdealCylinder where
  placeId := C.state.model.key.placeId
  prime := C.state.model.key.prime
  residueDegree := C.state.model.key.residueDegree
  ramificationIndex := C.state.model.key.ramificationIndex
  exponent := C.state.model.exponent
  residues := C.state.residues

/-- Exact renderer-facing payload for one finite adelic Rauzy point. -/
structure ExportFiniteAdelicRauzyPoint where
  path : List ExportPrefixSuffixStep
  latticeCoordinates : List ℤ
  powerBasis : ZVector
  localCylinders : List (List ExportPrimeIdealCylinder)
  deriving Repr, DecidableEq

/-- Flatten a certified constructor point into ordinary lists and integers. -/
def ExactFiniteAdelicRauzyApproximant.exportData
    (T : AlphabetTable A) (q : ExactFiniteAdelicRauzyApproximant A) :
    ExportFiniteAdelicRauzyPoint where
  path := q.path.map T.exportStep
  latticeCoordinates := T.latticeCoordinates q.lattice
  powerBasis := q.powerBasis
  localCylinders := q.localTraces.map
    (fun Tr => Tr.cylinders.map PrimeIdealCylinder.exportData)

/-- Flat exact patch payload. -/
structure ExportFiniteAdelicRauzyPatch where
  points : List ExportFiniteAdelicRauzyPoint
  deriving Repr, DecidableEq

/-- Export is a pure map over the already-built patch; it cannot discover or
change a witness. -/
def ExactFiniteAdelicRauzyPatch.exportData
    (T : AlphabetTable A) (q : ExactFiniteAdelicRauzyPatch A) :
    ExportFiniteAdelicRauzyPatch where
  points := q.points.map (ExactFiniteAdelicRauzyApproximant.exportData T)

omit [Fintype A] in
@[simp] theorem ExactFiniteAdelicRauzyPatch.exportData_length
    (T : AlphabetTable A) (q : ExactFiniteAdelicRauzyPatch A) :
    (q.exportData T).points.length = q.points.length := by
  simp [ExactFiniteAdelicRauzyPatch.exportData]

/-! ## 5. Concrete two-point non-unit patch -/


/-! ## 6. Intrinsic graph-directed patch levels

The recursion below is the graph-directed family of all
prefix--suffix cylinders at increasing depth, so enumerating those cylinders is
constructor output.  No proposition is being searched for: every emitted edge is
one literal occurrence from `AlphabetTable.steps`, and every path is retained as
part of the approximant.
-/

/-- All one-step transitions whose parent is the requested graph vertex. -/
def AlphabetTable.stepsFrom (T : AlphabetTable A) (σ : Substitution A)
    (root : A) : List (PrefixSuffixStep A) :=
  (T.steps σ).filter (fun e => decide (e.parent = root))

omit [Fintype A] in
/-- Forgetting the parent filter recovers membership in the certified one-level
transition table. -/
theorem AlphabetTable.mem_steps_of_mem_stepsFrom
    (T : AlphabetTable A) (σ : Substitution A) (root : A)
    {e : PrefixSuffixStep A} (he : e ∈ T.stepsFrom σ root) :
    e ∈ T.steps σ := by
  exact (List.mem_filter.mp he).1

omit [Fintype A] in
/-- Hence every edge emitted at a graph vertex carries its literal substitution
word decomposition. -/
theorem AlphabetTable.mem_stepsFrom_valid
    (T : AlphabetTable A) (σ : Substitution A) (root : A)
    {e : PrefixSuffixStep A} (he : e ∈ T.stepsFrom σ root) :
    e.Valid σ := by
  exact T.mem_steps_decomposition σ (T.mem_steps_of_mem_stepsFrom σ root he)

/-- Enumerate the actual graph-directed cylinder paths of a fixed depth starting
at one parent letter.  This recursion constructs the finite Rauzy approximant;
it is not used to discover a theorem witness. -/
def graphPathsFrom (T : AlphabetTable A) (σ : Substitution A) :
    ℕ → A → List (List (PrefixSuffixStep A))
  | 0, _ => [[]]
  | n + 1, root =>
      (T.stepsFrom σ root).flatMap (fun e =>
        (graphPathsFrom T σ n e.letter).map (fun tail => e :: tail))

omit [Fintype A] in
@[simp] theorem graphPathsFrom_zero
    (T : AlphabetTable A) (σ : Substitution A) (root : A) :
    graphPathsFrom T σ 0 root = [[]] := rfl

omit [Fintype A] in
@[simp] theorem graphPathsFrom_succ
    (T : AlphabetTable A) (σ : Substitution A) (n : ℕ) (root : A) :
    graphPathsFrom T σ (n + 1) root =
      (T.stepsFrom σ root).flatMap (fun e =>
        (graphPathsFrom T σ n e.letter).map (fun tail => e :: tail)) := rfl

/-- A generated path remembers which graph vertex it starts at.  The empty
level-zero cylinder is allowed at every root. -/
def PrefixSuffixPathStartsAt (root : A) :
    List (PrefixSuffixStep A) → Prop
  | [] => True
  | e :: _ => e.parent = root

omit [Fintype A] in
/-- Filtering the one-level transition table by a root really fixes the parent
of every retained edge. -/
theorem AlphabetTable.mem_stepsFrom_parent
    (T : AlphabetTable A) (σ : Substitution A) (root : A)
    {e : PrefixSuffixStep A} (he : e ∈ T.stepsFrom σ root) :
    e.parent = root := by
  have hroot := (List.mem_filter.mp he).2
  simpa [AlphabetTable.stepsFrom] using hroot

/-- Structural certificate for the intrinsic graph recursion.  Every emitted
path is a genuine prefix--suffix path, starts at the requested graph vertex,
and has exactly the requested cylinder depth.  This is constructor correctness,
not a Boolean-checker conversion and not a theorem-witness search. -/
theorem graphPathsFrom_mem_valid_start_length
    (T : AlphabetTable A) (σ : Substitution A) (n : ℕ) (root : A)
    {path : List (PrefixSuffixStep A)}
    (hpath : path ∈ graphPathsFrom T σ n root) :
    PrefixSuffixPathValid σ path ∧
      PrefixSuffixPathStartsAt root path ∧ path.length = n := by
  induction n generalizing root path with
  | zero =>
      have hnil : path = [] := by
        simpa [graphPathsFrom] using hpath
      subst path
      exact ⟨trivial, trivial, rfl⟩
  | succ n ih =>
      rw [graphPathsFrom_succ] at hpath
      rcases List.mem_flatMap.mp hpath with ⟨e, he, hmap⟩
      rcases List.mem_map.mp hmap with ⟨tail, htail, rfl⟩
      have heValid : e.Valid σ := T.mem_stepsFrom_valid σ root he
      have heParent : e.parent = root := T.mem_stepsFrom_parent σ root he
      rcases ih e.letter htail with ⟨htailValid, htailStart, htailLength⟩
      constructor
      · cases tail with
        | nil =>
            change e.Valid σ ∧ True
            exact ⟨heValid, trivial⟩
        | cons e' rest =>
            change e'.parent = e.letter at htailStart
            have hcompat : e.Compatible e' := htailStart.symm
            change e.Valid σ ∧ e.Compatible e' ∧
              PrefixSuffixPathValid σ (e' :: rest)
            exact ⟨heValid, hcompat, htailValid⟩
      · constructor
        · change e.parent = root
          exact heParent
        · simp [htailLength]

/-- Convenient projection of the structural graph certificate. -/
theorem graphPathsFrom_mem_valid_start
    (T : AlphabetTable A) (σ : Substitution A) (n : ℕ) (root : A)
    {path : List (PrefixSuffixStep A)}
    (hpath : path ∈ graphPathsFrom T σ n root) :
    PrefixSuffixPathValid σ path ∧ PrefixSuffixPathStartsAt root path := by
  rcases graphPathsFrom_mem_valid_start_length T σ n root hpath with
    ⟨hvalid, hstart, _⟩
  exact ⟨hvalid, hstart⟩

/-- Every path in a generated graph level is proof-valid, directly from the
constructor recursion. -/
theorem graphPathsFrom_all_valid
    (T : AlphabetTable A) (σ : Substitution A) (n : ℕ) (root : A) :
    ∀ path ∈ graphPathsFrom T σ n root, PrefixSuffixPathValid σ path := by
  intro path hpath
  exact (graphPathsFrom_mem_valid_start_length T σ n root hpath).1

/-- Build the complete finite adelic Rauzy patch at one graph vertex and one
cylinder depth.  The graph recursion produces the mathematical approximant;
the existing exact evaluator attaches lattice, algebraic, and prime-ideal
coordinates to every emitted cylinder. -/
def buildGraphDirectedRauzyPatchAtDepth
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A) : ExactFiniteAdelicRauzyPatch A :=
  buildExactFiniteAdelicRauzyPatch rank T σ weight ladders
    (graphPathsFrom T σ depth root)

@[simp] theorem buildGraphDirectedRauzyPatchAtDepth_paths
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A) :
    (buildGraphDirectedRauzyPatchAtDepth
      rank T σ weight ladders depth root).paths =
      graphPathsFrom T σ depth root := rfl

@[simp] theorem buildGraphDirectedRauzyPatchAtDepth_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A) :
    (buildGraphDirectedRauzyPatchAtDepth
      rank T σ weight ladders depth root).points.length =
      (graphPathsFrom T σ depth root).length := by
  simp [buildGraphDirectedRauzyPatchAtDepth]

/-- Every intrinsic graph-directed patch is certified without running a Boolean
validator: validity is an invariant of the path generator itself. -/
theorem buildGraphDirectedRauzyPatchAtDepth_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (root : A) :
    (buildGraphDirectedRauzyPatchAtDepth
      rank T σ weight ladders depth root).Valid
      rank T σ weight ladders := by
  apply buildExactFiniteAdelicRauzyPatch_valid
  exact graphPathsFrom_all_valid T σ depth root

/-- One root-labelled member of the complete graph-directed Rauzy family. -/
structure RootedFiniteAdelicRauzyPatch (A : Type*) where
  root : A
  patch : ExactFiniteAdelicRauzyPatch A

/-- Build the complete letter-indexed Rauzy family at a fixed cylinder depth.
The explicit alphabet table supplies the stable root ordering; no hidden
`Fintype` enumeration or choice is used. -/
def buildGraphDirectedRauzyFamilyAtDepth
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) : List (RootedFiniteAdelicRauzyPatch A) :=
  T.letters.map (fun root =>
    ⟨root, buildGraphDirectedRauzyPatchAtDepth
      rank T σ weight ladders depth root⟩)

@[simp] theorem buildGraphDirectedRauzyFamilyAtDepth_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) :
    (buildGraphDirectedRauzyFamilyAtDepth
      rank T σ weight ladders depth).length = T.letters.length := by
  simp [buildGraphDirectedRauzyFamilyAtDepth]

/-- Every tile retained in the complete generated family is a certified exact
patch.  Certification comes from the graph recursion, not from rerunning a
serialized-data checker. -/
theorem mem_buildGraphDirectedRauzyFamilyAtDepth_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) {q : RootedFiniteAdelicRauzyPatch A}
    (hq : q ∈ buildGraphDirectedRauzyFamilyAtDepth
      rank T σ weight ladders depth) :
    q.patch.Valid rank T σ weight ladders := by
  rcases List.mem_map.mp hq with ⟨root, _hroot, hq⟩
  subst q
  exact buildGraphDirectedRauzyPatchAtDepth_valid
    rank T σ weight ladders depth root

/-- Completeness of the explicit alphabet table becomes completeness of the
root-labelled Rauzy family: every alphabet symbol has a generated tile. -/
theorem exists_mem_buildGraphDirectedRauzyFamilyAtDepth_root
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) (a : A) :
    ∃ q ∈ buildGraphDirectedRauzyFamilyAtDepth
        rank T σ weight ladders depth,
      q.root = a := by
  let q : RootedFiniteAdelicRauzyPatch A :=
    ⟨a, buildGraphDirectedRauzyPatchAtDepth
      rank T σ weight ladders depth a⟩
  refine ⟨q, ?_, rfl⟩
  apply List.mem_map.mpr
  exact ⟨a, T.complete a, rfl⟩

/-! ## 7. Certified depth towers

A single depth is enough to render one finite graph-directed approximant, but the
constructive Rauzy object is the *sequence* of those approximants.  The tower
below is therefore permanent constructor output.  It does not search for a
witness and it does not take a limit inside the runtime: it simply exposes all
finite levels `0,...,maxDepth`, each of which is already structurally certified.
-/

/-- One depth-labelled complete Rauzy family. -/
structure DepthRauzyFamily (A : Type*) where
  depth : ℕ
  tiles : List (RootedFiniteAdelicRauzyPatch A)

/-- Build one labelled level of the complete graph-directed family. -/
def buildDepthRauzyFamily
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) : DepthRauzyFamily A where
  depth := depth
  tiles := buildGraphDirectedRauzyFamilyAtDepth
    rank T σ weight ladders depth

@[simp] theorem buildDepthRauzyFamily_depth
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) :
    (buildDepthRauzyFamily rank T σ weight ladders depth).depth = depth := rfl

@[simp] theorem buildDepthRauzyFamily_tiles_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) :
    (buildDepthRauzyFamily rank T σ weight ladders depth).tiles.length =
      T.letters.length := by
  simp [buildDepthRauzyFamily]

/-- Every tile of a depth-labelled level inherits the structural path
certificate of the graph generator. -/
theorem mem_buildDepthRauzyFamily_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (depth : ℕ) {q : RootedFiniteAdelicRauzyPatch A}
    (hq : q ∈ (buildDepthRauzyFamily
      rank T σ weight ladders depth).tiles) :
    q.patch.Valid rank T σ weight ladders := by
  exact mem_buildGraphDirectedRauzyFamilyAtDepth_valid
    rank T σ weight ladders depth hq

/-- Finite constructor tower through `maxDepth`.  `List.range (maxDepth+1)` is an
explicit deterministic depth schedule, not a convergence/existence argument. -/
def buildFiniteRauzyTower
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (maxDepth : ℕ) : List (DepthRauzyFamily A) :=
  (List.range (maxDepth + 1)).map
    (buildDepthRauzyFamily rank T σ weight ladders)

@[simp] theorem buildFiniteRauzyTower_length
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (maxDepth : ℕ) :
    (buildFiniteRauzyTower rank T σ weight ladders maxDepth).length =
      maxDepth + 1 := by
  simp [buildFiniteRauzyTower]

/-- Every tile appearing anywhere in the finite tower is proof-valid.  The tower
therefore exposes a renderer-ready sequence of exact approximants whose
correctness does not depend on rerunning a Boolean validator. -/
theorem mem_buildFiniteRauzyTower_tile_valid
    (rank : ℕ) (T : AlphabetTable A) (σ : Substitution A)
    (weight : A → ZVector)
    (ladders : List DisplayedPrimeIdealPrecisionLadder)
    (maxDepth : ℕ) {level : DepthRauzyFamily A}
    (hlevel : level ∈ buildFiniteRauzyTower
      rank T σ weight ladders maxDepth)
    {q : RootedFiniteAdelicRauzyPatch A} (hq : q ∈ level.tiles) :
    q.patch.Valid rank T σ weight ladders := by
  rcases List.mem_map.mp hlevel with ⟨depth, _hdepth, hlevelEq⟩
  subst level
  exact mem_buildDepthRauzyFamily_valid
    rank T σ weight ladders depth hq



end Foundations.FiniteAdelicCarrier.Executable
