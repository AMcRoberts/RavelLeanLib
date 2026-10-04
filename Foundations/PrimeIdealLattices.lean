import Mathlib
import Foundations.AdelicPowerBasis

/-!
# Displayed HNF lattices and prime-ideal-power quotient models

Pure lattice arithmetic over `ExactPowerBasisRing`: displayed HNF lattices
(`DisplayedHNFLattice`) with span-containment/equality certificates for
checking ideal-power products without performing HNF reduction in Lean, and
the resulting finite quotient models `O/𝔭^N` (`PrimeIdealPowerQuotientModel`,
`PrimeIdealQuotientState`).

Promoted from the former `BargeKwapiszGeometricTheory` scratch workbench; the retired scratch path is historical provenance, not a current import: this
material depends only on `Foundations.AdelicPowerBasis` (`ZVector`,
`ExactPowerBasisRing`), never on any substitution, path, or alphabet data.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable

/-! ## 2. Displayed HNF lattices and tiny span certificates -/

/-- Full-rank lattice displayed by HNF columns.  The HNF itself is development
output; Lean only checks its finite shape and the certificates relating it to
ideal products. -/
structure DisplayedHNFLattice where
  rank : ℕ
  basis : List ZVector
  deriving Repr, DecidableEq

namespace DisplayedHNFLattice

/-- Every displayed basis column is coordinatewise divisible by `d`. -/
def BasisCoordinatesDivisibleBy (L : DisplayedHNFLattice) (d : ℤ) : Prop :=
  ∀ j, j < L.basis.length → ∀ i,
    d ∣ zcoeff (L.basis.getD j []) i

/-- Diagonal entry of the displayed HNF column. -/
def diag (L : DisplayedHNFLattice) (j : ℕ) : ℤ :=
  zcoeff (L.basis.getD j []) j

/-- Triangular integer generators, allowing zero columns for missing pivots.
This validates the HNF presentation rather than a finite quotient. -/
def presentationValid (L : DisplayedHNFLattice) : Bool :=
  decide (L.basis.length = L.rank) &&
  (List.range L.rank).all (fun j =>
    let col := L.basis.getD j []
    decide (col.length = L.rank) &&
    decide (0 ≤ L.diag j) &&
    (List.range L.rank).all (fun i =>
      decide (L.diag j = 0 → zcoeff col i = 0) &&
      decide (j < i → zcoeff col i = 0)))

/-- Missing pivots are retained at their original coordinate indices. -/
def missingPivots (L : DisplayedHNFLattice) : List ℕ :=
  (List.range L.rank).filter (fun j => decide (L.diag j = 0))

@[simp] theorem mem_missingPivots_iff (L : DisplayedHNFLattice) (j : ℕ) :
    j ∈ L.missingPivots ↔ j < L.rank ∧ L.diag j = 0 := by
  simp [missingPivots]

/-- The generated rank; `rank` itself is the ambient coordinate dimension. -/
def generatedRank (L : DisplayedHNFLattice) : ℕ :=
  L.rank - L.missingPivots.length

/-- Full-rank shape check required by finite-quotient consumers. A valid
rank-deficient `presentationValid` result intentionally fails this check.
Canonical reduction bounds above the diagonal are not needed by the reducer. -/
def shapeValid (L : DisplayedHNFLattice) : Bool :=
  decide (L.basis.length = L.rank) &&
  (List.range L.rank).all (fun j =>
    let col := L.basis.getD j []
    decide (col.length = L.rank) &&
    decide (0 < L.diag j) &&
    (List.range L.rank).all (fun i =>
      if j < i then decide (zcoeff col i = 0) else true))

/-- A retained zero pivot is a certificate that the full-rank check cannot
succeed. It does not invalidate the rank-deficient HNF presentation. -/
theorem shapeValid_eq_false_of_zero_diagonal (L : DisplayedHNFLattice)
    (j : Fin L.rank) (hj : L.diag j = 0) : L.shapeValid = false := by
  apply Bool.eq_false_of_not_eq_true
  intro h
  simp only [shapeValid, Bool.and_eq_true] at h
  have hcol := List.all_eq_true.mp h.2 j.val (by simp [j.isLt])
  simp only [Bool.and_eq_true] at hcol
  have hp : 0 < L.diag j := of_decide_eq_true hcol.1.2
  omega


/-- Index of a full-rank triangular HNF lattice. -/
def index (L : DisplayedHNFLattice) : ℕ :=
  (List.range L.rank).foldl (fun acc j => acc * (L.diag j).natAbs) 1

/-- One elimination step in the canonical quotient reducer.  On a valid HNF we
process columns from the last diagonal upward; subtracting column `j` cannot
change a coordinate already reduced at an index greater than `j`. -/
def reduceAt (L : DisplayedHNFLattice) (x : ZVector) (j : ℕ) : ZVector :=
  let col := L.basis.getD j []
  let d := L.diag j
  if d = 0 then znormalize L.rank x
  else
    let r := zcoeff x j % d
    let q := (zcoeff x j - r) / d
    zsub L.rank x (zscale L.rank q col)

/-- Canonical representative of an exact power-basis vector modulo the displayed
ideal lattice. -/
def reduce (L : DisplayedHNFLattice) (x : ZVector) : ZVector :=
  (List.range L.rank).reverse.foldl (fun acc j => L.reduceAt acc j)
    (znormalize L.rank x)

end DisplayedHNFLattice

/-- Exact integer linear combination of a displayed generator list. -/
def zlinComb (rank : ℕ) (gens : List ZVector) (coeffs : List ℤ) : ZVector :=
  (List.range gens.length).foldl
    (fun acc i => zadd rank acc
      (zscale rank (coeffs.getD i 0) (gens.getD i [])))
    (zzero rank)

/-- Certificate that every target generator is in the integer span of the
source generators.  Coefficients are printed once by the diagnostic and then
checked forever. -/
structure SpanContainmentCertificate where
  coeffs : List (List ℤ)
  deriving Repr, DecidableEq

/-- Finite checker for a displayed span-containment witness. -/
def SpanContainmentCertificate.valid
    (rank : ℕ) (source target : List ZVector)
    (C : SpanContainmentCertificate) : Bool :=
  decide (C.coeffs.length = target.length) &&
  (List.range target.length).all (fun j =>
    decide (zlinComb rank source (C.coeffs.getD j []) =
      znormalize rank (target.getD j [])))

/-- Bidirectional span certificate for equality of two displayed lattices. -/
structure SpanEqualityCertificate where
  /-- Each vector of the left list as a combination of the right list. -/
  leftFromRight : SpanContainmentCertificate
  /-- Each vector of the right list as a combination of the left list. -/
  rightFromLeft : SpanContainmentCertificate
  deriving Repr, DecidableEq

/-- Checker for equality of the two generated integer lattices. -/
def SpanEqualityCertificate.valid
    (rank : ℕ) (left right : List ZVector)
    (C : SpanEqualityCertificate) : Bool :=
  C.leftFromRight.valid rank right left &&
    C.rightFromLeft.valid rank left right

/-! ### Scale-covariance of the finite span certificates

A checked span certificate, once verified at one scale, re-verifies at every
integer scale of *both* sides with the *same* printed coefficients: `zlinComb`
is ℤ-linear in its generator list, exactly as `ExactPowerBasisRing.mul` is
ℤ-bilinear (`mul_zscale_left` in `Foundations.AdelicPowerBasis`). This is what
lets one checked base step certify every scaled copy of that step, for *any*
`ExactPowerBasisRing`, not one concrete ring. -/

/-- `zlinComb` is ℤ-linear in its generator list. -/
theorem zlinComb_zscale (rank : ℕ) (a : ℤ) (gens : List ZVector) (coeffs : List ℤ) :
    zlinComb rank (gens.map (zscale rank a)) coeffs =
      zscale rank a (zlinComb rank gens coeffs) := by
  unfold zlinComb
  rw [List.length_map]
  suffices hgen : ∀ l : List ℕ, (∀ i ∈ l, i < gens.length) → ∀ acc : ZVector,
      l.foldl (fun acc i => zadd rank acc
        (zscale rank (coeffs.getD i 0) ((gens.map (zscale rank a)).getD i [])))
        (zscale rank a acc) =
      zscale rank a
        (l.foldl (fun acc i => zadd rank acc
          (zscale rank (coeffs.getD i 0) (gens.getD i []))) acc) by
    have hstart : zscale rank a (zzero rank) = zzero rank := by
      apply zvector_ext_of_length_of_coeff
        (zscale_length _ _ _) (zzero_length _)
      intro i hi
      rw [zcoeff_zscale_of_lt _ _ _ _ hi, zcoeff_zzero_of_lt _ _ hi, mul_zero]
    have hbound : ∀ i ∈ List.range gens.length, i < gens.length :=
      fun i hi => by simpa using hi
    have := hgen (List.range gens.length) hbound (zzero rank)
    rw [hstart] at this
    exact this
  intro l
  induction l with
  | nil => intro _ acc; rfl
  | cons i tail ih =>
      intro hbound acc
      simp only [List.foldl_cons]
      have hi : i < gens.length := hbound i (by simp)
      have htail : ∀ j ∈ tail, j < gens.length := fun j hj => hbound j (by simp [hj])
      have hgeti : (gens.map (zscale rank a)).getD i [] = zscale rank a (gens.getD i []) := by
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
          List.getElem_map]
      rw [hgeti]
      have hcomm : zscale rank (coeffs.getD i 0) (zscale rank a (gens.getD i [])) =
          zscale rank a (zscale rank (coeffs.getD i 0) (gens.getD i [])) := by
        rw [zscale_zscale, zscale_zscale, mul_comm (coeffs.getD i 0) a]
      have hstep : zadd rank (zscale rank a acc)
          (zscale rank (coeffs.getD i 0) (zscale rank a (gens.getD i []))) =
        zscale rank a (zadd rank acc
          (zscale rank (coeffs.getD i 0) (gens.getD i []))) := by
        rw [hcomm, zscale_zadd]
      rw [hstep]
      exact ih htail _

/-- A checked containment certificate re-verifies with the same coefficients
after scaling both the source and target lists by any fixed integer. -/
theorem SpanContainmentCertificate.valid_zscale
    (rank : ℕ) (a : ℤ) (source target : List ZVector) (C : SpanContainmentCertificate)
    (hvalid : C.valid rank source target = true) :
    C.valid rank (source.map (zscale rank a)) (target.map (zscale rank a)) = true := by
  unfold SpanContainmentCertificate.valid at hvalid ⊢
  simp only [Bool.and_eq_true, List.length_map] at hvalid ⊢
  refine ⟨hvalid.1, ?_⟩
  apply List.all_eq_true.mpr
  intro j hj
  have hjlt : j < target.length := List.mem_range.mp hj
  have hjB := (List.all_eq_true.mp hvalid.2) j hj
  have heq : zlinComb rank source (C.coeffs.getD j []) = znormalize rank (target.getD j []) :=
    of_decide_eq_true hjB
  have htargetget : (target.map (zscale rank a)).getD j [] = zscale rank a (target.getD j []) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hjlt), List.getD_eq_getElem _ _ hjlt,
      List.getElem_map]
  rw [decide_eq_true_eq]
  calc zlinComb rank (source.map (zscale rank a)) (C.coeffs.getD j [])
      = zscale rank a (zlinComb rank source (C.coeffs.getD j [])) :=
        zlinComb_zscale rank a source _
    _ = zscale rank a (znormalize rank (target.getD j [])) := by rw [heq]
    _ = znormalize rank (zscale rank a (target.getD j [])) := (znormalize_zscale rank a _).symm
    _ = znormalize rank ((target.map (zscale rank a)).getD j []) := by rw [htargetget]

/-- Hence a checked equality certificate re-verifies after scaling both sides
by the same fixed integer, with the same coefficients. -/
theorem SpanEqualityCertificate.valid_zscale
    (rank : ℕ) (a : ℤ) (left right : List ZVector) (C : SpanEqualityCertificate)
    (hvalid : C.valid rank left right = true) :
    C.valid rank (left.map (zscale rank a)) (right.map (zscale rank a)) = true := by
  unfold SpanEqualityCertificate.valid at hvalid ⊢
  simp only [Bool.and_eq_true] at hvalid ⊢
  exact ⟨C.leftFromRight.valid_zscale rank a right left hvalid.1,
    C.rightFromLeft.valid_zscale rank a left right hvalid.2⟩

/-- Ring multiplication's product-generator list is ℤ-linear in its left
argument: scaling every generator of the left ideal by `a` scales every
product generator by `a`, for any ring, any generator lists. -/
theorem ExactPowerBasisRing.productGenerators_zscale_left
    (R : ExactPowerBasisRing) (a : ℤ) (I J : List ZVector) :
    R.productGenerators (I.map (zscale R.rank a)) J =
      (R.productGenerators I J).map (zscale R.rank a) := by
  unfold ExactPowerBasisRing.productGenerators
  induction I with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append]
      rw [ih]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro y _
      exact (R.mul_zscale_left a x y)

/-- One certified ideal-power multiplication step.  The expensive operation
"put these product generators into HNF" is *not* performed in Lean.  Instead we
multiply exactly, then check the displayed HNF by the two finite span witnesses. -/
structure DisplayedIdealPowerStep where
  previous : DisplayedHNFLattice
  primeIdeal : DisplayedHNFLattice
  next : DisplayedHNFLattice
  spanCertificate : SpanEqualityCertificate
  deriving Repr, DecidableEq

/-- Exact finite checker for one displayed ideal-power step. -/
def DisplayedIdealPowerStep.valid
    (R : ExactPowerBasisRing) (S : DisplayedIdealPowerStep) : Bool :=
  decide (S.previous.rank = R.rank) &&
  decide (S.primeIdeal.rank = R.rank) &&
  decide (S.next.rank = R.rank) &&
  S.previous.shapeValid && S.primeIdeal.shapeValid && S.next.shapeValid &&
  S.spanCertificate.valid R.rank
    (R.productGenerators S.previous.basis S.primeIdeal.basis)
    S.next.basis

/-! ## 3. Correct finite local runtime: quotient by a displayed `𝔭^N` lattice -/

/-- Identity of one selected prime ideal.  Distinct prime ideals above the same
rational prime remain distinct constructor places. -/
structure PrimeIdealPlaceKey where
  placeId : ℕ
  prime : ℕ
  residueDegree : ℕ
  ramificationIndex : ℕ
  deriving Repr, DecidableEq

/-- One checked finite quotient model `O / 𝔭^N`, represented by a displayed HNF
basis of `𝔭^N` in the integral power basis. -/
structure PrimeIdealPowerQuotientModel where
  key : PrimeIdealPlaceKey
  exponent : ℕ
  idealPower : DisplayedHNFLattice
  deriving Repr, DecidableEq

namespace PrimeIdealPowerQuotientModel


/-- Necessary cardinality check: `|O/𝔭^N| = p^(fN)`.  Combined with the
span certificates proving the displayed lattice is actually `𝔭^N`, this is the
correct finite-place size, including ramified cases. -/
def expectedIndex (M : PrimeIdealPowerQuotientModel) : ℕ :=
  M.key.prime ^ (M.key.residueDegree * M.exponent)

/- TODO: make this fully general.

Retain rank-deficient integer quotients and support geometric quotients that
are infinite but compact, instead of treating the finite-index requirement
below as a requirement for pure discrete spectrum itself.

Regression input: ambient additive group E = ℝ; lattice Λ = ℤ, embedded in
ℝ; quotient X = ℝ/ℤ; normalized Haar probability measure on X; rotation
parameter α = Real.sqrt 2 - 1; dynamics T([x]) = [x + α]. This irrational
circle rotation has pure discrete spectrum: the characters
χ_k([x]) = exp(2π i k x), k ∈ ℤ, form an orthonormal basis of L²(X), with
χ_k ∘ T = exp(2π i k α) χ_k. Test that the infinite quotient is retained and
that the construction does not reject this spectral conclusion merely
because the carrier is infinite. These are geometric input parameters,
not a DT coefficient relation or a fabricated finite prime-power model.

Also retain the integer rank-deficiency regression rel = [0, 1, 2], whose
companion HNF is [[0,0,0], [2,1,0], [1,0,1]] and whose integer quotient is
ℤ. Its failed finite-quotient check alone must not assert spectral failure.
-/

/-- Cheap model sanity check. -/
def validIndex (M : PrimeIdealPowerQuotientModel) : Bool :=
  M.idealPower.shapeValid && decide (M.idealPower.index = M.expectedIndex)


/-- The finite-quotient consumer rejects a missing pivot with an exact
full-rank obstruction, while retaining its input lattice. -/
theorem validIndex_eq_false_of_zero_diagonal (M : PrimeIdealPowerQuotientModel)
    (j : Fin M.idealPower.rank) (hj : M.idealPower.diag j = 0) :
    M.validIndex = false := by
  simp [validIndex, M.idealPower.shapeValid_eq_false_of_zero_diagonal j hj]

theorem validIndex_eq_false_of_mem_missingPivots (M : PrimeIdealPowerQuotientModel)
    (j : ℕ) (hj : j ∈ M.idealPower.missingPivots) : M.validIndex = false := by
  obtain ⟨hbound, hzero⟩ := (M.idealPower.mem_missingPivots_iff j).mp hj
  exact M.validIndex_eq_false_of_zero_diagonal ⟨j, hbound⟩ hzero

/-- Canonical finite quotient representative. -/
def reduce (M : PrimeIdealPowerQuotientModel) (x : ZVector) : ZVector :=
  M.idealPower.reduce x

end PrimeIdealPowerQuotientModel

/-- Serializable exact state in one prime-ideal-power quotient. -/
structure PrimeIdealQuotientState where
  model : PrimeIdealPowerQuotientModel
  residues : ZVector
  deriving Repr, DecidableEq

/-- Construct one finite local state from an exact power-basis vector. -/
def PrimeIdealPowerQuotientModel.stateOfVector
    (M : PrimeIdealPowerQuotientModel) (x : ZVector) : PrimeIdealQuotientState where
  model := M
  residues := M.reduce x

/-- Executable cross-precision relation.  The high state is first interpreted as
its canonical integral representative and then reduced by the lower ideal
power.  No p-adic completion or quotient representative choice appears here. -/
def PrimeIdealQuotientState.reducesToB
    (low high : PrimeIdealQuotientState) : Bool :=
  decide (low.model.key = high.model.key) &&
  decide (low.model.exponent ≤ high.model.exponent) &&
  decide (low.residues = low.model.reduce high.residues)

/-- A displayed certificate that the higher-precision ideal-power lattice lies
inside the lower-precision one.  `containment` expresses every HNF basis vector
of `fine` as an integer combination of the HNF basis of `coarse`. -/
structure DisplayedPrimeIdealRefinement where
  coarse : PrimeIdealPowerQuotientModel
  fine : PrimeIdealPowerQuotientModel
  containment : SpanContainmentCertificate
  deriving Repr, DecidableEq

namespace DisplayedPrimeIdealRefinement

/-- Finite checker for a displayed ideal-power refinement.  The expensive HNF
computation happened outside the permanent proof; Lean only checks the printed
integer-span witness and place/exponent metadata. -/
def validB (R : DisplayedPrimeIdealRefinement) : Bool :=
  decide (R.coarse.key = R.fine.key) &&
  decide (R.coarse.exponent ≤ R.fine.exponent) &&
  R.coarse.idealPower.shapeValid && R.fine.idealPower.shapeValid &&
  R.containment.valid R.coarse.idealPower.rank
    R.coarse.idealPower.basis R.fine.idealPower.basis

/-- Concrete cylinder refinement for one exact algebraic vector.  This check is
pointwise and executable: both residues are recomputed from the same exact
vector, and then the fine residue is reduced by the coarse model. -/
def sourceRefinesB (R : DisplayedPrimeIdealRefinement) (x : ZVector) : Bool :=
  R.validB &&
  let low := R.coarse.stateOfVector x
  let high := R.fine.stateOfVector x
  low.reducesToB high

end DisplayedPrimeIdealRefinement
/-- A finite local cylinder is exactly a residue class in one checked
`O/𝔭^N` model.  This is executable constructor data, not a completed local
field element. -/
structure PrimeIdealCylinder where
  state : PrimeIdealQuotientState
  deriving Repr, DecidableEq

namespace PrimeIdealCylinder

/-- Exact vector membership in the cylinder. -/
def containsVectorB (C : PrimeIdealCylinder) (x : ZVector) : Bool :=
  decide (C.state.model.reduce x = C.state.residues)

/-- Cylinder obtained from an exact algebraic vector. -/
def ofVector (M : PrimeIdealPowerQuotientModel) (x : ZVector) : PrimeIdealCylinder where
  state := M.stateOfVector x

/-- A vector always belongs to the cylinder obtained by reducing that vector. -/
theorem ofVector_contains (M : PrimeIdealPowerQuotientModel) (x : ZVector) :
    (ofVector M x).containsVectorB x = true := by
  simp [ofVector, containsVectorB, PrimeIdealPowerQuotientModel.stateOfVector]

/-- Executable refinement test between two concrete cylinders. -/
def refinesB (coarse fine : PrimeIdealCylinder) : Bool :=
  coarse.state.reducesToB fine.state

end PrimeIdealCylinder
/-- Adjacent refinement checker for an ordered list of finite cylinders. -/
def cylinderChainValidB : List PrimeIdealCylinder → Bool
  | [] => true
  | [_] => true
  | coarse :: fine :: rest =>
      coarse.refinesB fine && cylinderChainValidB (fine :: rest)

/-- Finite precision trace emitted for one exact algebraic address. -/
structure FinitePrimeIdealCylinderTrace where
  exactVector : ZVector
  cylinders : List PrimeIdealCylinder
  deriving Repr, DecidableEq

namespace FinitePrimeIdealCylinderTrace

/-- Every cylinder in the trace contains the same exact source vector, and the
listed precisions refine successively. -/
def validB (T : FinitePrimeIdealCylinderTrace) : Bool :=
  T.cylinders.all (fun C => C.containsVectorB T.exactVector) &&
  cylinderChainValidB T.cylinders

/-- Build a trace from explicitly supplied quotient models.  The models are not
searched for; they are displayed/certified project data. -/
def ofModels (models : List PrimeIdealPowerQuotientModel) (x : ZVector) :
    FinitePrimeIdealCylinderTrace where
  exactVector := x
  cylinders := models.map (fun M => PrimeIdealCylinder.ofVector M x)

end FinitePrimeIdealCylinderTrace

/-- Check that a displayed list of adjacent refinement certificates really
links the displayed quotient models in order.  This is a checker for printed
data, not an HNF/ideal-power search. -/
def precisionLadderLinksB :
    List PrimeIdealPowerQuotientModel →
      List DisplayedPrimeIdealRefinement → Bool
  | [], [] => true
  | [_], [] => true
  | m0 :: m1 :: rest, r :: rs =>
      decide (r.coarse = m0) &&
      decide (r.fine = m1) &&
      r.validB &&
      precisionLadderLinksB (m1 :: rest) rs
  | _, _ => false

/-- A finite prefix of one selected prime-ideal completion tower.  The models
and every adjacent containment certificate are supplied explicitly by the
development-time arithmetic tool and checked permanently by Lean. -/
structure DisplayedPrimeIdealPrecisionLadder where
  models : List PrimeIdealPowerQuotientModel
  refinements : List DisplayedPrimeIdealRefinement
  deriving Repr, DecidableEq

namespace DisplayedPrimeIdealPrecisionLadder

/-- The displayed quotient models have the right finite indices and the
displayed refinements link them in order. -/
def validB (L : DisplayedPrimeIdealPrecisionLadder) : Bool :=
  L.models.all (fun M => M.validIndex) &&
  precisionLadderLinksB L.models L.refinements

/-- Reduce one exact algebraic vector at every displayed precision. -/
def trace (L : DisplayedPrimeIdealPrecisionLadder) (x : ZVector) :
    FinitePrimeIdealCylinderTrace :=
  FinitePrimeIdealCylinderTrace.ofModels L.models x

/-- Executable check that one exact vector produces a coherent trace through a
displayed valid ladder.  This does not search for either the models or the
vector. -/
def sourceTraceValidB (L : DisplayedPrimeIdealPrecisionLadder)
    (x : ZVector) : Bool :=
  L.validB && (L.trace x).validB

end DisplayedPrimeIdealPrecisionLadder
/-- For each displayed HNF basis vector of `𝔭^N`, record integer coefficients
expressing its `β`-multiple in the same HNF basis.  This is precisely the finite
certificate needed for multiplication by `β` to descend to `O/𝔭^N`.

The coefficients are printed once by the arithmetic diagnostic and checked by
Lean forever; no lattice-membership search is retained here. -/
structure BetaIdealStabilityCertificate where
  coeffs : List (List ℤ)
  deriving Repr, DecidableEq

namespace BetaIdealStabilityCertificate

/-- Exact finite checker for a displayed `β 𝔭^N ⊆ 𝔭^N` witness. -/
def validB (R : ExactPowerBasisRing)
    (M : PrimeIdealPowerQuotientModel)
    (C : BetaIdealStabilityCertificate) : Bool :=
  decide (M.idealPower.rank = R.rank) &&
  decide (C.coeffs.length = M.idealPower.basis.length) &&
  (List.range M.idealPower.basis.length).all (fun j =>
    decide
      (zlinComb R.rank M.idealPower.basis (C.coeffs.getD j []) =
        R.betaMul (M.idealPower.basis.getD j [])))

end BetaIdealStabilityCertificate

/-- One selected finite quotient together with the displayed proof that the
algebraic expansion `β` acts on it.  This is executable finite-place data; it
is not a completed local field. -/
structure PrimeIdealAffineRuntime where
  ring : ExactPowerBasisRing
  model : PrimeIdealPowerQuotientModel
  betaStability : BetaIdealStabilityCertificate
  deriving Repr, DecidableEq

namespace PrimeIdealAffineRuntime

/-- Permanent checker for the displayed quotient and its `β`-stability data. -/
def validB (Q : PrimeIdealAffineRuntime) : Bool :=
  Q.model.validIndex && Q.betaStability.validB Q.ring Q.model

/-- Exact quotient state of an integral power-basis vector. -/
def stateOfVector (Q : PrimeIdealAffineRuntime) (x : ZVector) :
    PrimeIdealQuotientState :=
  Q.model.stateOfVector x

/-- Executable multiplication by `β` on the canonical finite quotient
representative.  `betaStability` is the certificate that this operation has the
intended quotient meaning. -/
def betaState (Q : PrimeIdealAffineRuntime)
    (s : PrimeIdealQuotientState) : PrimeIdealQuotientState :=
  Q.model.stateOfVector (Q.ring.betaMul s.residues)

/-- Exact affine local step `digit + β x`, followed by canonical reduction
modulo the displayed `𝔭^N` lattice. -/
def affineState (Q : PrimeIdealAffineRuntime)
    (digit : ZVector) (s : PrimeIdealQuotientState) :
    PrimeIdealQuotientState :=
  Q.model.stateOfVector
    (zadd Q.ring.rank digit (Q.ring.betaMul s.residues))

/-- The one quotient-homomorphism law needed by the recursive local evaluator.
Starting from an arbitrary exact integral vector `x`, one may either reduce
`x` first and perform the local affine step on its canonical representative, or
perform the exact affine step first and reduce only afterwards.

For a genuine ideal-power quotient this follows from:
* canonical HNF reduction represents congruence modulo the displayed lattice;
* the displayed beta-stability certificate proves `β 𝔭^N ⊆ 𝔭^N`.

Keeping this as a named proposition makes the remaining hard proof surface
explicit instead of hiding it in per-instance computation. -/
def AffineReductionCompatible (Q : PrimeIdealAffineRuntime) : Prop :=
  ∀ (digit x : ZVector),
    Q.affineState digit (Q.stateOfVector x) =
      Q.stateOfVector
        (zadd Q.ring.rank digit (Q.ring.betaMul x))

end PrimeIdealAffineRuntime

/-! ## 10. HNF quotient semantics: reduction preserves the lattice coset

This is the hard finite-place seam.  We first interpret every serialized vector
as a genuine rank-indexed integer vector and the displayed HNF columns as the
submodule they generate.  The executable reducer is then proved to stay in the
same coset one elimination step at a time.  Canonical uniqueness of the HNF
box is the next theorem needed to turn coset preservation into reducer
invariance. -/

/-- Semantic fixed-rank interpretation of a serialized integer vector. -/
def zfun (n : ℕ) (x : ZVector) : Fin n → ℤ :=
  fun i => zcoeff x i

@[simp] theorem zfun_znormalize (n : ℕ) (x : ZVector) :
    zfun n (znormalize n x) = zfun n x := by
  funext i
  exact zcoeff_znormalize_of_lt n i x i.isLt

@[simp] theorem zfun_zzero (n : ℕ) : zfun n (zzero n) = 0 := by
  funext i
  simp [zfun, i.isLt]

@[simp] theorem zfun_zadd (n : ℕ) (x y : ZVector) :
    zfun n (zadd n x y) = zfun n x + zfun n y := by
  funext i
  simp [zfun, i.isLt]

@[simp] theorem zcoeff_zsub_of_lt
    (n i : ℕ) (x y : ZVector) (hi : i < n) :
    zcoeff (zsub n x y) i = zcoeff x i - zcoeff y i := by
  change ((List.range n).map (fun k => zcoeff x k - zcoeff y k)).getD i 0 = _
  rw [List.getD_eq_getElem _ 0 (by simp [hi])]
  simp [hi]

@[simp] theorem zsub_length (n : ℕ) (x y : ZVector) :
    (zsub n x y).length = n := by
  simp [zsub]

@[simp] theorem zfun_zsub (n : ℕ) (x y : ZVector) :
    zfun n (zsub n x y) = zfun n x - zfun n y := by
  funext i
  simp [zfun, i.isLt]

@[simp] theorem zfun_zscale (n : ℕ) (a : ℤ) (x : ZVector) :
    zfun n (zscale n a x) = a • zfun n x := by
  funext i
  simp [zfun, i.isLt, smul_eq_mul]

/-- Multiplication by beta also commutes with fixed-rank subtraction. -/
theorem ExactPowerBasisRing.betaMul_zsub
    (R : ExactPowerBasisRing) (x y : ZVector) :
    R.betaMul (zsub R.rank x y) =
      zsub R.rank (R.betaMul x) (R.betaMul y) := by
  apply zvector_ext_of_length_of_coeff (n := R.rank)
  · exact R.betaMul_length _
  · simp
  · intro i hi
    have htop : R.rank - 1 < R.rank := by omega
    rw [R.zcoeff_betaMul_of_lt _ i hi, zcoeff_zsub_of_lt _ _ _ _ hi,
      R.zcoeff_betaMul_of_lt _ i hi, R.zcoeff_betaMul_of_lt _ i hi]
    by_cases hi0 : i = 0
    · simp [hi0, htop]
      ring
    · have him1 : i - 1 < R.rank := by omega
      simp [hi0, him1, htop]
      ring

/-- Canonical serialization of a semantic rank-indexed integer vector. -/
def zvectorOfFun (n : ℕ) (f : Fin n → ℤ) : ZVector :=
  List.ofFn f

@[simp] theorem zvectorOfFun_length (n : ℕ) (f : Fin n → ℤ) :
    (zvectorOfFun n f).length = n := by
  simp [zvectorOfFun]

@[simp] theorem zfun_zvectorOfFun (n : ℕ) (f : Fin n → ℤ) :
    zfun n (zvectorOfFun n f) = f := by
  funext i
  simp [zfun, zcoeff, zvectorOfFun]

/-- Serialization converts pointwise addition into executable fixed-rank
addition. -/
theorem zvectorOfFun_add (n : ℕ) (f g : Fin n → ℤ) :
    zvectorOfFun n (f + g) =
      zadd n (zvectorOfFun n f) (zvectorOfFun n g) := by
  apply zvector_ext_of_length_of_coeff (n := n)
  · simp
  · simp
  · intro i hi
    rw [zcoeff_zadd_of_lt _ _ _ _ hi]
    have hfg : zcoeff (zvectorOfFun n (f + g)) i = (f + g) ⟨i, hi⟩ := by
      simpa [zfun] using congrFun (zfun_zvectorOfFun n (f + g)) ⟨i, hi⟩
    have hf : zcoeff (zvectorOfFun n f) i = f ⟨i, hi⟩ := by
      simpa [zfun] using congrFun (zfun_zvectorOfFun n f) ⟨i, hi⟩
    have hg : zcoeff (zvectorOfFun n g) i = g ⟨i, hi⟩ := by
      simpa [zfun] using congrFun (zfun_zvectorOfFun n g) ⟨i, hi⟩
    rw [hfg, hf, hg]
    rfl

/-- Serialization converts pointwise integer scaling into executable
fixed-rank scaling. -/
theorem zvectorOfFun_smul (n : ℕ) (a : ℤ) (f : Fin n → ℤ) :
    zvectorOfFun n (a • f) = zscale n a (zvectorOfFun n f) := by
  apply zvector_ext_of_length_of_coeff (n := n)
  · simp
  · simp
  · intro i hi
    rw [zcoeff_zscale_of_lt _ _ _ _ hi]
    have haf : zcoeff (zvectorOfFun n (a • f)) i = (a • f) ⟨i, hi⟩ := by
      simpa [zfun] using congrFun (zfun_zvectorOfFun n (a • f)) ⟨i, hi⟩
    have hf : zcoeff (zvectorOfFun n f) i = f ⟨i, hi⟩ := by
      simpa [zfun] using congrFun (zfun_zvectorOfFun n f) ⟨i, hi⟩
    rw [haf, hf]
    rfl

/-- Serializing the semantic interpretation of an already rank-sized vector
returns that vector exactly. -/
theorem zvectorOfFun_zfun_of_length (n : ℕ) (x : ZVector)
    (hx : x.length = n) : zvectorOfFun n (zfun n x) = x := by
  apply zvector_ext_of_length_of_coeff (zvectorOfFun_length n (zfun n x)) hx
  intro i hi
  have hget : zcoeff (zvectorOfFun n (zfun n x)) i = zcoeff x i := by
    have hf := congrFun (zfun_zvectorOfFun n (zfun n x)) ⟨i, hi⟩
    simpa [zfun] using hf
  exact hget


/-- Semantic beta action induced by the executable power-basis routine.  This
is used only in proofs about submodule closure; the constructor continues to
run on serialized `ZVector`s. -/
def ExactPowerBasisRing.betaSemantic (R : ExactPowerBasisRing) :
    (Fin R.rank → ℤ) → (Fin R.rank → ℤ) :=
  fun f => zfun R.rank (R.betaMul (zvectorOfFun R.rank f))

/-- The semantic beta action is additive. -/
theorem ExactPowerBasisRing.betaSemantic_add (R : ExactPowerBasisRing)
    (f g : Fin R.rank → ℤ) :
    R.betaSemantic (f + g) = R.betaSemantic f + R.betaSemantic g := by
  unfold ExactPowerBasisRing.betaSemantic
  rw [zvectorOfFun_add, R.betaMul_zadd, zfun_zadd]

/-- The semantic beta action commutes with integral scalar multiplication. -/
theorem ExactPowerBasisRing.betaSemantic_smul (R : ExactPowerBasisRing)
    (a : ℤ) (f : Fin R.rank → ℤ) :
    R.betaSemantic (a • f) = a • R.betaSemantic f := by
  unfold ExactPowerBasisRing.betaSemantic
  rw [zvectorOfFun_smul, R.betaMul_zscale, zfun_zscale]

@[simp] theorem ExactPowerBasisRing.betaSemantic_zero (R : ExactPowerBasisRing) :
    R.betaSemantic 0 = 0 := by
  simpa using R.betaSemantic_smul 0 (0 : Fin R.rank → ℤ)

/-- On a correctly-sized serialized vector, semantic beta is exactly the
semantic interpretation of executable beta multiplication. -/
theorem ExactPowerBasisRing.betaSemantic_zfun_of_length
    (R : ExactPowerBasisRing) (x : ZVector) (hx : x.length = R.rank) :
    R.betaSemantic (zfun R.rank x) = zfun R.rank (R.betaMul x) := by
  unfold ExactPowerBasisRing.betaSemantic
  rw [zvectorOfFun_zfun_of_length R.rank x hx]

namespace DisplayedHNFLattice

/-- The genuine integer submodule generated by the displayed HNF columns. -/
def moduleSpan (L : DisplayedHNFLattice) : Submodule ℤ (Fin L.rank → ℤ) :=
  Submodule.span ℤ
    {v | ∃ j : ℕ, j < L.basis.length ∧
      v = zfun L.rank (L.basis.getD j [])}

/-! Coordinatewise divisibility propagates through the displayed HNF span. -/

theorem basisCoordinatesDivisibleBy_coord_of_mem_moduleSpan
    (L : DisplayedHNFLattice) (d : ℤ)
    (hdiv : L.BasisCoordinatesDivisibleBy d)
    {v : Fin L.rank → ℤ} (hv : v ∈ L.moduleSpan) (i : Fin L.rank) :
    d ∣ v i := by
  unfold moduleSpan at hv
  refine Submodule.span_induction
    (p := fun w _ => d ∣ w i) ?_ ?_ ?_ ?_ hv
  · intro w hw
    rcases hw with ⟨j, hj, rfl⟩
    exact hdiv j hj i
  · exact dvd_zero d
  · intro u v _hu _hv hu hv'
    simpa [Pi.add_apply] using dvd_add hu hv'
  · intro a u _hu hu'
    simpa [Pi.smul_apply] using dvd_mul_of_dvd_right hu' a

/-- Two serialized vectors represent the same displayed quotient class. -/
def Congruent (L : DisplayedHNFLattice) (x y : ZVector) : Prop :=
  zfun L.rank x - zfun L.rank y ∈ L.moduleSpan

theorem congruent_coord_dvd_of_basisCoordinatesDivisibleBy
    (L : DisplayedHNFLattice) (d : ℤ)
    (hdiv : L.BasisCoordinatesDivisibleBy d)
    {x y : ZVector} (hxy : L.Congruent x y)
    (i : Fin L.rank) :
    d ∣ zcoeff x i - zcoeff y i := by
  apply basisCoordinatesDivisibleBy_coord_of_mem_moduleSpan L d hdiv hxy i

/-- Canonical HNF reduction is constant on semantic lattice cosets. -/
def ReductionRespectsCongruence (L : DisplayedHNFLattice) : Prop :=
  ∀ x y : ZVector, L.Congruent x y → L.reduce x = L.reduce y

/-- Multiplication by beta preserves congruence modulo the displayed ideal
lattice.  This is the semantic content of the finite beta-stability
certificate. -/
def BetaPreservesCongruence
    (R : ExactPowerBasisRing) (L : DisplayedHNFLattice) : Prop :=
  ∀ x y : ZVector, L.Congruent x y →
    L.Congruent (R.betaMul x) (R.betaMul y)

@[refl] theorem congruent_refl (L : DisplayedHNFLattice) (x : ZVector) :
    L.Congruent x x := by
  simp [Congruent]

@[symm] theorem congruent_symm (L : DisplayedHNFLattice) {x y : ZVector}
    (h : L.Congruent x y) : L.Congruent y x := by
  unfold Congruent at h ⊢
  have hn := L.moduleSpan.neg_mem h
  simpa [sub_eq_add_neg, add_comm] using hn

@[trans] theorem congruent_trans (L : DisplayedHNFLattice) {x y z : ZVector}
    (hxy : L.Congruent x y) (hyz : L.Congruent y z) :
    L.Congruent x z := by
  unfold Congruent at hxy hyz ⊢
  have h := L.moduleSpan.add_mem hxy hyz
  convert h using 1 <;> ext i <;> simp <;> ring

/-- Every displayed basis column lies in the semantic HNF submodule. -/
theorem basis_mem_moduleSpan (L : DisplayedHNFLattice) {j : ℕ}
    (hj : j < L.basis.length) :
    zfun L.rank (L.basis.getD j []) ∈ L.moduleSpan := by
  apply Submodule.subset_span
  exact ⟨j, hj, rfl⟩

/-- For a rank-two diagonal displayed lattice, semantic span membership forces
the corresponding coordinate divisibilities.  This is the reusable reverse
bridge from semantic `Submodule.span` membership to exact serialized arithmetic. -/
theorem rankTwoDiagonal_dvd_of_mem_moduleSpan
    (a b : ℤ) (x : ZVector)
    (h : zfun 2 x ∈
      ({ rank := 2, basis := [[a, 0], [0, b]] } : DisplayedHNFLattice).moduleSpan) :
    a ∣ zcoeff x 0 ∧ b ∣ zcoeff x 1 := by
  let L : DisplayedHNFLattice :=
    { rank := 2, basis := [[a, 0], [0, b]] }
  change zfun 2 x ∈ L.moduleSpan at h
  unfold moduleSpan at h
  have hd : a ∣ (zfun 2 x) ⟨0, by omega⟩ ∧
      b ∣ (zfun 2 x) ⟨1, by omega⟩ := by
    refine Submodule.span_induction
      (p := fun v _ => a ∣ v ⟨0, by omega⟩ ∧ b ∣ v ⟨1, by omega⟩)
      ?_ ?_ ?_ ?_ h
    · intro v hv
      rcases hv with ⟨j, hj, rfl⟩
      have hj' : j = 0 ∨ j = 1 := by
        have : j < 2 := by simpa [L] using hj
        omega
      rcases hj' with rfl | rfl <;>
        simp [L, zfun, zcoeff]
    · simp
    · intro u v hu hv hu' hv'
      exact ⟨dvd_add hu'.1 hv'.1, dvd_add hu'.2 hv'.2⟩
    · intro c v hv hv'
      constructor
      · rcases hv'.1 with ⟨m, hm⟩
        refine ⟨c * m, ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, hm]
        ring
      · rcases hv'.2 with ⟨m, hm⟩
        refine ⟨c * m, ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, hm]
        ring
  simpa [zfun] using hd

/-- Normalization does not change a quotient class. -/
theorem congruent_znormalize (L : DisplayedHNFLattice) (x : ZVector) :
    L.Congruent x (znormalize L.rank x) := by
  unfold Congruent
  simp

/-- Canonical rank normalization can be applied to both representatives without
changing whether they represent the same quotient class.  This is the generic
zero-step law for normalized quotient recursions. -/
theorem congruent_znormalize_iff (L : DisplayedHNFLattice) (x y : ZVector) :
    L.Congruent (znormalize L.rank x) (znormalize L.rank y) ↔
      L.Congruent x y := by
  constructor
  · intro h
    exact L.congruent_trans (L.congruent_znormalize x)
      (L.congruent_trans h (L.congruent_symm (L.congruent_znormalize y)))
  · intro h
    exact L.congruent_trans (L.congruent_symm (L.congruent_znormalize x))
      (L.congruent_trans h (L.congruent_znormalize y))

/-- One HNF elimination step subtracts an integral multiple of its displayed
basis column and therefore preserves the represented lattice coset. -/
theorem reduceAt_congruent (L : DisplayedHNFLattice) (x : ZVector) {j : ℕ}
    (hj : j < L.basis.length) :
    L.Congruent x (L.reduceAt x j) := by
  unfold reduceAt
  by_cases hd : L.diag j = 0
  · simp [hd, congruent_znormalize, Congruent]
  · simp only [hd, if_false]
    unfold Congruent
    rw [zfun_zsub, zfun_zscale]
    have hb := L.basis_mem_moduleSpan hj
    have hs := L.moduleSpan.smul_mem
      (((zcoeff x j - zcoeff x j % L.diag j) / L.diag j) : ℤ) hb
    convert hs using 1 <;> ext i <;> simp <;> ring

/-- Folding HNF elimination over any in-range index list preserves the coset. -/
theorem reduceFold_congruent (L : DisplayedHNFLattice)
    (hbasis : L.basis.length = L.rank)
    (indices : List ℕ) (hindices : ∀ j ∈ indices, j < L.rank)
    (x : ZVector) :
    L.Congruent x
      (indices.foldl (fun acc j => L.reduceAt acc j) x) := by
  induction indices generalizing x with
  | nil => simp [congruent_refl]
  | cons j tail ih =>
      simp only [List.foldl_cons]
      have hjrank : j < L.rank := hindices j (by simp)
      have hjbasis : j < L.basis.length := by simpa [hbasis] using hjrank
      have hstep : L.Congruent x (L.reduceAt x j) :=
        L.reduceAt_congruent x hjbasis
      have htailindices : ∀ k ∈ tail, k < L.rank := by
        intro k hk
        exact hindices k (by simp [hk])
      exact L.congruent_trans hstep (ih htailindices (L.reduceAt x j))

/-- **First generic HNF theorem.**  Under the square-basis part of shape
validity, the complete executable HNF reducer always returns a representative
in the same displayed-lattice coset as its input. -/
theorem reduce_congruent (L : DisplayedHNFLattice)
    (hbasis : L.basis.length = L.rank) (x : ZVector) :
    L.Congruent x (L.reduce x) := by
  unfold reduce
  have hnorm : L.Congruent x (znormalize L.rank x) :=
    L.congruent_znormalize x
  have hindices : ∀ j ∈ (List.range L.rank).reverse, j < L.rank := by
    intro j hj
    have : j ∈ List.range L.rank := by simpa using hj
    simpa using this
  have hfold := L.reduceFold_congruent hbasis
    (List.range L.rank).reverse hindices (znormalize L.rank x)
  exact L.congruent_trans hnorm hfold




/-- Folding displayed integer combinations stays inside the generated semantic
HNF submodule.  This is the generic bridge from executable `zlinComb`
certificates to ordinary lattice membership. -/
theorem zlinCombFold_mem_moduleSpan (L : DisplayedHNFLattice)
    (coeffs : List ℤ) (indices : List ℕ)
    (hindices : ∀ j ∈ indices, j < L.basis.length)
    (acc : ZVector) (hacc : zfun L.rank acc ∈ L.moduleSpan) :
    zfun L.rank
      (indices.foldl
        (fun z j => zadd L.rank z
          (zscale L.rank (coeffs.getD j 0) (L.basis.getD j []))) acc) ∈
      L.moduleSpan := by
  induction indices generalizing acc with
  | nil => simpa using hacc
  | cons j tail ih =>
      simp only [List.foldl_cons]
      apply ih
      · intro k hk
        exact hindices k (by simp [hk])
      · rw [zfun_zadd, zfun_zscale]
        exact L.moduleSpan.add_mem hacc
          (L.moduleSpan.smul_mem (coeffs.getD j 0)
            (L.basis_mem_moduleSpan (hindices j (by simp))))

/-- Every executable integer combination of displayed HNF columns denotes an
element of their semantic integer span. -/
theorem zlinComb_mem_moduleSpan (L : DisplayedHNFLattice) (coeffs : List ℤ) :
    zfun L.rank (zlinComb L.rank L.basis coeffs) ∈ L.moduleSpan := by
  unfold zlinComb
  apply L.zlinCombFold_mem_moduleSpan coeffs (List.range L.basis.length)
  · intro j hj
    simpa using hj
  · simp


/-- Semantic finite integer combination of all displayed HNF columns, indexed
by their rank positions. -/
def columnCombination (L : DisplayedHNFLattice)
    (c : Fin L.rank → ℤ) : Fin L.rank → ℤ :=
  ∑ j : Fin L.rank, c j • zfun L.rank (L.basis.getD j.1 [])

/-- Under the square-basis hypothesis, every element of the semantic HNF span
admits an explicit coefficient vector indexed by the HNF columns.  This is a
proof theorem about `Submodule.span`, not a search procedure. -/
theorem exists_columnCombination_of_mem_moduleSpan
    (L : DisplayedHNFLattice) (hbasis : L.basis.length = L.rank)
    {v : Fin L.rank → ℤ} (hv : v ∈ L.moduleSpan) :
    ∃ c : Fin L.rank → ℤ, v = L.columnCombination c := by
  classical
  unfold moduleSpan at hv
  refine Submodule.span_induction
    (p := fun w _ => ∃ c : Fin L.rank → ℤ, w = L.columnCombination c)
    ?_ ?_ ?_ ?_ hv
  · intro w hw
    rcases hw with ⟨j, hj, rfl⟩
    have hjrank : j < L.rank := by simpa [hbasis] using hj
    let fj : Fin L.rank := ⟨j, hjrank⟩
    refine ⟨fun k => if k = fj then 1 else 0, ?_⟩
    unfold columnCombination
    simp [fj]
  · refine ⟨0, ?_⟩
    simp [columnCombination]
  · intro u v hu hv hu' hv'
    rcases hu' with ⟨cu, rfl⟩
    rcases hv' with ⟨cv, rfl⟩
    refine ⟨cu + cv, ?_⟩
    funext i
    simp [columnCombination, add_smul, Finset.sum_add_distrib]
  · intro a v hv hv'
    rcases hv' with ⟨c, rfl⟩
    refine ⟨a • c, ?_⟩
    funext i
    simp [columnCombination, Finset.smul_sum, smul_smul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

/-! ## 11. Semantic triangular shape and the reducer's fundamental box

`shapeValid` is executable data validation.  The theorem layer extracts its
mathematical content once and then reasons only with ordinary propositions.
This keeps all later quotient arguments independent of Boolean proof plumbing.
-/

/-- Propositional content of the displayed lower-triangular HNF shape checker. -/
def TriangularShape (L : DisplayedHNFLattice) : Prop :=
  L.basis.length = L.rank ∧
    ∀ j : ℕ, j < L.rank →
      (L.basis.getD j []).length = L.rank ∧
      0 < L.diag j ∧
      ∀ i : ℕ, j < i → i < L.rank →
        zcoeff (L.basis.getD j []) i = 0


/-- If all coefficients strictly above `j` vanish, triangularity collapses the
`j`-th coordinate of a column combination to its diagonal term. -/
theorem columnCombination_coord_of_above_zero
    (L : DisplayedHNFLattice) (hshape : L.TriangularShape)
    (c : Fin L.rank → ℤ) {j : ℕ} (hj : j < L.rank)
    (habove : ∀ k : Fin L.rank, j < k.1 → c k = 0) :
    L.columnCombination c ⟨j, hj⟩ = c ⟨j, hj⟩ * L.diag j := by
  classical
  unfold columnCombination
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · rfl
  · intro k _hk hne
    have hvalne : k.1 ≠ j := by
      intro heq
      apply hne
      exact Fin.ext heq
    rcases lt_or_gt_of_ne hvalne with hlt | hgt
    · have hzero : zcoeff (L.basis.getD k.1 []) j = 0 :=
        (hshape.2 k.1 k.2).2.2 j hlt hj
      change c k * zcoeff (L.basis.getD k.1 []) j = 0
      rw [hzero, mul_zero]
    · have hc : c k = 0 := habove k hgt
      change c k * zcoeff (L.basis.getD k.1 []) j = 0
      rw [hc, zero_mul]
  · simp

/-- A successful executable HNF shape check supplies exactly the semantic
triangular hypotheses used by the reducer proof. -/
theorem triangularShape_of_shapeValid (L : DisplayedHNFLattice)
    (h : L.shapeValid = true) : L.TriangularShape := by
  unfold shapeValid at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hbasisB, hcols⟩
  have hbasis : L.basis.length = L.rank := of_decide_eq_true hbasisB
  refine ⟨hbasis, ?_⟩
  intro j hj
  have hjmem : j ∈ List.range L.rank := by simp [hj]
  have hjB := (List.all_eq_true.mp hcols) j hjmem
  change
    ((decide ((L.basis.getD j []).length = L.rank) &&
      decide (0 < L.diag j)) &&
      (List.range L.rank).all (fun i =>
        if j < i then decide (zcoeff (L.basis.getD j []) i = 0) else true)) = true
    at hjB
  simp only [Bool.and_eq_true] at hjB
  rcases hjB with ⟨⟨hlenB, hdiagB⟩, hbelow⟩
  have hlen : (L.basis.getD j []).length = L.rank := of_decide_eq_true hlenB
  have hdiag : 0 < L.diag j := of_decide_eq_true hdiagB
  refine ⟨hlen, hdiag, ?_⟩
  intro i hji hi
  have himem : i ∈ List.range L.rank := by simp [hi]
  have hiB := (List.all_eq_true.mp hbelow) i himem
  simp [hji] at hiB
  exact hiB

/-- Every individual reducer step returns a normalized rank-sized vector. -/
@[simp] theorem reduceAt_length (L : DisplayedHNFLattice)
    (x : ZVector) (j : ℕ) : (L.reduceAt x j).length = L.rank := by
  unfold reduceAt
  by_cases hd : L.diag j = 0 <;> simp [hd]

/-- At its pivot coordinate, a valid HNF elimination step computes exactly the
Euclidean remainder.  This is the arithmetic heart of canonical reduction. -/
theorem reduceAt_coeff_self (L : DisplayedHNFLattice)
    (hshape : L.TriangularShape) (x : ZVector) {j : ℕ}
    (hj : j < L.rank) :
    zcoeff (L.reduceAt x j) j = zcoeff x j % L.diag j := by
  have hdpos : 0 < L.diag j := (hshape.2 j hj).2.1
  have hdne : L.diag j ≠ 0 := ne_of_gt hdpos
  unfold reduceAt
  simp only [hdne, if_false]
  rw [zcoeff_zsub_of_lt _ _ _ _ hj, zcoeff_zscale_of_lt _ _ _ _ hj]
  change zcoeff x j -
      ((zcoeff x j - zcoeff x j % L.diag j) / L.diag j) * L.diag j =
    zcoeff x j % L.diag j
  have hdvd : L.diag j ∣ zcoeff x j - zcoeff x j % L.diag j :=
    Int.dvd_self_sub_emod
  have hcancel := Int.ediv_mul_cancel hdvd
  rw [hcancel]
  ring

/-- A step at column `j` cannot disturb any already-treated coordinate above
that pivot, exactly because the displayed HNF column is zero below its diagonal. -/
theorem reduceAt_coeff_above (L : DisplayedHNFLattice)
    (hshape : L.TriangularShape) (x : ZVector) {j i : ℕ}
    (hj : j < L.rank) (hji : j < i) (hi : i < L.rank) :
    zcoeff (L.reduceAt x j) i = zcoeff x i := by
  have hdpos : 0 < L.diag j := (hshape.2 j hj).2.1
  have hdne : L.diag j ≠ 0 := ne_of_gt hdpos
  have hzero : zcoeff (L.basis.getD j []) i = 0 :=
    (hshape.2 j hj).2.2 i hji hi
  unfold reduceAt
  simp only [hdne, if_false]
  rw [zcoeff_zsub_of_lt _ _ _ _ hi, zcoeff_zscale_of_lt _ _ _ _ hi,
    hzero]
  ring

/-- The newly reduced pivot lies in its half-open HNF fundamental interval. -/
theorem reduceAt_self_bounds (L : DisplayedHNFLattice)
    (hshape : L.TriangularShape) (x : ZVector) {j : ℕ}
    (hj : j < L.rank) :
    0 ≤ zcoeff (L.reduceAt x j) j ∧
      zcoeff (L.reduceAt x j) j < L.diag j := by
  rw [L.reduceAt_coeff_self hshape x hj]
  have hdpos : 0 < L.diag j := (hshape.2 j hj).2.1
  exact ⟨Int.emod_nonneg _ (ne_of_gt hdpos), Int.emod_lt_of_pos _ hdpos⟩

/-- Prefix form of the reducer: process precisely columns `n-1,...,0`.  This is
proof-only structure around the same executable `reduceAt`; it does not replace
or alter the constructor. -/
def reducePrefix (L : DisplayedHNFLattice) (n : ℕ) (x : ZVector) : ZVector :=
  (List.range n).reverse.foldl (fun acc j => L.reduceAt acc j) x

@[simp] theorem reducePrefix_zero (L : DisplayedHNFLattice) (x : ZVector) :
    L.reducePrefix 0 x = x := by
  simp [reducePrefix]

/-- Processing `n+1` columns means first eliminating the new top pivot `n`,
then running the old `n`-column prefix reducer. -/
theorem reducePrefix_succ (L : DisplayedHNFLattice) (n : ℕ) (x : ZVector) :
    L.reducePrefix (n + 1) x = L.reducePrefix n (L.reduceAt x n) := by
  simp [reducePrefix, List.range_succ]

/-- Simultaneous induction invariant for HNF reduction.  After reducing the
first `n` pivots, every coordinate below `n` is canonical, while every
coordinate at or above `n` is untouched. -/
theorem reducePrefix_spec (L : DisplayedHNFLattice)
    (hshape : L.TriangularShape) {n : ℕ} (hn : n ≤ L.rank)
    (x : ZVector) (hx : x.length = L.rank) :
    (L.reducePrefix n x).length = L.rank ∧
    (∀ i : ℕ, i < n →
      0 ≤ zcoeff (L.reducePrefix n x) i ∧
        zcoeff (L.reducePrefix n x) i < L.diag i) ∧
    (∀ i : ℕ, n ≤ i → i < L.rank →
      zcoeff (L.reducePrefix n x) i = zcoeff x i) := by
  induction n generalizing x with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simpa using hx
      · intro i hi
        omega
      · intro i hi0 hirank
        simp
  | succ n ih =>
      have hj : n < L.rank := by omega
      have hstepLen : (L.reduceAt x n).length = L.rank := by simp
      have hprev := ih (by omega) (L.reduceAt x n) hstepLen
      rw [L.reducePrefix_succ]
      rcases hprev with ⟨hlen, hbelow, habove⟩
      refine ⟨hlen, ?_, ?_⟩
      · intro i hi
        by_cases hin : i < n
        · exact hbelow i hin
        · have hieq : i = n := by omega
          subst i
          rw [habove n (by omega) hj]
          exact L.reduceAt_self_bounds hshape x hj
      · intro i hni hirank
        rw [habove i (by omega) hirank]
        exact L.reduceAt_coeff_above hshape x hj (by omega) hirank

/-- The mathematical fundamental box represented by a triangular displayed HNF. -/
def InFundamentalBox (L : DisplayedHNFLattice) (x : ZVector) : Prop :=
  x.length = L.rank ∧
    ∀ j : ℕ, j < L.rank → 0 ≤ zcoeff x j ∧ zcoeff x j < L.diag j


/-- **Triangular fundamental-domain uniqueness.**  Two points in the HNF
half-open box that differ by an integer combination of displayed HNF columns
are equal.  The proof descends from the highest pivot: once higher
coefficients vanish, triangularity exposes the next coefficient as an integral
multiple of the positive diagonal, while the two residue coordinates differ by
strictly less than that diagonal. -/
theorem inFundamentalBox_eq_of_congruent
    (L : DisplayedHNFLattice) (hshape : L.TriangularShape)
    {x y : ZVector} (hx : L.InFundamentalBox x)
    (hy : L.InFundamentalBox y) (hxy : L.Congruent x y) : x = y := by
  classical
  unfold Congruent at hxy
  obtain ⟨c, hdiff⟩ :=
    L.exists_columnCombination_of_mem_moduleSpan hshape.1 hxy
  have htop : ∀ k : ℕ, k ≤ L.rank →
      ∀ j : Fin L.rank, L.rank - k ≤ j.1 →
        c j = 0 ∧ zcoeff x j.1 = zcoeff y j.1 := by
    intro k
    induction k with
    | zero =>
        intro hk j hjlower
        omega
    | succ k ih =>
        intro hksucc
        have hk : k ≤ L.rank := by omega
        have hklt : k < L.rank := by omega
        have ihk := ih hk
        let j0 : ℕ := L.rank - (k + 1)
        have hj0 : j0 < L.rank := by
          dsimp [j0]
          omega
        let fj0 : Fin L.rank := ⟨j0, hj0⟩
        have habove : ∀ m : Fin L.rank, j0 < m.1 → c m = 0 := by
          intro m hjm
          exact (ihk m (by dsimp [j0] at hjm ⊢; omega)).1
        have hcomb := L.columnCombination_coord_of_above_zero
          hshape c hj0 habove
        have heq := congrFun hdiff fj0
        simp only [Pi.sub_apply] at heq
        change zcoeff x j0 - zcoeff y j0 = L.columnCombination c fj0 at heq
        have hfin : fj0 = ⟨j0, hj0⟩ := rfl
        rw [hfin, hcomb] at heq
        have hxb := hx.2 j0 hj0
        have hyb := hy.2 j0 hj0
        have hdpos : 0 < L.diag j0 := (hshape.2 j0 hj0).2.1
        have hdiffLower : -L.diag j0 < zcoeff x j0 - zcoeff y j0 := by omega
        have hdiffUpper : zcoeff x j0 - zcoeff y j0 < L.diag j0 := by omega
        have hc0 : c fj0 = 0 := by
          by_contra hcne
          have hcCases : c fj0 ≤ -1 ∨ 1 ≤ c fj0 := by omega
          rcases hcCases with hcneg | hcpos
          · nlinarith
          · nlinarith
        have hxy0 : zcoeff x j0 = zcoeff y j0 := by
          change c fj0 = 0 at hc0
          rw [← hfin] at heq
          rw [hc0] at heq
          simp only [zero_mul] at heq
          exact sub_eq_zero.mp heq
        intro j hjlower
        by_cases hjold : L.rank - k ≤ j.1
        · exact ihk j hjold
        · have hval : j.1 = j0 := by
            dsimp [j0]
            omega
          have hfinEq : j = fj0 := by
            apply Fin.ext
            exact hval
          subst j
          exact ⟨hc0, hxy0⟩
  have hall := htop L.rank (by omega)
  apply zvector_ext_of_length_of_coeff hx.1 hy.1
  intro j hj
  exact (hall ⟨j, hj⟩ (by omega)).2

/-- **Second generic HNF theorem.**  The executable reducer always lands in the
half-open triangular fundamental box.  This is the algorithmic half of the
canonical quotient theorem proved immediately below. -/
theorem reduce_inFundamentalBox (L : DisplayedHNFLattice)
    (hshape : L.TriangularShape) (x : ZVector) :
    L.InFundamentalBox (L.reduce x) := by
  have hspec := L.reducePrefix_spec hshape (n := L.rank) (by omega)
    (znormalize L.rank x) (znormalize_length L.rank x)
  unfold reduce
  change L.InFundamentalBox
    (L.reducePrefix L.rank (znormalize L.rank x))
  exact ⟨hspec.1, fun j hj => hspec.2.1 j hj⟩

/-- **Canonical HNF quotient theorem.**  For every valid triangular displayed
HNF, the executable reducer is constant on generated-lattice cosets.  This is
the missing generic quotient-map law: it follows from coset preservation,
landing in the fundamental box, and fundamental-box uniqueness. -/
theorem reductionRespectsCongruence_of_triangularShape
    (L : DisplayedHNFLattice) (hshape : L.TriangularShape) :
    L.ReductionRespectsCongruence := by
  intro x y hxy
  have hxred : L.Congruent x (L.reduce x) := L.reduce_congruent hshape.1 x
  have hyred : L.Congruent y (L.reduce y) := L.reduce_congruent hshape.1 y
  have hred : L.Congruent (L.reduce x) (L.reduce y) :=
    L.congruent_trans (L.congruent_symm hxred)
      (L.congruent_trans hxy hyred)
  exact L.inFundamentalBox_eq_of_congruent hshape
    (L.reduce_inFundamentalBox hshape x)
    (L.reduce_inFundamentalBox hshape y) hred

/-- Canonical reduction detects exactly the semantic quotient relation.  This
packages both directions of the HNF quotient semantics into the API consumed by
concrete ideal-power developments. -/
theorem reduce_eq_iff_congruent_of_triangularShape
    (L : DisplayedHNFLattice) (hshape : L.TriangularShape)
    (x y : ZVector) :
    L.reduce x = L.reduce y ↔ L.Congruent x y := by
  constructor
  · intro hred
    have hx : L.Congruent x (L.reduce x) := L.reduce_congruent hshape.1 x
    have hy : L.Congruent y (L.reduce y) := L.reduce_congruent hshape.1 y
    rw [hred] at hx
    exact L.congruent_trans hx (L.congruent_symm hy)
  · intro hxy
    exact L.reductionRespectsCongruence_of_triangularShape hshape x y hxy


/-! ## 12. The quotient seam factored into its two primitive laws

The affine local theorem does not need to know how the two primitive quotient
facts are proved.  We therefore isolate them here, prove their composition
once, and leave only their HNF/certificate derivations as the hard frontier.
-/


/-- If beta sends every displayed HNF generator back into the displayed span,
then it preserves congruence modulo that span.  The proof stays in the
lattice's own semantic coordinate type throughout: the rank equality is used
only to identify the fixed-rank executable list operations. -/
theorem betaPreservesCongruence_of_basisStable
    (L : DisplayedHNFLattice) (R : ExactPowerBasisRing)
    (hshape : L.TriangularShape) (hrank : L.rank = R.rank)
    (hbasisStable : ∀ j : ℕ, j < L.basis.length →
      zfun L.rank (R.betaMul (L.basis.getD j [])) ∈ L.moduleSpan) :
    L.BetaPreservesCongruence R := by
  let betaL : (Fin L.rank → ℤ) → (Fin L.rank → ℤ) :=
    fun f => zfun L.rank (R.betaMul (zvectorOfFun L.rank f))
  have haddRank (u v : ZVector) :
      zadd L.rank u v = zadd R.rank u v := by
    rw [hrank]
  have hscaleRank (a : ℤ) (u : ZVector) :
      zscale L.rank a u = zscale R.rank a u := by
    rw [hrank]
  have hsubRank (u v : ZVector) :
      zsub L.rank u v = zsub R.rank u v := by
    rw [hrank]
  have hbetaAdd (u v : Fin L.rank → ℤ) :
      betaL (u + v) = betaL u + betaL v := by
    dsimp [betaL]
    rw [zvectorOfFun_add]
    calc
      zfun L.rank (R.betaMul
          (zadd L.rank (zvectorOfFun L.rank u) (zvectorOfFun L.rank v))) =
          zfun L.rank (R.betaMul
            (zadd R.rank (zvectorOfFun L.rank u) (zvectorOfFun L.rank v))) := by
            rw [haddRank]
      _ = zfun L.rank
          (zadd R.rank (R.betaMul (zvectorOfFun L.rank u))
            (R.betaMul (zvectorOfFun L.rank v))) := by
            rw [R.betaMul_zadd]
      _ = zfun L.rank
          (zadd L.rank (R.betaMul (zvectorOfFun L.rank u))
            (R.betaMul (zvectorOfFun L.rank v))) := by
            rw [haddRank]
      _ = zfun L.rank (R.betaMul (zvectorOfFun L.rank u)) +
          zfun L.rank (R.betaMul (zvectorOfFun L.rank v)) := by
            rw [zfun_zadd]
  have hbetaSmul (a : ℤ) (u : Fin L.rank → ℤ) :
      betaL (a • u) = a • betaL u := by
    dsimp [betaL]
    rw [zvectorOfFun_smul]
    calc
      zfun L.rank (R.betaMul
          (zscale L.rank a (zvectorOfFun L.rank u))) =
          zfun L.rank (R.betaMul
            (zscale R.rank a (zvectorOfFun L.rank u))) := by
            rw [hscaleRank]
      _ = zfun L.rank
          (zscale R.rank a (R.betaMul (zvectorOfFun L.rank u))) := by
            rw [R.betaMul_zscale]
      _ = zfun L.rank
          (zscale L.rank a (R.betaMul (zvectorOfFun L.rank u))) := by
            rw [hscaleRank]
      _ = a • zfun L.rank (R.betaMul (zvectorOfFun L.rank u)) := by
            rw [zfun_zscale]
  have hbetaZero : betaL 0 = 0 := by
    have h := hbetaSmul 0 (0 : Fin L.rank → ℤ)
    simpa using h
  intro x y hxy
  unfold Congruent at hxy ⊢
  have hspan : betaL (zfun L.rank x - zfun L.rank y) ∈ L.moduleSpan := by
    unfold moduleSpan at hxy
    refine Submodule.span_induction
      (p := fun v _ => betaL v ∈ L.moduleSpan) ?_ ?_ ?_ ?_ hxy
    · intro w hw
      rcases hw with ⟨j, hj, rfl⟩
      have hjrank : j < L.rank := by simpa [hshape.1] using hj
      have hlen : (L.basis.getD j []).length = L.rank :=
        (hshape.2 j hjrank).1
      dsimp [betaL]
      rw [zvectorOfFun_zfun_of_length L.rank _ hlen]
      exact hbasisStable j hj
    · rw [hbetaZero]
      exact L.moduleSpan.zero_mem
    · intro u v hu hv hu' hv'
      rw [hbetaAdd]
      exact L.moduleSpan.add_mem hu' hv'
    · intro a u hu hu'
      rw [hbetaSmul]
      exact L.moduleSpan.smul_mem a hu'
  have hz : zvectorOfFun L.rank (zfun L.rank x - zfun L.rank y) =
      zsub L.rank x y := by
    have h := zvectorOfFun_zfun_of_length L.rank (zsub L.rank x y)
      (zsub_length L.rank x y)
    rw [zfun_zsub] at h
    exact h
  have hbetaSub :
      R.betaMul (zsub L.rank x y) =
        zsub L.rank (R.betaMul x) (R.betaMul y) := by
    calc
      R.betaMul (zsub L.rank x y) = R.betaMul (zsub R.rank x y) := by
        rw [hsubRank]
      _ = zsub R.rank (R.betaMul x) (R.betaMul y) := by
        rw [R.betaMul_zsub]
      _ = zsub L.rank (R.betaMul x) (R.betaMul y) := by
        rw [hsubRank]
  dsimp [betaL] at hspan
  rw [hz, hbetaSub, zfun_zsub] at hspan
  exact hspan

/-- Adding the same exact digit preserves a displayed lattice congruence. -/
theorem congruent_zadd_left (L : DisplayedHNFLattice)
    (digit : ZVector) {x y : ZVector} (h : L.Congruent x y) :
    L.Congruent (zadd L.rank digit x) (zadd L.rank digit y) := by
  unfold Congruent at h ⊢
  rw [zfun_zadd, zfun_zadd]
  convert h using 1 <;> ext i <;> simp <;> ring

end DisplayedHNFLattice


/-- A successful displayed beta-stability certificate sends each HNF basis
column back into the semantic lattice span.  The certificate coefficients are
used symbolically through `zlinComb`; no concrete coefficient case split is
performed. -/
theorem BetaIdealStabilityCertificate.basis_beta_mem_moduleSpan_of_validB
    (R : ExactPowerBasisRing) (M : PrimeIdealPowerQuotientModel)
    (C : BetaIdealStabilityCertificate)
    (hvalid : C.validB R M = true) {j : ℕ}
    (hj : j < M.idealPower.basis.length) :
    zfun M.idealPower.rank (R.betaMul (M.idealPower.basis.getD j [])) ∈
      M.idealPower.moduleSpan := by
  unfold BetaIdealStabilityCertificate.validB at hvalid
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨hrankB, _hcoeffsB⟩, hall⟩
  have hrank : M.idealPower.rank = R.rank := of_decide_eq_true hrankB
  have hjB := (List.all_eq_true.mp hall) j (by simpa using hj)
  have heq :
      zlinComb R.rank M.idealPower.basis (C.coeffs.getD j []) =
        R.betaMul (M.idealPower.basis.getD j []) :=
    of_decide_eq_true hjB
  have hmem := M.idealPower.zlinComb_mem_moduleSpan (C.coeffs.getD j [])
  have heq' :
      zlinComb M.idealPower.rank M.idealPower.basis (C.coeffs.getD j []) =
        R.betaMul (M.idealPower.basis.getD j []) := by
    simpa [hrank] using heq
  rw [← heq']
  exact hmem

/-- Runtime validity exposes the semantic triangular HNF shape. -/
theorem PrimeIdealAffineRuntime.triangularShape_of_validB
    (Q : PrimeIdealAffineRuntime) (hvalid : Q.validB = true) :
    Q.model.idealPower.TriangularShape := by
  unfold PrimeIdealAffineRuntime.validB at hvalid
  simp only [Bool.and_eq_true] at hvalid
  have hindex := hvalid.1
  unfold PrimeIdealPowerQuotientModel.validIndex at hindex
  simp only [Bool.and_eq_true] at hindex
  exact Q.model.idealPower.triangularShape_of_shapeValid hindex.1

/-- Runtime validity also exposes the rank agreement needed for beta to act on
this displayed quotient lattice. -/
theorem PrimeIdealAffineRuntime.idealPower_rank_eq_ring_rank_of_validB
    (Q : PrimeIdealAffineRuntime) (hvalid : Q.validB = true) :
    Q.model.idealPower.rank = Q.ring.rank := by
  unfold PrimeIdealAffineRuntime.validB at hvalid
  simp only [Bool.and_eq_true] at hvalid
  have hbeta := hvalid.2
  unfold BetaIdealStabilityCertificate.validB at hbeta
  simp only [Bool.and_eq_true] at hbeta
  exact of_decide_eq_true hbeta.1.1

/-- **Generic beta-stability collapse.**  A valid runtime certificate proves
that multiplication by beta preserves congruence modulo the entire displayed
ideal lattice, not merely the finitely listed basis vectors. -/
theorem PrimeIdealAffineRuntime.betaPreservesCongruence_of_validB
    (Q : PrimeIdealAffineRuntime) (hvalid : Q.validB = true) :
    DisplayedHNFLattice.BetaPreservesCongruence Q.ring Q.model.idealPower := by
  have hshape := Q.triangularShape_of_validB hvalid
  have hrank := Q.idealPower_rank_eq_ring_rank_of_validB hvalid
  apply Q.model.idealPower.betaPreservesCongruence_of_basisStable
    Q.ring hshape hrank
  intro j hj
  unfold PrimeIdealAffineRuntime.validB at hvalid
  simp only [Bool.and_eq_true] at hvalid
  exact BetaIdealStabilityCertificate.basis_beta_mem_moduleSpan_of_validB
    Q.ring Q.model Q.betaStability hvalid.2 hj

/-- **Generic quotient composition theorem.**  If HNF reduction is canonical
on lattice cosets and beta preserves those cosets, then the executable local
affine action commutes with exact reduction.  This theorem contains no path,
depth, prime, or substitution instance. -/
theorem PrimeIdealAffineRuntime.affineReductionCompatible_of_quotientLaws
    (Q : PrimeIdealAffineRuntime)
    (hshape : Q.model.idealPower.TriangularShape)
    (hrank : Q.model.idealPower.rank = Q.ring.rank)
    (hcanonical : Q.model.idealPower.ReductionRespectsCongruence)
    (hbeta : DisplayedHNFLattice.BetaPreservesCongruence Q.ring Q.model.idealPower) :
    Q.AffineReductionCompatible := by
  intro digit x
  have hx : Q.model.idealPower.Congruent x (Q.model.reduce x) := by
    exact Q.model.idealPower.reduce_congruent hshape.1 x
  have hbx : Q.model.idealPower.Congruent
      (Q.ring.betaMul x) (Q.ring.betaMul (Q.model.reduce x)) :=
    hbeta x (Q.model.reduce x) hx
  have hadd : Q.model.idealPower.Congruent
      (zadd Q.ring.rank digit (Q.ring.betaMul x))
      (zadd Q.ring.rank digit (Q.ring.betaMul (Q.model.reduce x))) := by
    rw [← hrank]
    exact Q.model.idealPower.congruent_zadd_left digit hbx
  have hred := hcanonical _ _ hadd
  change
    ({ model := Q.model
       residues := Q.model.reduce
         (zadd Q.ring.rank digit
           (Q.ring.betaMul (Q.model.reduce x))) } :
      PrimeIdealQuotientState) =
    ({ model := Q.model
       residues := Q.model.reduce
         (zadd Q.ring.rank digit (Q.ring.betaMul x)) } :
      PrimeIdealQuotientState)
  exact congrArg
    (fun residues : ZVector =>
      ({ model := Q.model, residues := residues } : PrimeIdealQuotientState))
    hred.symm



/-- **Finite-place seam fully collapsed, generically.**  Runtime validity alone
proves the HNF and beta quotient laws, hence the executable affine reduction
law.  There is no bounded residue census and no decision procedure in this
proof. -/
theorem PrimeIdealAffineRuntime.affineReductionCompatible_of_validB_generic
    (Q : PrimeIdealAffineRuntime) (hvalid : Q.validB = true) :
    Q.AffineReductionCompatible := by
  have hshape := Q.triangularShape_of_validB hvalid
  exact Q.affineReductionCompatible_of_quotientLaws hshape
    (Q.idealPower_rank_eq_ring_rank_of_validB hvalid)
    (Q.model.idealPower.reductionRespectsCongruence_of_triangularShape hshape)
    (Q.betaPreservesCongruence_of_validB hvalid)

/-- Therefore a valid runtime needs only the generic HNF canonical-coset law to
obtain affine reduction compatibility.  The beta half is now fully discharged
by the displayed stability certificate. -/
theorem PrimeIdealAffineRuntime.affineReductionCompatible_of_validB
    (Q : PrimeIdealAffineRuntime) (hvalid : Q.validB = true)
    (hcanonical : Q.model.idealPower.ReductionRespectsCongruence) :
    Q.AffineReductionCompatible := by
  exact Q.affineReductionCompatible_of_quotientLaws
    (Q.triangularShape_of_validB hvalid)
    (Q.idealPower_rank_eq_ring_rank_of_validB hvalid)
    hcanonical (Q.betaPreservesCongruence_of_validB hvalid)
/-! ## 14. Collapse of finite precision ladders to genuine projective traces

The quotient theorem above should not stop at path evaluation.  A displayed
prime-ideal refinement certificate is supposed to mean that reducing a fine
canonical representative at the coarse level gives the coarse canonical
representative.  We now prove that statement generically from the printed span
containment certificate and HNF canonicality.

One defect in the older executable checker is made explicit here rather than
hidden: `DisplayedPrimeIdealRefinement.validB` checks the two HNF shapes but
not that their displayed ranks agree.  Rank agreement is therefore an explicit
hypothesis of the semantic theorem below.  When this block is promoted, the
constructor checker itself should be strengthened by that one Boolean field.
-/

/-- A valid span-containment certificate really places every displayed target
basis column in the semantic span generated by the source HNF columns. -/
theorem SpanContainmentCertificate.targetBasis_mem_moduleSpan_of_valid
    (L : DisplayedHNFLattice) (target : List ZVector)
    (C : SpanContainmentCertificate)
    (hvalid : C.valid L.rank L.basis target = true)
    {j : ℕ} (hj : j < target.length) :
    zfun L.rank (target.getD j []) ∈ L.moduleSpan := by
  unfold SpanContainmentCertificate.valid at hvalid
  simp only [Bool.and_eq_true] at hvalid
  have hjmem : j ∈ List.range target.length := by
    simp [hj]
  have hjB := (List.all_eq_true.mp hvalid.2) j hjmem
  have heq :
      zlinComb L.rank L.basis (C.coeffs.getD j []) =
        znormalize L.rank (target.getD j []) :=
    of_decide_eq_true hjB
  have hmem := L.zlinComb_mem_moduleSpan (C.coeffs.getD j [])
  rw [heq] at hmem
  simpa using hmem

/-- One elimination step for a finer HNF lattice preserves the *coarser* coset
whenever the fine basis is certified to lie in the coarse span. -/
theorem DisplayedHNFLattice.congruent_reduceAt_of_containment
    (coarse fine : DisplayedHNFLattice)
    (hrank : fine.rank = coarse.rank)
    (C : SpanContainmentCertificate)
    (hC : C.valid coarse.rank coarse.basis fine.basis = true)
    (x : ZVector) {j : ℕ} (hj : j < fine.basis.length) :
    coarse.Congruent x (fine.reduceAt x j) := by
  unfold DisplayedHNFLattice.reduceAt
  by_cases hd : fine.diag j = 0
  · simp only [hd, if_pos]
    simpa [hrank] using coarse.congruent_znormalize x
  · simp only [hd, if_false]
    unfold DisplayedHNFLattice.Congruent
    rw [hrank]
    rw [zfun_zsub, zfun_zscale]
    have hb := C.targetBasis_mem_moduleSpan_of_valid coarse fine.basis hC hj
    have hs := coarse.moduleSpan.smul_mem
      (((zcoeff x j - zcoeff x j % fine.diag j) / fine.diag j) : ℤ) hb
    convert hs using 1 <;> ext i <;> simp <;> ring

/-- Folding fine HNF eliminations preserves the coarse lattice coset. -/
theorem DisplayedHNFLattice.congruent_reduceFold_of_containment
    (coarse fine : DisplayedHNFLattice)
    (hrank : fine.rank = coarse.rank)
    (C : SpanContainmentCertificate)
    (hC : C.valid coarse.rank coarse.basis fine.basis = true)
    (indices : List ℕ)
    (hindices : ∀ j ∈ indices, j < fine.basis.length)
    (x : ZVector) :
    coarse.Congruent x
      (indices.foldl (fun acc j => fine.reduceAt acc j) x) := by
  induction indices generalizing x with
  | nil =>
      simp [DisplayedHNFLattice.congruent_refl]
  | cons j tail ih =>
      simp only [List.foldl_cons]
      have hj : j < fine.basis.length := hindices j (by simp)
      have hstep : coarse.Congruent x (fine.reduceAt x j) :=
        coarse.congruent_reduceAt_of_containment fine hrank C hC x hj
      have htail : ∀ k ∈ tail, k < fine.basis.length := by
        intro k hk
        exact hindices k (by simp [hk])
      exact coarse.congruent_trans hstep
        (ih htail (fine.reduceAt x j))

/-- Full fine reduction stays in the coarse coset.  This is the semantic
content of an ideal inclusion before canonical representatives are compared. -/
theorem DisplayedHNFLattice.congruent_reduce_of_containment
    (coarse fine : DisplayedHNFLattice)
    (hrank : fine.rank = coarse.rank)
    (hfbasis : fine.basis.length = fine.rank)
    (C : SpanContainmentCertificate)
    (hC : C.valid coarse.rank coarse.basis fine.basis = true)
    (x : ZVector) :
    coarse.Congruent x (fine.reduce x) := by
  unfold DisplayedHNFLattice.reduce
  have hnorm : coarse.Congruent x (znormalize fine.rank x) := by
    simpa [hrank] using coarse.congruent_znormalize x
  have hindices :
      ∀ j ∈ (List.range fine.rank).reverse, j < fine.basis.length := by
    intro j hj
    have hjrank : j < fine.rank := by
      have : j ∈ List.range fine.rank := by simpa using hj
      simpa using this
    rw [hfbasis]
    exact hjrank
  have hfold := coarse.congruent_reduceFold_of_containment
    fine hrank C hC (List.range fine.rank).reverse hindices
      (znormalize fine.rank x)
  exact coarse.congruent_trans hnorm hfold

/-- **Generic projective quotient law.**  If the fine HNF is displayed inside
the coarse HNF, then coarse reduction of a fine representative is exactly the
coarse representative of the original vector. -/
theorem DisplayedHNFLattice.reduce_reduce_eq_of_containment
    (coarse fine : DisplayedHNFLattice)
    (hcoarse : coarse.TriangularShape)
    (hfine : fine.TriangularShape)
    (hrank : fine.rank = coarse.rank)
    (C : SpanContainmentCertificate)
    (hC : C.valid coarse.rank coarse.basis fine.basis = true)
    (x : ZVector) :
    coarse.reduce (fine.reduce x) = coarse.reduce x := by
  have hcong := coarse.congruent_reduce_of_containment
    fine hrank hfine.1 C hC x
  have hcanon := coarse.reductionRespectsCongruence_of_triangularShape hcoarse
  exact (hcanon x (fine.reduce x) hcong).symm

/-- Rank coherence missing from the older Boolean refinement checker.  It is a
semantic precondition for two displayed ideal powers to be quotients of the
same integral power-basis lattice. -/
def DisplayedPrimeIdealRefinement.RankCoherent
    (R : DisplayedPrimeIdealRefinement) : Prop :=
  R.fine.idealPower.rank = R.coarse.idealPower.rank

/-- Strengthened functional checker for an actual projective quotient map.  The
older `validB` omitted rank equality; this wrapper makes the semantic condition
machine-checkable without changing the already-promoted constructor API. -/
def DisplayedPrimeIdealRefinement.projectiveValidB
    (R : DisplayedPrimeIdealRefinement) : Bool :=
  R.validB &&
    decide (R.fine.idealPower.rank = R.coarse.idealPower.rank)

/-- The strengthened checker exposes both the old certificate and rank
coherence as ordinary propositions. -/
theorem DisplayedPrimeIdealRefinement.projectiveValidB_parts
    (R : DisplayedPrimeIdealRefinement)
    (h : R.projectiveValidB = true) :
    R.validB = true ∧ R.RankCoherent := by
  unfold DisplayedPrimeIdealRefinement.projectiveValidB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  simpa [DisplayedPrimeIdealRefinement.RankCoherent] using
    (of_decide_eq_true h.2)

/-- A valid displayed refinement with coherent ranks has the expected exact
projective reduction law for every algebraic vector. -/
theorem DisplayedPrimeIdealRefinement.reduce_fine_to_coarse_of_validB
    (R : DisplayedPrimeIdealRefinement)
    (hvalid : R.validB = true)
    (hrank : R.RankCoherent)
    (x : ZVector) :
    R.coarse.reduce (R.fine.reduce x) = R.coarse.reduce x := by
  have hparts := hvalid
  unfold DisplayedPrimeIdealRefinement.validB at hparts
  simp only [Bool.and_eq_true] at hparts
  rcases hparts with
    ⟨⟨⟨⟨_hkeyB, _hexpB⟩, hcoarseB⟩, hfineB⟩, hcontainB⟩
  have hcoarse := R.coarse.idealPower.triangularShape_of_shapeValid hcoarseB
  have hfine := R.fine.idealPower.triangularShape_of_shapeValid hfineB
  exact R.coarse.idealPower.reduce_reduce_eq_of_containment
    R.fine.idealPower hcoarse hfine hrank R.containment hcontainB x

/-- Cylinder-level form: every exact vector produces nested finite cylinders
across a valid coherent displayed ideal-power refinement. -/
theorem DisplayedPrimeIdealRefinement.ofVector_refinesB_of_validB
    (R : DisplayedPrimeIdealRefinement)
    (hvalid : R.validB = true)
    (hrank : R.RankCoherent)
    (x : ZVector) :
    (PrimeIdealCylinder.ofVector R.coarse x).refinesB
      (PrimeIdealCylinder.ofVector R.fine x) = true := by
  have hparts := hvalid
  unfold DisplayedPrimeIdealRefinement.validB at hparts
  simp only [Bool.and_eq_true] at hparts
  rcases hparts with
    ⟨⟨⟨⟨hkeyB, hexpB⟩, _hcoarseB⟩, _hfineB⟩, _hcontainB⟩
  have hkey : R.coarse.key = R.fine.key := of_decide_eq_true hkeyB
  have hexp : R.coarse.exponent ≤ R.fine.exponent := of_decide_eq_true hexpB
  have hreduce := R.reduce_fine_to_coarse_of_validB hvalid hrank x
  unfold PrimeIdealCylinder.refinesB PrimeIdealCylinder.ofVector
  unfold PrimeIdealQuotientState.reducesToB
  unfold PrimeIdealPowerQuotientModel.stateOfVector
  simp [hkey, hexp, hreduce]

/-- The older `sourceRefinesB` executable checker is therefore a consequence
of the semantic refinement theorem, not a proof oracle. -/
theorem DisplayedPrimeIdealRefinement.sourceRefinesB_of_validB
    (R : DisplayedPrimeIdealRefinement)
    (hvalid : R.validB = true)
    (hrank : R.RankCoherent)
    (x : ZVector) :
    R.sourceRefinesB x = true := by
  unfold DisplayedPrimeIdealRefinement.sourceRefinesB
  rw [hvalid]
  simp only [Bool.true_and]
  exact R.ofVector_refinesB_of_validB hvalid hrank x

/-- Every cylinder produced directly from its exact source contains that source;
this is independent of any ladder/refinement data. -/
theorem all_ofVector_containsVectorB
    (models : List PrimeIdealPowerQuotientModel) (x : ZVector) :
    (models.map (fun M => PrimeIdealCylinder.ofVector M x)).all
      (fun C => C.containsVectorB x) = true := by
  induction models with
  | nil => rfl
  | cons M rest ih =>
      simp [PrimeIdealCylinder.ofVector_contains, ih]

/-- Rank-coherent adjacent certificates turn the executable ladder-link checker
into an actual projective chain for every exact source vector. -/
theorem precisionLadderLinksB_source_chain
    (models : List PrimeIdealPowerQuotientModel)
    (refs : List DisplayedPrimeIdealRefinement)
    (hlinks : precisionLadderLinksB models refs = true)
    (hranks : ∀ R ∈ refs, R.RankCoherent)
    (x : ZVector) :
    cylinderChainValidB
      (models.map (fun M => PrimeIdealCylinder.ofVector M x)) = true := by
  induction models generalizing refs with
  | nil =>
      cases refs <;> simp [precisionLadderLinksB, cylinderChainValidB] at hlinks ⊢
  | cons m0 tail ih =>
      cases tail with
      | nil =>
          cases refs <;> simp [precisionLadderLinksB, cylinderChainValidB] at hlinks ⊢
      | cons m1 rest =>
          cases refs with
          | nil =>
              simp [precisionLadderLinksB] at hlinks
          | cons R Rs =>
              simp only [precisionLadderLinksB, Bool.and_eq_true] at hlinks
              rcases hlinks with ⟨⟨⟨hcoarseB, hfineB⟩, hRvalid⟩, htail⟩
              have hcoarse : R.coarse = m0 := of_decide_eq_true hcoarseB
              have hfine : R.fine = m1 := of_decide_eq_true hfineB
              subst m0
              subst m1
              simp only [List.map, cylinderChainValidB, Bool.and_eq_true]
              refine ⟨R.ofVector_refinesB_of_validB hRvalid ?_ x, ?_⟩
              · exact hranks R (by simp)
              · apply ih
                · exact htail
                · intro S hS
                  exact hranks S (by simp [hS])

/-- **Finite projective traces are generically correct.**  Once every adjacent
refinement has coherent rank, `sourceTraceValidB` follows for every exact
vector from the structural HNF theorems.  No residue enumeration is involved. -/
theorem DisplayedPrimeIdealPrecisionLadder.sourceTraceValidB_of_validB
    (L : DisplayedPrimeIdealPrecisionLadder)
    (hvalid : L.validB = true)
    (hranks : ∀ R ∈ L.refinements, R.RankCoherent)
    (x : ZVector) :
    L.sourceTraceValidB x = true := by
  have hparts := hvalid
  unfold DisplayedPrimeIdealPrecisionLadder.validB at hparts
  simp only [Bool.and_eq_true] at hparts
  unfold DisplayedPrimeIdealPrecisionLadder.sourceTraceValidB
  rw [hvalid]
  simp only [Bool.true_and]
  unfold DisplayedPrimeIdealPrecisionLadder.trace
  unfold FinitePrimeIdealCylinderTrace.validB
  simp only [Bool.and_eq_true]
  refine ⟨all_ofVector_containsVectorB L.models x, ?_⟩
  exact precisionLadderLinksB_source_chain
    L.models L.refinements hparts.2 hranks x

/-- Functional validity checker for a precision ladder as a genuine finite
projective system.  This is still finite executable data. -/
def DisplayedPrimeIdealPrecisionLadder.projectiveValidB
    (L : DisplayedPrimeIdealPrecisionLadder) : Bool :=
  L.validB && L.refinements.all
    (fun R => R.projectiveValidB)

/-- A projectively valid finite ladder produces a coherent trace for every exact
source vector, with no separately supplied rank hypotheses. -/
theorem DisplayedPrimeIdealPrecisionLadder.sourceTraceValidB_of_projectiveValidB
    (L : DisplayedPrimeIdealPrecisionLadder)
    (hvalid : L.projectiveValidB = true)
    (x : ZVector) :
    L.sourceTraceValidB x = true := by
  unfold DisplayedPrimeIdealPrecisionLadder.projectiveValidB at hvalid
  simp only [Bool.and_eq_true] at hvalid
  apply L.sourceTraceValidB_of_validB hvalid.1
  intro R hR
  have hRB := (List.all_eq_true.mp hvalid.2) R hR
  exact (R.projectiveValidB_parts hRB).2

/-! ### Infinite semantic completion tower

The runtime continues to expose only finite requested prefixes.  The semantic
layer can nevertheless state the actual ideal-adic limit object as a projective
sequence of those same canonical quotients.  The structure below contains no
search and no analytic approximation: it is the inverse-limit presentation
`lim O/𝔭^(n+1)` with all bonding maps still given by the executable reducers.
-/


/-- A full displayed prime-ideal completion tower.  Concrete arithmetic may
produce finite prefixes on demand; theorem-level data certifies that the
levels are exactly the successive powers of one selected prime ideal. -/
structure DisplayedPrimeIdealCompletionTower where
  rank : ℕ
  key : PrimeIdealPlaceKey
  models : ℕ → PrimeIdealPowerQuotientModel
  steps : ℕ → DisplayedPrimeIdealRefinement
  model_rank : ∀ n, (models n).idealPower.rank = rank
  model_key : ∀ n, (models n).key = key
  model_exponent : ∀ n, (models n).exponent = n + 1
  step_coarse : ∀ n, (steps n).coarse = models n
  step_fine : ∀ n, (steps n).fine = models (n + 1)
  step_valid : ∀ n, (steps n).validB = true

namespace DisplayedPrimeIdealCompletionTower

/-- Every displayed completion step is automatically rank coherent. -/
theorem step_rankCoherent (T : DisplayedPrimeIdealCompletionTower) (n : ℕ) :
    (T.steps n).RankCoherent := by
  unfold DisplayedPrimeIdealRefinement.RankCoherent
  rw [T.step_fine n, T.step_coarse n, T.model_rank (n + 1), T.model_rank n]

/-- Every level of a completion tower has valid triangular HNF shape, extracted
from the next displayed refinement certificate. -/
theorem model_triangularShape (T : DisplayedPrimeIdealCompletionTower) (n : ℕ) :
    (T.models n).idealPower.TriangularShape := by
  have h := T.step_valid n
  have hc := T.step_coarse n
  unfold DisplayedPrimeIdealRefinement.validB at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨_hkey, _hexp⟩, hshape⟩, _hfine⟩, _hcontain⟩
  rw [hc] at hshape
  exact (T.models n).idealPower.triangularShape_of_shapeValid hshape

end DisplayedPrimeIdealCompletionTower

/-- Semantic ideal-adic point as a compatible sequence of canonical finite
quotient representatives.  This is deliberately outside the runtime payload. -/
structure PrimeIdealCompletionPoint (T : DisplayedPrimeIdealCompletionTower) where
  residue : ℕ → ZVector
  canonical : ∀ n, (T.models n).reduce (residue n) = residue n
  compatible : ∀ n, (T.models n).reduce (residue (n + 1)) = residue n

/-- Canonical HNF reduction is idempotent under the generic quotient theorem. -/
theorem PrimeIdealPowerQuotientModel.reduce_idempotent_of_triangularShape
    (M : PrimeIdealPowerQuotientModel)
    (hshape : M.idealPower.TriangularShape)
    (x : ZVector) :
    M.reduce (M.reduce x) = M.reduce x := by
  have hcong := M.idealPower.reduce_congruent hshape.1 x
  have hcanon := M.idealPower.reductionRespectsCongruence_of_triangularShape hshape
  exact (hcanon x (M.reduce x) hcong).symm

/-- Every exact algebraic vector determines a point of the full displayed
ideal-adic completion tower.  The finite coordinates are exactly the same
canonical reductions used by the executable constructor. -/
def DisplayedPrimeIdealCompletionTower.pointOfVector
    (T : DisplayedPrimeIdealCompletionTower) (x : ZVector) :
    PrimeIdealCompletionPoint T where
  residue n := (T.models n).reduce x
  canonical n := by
    exact (T.models n).reduce_idempotent_of_triangularShape
      (T.model_triangularShape n) x
  compatible n := by
    have hstep := (T.steps n).reduce_fine_to_coarse_of_validB
      (T.step_valid n) (T.step_rankCoherent n) x
    rw [T.step_coarse n, T.step_fine n] at hstep
    exact hstep

/-- Finite observation of a semantic completion point. -/
def PrimeIdealCompletionPoint.prefix
    {T : DisplayedPrimeIdealCompletionTower}
    (z : PrimeIdealCompletionPoint T) (N : ℕ) : List ZVector :=
  (List.range N).map z.residue

/-- The semantic completion point generated by an exact vector has, at every
finite requested prefix, exactly the reductions computed by the functional
finite constructor. -/
theorem DisplayedPrimeIdealCompletionTower.pointOfVector_prefix
    (T : DisplayedPrimeIdealCompletionTower) (x : ZVector) (N : ℕ) :
    (T.pointOfVector x).prefix N =
      (List.range N).map (fun n => (T.models n).reduce x) := rfl

/-! ## 15. Completed local affine dynamics

The projective tower above is not merely a compatible family of quotient
sets.  The displayed `β`-stability certificates let the same exact affine
operation used by the executable local runtime descend to the entire inverse
limit.  This is the semantic completion counterpart of `pathState`; it is
proved from the generic quotient laws, not from any finite residue census.
-/

/-- A completion tower equipped at every precision with the same exact
power-basis ring and a displayed certificate that multiplication by `β`
preserves the corresponding ideal power.  The data are still explicit; the
validity assertion below is theorem-layer semantics.

`generator` is the ring element whose powers are required to become
"invisible" (nilpotent) in the displayed quotient -- defaulted to `β` itself
so every existing tower keeps its exact prior meaning untouched. Different
finite places of the same ring can be uniformizers for *different* elements
(e.g. `β` at a ramified place, `β - 1`, or any other element, at a place
where `β` itself is a unit); hardcoding `β` here made every place answer to
the same generator regardless of what that place actually completes, which
is what made `StrictBetaContractive` unsatisfiable together with
`CofinalBasisDivisibility` at places where `β` is not the natural
uniformizer. -/
structure DisplayedPrimeIdealAffineCompletionTower where
  ring : ExactPowerBasisRing
  tower : DisplayedPrimeIdealCompletionTower
  betaStability : ℕ → BetaIdealStabilityCertificate
  generator : ZVector :=
    ring.betaMul ((List.range ring.rank).map (fun i => if i = 0 then (1 : ℤ) else 0))

def DisplayedPrimeIdealCompletionTower.CofinalBasisDivisibility
    (T : DisplayedPrimeIdealCompletionTower) : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∃ d : ℤ,
    B < d.natAbs ∧
      (T.models N).idealPower.BasisCoordinatesDivisibleBy d

def DisplayedPrimeIdealAffineCompletionTower.ringElemPowMul
    (R : ExactPowerBasisRing) (elem : ZVector) : ℕ → ZVector → ZVector
  | 0, x => znormalize R.rank x
  | k + 1, x => R.mul elem (ringElemPowMul R elem k x)

def DisplayedPrimeIdealAffineCompletionTower.StrictBetaContractive
    (T : DisplayedPrimeIdealAffineCompletionTower) : Prop :=
  ∀ n : ℕ, ∀ x : ZVector,
    zfun (T.tower.models n).idealPower.rank
      (DisplayedPrimeIdealAffineCompletionTower.ringElemPowMul
        T.ring T.generator (n + 1) x) ∈
      (T.tower.models n).idealPower.moduleSpan

/-- Completion points are determined by their residue sequence; proof fields
carry no extra mathematical data. -/
@[ext] theorem PrimeIdealCompletionPoint.ext_residue
    {T : DisplayedPrimeIdealCompletionTower}
    {z w : PrimeIdealCompletionPoint T}
    (h : z.residue = w.residue) : z = w := by
  cases z with
  | mk zr zc zp =>
      cases w with
      | mk wr wc wp =>
          cases h
          rfl

namespace DisplayedPrimeIdealAffineCompletionTower


/-- The finite affine runtime carried by one precision of the completion
tower. -/
def runtime (T : DisplayedPrimeIdealAffineCompletionTower) (n : ℕ) :
    PrimeIdealAffineRuntime where
  ring := T.ring
  model := T.tower.models n
  betaStability := T.betaStability n

/-- Semantic validity of the infinite displayed affine tower.  No infinite
Boolean search is introduced: every finite runtime is required to carry its
ordinary executable validity certificate. -/
def Valid (T : DisplayedPrimeIdealAffineCompletionTower) : Prop :=
  ∀ n, (T.runtime n).validB = true

/-- Runtime validity gives the rank coherence between the exact ring and every
level of the completion tower. -/
theorem runtime_rank
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (n : ℕ) :
    (T.tower.models n).idealPower.rank = T.ring.rank := by
  exact (T.runtime n).idealPower_rank_eq_ring_rank_of_validB (hT n)

/-- A small residue-level consequence of the generic affine quotient theorem.
It is useful below because the completion point stores representatives rather
than `PrimeIdealQuotientState` records. -/
theorem reduce_affine_reduce_eq
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (n : ℕ) (digit x : ZVector) :
    (T.tower.models n).reduce
        (zadd T.ring.rank digit
          (T.ring.betaMul ((T.tower.models n).reduce x))) =
      (T.tower.models n).reduce
        (zadd T.ring.rank digit (T.ring.betaMul x)) := by
  have hstate :=
    ((T.runtime n).affineReductionCompatible_of_validB_generic (hT n))
      digit x
  exact congrArg PrimeIdealQuotientState.residues hstate

/-- Exact affine action `digit + βx` on a completed ideal-adic point.  Each
coordinate is computed by the same finite reducer used by the executable
constructor. -/
def affinePoint
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (digit : ZVector)
    (z : PrimeIdealCompletionPoint T.tower) :
    PrimeIdealCompletionPoint T.tower where
  residue n :=
    (T.tower.models n).reduce
      (zadd T.ring.rank digit (T.ring.betaMul (z.residue n)))
  canonical n := by
    exact (T.tower.models n).reduce_idempotent_of_triangularShape
      (T.tower.model_triangularShape n)
      (zadd T.ring.rank digit (T.ring.betaMul (z.residue n)))
  compatible n := by
    have hprojective :=
      (T.tower.steps n).reduce_fine_to_coarse_of_validB
        (T.tower.step_valid n) (T.tower.step_rankCoherent n)
        (zadd T.ring.rank digit (T.ring.betaMul (z.residue (n + 1))))
    rw [T.tower.step_coarse n, T.tower.step_fine n] at hprojective
    calc
      (T.tower.models n).reduce
          ((T.tower.models (n + 1)).reduce
            (zadd T.ring.rank digit
              (T.ring.betaMul (z.residue (n + 1))))) =
          (T.tower.models n).reduce
            (zadd T.ring.rank digit
              (T.ring.betaMul (z.residue (n + 1)))) := hprojective
      _ = (T.tower.models n).reduce
            (zadd T.ring.rank digit
              (T.ring.betaMul
                ((T.tower.models n).reduce (z.residue (n + 1))))) := by
            symm
            exact T.reduce_affine_reduce_eq hT n digit (z.residue (n + 1))
      _ = (T.tower.models n).reduce
            (zadd T.ring.rank digit (T.ring.betaMul (z.residue n))) := by
            rw [z.compatible n]

/-- The exact embedding into the completion intertwines the exact affine map
with the completed affine action. -/
theorem affinePoint_pointOfVector
    (T : DisplayedPrimeIdealAffineCompletionTower)
    (hT : T.Valid) (digit x : ZVector) :
    T.affinePoint hT digit (T.tower.pointOfVector x) =
      T.tower.pointOfVector
        (zadd T.ring.rank digit (T.ring.betaMul x)) := by
  apply PrimeIdealCompletionPoint.ext_residue
  funext n
  exact T.reduce_affine_reduce_eq hT n digit x

end DisplayedPrimeIdealAffineCompletionTower

/-! ## 1. Semantic certification of the displayed prime-power chain

The basic completion theorem only needs nested quotient lattices.  For
Barge--Kwapisz we need the stronger fact that those lattices are the displayed
successive powers of one selected prime ideal.  The executable constructor
already carries `DisplayedIdealPowerStep` certificates; the missing bridge is
to prove once that their finite span certificates really state equality of the
corresponding integer submodules.

This section does exactly that.  Nothing is recomputed by theorem search and no
finite instance is enumerated.  The semantic object below is deliberately only
a certification layer around the executable displayed bases.
-/

/-- Semantic integer span of an arbitrary serialized generator list at a fixed
power-basis rank.  This generalizes `DisplayedHNFLattice.moduleSpan` to the
non-HNF product-generator lists used by ideal multiplication certificates. -/
def displayedGeneratorSpan (rank : ℕ) (gens : List ZVector) :
    Submodule ℤ (Fin rank → ℤ) :=
  Submodule.span ℤ
    {v | ∃ j : ℕ, j < gens.length ∧
      v = zfun rank (gens.getD j [])}

/-- The arbitrary-list semantic span specializes definitionally to the semantic
span already used for displayed HNF lattices. -/
theorem displayedGeneratorSpan_basis_eq_moduleSpan
    (L : DisplayedHNFLattice) :
    displayedGeneratorSpan L.rank L.basis = L.moduleSpan := by
  rfl

/-- A checked containment certificate puts each target generator into the
semantic span of the source generator list. -/
theorem SpanContainmentCertificate.target_mem_displayedGeneratorSpan_of_valid
    (rank : ℕ) (source target : List ZVector)
    (C : SpanContainmentCertificate)
    (hvalid : C.valid rank source target = true)
    {j : ℕ} (hj : j < target.length) :
    zfun rank (target.getD j []) ∈ displayedGeneratorSpan rank source := by
  let L : DisplayedHNFLattice := ⟨rank, source⟩
  have hmem := C.targetBasis_mem_moduleSpan_of_valid L target hvalid hj
  simpa [L, displayedGeneratorSpan, DisplayedHNFLattice.moduleSpan] using hmem

/-- Hence a checked finite containment certificate proves containment of the
whole generated integer submodules, not merely the displayed generators. -/
theorem SpanContainmentCertificate.displayedGeneratorSpan_le_of_valid
    (rank : ℕ) (source target : List ZVector)
    (C : SpanContainmentCertificate)
    (hvalid : C.valid rank source target = true) :
    displayedGeneratorSpan rank target ≤ displayedGeneratorSpan rank source := by
  intro v hv
  refine Submodule.span_induction
    (p := fun w _ => w ∈ displayedGeneratorSpan rank source)
    ?_ ?_ ?_ ?_ hv
  · intro w hw
    rcases hw with ⟨j, hj, rfl⟩
    exact C.target_mem_displayedGeneratorSpan_of_valid
      rank source target hvalid hj
  · exact (displayedGeneratorSpan rank source).zero_mem
  · intro x y _ _ hx hy
    exact (displayedGeneratorSpan rank source).add_mem hx hy
  · intro a x _ hx
    exact (displayedGeneratorSpan rank source).smul_mem a hx

/-- A checked bidirectional span certificate therefore proves literal equality
of the generated integer submodules. -/
theorem SpanEqualityCertificate.displayedGeneratorSpan_eq_of_valid
    (rank : ℕ) (left right : List ZVector)
    (C : SpanEqualityCertificate)
    (hvalid : C.valid rank left right = true) :
    displayedGeneratorSpan rank left = displayedGeneratorSpan rank right := by
  unfold SpanEqualityCertificate.valid at hvalid
  simp only [Bool.and_eq_true] at hvalid
  apply le_antisymm
  · exact C.leftFromRight.displayedGeneratorSpan_le_of_valid
      rank right left hvalid.1
  · exact C.rightFromLeft.displayedGeneratorSpan_le_of_valid
      rank left right hvalid.2

/-- Semantic content of one successful executable ideal-multiplication step:
the displayed next HNF spans exactly the product-generator lattice of the
previous displayed power with the displayed prime ideal. -/
theorem DisplayedIdealPowerStep.nextSpan_eq_productSpan_of_valid
    (R : ExactPowerBasisRing) (S : DisplayedIdealPowerStep)
    (hvalid : S.valid R = true) :
    displayedGeneratorSpan R.rank S.next.basis =
      displayedGeneratorSpan R.rank
        (R.productGenerators S.previous.basis S.primeIdeal.basis) := by
  have h := hvalid
  unfold DisplayedIdealPowerStep.valid at h
  simp only [Bool.and_eq_true] at h
  have hspan :
      S.spanCertificate.valid R.rank
        (R.productGenerators S.previous.basis S.primeIdeal.basis)
        S.next.basis = true := h.2
  exact (S.spanCertificate.displayedGeneratorSpan_eq_of_valid
    R.rank (R.productGenerators S.previous.basis S.primeIdeal.basis)
      S.next.basis hspan).symm

/-- Structural witness tying an already-defined completion tower to the
successive executable ideal-product certificates for one fixed displayed prime
ideal.  The ring is intentionally external so a finite adelic family can own
one common exact ring rather than duplicating it at every place. -/
structure DisplayedPrimeIdealPowerCertificate
    (T : DisplayedPrimeIdealCompletionTower) where
  primeIdeal : DisplayedHNFLattice
  powerSteps : ℕ → DisplayedIdealPowerStep
  base : (T.models 0).idealPower = primeIdeal
  step_previous : ∀ n, (powerSteps n).previous = (T.models n).idealPower
  step_prime : ∀ n, (powerSteps n).primeIdeal = primeIdeal
  step_next : ∀ n, (powerSteps n).next = (T.models (n + 1)).idealPower

namespace DisplayedPrimeIdealPowerCertificate

/-- Semantic validity says every displayed multiplication certificate passes
its finite executable checker in the common exact ring. -/
def Valid {T : DisplayedPrimeIdealCompletionTower}
    (C : DisplayedPrimeIdealPowerCertificate T)
    (R : ExactPowerBasisRing) : Prop :=
  ∀ n, (C.powerSteps n).valid R = true

/-- The first completion lattice is literally the displayed selected prime
ideal at the level of generated integer submodules. -/
theorem baseSpan
    {T : DisplayedPrimeIdealCompletionTower}
    (C : DisplayedPrimeIdealPowerCertificate T)
    (R : ExactPowerBasisRing) :
    displayedGeneratorSpan R.rank (T.models 0).idealPower.basis =
      displayedGeneratorSpan R.rank C.primeIdeal.basis := by
  rw [C.base]

/-- **Actual displayed power-step theorem.**  Every adjacent completion level
is semantically the product of the previous level with the one fixed displayed
prime ideal.  Thus the inverse system is no longer merely an arbitrary
nested HNF tower once this certificate is supplied. -/
theorem stepSpan
    {T : DisplayedPrimeIdealCompletionTower}
    (C : DisplayedPrimeIdealPowerCertificate T)
    (R : ExactPowerBasisRing) (hC : C.Valid R) (n : ℕ) :
    displayedGeneratorSpan R.rank (T.models (n + 1)).idealPower.basis =
      displayedGeneratorSpan R.rank
        (R.productGenerators (T.models n).idealPower.basis C.primeIdeal.basis) := by
  rw [← C.step_next n, ← C.step_previous n, ← C.step_prime n]
  exact (C.powerSteps n).nextSpan_eq_productSpan_of_valid R (hC n)

end DisplayedPrimeIdealPowerCertificate

/-! ## 2. A genuine finite family of completed selected prime-ideal places -/


/-- One selected non-Archimedean place in the completed adelic constructor.
The exact number-field ring is deliberately *not* duplicated here; the family
below owns it once.

`generator`: the ring element this specific place is a completion *for* --
`none` means "use `β` itself" (every existing place keeps its exact prior
meaning). Different places of the same family can be completions for
different elements (e.g. one place is `β`'s own completion, another is
`β - 1`'s), since a single element need not be the natural uniformizer at
every place dividing the same ring. -/
structure DisplayedFiniteAdelicCompletionPlace where
  tower : DisplayedPrimeIdealCompletionTower
  betaStability : ℕ → BetaIdealStabilityCertificate
  primePowers : DisplayedPrimeIdealPowerCertificate tower
  generator : Option ZVector := none

/-- Semantic/certification family over one exact integral power-basis ring.
The executable constructor still consumes only finite ladders; this object
packages the theorem-level infinite towers and their displayed prime-power
certificates without duplicating the common ring at every place. -/
structure DisplayedFiniteAdelicCompletionFamily where
  ring : ExactPowerBasisRing
  places : List DisplayedFiniteAdelicCompletionPlace

namespace DisplayedFiniteAdelicCompletionFamily


/-- Reconstruct the already-proved one-place affine completion tower at a
selected family coordinate. -/
def affineTowerAt
    (F : DisplayedFiniteAdelicCompletionFamily)
    (i : Fin F.places.length) : DisplayedPrimeIdealAffineCompletionTower where
  ring := F.ring
  tower := (F.places.get i).tower
  betaStability := (F.places.get i).betaStability
  generator := ((F.places.get i).generator).getD
    (F.ring.betaMul ((List.range F.ring.rank).map (fun i => if i = 0 then (1 : ℤ) else 0)))

/-- Semantic validity of all selected affine towers.  The machine constructor
remains the finite functional builder; validity belongs only to this theorem-
level completion interface. -/
def Valid (F : DisplayedFiniteAdelicCompletionFamily) : Prop :=
  ∀ i : Fin F.places.length, (F.affineTowerAt i).Valid

/-- In addition to local affine validity, every selected tower is certified to
be the displayed successive-power tower of its one fixed prime ideal. -/
def PowerValid (F : DisplayedFiniteAdelicCompletionFamily) : Prop :=
  ∀ i : Fin F.places.length, (F.places.get i).primePowers.Valid F.ring

/-- Full theorem-layer validity required when the local inverse limits are to
be interpreted as the selected prime-ideal completions, rather than merely as
nested profinite lattice towers. -/
def AdelicValid (F : DisplayedFiniteAdelicCompletionFamily) : Prop :=
  F.Valid ∧ F.PowerValid

/-- The first quotient lattice at every selected place is the one fixed
displayed prime ideal certified for that place. -/
theorem selectedPlace_basePower
    (F : DisplayedFiniteAdelicCompletionFamily)
    (i : Fin F.places.length) :
    displayedGeneratorSpan F.ring.rank
        ((F.places.get i).tower.models 0).idealPower.basis =
      displayedGeneratorSpan F.ring.rank
        (F.places.get i).primePowers.primeIdeal.basis := by
  exact (F.places.get i).primePowers.baseSpan F.ring

/-- Every selected place in an adelically valid family satisfies the semantic
displayed prime-product recurrence at every precision. -/
theorem selectedPlace_powerStep
    (F : DisplayedFiniteAdelicCompletionFamily)
    (hF : F.AdelicValid) (i : Fin F.places.length) (n : ℕ) :
    displayedGeneratorSpan F.ring.rank
        ((F.places.get i).tower.models (n + 1)).idealPower.basis =
      displayedGeneratorSpan F.ring.rank
        (F.ring.productGenerators
          ((F.places.get i).tower.models n).idealPower.basis
          (F.places.get i).primePowers.primeIdeal.basis) := by
  exact (F.places.get i).primePowers.stepSpan F.ring (hF.2 i) n

/-- The completed finite local part is the dependent product of the selected
ideal-adic inverse limits. -/
abbrev LocalPoint (F : DisplayedFiniteAdelicCompletionFamily) :=
  (i : Fin F.places.length) →
    PrimeIdealCompletionPoint ((F.places.get i).tower)

/-- Diagonal exact embedding into every selected completed local factor. -/
def pointOfVector
    (F : DisplayedFiniteAdelicCompletionFamily) (x : ZVector) :
    F.LocalPoint :=
  fun i => (F.places.get i).tower.pointOfVector x

end DisplayedFiniteAdelicCompletionFamily

structure InfiniteQuotientEvidence (L : DisplayedHNFLattice) where
  infinite : Infinite ((Fin L.rank → ℤ) ⧸ L.moduleSpan)

inductive FiniteQuotientObstruction (L : DisplayedHNFLattice) where
  | infiniteQuotient (evidence : InfiniteQuotientEvidence L)
      (rankFailed : L.shapeValid = false)
  | finiteCheckRejected (rankFailed : L.shapeValid = false)

def FiniteQuotientObstruction.rankFailed {L : DisplayedHNFLattice} :
    FiniteQuotientObstruction L → L.shapeValid = false
  | .infiniteQuotient _ h => h
  | .finiteCheckRejected h => h

end FiniteAdelicCarrier.Executable
end Foundations
