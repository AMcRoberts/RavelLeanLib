import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics
import Foundations.RauzyProjection
import Foundations.GIFS
import Foundations.GraphAddress
import Foundations.GraphConnectivity
import Foundations.LatticeFinite
import Foundations.OverlapMeasure
import Foundations.GraphIFS.BoundaryGraph
import Foundations.RauzyCentralTile
import Foundations.RauzyCentralTileWalk
import Foundations.RauzySubstitutionCombinatorics
import Foundations.RauzyNumeration
import Foundations.RauzyTiling
import Foundations.RauzyBoundaryGraph

/-! # adelic / non-unit arithmetic of the incidence polynomial

Parted out of `Sources/SiegelRauzyFractals.lean` (Siegel–Thuswaldner, Mém.
SMF 118).  Faithful transcription of Siegel's own presentation — not routed
through Queffélec, *Substitution Dynamical Systems – Spectral Analysis*
-/

namespace Foundations
namespace RauzyAdelic

open Filter Topology Function
open MeasureTheory
open scoped BigOperators Matrix
open Foundations.GraphIFS Foundations.OverlapMeasure Foundations.RauzyCentralTile
open Foundations.RauzySubstitutionCombinatorics
open Foundations.RauzyNumeration
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph

structure SiegelAdelicLocalFactor where
  prime : ℕ
  ramificationIndex : ℕ
  residueDegree : ℕ
  definingPolynomial : Polynomial ℤ
  deriving DecidableEq

structure SiegelFinitePolyZ where
  coeffs : List ℤ

def SiegelFiniteQElem (d : ℕ) := Fin d → ℚ

structure SiegelFiniteLocalFactor where
  prime : ℕ
  ramificationIndex : ℕ
  residueDegree : ℕ
  definingPolynomial : SiegelFinitePolyZ

def siegelFiniteLocalDegree (factor : SiegelFiniteLocalFactor) : ℕ :=
  factor.ramificationIndex * factor.residueDegree

structure SiegelFiniteAdelicFactorization (d : ℕ) where
  charpoly : SiegelFinitePolyZ
  ramifiedPrimes : Finset ℕ
  factors : ℕ → List SiegelFiniteLocalFactor
  prime_index : ∀ p q, q ∈ factors p → q.prime = p
  degree_conservation : ∀ p, p ∈ ramifiedPrimes →
    (factors p).foldr (fun q n => siegelFiniteLocalDegree q + n) 0 = d

structure SiegelDedekindLocalFactor where
  prime : ℕ
  ramificationIndex : ℕ
  residueDegree : ℕ
  polynomial : SiegelFinitePolyZ

def siegelDedekindLocalDegree (q : SiegelDedekindLocalFactor) : ℕ :=
  q.ramificationIndex * q.residueDegree

structure SiegelDedekindFactorization (d : ℕ) where
  polynomial : SiegelFinitePolyZ
  factorsAt : ℕ → List SiegelDedekindLocalFactor
  ramifiedPrimes : Finset ℕ
  prime_alignment : ∀ p q, q ∈ factorsAt p → q.prime = p
  degree_sum : ∀ p, p ∈ ramifiedPrimes →
    (factorsAt p).foldr (fun q n => siegelDedekindLocalDegree q + n) 0 = d

def SiegelFiniteLocalPlace (ramifiedPrimes : Finset ℕ) :=
  {p : ℕ // p ∈ ramifiedPrimes}

def SiegelFiniteAdelicCoordinate (d : ℕ) (P : Type*)
    (ramifiedPrimes : Finset ℕ) :=
  SiegelFiniteQElem d × (SiegelFiniteLocalPlace ramifiedPrimes → P)

def SiegelAdelicLocalDegree (factor : SiegelAdelicLocalFactor) : ℕ :=
  factor.ramificationIndex * factor.residueDegree

def siegelIncidenceIntegerMatrix
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A) : Matrix A A ℤ :=
  (Foundations.WordSubstitution.incidenceMatrix σ).map (fun n : ℕ => (n : ℤ))

def siegelRamifiedPrimeSupport
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A) : Finset ℕ :=
  (Nat.factorization (Int.natAbs (Matrix.det (siegelIncidenceIntegerMatrix σ)))).support

noncomputable def siegelPolynomialModPrime (p : ℕ) (f : Polynomial ℤ) : Polynomial (ZMod p) :=
  f.map (Int.castRingHom (ZMod p))

noncomputable def siegelIncidenceCharpoly
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A) : Polynomial ℤ :=
  (siegelIncidenceIntegerMatrix σ).charpoly

def SiegelAdelicPlace (ramifiedPrimes : Finset ℕ) :=
  {p : ℕ // p ∈ ramifiedPrimes}

def SiegelAdelicCarrier (E P : Type*) (ramifiedPrimes : Finset ℕ) :=
  E × (SiegelAdelicPlace ramifiedPrimes → P)

def siegelAdelicExtension
    {E P : Type*} (centralTile : Set E) (localComponent : ℕ → Set P)
    (ramifiedPrimes : Finset ℕ) :
    Set (E × (SiegelAdelicPlace ramifiedPrimes → P)) :=
  {x | x.1 ∈ centralTile ∧
    ∀ p : SiegelAdelicPlace ramifiedPrimes, x.2 p ∈ localComponent p.1}

structure SiegelNonUnitAdelicState
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A) where
  ramifiedPrimes : Finset ℕ
  ramifiedPrimes_eq : ramifiedPrimes = siegelRamifiedPrimeSupport σ
  localFactors : ℕ → List SiegelAdelicLocalFactor
  factor_prime : ∀ p q, q ∈ localFactors p → q.prime = p
  factor_monic : ∀ p q, q ∈ localFactors p → q.definingPolynomial.Monic
  factor_degree : ∀ p q, q ∈ localFactors p →
    q.definingPolynomial.natDegree = q.residueDegree
  factor_irreducible : ∀ p q, q ∈ localFactors p →
    Irreducible (siegelPolynomialModPrime p q.definingPolynomial)
  factorization_mod_prime : ∀ p, p ∈ ramifiedPrimes →
    ((localFactors p).map (fun q =>
      (siegelPolynomialModPrime p q.definingPolynomial) ^ q.ramificationIndex)).prod =
        siegelPolynomialModPrime p (siegelIncidenceCharpoly σ)
  degree_conservation : ∀ p, p ∈ ramifiedPrimes →
    (localFactors p).foldr (fun q n => SiegelAdelicLocalDegree q + n) 0 =
      Fintype.card A
  localComponent : ℕ → Set ℚ

structure SiegelNonUnitRauzyData
    {A E : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace E] [AddCommMonoid E]
    (σ : Foundations.WordSubstitution.Substitution A) where
  centralTile : Set E
  subtiles : A → Set E
  subtile_union : centralTile = ⋃ a, subtiles a
  adelic : SiegelNonUnitAdelicState σ
  naturalExtension :
      Set (E × (SiegelAdelicPlace adelic.ramifiedPrimes → ℚ)) :=
    siegelAdelicExtension centralTile adelic.localComponent adelic.ramifiedPrimes

def siegelAdelicPlaceDegree
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Foundations.WordSubstitution.Substitution A}
    (state : SiegelNonUnitAdelicState σ) (p : SiegelAdelicPlace state.ramifiedPrimes) : ℕ :=
  (state.localFactors p.1).foldr
    (fun q n => SiegelAdelicLocalDegree q + n) 0

theorem siegelAdelicPlaceDegree_eq_alphabetCard
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Foundations.WordSubstitution.Substitution A}
    (state : SiegelNonUnitAdelicState σ)
    (p : SiegelAdelicPlace state.ramifiedPrimes) :
    siegelAdelicPlaceDegree state p = Fintype.card A :=
  state.degree_conservation p.1 p.2

theorem mem_siegelAdelicExtension_iff
    {E P : Type*} {centralTile : Set E} {localComponent : ℕ → Set P}
    {ramifiedPrimes : Finset ℕ}
    (x : E × (SiegelAdelicPlace ramifiedPrimes → P)) :
    x ∈ siegelAdelicExtension centralTile localComponent ramifiedPrimes ↔
      x.1 ∈ centralTile ∧
        ∀ p : SiegelAdelicPlace ramifiedPrimes, x.2 p ∈ localComponent p.1 := by
  rfl

theorem siegelAdelicExtension_fst_subset
    {E P : Type*} {centralTile : Set E} {localComponent : ℕ → Set P}
    {ramifiedPrimes : Finset ℕ} :
    (siegelAdelicExtension centralTile localComponent ramifiedPrimes).image
        Prod.fst ⊆ centralTile := by
  rintro x ⟨y, hy, hxy⟩
  subst x
  exact ((mem_siegelAdelicExtension_iff y).mp hy).1

def siegelAdelicProjection {E P : Type*} {ramifiedPrimes : Finset ℕ}
    (x : E × (SiegelAdelicPlace ramifiedPrimes → P)) : E := x.1

def siegelAdelicLocalProjection {E P : Type*}
    {ramifiedPrimes : Finset ℕ}
    (x : E × (SiegelAdelicPlace ramifiedPrimes → P))
    (p : SiegelAdelicPlace ramifiedPrimes) : P := x.2 p

def branchLocus {E : Type*} (tiles : Set (Set E)) : Set E :=
  {x | isTriplePoint tiles x}

def isInvertibleSubstitution {A : Type*}
    (σ : Foundations.WordSubstitution.Substitution A) : Prop :=
  Function.Bijective (Foundations.WordSubstitution.substituteWord σ)

structure AlgebraicLamination (G : Type*) [TopologicalSpace G] where
  geodesics : Set (G × G)
  closed : IsClosed geodesics
  invariant : ∀ g, (fun p => (g, p.2)) '' geodesics = geodesics
  flip_invariant : ∀ p, p ∈ geodesics → (p.2, p.1) ∈ geodesics

def markovPartition {E I : Type*}
    (space : Set E) (pieces : I → Set E) : Prop :=
  space = ⋃ i, pieces i

def substitutionTilingFlow {E : Type*}
    (tiles : Set (Set E)) (flow : ℝ → E → E) : Prop :=
  ∀ t, ∀ T ∈ tiles, ∀ x ∈ T, flow t x ∈ ⋃ U ∈ tiles, U

def freeGroupBoundary {G : Type*} : Set (G × G) := Set.univ

def trainTrackRepresentative {G : Type*}
    (map : G → G) (recurrent : Set G) : Prop :=
  ∀ x ∈ recurrent, map x ∈ recurrent

def localDegreeData (factors : ℕ → List SiegelAdelicLocalFactor) (p : ℕ) :
    List (ℕ × ℕ) :=
  (factors p).map (fun q => (q.ramificationIndex, q.residueDegree))

def localDegreeTotal (factors : ℕ → List SiegelAdelicLocalFactor) (p : ℕ) : ℕ :=
  (factors p).foldr
    (fun q n => SiegelAdelicLocalDegree q + n) 0

theorem siegelAdelicPlaceDegree_eq_localDegreeTotal
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Foundations.WordSubstitution.Substitution A}
    (state : SiegelNonUnitAdelicState σ)
    (p : SiegelAdelicPlace state.ramifiedPrimes) :
    siegelAdelicPlaceDegree state p =
      localDegreeTotal state.localFactors p.1 := by
  rfl

structure AdelicFactorData
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A) where
  factors : ℕ → List SiegelAdelicLocalFactor
  factor_prime : ∀ p q, q ∈ factors p → q.prime = p
  factor_monic : ∀ p q, q ∈ factors p → q.definingPolynomial.Monic
  factor_degree : ∀ p q, q ∈ factors p →
    q.definingPolynomial.natDegree = q.residueDegree
  factor_irreducible : ∀ p q, q ∈ factors p →
    Irreducible (siegelPolynomialModPrime p q.definingPolynomial)
  factorization_mod_prime : ∀ p, p ∈ siegelRamifiedPrimeSupport σ →
    ((factors p).map (fun q =>
      (siegelPolynomialModPrime p q.definingPolynomial) ^ q.ramificationIndex)).prod =
        siegelPolynomialModPrime p (siegelIncidenceCharpoly σ)
  degree_conservation : ∀ p, p ∈ siegelRamifiedPrimeSupport σ →
    (factors p).foldr
      (fun q n => SiegelAdelicLocalDegree q + n) 0 = Fintype.card A
  localComponent : ℕ → Set ℚ

def constructNonUnitAdelicState
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Foundations.WordSubstitution.Substitution A)
    (data : AdelicFactorData σ) : SiegelNonUnitAdelicState σ :=
  { ramifiedPrimes := siegelRamifiedPrimeSupport σ
    ramifiedPrimes_eq := rfl
    localFactors := data.factors
    factor_prime := data.factor_prime
    factor_monic := data.factor_monic
    factor_degree := data.factor_degree
    factor_irreducible := data.factor_irreducible
    factorization_mod_prime := data.factorization_mod_prime
    degree_conservation := data.degree_conservation
    localComponent := data.localComponent }

def adelicTranslate {E P : Type*} [Add E] [Add P]
    {ramifiedPrimes : Finset ℕ}
    (x t : E × (SiegelAdelicPlace ramifiedPrimes → P)) :
    E × (SiegelAdelicPlace ramifiedPrimes → P) :=
  (x.1 + t.1, fun p => x.2 p + t.2 p)

def adelicLocalMultiply {E P : Type*} [Mul E] [Mul P]
    {ramifiedPrimes : Finset ℕ}
    (x t : E × (SiegelAdelicPlace ramifiedPrimes → P)) :
    E × (SiegelAdelicPlace ramifiedPrimes → P) :=
  (x.1 * t.1, fun p => x.2 p * t.2 p)

def adelicExtension {E P : Type*}
    (central : Set E) (localComponent : ℕ → Set P)
    (ramifiedPrimes : Finset ℕ) :
    Set (E × (SiegelAdelicPlace ramifiedPrimes → P)) :=
  siegelAdelicExtension central localComponent ramifiedPrimes

/-- Trace over a `Fin n` index by an explicit `List.finRange` fold — the
`Finset.univ` / `Finset.sum` route carries `Classical.choice` transitively
even though it reduces, so it is avoided here. -/
def flvTrace (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  (List.finRange n).foldl (fun a i => a + M i i) 0

/-- Matrix product over a `Fin n` index by an explicit `List.finRange` fold
(same `Classical.choice`-avoidance as `flvTrace`). -/
def flvMul (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (List.finRange n).foldl (fun a k => a + M i k * N k j) 0

/-- `M + c·I`. -/
def flvAddScalar (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => M i j + (if i = j then c else 0)

/-- Characteristic polynomial `det(X·I − M)` of an integer matrix indexed by
`Fin n`, as a low-to-high coefficient array (`c 0 + c 1·X + … + c n·Xⁿ`,
`c n = 1`), via the Faddeev–LeVerrier recurrence.  `#eval`-reduces;
`#print axioms` is `[propext, Quot.sound]` (no `Classical.choice`). -/
def charpolyIntFLVFin (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Array ℤ := Id.run do
  if n = 0 then
    return #[1]
  let mut Mk : Matrix (Fin n) (Fin n) ℤ := M
  let mut ck : ℤ := -flvTrace n Mk
  let mut coeffs : Array ℤ := #[ck]
  for k in [2:n+1] do
    Mk := flvMul n M (flvAddScalar n Mk ck)
    ck := (-flvTrace n Mk) / (k : ℤ)
    coeffs := coeffs.push ck
  -- `coeffs = [c_{n-1}, …, c_0]` for `Xⁿ + c_{n-1}Xⁿ⁻¹ + … + c_0`; emit low-to-high with leading `1`.
  return coeffs.reverse.push 1

/-- Faddeev–LeVerrier characteristic polynomial for an integer matrix over an
index type equipped with an explicit enumeration `e : A ≃ Fin n`
(`Fintype.equivFin` is `noncomputable`, so the enumeration is supplied). -/
def charpolyIntFLV {A : Type*} [DecidableEq A] {n : ℕ} (e : A ≃ Fin n)
    (M : Matrix A A ℤ) : Array ℤ :=
  charpolyIntFLVFin n (Matrix.reindex e e M)

/-- Integer incidence matrix of a substitution on a `Fin n` alphabet, built
directly as `((σ j).count i : ℤ)` — definitionally equal to
`siegelIncidenceIntegerMatrix σ` but without the unused `[Fintype]` binder of
`Foundations.WordSubstitution.incidenceMatrix`, whose instance term drags
`Finset.univ` (hence `Classical.choice`) into `#print axioms` for this
Mathlib. -/
def flvIncidenceZ {n : ℕ}
    (σ : Foundations.WordSubstitution.Substitution (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (((σ j).count i : ℕ) : ℤ)

/-- `siegelIncidenceCharpoly` of a substitution on a `Fin n` alphabet as a
computable coefficient array. -/
def siegelIncidenceCharpolyFLV {n : ℕ}
    (σ : Foundations.WordSubstitution.Substitution (Fin n)) : Array ℤ :=
  charpolyIntFLVFin n (flvIncidenceZ σ)

/-- Coefficientwise reduction of a low-to-high integer coefficient array
modulo `p`. -/
def polyZModP (p : ℕ) (coeffs : Array ℤ) : Array (ZMod p) :=
  coeffs.map (fun a => (Int.cast a : ZMod p))


-- ── appended from Sources/SiegelRauzyFractals.lean (capstone-scaffolding split) ──

/-- Bridge: the FLV coefficient
array is the coefficient list of the `Polynomial ℤ` characteristic
polynomial, and its mod-`p` reduction is that of `siegelPolynomialModPrime`. -/
def charpolyIntFLV_correct_statement {n : ℕ}
    (σ : Foundations.WordSubstitution.Substitution (Fin n)) : Prop :=
  (∀ i : ℕ, ((siegelIncidenceCharpolyFLV σ).getD i 0)
      = (siegelIncidenceCharpoly σ).coeff i) ∧
  ∀ p : ℕ, ∀ i : ℕ,
    ((polyZModP p (siegelIncidenceCharpolyFLV σ)).getD i 0)
      = (siegelPolynomialModPrime p (siegelIncidenceCharpoly σ)).coeff i

end RauzyAdelic
end Foundations
