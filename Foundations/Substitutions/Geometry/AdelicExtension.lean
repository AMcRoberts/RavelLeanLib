import Mathlib
import Foundations.PrimeIdealLattices
import Foundations.RauzyTiling
import Foundations.FiniteAdelicCarrier.FinitePlaceProfile
import Foundations.Substitutions.Geometry.StableAffineRealization
import Foundations.Substitutions.Geometry.StableLatticeQuotient

open Foundations
open Foundations.Substitutions.Geometry.StableAffineRealization
open Foundations.Substitutions.Geometry.StableLatticeQuotient
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open IsDedekindDomain

/-! Non-unit adelic extension of the CSY geometric realization

The CSY quotient records the stable Archimedean conjugates for every Pisot
numeration, but in the non-unit case it is only the Archimedean projection of
the full geometric representation space.  The missing factors are the
completions at the finite places dividing `(beta)`.

This file connects the existing exact `FinitePlaceProfile` certificate to
that geometry.  A finite-place completion is required to realize the
certificate's simultaneous integrality predicate as a closed additive
lattice and multiplication by `beta` as a strict contraction.  Combining it
with the CSY data constructs one quotient map into the full product space;
the Archimedean projection is then proved to be exactly the original CSY
map.  Surjectivity of the adelic map is derived from compactness and dense
range, just as in the torus case, rather than retained as a certificate flag.
-/

namespace Foundations.Substitutions.Geometry
namespace AdelicExtension

/-! This is the non-unit analogue of the Carton--Sudbery--Yassawi stable quotient:
the stable Archimedean realization is enlarged by the finite completions at places over
`(β)`, as in Baker--Barge--Kwapisz and Minervino--Thuswaldner.  The lemmas below identify
the Archimedean projection with the stable quotient and derive coverage of the full
product from the same compactness/density mechanism. -/

open Foundations.Substitutions.Geometry.StableAffineRealization
open Foundations.Substitutions.Geometry.StableLatticeQuotient
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open IsDedekindDomain

variable {G A F K ι : Type*}
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [NormedAddCommGroup A] [CompleteSpace A]
  [NormedAddCommGroup F] [CompleteSpace F]
  [CommRing K] [Fintype ι]

/-! ## The finite-place completion supplied by a valuation profile -/

/-- Geometric realization of an exact finite-place profile.

`integral_iff_mem_lattice` is the bridge absent from a valuation-only
certificate: it says that the collar predicate already proved by
`FinitePlaceProfile` is precisely membership in the integral lattice of the
completed finite representation space.  `beta_intertwines` and
`betaAction` turn the certified valuation increase under multiplication by
`beta` into geometric contraction. -/
structure FinitePlaceCompletionData
    (C : FinitePlaceProfile ι K) (F : Type*)
    [NormedAddCommGroup F] [CompleteSpace F] where
  embed : K →+ F
  integralLattice : AddSubgroup F
  integralLattice_closed : IsClosed (integralLattice : Set F)
  integral_iff_mem_lattice :
    ∀ x : K, C.IntegralAtAll x ↔ embed x ∈ integralLattice
  betaAction : StableAction F
  beta_intertwines :
    ∀ x : K, embed (x * C.beta) = betaAction.action (embed x)

/-! ## Automatic action from a completed normed field -/

/-- The data needed when the local factor is already presented as a complete
normed field.  In this presentation the contraction action is not an
additional certificate: it is multiplication by the embedded beta. -/
structure NormedFieldCompletionData
    (C : FinitePlaceProfile ι K) (F : Type*)
    [NormedField F] [CompleteSpace F] where
  embed : K →+* F
  integralLattice : AddSubgroup F
  integralLattice_closed : IsClosed (integralLattice : Set F)
  integral_iff_mem_lattice :
    ∀ x : K, C.IntegralAtAll x ↔ embed x ∈ integralLattice
  beta_norm_lt_one : ‖embed C.beta‖ < 1

/-- Turn a completed normed-field presentation into the stable-action
interface used by the adelic realization. -/
def NormedFieldCompletionData.toFinitePlaceCompletionData
    {C : FinitePlaceProfile ι K} {F : Type*}
    [NormedField F] [CompleteSpace F]
    (P : NormedFieldCompletionData C F) : FinitePlaceCompletionData C F where
  embed := P.embed.toAddMonoidHom
  integralLattice := P.integralLattice
  integralLattice_closed := P.integralLattice_closed
  integral_iff_mem_lattice := by
    intro x
    exact P.integral_iff_mem_lattice x
  betaAction := {
    action := {
      toAddMonoidHom := {
        toFun := fun y => P.embed C.beta * y
        map_zero' := by simp
        map_add' := by simp [mul_add]
      }
      continuous_toFun := by fun_prop
    }
    ratio := ‖P.embed C.beta‖
    ratio_nonneg := norm_nonneg _
    ratio_lt_one := P.beta_norm_lt_one
    norm_action_le := by
      intro y
      change ‖P.embed C.beta * y‖ ≤ ‖P.embed C.beta‖ * ‖y‖
      rw [norm_mul]
  }
  beta_intertwines := by
    intro x
    change P.embed (x * C.beta) = P.embed C.beta * P.embed x
    rw [map_mul, mul_comm]

/-- A concrete number-field local-place presentation.  This is the bridge
from the abstract valuation profile to Mathlib's actual adic completion: the
only family-specific statement still required is that the profile's
integrality predicate agrees with the local valuation ring. -/
structure NumberFieldPlacePresentation
    (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    [IsDedekindDomain R] [IsFractionRing R K]
    [Module.Finite ℤ R] [Module.Free ℤ R]
    (C : FinitePlaceProfile Unit K) where
  place : HeightOneSpectrum R
  integral_iff_adic :
    ∀ x : K, C.IntegralAtAll x ↔
      NumberField.FinitePlace.embedding place x ∈
        (place.adicCompletionIntegers K : Set (place.adicCompletion K))
  beta_norm_lt_one :
    ‖NumberField.FinitePlace.embedding place C.beta‖ < 1

/-- Mathlib's finite-place completion realizes a single-place valuation
profile as a genuine contracting normed-field factor. -/
noncomputable def NumberFieldPlacePresentation.toNormedFieldCompletionData
    {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsDedekindDomain R] [IsFractionRing R K]
    [Module.Finite ℤ R] [Module.Free ℤ R]
    {C : FinitePlaceProfile Unit K}
    (P : NumberFieldPlacePresentation R K C) :
    NormedFieldCompletionData C (P.place.adicCompletion K) where
  embed := NumberField.FinitePlace.embedding P.place
  integralLattice := (P.place.adicCompletionIntegers K).toAddSubgroup
  integralLattice_closed := by
    exact Valued.isClosed_valuationSubring _
  integral_iff_mem_lattice := by
    intro x
    exact P.integral_iff_adic x
  beta_norm_lt_one := P.beta_norm_lt_one

/-! ## Normed-ring factors and indexed finite products -/

/-- A complete normed-ring presentation of the finite factor.  Unlike the
field-only presentation above, this also admits the finite product of local
completions, which is generally a ring rather than a field. -/
structure NormedRingCompletionData
    (C : FinitePlaceProfile ι K) (F : Type*)
    [NormedCommRing F] [CompleteSpace F] where
  embed : K →+* F
  integralLattice : AddSubgroup F
  integralLattice_closed : IsClosed (integralLattice : Set F)
  integral_iff_mem_lattice :
    ∀ x : K, C.IntegralAtAll x ↔ embed x ∈ integralLattice
  beta_norm_bound : ℝ
  beta_norm_bound_nonneg : 0 ≤ beta_norm_bound
  beta_norm_bound_lt_one : beta_norm_bound < 1
  beta_norm_le_bound : ‖embed C.beta‖ ≤ beta_norm_bound

/-- Construct the stable action of a normed-ring factor by multiplication by
the embedded beta. -/
noncomputable def NormedRingCompletionData.toFinitePlaceCompletionData
    {C : FinitePlaceProfile ι K} {F : Type*}
    [NormedCommRing F] [CompleteSpace F]
    (P : NormedRingCompletionData C F) : FinitePlaceCompletionData C F where
  embed := P.embed.toAddMonoidHom
  integralLattice := P.integralLattice
  integralLattice_closed := P.integralLattice_closed
  integral_iff_mem_lattice := by
    intro x
    exact P.integral_iff_mem_lattice x
  betaAction := {
    action := {
      toAddMonoidHom := {
        toFun := fun y => P.embed C.beta * y
        map_zero' := by simp
        map_add' := by simp [mul_add]
      }
      continuous_toFun := by fun_prop
    }
    ratio := P.beta_norm_bound
    ratio_nonneg := P.beta_norm_bound_nonneg
    ratio_lt_one := P.beta_norm_bound_lt_one
    norm_action_le := by
      intro y
      change ‖P.embed C.beta * y‖ ≤ P.beta_norm_bound * ‖y‖
      calc
        ‖P.embed C.beta * y‖ ≤ ‖P.embed C.beta‖ * ‖y‖ := norm_mul_le _ _
        _ ≤ P.beta_norm_bound * ‖y‖ := by
          exact mul_le_mul_of_nonneg_right P.beta_norm_le_bound
            (norm_nonneg _)
  }
  beta_intertwines := by
    intro x
    change P.embed (x * C.beta) = P.embed C.beta * P.embed x
    rw [map_mul]
    exact mul_comm _ _

/-- A finite-place product presentation with a possibly different complete
normed ring at each retained place. -/
structure IndexedNormedRingCompletionPresentation
    (C : FinitePlaceProfile ι K) (L : ι → Type*)
    [∀ P, NormedCommRing (L P)] [∀ P, CompleteSpace (L P)] where
  embed : K →+* (∀ P, L P)
  integralLattice : AddSubgroup (∀ P, L P)
  integralLattice_closed : IsClosed (integralLattice : Set (∀ P, L P))
  integral_iff_mem_lattice :
    ∀ x : K, C.IntegralAtAll x ↔ embed x ∈ integralLattice
  beta_norm_bound : ℝ
  beta_norm_bound_nonneg : 0 ≤ beta_norm_bound
  beta_norm_bound_lt_one : beta_norm_bound < 1
  beta_coordinate_norm_le :
    ∀ P, ‖embed C.beta P‖ ≤ beta_norm_bound

/-- Construct the common finite factor from all indexed local completions. -/
noncomputable def IndexedNormedRingCompletionPresentation.toNormedRingCompletionData
    {C : FinitePlaceProfile ι K} {L : ι → Type*}
    [∀ P, NormedCommRing (L P)] [∀ P, CompleteSpace (L P)]
    (P : IndexedNormedRingCompletionPresentation C L) :
    NormedRingCompletionData C (∀ P, L P) where
  embed := P.embed
  integralLattice := P.integralLattice
  integralLattice_closed := P.integralLattice_closed
  integral_iff_mem_lattice := P.integral_iff_mem_lattice
  beta_norm_bound := P.beta_norm_bound
  beta_norm_bound_nonneg := P.beta_norm_bound_nonneg
  beta_norm_bound_lt_one := P.beta_norm_bound_lt_one
  beta_norm_le_bound := by
    rw [pi_norm_le_iff_of_nonneg P.beta_norm_bound_nonneg]
    intro Q
    exact P.beta_coordinate_norm_le Q

/-! ## Mathlib's indexed number-field completion -/

/-- A number-field presentation for every retained place, with the product
completion and product integral lattice constructed from Mathlib's local
factors. -/
structure NumberFieldPlaceFamilyPresentation
    (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    [IsDedekindDomain R] [IsFractionRing R K]
    [Module.Finite ℤ R] [Module.Free ℤ R]
    (C : FinitePlaceProfile ι K) where
  place : ι → HeightOneSpectrum R
  integral_iff_adic :
    ∀ x : K, C.IntegralAtAll x ↔ ∀ P,
      NumberField.FinitePlace.embedding (place P) x ∈
        ((place P).adicCompletionIntegers K : Set ((place P).adicCompletion K))
  beta_norm_bound : ℝ
  beta_norm_bound_nonneg : 0 ≤ beta_norm_bound
  beta_norm_bound_lt_one : beta_norm_bound < 1
  beta_coordinate_norm_le : ∀ P,
    ‖NumberField.FinitePlace.embedding (place P) C.beta‖ ≤ beta_norm_bound

/-- Construct the family presentation from pointwise strict local contraction.
Finiteness of the retained place set supplies the single uniform bound by a
finite supremum; it is not an independent analytic assumption. -/
noncomputable def NumberFieldPlaceFamilyPresentation.ofLocalStrictBounds
    {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsDedekindDomain R] [IsFractionRing R K]
    [Module.Finite ℤ R] [Module.Free ℤ R]
    {C : FinitePlaceProfile ι K} [Nonempty ι]
    (place : ι → HeightOneSpectrum R)
    (hintegral : ∀ x : K, C.IntegralAtAll x ↔ ∀ P,
      NumberField.FinitePlace.embedding (place P) x ∈
        ((place P).adicCompletionIntegers K : Set ((place P).adicCompletion K)))
    (hbeta : ∀ P, ‖NumberField.FinitePlace.embedding (place P) C.beta‖ < 1) :
    NumberFieldPlaceFamilyPresentation R K C where
  place := place
  integral_iff_adic := hintegral
  beta_norm_bound := Finset.univ.sup' Finset.univ_nonempty
    (fun P => ‖NumberField.FinitePlace.embedding (place P) C.beta‖)
  beta_norm_bound_nonneg := by
    obtain ⟨P⟩ := ‹Nonempty ι›
    exact le_trans (norm_nonneg (NumberField.FinitePlace.embedding (place P) C.beta))
      (Finset.le_sup' (fun Q =>
        ‖NumberField.FinitePlace.embedding (place Q) C.beta‖) (Finset.mem_univ P))
  beta_norm_bound_lt_one := by
    rw [Finset.sup'_lt_iff]
    intro P _
    exact hbeta P
  beta_coordinate_norm_le := by
    intro P
    exact Finset.le_sup' (fun Q =>
      ‖NumberField.FinitePlace.embedding (place Q) C.beta‖) (Finset.mem_univ P)

/-- Build the indexed product presentation from the actual adic completions
at the retained height-one places. -/
noncomputable def NumberFieldPlaceFamilyPresentation.toIndexedNormedRingCompletionPresentation
    {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsDedekindDomain R] [IsFractionRing R K]
    [Module.Finite ℤ R] [Module.Free ℤ R]
    {C : FinitePlaceProfile ι K}
    (P : NumberFieldPlaceFamilyPresentation R K C) :
    IndexedNormedRingCompletionPresentation C
      (fun Q => (P.place Q).adicCompletion K) where
  embed := RingHom.pi (fun Q => NumberField.FinitePlace.embedding (P.place Q))
  integralLattice := AddSubgroup.pi Set.univ
    (fun Q => ((P.place Q).adicCompletionIntegers K).toAddSubgroup)
  integralLattice_closed := by
    have hclosed : IsClosed (⋂ Q, (fun z : ∀ Q, (P.place Q).adicCompletion K => z Q) ⁻¹'
        ((P.place Q).adicCompletionIntegers K : Set ((P.place Q).adicCompletion K))) :=
      isClosed_iInter (fun Q =>
        (Valued.isClosed_valuationSubring _).preimage (continuous_apply Q))
    convert hclosed using 1
    ext z
    simp [AddSubgroup.coe_pi]
  integral_iff_mem_lattice := by
    intro x
    rw [P.integral_iff_adic]
    rw [AddSubgroup.mem_pi]
    simp
  beta_norm_bound := P.beta_norm_bound
  beta_norm_bound_nonneg := P.beta_norm_bound_nonneg
  beta_norm_bound_lt_one := P.beta_norm_bound_lt_one
  beta_coordinate_norm_le := by
    intro Q
    simpa using P.beta_coordinate_norm_le Q

namespace FinitePlaceCompletionData

variable {C : FinitePlaceProfile ι K}
  (P : FinitePlaceCompletionData C F)

/-- The valuation certificate's constructive common collar becomes literal
membership in the completed finite integral lattice. -/
theorem shifted_into_integralLattice (x : K) :
    P.embed (x * C.beta ^ C.commonCollarBound x) ∈ P.integralLattice := by
  rw [← P.integral_iff_mem_lattice]
  intro Q
  exact C.integral_after_commonCollarBound x Q

/-- One beta multiplication commutes with passage to the finite completion. -/
theorem embed_mul_beta (x : K) :
    P.embed (x * C.beta) = P.betaAction.action (P.embed x) :=
  P.beta_intertwines x

/-- Exact compatibility for every beta power, not just one valuation step. -/
theorem embed_mul_beta_pow (x : K) (n : ℕ) :
    P.embed (x * C.beta ^ n) =
      P.betaAction.iterate n (P.embed x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ← mul_assoc, P.beta_intertwines, ih]
      rfl

/-- The valuation-theoretic common collar is therefore an exact finite time
at which the contracting finite-place orbit enters the integral lattice. -/
theorem iterate_commonCollarBound_mem_integralLattice (x : K) :
    P.betaAction.iterate (C.commonCollarBound x) (P.embed x) ∈
      P.integralLattice := by
  rw [← P.embed_mul_beta_pow]
  exact P.shifted_into_integralLattice x

/-- The finite collar is forward-invariant: after the common entry time,
every further beta iterate remains in the completed integral lattice. -/
theorem iterate_mem_integralLattice_of_ge (x : K) {n : ℕ}
    (hn : C.commonCollarBound x ≤ n) :
    P.betaAction.iterate n (P.embed x) ∈ P.integralLattice := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← P.embed_mul_beta_pow]
  rw [pow_add]
  rw [← P.integral_iff_mem_lattice]
  intro Q
  simpa [FinitePlaceProfile.IntegralAt, mul_assoc] using
    (C.integralAt_shift_forward Q (x * C.beta ^ C.commonCollarBound x)
      (C.integral_after_commonCollarBound x Q) k)

theorem finite_tail_mem_integralLattice_of_collared_embed
    (x : K) {n : ℕ}
    (hn : C.commonCollarBound x ≤ n) :
    P.betaAction.iterate n (P.embed x) ∈ P.integralLattice := by
  exact P.iterate_mem_integralLattice_of_ge x hn

end FinitePlaceCompletionData

/-! ## Coupling the CSY and finite evaluators -/

/-- Source-level non-unit data.  Both evaluators use the same zero-expansion
subgroup.  The finite evaluator lands in the completed local factors, while
the Archimedean evaluator is exactly the CSY stable-conjugate series.

No adelic quotient map or epimorphism is retained as input. -/
structure AdelicExtensionData
    (C : FinitePlaceProfile ι K) (G A F : Type*)
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F] where
  arch : StableLatticeQuotientData G A
  finiteCompletion : FinitePlaceCompletionData C F
  finiteEval : G →ₜ+ F
  finite_zero_maps_to_lattice :
    arch.zeroSubgroup ≤
      finiteCompletion.integralLattice.comap finiteEval.toAddMonoidHom

namespace AdelicExtensionData

variable {C : FinitePlaceProfile ι K}
  (D : AdelicExtensionData C G A F)

/-- The full representation lattice is the product of the stable
Archimedean lattice and all retained finite integral lattices. -/
def adelicLattice : AddSubgroup (A × F) :=
  D.arch.lattice.prod D.finiteCompletion.integralLattice

/-- The stable evaluator into the full adelic representation space. -/
def adelicEval : G →ₜ+ (A × F) :=
  D.arch.stableEval.prod D.finiteEval

theorem zero_maps_to_adelicLattice :
    D.arch.zeroSubgroup ≤
      D.adelicLattice.comap D.adelicEval.toAddMonoidHom := by
  intro g hg
  exact ⟨D.arch.zero_maps_to_lattice hg,
    D.finite_zero_maps_to_lattice hg⟩

theorem adelicLattice_closed :
    IsClosed (D.adelicLattice : Set (A × F)) := by
  exact D.arch.lattice_closed.prod
    D.finiteCompletion.integralLattice_closed

/-- The constructed stable-lattice datum for the full non-unit adelic
space.  This is the direct product extension of the CSY datum. -/
def productData : StableLatticeQuotientData G (A × F) where
  zeroSubgroup := D.arch.zeroSubgroup
  lattice := D.adelicLattice
  stableEval := D.adelicEval
  zero_maps_to_lattice := D.zero_maps_to_adelicLattice
  lattice_closed := D.adelicLattice_closed

/-- The adelic quotient map, constructed by descent from the paired stable
evaluator. -/
def quotientMap : G ⧸ D.arch.zeroSubgroup →+
    (A × F) ⧸ D.adelicLattice :=
  D.productData.quotientMap

/-- General non-unit adelic epimorphism.  Compactness of the source and a
dense realized orbit force the constructed map to be onto. -/
theorem quotientMap_surjective
    [CompactSpace (G ⧸ D.arch.zeroSubgroup)]
    (hdense : DenseRange D.quotientMap) :
    Function.Surjective D.quotientMap := by
  letI : CompactSpace (G ⧸ D.productData.zeroSubgroup) := by
    change CompactSpace (G ⧸ D.arch.zeroSubgroup)
    infer_instance
  exact D.productData.quotientMap_surjective hdense

/-! ## The CSY torus is the Archimedean projection -/

/-- Projection of the adelic quotient to the CSY stable-lattice quotient. -/
def archQuotientProjection :
    ((A × F) ⧸ D.adelicLattice) →+ (A ⧸ D.arch.lattice) :=
  QuotientAddGroup.lift D.adelicLattice
    ((QuotientAddGroup.mk' D.arch.lattice).comp
      (AddMonoidHom.fst A F)) (by
        intro z hz
        change QuotientAddGroup.mk' D.arch.lattice z.1 = 0
        simpa only [QuotientAddGroup.mk'_apply] using
          (QuotientAddGroup.eq_zero_iff z.1).2 hz.1)

@[simp] theorem archQuotientProjection_mk (a : A) (f : F) :
    D.archQuotientProjection ((a, f) :
      (A × F) ⧸ D.adelicLattice) =
      (a : A ⧸ D.arch.lattice) := rfl

/-- Exact commuting square: forgetting finite coordinates after the adelic
realization recovers the CSY torus realization on every source class. -/
theorem arch_projection_quotientMap (g : G ⧸ D.arch.zeroSubgroup) :
    D.archQuotientProjection (D.quotientMap g) =
      D.arch.quotientMap g := by
  refine QuotientAddGroup.induction_on g ?_
  intro x
  rfl

/-! ## Mixed affine realization -/

/-- Product of the Archimedean and finite contractions.  This supplies the
actual mixed stable action used by a non-unit Rauzy address series. -/
def adelicStableAction (archAction : StableAction A) :
  StableAction (A × F) :=
  archAction.prod D.finiteCompletion.betaAction

/-! ## Common source-action transport -/

/-- A single source action intertwining with both representation coordinates.
This is the algebraic condition that prevents the Archimedean and finite
histories from evolving as unrelated powers. -/
structure AdelicActionIntertwiningData
    (archAction : StableAction A) where
  sourceAction : G →+ G
  arch_intertwines : ∀ g,
    D.arch.stableEval (sourceAction g) =
      archAction.action (D.arch.stableEval g)
  finite_intertwines : ∀ g,
    D.finiteEval (sourceAction g) =
      D.finiteCompletion.betaAction.action (D.finiteEval g)

/-! The exact power-basis source action is a special case of the common
source-action interface.  Keeping this adapter explicit is important: the
machine evolves one rational coordinate state by the displayed companion
operator, while the adelic factors merely observe that same action. -/

open Foundations.FiniteAdelicCarrier.Executable

def rationalBetaSourceActionHom (R : ExactPowerBasisRing) :
    QCoordinateState R.rank →+ QCoordinateState R.rank where
  toFun := rationalBetaMul R
  map_zero' := rationalBetaMul_zero R
  map_add' := rationalBetaMul_add R

def AdelicActionIntertwiningData.ofRationalBeta
    {K ι A F : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {R : ExactPowerBasisRing}
    {D : AdelicExtensionData C (QCoordinateState R.rank) A F}
    (archAction : StableAction A)
    (harch : ∀ q,
      D.arch.stableEval (rationalBetaMul R q) =
        archAction.action (D.arch.stableEval q))
    (hfinite : ∀ q,
      D.finiteEval (rationalBetaMul R q) =
        D.finiteCompletion.betaAction.action (D.finiteEval q)) :
    AdelicActionIntertwiningData D archAction where
  sourceAction := rationalBetaSourceActionHom R
  arch_intertwines := harch
  finite_intertwines := hfinite

def betaSourceActionHom
    {K ι : Type*} [CommRing K] [Fintype ι]
    (C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K) : K →+ K where
  toFun := fun q => q * C.beta
  map_zero' := by simp
  map_add' := by intro x y; simp [add_mul]

def AdelicActionIntertwiningData.ofBeta
    {K ι A F : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData C K A F}
    (archAction : StableAction A)
    (harch : ∀ q,
      D.arch.stableEval (q * C.beta) =
        archAction.action (D.arch.stableEval q))
    (hfinite : ∀ q,
      D.finiteEval (q * C.beta) =
        D.finiteCompletion.betaAction.action (D.finiteEval q)) :
    AdelicActionIntertwiningData D archAction where
  sourceAction := betaSourceActionHom C
  arch_intertwines := harch
  finite_intertwines := hfinite

theorem adelicStableAction_adelicEval_beta
    {K ι A F : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData C K A F}
    (archAction : StableAction A)
    (harch : ∀ q,
      D.arch.stableEval (q * C.beta) =
        archAction.action (D.arch.stableEval q))
    (hfinite : ∀ q,
      D.finiteEval (q * C.beta) =
        D.finiteCompletion.betaAction.action (D.finiteEval q))
    (q : K) :
    (D.adelicStableAction archAction).action (D.adelicEval q) =
      D.adelicEval (q * C.beta) := by
  change (archAction.action (D.arch.stableEval q),
      D.finiteCompletion.betaAction.action (D.finiteEval q)) =
    (D.arch.stableEval (q * C.beta), D.finiteEval (q * C.beta))
  rw [harch q, hfinite q]

theorem adelicStableAction_iterate_adelicEval_beta_pow
    {K ι A F : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData C K A F}
    (archAction : StableAction A)
    (harch : ∀ q,
      D.arch.stableEval (q * C.beta) =
        archAction.action (D.arch.stableEval q))
    (hfinite : ∀ q,
      D.finiteEval (q * C.beta) =
        D.finiteCompletion.betaAction.action (D.finiteEval q))
    (q : K) (n : ℕ) :
    (D.adelicStableAction archAction).iterate n (D.adelicEval q) =
      D.adelicEval (q * C.beta ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [StableAction.iterate_succ, ih]
      rw [adelicStableAction_adelicEval_beta archAction harch hfinite]
      simp [pow_succ, mul_assoc]

theorem adelicEval_decomp_of_ring_beta_pow
    {K ι A F : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData C K A F}
    (archAction : StableAction A)
    (harch : ∀ q,
      D.arch.stableEval (q * C.beta) =
        archAction.action (D.arch.stableEval q))
    (hfinite : ∀ q,
      D.finiteEval (q * C.beta) =
        D.finiteCompletion.betaAction.action (D.finiteEval q))
    (q pfx tail : K) (n : ℕ)
    (h : q = pfx + tail * C.beta ^ n) :
    D.adelicEval q = D.adelicEval pfx +
      (D.adelicStableAction archAction).iterate n
        (D.adelicEval tail) := by
  rw [adelicStableAction_iterate_adelicEval_beta_pow
    archAction harch hfinite tail n]
  rw [← map_add]
  exact congrArg D.adelicEval.toAddMonoidHom h

def sourceIterate (φ : G →+ G) : ℕ → G → G
  | 0, g => g
  | n + 1, g => φ (sourceIterate φ n g)

@[simp] theorem sourceIterate_zero (φ : G →+ G) (g : G) :
    sourceIterate φ 0 g = g := rfl

@[simp] theorem sourceIterate_succ (φ : G →+ G) (n : ℕ) (g : G) :
    sourceIterate φ (n + 1) g = φ (sourceIterate φ n g) := rfl

theorem rationalBetaSourceIterate_eq
    (R : ExactPowerBasisRing) (n : ℕ) (q : QCoordinateState R.rank) :
    sourceIterate (rationalBetaSourceActionHom R) n q =
      rationalBetaPowMul R n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sourceIterate_succ, rationalBetaPowMul_succ, ih]
      rfl

theorem adelicEval_sourceAction
    (archAction : StableAction A)
    (I : AdelicActionIntertwiningData D archAction) (g : G) :
    D.adelicEval (I.sourceAction g) =
      (D.adelicStableAction archAction).action (D.adelicEval g) := by
  change (D.arch.stableEval (I.sourceAction g),
      D.finiteEval (I.sourceAction g)) =
    (archAction.action (D.arch.stableEval g),
      D.finiteCompletion.betaAction.action (D.finiteEval g))
  rw [I.arch_intertwines g, I.finite_intertwines g]

/-- Iterated source dynamics transport exactly to iterated adelic stable
dynamics. -/
theorem adelicEval_sourceIterate
    (archAction : StableAction A)
    (I : AdelicActionIntertwiningData D archAction) (n : ℕ) (g : G) :
    D.adelicEval (sourceIterate I.sourceAction n g) =
      (D.adelicStableAction archAction).iterate n (D.adelicEval g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sourceIterate_succ, D.adelicEval_sourceAction archAction I]
      rw [ih]
      rfl

/-! The exact-Q specialization used by the universal non-unit constructor.
This is the rewrite that turns a finite prefix tail, expressed in the
completed representation, back into the same rational companion recurrence
that generated its source state. -/

theorem adelicEval_rationalBetaPow
    {K ι A F : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (R : ExactPowerBasisRing)
    {D : AdelicExtensionData C (QCoordinateState R.rank) A F}
    (archAction : StableAction A)
    (harch : ∀ q,
      D.arch.stableEval (rationalBetaMul R q) =
        archAction.action (D.arch.stableEval q))
    (hfinite : ∀ q,
      D.finiteEval (rationalBetaMul R q) =
        D.finiteCompletion.betaAction.action (D.finiteEval q))
    (n : ℕ) (q : QCoordinateState R.rank) :
    D.adelicEval (rationalBetaPowMul R n q) =
      (D.adelicStableAction archAction).iterate n (D.adelicEval q) := by
  let I : AdelicActionIntertwiningData D archAction :=
    AdelicActionIntertwiningData.ofRationalBeta archAction harch hfinite
  rw [← rationalBetaSourceIterate_eq R n q]
  exact adelicEval_sourceIterate D archAction I n q

/-! ## Adelic Rauzy covering -/

/-- The canonical quotient of the full representation space by its adelic
lattice, packaged for the graph-directed tile theorem. -/
def representationQuotient :
    RepresentationQuotient (A × F)
      ((A × F) ⧸ D.adelicLattice) where
  lattice := D.adelicLattice
  projection :=
    { toAddMonoidHom := QuotientAddGroup.mk' D.adelicLattice
      continuous_toFun := QuotientAddGroup.continuous_mk }
  kernel_eq_lattice := by
    ext z
    simp [AddMonoidHom.mem_ker, QuotientAddGroup.eq_zero_iff]

@[simp] theorem quotientMap_mk (g : G) :
    D.quotientMap (g : G ⧸ D.arch.zeroSubgroup) =
      D.representationQuotient.projection (D.adelicEval g) := rfl

/-! ### Density transfer from the ambient adelic evaluator

The actual number-theoretic input may naturally be stated before taking
quotients: every nonempty open adelic neighborhood contains an evaluated
source point.  The next theorem transports that witness through the two
quotient maps.  It is stronger and more useful than storing density of the
quotient map as a premise, while leaving the genuine approximation statement
visible at the evaluator level. -/

theorem openSetHit_quotientMap_of_openSetHit_adelicEval
    (hhit : OpenSetHit D.adelicEval) :
    OpenSetHit D.quotientMap := by
  intro U hU hUn
  have hpreopen : IsOpen
      (D.representationQuotient.projection ⁻¹' U) :=
    hU.preimage D.representationQuotient.projection.continuous_toFun
  have hprene : (D.representationQuotient.projection ⁻¹' U).Nonempty := by
    rcases hUn with ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective D.adelicLattice z
    exact ⟨w, hz⟩
  obtain ⟨g, hg⟩ := hhit (D.representationQuotient.projection ⁻¹' U)
    hpreopen hprene
  refine ⟨(g : G ⧸ D.arch.zeroSubgroup), ?_⟩
  rw [D.quotientMap_mk]
  exact hg

/-! ### Source-factorized approximation

The ambient approximation theorem and the concrete prefix parametrization
are logically separate.  Keeping them as fields makes the eventual number
field instantiation auditable: no density claim is hidden in the quotient or
in the geometric evaluator definition. -/

structure SourceAdelicApproximation (L : Type*) [TopologicalSpace L] where
  source : G → L
  source_dense : DenseRange source
  evaluator : L → (A × F)
  evaluator_continuous : Continuous evaluator
  evaluator_dense : DenseRange evaluator
  factorization : ∀ g, evaluator (source g) = D.adelicEval g

theorem openSetHit_adelicEval_of_source_approximation
    {L : Type*} [TopologicalSpace L]
    (P : D.SourceAdelicApproximation L) :
    OpenSetHit D.adelicEval := by
  intro U hU hUnempty
  have hcomp := openSetHit_comp_of_denseRange P.source P.evaluator
    P.source_dense (openSetHit_of_denseRange P.evaluator P.evaluator_dense)
      P.evaluator_continuous
  obtain ⟨g, hg⟩ := hcomp U hU hUnempty
  refine ⟨g, ?_⟩
  rw [← P.factorization]
  exact hg

/-! The approximation theorem now reaches the source quotient itself.  This
is the load-bearing density transfer: it uses the explicit source
factorization and the quotient's continuous surjection, rather than asking
the geometric realization input to accept quotient density as an opaque
premise. -/

theorem denseRange_quotientMap_of_source_approximation
    {L : Type*} [TopologicalSpace L]
    (P : D.SourceAdelicApproximation L) :
    DenseRange D.quotientMap := by
  apply denseRange_of_openSetHit D.quotientMap
  exact D.openSetHit_quotientMap_of_openSetHit_adelicEval
    (D.openSetHit_adelicEval_of_source_approximation P)

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
  [TopologicalSpace Vertex] [DiscreteTopology Vertex]
  [TopologicalSpace Edge] [DiscreteTopology Edge]

/-- A mixed prefix--suffix edge system.  The combinatorial source and target
maps are shared by the Archimedean and finite-place translations; only the
translation coordinates differ.  This is the direct skew-product shape of a
non-unit Rauzy system. -/
structure AdelicEdgeSystem where
  source : Edge → Vertex
  target : Edge → Vertex
  archTranslation : Edge → A
  finiteTranslation : Edge → F

/-- Compatibility of the shared prefix cocycle with both representation
coordinates.  An edge carries one source-group label; its Archimedean and
finite translations must be the two projections of the corresponding paired
evaluator.  This is the precise bridge required to construct, rather than
postulate, coupled adelic address translations. -/
structure AdelicEdgeEvaluatorCompatibility
    (D : AdelicExtensionData C G A F)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) where
  sourceLabel : Edge → G
  arch_translation_eq : ∀ e,
    H.archTranslation e = D.arch.stableEval (sourceLabel e)
  finite_translation_eq : ∀ e,
    H.finiteTranslation e = D.finiteEval (sourceLabel e)

def AdelicEdgeSystem.toEdgeSystem
    (H : AdelicEdgeSystem (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)) :
    EdgeSystem (A × F) Vertex Edge where
  source := H.source
  target := H.target
  translation e := (H.archTranslation e, H.finiteTranslation e)

/-! A universal expansion carrier packages the remaining history data.  It
stores the residual-lattice statement from which the quotient identity is
derived.  In the non-unit case this is exactly the finite-place collar
calculation: the discarded tail must land in the adelic integral lattice. -/

def AddressFamily
    {A F Vertex Edge : Type*} [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) : Type _ :=
  Σ v : Vertex, Address H.toEdgeSystem v

noncomputable def addressFamilyTotalTile
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) (a : AddressFamily H) :
    totalTile (D.adelicStableAction archAction) H.toEdgeSystem := by
  refine ⟨realize (D.adelicStableAction archAction)
    H.toEdgeSystem a.2.edge, ?_⟩
  unfold totalTile
  exact Set.mem_iUnion.2 ⟨a.1, ⟨a.2, rfl⟩⟩

structure UniversalExpansionHistoryBridge
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) (X : Type*) where
  expansion : G → X
  history : X → AddressFamily H
  history_residual_mem_lattice : ∀ g,
    realize (D.adelicStableAction archAction) H.toEdgeSystem
        (history (expansion g)).2.edge - D.adelicEval g ∈
      D.adelicLattice

theorem UniversalExpansionHistoryBridge.history_projection
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F} {archAction : StableAction A}
    {H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)} {X : Type*}
    (B : UniversalExpansionHistoryBridge D archAction H X) (g : G) :
    D.representationQuotient.projection
        (addressFamilyTotalTile D archAction H
          (B.history (B.expansion g))).1 =
      D.quotientMap (g : G ⧸ D.arch.zeroSubgroup) := by
  change (↑(realize (D.adelicStableAction archAction) H.toEdgeSystem
      (B.history (B.expansion g)).2.edge) :
        (A × F) ⧸ D.adelicLattice) =
    (↑(D.adelicEval g) : (A × F) ⧸ D.adelicLattice)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact B.history_residual_mem_lattice g

structure UniversalExpansionHistoryRelation
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) (X : Type*) where
  history : ∀ g, ∃ x : X, ∃ a : AddressFamily H,
    realize (D.adelicStableAction archAction) H.toEdgeSystem a.2.edge -
        D.adelicEval g ∈ D.adelicLattice

theorem denseRange_realized_adelic_quotient_of_expansion_history_relation
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) {L : Type*} [TopologicalSpace L]
    (P : D.SourceAdelicApproximation L) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) {X : Type*}
    (B : UniversalExpansionHistoryRelation D archAction H X) :
    DenseRange (fun y : totalTile
      (D.adelicStableAction archAction) H.toEdgeSystem =>
      D.representationQuotient.projection y.1) := by
  have hquotient : DenseRange D.quotientMap :=
    D.denseRange_quotientMap_of_source_approximation P
  apply Dense.mono (s₁ := Set.range D.quotientMap)
    (s₂ := Set.range (fun y : totalTile
      (D.adelicStableAction archAction) H.toEdgeSystem =>
      D.representationQuotient.projection y.1)) ?_ hquotient
  rintro z ⟨x, rfl⟩
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective D.arch.zeroSubgroup x
  obtain ⟨w, a, hres⟩ := B.history g
  have hproj : D.representationQuotient.projection
      (addressFamilyTotalTile D archAction H a).1 =
      D.quotientMap (g : G ⧸ D.arch.zeroSubgroup) := by
    change (↑(realize (D.adelicStableAction archAction) H.toEdgeSystem a.2.edge) :
      (A × F) ⧸ D.adelicLattice) = ↑(D.adelicEval g)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    exact hres
  exact ⟨addressFamilyTotalTile D archAction H a, hproj⟩

theorem translationCover_of_expansion_history_relation
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) {L : Type*} [TopologicalSpace L]
    (P : D.SourceAdelicApproximation L) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) {X : Type*}
    (B : UniversalExpansionHistoryRelation D archAction H X) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  letI : IsClosed (D.adelicLattice : Set (A × F)) := D.adelicLattice_closed
  apply translationCover_of_dense_realized_quotient
    (D.adelicStableAction archAction) H.toEdgeSystem D.representationQuotient
  exact D.denseRange_realized_adelic_quotient_of_expansion_history_relation
    P archAction H B

theorem denseRange_realized_adelic_quotient_of_expansion_history
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) {L : Type*} [TopologicalSpace L]
    (P : D.SourceAdelicApproximation L) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) {X : Type*}
    (B : UniversalExpansionHistoryBridge D archAction H X) :
    DenseRange (fun y : totalTile
      (D.adelicStableAction archAction) H.toEdgeSystem =>
      D.representationQuotient.projection y.1) := by
  have hquotient : DenseRange D.quotientMap :=
    D.denseRange_quotientMap_of_source_approximation P
  apply Dense.mono (s₁ := Set.range D.quotientMap)
    (s₂ := Set.range (fun y : totalTile
      (D.adelicStableAction archAction) H.toEdgeSystem =>
      D.representationQuotient.projection y.1)) ?_ hquotient
  rintro z ⟨x, rfl⟩
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective D.arch.zeroSubgroup x
  exact ⟨addressFamilyTotalTile D archAction H
    (B.history (B.expansion g)), B.history_projection g⟩

theorem translationCover_of_expansion_history_bridge
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) {L : Type*} [TopologicalSpace L]
    (P : D.SourceAdelicApproximation L) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) {X : Type*}
    (B : UniversalExpansionHistoryBridge D archAction H X) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  letI : IsClosed (D.adelicLattice : Set (A × F)) :=
    D.adelicLattice_closed
  apply translationCover_of_dense_realized_quotient
    (D.adelicStableAction archAction) H.toEdgeSystem
    D.representationQuotient
  exact D.denseRange_realized_adelic_quotient_of_expansion_history
    P archAction H B

namespace AdelicEdgeEvaluatorCompatibility

variable {C : FinitePlaceProfile ι K}
  {D : AdelicExtensionData C G A F}
  {H : AdelicEdgeSystem (A := A) (F := F)
    (Vertex := Vertex) (Edge := Edge)}
  (B : AdelicEdgeEvaluatorCompatibility D H)

/-- Every compatible edge translation is the paired adelic evaluation of its
source label. -/
theorem translation_eq_adelicEval (e : Edge) :
    (H.archTranslation e, H.finiteTranslation e) =
      D.adelicEval (B.sourceLabel e) := by
  change (H.archTranslation e, H.finiteTranslation e) =
    (D.arch.stableEval (B.sourceLabel e),
      D.finiteEval (B.sourceLabel e))
  rw [B.arch_translation_eq e, B.finite_translation_eq e]

end AdelicEdgeEvaluatorCompatibility

@[simp] theorem AdelicEdgeSystem.toEdgeSystem_source
    (H : AdelicEdgeSystem (A := A) (F := F) (Vertex := Vertex) (Edge := Edge))
    (e : Edge) : H.toEdgeSystem.source e = H.source e := rfl

@[simp] theorem AdelicEdgeSystem.toEdgeSystem_target
    (H : AdelicEdgeSystem (A := A) (F := F) (Vertex := Vertex) (Edge := Edge))
    (e : Edge) : H.toEdgeSystem.target e = H.target e := rfl

@[simp] theorem AdelicEdgeSystem.toEdgeSystem_translation
    (H : AdelicEdgeSystem (A := A) (F := F) (Vertex := Vertex) (Edge := Edge))
    (e : Edge) : H.toEdgeSystem.translation e =
      (H.archTranslation e, H.finiteTranslation e) := rfl

/-! ### Source histories, not quotient representatives

The remaining geometric step should be stated on the source group, where a
prefix--suffix construction can actually provide data.  A history for every
`g : G` is stronger and more constructive than an existential representative
for every quotient class.  Once its projection agrees with the source
evaluator, density transfers directly to the realized tile. -/

theorem denseRange_realized_adelic_quotient_of_source_history
    {L : Type*} [TopologicalSpace L]
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (P : D.SourceAdelicApproximation L)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (history : G → totalTile
      (D.adelicStableAction archAction) H.toEdgeSystem)
    (history_projection : ∀ g,
      D.representationQuotient.projection (history g).1 =
        D.quotientMap (g : G ⧸ D.arch.zeroSubgroup)) :
    DenseRange (fun y : totalTile
      (D.adelicStableAction archAction) H.toEdgeSystem =>
      D.representationQuotient.projection y.1) := by
  have hquotient : DenseRange D.quotientMap :=
    D.denseRange_quotientMap_of_source_approximation P
  apply Dense.mono (s₁ := Set.range D.quotientMap)
    (s₂ := Set.range (fun y : totalTile
      (D.adelicStableAction archAction) H.toEdgeSystem =>
      D.representationQuotient.projection y.1)) ?_ hquotient
  rintro z ⟨x, rfl⟩
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective D.arch.zeroSubgroup x
  exact ⟨history g, history_projection g⟩

namespace AdelicEdgeEvaluatorCompatibility

variable {C : FinitePlaceProfile ι K}
  {D : AdelicExtensionData C G A F}
  {H : AdelicEdgeSystem (A := A) (F := F)
    (Vertex := Vertex) (Edge := Edge)}
  (B : AdelicEdgeEvaluatorCompatibility D H)

/-- The compatibility is preserved at every address level: an affine term in
the mixed edge system is exactly an iterate of the paired adelic evaluator on
the corresponding source label. -/
theorem addressTerm_eq_iterate_adelicEval_label
    (archAction : StableAction A) (edge : ℕ → Edge) (n : ℕ) :
    addressTerm (D.adelicStableAction archAction) H.toEdgeSystem edge n =
      (D.adelicStableAction archAction).iterate n
        (D.adelicEval (B.sourceLabel (edge n))) := by
  unfold addressTerm
  rw [show H.toEdgeSystem.translation (edge n) =
      (H.archTranslation (edge n), H.finiteTranslation (edge n)) by rfl]
  rw [B.translation_eq_adelicEval (edge n)]

theorem product_iterate_fst
    (archAction : StableAction A) (finiteAction : StableAction F)
    (n : ℕ) (x : A × F) :
    ((StableAction.prod archAction finiteAction).iterate n x).1 =
      archAction.iterate n x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change archAction.action
        ((StableAction.prod archAction finiteAction).iterate n x).1 =
        archAction.action (archAction.iterate n x.1)
      rw [ih]

theorem product_iterate_snd
    (archAction : StableAction A) (finiteAction : StableAction F)
    (n : ℕ) (x : A × F) :
    ((StableAction.prod archAction finiteAction).iterate n x).2 =
      finiteAction.iterate n x.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change finiteAction.action
        ((StableAction.prod archAction finiteAction).iterate n x).2 =
        finiteAction.action (finiteAction.iterate n x.2)
      rw [ih]

theorem realize_fst_eq_arch_label_tsum
    (archAction : StableAction A) (edge : ℕ → Edge) :
    (realize (D.adelicStableAction archAction) H.toEdgeSystem edge).1 =
      ∑' n, archAction.iterate n
        (D.arch.stableEval (B.sourceLabel (edge n))) := by
  unfold realize
  change (ContinuousAddMonoidHom.fst A F)
      (∑' n, addressTerm (D.adelicStableAction archAction)
        H.toEdgeSystem edge n) = _
  rw [(summable_addressTerm (D.adelicStableAction archAction)
    H.toEdgeSystem edge).map_tsum (ContinuousAddMonoidHom.fst A F)
      (ContinuousAddMonoidHom.fst A F).continuous_toFun]
  apply tsum_congr
  intro n
  rw [B.addressTerm_eq_iterate_adelicEval_label archAction edge n]
  exact product_iterate_fst archAction D.finiteCompletion.betaAction n
    (D.adelicEval (B.sourceLabel (edge n)))

theorem realize_snd_eq_finite_label_tsum
    (archAction : StableAction A) (edge : ℕ → Edge) :
    (realize (D.adelicStableAction archAction) H.toEdgeSystem edge).2 =
      ∑' n, D.finiteCompletion.betaAction.iterate n
        (D.finiteEval (B.sourceLabel (edge n))) := by
  unfold realize
  change (ContinuousAddMonoidHom.snd A F)
      (∑' n, addressTerm (D.adelicStableAction archAction)
        H.toEdgeSystem edge n) = _
  rw [(summable_addressTerm (D.adelicStableAction archAction)
    H.toEdgeSystem edge).map_tsum (ContinuousAddMonoidHom.snd A F)
      (ContinuousAddMonoidHom.snd A F).continuous_toFun]
  apply tsum_congr
  intro n
  rw [B.addressTerm_eq_iterate_adelicEval_label archAction edge n]
  exact product_iterate_snd archAction D.finiteCompletion.betaAction n
    (D.adelicEval (B.sourceLabel (edge n)))

/-! A genuine tail theorem, rather than a stored tail flag.  The finite
coordinate of a realized address is a convergent sum in the closed integral
lattice whenever every translated digit is integral.  This is the analytic
closure step needed after the arithmetic normalizer supplies the termwise
collar witnesses. -/

theorem realize_snd_mem_integralLattice_of_termwise
    (archAction : StableAction A) (edge : ℕ → Edge)
    (hterm : ∀ n,
      D.finiteCompletion.betaAction.iterate n
        (D.finiteEval (B.sourceLabel (edge n))) ∈
        D.finiteCompletion.integralLattice) :
    (realize (D.adelicStableAction archAction) H.toEdgeSystem edge).2 ∈
      D.finiteCompletion.integralLattice := by
  rw [B.realize_snd_eq_finite_label_tsum archAction edge]
  exact tsum_mem D.finiteCompletion.integralLattice_closed hterm

/-! ### Residual decomposition at a finite cut

The source-to-quotient identity is reduced here to the two facts that a
finite prefix has the right source value up to an integral error and that the
contracted tail is integral.  The latter is the precise slot occupied by the
finite-place collar theorem in a non-unit instantiation. -/

theorem residual_mem_lattice_of_finite_cut
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (edge : ℕ → Edge) (g : G) (n : ℕ)
    (hprefix :
        (∑ k ∈ Finset.range n,
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation (edge k))) - D.adelicEval g ∈
        D.adelicLattice)
    (htail :
      (D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n))) ∈ D.adelicLattice) :
    realize (D.adelicStableAction archAction) H.toEdgeSystem edge -
        D.adelicEval g ∈ D.adelicLattice := by
  rw [realize_eq_sum_range_add_iterate_tail
    (D.adelicStableAction archAction) H.toEdgeSystem edge n]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    D.adelicLattice.add_mem hprefix htail

theorem mem_adelicLattice_of_coordinate_mem
    {K ι G A F : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) {x : A × F}
    (harch : x.1 ∈ D.arch.lattice)
    (hfinite : x.2 ∈ D.finiteCompletion.integralLattice) :
    x ∈ D.adelicLattice := by
  exact ⟨harch, hfinite⟩

theorem arch_lattice_invariant_of_adelic_lattice_invariant
    {K ι A F : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (hstable : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    ∀ a, a ∈ D.arch.lattice → archAction.action a ∈ D.arch.lattice := by
  intro a ha
  have hpair : (a, 0) ∈ D.adelicLattice := by
    exact ⟨ha, D.finiteCompletion.integralLattice.zero_mem⟩
  have hact := hstable (a, 0) hpair
  change (archAction.action a,
      D.finiteCompletion.betaAction.action 0) ∈ D.adelicLattice at hact
  exact hact.1

theorem arch_tail_mem_of_zero_subgroup
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (edge : ℕ → Edge) (n : ℕ) (tail : K)
    (hzero : tail ∈ D.arch.zeroSubgroup)
    (hreal :
      ((D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n)))).1 =
        archAction.iterate n (D.arch.stableEval tail))
    (hstable : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    ((D.adelicStableAction archAction).iterate n
      (realize (D.adelicStableAction archAction) H.toEdgeSystem
        (fun j => edge (j + n)))).1 ∈ D.arch.lattice := by
  have harchinv := arch_lattice_invariant_of_adelic_lattice_invariant
    D archAction hstable
  have hbase : D.arch.stableEval tail ∈ D.arch.lattice :=
    D.arch.zero_maps_to_lattice hzero
  have hiter := StableAction.iterate_mem_of_invariant
    archAction D.arch.lattice harchinv hbase n
  rw [hreal]
  exact hiter

/-! The finite-place half of the shifted-tail obligation is now discharged
directly from the valuation collar.  The remaining history theorem only has to
identify the realized tail with this embedded algebraic tail. -/

theorem finite_tail_coordinate_mem_integralLattice_of_collared_embed
    {K ι A F : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F) (x : K) (n : ℕ)
    (hn : C.commonCollarBound x ≤ n) :
    D.finiteCompletion.betaAction.iterate n
        (D.finiteCompletion.embed x) ∈
      D.finiteCompletion.integralLattice := by
  exact D.finiteCompletion.finite_tail_mem_integralLattice_of_collared_embed
    x hn

theorem realized_tail_finite_mem_of_collared_embed
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (edge : ℕ → Edge) (x : K) (n : ℕ)
    (hn : C.commonCollarBound x ≤ n)
    (htail_eq :
      ((D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n)))).2 =
        D.finiteCompletion.betaAction.iterate n
          (D.finiteCompletion.embed x)) :
    ((D.adelicStableAction archAction).iterate n
      (realize (D.adelicStableAction archAction) H.toEdgeSystem
        (fun j => edge (j + n)))).2 ∈
      D.finiteCompletion.integralLattice := by
  rw [htail_eq]
  exact finite_tail_coordinate_mem_integralLattice_of_collared_embed D x n hn

/-! The realized-tail obligation in its additive-series form.  A concrete
normalizer now only has to prove a `HasSum` identity for the finite-coordinate
digit series; the conversion to the iterated shifted tail and the collar
membership are fully formalized here. -/

theorem realized_tail_finite_eq_of_hasSum
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (edge : ℕ → Edge) (n : ℕ) (x : F)
    (hseries : HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel (edge (j + n))))) x) :
    ((D.adelicStableAction archAction).iterate n
      (realize (D.adelicStableAction archAction) H.toEdgeSystem
        (fun j => edge (j + n)))).2 =
      D.finiteCompletion.betaAction.iterate n x := by
  change ((StableAction.prod archAction D.finiteCompletion.betaAction).iterate n
      (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem (fun j => edge (j + n)))).2 = _
  rw [product_iterate_snd archAction D.finiteCompletion.betaAction n
      (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem
        (fun j => edge (j + n)))]
  have hreal := B.realize_snd_eq_finite_label_tsum archAction
    (fun j => edge (j + n))
  have hreal' :
      (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem (fun j => edge (j + n))).2 =
        ∑' j, D.finiteCompletion.betaAction.iterate j
          (D.finiteEval (B.sourceLabel (edge (j + n)))) := by
    simpa [AdelicExtensionData.adelicStableAction] using hreal
  rw [hreal', hseries.tsum_eq]

theorem realized_tail_arch_eq_of_hasSum
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (edge : ℕ → Edge) (n : ℕ) (x : A)
    (hseries : HasSum
      (fun j => archAction.iterate j
        (D.arch.stableEval (B.sourceLabel (edge (j + n))))) x) :
    ((D.adelicStableAction archAction).iterate n
      (realize (D.adelicStableAction archAction) H.toEdgeSystem
        (fun j => edge (j + n)))).1 =
      archAction.iterate n x := by
  change ((StableAction.prod archAction D.finiteCompletion.betaAction).iterate n
      (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem (fun j => edge (j + n)))).1 = _
  rw [product_iterate_fst archAction D.finiteCompletion.betaAction n
      (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem (fun j => edge (j + n)))]
  have hreal := B.realize_fst_eq_arch_label_tsum archAction
    (fun j => edge (j + n))
  have hreal' :
      (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem (fun j => edge (j + n))).1 =
        ∑' j, archAction.iterate j
          (D.arch.stableEval (B.sourceLabel (edge (j + n)))) := by
    simpa [AdelicExtensionData.adelicStableAction] using hreal
  rw [hreal', hseries.tsum_eq]

theorem shifted_finite_label_series_hasSum_zero_of_eventually_zero
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (edge : ℕ → Edge) (n : ℕ)
    (hzero : ∀ j, H.finiteTranslation (edge (j + n)) = 0) :
    HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel (edge (j + n))))) 0 := by
  have hterms :
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel (edge (j + n))))) =
        (fun _ => 0) := by
    funext j
    have hlabel : D.finiteEval (B.sourceLabel (edge (j + n))) = 0 := by
      rw [← B.finite_translation_eq (edge (j + n))]
      exact hzero j
    rw [hlabel, StableAction.iterate_zero_vector]
  rw [hterms]
  exact hasSum_zero

theorem realized_tail_mem_adelicLattice_of_eventually_zero
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (edge : ℕ → Edge) (n : ℕ)
    (hzero : ∀ j,
      H.toEdgeSystem.translation (edge (j + n)) = 0) :
    (D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n))) ∈ D.adelicLattice := by
  have htail_zero :
      realize (D.adelicStableAction archAction) H.toEdgeSystem
        (fun j => edge (j + n)) = 0 := by
    rw [realize_eq_sum_range_of_eventually_zero_translation
      (D.adelicStableAction archAction) H.toEdgeSystem
      (fun j => edge (j + n)) 0]
    · simp
    · intro j _
      exact hzero j
  have htail_zero' :
      realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem (fun j => edge (j + n)) = 0 := by
    simpa [AdelicExtensionData.adelicStableAction] using htail_zero
  change (StableAction.prod archAction D.finiteCompletion.betaAction).iterate n
      (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem (fun j => edge (j + n))) ∈ D.adelicLattice
  rw [htail_zero']
  rw [StableAction.iterate_zero_vector]
  change (0 : A × F) ∈ D.adelicLattice
  exact D.adelicLattice.zero_mem

theorem realized_tail_finite_mem_of_hasSum_collared_embed
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (edge : ℕ → Edge) (n : ℕ) (x : F) (xK : K)
    (hx : x = D.finiteCompletion.embed xK)
    (hn : C.commonCollarBound xK ≤ n)
    (hseries : HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel (edge (j + n))))) x) :
    ((D.adelicStableAction archAction).iterate n
      (realize (D.adelicStableAction archAction) H.toEdgeSystem
        (fun j => edge (j + n)))).2 ∈
      D.finiteCompletion.integralLattice := by
  apply realized_tail_finite_mem_of_collared_embed D archAction H
    edge xK n hn
  rw [realized_tail_finite_eq_of_hasSum D archAction H B edge n x hseries, hx]

theorem realized_tail_mem_adelicLattice_of_hasSum_collared_embed
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (edge : ℕ → Edge) (n : ℕ) (x : F) (xK : K)
    (hx : x = D.finiteCompletion.embed xK)
    (hn : C.commonCollarBound xK ≤ n)
    (hseries : HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel (edge (j + n))))) x)
    (harch_tail :
      ((D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n)))).1 ∈ D.arch.lattice) :
    (D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n))) ∈ D.adelicLattice := by
  refine ⟨harch_tail, ?_⟩
  exact realized_tail_finite_mem_of_hasSum_collared_embed
    D archAction H B edge n x xK hx hn hseries

/-! General-source variants: the source group of `D` is independent of the
algebraic field in which the collar tail is represented. -/

theorem realized_tail_mem_adelicLattice_of_hasSum_collared_embed_general
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (edge : ℕ → Edge) (n : ℕ) (xK : K)
    (hn : C.commonCollarBound xK ≤ n)
    (hseries : HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel (edge (j + n)))))
      (D.finiteCompletion.embed xK))
    (harch_tail :
      ((D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n)))).1 ∈ D.arch.lattice) :
    (D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n))) ∈ D.adelicLattice := by
  have hfinite_eq :
      ((D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n)))).2 =
        D.finiteCompletion.betaAction.iterate n
          (D.finiteCompletion.embed xK) := by
    change ((StableAction.prod archAction D.finiteCompletion.betaAction).iterate n
      (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem (fun j => edge (j + n)))).2 = _
    rw [product_iterate_snd archAction D.finiteCompletion.betaAction n
      (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
        H.toEdgeSystem (fun j => edge (j + n)))]
    have hreal := B.realize_snd_eq_finite_label_tsum archAction
      (fun j => edge (j + n))
    have hreal' :
        (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
          H.toEdgeSystem (fun j => edge (j + n))).2 =
          ∑' j, D.finiteCompletion.betaAction.iterate j
            (D.finiteEval (B.sourceLabel (edge (j + n)))) := by
      simpa [AdelicExtensionData.adelicStableAction] using hreal
    rw [hreal', hseries.tsum_eq]
  refine ⟨harch_tail, ?_⟩
  rw [hfinite_eq]
  exact D.finiteCompletion.finite_tail_mem_integralLattice_of_collared_embed
    xK hn

theorem residual_mem_lattice_of_finite_cut_of_coordinates
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (edge : ℕ → Edge) (g : G) (n : ℕ)
    (hprefix :
      (∑ k ∈ Finset.range n,
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation (edge k))) - D.adelicEval g ∈
        D.adelicLattice)
    (harch_tail :
      ((D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n)))).1 ∈ D.arch.lattice)
    (hfinite_tail :
      ((D.adelicStableAction archAction).iterate n
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n)))).2 ∈
        D.finiteCompletion.integralLattice) :
    realize (D.adelicStableAction archAction) H.toEdgeSystem edge -
        D.adelicEval g ∈ D.adelicLattice := by
  apply residual_mem_lattice_of_finite_cut D archAction H edge g n hprefix
  exact mem_adelicLattice_of_coordinate_mem D harch_tail hfinite_tail

theorem residual_mem_lattice_of_source_tail_decomposition
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (edge : ℕ → Edge) (g tailSource : G) (n : ℕ)
    (hsource : D.adelicEval g =
      (∑ k ∈ Finset.range n,
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation (edge k))) +
        (D.adelicStableAction archAction).iterate n
          (D.adelicEval tailSource))
    (htail :
      realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n)) - D.adelicEval tailSource ∈
        D.adelicLattice)
    (hstable : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    realize (D.adelicStableAction archAction) H.toEdgeSystem edge -
        D.adelicEval g ∈ D.adelicLattice := by
  have htail' := StableAction.iterate_mem_of_invariant
    (D.adelicStableAction archAction) D.adelicLattice hstable
      (show realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => edge (j + n)) - D.adelicEval tailSource ∈
        D.adelicLattice from htail) n
  have hiter :
      (D.adelicStableAction archAction).iterate n
          (realize (D.adelicStableAction archAction) H.toEdgeSystem
            (fun j => edge (j + n)) - D.adelicEval tailSource) =
        (D.adelicStableAction archAction).iterate n
          (realize (D.adelicStableAction archAction) H.toEdgeSystem
            (fun j => edge (j + n))) -
          (D.adelicStableAction archAction).iterate n
            (D.adelicEval tailSource) := by
    have hneg :
        (D.adelicStableAction archAction).iterate n
            (-D.adelicEval tailSource) =
          -(D.adelicStableAction archAction).iterate n
            (D.adelicEval tailSource) := by
      apply eq_neg_of_add_eq_zero_right
      have hzero := StableAction.iterate_add
        (D.adelicStableAction archAction) n
        (D.adelicEval tailSource) (-D.adelicEval tailSource)
      have hiter0 :
          (D.adelicStableAction archAction).iterate n 0 = 0 :=
        StableAction.iterate_zero_vector
          (D.adelicStableAction archAction) n
      have hzero' :
          (D.adelicStableAction archAction).iterate n
              (D.adelicEval tailSource) +
            (D.adelicStableAction archAction).iterate n
              (-D.adelicEval tailSource) = 0 := by
        rw [← hzero]
        simp [hiter0]
      exact hzero'
    rw [sub_eq_add_neg, StableAction.iterate_add, hneg]
    abel
  rw [realize_eq_sum_range_add_iterate_tail
    (D.adelicStableAction archAction) H.toEdgeSystem edge n, hsource]
  rw [hiter] at htail'
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htail'

/-- If the labels along an address follow one source-action orbit, every
affine contribution is the corresponding stable iterate of that source-orbit
evaluation.  The outer stable iterate is the geometric scale of the address;
the source iterate describes the label dynamics. -/
theorem addressTerm_eq_adelicEval_sourceIterate
    (archAction : StableAction A)
    (I : AdelicActionIntertwiningData D archAction)
    (g : G) (edge : ℕ → Edge) (n : ℕ)
    (hlabel : B.sourceLabel (edge n) =
      sourceIterate I.sourceAction n g) :
    addressTerm (D.adelicStableAction archAction) H.toEdgeSystem edge n =
      (D.adelicStableAction archAction).iterate n
        (D.adelicEval (sourceIterate I.sourceAction n g)) := by
  calc
    addressTerm (D.adelicStableAction archAction) H.toEdgeSystem edge n =
        (D.adelicStableAction archAction).iterate n
          (D.adelicEval (B.sourceLabel (edge n))) :=
      B.addressTerm_eq_iterate_adelicEval_label archAction edge n
    _ = (D.adelicStableAction archAction).iterate n
          (D.adelicEval (sourceIterate I.sourceAction n g)) := by
      rw [hlabel]

/-! The preceding termwise identity is the actual source/history bridge.  The
next theorem promotes it through the convergent address series; it is kept
separate from quotient coverage because the latter additionally needs a
theorem saying which source histories meet every quotient class. -/

theorem realize_eq_sourceIterate_tsum
    (archAction : StableAction A)
    (I : AdelicActionIntertwiningData D archAction)
    (g : G) (edge : ℕ → Edge)
    (hlabel : ∀ n, B.sourceLabel (edge n) =
      sourceIterate I.sourceAction n g) :
    realize (D.adelicStableAction archAction) H.toEdgeSystem edge =
      ∑' n, (D.adelicStableAction archAction).iterate n
        (D.adelicEval (sourceIterate I.sourceAction n g)) := by
  unfold realize
  apply tsum_congr
  intro n
  exact B.addressTerm_eq_adelicEval_sourceIterate archAction I g edge n
    (hlabel n)

theorem sourceLabel_eq_sourceIterate_of_step
    (archAction : StableAction A)
    (I : AdelicActionIntertwiningData D archAction)
    (g : G) (edge : ℕ → Edge)
    (hzero : B.sourceLabel (edge 0) = g)
    (hstep : ∀ n, B.sourceLabel (edge (n + 1)) =
      I.sourceAction (B.sourceLabel (edge n))) :
    ∀ n, B.sourceLabel (edge n) = sourceIterate I.sourceAction n g := by
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih =>
      rw [sourceIterate_succ, hstep n, ih]

theorem realize_eq_sourceIterate_tsum_of_step
    (archAction : StableAction A)
    (I : AdelicActionIntertwiningData D archAction)
    (g : G) (edge : ℕ → Edge)
    (hzero : B.sourceLabel (edge 0) = g)
    (hstep : ∀ n, B.sourceLabel (edge (n + 1)) =
      I.sourceAction (B.sourceLabel (edge n))) :
    realize (D.adelicStableAction archAction) H.toEdgeSystem edge =
      ∑' n, (D.adelicStableAction archAction).iterate n
        (D.adelicEval (sourceIterate I.sourceAction n g)) := by
  exact B.realize_eq_sourceIterate_tsum archAction I g edge
    (B.sourceLabel_eq_sourceIterate_of_step archAction I g edge hzero hstep)

end AdelicEdgeEvaluatorCompatibility

/-- Dense quotient image of the compact mixed Rauzy tile gives a literal
covering of the whole Archimedean-times-finite representation space by
adelic lattice translates. -/
theorem translationCover_of_dense_realized_adelic_quotient
    (S : StableAction (A × F))
    (H : EdgeSystem (A × F) Vertex Edge)
    (hdense : DenseRange (fun y : totalTile S H =>
      D.representationQuotient.projection y.1)) :
    TranslationCover D.adelicLattice (totalTile S H) := by
  letI : IsClosed (D.adelicLattice : Set (A × F)) :=
    D.adelicLattice_closed
  exact translationCover_of_dense_realized_quotient
    S H D.representationQuotient hdense

/-- Direct mixed skew-product form of the preceding covering theorem.  This
is the interface intended for a substitution's actual prefix--suffix graph:
its finite-place translations are supplied alongside, and on the same edges
as, the CSY stable translations. -/
theorem translationCover_of_dense_mixed_adelic_quotient
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (hdense : DenseRange (fun y : totalTile
        (D.adelicStableAction archAction) H.toEdgeSystem =>
      D.representationQuotient.projection y.1)) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  exact D.translationCover_of_dense_realized_adelic_quotient
    (D.adelicStableAction archAction) H.toEdgeSystem hdense

/-- The mixed covering theorem in its auditable orbit form.  It is enough to
show that a natural orbit is dense in the adelic quotient and that every orbit
point has an explicit valid-address representative; the generic geometric
density transfer supplies the tile density required by the covering theorem. -/
theorem translationCover_of_dense_adelic_orbit_with_representatives
    {I : Type*}
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (orbit : I → (A × F) ⧸ D.adelicLattice)
    (horbit : DenseRange orbit)
    (hrepresented : ∀ i, ∃ y : totalTile
      (D.adelicStableAction archAction) H.toEdgeSystem,
      D.representationQuotient.projection y.1 = orbit i) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  apply D.translationCover_of_dense_mixed_adelic_quotient archAction H
  exact denseRange_of_dense_orbit_with_representatives orbit
    (fun y : totalTile (D.adelicStableAction archAction) H.toEdgeSystem =>
      D.representationQuotient.projection y.1) horbit hrepresented

/-- Canonical CSY form of the representative criterion.  If the quotient map
from source classes is onto and every source class has a concrete valid
address representative, then the mixed tile projection is onto; the lattice
covering follows. -/
theorem translationCover_of_quotient_representatives
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    [CompactSpace (G ⧸ D.arch.zeroSubgroup)]
    (hdense : DenseRange D.quotientMap)
    (hrepresented : ∀ x : G ⧸ D.arch.zeroSubgroup, ∃ y : totalTile
      (D.adelicStableAction archAction) H.toEdgeSystem,
      D.representationQuotient.projection y.1 = D.quotientMap x) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  apply D.translationCover_of_dense_mixed_adelic_quotient archAction H
  apply Function.Surjective.denseRange
  intro z
  obtain ⟨x, hx⟩ := D.quotientMap_surjective hdense z
  obtain ⟨y, hy⟩ := hrepresented x
  exact ⟨y, hy.trans hx⟩

/-! ## Universal non-unit machine

This bundle is the constructive endpoint of the transported arithmetic layer.
Its hypotheses are source-level approximation and an explicit residual-lattice
history relation; the covering theorem is derived, not stored as a flag. -/
structure UniversalNonUnitMachine
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L X : Type*)
    [TopologicalSpace L] where
  archAction : StableAction A
  edges : AdelicEdgeSystem (A := A) (F := F)
    (Vertex := Vertex) (Edge := Edge)
  approximation : D.SourceAdelicApproximation L
  expansionHistory : UniversalExpansionHistoryRelation D archAction edges X

theorem UniversalNonUnitMachine.cover
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L X : Type*)
    [TopologicalSpace L]
    (M : UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction M.archAction)
        M.edges.toEdgeSystem) := by
  exact D.translationCover_of_expansion_history_relation
    M.approximation M.archAction M.edges M.expansionHistory

/-! ### Finite-cut arithmetic is sufficient for the history relation

This is the constructive seam for the non-unit return/localization machine.
The certificate exposes the finite prefix equation and the integral tail
equation separately; the residual-lattice relation consumed by the covering
theorem is derived from them. -/
structure UniversalFiniteCutCertificate
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) where
  address : G → AddressFamily H
  cut : G → ℕ
  tailSource : G → G
  prefix_mem : ∀ g,
    (∑ k ∈ Finset.range (cut g),
      (D.adelicStableAction archAction).iterate k
        (H.toEdgeSystem.translation ((address g).2.edge k))) -
      D.adelicEval g ∈ D.adelicLattice
  source_decomp : ∀ g,
    D.adelicEval g =
      (∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))) +
      (D.adelicStableAction archAction).iterate (cut g)
        (D.adelicEval (tailSource g))
  tail_mem : ∀ g,
    (D.adelicStableAction archAction).iterate (cut g)
      (realize (D.adelicStableAction archAction) H.toEdgeSystem
        (fun j => (address g).2.edge (j + cut g))) ∈ D.adelicLattice
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

/-! Constructor-facing form with the finite-place tail obligation derived.
The caller supplies the exact source decomposition, the finite-coordinate
`HasSum`, and the Archimedean tail-lattice fact.  The full adelic tail
membership is then constructed from the collar theorem above. -/

def UniversalFiniteCutCertificate.ofHasSumCollaredTail
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (address : K → AddressFamily H)
    (cut : K → ℕ)
    (tailSource : K → K)
    (prefix_mem : ∀ g,
      (∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))) -
        D.adelicEval g ∈ D.adelicLattice)
    (source_decomp : ∀ g,
      D.adelicEval g =
        (∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k))) +
        (D.adelicStableAction archAction).iterate (cut g)
          (D.adelicEval (tailSource g)))
    (collar : ∀ g,
      C.commonCollarBound (tailSource g) ≤ cut g)
    (finite_tail_series : ∀ g, HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel
          ((address g).2.edge (j + cut g)))))
      (D.finiteCompletion.embed (tailSource g)))
    (arch_tail_mem : ∀ g,
      ((D.adelicStableAction archAction).iterate (cut g)
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => (address g).2.edge (j + cut g)))).1 ∈ D.arch.lattice)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalFiniteCutCertificate D archAction H where
  address := address
  cut := cut
  tailSource := tailSource
  prefix_mem := prefix_mem
  source_decomp := source_decomp
  tail_mem := by
    intro g
    exact AdelicEdgeEvaluatorCompatibility.realized_tail_mem_adelicLattice_of_hasSum_collared_embed
      D archAction H B ((address g).2.edge) (cut g)
      (D.finiteCompletion.embed (tailSource g)) (tailSource g) rfl
      (collar g) (finite_tail_series g) (arch_tail_mem g)
  lattice_invariant := lattice_invariant

def UniversalFiniteCutCertificate.ofHasSumCollaredTailGeneral
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (address : G → AddressFamily H)
    (cut : G → ℕ)
    (tailSource : G → G)
    (tailAlgebraic : G → K)
    (prefix_mem : ∀ g,
      (∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))) -
        D.adelicEval g ∈ D.adelicLattice)
    (source_decomp : ∀ g,
      D.adelicEval g =
        (∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k))) +
        (D.adelicStableAction archAction).iterate (cut g)
          (D.adelicEval (tailSource g)))
    (collar : ∀ g,
      C.commonCollarBound (tailAlgebraic g) ≤ cut g)
    (finite_tail_series : ∀ g, HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel
          ((address g).2.edge (j + cut g)))))
      (D.finiteCompletion.embed (tailAlgebraic g)))
    (arch_tail_mem : ∀ g,
      ((D.adelicStableAction archAction).iterate (cut g)
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => (address g).2.edge (j + cut g)))).1 ∈ D.arch.lattice)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalFiniteCutCertificate D archAction H where
  address := address
  cut := cut
  tailSource := tailSource
  prefix_mem := prefix_mem
  source_decomp := source_decomp
  tail_mem := by
    intro g
    exact AdelicEdgeEvaluatorCompatibility.realized_tail_mem_adelicLattice_of_hasSum_collared_embed_general
      D archAction H B ((address g).2.edge) (cut g) (tailAlgebraic g)
      (collar g) (finite_tail_series g) (arch_tail_mem g)
  lattice_invariant := lattice_invariant

def UniversalFiniteCutCertificate.ofEventuallyZeroTail
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (address : K → AddressFamily H)
    (cut : K → ℕ)
    (prefix_mem : ∀ g,
      (∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))) -
        D.adelicEval g ∈ D.adelicLattice)
    (source_decomp : ∀ g,
      D.adelicEval g =
        (∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k))) +
        (D.adelicStableAction archAction).iterate (cut g)
          (D.adelicEval 0))
    (tail_zero : ∀ g j,
      H.toEdgeSystem.translation ((address g).2.edge (j + cut g)) = 0)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalFiniteCutCertificate D archAction H where
  address := address
  cut := cut
  tailSource := fun _ => 0
  prefix_mem := prefix_mem
  source_decomp := source_decomp
  tail_mem := by
    intro g
    exact AdelicEdgeEvaluatorCompatibility.realized_tail_mem_adelicLattice_of_eventually_zero
      D archAction H B ((address g).2.edge) (cut g) (tail_zero g)
  lattice_invariant := lattice_invariant

def UniversalFiniteCutCertificate.ofEventuallyZeroTailGeneral
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (address : G → AddressFamily H)
    (cut : G → ℕ)
    (prefix_mem : ∀ g,
      (∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))) -
        D.adelicEval g ∈ D.adelicLattice)
    (source_decomp : ∀ g,
      D.adelicEval g =
        (∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k))) +
        (D.adelicStableAction archAction).iterate (cut g)
          (D.adelicEval 0))
    (tail_zero : ∀ g j,
      H.toEdgeSystem.translation ((address g).2.edge (j + cut g)) = 0)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalFiniteCutCertificate D archAction H where
  address := address
  cut := cut
  tailSource := fun _ => 0
  prefix_mem := prefix_mem
  source_decomp := source_decomp
  tail_mem := by
    intro g
    have htail_zero :
        realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => (address g).2.edge (j + cut g)) = 0 := by
      rw [realize_eq_sum_range_of_eventually_zero_translation
        (D.adelicStableAction archAction) H.toEdgeSystem
        (fun j => (address g).2.edge (j + cut g)) 0]
      · simp
      · intro j _
        exact tail_zero g j
    change (StableAction.prod archAction D.finiteCompletion.betaAction).iterate
        (cut g)
        (realize (StableAction.prod archAction D.finiteCompletion.betaAction)
          H.toEdgeSystem (fun j => (address g).2.edge (j + cut g))) ∈
      D.adelicLattice
    have htail_zero' :
        realize (StableAction.prod archAction D.finiteCompletion.betaAction)
          H.toEdgeSystem (fun j => (address g).2.edge (j + cut g)) = 0 := by
      simpa [AdelicExtensionData.adelicStableAction] using htail_zero
    rw [htail_zero', StableAction.iterate_zero_vector]
    change (0 : A × F) ∈ D.adelicLattice
    exact D.adelicLattice.zero_mem
  lattice_invariant := lattice_invariant

def UniversalFiniteCutCertificate.ofExactFinitePrefix
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (address : G → AddressFamily H)
    (cut : G → ℕ)
    (prefix_eq : ∀ g,
      D.adelicEval g =
        ∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k)))
    (tail_zero : ∀ g j,
      H.toEdgeSystem.translation ((address g).2.edge (j + cut g)) = 0)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalFiniteCutCertificate D archAction H := by
  apply UniversalFiniteCutCertificate.ofEventuallyZeroTailGeneral
    D archAction H address cut
  · intro g
    rw [prefix_eq g]
    simp [StableAction.iterate_zero_vector]
  · intro g
    rw [prefix_eq g]
    simp [StableAction.iterate_zero_vector]
  · exact tail_zero
  · exact lattice_invariant

/-! Explicit output object for a computable finite-prefix normalizer.  Its
functions are constructor data; its fields expose the exact identities that
the universal machine consumes. -/

structure UniversalExactFinitePrefixWitness
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)) where
  address : G → AddressFamily H
  cut : G → ℕ
  prefix_eq : ∀ g,
    D.adelicEval g =
      ∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))
  tail_zero : ∀ g j,
    H.toEdgeSystem.translation ((address g).2.edge (j + cut g)) = 0
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

def UniversalExactFinitePrefixWitness.toCertificate
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)}
    (W : UniversalExactFinitePrefixWitness D archAction H) :
    UniversalFiniteCutCertificate D archAction H :=
  UniversalFiniteCutCertificate.ofExactFinitePrefix D archAction H
    W.address W.cut W.prefix_eq W.tail_zero W.lattice_invariant

theorem UniversalFiniteCutCertificate.toHistoryRelation
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge)}
    {X : Type*} [Nonempty X]
    (T : UniversalFiniteCutCertificate D archAction H) :
    UniversalExpansionHistoryRelation D archAction H X where
  history := by
    intro g
    refine ⟨Classical.choice (inferInstance : Nonempty X), T.address g, ?_⟩
    let pfx : A × F := (∑ k ∈ Finset.range (T.cut g),
      (D.adelicStableAction archAction).iterate k
        (H.toEdgeSystem.translation ((T.address g).2.edge k)))
    have hsource := T.source_decomp g
    have htailSource :
        (D.adelicStableAction archAction).iterate (T.cut g)
          (D.adelicEval (T.tailSource g)) ∈ D.adelicLattice := by
      have hneg := D.adelicLattice.neg_mem (T.prefix_mem g)
      have heq : -(pfx - D.adelicEval g) =
          (D.adelicStableAction archAction).iterate (T.cut g)
            (D.adelicEval (T.tailSource g)) := by
        rw [hsource]
        simp [pfx, sub_eq_add_neg, add_left_comm, add_comm]
      rw [heq] at hneg
      exact hneg
    have hdiff :
        (D.adelicStableAction archAction).iterate (T.cut g)
            (realize (D.adelicStableAction archAction) H.toEdgeSystem
              (fun j => (T.address g).2.edge (j + T.cut g))) -
          (D.adelicStableAction archAction).iterate (T.cut g)
            (D.adelicEval (T.tailSource g)) ∈ D.adelicLattice := by
      exact D.adelicLattice.sub_mem (T.tail_mem g) htailSource
    rw [realize_eq_sum_range_add_iterate_tail
      (D.adelicStableAction archAction) H.toEdgeSystem
      (T.address g).2.edge (T.cut g), hsource]
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hdiff

theorem UniversalNonUnitMachine.cover_of_finite_cut
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L X : Type*)
    [TopologicalSpace L] [Nonempty X]
    (M : UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X)
    (T : UniversalFiniteCutCertificate D M.archAction M.edges) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction M.archAction)
        M.edges.toEdgeSystem) := by
  let M' : UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
    { archAction := M.archAction
      edges := M.edges
      approximation := M.approximation
      expansionHistory := T.toHistoryRelation }
  exact M'.cover

def UniversalNonUnitMachine.ofFiniteCut
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L X : Type*)
    [TopologicalSpace L] [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (P : D.SourceAdelicApproximation L)
    (T : UniversalFiniteCutCertificate D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X where
  archAction := archAction
  edges := H
  approximation := P
  expansionHistory := T.toHistoryRelation

/-! One-call assembly of the universal machine from a genuine shifted-tail
normalizer.  The finite tail membership is constructed by
`ofHasSumCollaredTail`; it is not accepted as an opaque machine flag. -/

def UniversalNonUnitMachine.ofHasSumCollaredTail
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F) (L X : Type*)
    [TopologicalSpace L] [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (P : D.SourceAdelicApproximation L)
    (address : K → AddressFamily H)
    (cut : K → ℕ)
    (tailSource : K → K)
    (prefix_mem : ∀ g,
      (∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))) -
        D.adelicEval g ∈ D.adelicLattice)
    (source_decomp : ∀ g,
      D.adelicEval g =
        (∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k))) +
        (D.adelicStableAction archAction).iterate (cut g)
          (D.adelicEval (tailSource g)))
    (collar : ∀ g,
      C.commonCollarBound (tailSource g) ≤ cut g)
    (finite_tail_series : ∀ g, HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel
          ((address g).2.edge (j + cut g)))))
      (D.finiteCompletion.embed (tailSource g)))
    (arch_tail_mem : ∀ g,
      ((D.adelicStableAction archAction).iterate (cut g)
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => (address g).2.edge (j + cut g)))).1 ∈ D.arch.lattice)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X := by
  let T : UniversalFiniteCutCertificate D archAction H :=
    UniversalFiniteCutCertificate.ofHasSumCollaredTail D archAction H B
      address cut tailSource prefix_mem source_decomp collar
      finite_tail_series arch_tail_mem lattice_invariant
  exact UniversalNonUnitMachine.ofFiniteCut D L X archAction H P T

def UniversalNonUnitMachine.ofEventuallyZeroTail
    {K ι A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F) (L X : Type*)
    [TopologicalSpace L] [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (P : D.SourceAdelicApproximation L)
    (address : K → AddressFamily H)
    (cut : K → ℕ)
    (prefix_mem : ∀ g,
      (∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))) -
        D.adelicEval g ∈ D.adelicLattice)
    (source_decomp : ∀ g,
      D.adelicEval g =
        (∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k))) +
        (D.adelicStableAction archAction).iterate (cut g)
          (D.adelicEval 0))
    (tail_zero : ∀ g j,
      H.toEdgeSystem.translation ((address g).2.edge (j + cut g)) = 0)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X := by
  let T : UniversalFiniteCutCertificate D archAction H :=
    UniversalFiniteCutCertificate.ofEventuallyZeroTail D archAction H B
      address cut prefix_mem source_decomp tail_zero lattice_invariant
  exact UniversalNonUnitMachine.ofFiniteCut D L X archAction H P T

def UniversalNonUnitMachine.ofEventuallyZeroTailGeneral
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L X : Type*)
    [TopologicalSpace L] [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (P : D.SourceAdelicApproximation L)
    (address : G → AddressFamily H)
    (cut : G → ℕ)
    (prefix_mem : ∀ g,
      (∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))) -
        D.adelicEval g ∈ D.adelicLattice)
    (source_decomp : ∀ g,
      D.adelicEval g =
        (∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k))) +
        (D.adelicStableAction archAction).iterate (cut g)
          (D.adelicEval 0))
    (tail_zero : ∀ g j,
      H.toEdgeSystem.translation ((address g).2.edge (j + cut g)) = 0)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X := by
  let T : UniversalFiniteCutCertificate D archAction H :=
    UniversalFiniteCutCertificate.ofEventuallyZeroTailGeneral D archAction H
      address cut prefix_mem source_decomp tail_zero lattice_invariant
  exact UniversalNonUnitMachine.ofFiniteCut D L X archAction H P T

def UniversalNonUnitMachine.ofExactFinitePrefix
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L X : Type*)
    [TopologicalSpace L] [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (P : D.SourceAdelicApproximation L)
    (address : G → AddressFamily H)
    (cut : G → ℕ)
    (prefix_eq : ∀ g,
      D.adelicEval g =
        ∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k)))
    (tail_zero : ∀ g j,
      H.toEdgeSystem.translation ((address g).2.edge (j + cut g)) = 0)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X := by
  let T : UniversalFiniteCutCertificate D archAction H :=
    UniversalFiniteCutCertificate.ofExactFinitePrefix D archAction H
      address cut prefix_eq tail_zero lattice_invariant
  exact UniversalNonUnitMachine.ofFiniteCut D L X archAction H P T

def UniversalNonUnitMachine.ofExactFinitePrefixWitness
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L X : Type*)
    [TopologicalSpace L] [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (P : D.SourceAdelicApproximation L)
    (W : UniversalExactFinitePrefixWitness D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  UniversalNonUnitMachine.ofExactFinitePrefix D L X archAction H P
    W.address W.cut W.prefix_eq W.tail_zero W.lattice_invariant

def UniversalNonUnitMachine.ofHasSumCollaredTailGeneral
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L X : Type*)
    [TopologicalSpace L] [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (B : AdelicEdgeEvaluatorCompatibility D H)
    (P : D.SourceAdelicApproximation L)
    (address : G → AddressFamily H)
    (cut : G → ℕ)
    (tailSource : G → G)
    (tailAlgebraic : G → K)
    (prefix_mem : ∀ g,
      (∑ k ∈ Finset.range (cut g),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation ((address g).2.edge k))) -
        D.adelicEval g ∈ D.adelicLattice)
    (source_decomp : ∀ g,
      D.adelicEval g =
        (∑ k ∈ Finset.range (cut g),
          (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation ((address g).2.edge k))) +
        (D.adelicStableAction archAction).iterate (cut g)
          (D.adelicEval (tailSource g)))
    (collar : ∀ g,
      C.commonCollarBound (tailAlgebraic g) ≤ cut g)
    (finite_tail_series : ∀ g, HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval (B.sourceLabel
          ((address g).2.edge (j + cut g)))))
      (D.finiteCompletion.embed (tailAlgebraic g)))
    (arch_tail_mem : ∀ g,
      ((D.adelicStableAction archAction).iterate (cut g)
        (realize (D.adelicStableAction archAction) H.toEdgeSystem
          (fun j => (address g).2.edge (j + cut g)))).1 ∈ D.arch.lattice)
    (lattice_invariant : ∀ x, x ∈ D.adelicLattice →
      (D.adelicStableAction archAction).action x ∈ D.adelicLattice) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X := by
  let T : UniversalFiniteCutCertificate D archAction H :=
    UniversalFiniteCutCertificate.ofHasSumCollaredTailGeneral D archAction H B
      address cut tailSource tailAlgebraic prefix_mem source_decomp collar
      finite_tail_series arch_tail_mem lattice_invariant
  exact UniversalNonUnitMachine.ofFiniteCut D L X archAction H P T

/-! ### Open-set form of adelic strong approximation

Arithmetic instantiations can now provide one explicit witness in every
nonempty open adelic neighborhood.  Dense range is derived from that witness
theorem, rather than accepted as an opaque machine field. -/
structure SourceAdelicOpenApproximation
    {K ι G A F : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L : Type*)
    [TopologicalSpace L] where
  source : G → L
  source_dense : DenseRange source
  evaluator : L → (A × F)
  evaluator_continuous : Continuous evaluator
  evaluator_open_hit : OpenSetHit evaluator
  factorization : ∀ g, evaluator (source g) = D.adelicEval g

def SourceAdelicOpenApproximation.toSourceApproximation
    {K ι G A F : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F} {L : Type*}
    [TopologicalSpace L]
    (P : SourceAdelicOpenApproximation D L) :
    D.SourceAdelicApproximation L where
  source := P.source
  source_dense := P.source_dense
  evaluator := P.evaluator
  evaluator_continuous := P.evaluator_continuous
  evaluator_dense := denseRange_of_openSetHit P.evaluator P.evaluator_open_hit
  factorization := P.factorization

def UniversalNonUnitMachine.ofOpenApproximation
    {K ι G A F Vertex Edge : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (L X : Type*)
    [TopologicalSpace L] [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (P : SourceAdelicOpenApproximation D L)
    (T : UniversalFiniteCutCertificate D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  UniversalNonUnitMachine.ofFiniteCut D L X archAction H
    P.toSourceApproximation T

/-! ### Arbitrary-alphabet finite prefix edges

The edge adapter is finite for every finite alphabet and every substitution:
an edge is a source letter together with a position in its finite image word.
No binary alphabet or worked local place occurs in this construction. -/
open Foundations.WordSubstitution
structure UniversalPrefixEdge
    {B : Type*} [Fintype B] (σ : Substitution B) where
  source : B
  position : Fin (σ source).length

instance UniversalPrefixEdge.fintype
    {B : Type*} [Fintype B] (σ : Substitution B) :
    Fintype (UniversalPrefixEdge σ) := by
  classical
  let e : UniversalPrefixEdge σ ≃ Σ a : B, Fin (σ a).length :=
    { toFun := fun p => ⟨p.source, p.position⟩
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := by intro p; cases p; rfl
      right_inv := by intro p; cases p; rfl }
  exact Fintype.ofEquiv _ e.symm

instance UniversalPrefixEdge.topologicalSpace
    {B : Type*} [Fintype B] (σ : Substitution B) :
    TopologicalSpace (UniversalPrefixEdge σ) := ⊥

instance UniversalPrefixEdge.discreteTopology
    {B : Type*} [Fintype B] (σ : Substitution B) :
    DiscreteTopology (UniversalPrefixEdge σ) := ⟨rfl⟩

def UniversalPrefixEdge.target
    {B : Type*} [Fintype B] (σ : Substitution B)
    (e : UniversalPrefixEdge σ) : B :=
  (σ e.source).get e.position

def UniversalPrefixEdge.prefix
    {B : Type*} [Fintype B] (σ : Substitution B)
    (e : UniversalPrefixEdge σ) : List B :=
  (σ e.source).take e.position

def universalIntParikh
    {B : Type*} [Fintype B] [DecidableEq B] (w : List B) : B → ℤ :=
  fun b => (w.count b : ℤ)

def UniversalPrefixEdge.sourceLabel
    {B : Type*} [Fintype B] [DecidableEq B] (σ : Substitution B)
    (e : UniversalPrefixEdge σ) : B → ℤ :=
  universalIntParikh (UniversalPrefixEdge.prefix σ e)

structure UniversalOccurrenceWitness
    {B : Type*} [Fintype B] (σ : Substitution B) (a b : B) where
  left : List B
  right : List B
  decomp : σ b = left ++ a :: right

def UniversalOccurrenceFirstIndex
    {B : Type*} [Fintype B] [DecidableEq B]
    (a : B) : List B → Option ℕ
  | [] => none
  | x :: xs =>
      if x = a then some 0
      else (UniversalOccurrenceFirstIndex a xs).map Nat.succ

def UniversalOccurrenceClosedForm
    {B : Type*} [Fintype B] [DecidableEq B]
    (a : B) (word : List B) : Option (List B × List B) :=
  match UniversalOccurrenceFirstIndex a word with
  | none => none
  | some i => some (word.take i, word.drop (i + 1))

theorem UniversalOccurrenceFirstIndex.some_of_mem
    {B : Type*} [Fintype B] [DecidableEq B]
    {a : B} {word : List B} (h : a ∈ word) :
    ∃ i, UniversalOccurrenceFirstIndex a word = some i := by
  induction word with
  | nil => simp at h
  | cons x xs ih =>
      by_cases hx : x = a
      · exact ⟨0, by simp [UniversalOccurrenceFirstIndex, hx]⟩
      · have htail : a ∈ xs := by
          simpa [List.mem_cons, Ne.symm hx] using h
        obtain ⟨i, hi⟩ := ih htail
        exact ⟨i + 1, by simp [UniversalOccurrenceFirstIndex, hx, hi]⟩

theorem UniversalOccurrenceFirstIndex.some_spec
    {B : Type*} [Fintype B] [DecidableEq B]
    {a : B} {word : List B} {i : ℕ}
    (hi : UniversalOccurrenceFirstIndex a word = some i) :
    ∃ left right, i = left.length ∧ word = left ++ a :: right := by
  induction word generalizing i with
  | nil => simp [UniversalOccurrenceFirstIndex] at hi
  | cons x xs ih =>
      by_cases hx : x = a
      · refine ⟨[], xs, ?_, ?_⟩
        · simpa [UniversalOccurrenceFirstIndex, hx] using hi.symm
        · simp [hx]
      · cases hrest : UniversalOccurrenceFirstIndex a xs with
        | none => simp [UniversalOccurrenceFirstIndex, hx, hrest] at hi
        | some j =>
            have hij : i = j + 1 := by
              simpa [UniversalOccurrenceFirstIndex, hx, hrest] using hi.symm
            obtain ⟨left, right, hj, hword⟩ := ih hrest
            refine ⟨x :: left, right, ?_, ?_⟩
            · simp [hij, hj]
            · simp [hword, List.append_assoc]

theorem UniversalOccurrenceFirstIndex.some_take_drop
    {B : Type*} [Fintype B] [DecidableEq B]
    {a : B} {word : List B} {i : ℕ}
    (hi : UniversalOccurrenceFirstIndex a word = some i) :
    word = word.take i ++ a :: word.drop (i + 1) := by
  obtain ⟨left, right, hlength, hword⟩ :=
    UniversalOccurrenceFirstIndex.some_spec hi
  subst i
  subst word
  simp [List.take_append_drop]

theorem UniversalOccurrenceClosedForm.some_of_mem
    {B : Type*} [Fintype B] [DecidableEq B]
    {a : B} {word : List B} (h : a ∈ word) :
    ∃ contexts, UniversalOccurrenceClosedForm a word = some contexts := by
  obtain ⟨i, hi⟩ := UniversalOccurrenceFirstIndex.some_of_mem h
  exact ⟨(word.take i, word.drop (i + 1)), by
    simp [UniversalOccurrenceClosedForm, hi]
  ⟩

theorem UniversalOccurrenceClosedForm.witness_of_mem
    {B : Type*} [Fintype B] [DecidableEq B]
    {a : B} {word : List B} (h : a ∈ word) :
    ∃ left right,
      UniversalOccurrenceClosedForm a word = some (left, right) ∧
      word = left ++ a :: right := by
  obtain ⟨i, hi⟩ := UniversalOccurrenceFirstIndex.some_of_mem h
  obtain ⟨left, right, hilength, hword⟩ :=
    UniversalOccurrenceFirstIndex.some_spec hi
  refine ⟨left, right, ?_, hword⟩
  subst i
  rw [UniversalOccurrenceClosedForm, hi]
  rw [hword]
  simp

theorem UniversalOccurrenceWitness.exists_of_mem
    {B : Type*} [Fintype B]
    {σ : Substitution B} {a b : B}
    (h : a ∈ σ b) : Nonempty (UniversalOccurrenceWitness σ a b) := by
  rw [List.mem_iff_getElem] at h
  rcases h with ⟨i, hi, hai⟩
  let left := (σ b).take i
  let right := (σ b).drop (i + 1)
  have hsplit : σ b = left ++ a :: right := by
    subst a
    simp [left, right, List.take_append_drop]
  exact ⟨⟨left, right, hsplit⟩⟩

def UniversalOccurrenceWitness.first?
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B} (a b : B) :
    Option (UniversalOccurrenceWitness σ a b) :=
  match h : UniversalOccurrenceFirstIndex a (σ b) with
  | none => none
  | some i =>
      some ⟨(σ b).take i, (σ b).drop (i + 1),
        UniversalOccurrenceFirstIndex.some_take_drop h⟩

theorem UniversalOccurrenceWitness.first?_some_of_mem
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B} {a b : B} (h : a ∈ σ b) :
    ∃ o : UniversalOccurrenceWitness σ a b,
      UniversalOccurrenceWitness.first? a b = some o := by
  obtain ⟨i, hi⟩ := UniversalOccurrenceFirstIndex.some_of_mem h
  refine ⟨⟨(σ b).take i, (σ b).drop (i + 1),
    UniversalOccurrenceFirstIndex.some_take_drop hi⟩, ?_⟩
  unfold UniversalOccurrenceWitness.first?
  split
  · rename_i hnone
    simp_all
  · rename_i j hsome
    have hj : j = i := Option.some.inj (hsome.symm.trans hi)
    subst j
    rfl

def UniversalPrefixEdge.ofOccurrence
    {B : Type*} [Fintype B]
    {σ : Substitution B} {a b : B}
    (o : UniversalOccurrenceWitness σ a b) :
    UniversalPrefixEdge σ :=
  { source := b
    position := ⟨o.left.length, by
      have hlen := congrArg List.length o.decomp
      simp at hlen
      omega⟩ }

@[simp] theorem UniversalPrefixEdge.source_ofOccurrence
    {B : Type*} [Fintype B]
    {σ : Substitution B} {a b : B}
    (o : UniversalOccurrenceWitness σ a b) :
    (UniversalPrefixEdge.ofOccurrence o).source = b := rfl

theorem UniversalPrefixEdge.target_ofOccurrence
    {B : Type*} [Fintype B]
    {σ : Substitution B} {a b : B}
    (o : UniversalOccurrenceWitness σ a b) :
    (UniversalPrefixEdge.ofOccurrence o).target σ = a := by
  simp [UniversalPrefixEdge.target, UniversalPrefixEdge.ofOccurrence, o.decomp]

theorem UniversalPrefixEdge.exists_of_mem
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B} {a b : B}
    (h : a ∈ σ b) :
    ∃ e : UniversalPrefixEdge σ,
      e.source = b ∧ e.target σ = a := by
  obtain ⟨left, right, _, hdecomp⟩ :=
    UniversalOccurrenceClosedForm.witness_of_mem h
  let o : UniversalOccurrenceWitness σ a b := ⟨left, right, hdecomp⟩
  refine ⟨UniversalPrefixEdge.ofOccurrence o, rfl, ?_⟩
  exact UniversalPrefixEdge.target_ofOccurrence o

theorem UniversalPrefixEdge.prefix_ofOccurrence
    {B : Type*} [Fintype B]
    {σ : Substitution B} {a b : B}
    (o : UniversalOccurrenceWitness σ a b) :
    (UniversalPrefixEdge.ofOccurrence o).prefix σ = o.left := by
  simp [UniversalPrefixEdge.prefix, UniversalPrefixEdge.ofOccurrence, o.decomp]

theorem UniversalPrefixEdge.sourceLabel_ofOccurrence
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B} {a b : B}
    (o : UniversalOccurrenceWitness σ a b) :
    (UniversalPrefixEdge.ofOccurrence o).sourceLabel σ =
      universalIntParikh o.left := by
  rw [UniversalPrefixEdge.sourceLabel, UniversalPrefixEdge.prefix_ofOccurrence o]

def UniversalOccurrenceEntry (B : Type*) [Fintype B]
    (σ : Substitution B) : Type _ :=
  Σ a : B, Σ b : B, UniversalOccurrenceWitness σ a b

def UniversalOccurrenceEntry.edge
    {B : Type*} [Fintype B] {σ : Substitution B}
    (o : UniversalOccurrenceEntry B σ) : UniversalPrefixEdge σ :=
  UniversalPrefixEdge.ofOccurrence o.2.2

structure UniversalOccurrencePath
    {B : Type*} [Fintype B] (σ : Substitution B) where
  occurrences : List (UniversalOccurrenceEntry B σ)
  defaultOccurrence : UniversalOccurrenceEntry B σ
  start : B
  source_zero :
    (UniversalOccurrenceEntry.edge
      (occurrences.getD 0 defaultOccurrence)).source = start
  compatible : ∀ n,
    (UniversalOccurrenceEntry.edge
      (occurrences.getD n defaultOccurrence)).target σ =
      (UniversalOccurrenceEntry.edge
        (occurrences.getD (n + 1) defaultOccurrence)).source

def universalPrefixAdelicEdgeSystem
    {K ι B A F : Type*} [CommRing K] [Fintype ι]
    [Fintype B] [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (σ : Substitution B) (D : AdelicExtensionData C (B → ℤ) A F) :
    AdelicEdgeSystem (A := A) (F := F)
      (Vertex := B) (Edge := UniversalPrefixEdge σ) where
  source := UniversalPrefixEdge.source
  target := UniversalPrefixEdge.target σ
  archTranslation := fun e =>
    D.arch.stableEval (UniversalPrefixEdge.sourceLabel σ e)
  finiteTranslation := fun e =>
    D.finiteEval (UniversalPrefixEdge.sourceLabel σ e)

def universalPrefixAdelicEdgeCompatibility
    {K ι B A F : Type*} [CommRing K] [Fintype ι]
    [Fintype B] [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (σ : Substitution B) (D : AdelicExtensionData C (B → ℤ) A F) :
    AdelicEdgeEvaluatorCompatibility D
      (universalPrefixAdelicEdgeSystem σ D) where
  sourceLabel := UniversalPrefixEdge.sourceLabel σ
  arch_translation_eq := by intro e; rfl
  finite_translation_eq := by intro e; rfl

theorem universalPrefixEdge_translation_eq_adelicEval
    {K ι B A F : Type*} [CommRing K] [Fintype ι]
    [Fintype B] [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (σ : Substitution B) (D : AdelicExtensionData C (B → ℤ) A F)
    (e : UniversalPrefixEdge σ) :
    ((universalPrefixAdelicEdgeSystem σ D).archTranslation e,
      (universalPrefixAdelicEdgeSystem σ D).finiteTranslation e) =
      D.adelicEval (UniversalPrefixEdge.sourceLabel σ e) := by
  exact (universalPrefixAdelicEdgeCompatibility σ D).translation_eq_adelicEval e
end AdelicExtensionData
end AdelicExtension
end Foundations.Substitutions.Geometry
