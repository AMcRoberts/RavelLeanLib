import Mathlib
import Foundations.FiniteAdelicCarrier.FinitePlaceProfile
import Foundations.Substitutions.Geometry.StableAffineRealization
import Foundations.Substitutions.Geometry.AdelicExtension
import Foundations.NumberTheory
import Foundations.Spectral.QPowerBasisSource
open Foundations
open Foundations.Substitutions.Geometry.StableAffineRealization
open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open Foundations.Spectral
/-!
# Kernel-checked number-field approximation handoff

This module exposes Mathlib's diagonal weak approximation theorem in the
open-set form used by the geometric realization pipeline.  It also lifts the
finite retained-place product from `WithAbs` copies into the actual completed
finite-place factors.  It remains deliberately separate from the
project-specific finite-place evaluator: the latter still needs an explicit
factorization and compatibility proof.  No claim about the full restricted
finite-adele ring is made here.
-/

namespace Foundations.NumberTheory
namespace PisotNumberFieldApproximation

/-! The approximation theorem used here is the standard weak approximation theorem
for inequivalent places of a number field.  The declarations below specialize Mathlib's
formulation to the finitely many Archimedean/finite places retained by the non-unit Pisot
representation and transport the finite-place coordinates into their completions. -/

open Foundations.Substitutions.Geometry.StableAffineRealization

universe uK

noncomputable def finitePlaceCompletionHom
    {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    WithAbs v.val →+* v.maximalIdeal.adicCompletion K :=
  (NumberField.FinitePlace.embedding v.maximalIdeal).comp
    (WithAbs.equiv v.val).toRingHom

theorem finitePlaceCompletionHom_isometry
    {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    Isometry (finitePlaceCompletionHom v) := by
  apply AddMonoidHomClass.isometry_of_norm (finitePlaceCompletionHom v)
  intro x
  change ‖((WithAbs.equiv v.val) x :
    v.maximalIdeal.adicCompletion K)‖ = ‖x‖
  rw [← NumberField.FinitePlace.embedding_apply]
  rw [NumberField.FinitePlace.norm_embedding_eq]
  simp [WithAbs.norm_eq_apply_ofAbs, NumberField.FinitePlace.coe_apply]

theorem finitePlaceCompletionHom_continuous
    {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    Continuous (finitePlaceCompletionHom v) :=
  (finitePlaceCompletionHom_isometry v).continuous

theorem finitePlaceCompletionHom_denseRange
    {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) :
    DenseRange (finitePlaceCompletionHom v) := by
  have hdense : DenseRange
      (algebraMap K (v.maximalIdeal.adicCompletion K)) :=
    v.maximalIdeal.denseRange_algebraMap K
  have heq : (NumberField.FinitePlace.embedding v.maximalIdeal :
      K →+* v.maximalIdeal.adicCompletion K) =
      algebraMap K (v.maximalIdeal.adicCompletion K) := by
    ext x
    rw [NumberField.FinitePlace.embedding_apply]
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion
      (NumberField.RingOfIntegers K) K v.maximalIdeal]
    simp
  have hrange : Set.range (finitePlaceCompletionHom v) =
      Set.range (NumberField.FinitePlace.embedding v.maximalIdeal) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨(WithAbs.equiv v.val x), rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨(WithAbs.equiv v.val).symm x, by
        simp [finitePlaceCompletionHom]
        ⟩
  rw [DenseRange, hrange, heq]
  exact hdense

theorem denseRange_completed_finite_family_of_factorwise_maps
    (K : Type*) [Field K]
    {ι : Type*} [Finite ι]
    (v : ι → AbsoluteValue K ℝ)
    {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    (embed : ∀ i, WithAbs (v i) → F i)
    (hembed_dense : ∀ i, DenseRange (embed i))
    (hembed_continuous : ∀ i, Continuous (embed i))
    (hnontrivial : ∀ i, (v i).IsNontrivial)
    (hpwise : Pairwise fun i j => ¬(v i).IsEquiv (v j)) :
    DenseRange (fun x : K => fun i =>
      embed i ((algebraMap K ((j : ι) → WithAbs (v j)) x) i)) := by
  let g : ((i : ι) → WithAbs (v i)) → ((i : ι) → F i) :=
    Pi.map embed
  have hg : DenseRange g := DenseRange.piMap hembed_dense
  have hgcont : Continuous g := by
    refine continuous_pi ?_
    intro i
    exact (hembed_continuous i).comp (continuous_apply i)
  have hdiag : DenseRange
      (algebraMap K ((i : ι) → WithAbs (v i))) :=
    AbsoluteValue.denseRange_algebraMap_pi hnontrivial hpwise
  have hcomp := hg.comp hdiag hgcont
  have heq : (fun x : K =>
      Pi.map embed ((algebraMap K ((i : ι) → WithAbs (v i))) x)) =
      (fun x : K => fun i =>
        embed i ((algebraMap K (WithAbs (v i))) x)) := by
    funext x i
    rfl
  rw [show g = Pi.map embed from rfl, Function.comp_def, heq] at hcomp
  exact hcomp

theorem finitePlace_completion_product_denseRange
    (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Finite ι]
    (v : ι → NumberField.FinitePlace K)
    (hnontrivial : ∀ i, (v i).val.IsNontrivial)
    (hpwise : Pairwise fun i j => ¬(v i).val.IsEquiv (v j).val) :
    DenseRange (algebraMap K
      ((i : ι) → (v i).maximalIdeal.adicCompletion K)) := by
  let g : ((i : ι) → WithAbs (v i).val) →
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) :=
    Pi.map (fun i => finitePlaceCompletionHom (v i))
  have hg : DenseRange g := by
    exact DenseRange.piMap (fun i => finitePlaceCompletionHom_denseRange (v i))
  have hgcont : Continuous g := by
    refine continuous_pi ?_
    intro i
    exact (finitePlaceCompletionHom_continuous (v i)).comp (continuous_apply i)
  have hdiag : DenseRange
      (algebraMap K ((i : ι) → WithAbs (v i).val)) :=
    AbsoluteValue.denseRange_algebraMap_pi hnontrivial hpwise
  have hcomp := hg.comp hdiag hgcont
  have heq : g ∘ (algebraMap K ((i : ι) → WithAbs (v i).val)) =
      algebraMap K ((i : ι) → (v i).maximalIdeal.adicCompletion K) := by
    funext x i
    simp [g, Function.comp_def, finitePlaceCompletionHom,
      NumberField.FinitePlace.embedding_apply,
      WithAbs.algebraMap_right_apply,
      IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion
        (NumberField.RingOfIntegers K) K (v i).maximalIdeal]
  rw [heq] at hcomp
  exact hcomp

/-- Mathlib's weak approximation theorem for the diagonal number-field map,
re-expressed as the open-set witness consumed by the adelic realization. -/
theorem numberField_infiniteAdele_openSetHit
    (K : Type*) [Field K] [NumberField K] :
    OpenSetHit (algebraMap K (NumberField.InfiniteAdeleRing K)) := by
  exact openSetHit_of_denseRange _
    (NumberField.InfiniteAdeleRing.denseRange_algebraMap K)

theorem numberField_infiniteAdele_quotient_openSetHit
    (K : Type*) [Field K] [NumberField K]
    (L : AddSubgroup (NumberField.InfiniteAdeleRing K)) :
    OpenSetHit
      ((QuotientAddGroup.mk' L) ∘
        (algebraMap K (NumberField.InfiniteAdeleRing K))) := by
  apply openSetHit_comp_of_denseRange
    (algebraMap K (NumberField.InfiniteAdeleRing K))
    (QuotientAddGroup.mk' L)
    (NumberField.InfiniteAdeleRing.denseRange_algebraMap K)
  · exact openSetHit_of_surjective_continuous
      (QuotientAddGroup.mk' L)
      (QuotientAddGroup.mk'_surjective L)
      QuotientAddGroup.continuous_mk
  · exact QuotientAddGroup.continuous_mk

/-- Finite-place weak approximation for a finite family of pairwise
inequivalent absolute values.  The target is the product of the corresponding
completed absolute-value spaces; passing from this product to the full
restricted finite-adele ring is a separate topology/CRT step. -/
theorem finitePlace_product_denseRange
    (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Finite ι]
    (v : ι → NumberField.FinitePlace K)
    (hnontrivial : ∀ i, (v i).val.IsNontrivial)
    (hpwise : Pairwise fun i j => ¬(v i).val.IsEquiv (v j).val) :
    DenseRange (algebraMap K ((i : ι) → WithAbs (v i).val)) := by
  exact AbsoluteValue.denseRange_algebraMap_pi hnontrivial hpwise

/-- Open-set form of `finitePlace_product_denseRange`. -/
theorem finitePlace_product_openSetHit
    (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Finite ι]
    (v : ι → NumberField.FinitePlace K)
    (hnontrivial : ∀ i, (v i).val.IsNontrivial)
    (hpwise : Pairwise fun i j => ¬(v i).val.IsEquiv (v j).val) :
    OpenSetHit (algebraMap K ((i : ι) → WithAbs (v i).val)) := by
  exact openSetHit_of_denseRange _
    (finitePlace_product_denseRange K v hnontrivial hpwise)

open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open Foundations.WordSubstitution

/-! ### Completion data from an arbitrary retained place family -/

noncomputable def NumberFieldPlaceFamilyPresentation.toFinitePlaceCompletionData
    {R K ι : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsDedekindDomain R] [IsFractionRing R K]
    [Module.Finite ℤ R] [Module.Free ℤ R] [Fintype ι]
    {C : FinitePlaceProfile ι K}
    (P : NumberFieldPlaceFamilyPresentation R K C) :
    FinitePlaceCompletionData C
      (∀ Q, (P.place Q).adicCompletion K) :=
  NormedRingCompletionData.toFinitePlaceCompletionData
    P.toIndexedNormedRingCompletionPresentation.toNormedRingCompletionData

theorem NumberFieldPlaceFamilyPresentation.toFinitePlaceCompletionData_embed
    {R K ι : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsDedekindDomain R] [IsFractionRing R K]
    [Module.Finite ℤ R] [Module.Free ℤ R] [Fintype ι]
    {C : FinitePlaceProfile ι K}
    (P : NumberFieldPlaceFamilyPresentation R K C) (x : K) :
    (toFinitePlaceCompletionData P).embed x =
      fun Q => NumberField.FinitePlace.embedding (P.place Q) x := by
  rfl

/-! ### Explicit factorization into the machine evaluator

The arithmetic theorem supplies density in the genuine product of retained
completed places.  This structure records the remaining semantic transport
into the chosen adelic representation, together with its exact factorization;
it is not a density flag. -/
structure FinitePlaceAdelicFactorization
    {K ι A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F)
    (v : ι → NumberField.FinitePlace K) where
  nontrivial : ∀ i, (v i).val.IsNontrivial
  pairwise : Pairwise fun i j => ¬(v i).val.IsEquiv (v j).val
  transport :
    ((i : ι) → (v i).maximalIdeal.adicCompletion K) → (A × F)
  transport_continuous : Continuous transport
  transport_open_hit : OpenSetHit transport
  factorization : ∀ x,
    transport (algebraMap K
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) x) =
      D.adelicEval x

noncomputable def FinitePlaceAdelicFactorization.toOpenApproximation
    {K ι A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C K A F}
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicFactorization D v) :
    SourceAdelicOpenApproximation D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) where
  source := algebraMap K
    ((i : ι) → (v i).maximalIdeal.adicCompletion K)
  source_dense := finitePlace_completion_product_denseRange
    K v P.nontrivial P.pairwise
  evaluator := P.transport
  evaluator_continuous := P.transport_continuous
  evaluator_open_hit := P.transport_open_hit
  factorization := P.factorization

noncomputable def FinitePlaceAdelicFactorization.toOpenApproximation_of_surjective
    {K ι A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C K A F}
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicFactorization D v)
    (hsurjective : Function.Surjective P.transport) :
    SourceAdelicOpenApproximation D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) :=
  { P.toOpenApproximation with
    evaluator_open_hit :=
      openSetHit_of_surjective_continuous P.transport hsurjective
        P.transport_continuous }

noncomputable def UniversalNonUnitMachine.ofFinitePlaceFactorization
    {K ι A F Vertex Edge : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    {v : ι → NumberField.FinitePlace K}
    (D : AdelicExtensionData C K A F) (X : Type*)
    [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (P : FinitePlaceAdelicFactorization D v)
    (T : UniversalFiniteCutCertificate D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) X :=
  UniversalNonUnitMachine.ofOpenApproximation D _ X archAction H
    P.toOpenApproximation T

theorem FinitePlaceAdelicFactorization.adelicEval_openSetHit
    {K ι A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C K A F}
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicFactorization D v) :
    OpenSetHit D.adelicEval :=
  D.openSetHit_adelicEval_of_source_approximation
    P.toOpenApproximation.toSourceApproximation

theorem FinitePlaceAdelicFactorization.quotientMap_denseRange
    {K ι A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C K A F}
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicFactorization D v) :
    DenseRange D.quotientMap :=
  D.denseRange_quotientMap_of_source_approximation
    P.toOpenApproximation.toSourceApproximation

structure FinitePlaceAdelicSourceFactorization
    {K ι G A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F)
    (v : ι → NumberField.FinitePlace K) where
  nontrivial : ∀ i, (v i).val.IsNontrivial
  pairwise : Pairwise fun i j => ¬(v i).val.IsEquiv (v j).val
  sourceMap : G → K
  sourceMap_dense : DenseRange sourceMap
  diagonal :
    ((i : ι) → (v i).maximalIdeal.adicCompletion K) → (A × F)
  algebraMap_continuous : Continuous
    (algebraMap K
      ((i : ι) → (v i).maximalIdeal.adicCompletion K))
  diagonal_continuous : Continuous
    (fun x => diagonal (algebraMap K
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) x))
  diagonal_continuous_full : Continuous diagonal
  diagonal_open_hit : OpenSetHit diagonal
  factorization : ∀ g,
    diagonal (algebraMap K
      ((i : ι) → (v i).maximalIdeal.adicCompletion K)
      (sourceMap g)) =
      D.adelicEval g

noncomputable def FinitePlaceAdelicSourceFactorization.toOpenApproximation
    {K ι G A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicSourceFactorization D v) :
    SourceAdelicOpenApproximation D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) where
  source := fun g =>
    algebraMap K
      ((i : ι) → (v i).maximalIdeal.adicCompletion K)
      (P.sourceMap g)
  source_dense :=
    (finitePlace_completion_product_denseRange
      K v P.nontrivial P.pairwise).comp
      P.sourceMap_dense P.algebraMap_continuous
  evaluator := P.diagonal
  evaluator_continuous := by
    exact P.diagonal_continuous_full
  evaluator_open_hit := P.diagonal_open_hit
  factorization := P.factorization

noncomputable def FinitePlaceAdelicSourceFactorization.toOpenApproximation_of_surjective
    {K ι G A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicSourceFactorization D v)
    (hsurjective : Function.Surjective P.diagonal) :
    SourceAdelicOpenApproximation D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) :=
  { P.toOpenApproximation with
    evaluator_open_hit :=
      openSetHit_of_surjective_continuous P.diagonal hsurjective
        P.diagonal_continuous_full }

noncomputable def UniversalNonUnitMachine.ofFinitePlaceSourceFactorization
    {K ι G A F Vertex Edge : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (X : Type*)
    [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicSourceFactorization D v)
    (T : UniversalFiniteCutCertificate D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) X :=
  UniversalNonUnitMachine.ofOpenApproximation D _ X archAction H
    P.toOpenApproximation T

noncomputable def UniversalNonUnitMachine.ofFinitePlaceSourceSurjectiveFactorization
    {K ι G A F Vertex Edge : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) (X : Type*)
    [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicSourceFactorization D v)
    (hsurjective : Function.Surjective P.diagonal)
    (T : UniversalFiniteCutCertificate D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) X :=
  UniversalNonUnitMachine.ofOpenApproximation D _ X archAction H
    (P.toOpenApproximation_of_surjective hsurjective) T

open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open Foundations.Substitutions.Geometry.StableAffineRealization
open Foundations.FiniteAdelicCarrier.Executable

structure QPowerBasisAdelicTransport
    {K ι A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F)
    (P : QPowerBasisSourcePresentation (K := K) R)
    (v : ι → NumberField.FinitePlace K) where
  nontrivial : ∀ i, (v i).val.IsNontrivial
  pairwise : Pairwise fun i j => ¬(v i).val.IsEquiv (v j).val
  diagonal :
    ((i : ι) → (v i).maximalIdeal.adicCompletion K) → (A × F)
  algebraMap_continuous : Continuous
    (algebraMap K
      ((i : ι) → (v i).maximalIdeal.adicCompletion K))
  diagonal_continuous : Continuous
    (fun x => diagonal (algebraMap K
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) x))
  diagonal_continuous_full : Continuous diagonal
  diagonal_open_hit : OpenSetHit diagonal
  factorization : ∀ q,
    diagonal (algebraMap K
      ((i : ι) → (v i).maximalIdeal.adicCompletion K)
      (P.coordinate q)) =
      D.adelicEval q

def QPowerBasisAdelicTransport.toSourceFactorization
    {K ι A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F}
    {P : QPowerBasisSourcePresentation (K := K) R}
    {v : ι → NumberField.FinitePlace K}
    (T : QPowerBasisAdelicTransport R D P v) :
    FinitePlaceAdelicSourceFactorization D v where
  nontrivial := T.nontrivial
  pairwise := T.pairwise
  sourceMap := P.coordinate
  sourceMap_dense := P.coordinate_dense
  diagonal := T.diagonal
  algebraMap_continuous := T.algebraMap_continuous
  diagonal_continuous := T.diagonal_continuous
  diagonal_continuous_full := T.diagonal_continuous_full
  diagonal_open_hit := T.diagonal_open_hit
  factorization := T.factorization

noncomputable def UniversalNonUnitMachine.ofQPowerBasisTransport
    {R K ι A F Vertex Edge : Type*}
    [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F)
    (P : QPowerBasisSourcePresentation (K := K) R)
    {v : ι → NumberField.FinitePlace K}
    (T : QPowerBasisAdelicTransport R D P v)
    (X : Type*) [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (cut : UniversalFiniteCutCertificate D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) X :=
  UniversalNonUnitMachine.ofFinitePlaceSourceFactorization
    D X archAction H T.toSourceFactorization cut

noncomputable def UniversalNonUnitMachine.ofQPowerBasisTransportSurjective
    {R K ι A F Vertex Edge : Type*}
    [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F)
    (P : QPowerBasisSourcePresentation (K := K) R)
    {v : ι → NumberField.FinitePlace K}
    (T : QPowerBasisAdelicTransport R D P v)
    (hsurjective : Function.Surjective T.diagonal)
    (X : Type*) [Nonempty X]
    (archAction : StableAction A)
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (cut : UniversalFiniteCutCertificate D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) X :=
  UniversalNonUnitMachine.ofOpenApproximation D _ X archAction H
    (T.toSourceFactorization.toOpenApproximation_of_surjective hsurjective)
    cut

def universalKPrefixLabel
    {K B : Type*} [CommRing K] [Fintype B] [DecidableEq B]
    {σ : Substitution B} (weight : B → K) (e : UniversalPrefixEdge σ) : K :=
  ∑ b : B, ((e.prefix σ).count b : K) * weight b

def universalQPrefixLabel
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B} (weight : B → ℚ)
    (e : UniversalPrefixEdge σ) : ℚ :=
  ∑ b : B, ((e.prefix σ).count b : ℚ) * weight b

structure QPrefixSemanticTransport
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (D : AdelicExtensionData C K A F) where
  qToK : ℚ →+* K
  qBeta : ℚ
  beta_eq : qToK qBeta = C.beta
  qWeight : B → ℚ
  semanticWeight : B → K
  weight_eq : ∀ b, semanticWeight b = qToK (qWeight b)

theorem QPrefixSemanticTransport.semanticLabel_eq_map
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    {σ : Substitution B} {D : AdelicExtensionData C K A F}
    (T : QPrefixSemanticTransport σ D)
    (e : UniversalPrefixEdge σ) :
    universalKPrefixLabel T.semanticWeight e =
      T.qToK (universalQPrefixLabel T.qWeight e) := by
  simp [universalKPrefixLabel, universalQPrefixLabel, T.weight_eq,
    map_sum, map_mul]

def universalKPrefixAdelicEdgeSystem
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K A F) :
    AdelicEdgeSystem (A := A) (F := F)
      (Vertex := B) (Edge := UniversalPrefixEdge σ) where
  source := UniversalPrefixEdge.source
  target := UniversalPrefixEdge.target σ
  archTranslation := fun e =>
    D.arch.stableEval (universalKPrefixLabel weight e)
  finiteTranslation := fun e =>
    D.finiteEval (universalKPrefixLabel weight e)

def universalKPrefixAdelicEdgeCompatibility
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K A F) :
    AdelicEdgeEvaluatorCompatibility D
      (universalKPrefixAdelicEdgeSystem σ weight D) where
  sourceLabel := universalKPrefixLabel weight
  arch_translation_eq := by intro e; rfl
  finite_translation_eq := by intro e; rfl

theorem universalKPrefixEdge_translation_eq_adelicEval
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K A F)
    (e : UniversalPrefixEdge σ) :
    ((universalKPrefixAdelicEdgeSystem σ weight D).archTranslation e,
      (universalKPrefixAdelicEdgeSystem σ weight D).finiteTranslation e) =
      D.adelicEval (universalKPrefixLabel weight e) := by
  exact (universalKPrefixAdelicEdgeCompatibility σ weight D)
    |>.translation_eq_adelicEval e

noncomputable def UniversalNonUnitMachine.ofKPrefixFiniteCut
    {K ι B A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [Fintype B] [DecidableEq B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F) (σ : Substitution B)
    (weight : B → K) (X : Type*) [Nonempty X]
    (archAction : StableAction A)
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicFactorization D v)
    (T : UniversalFiniteCutCertificate D archAction
      (universalKPrefixAdelicEdgeSystem σ weight D)) :
    UniversalNonUnitMachine (Vertex := B)
      (Edge := UniversalPrefixEdge σ) D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) X :=
  UniversalNonUnitMachine.ofFinitePlaceFactorization D X archAction
    (universalKPrefixAdelicEdgeSystem σ weight D) P T

noncomputable def UniversalNonUnitMachine.ofKPrefixFiniteCutSurjective
    {K ι B A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [Fintype B] [DecidableEq B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C K A F) (σ : Substitution B)
    (weight : B → K) (X : Type*) [Nonempty X]
    (archAction : StableAction A)
    {v : ι → NumberField.FinitePlace K}
    (P : FinitePlaceAdelicFactorization D v)
    (hsurjective : Function.Surjective P.transport)
    (T : UniversalFiniteCutCertificate D archAction
      (universalKPrefixAdelicEdgeSystem σ weight D)) :
    UniversalNonUnitMachine (Vertex := B)
      (Edge := UniversalPrefixEdge σ) D
      ((i : ι) → (v i).maximalIdeal.adicCompletion K) X :=
  UniversalNonUnitMachine.ofOpenApproximation D _ X archAction
    (universalKPrefixAdelicEdgeSystem σ weight D)
    (P.toOpenApproximation_of_surjective hsurjective) T

end PisotNumberFieldApproximation
end Foundations.NumberTheory
