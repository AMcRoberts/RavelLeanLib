import Mathlib
import Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
import Foundations.FiniteAdelicCarrier.FinitePlaceProfile
import Foundations.Substitutions.Geometry.StableAffineRealization
import Foundations.Substitutions.Geometry.AdelicExtension
import Foundations.NumberTheory.PisotNumberFieldApproximation
open Foundations
open Foundations.FiniteAdelicCarrier
open Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open Foundations.Substitutions.Geometry.StableAffineRealization
open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData
open Foundations.NumberTheory.PisotNumberFieldApproximation

namespace Foundations.FiniteAdelicCarrier.UniversalBridge

/-!
# From finite digit words to the stable/adelic realization

For a contracting affine action, the geometric value of a finite prefix--suffix address
is the sum of its translated digits.  This file proves that this address sum agrees with
evaluating the corresponding finite `β`-word and then applying the chosen geometric
embedding.  It is the algebraic compatibility needed to pass from Dumont--Thomas style
digit normalization to the Rauzy/Minervino--Thuswaldner representation.

Family-specific facts remain explicit hypotheses: the file does not assume that an
arbitrary encoder has the required digit interpretation or intertwines multiplication by
`β`; it proves the consequences once those equations are supplied.
-/

open Foundations.Substitutions.Geometry.StableAffineRealization
open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open Foundations.NumberTheory.PisotNumberFieldApproximation
open Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
open Foundations.FiniteAdelicCarrier

def finiteAddressSum
    {E Vertex Edge : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [Fintype Edge] (S : StableAction E) (G : EdgeSystem E Vertex Edge) :
    ℕ → (ℕ → Edge) → E
    := fun n edge =>
      ∑ k ∈ Finset.range n, S.iterate k (G.translation (edge k))

theorem finiteAddressSum_eq_sum_range
    {E Vertex Edge : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [Fintype Edge] (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (n : ℕ) (edge : ℕ → Edge) :
    finiteAddressSum S G n edge =
      ∑ k ∈ Finset.range n, S.iterate k (G.translation (edge k)) := rfl

def wordAdelicSum
    {Digit K E : Type*} [Semiring K]
    [NormedAddCommGroup E] [CompleteSpace E]
    (S : StableAction E) (wordEval : K →+ E)
    (beta : K) (digit : Digit → K) : List Digit → E
  | [] => 0
  | d :: ds => wordEval (digit d) +
      S.action (wordAdelicSum S wordEval beta digit ds)

theorem wordAdelicSum_eq_wordEval
    {Digit K E : Type*} [Semiring K]
    [NormedAddCommGroup E] [CompleteSpace E]
    (S : StableAction E) (wordEval : K →+ E)
    (beta : K) (digit : Digit → K)
    (hintertwines : ∀ q,
      S.action (wordEval q) = wordEval (beta * q))
    (word : List Digit) :
    wordAdelicSum S wordEval beta digit word =
      wordEval (finiteWordEval beta digit word) := by
  induction word with
  | nil => simp [wordAdelicSum, finiteWordEval]
  | cons d ds ih =>
      simp only [wordAdelicSum, finiteWordEval_cons, ih]
      rw [hintertwines]
      rw [← map_add]

open Foundations.WordSubstitution

theorem add_sum_range_shift_succ
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    f 0 + (∑ k ∈ Finset.range n, f (k + 1)) =
      ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [← add_assoc, ih]

theorem finiteAddressSum_wordMap_eq_wordAdelicSum
    {Digit K E Vertex Edge : Type*} [Semiring K] [Inhabited Digit]
    [NormedAddCommGroup E] [CompleteSpace E] [Fintype Edge]
    [Inhabited Edge]
    (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (wordEval : K →+ E) (beta : K) (digit : Digit → K)
    (edgeOf : Digit → Edge)
    (htranslation : ∀ d,
      G.translation (edgeOf d) = wordEval (digit d))
    (word : List Digit) :
    finiteAddressSum S G word.length
        (fun k => edgeOf (word.getD k default)) =
      wordAdelicSum S wordEval beta digit word := by
  induction word with
  | nil => simp [finiteAddressSum, wordAdelicSum]
  | cons d ds ih =>
      let f : ℕ → E := fun k =>
        S.iterate k
          (G.translation (edgeOf ((d :: ds).getD k default)))
      have htail :
          (∑ k ∈ Finset.range ds.length, f (k + 1)) =
            S.action (finiteAddressSum S G ds.length
              (fun k => edgeOf (ds.getD k default))) := by
        change
          (∑ k ∈ Finset.range ds.length,
            S.iterate (k + 1)
              (G.translation (edgeOf (ds.getD k default)))) =
            S.action (∑ k ∈ Finset.range ds.length,
              S.iterate k (G.translation (edgeOf (ds.getD k default))))
        rw [map_sum]
        simp_rw [StableAction.iterate_succ]
      simp only [List.length_cons, finiteAddressSum, wordAdelicSum]
      rw [← add_sum_range_shift_succ
        (fun k => S.iterate k
          (G.translation (edgeOf ((d :: ds).getD k default)))) ds.length]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have htail' :
          (∑ k ∈ Finset.range ds.length,
            S.iterate (k + 1)
              (G.translation (edgeOf (ds.getD k default)))) =
            S.action (finiteAddressSum S G ds.length
              (fun k => edgeOf (ds.getD k default))) := by
        simpa [f, List.getD_cons_succ] using htail
      rw [htail', ih]
      rw [htranslation d]
      simp

theorem finiteAddressSum_address_eq_wordAdelicSum
    {Digit K E Vertex Edge : Type*} [Semiring K]
    [NormedAddCommGroup E] [CompleteSpace E] [Fintype Edge]
    [Inhabited Digit] [Inhabited Edge]
    (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (wordEval : K →+ E) (beta : K) (digit : Digit → K)
    (addressEdge : List Digit → ℕ → Edge)
    (edgeOf : Digit → Edge)
    (haddress : ∀ w k,
      addressEdge w k = edgeOf (w.getD k default))
    (htranslation : ∀ d,
      G.translation (edgeOf d) = wordEval (digit d))
    (word : List Digit) :
    finiteAddressSum S G word.length
        (fun k => addressEdge word k) =
      wordAdelicSum S wordEval beta digit word := by
  calc
    finiteAddressSum S G word.length
        (fun k => addressEdge word k) =
        finiteAddressSum S G word.length
          (fun k => edgeOf (word.getD k default)) := by
            unfold finiteAddressSum
            apply Finset.sum_congr rfl
            intro k hk
            change S.iterate k (G.translation (addressEdge word k)) = _
            rw [haddress word k]
    _ = wordAdelicSum S wordEval beta digit word :=
      finiteAddressSum_wordMap_eq_wordAdelicSum
        S G wordEval beta digit edgeOf htranslation word

theorem universalPrefix_address_factorization
    {K ι B U F Vertex Edge : Type*}
    [Field K] [Fintype ι] [Fintype B] [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K U F)
    (archAction : StableAction U)
    (word : List (UniversalPrefixEdge σ))
    (defaultEdge : UniversalPrefixEdge σ)
    (addressEdge : ℕ → UniversalPrefixEdge σ)
    (haddress : ∀ k,
      addressEdge k = word.getD k defaultEdge) :
    finiteAddressSum
        (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem
        word.length addressEdge =
      wordAdelicSum
        (D.adelicStableAction archAction)
        D.adelicEval.toAddMonoidHom C.beta
        (universalKPrefixLabel weight) word := by
  letI : Inhabited (UniversalPrefixEdge σ) := ⟨defaultEdge⟩
  let H := universalKPrefixAdelicEdgeSystem σ weight D
  calc
    finiteAddressSum
        (D.adelicStableAction archAction)
        H.toEdgeSystem
        word.length addressEdge =
      finiteAddressSum
        (D.adelicStableAction archAction)
        H.toEdgeSystem
        word.length (fun k => word.getD k defaultEdge) := by
          unfold finiteAddressSum
          apply Finset.sum_congr rfl
          intro k hk
          change (D.adelicStableAction archAction).iterate k
            (H.toEdgeSystem.translation (addressEdge k)) = _
          rw [haddress k]
    _ = wordAdelicSum
        (D.adelicStableAction archAction)
        D.adelicEval.toAddMonoidHom C.beta
        (universalKPrefixLabel weight) word := by
          apply finiteAddressSum_wordMap_eq_wordAdelicSum
            (D.adelicStableAction archAction)
            H.toEdgeSystem
            D.adelicEval.toAddMonoidHom C.beta
            (universalKPrefixLabel weight) id
          intro e
          exact universalKPrefixEdge_translation_eq_adelicEval σ weight D e

theorem universalPrefix_address_factorization_eq_eval
    {K ι B U F Vertex Edge : Type*}
    [Field K] [Fintype ι] [Fintype B] [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K U F)
    (archAction : StableAction U)
    (word : List (UniversalPrefixEdge σ))
    (defaultEdge : UniversalPrefixEdge σ)
    (addressEdge : ℕ → UniversalPrefixEdge σ)
    (haddress : ∀ k,
      addressEdge k = word.getD k defaultEdge)
    (hintertwines : ∀ q,
      (D.adelicStableAction archAction).action (D.adelicEval q) =
        D.adelicEval (C.beta * q)) :
    finiteAddressSum
        (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem
        word.length addressEdge =
      D.adelicEval.toAddMonoidHom
        (finiteWordEval C.beta (universalKPrefixLabel weight) word) := by
  calc
    finiteAddressSum
        (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem
        word.length addressEdge =
      wordAdelicSum
        (D.adelicStableAction archAction)
        D.adelicEval.toAddMonoidHom C.beta
        (universalKPrefixLabel weight) word :=
      universalPrefix_address_factorization
        (K := K) (ι := ι) (B := B) (U := U) (F := F)
        (Vertex := B) (Edge := UniversalPrefixEdge σ)
        (C := C) σ weight D archAction word defaultEdge addressEdge haddress
    _ = D.adelicEval.toAddMonoidHom
        (finiteWordEval C.beta (universalKPrefixLabel weight) word) :=
      wordAdelicSum_eq_wordEval
        (D.adelicStableAction archAction) D.adelicEval.toAddMonoidHom
        C.beta (universalKPrefixLabel weight) hintertwines word

theorem universalPrefix_address_factorization_eq_eval_of_betaIntertwining
    {K ι B U F Vertex Edge : Type*}
    [Field K] [Fintype ι] [Fintype B] [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K U F)
    (archAction : StableAction U)
    (word : List (UniversalPrefixEdge σ))
    (defaultEdge : UniversalPrefixEdge σ)
    (addressEdge : ℕ → UniversalPrefixEdge σ)
    (haddress : ∀ k,
      addressEdge k = word.getD k defaultEdge)
    (harch : ∀ q,
      D.arch.stableEval (q * C.beta) =
        archAction.action (D.arch.stableEval q))
    (hfinite : ∀ q,
      D.finiteEval (q * C.beta) =
        D.finiteCompletion.betaAction.action (D.finiteEval q)) :
    finiteAddressSum
        (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem
        word.length addressEdge =
      D.adelicEval.toAddMonoidHom
        (finiteWordEval C.beta (universalKPrefixLabel weight) word) :=
  universalPrefix_address_factorization_eq_eval
    (K := K) (ι := ι) (B := B) (U := U) (F := F)
    (Vertex := B) (Edge := UniversalPrefixEdge σ) (C := C)
    σ weight D archAction word
    defaultEdge addressEdge haddress
    (fun (q : K) => by
      simpa [mul_comm] using
        (adelicStableAction_adelicEval_beta
          (K := K) (ι := ι) (A := U) (F := F) (C := C) (D := D)
          archAction harch hfinite q))

structure ComputablePrefixAdelicEdgeBridge
    {Digit K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (N : ComputableFiniteNormalizer Digit K)
    (D : AdelicExtensionData C G U F)
    (archAction : StableAction U)
    (H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)) where
  sourceDigits : G → List Digit
  sourceValue : G → K
  wordEval : K →+ (U × F)
  source_factorization : ∀ g,
    D.adelicEval g = wordEval (sourceValue g)
  source_digits_eval : ∀ g,
    finiteWordEval N.beta N.digit (sourceDigits g) = sourceValue g
  addressOf : List Digit → AddressFamily H
  cutOf : List Digit → ℕ
  cut_length : ∀ w, cutOf w = w.length
  edgeOf : Digit → Edge
  address_edge : ∀ w k,
    (addressOf w).2.edge k = edgeOf (w.getD k default)
  edge_translation : ∀ d,
    H.toEdgeSystem.translation (edgeOf d) = wordEval (N.digit d)
  action_intertwines : ∀ q,
    (D.adelicStableAction archAction).action (wordEval q) =
      wordEval (N.beta * q)
  tail_zero : ∀ g j,
    H.toEdgeSystem.translation
      ((addressOf (N.normalize (sourceDigits g))).2.edge
        (j + cutOf (N.normalize (sourceDigits g)))) = 0
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

structure ComputablePrefixAdelicBridge
    {Digit K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (N : ComputableFiniteNormalizer Digit K)
    (D : AdelicExtensionData C G U F)
    (archAction : StableAction U)
    (H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)) where
  sourceDigits : G → List Digit
  addressOf : List Digit →
    AddressFamily H
  cutOf : List Digit → ℕ
  prefix_eq : ∀ g,
    D.adelicEval g =
      ∑ k ∈ Finset.range (cutOf (N.normalize (sourceDigits g))),
        (D.adelicStableAction archAction).iterate k
          (H.toEdgeSystem.translation
            ((addressOf (N.normalize (sourceDigits g))).2.edge k))
  tail_zero : ∀ g j,
    H.toEdgeSystem.translation
      ((addressOf (N.normalize (sourceDigits g))).2.edge
        (j + cutOf (N.normalize (sourceDigits g)))) = 0
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

structure ComputablePrefixAdelicSemanticBridge
    {Digit K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (N : ComputableFiniteNormalizer Digit K)
    (D : AdelicExtensionData C G U F)
    (archAction : StableAction U)
    (H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)) where
  sourceDigits : G → List Digit
  sourceValue : G → K
  wordEval : K →+ (U × F)
  source_factorization : ∀ g,
    D.adelicEval g = wordEval (sourceValue g)
  source_digits_eval : ∀ g,
    finiteWordEval N.beta N.digit (sourceDigits g) = sourceValue g
  addressOf : List Digit → AddressFamily H
  cutOf : List Digit → ℕ
  prefix_factorization : ∀ w,
    wordEval (finiteWordEval N.beta N.digit w) =
      finiteAddressSum (D.adelicStableAction archAction)
        H.toEdgeSystem (cutOf w) (fun k => (addressOf w).2.edge k)
  tail_zero : ∀ g j,
    H.toEdgeSystem.translation
      ((addressOf (N.normalize (sourceDigits g))).2.edge
        (j + cutOf (N.normalize (sourceDigits g)))) = 0
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

def ComputablePrefixAdelicEdgeBridge.toSemanticBridge
    {Digit K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (B : ComputablePrefixAdelicEdgeBridge N D archAction H) :
    ComputablePrefixAdelicSemanticBridge N D archAction H where
  sourceDigits := B.sourceDigits
  sourceValue := B.sourceValue
  wordEval := B.wordEval
  source_factorization := B.source_factorization
  source_digits_eval := B.source_digits_eval
  addressOf := B.addressOf
  cutOf := B.cutOf
  prefix_factorization := by
    intro w
    rw [← wordAdelicSum_eq_wordEval
      (D.adelicStableAction archAction) B.wordEval N.beta N.digit
      B.action_intertwines w, B.cut_length w]
    exact (finiteAddressSum_address_eq_wordAdelicSum
      (D.adelicStableAction archAction) H.toEdgeSystem B.wordEval
      N.beta N.digit (fun w k => (B.addressOf w).2.edge k)
      B.edgeOf B.address_edge B.edge_translation w).symm
  tail_zero := B.tail_zero
  lattice_invariant := B.lattice_invariant

def ComputablePrefixAdelicSemanticBridge.toPrefixBridge
    {Digit K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (S : ComputablePrefixAdelicSemanticBridge N D archAction H) :
    ComputablePrefixAdelicBridge N D archAction H where
  sourceDigits := S.sourceDigits
  addressOf := S.addressOf
  cutOf := S.cutOf
  prefix_eq := by
    intro g
    calc
      D.adelicEval g = S.wordEval (S.sourceValue g) :=
        S.source_factorization g
      _ = S.wordEval
          (finiteWordEval N.beta N.digit (S.sourceDigits g)) := by
        rw [S.source_digits_eval g]
      _ = S.wordEval (finiteWordEval N.beta N.digit
          (N.normalize (S.sourceDigits g))) := by
        rw [N.normalize_preserves]
      _ = finiteAddressSum (D.adelicStableAction archAction)
          H.toEdgeSystem
          (S.cutOf (N.normalize (S.sourceDigits g)))
          (fun k =>
            (S.addressOf (N.normalize (S.sourceDigits g))).2.edge k) :=
        S.prefix_factorization _
  tail_zero := S.tail_zero
  lattice_invariant := S.lattice_invariant

def ComputablePrefixAdelicBridge.toWitness
    {Digit K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (B : ComputablePrefixAdelicBridge N D archAction H) :
    UniversalExactFinitePrefixWitness D archAction H where
  address := fun g => B.addressOf (N.normalize (B.sourceDigits g))
  cut := fun g => B.cutOf (N.normalize (B.sourceDigits g))
  prefix_eq := B.prefix_eq
  tail_zero := B.tail_zero
  lattice_invariant := B.lattice_invariant

def ComputablePrefixAdelicBridge.toMachine
    {Digit K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (B : ComputablePrefixAdelicBridge N D archAction H)
    (P : D.SourceAdelicApproximation L) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  UniversalNonUnitMachine.ofExactFinitePrefixWitness D L X archAction H P
    B.toWitness

def ComputablePrefixAdelicSemanticBridge.toMachine
    {Digit K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (S : ComputablePrefixAdelicSemanticBridge N D archAction H)
    (P : D.SourceAdelicApproximation L) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  (S.toPrefixBridge).toMachine P

def ComputablePrefixAdelicEdgeBridge.toMachine
    {Digit K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (B : ComputablePrefixAdelicEdgeBridge N D archAction H)
    (P : D.SourceAdelicApproximation L) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  (B.toSemanticBridge).toMachine P

theorem ComputablePrefixAdelicEdgeBridge.cover
    {Digit K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (B : ComputablePrefixAdelicEdgeBridge N D archAction H)
    (P : D.SourceAdelicApproximation L) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  exact (B.toMachine (X := X) P).cover

theorem ComputablePrefixAdelicSemanticBridge.cover
    {Digit K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (S : ComputablePrefixAdelicSemanticBridge N D archAction H)
    (P : D.SourceAdelicApproximation L) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  exact (S.toMachine (X := X) P).cover


end Foundations.FiniteAdelicCarrier.UniversalBridge
