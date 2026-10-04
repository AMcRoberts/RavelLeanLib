import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics.InfiniteStrand
import Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
import Foundations.FiniteAdelicCarrier.FiniteStateNormalization
import Foundations.FiniteAdelicCarrier.UniversalBridge
import Foundations.FiniteAdelicCarrier.FinitePlaceProfile
import Foundations.Substitutions.Geometry.StableAffineRealization
import Foundations.Substitutions.Geometry.AdelicExtension
import Foundations.NumberTheory.PisotNumberFieldApproximation
open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
open Foundations.FiniteAdelicCarrier.FiniteStateNormalization
open Foundations.FiniteAdelicCarrier.UniversalBridge
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open Foundations.Substitutions.Geometry.StableAffineRealization
open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData
open Foundations.NumberTheory.PisotNumberFieldApproximation
open Polynomial
open scoped BigOperators

namespace Foundations.Substitutions.Dynamics.UniversalPathLanguage

/-!
# Prefix--suffix path language

A finite substitution address is represented by compatible prefix--suffix occurrence
edges; an infinite address is an infinite compatible continuation of the same data.  This
is the standard prefix--suffix automaton language used in the Rauzy/Canterini--Siegel
geometric representation.  The definitions below connect that symbolic path language to
the exact finite-word and adelic realization layers.
-/

structure UniversalPrefixPathWord
    {B : Type*} [Fintype B]
    (σ : Substitution B) where
  word : List (UniversalPrefixEdge σ)
  defaultEdge : UniversalPrefixEdge σ
  start : B
  source_zero :
    (word.getD 0 defaultEdge).source = start
  compatible : ∀ n,
    (word.getD n defaultEdge).target σ =
      (word.getD (n + 1) defaultEdge).source

def UniversalOccurrencePath.toPrefixPathWord
    {B : Type*} [Fintype B] {σ : Substitution B}
    (p : UniversalOccurrencePath σ) : UniversalPrefixPathWord σ where
  word := p.occurrences.map UniversalOccurrenceEntry.edge
  defaultEdge := UniversalOccurrenceEntry.edge p.defaultOccurrence
  start := p.start
  source_zero := by
    simpa using p.source_zero
  compatible := by
    intro n
    simpa using p.compatible n

def UniversalPrefixPathWord.toAddress
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K A F)
    (p : UniversalPrefixPathWord σ) :
    AddressFamily (universalKPrefixAdelicEdgeSystem σ weight D) :=
  finiteWordAddress
    (universalKPrefixAdelicEdgeSystem σ weight D)
    p.word p.defaultEdge p.start p.source_zero p.compatible

theorem UniversalPrefixPathWord.toAddress_edge
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K A F)
    (p : UniversalPrefixPathWord σ) (n : ℕ) :
    (p.toAddress σ weight D).2.edge n =
      p.word.getD n p.defaultEdge := by
  exact finiteWordAddress_edge
    (universalKPrefixAdelicEdgeSystem σ weight D)
    p.word p.defaultEdge p.start p.source_zero p.compatible n

theorem UniversalPrefixPathWord.toAddress_tail_zero
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K A F)
    (p : UniversalPrefixPathWord σ)
    (hzero :
      (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
        p.defaultEdge = 0)
    (j : ℕ) :
    (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
      ((p.toAddress σ weight D).2.edge (j + p.word.length)) = 0 := by
  exact finiteWordAddress_tail_zero
    (universalKPrefixAdelicEdgeSystem σ weight D)
    p.word p.defaultEdge p.start p.source_zero p.compatible hzero j

/-! Infinite compatible paths are the general tail representation.  The finite
`UniversalPrefixPathWord` adapter above is retained for finite-prefix examples;
the universal non-unit route uses this object and never pads a path by a
default self-loop. -/

structure UniversalInfinitePrefixPath
    {B : Type*} [Fintype B]
    (σ : Substitution B) where
  edge : ℕ → UniversalPrefixEdge σ
  start : B
  source_zero : (edge 0).source = start
  compatible : ∀ n, (edge n).target σ = (edge (n + 1)).source

structure UniversalSubstitutionSuccessor
    {B : Type*} [Fintype B]
    (σ : Substitution B) where
  edge : B → UniversalPrefixEdge σ
  edge_source : ∀ b, (edge b).source = b
  next : B → B
  edge_target : ∀ b, (edge b).target σ = next b

def UniversalSubstitutionSuccessor.fromOccurrence
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B}
    (defaultEdge : UniversalPrefixEdge σ)
    (next : B → B)
    (hocc : ∀ b, next b ∈ σ b) :
    UniversalSubstitutionSuccessor σ where
  edge := fun b =>
    match UniversalOccurrenceWitness.first? (next b) b with
    | some o => UniversalPrefixEdge.ofOccurrence o
    | none => defaultEdge
  edge_source := by
    intro b
    obtain ⟨o, ho⟩ :=
      UniversalOccurrenceWitness.first?_some_of_mem (hocc b)
    simp [ho]
  next := next
  edge_target := by
    intro b
    obtain ⟨o, ho⟩ :=
      UniversalOccurrenceWitness.first?_some_of_mem (hocc b)
    rw [ho]
    exact UniversalPrefixEdge.target_ofOccurrence o

def UniversalSubstitutionSuccessor.fromFirstLetter
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B}
    (h : NonErasing σ)
    (defaultEdge : UniversalPrefixEdge σ) :
    UniversalSubstitutionSuccessor σ :=
  UniversalSubstitutionSuccessor.fromOccurrence defaultEdge
    (firstLetter σ h) (firstLetter_mem_image σ h)

def UniversalSubstitutionSuccessor.orbit
    {B : Type*} [Fintype B]
    {σ : Substitution B}
    (S : UniversalSubstitutionSuccessor σ) (start : B) : ℕ → B
  | 0 => start
  | n + 1 => S.next (S.orbit start n)

def UniversalSubstitutionSuccessor.path
    {B : Type*} [Fintype B]
    {σ : Substitution B}
    (S : UniversalSubstitutionSuccessor σ) (start : B) :
    UniversalInfinitePrefixPath σ where
  edge := fun n => S.edge (S.orbit start n)
  start := start
  source_zero := by
    simpa [UniversalSubstitutionSuccessor.orbit] using S.edge_source start
  compatible := by
    intro n
    rw [S.edge_target]
    simpa [UniversalSubstitutionSuccessor.orbit] using
      (S.edge_source (S.orbit start (n + 1))).symm

def UniversalInfinitePrefixPath.toAddress
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K A F)
    (p : UniversalInfinitePrefixPath σ) :
    AddressFamily (universalKPrefixAdelicEdgeSystem σ weight D) :=
  ⟨p.start, {
    edge := p.edge
    source_zero := p.source_zero
    compatible := p.compatible
  }⟩

@[simp] theorem UniversalInfinitePrefixPath.toAddress_edge
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K A F)
    (p : UniversalInfinitePrefixPath σ) (n : ℕ) :
    (p.toAddress σ weight D).2.edge n = p.edge n := rfl

theorem UniversalInfinitePrefixPath.prefix_factorization
    {K ι B U F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K U F)
    (archAction : StableAction U)
    (p : UniversalInfinitePrefixPath σ) (n : ℕ)
    (harch : ∀ q,
      D.arch.stableEval (q * C.beta) =
        archAction.action (D.arch.stableEval q))
    (hfinite : ∀ q,
      D.finiteEval (q * C.beta) =
        D.finiteCompletion.betaAction.action (D.finiteEval q)) :
    finiteAddressSum
        (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem n
        (fun k => ((List.range n).map p.edge).getD k (p.edge 0)) =
      D.adelicEval.toAddMonoidHom
        (finiteWordEval C.beta (universalKPrefixLabel weight)
          ((List.range n).map p.edge)) := by
  have haddress : ∀ k,
      ((List.range n).map p.edge).getD k (p.edge 0) =
        ((List.range n).map p.edge).getD k (p.edge 0) := by
    intro k
    rfl
  have h := universalPrefix_address_factorization_eq_eval_of_betaIntertwining
    (K := K) (ι := ι) (B := B) (U := U) (F := F)
    (Vertex := B) (Edge := UniversalPrefixEdge σ) (C := C)
    σ weight D archAction ((List.range n).map p.edge) (p.edge 0)
    (fun k => ((List.range n).map p.edge).getD k (p.edge 0))
    haddress harch hfinite
  simpa [List.length_map] using h

structure UniversalInfinitePrefixCollaredSourceWitness
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι K}
    (σ : Substitution B) (weight : B → K)
    (D : AdelicExtensionData C K A F)
    (archAction : StableAction A) where
  sourcePath : K → UniversalInfinitePrefixPath σ
  successor : K → UniversalSubstitutionSuccessor σ
  sourceStart : K → B
  sourcePath_eq_successor : ∀ q,
    sourcePath q = (successor q).path (sourceStart q)
  cut : K → ℕ
  tailSource : K → K
  tailAlgebraic : K → K
  prefix_mem : ∀ q,
    (∑ k ∈ Finset.range (cut q),
      (D.adelicStableAction archAction).iterate k
        ((universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
          ((sourcePath q).edge k))) - D.adelicEval q ∈ D.adelicLattice
  source_decomp : ∀ q,
    D.adelicEval q =
      (∑ k ∈ Finset.range (cut q),
        (D.adelicStableAction archAction).iterate k
          ((universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
            ((sourcePath q).edge k))) +
      (D.adelicStableAction archAction).iterate (cut q)
        (D.adelicEval (tailSource q))
  collar : ∀ q, C.commonCollarBound (tailAlgebraic q) ≤ cut q
  finite_tail_series : ∀ q, HasSum
    (fun j => D.finiteCompletion.betaAction.iterate j
      (D.finiteEval
        (universalKPrefixLabel weight ((sourcePath q).edge (j + cut q)))))
    (D.finiteCompletion.embed (tailAlgebraic q))
  arch_tail_mem : ∀ q,
    ((D.adelicStableAction archAction).iterate (cut q)
      (realize (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem
        (fun j => (sourcePath q).edge (j + cut q)))).1 ∈ D.arch.lattice
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

structure UniversalInfiniteNormalizedCollaredSourceInput
    {ι B A F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ A F)
    (archAction : StableAction A) where
  sourcePath : ℚ → UniversalInfinitePrefixPath σ
  successor : ℚ → UniversalSubstitutionSuccessor σ
  sourceStart : ℚ → B
  sourcePath_eq_successor : ∀ q,
    sourcePath q = (successor q).path (sourceStart q)
  cut : ℚ → ℕ
  tailSource : ℚ → ℚ
  tailAlgebraic : ℚ → ℚ
  sourceDigits : ℚ → List (UniversalPrefixEdge σ)
  prefixValue : ℚ → ℚ
  prefix_eq_normalized : ∀ q,
    (List.range (cut q)).map (sourcePath q).edge =
      N.normalize (sourceDigits q)
  source_digits_eval : ∀ q,
    finiteWordEval N.beta N.digit (sourceDigits q) = prefixValue q
  beta_eq : N.beta = C.beta
  digit_eq_label : ∀ e,
    N.digit e = universalKPrefixLabel weight e
  prefix_residual_in_lattice : ∀ q,
    prefixValue q - q ∈ D.adelicLattice.comap D.adelicEval.toAddMonoidHom
  source_decomp_ring : ∀ q,
    q = prefixValue q +
      tailSource q * C.beta ^ (cut q)
  collar : ∀ q, C.commonCollarBound (tailAlgebraic q) ≤ cut q
  finite_tail_series : ∀ q, HasSum
    (fun j => D.finiteCompletion.betaAction.iterate j
      (D.finiteEval
        (universalKPrefixLabel weight ((sourcePath q).edge (j + cut q)))))
    (D.finiteCompletion.embed (tailAlgebraic q))
  arch_intertwines : ∀ q,
    D.arch.stableEval (q * C.beta) =
      archAction.action (D.arch.stableEval q)
  finite_intertwines : ∀ q,
    D.finiteEval (q * C.beta) =
      D.finiteCompletion.betaAction.action (D.finiteEval q)
  tail_zero_subgroup : ∀ q,
    tailSource q ∈ D.arch.zeroSubgroup
  arch_tail_series : ∀ q, HasSum
    (fun j => archAction.iterate j
      (D.arch.stableEval
        (universalKPrefixLabel weight
          ((sourcePath q).edge (j + cut q)))))
    (D.arch.stableEval (tailSource q))
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

theorem UniversalInfiniteNormalizedCollaredSourceInput.prefix_value
    {ι B A F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ A F)
    (archAction : StableAction A)
    (I : UniversalInfiniteNormalizedCollaredSourceInput
      (σ := σ) (N := N) weight D archAction)
    (q : ℚ) :
    finiteWordEval C.beta (universalKPrefixLabel weight)
      ((List.range (I.cut q)).map (I.sourcePath q).edge) = I.prefixValue q := by
  rw [I.prefix_eq_normalized q]
  have hnorm := N.normalize_preserves (I.sourceDigits q)
  have hdigit : N.digit = universalKPrefixLabel weight := by
    funext e
    exact I.digit_eq_label e
  simpa [I.beta_eq, hdigit] using hnorm.trans (I.source_digits_eval q)

def UniversalInfiniteNormalizedCollaredSourceInput.toWitness
    {ι B A F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ A F)
    (archAction : StableAction A)
    (I : UniversalInfiniteNormalizedCollaredSourceInput
      (σ := σ) (N := N) weight D archAction) :
  UniversalInfinitePrefixCollaredSourceWitness σ weight D archAction where
  sourcePath := I.sourcePath
  successor := I.successor
  sourceStart := I.sourceStart
  sourcePath_eq_successor := I.sourcePath_eq_successor
  cut := I.cut
  tailSource := I.tailSource
  tailAlgebraic := I.tailAlgebraic
  prefix_mem := by
    intro q
    have hvalue := I.prefix_value weight D archAction q
    have hfactor := UniversalInfinitePrefixPath.prefix_factorization
      σ weight D archAction (I.sourcePath q) (I.cut q)
      I.arch_intertwines I.finite_intertwines
    have hsum :
        (∑ k ∈ Finset.range (I.cut q),
          (D.adelicStableAction archAction).iterate k
            ((universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
              ((I.sourcePath q).edge k))) =
        D.adelicEval (I.prefixValue q) := by
      rw [finiteAddressSum] at hfactor
      calc
        (∑ k ∈ Finset.range (I.cut q),
          (D.adelicStableAction archAction).iterate k
            ((universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
              ((I.sourcePath q).edge k))) =
            ∑ k ∈ Finset.range (I.cut q),
              (D.adelicStableAction archAction).iterate k
                ((universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
                  (((List.range (I.cut q)).map (I.sourcePath q).edge).getD k
                    ((I.sourcePath q).edge 0))) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hklen : k < (List.range (I.cut q)).length := by
            simpa using hk
          rw [List.getD_map, List.getD_eq_getElem _ _ hklen]
          simp
        _ = D.adelicEval.toAddMonoidHom
            (finiteWordEval C.beta (universalKPrefixLabel weight)
              ((List.range (I.cut q)).map (I.sourcePath q).edge)) := hfactor
        _ = D.adelicEval (I.prefixValue q) := by
          rw [hvalue]
          rfl
    rw [hsum]
    rw [← map_sub]
    exact I.prefix_residual_in_lattice q
  source_decomp := by
    intro q
    have hfactor := UniversalInfinitePrefixPath.prefix_factorization
      σ weight D archAction (I.sourcePath q) (I.cut q)
      I.arch_intertwines I.finite_intertwines
    have hvalue := I.prefix_value weight D archAction q
    rw [finiteAddressSum] at hfactor
    have hsum :
        (∑ k ∈ Finset.range (I.cut q),
          (D.adelicStableAction archAction).iterate k
            ((universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
              ((I.sourcePath q).edge k))) =
          D.adelicEval (I.prefixValue q) := by
      calc
        _ = ∑ k ∈ Finset.range (I.cut q),
              (D.adelicStableAction archAction).iterate k
                ((universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
                  (((List.range (I.cut q)).map (I.sourcePath q).edge).getD k
                    ((I.sourcePath q).edge 0))) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hklen : k < (List.range (I.cut q)).length := by
            simpa using hk
          rw [List.getD_map, List.getD_eq_getElem _ _ hklen]
          simp
        _ = D.adelicEval (I.prefixValue q) := by
          rw [hfactor, hvalue]
          rfl
    rw [hsum]
    exact adelicEval_decomp_of_ring_beta_pow
      (ι := ι) (A := A) (F := F) (C := C) (D := D)
      archAction I.arch_intertwines I.finite_intertwines q
      (I.prefixValue q) (I.tailSource q) (I.cut q)
      (I.source_decomp_ring q)
  collar := I.collar
  finite_tail_series := I.finite_tail_series
  arch_tail_mem := by
    intro q
    have hreal :=
      AdelicEdgeEvaluatorCompatibility.realized_tail_arch_eq_of_hasSum
        D archAction (universalKPrefixAdelicEdgeSystem σ weight D)
        (universalKPrefixAdelicEdgeCompatibility σ weight D)
        (fun j => (I.sourcePath q).edge j) (I.cut q)
        (D.arch.stableEval (I.tailSource q)) (I.arch_tail_series q)
    exact AdelicEdgeEvaluatorCompatibility.arch_tail_mem_of_zero_subgroup
      D archAction (universalKPrefixAdelicEdgeSystem σ weight D)
      (fun j => (I.sourcePath q).edge j) (I.cut q) (I.tailSource q)
      (I.tail_zero_subgroup q) hreal I.lattice_invariant
  lattice_invariant := I.lattice_invariant

def UniversalInfinitePrefixCollaredSourceWitness.toCertificate
    {ι B A F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ A F}
    {archAction : StableAction A}
    (W : UniversalInfinitePrefixCollaredSourceWitness σ weight D archAction) :
    UniversalFiniteCutCertificate D archAction
      (universalKPrefixAdelicEdgeSystem σ weight D) := by
  apply UniversalFiniteCutCertificate.ofHasSumCollaredTailGeneral
    D archAction (universalKPrefixAdelicEdgeSystem σ weight D)
    (universalKPrefixAdelicEdgeCompatibility σ weight D)
    (fun q => (W.sourcePath q).toAddress σ weight D)
    W.cut W.tailSource W.tailAlgebraic
  · intro q
    simpa [finiteAddressSum] using W.prefix_mem q
  · intro q
    simpa [finiteAddressSum] using W.source_decomp q
  · exact W.collar
  · intro q
    change HasSum
      (fun j => D.finiteCompletion.betaAction.iterate j
        (D.finiteEval
          (universalKPrefixLabel weight
            ((W.sourcePath q).edge (j + W.cut q)))))
      (D.finiteCompletion.embed (W.tailAlgebraic q))
    exact W.finite_tail_series q
  · intro q
    simpa using W.arch_tail_mem q
  · exact W.lattice_invariant

def UniversalInfinitePrefixCollaredSourceWitness.toMachine
    {ι B A F L X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ A F}
    {archAction : StableAction A}
    (W : UniversalInfinitePrefixCollaredSourceWitness σ weight D archAction)
    (P : D.SourceAdelicApproximation L) :
    UniversalNonUnitMachine (Vertex := B)
      (Edge := UniversalPrefixEdge σ) D L X :=
  UniversalNonUnitMachine.ofFiniteCut D L X archAction
    (universalKPrefixAdelicEdgeSystem σ weight D) P W.toCertificate

theorem UniversalInfinitePrefixCollaredSourceWitness.toHistoryRelation
    {ι B A F X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ A F}
    {archAction : StableAction A}
    (W : UniversalInfinitePrefixCollaredSourceWitness σ weight D archAction) :
    UniversalExpansionHistoryRelation D archAction
      (universalKPrefixAdelicEdgeSystem σ weight D) X :=
  W.toCertificate.toHistoryRelation

theorem UniversalInfinitePrefixCollaredSourceWitness.cover
    {ι B A F L X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ A F}
    {archAction : StableAction A}
    (W : UniversalInfinitePrefixCollaredSourceWitness σ weight D archAction)
    (P : D.SourceAdelicApproximation L) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem) := by
  exact (W.toMachine (X := X) P).cover

def UniversalInfiniteNormalizedCollaredSourceInput.toCertificate
    {ι B A F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ A F)
    (archAction : StableAction A)
    (I : UniversalInfiniteNormalizedCollaredSourceInput
      (σ := σ) (N := N) weight D archAction) :
    UniversalFiniteCutCertificate D archAction
      (universalKPrefixAdelicEdgeSystem σ weight D) :=
  (I.toWitness weight D archAction).toCertificate

def UniversalInfiniteNormalizedCollaredSourceInput.toMachine
    {ι B A F L X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ A F)
    (archAction : StableAction A)
    (I : UniversalInfiniteNormalizedCollaredSourceInput
      (σ := σ) (N := N) weight D archAction)
    (P : D.SourceAdelicApproximation L) :
    UniversalNonUnitMachine (Vertex := B)
      (Edge := UniversalPrefixEdge σ) D L X :=
  (I.toWitness weight D archAction).toMachine P

theorem UniversalInfiniteNormalizedCollaredSourceInput.cover
    {ι B A F L X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ A F)
    (archAction : StableAction A)
    (I : UniversalInfiniteNormalizedCollaredSourceInput
      (σ := σ) (N := N) weight D archAction)
    (P : D.SourceAdelicApproximation L) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem) := by
  exact (I.toMachine (X := X) weight D archAction P).cover

/-! Source-specific arbitrary-alphabet witness.  Only normalized source words
must be paths; arbitrary unused digit words need not be path-compatible. -/

structure UniversalPrefixComputableSourceWitness
    {ι B U F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    (σ : Substitution B) (weight : B → ℚ)
    (D : AdelicExtensionData C ℚ U F)
    (archAction : StableAction U)
    (N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ) where
  sourceDigits : ℚ → List (UniversalPrefixEdge σ)
  sourcePath : ℚ → UniversalPrefixPathWord σ
  normalized_word : ∀ q,
    (sourcePath q).word = N.normalize (sourceDigits q)
  source_digits_eval : ∀ q,
    finiteWordEval N.beta N.digit (sourceDigits q) = q
  beta_eq : N.beta = C.beta
  digit_eq_label : ∀ e,
    N.digit e = universalKPrefixLabel weight e
  arch_intertwines : ∀ q,
    D.arch.stableEval (q * C.beta) =
      archAction.action (D.arch.stableEval q)
  finite_intertwines : ∀ q,
    D.finiteEval (q * C.beta) =
      D.finiteCompletion.betaAction.action (D.finiteEval q)
  default_zero : ∀ q,
    (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
      (sourcePath q).defaultEdge = 0
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

def UniversalPrefixWordCompatible
    {B : Type*} [Fintype B]
    {σ : Substitution B}
    (defaultEdge : UniversalPrefixEdge σ)
    (w : List (UniversalPrefixEdge σ)) : Prop :=
  ∀ n,
    (w.getD n defaultEdge).target σ =
      (w.getD (n + 1) defaultEdge).source
structure UniversalPrefixPathNormalizer
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B}
    (N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ) where
  defaultEdge : UniversalPrefixEdge σ
  startOf : List (UniversalPrefixEdge σ) → B
  source_zero : ∀ w,
    (w.getD 0 defaultEdge).source = startOf w
  legal_iff : ∀ w,
    N.legal w ↔ UniversalPrefixWordCompatible defaultEdge w

def UniversalPrefixPathNormalizer.pathOf
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B}
    {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (P : UniversalPrefixPathNormalizer N)
    (w : List (UniversalPrefixEdge σ)) (hw : N.legal w) :
    UniversalPrefixPathWord σ where
  word := w
  defaultEdge := P.defaultEdge
  start := P.startOf w
  source_zero := P.source_zero w
  compatible := (P.legal_iff w).mp hw

structure UniversalPrefixNormalizedSourceInput
    {ι B U F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (P : UniversalPrefixPathNormalizer N)
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ U F)
    (archAction : StableAction U) where
  sourceDigits : ℚ → List (UniversalPrefixEdge σ)
  source_digits_eval : ∀ q,
    finiteWordEval N.beta N.digit (sourceDigits q) = q
  beta_eq : N.beta = C.beta
  digit_eq_label : ∀ e,
    N.digit e = universalKPrefixLabel weight e
  arch_intertwines : ∀ q,
    D.arch.stableEval (q * C.beta) =
      archAction.action (D.arch.stableEval q)
  finite_intertwines : ∀ q,
    D.finiteEval (q * C.beta) =
      D.finiteCompletion.betaAction.action (D.finiteEval q)
  default_zero :
    (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem.translation
      P.defaultEdge = 0
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

def UniversalPrefixNormalizedSourceInput.pathOf
    {ι B U F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (P : UniversalPrefixPathNormalizer N)
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ U F)
    (archAction : StableAction U)
    (I : UniversalPrefixNormalizedSourceInput P weight D archAction)
    (q : ℚ) : UniversalPrefixPathWord σ :=
  P.pathOf (N.normalize (I.sourceDigits q))
    (N.normalize_legal (I.sourceDigits q))

theorem UniversalPrefixNormalizedSourceInput.path_word_value
    {ι B U F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (P : UniversalPrefixPathNormalizer N)
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ U F)
    (archAction : StableAction U)
    (I : UniversalPrefixNormalizedSourceInput P weight D archAction)
    (q : ℚ) :
    finiteWordEval C.beta (universalKPrefixLabel weight)
      (I.pathOf P weight D archAction q).word = q := by
  have hnorm : finiteWordEval N.beta N.digit
      (I.pathOf P weight D archAction q).word = q := by
    rw [show (I.pathOf P weight D archAction q).word =
      N.normalize (I.sourceDigits q) by rfl]
    exact (N.normalize_preserves (I.sourceDigits q)).trans
      (I.source_digits_eval q)
  have hdigit : N.digit = universalKPrefixLabel weight := by
    funext e
    exact I.digit_eq_label e
  simpa [I.beta_eq, hdigit] using hnorm

theorem UniversalPrefixNormalizedSourceInput.path_prefix_factorization
    {ι B U F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (P : UniversalPrefixPathNormalizer N)
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ U F)
    (archAction : StableAction U)
    (I : UniversalPrefixNormalizedSourceInput P weight D archAction)
    (q : ℚ) :
    finiteAddressSum
        (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem
        (I.pathOf P weight D archAction q).word.length
        (fun k =>
          ((I.pathOf P weight D archAction q).toAddress σ weight D).2.edge k) =
      D.adelicEval q := by
  let p := I.pathOf P weight D archAction q
  have haddress : ∀ k,
      (p.toAddress σ weight D).2.edge k = p.word.getD k p.defaultEdge := by
    intro k
    exact p.toAddress_edge σ weight D k
  have hfactor :=
    universalPrefix_address_factorization_eq_eval_of_betaIntertwining
      (ι := ι) (B := B) (U := U) (F := F)
      (Vertex := B) (Edge := UniversalPrefixEdge σ) (C := C)
      σ weight D archAction p.word p.defaultEdge
      (fun k => (p.toAddress σ weight D).2.edge k)
      haddress I.arch_intertwines I.finite_intertwines
  rw [I.path_word_value P weight D archAction q] at hfactor
  simpa [p, finiteAddressSum] using hfactor

def UniversalPrefixNormalizedSourceInput.toWitness
    {ι B U F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (P : UniversalPrefixPathNormalizer N)
    (weight : B → ℚ) (D : AdelicExtensionData C ℚ U F)
    (archAction : StableAction U)
    (I : UniversalPrefixNormalizedSourceInput P weight D archAction) :
    UniversalPrefixComputableSourceWitness σ weight D archAction N where
  sourceDigits := I.sourceDigits
  sourcePath := I.pathOf P weight D archAction
  normalized_word := by intro q; rfl
  source_digits_eval := I.source_digits_eval
  beta_eq := I.beta_eq
  digit_eq_label := I.digit_eq_label
  arch_intertwines := I.arch_intertwines
  finite_intertwines := I.finite_intertwines
  default_zero := fun _ => I.default_zero
  lattice_invariant := I.lattice_invariant

def UniversalPrefixComputableSourceWitness.toWitness
    {ι B U F : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ U F}
    {archAction : StableAction U}
    {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (W : UniversalPrefixComputableSourceWitness σ weight D archAction N) :
    UniversalExactFinitePrefixWitness D archAction
      (universalKPrefixAdelicEdgeSystem σ weight D) where
  address := fun q => (W.sourcePath q).toAddress σ weight D
  cut := fun q => (W.sourcePath q).word.length
  prefix_eq := by
    intro q
    have hnorm :
        finiteWordEval N.beta N.digit (W.sourcePath q).word = q := by
      rw [W.normalized_word q]
      exact (N.normalize_preserves (W.sourceDigits q)).trans
        (W.source_digits_eval q)
    have hvalue :
        finiteWordEval C.beta (universalKPrefixLabel weight)
          (W.sourcePath q).word = q := by
      have hdigit : N.digit = universalKPrefixLabel weight := by
        funext e
        exact W.digit_eq_label e
      simpa [W.beta_eq, hdigit] using hnorm
    have haddress : ∀ k,
        ((W.sourcePath q).toAddress σ weight D).2.edge k =
          (W.sourcePath q).word.getD k (W.sourcePath q).defaultEdge := by
      intro k
      exact W.sourcePath q |>.toAddress_edge σ weight D k
    have hfactor :=
      universalPrefix_address_factorization_eq_eval_of_betaIntertwining
        (ι := ι) (B := B) (U := U) (F := F)
        (Vertex := B) (Edge := UniversalPrefixEdge σ) (C := C)
        σ weight D archAction (W.sourcePath q).word
        (W.sourcePath q).defaultEdge
        (fun k => ((W.sourcePath q).toAddress σ weight D).2.edge k)
        haddress W.arch_intertwines W.finite_intertwines
    rw [hvalue] at hfactor
    simpa [finiteAddressSum] using hfactor.symm
  tail_zero := by
    intro q j
    exact W.sourcePath q |>.toAddress_tail_zero σ weight D
      (W.default_zero q) j
  lattice_invariant := W.lattice_invariant

def UniversalPrefixComputableSourceWitness.toMachine
    {ι B U F L X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ U F}
    {archAction : StableAction U}
    {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (W : UniversalPrefixComputableSourceWitness σ weight D archAction N)
    (P : D.SourceAdelicApproximation L) :
    UniversalNonUnitMachine (Vertex := B)
      (Edge := UniversalPrefixEdge σ) D L X :=
  UniversalNonUnitMachine.ofExactFinitePrefixWitness D L X archAction
    (universalKPrefixAdelicEdgeSystem σ weight D) P W.toWitness

theorem UniversalPrefixComputableSourceWitness.toHistoryRelation
    {ι B U F X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ U F}
    {archAction : StableAction U}
    {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (W : UniversalPrefixComputableSourceWitness σ weight D archAction N) :
    UniversalExpansionHistoryRelation D archAction
      (universalKPrefixAdelicEdgeSystem σ weight D) X :=
  W.toWitness.toCertificate.toHistoryRelation

theorem UniversalPrefixComputableSourceWitness.cover
    {ι B U F L X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ U F}
    {archAction : StableAction U}
    {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (W : UniversalPrefixComputableSourceWitness σ weight D archAction N)
    (P : D.SourceAdelicApproximation L) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem) := by
  exact (W.toMachine (X := X) P).cover

def UniversalPrefixComputableSourceWitness.toMachineWithAdditiveApproximation
    {ι B U F L X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ U F}
    {archAction : StableAction U}
    {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (W : UniversalPrefixComputableSourceWitness σ weight D archAction N)
    (P : SourceAdelicAdditiveApproximation L D) :
    UniversalNonUnitMachine (Vertex := B)
      (Edge := UniversalPrefixEdge σ) D L X :=
  W.toMachine P.toSourceApproximation

theorem UniversalPrefixComputableSourceWitness.coverWithAdditiveApproximation
    {ι B U F L X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ U F}
    {archAction : StableAction U}
    {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (W : UniversalPrefixComputableSourceWitness σ weight D archAction N)
    (P : SourceAdelicAdditiveApproximation L D) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem) := by
  exact (W.toMachineWithAdditiveApproximation (X := X) P).cover

theorem UniversalPrefixComputableSourceWitness.coverWithSurjectiveAdditiveApproximation
    {ι B U F L X : Type*}  [Fintype ι] [Fintype B]
    [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B]
    
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι ℚ}
    {σ : Substitution B} {weight : B → ℚ}
    {D : AdelicExtensionData C ℚ U F}
    {archAction : StableAction U}
    {N : ComputableFiniteNormalizer (UniversalPrefixEdge σ) ℚ}
    (W : UniversalPrefixComputableSourceWitness σ weight D archAction N)
    (P : SourceAdelicAdditiveApproximation L D)
    (hsurjective : Function.Surjective P.evaluator) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction)
        (universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem) := by
  exact (W.toMachine (X := X)
    (P.toSourceApproximation_of_surjective hsurjective)).cover


end Foundations.Substitutions.Dynamics.UniversalPathLanguage
