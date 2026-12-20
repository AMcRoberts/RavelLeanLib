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

/-! # boundary / contact / triple- and quadruple-point graphs

Parted out of `Sources/SiegelRauzyFractals.lean` (Siegel–Thuswaldner, Mém.
SMF 118).  Faithful transcription of Siegel's own presentation — not routed
through Queffélec, *Substitution Dynamical Systems – Spectral Analysis*
-/

namespace Foundations
namespace RauzyBoundaryGraph

open Filter Topology Function
open MeasureTheory
open scoped BigOperators Matrix
open Foundations.GraphIFS Foundations.OverlapMeasure Foundations.RauzyCentralTile
open Foundations.RauzySubstitutionCombinatorics
open Foundations.RauzyNumeration
open Foundations.RauzyTiling

def boundaryGraphOverlapNullStatement
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (hSC : strongCoincidence T.σ) : Prop :=
  Pairwise (fun a b : A =>
    MeasureTheory.MeasureSpace.volume (T.subtile a ∩ T.subtile b) = 0)

def isBoundaryPoint {E : Type*} [TopologicalSpace E]
    (tile : Set E) (x : E) : Prop := x ∈ frontier tile

def isDoublePoint {E : Type*} (tiles : Set (Set E)) (x : E) : Prop :=
  ∃ T₁ T₂, T₁ ∈ tiles ∧ T₂ ∈ tiles ∧ T₁ ≠ T₂ ∧ x ∈ T₁ ∧ x ∈ T₂

def isTriplePoint {E : Type*} (tiles : Set (Set E)) (x : E) : Prop :=
  ∃ T₁ T₂ T₃, T₁ ∈ tiles ∧ T₂ ∈ tiles ∧ T₃ ∈ tiles ∧
    T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₂ ≠ T₃ ∧ x ∈ T₁ ∧ x ∈ T₂ ∧ x ∈ T₃

def isQuadruplePoint {E : Type*} (tiles : Set (Set E)) (x : E) : Prop :=
  ∃ T₁ T₂ T₃ T₄, T₁ ∈ tiles ∧ T₂ ∈ tiles ∧ T₃ ∈ tiles ∧ T₄ ∈ tiles ∧
    T₁ ≠ T₂ ∧ T₁ ≠ T₃ ∧ T₁ ≠ T₄ ∧
      T₂ ≠ T₃ ∧ T₂ ≠ T₄ ∧ T₃ ≠ T₄ ∧
      x ∈ T₁ ∧ x ∈ T₂ ∧ x ∈ T₃ ∧ x ∈ T₄

def tileNeighbor {E : Type*} [Add E]
    (T U : Set E) (translation : E) : Prop :=
  (T ∩ {z | ∃ x ∈ U, z = x + translation}).Nonempty

def boundaryIntersection {E : Type*} [Add E]
    (T U : Set E) (translation : E) : Set E :=
  T ∩ {z | ∃ x ∈ U, z = x + translation}

def boundaryGraphNode {E A : Type*} [Add E]
    (T : A → Set E) (i j : A) (translation : E) : Prop :=
  (boundaryIntersection (T i) (T j) translation).Nonempty

def boundaryGraphWalk {V : Type*} (edge : V → V → Prop)
    (walk : ℕ → V) : Prop := ∀ n, edge (walk n) (walk (n + 1))

def graphHasInfiniteWalk {V : Type*} (edge : V → V → Prop) (v : V) : Prop :=
  ∃ walk : ℕ → V, walk 0 = v ∧ boundaryGraphWalk edge walk

def graphIsFinite {V : Type*} (nodes : Set V) : Prop := Set.Finite nodes

def graphIsStronglyConnected {V : Type*} (edge : V → V → Prop)
    (nodes : Set V) : Prop :=
  ∀ u ∈ nodes, ∀ v ∈ nodes, ∃ (n : ℕ) (walk : Fin (n + 1) → V),
    walk 0 = u ∧ walk ⟨n, Nat.lt_succ_self n⟩ = v ∧
      ∀ k : Fin n, edge (walk k.castSucc) (walk k.succ)

def graphHasUniqueInfiniteWalk {V : Type*} (edge : V → V → Prop) (v : V) : Prop :=
  ∃! walk : ℕ → V, walk 0 = v ∧ boundaryGraphWalk edge walk

structure BoundaryGraphBlock (E A : Type*) where
  seed : Finset (A × E × A)
  nodes : Finset (A × E × A)
  edges : (A × E × A) → (A × E × A) → Prop
  edge_label : (A × E × A) → (A × E × A) → E
  finite_nodes : Set.Finite (↑nodes : Set (A × E × A))
  infinite_extension : ∀ v, v ∈ nodes → ∃ w : ℕ → (A × E × A), w 0 = v

structure TriplePointGraphBlock (E A : Type*) where
  nodes : Set (A × E × A × E × A)
  edges : (A × E × A × E × A) → (A × E × A × E × A) → Prop
  representative : (A × E × A × E × A) → (A × E × A × E × A)
  edge_label : (A × E × A × E × A) → (A × E × A × E × A) → E
  finite : Set.Finite nodes
  infinite_walk_condition : ∀ n, n ∈ nodes →
    ∃ w : ℕ → (A × E × A × E × A), w 0 = n

structure QuadruplePointGraphDefinition (E A : Type*) where
  nodes : Set (A × E × A × E × A × E × A)
  edges : (A × E × A × E × A × E × A) →
    (A × E × A × E × A × E × A) → Prop
  label : (A × E × A × E × A × E × A) →
    (A × E × A × E × A × E × A) → E
  bounded_nodes : Set.Finite nodes
  infinite_walks : ∀ n, n ∈ nodes →
    ∃ w : ℕ → (A × E × A × E × A × E × A), w 0 = n

structure PrefixSuffixPath (A : Type*) where
  edge : ℕ → Foundations.RauzyCentralTile.PrefixSuffixEdge A
  source : A
  initial : (edge 0).source = source
  composable : ∀ n, (edge (n + 1)).source = (edge n).targetLetter

def prefixSuffixPathLabels {A : Type*}
    (path : PrefixSuffixPath A) : ℕ → List A :=
  fun n => (path.edge n).pre

def hAryPathExpansion {A E : Type*} [BEq A] [AddCommMonoid E] [Module ℝ E]
    (h : E →ₗ[ℝ] E) (projection : (A → ℤ) → E)
    (path : PrefixSuffixPath A) (N : ℕ) : E :=
  Finset.sum (Finset.range N) (fun n => h^[n] (projection (fun a =>
    ((path.edge n).pre.count a : ℤ))))

def boundaryWalkIntersection {E A : Type*} [Add E]
    (tiles : A → Set E) (walk : ℕ → A × E × A) : Set E :=
  ⋂ n, boundaryIntersection (tiles (walk n).1) (tiles (walk n).2.2) (walk n).2.1

def boundaryWalkLabels {E A : Type*}
    (label : (A × E × A) → (A × E × A) → E)
    (walk : ℕ → A × E × A) : ℕ → E :=
  fun n => label (walk n) (walk (n + 1))

def boundaryExpansion {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (h : E →ₗ[ℝ] E) (labels : ℕ → E) (N : ℕ) : E :=
  Finset.sum (Finset.range N) (fun n => h^[n] (labels n))

def boundaryExpansionPoint {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E]
    (h : E →ₗ[ℝ] E) (labels : ℕ → E) (x : E) : Prop :=
  ∃ N, x = boundaryExpansion h labels N

def boundaryPieces {E A : Type*} [Add E]
    (tiles : A → Set E) (nodes : Set (A × E × A)) : Set (Set E) :=
  {s | ∃ q ∈ nodes, s = boundaryIntersection (tiles q.1) (tiles q.2.2) q.2.1}

def tileConnectivityGraph {A E : Type*} [Add E]
    (tiles : A → Set E) : Set (A × A) :=
  {e | e.1 ≠ e.2 ∧ (tiles e.1 ∩ tiles e.2).Nonempty}

def tileRefinementConnectivityGraph {E : Type*}
    (pieces : Set (Set E)) : Set (Set E × Set E) :=
  {e | e.1 ∈ pieces ∧ e.2 ∈ pieces ∧ e.1 ≠ e.2 ∧ (e.1 ∩ e.2).Nonempty}

def triplePointIntersection {E : Type*} [Add E]
    (T₀ T₁ T₂ : Set E) (t₁ t₂ : E) : Set E :=
  T₀ ∩ translateSet T₁ t₁ ∩ translateSet T₂ t₂

def quadruplePointIntersection {E : Type*} [Add E]
    (T₀ T₁ T₂ T₃ : Set E) (t₁ t₂ t₃ : E) : Set E :=
  T₀ ∩ translateSet T₁ t₁ ∩ translateSet T₂ t₂ ∩ translateSet T₃ t₃

def tileInteriorComponents {E : Type*} [TopologicalSpace E]
    (tile : Set E) : Set (Set E) :=
  {C | IsConnected C ∧ C ⊆ interior tile ∧
    ∀ x ∈ C, ∀ y ∈ C, IsPreconnected C}

def componentClosureIsDisk {E : Type*} [TopologicalSpace E]
    (component : Set E) : Prop :=
  Nonempty (closure component ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

def centralTileHasCutPoint {E : Type*} [TopologicalSpace E]
    (tile : Set E) : Prop := ∃ x, ¬ IsConnected (tile \ {x})

def finiteGraphDecisionProcedure {V : Type*}
    (step : Finset V → Finset V) (seed : Finset V) : Prop :=
  ∃ N, (step^[N]) seed = (step^[N + 1]) seed

def centralTileTorusFactor {E : Type*} [AddCommGroup E]
    (tile : Set E) (lattice : AddSubgroup E) : Set (E ⧸ lattice) :=
  (fun x : E => (x : E ⧸ lattice)) '' tile

def toralTranslation {E : Type*} [AddCommGroup E]
    (lattice : AddSubgroup E) (t : E) : E ⧸ lattice → E ⧸ lattice :=
  fun x => x + (t : E ⧸ lattice)

def boundaryPointSet {E : Type*} [TopologicalSpace E]
    (tile : Set E) : Set E := frontier tile

def boundaryGraphBoundary {E A : Type*} [Add E]
    (tile : A → Set E) (nodes : Set (A × E × A)) : Set E :=
  ⋃ q ∈ nodes, boundaryIntersection (tile q.1) (tile q.2.2) q.2.1

def zeroExpansionGraph {V : Type*}
    (edge : V → V → Prop) : Set (V × V) :=
  {e | edge e.1 e.2}

def boundaryGraph {E A : Type*}
    (B : BoundaryGraphBlock E A) : Set (A × E × A) :=
  ↑B.nodes

def boundaryGraphIntersectionCriterion {E A : Type*}
    [Add E] (tile : A → Set E) (translation : E) (i j : A)
    (nodes : Set (A × E × A)) : Prop :=
    (tile i ∩ RauzyTiling.translateSet (tile j) translation).Nonempty ↔
    (i, translation, j) ∈ nodes

structure InfiniteBoundaryExpansion (E : Type*) [AddCommMonoid E] where
  walk : ℕ → E
  label : ℕ → E
  point : E
  expansion : ∃ N, point = (Finset.range N).sum (fun k => walk k)

def essentiallyDifferentBoundaryWalk {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E]
    (h : E →ₗ[ℝ] E) (labels₁ labels₂ : ℕ → E) : Prop :=
  ∑' k, h^[k] (labels₁ k) ≠ ∑' k, h^[k] (labels₂ k)

def preContactGraph {V : Type*}
    (D S : Set V) (edge : V → V → Prop) : Set (V × V) :=
  {e | e.1 ∈ D ∧ e.2 ∈ D ∧ edge e.1 e.2 ∧
    ∃ (n : ℕ) (walk : Fin (n + 1) → V),
      walk 0 = e.2 ∧ walk ⟨n, Nat.lt_succ_self n⟩ ∈ S ∧
        ∀ k : Fin n, edge (walk k.castSucc) (walk k.succ)}

def reducedContactGraph {V : Type*} [DecidableEq V]
    (preContact removed : Set V) : Set V :=
  {v | v ∈ preContact ∧ v ∉ removed}

def contactGraph {V : Type*}
    (edge : V → V → Prop) (seed : Set V) : Set (V × V) :=
  {e | (e.1 ∈ seed ∨ e.2 ∈ seed) ∧ edge e.1 e.2}

structure FiniteGraphStabilization (V : Type*) [DecidableEq V] where
  seed : Finset V
  step : Finset V → Finset V
  monotone : ∀ s, s ⊆ step s
  finite_bound : ∃ bound : Finset V, ∀ s, s ⊆ bound
  stable : ∃ s, seed ⊆ s ∧ step s = s

def triplePointGraph {E A : Type*}
    (G : TriplePointGraphBlock E A) : Set (A × E × A × E × A) :=
  G.nodes

def essentiallyDifferentTriplePointWalk {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E]
    (h : E →ₗ[ℝ] E) (labels₁ labels₂ : ℕ → E) : Prop :=
  ∑' k, h^[k] (labels₁ k) ≠ ∑' k, h^[k] (labels₂ k)

def boundaryConnectivityEdge {E : Type*}
    (pieces : Set (Set E)) (P Q : Set E) : Prop :=
  P ∈ pieces ∧ Q ∈ pieces ∧ (P ∩ Q).Nonempty

def boundaryConnectivityGraph {E : Type*}
    (pieces : Set (Set E)) : Set (Set E × Set E) :=
  {e | boundaryConnectivityEdge pieces e.1 e.2}

def boundaryRefinement {E : Type*} [Add E]
    (contraction : E → E) (pieces : Set E) (translations : Set E) : Set E :=
  ⋃ t ∈ translations, (fun x => contraction x + t) '' pieces

def boundaryRefinementConnectivityNodes {E : Type*}
    (pieces : Set (Set E)) : Set (Set E) :=
  {P | P ∈ pieces ∧ P.Nonempty ∧ P.Subsingleton → False}

def boundaryRefinementConnectivityEdges {E : Type*}
    (nodes : Set (Set E)) : Set (Set E × Set E) :=
  {e | e.1 ∈ nodes ∧ e.2 ∈ nodes ∧ e.1 ≠ e.2 ∧ (e.1 ∩ e.2).Nonempty}

def ultimatelyPeriodicWalk {V : Type*} (w : ℕ → V) : Prop :=
  ∃ p N, 0 < p ∧ ∀ n, N ≤ n → w (n + p) = w n

def essentiallyDifferentWalks {V E : Type*}
    (label : V → E) (w₁ w₂ : ℕ → V) : Prop :=
  ∃ n, label (w₁ n) ≠ label (w₂ n)

def formsFiniteChain {E : Type*} {n : ℕ}
    (sets : Fin (n + 1) → Set E) : Prop :=
  ∀ i : Fin n, (sets i.castSucc ∩ sets i.succ).Nonempty

def formsRegularChain {E : Type*} {n : ℕ}
    (sets : Fin (n + 1) → Set E) : Prop :=
  (∀ i : Fin n, (sets i.castSucc ∩ sets i.succ).Subsingleton) ∧
    ∀ i j : Fin (n + 1), i.1 + 1 < j.1 → Disjoint (sets i) (sets j)

def formsCircularChain {E : Type*} {n : ℕ}
    (sets : Fin (n + 1) → Set E) : Prop :=
  1 < n ∧
    (∀ i : Fin n, (sets i.castSucc ∩ sets i.succ).Subsingleton) ∧
    (sets ⟨n, Nat.lt_succ_self n⟩ ∩ sets 0).Subsingleton

def convergentWalkExpansion {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (h : E →ₗ[ℝ] E) (labels : ℕ → E) (N : ℕ) : E :=
  Finset.sum (Finset.range N) (fun k => h^[k] (labels k))

def quadruplePointGraph {E A : Type*}
    (G : QuadruplePointGraphDefinition E A) :
    Set (A × E × A × E × A × E × A) :=
  G.nodes

def graphApproximatesBoundary {E : Type*} (graph : Type*)
    (boundary : Set E) : Prop :=
  ∃ labels : graph → E, boundary ⊆ Set.range labels

def boundaryContactNodes {A E : Type*} [Add E]
    (tiles : A → Set E) (translations : Set (E × A)) :
    Set (A × A × E) :=
  {q | q.1 ≠ q.2.1 ∧
    (tiles q.1 ∩ RauzyTiling.translateSet (tiles q.2.1) q.2.2).Nonempty}

def boundaryQuadrupleNodes {A E : Type*} [Add E]
    (tiles : A → Set E) (translations : Set (E × A)) :
    Set (A × A × A × E) :=
  {q | q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧
    (tiles q.1 ∩ RauzyTiling.translateSet (tiles q.2.2.1) q.2.2.2).Nonempty}

def boundaryGraphEdges {V : Type*} (edge : V → V → Prop) : Set (V × V) :=
  {e | edge e.1 e.2}

def zeroExpansionNodes {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (R : ℝ) : Set (↥T.split.Hc × A) :=
  {q | q ∈ T.srs ∧ ‖q.1‖ ≤ R ∧
    (0 : A → ℝ) ∈ RauzyTiling.translateSet (T.subtile q.2) q.1.1}

def boundaryGraphNodes {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (R : ℝ) : Set (A × ↥T.split.Hc × A) :=
  {q | (q.2.1, q.2.2) ∈ T.srs ∧ ‖q.2.1‖ ≤ R ∧
    (T.subtile q.1 ∩ RauzyTiling.translateSet (T.subtile q.2.2) q.2.1.1).Nonempty}

def boundaryGraphStep {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A)
    (q r : A × ↥T.split.Hc × A) : Prop :=
  q ∈ boundaryGraphNodes T T.split.c ∧ r ∈ boundaryGraphNodes T T.split.c ∧
    ∃ e₁ : T.EdgeInto q.1, ∃ e₂ : T.EdgeInto q.2.2,
      e₁.1.2.1 = r.1 ∧ e₂.1.2.1 = r.2.2

structure BoundaryGraphReal (A : Type*) [Fintype A] [DecidableEq A] where
  setup : CentralTileSetup A
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  seed : Set (A × ↥setup.split.Hc × A)

def contactGraphReal {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (seed : Set (A × ↥T.split.Hc × A)) :
    Set ((A × ↥T.split.Hc × A) × (A × ↥T.split.Hc × A)) :=
  contactGraph (boundaryGraphStep T) seed

def triplePointNodesReal {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (R : ℝ) :
    Set (A × ↥T.split.Hc × A × ↥T.split.Hc × A) :=
  {q | (q.2.1, q.2.2.1) ∈ T.srs ∧
    (q.2.2.2.1, q.2.2.2.2) ∈ T.srs ∧
    ‖q.2.1‖ ≤ R ∧ ‖q.2.2.2.1‖ ≤ R ∧
    (T.subtile q.1 ∩ RauzyTiling.translateSet (T.subtile q.2.2.1) q.2.1.1).Nonempty ∧
    (T.subtile q.1 ∩ RauzyTiling.translateSet (T.subtile q.2.2.2.2) q.2.2.2.1.1).Nonempty}

def quadruplePointNodesReal {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (R : ℝ) :
    Set (A × ↥T.split.Hc × A × ↥T.split.Hc × A × ↥T.split.Hc × A) :=
  {q | (q.2.1, q.2.2.1) ∈ T.srs ∧
    (q.2.2.2.1, q.2.2.2.2.1) ∈ T.srs ∧
    (q.2.2.2.2.2.1, q.2.2.2.2.2.2) ∈ T.srs ∧
    ‖q.2.1‖ ≤ R ∧ ‖q.2.2.2.1‖ ≤ R ∧ ‖q.2.2.2.2.2.1‖ ≤ R}

def boundaryGraphWalkSet {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (q : A × ↥T.split.Hc × A) : Set (A → ℝ) :=
  {x | ∃ w₁ : CentralTileWalk T q.1, ∃ w₂ : CentralTileWalk T q.2.2,
    x = ∑' n, w₁.term n ∧
    x = q.2.1.1 + ∑' n, w₂.term n}

def exclusiveOrigin {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) : Prop :=
  ∀ q ∈ T.srs, (0 : A → ℝ) ∈ RauzyTiling.translateSet (T.subtile q.2) q.1.1 → q.1 = 0

def zeroGraphOnlyOrigin {A : Type*} [Fintype A] [DecidableEq A] (T : CentralTileSetup A) : Prop :=
  ∀ R q, q ∈ zeroExpansionNodes T R → q.1 = 0

def srsPointBall {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (R : ℝ) : Set ↥T.split.Hc :=
  {x | x ∈ Prod.fst '' T.srs ∧ ‖x‖ ≤ R}

theorem srsPointBall_finite {A : Type*} [Fintype A] [DecidableEq A]
    (T : CentralTileSetup A) (R : ℝ) (hR : 0 ≤ R) :
    Set.Finite (srsPointBall T R) := by
  obtain ⟨δ, hδ, hsep⟩ := T.srs_uniformlyDiscrete
  apply Foundations.LatticeFinite.finite_of_bounded_of_uniformlyDiscrete (δ := δ)
  · refine (Metric.isBounded_iff_subset_closedBall (0 : ↥T.split.Hc)).2 ⟨R, ?_⟩
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
  · exact hδ
  · intro x hx y hy hxy
    obtain ⟨px, hpx, rfl⟩ := hx.1
    obtain ⟨py, hpy, rfl⟩ := hy.1
    have hpx' : (∃ x : A → ℤ, px.1 = ⟨T.split.proj (fun a => (x a : ℝ)),
        T.split.proj_mem (fun a => (x a : ℝ))⟩ ∧
        0 ≤ ∑ a, (x a : ℝ) * T.pairing a ∧
        ∑ a, (x a : ℝ) * T.pairing a < T.pairing px.2) := by
      rcases hpx with ⟨z, hz, hl, hu⟩
      refine ⟨z, ?_, hl, hu⟩
      exact congrArg Prod.fst hz
    have hpy' : (∃ x : A → ℤ, py.1 = ⟨T.split.proj (fun a => (x a : ℝ)),
        T.split.proj_mem (fun a => (x a : ℝ))⟩ ∧
        0 ≤ ∑ a, (x a : ℝ) * T.pairing a ∧
        ∑ a, (x a : ℝ) * T.pairing a < T.pairing py.2) := by
      rcases hpy with ⟨z, hz, hl, hu⟩
      refine ⟨z, ?_, hl, hu⟩
      exact congrArg Prod.fst hz
    exact hsep px py hpx' hpy' hxy


-- ── appended from Sources/SiegelRauzyFractals.lean (capstone-scaffolding split) ──

structure RauzyTopologicalGraphInventory where
  zeroExpansion : Type*
  connectivity : Type*
  boundary : Type*
  contact : Type*
  triplePoint : Type*
  quadruplePoint : Type*

def theorem41Statement (c : Foundations.RauzyTiling.TilingCriterionBlock) : Prop :=
  c.srBoundaryRadius < c.dominant ∧ c.latticeBoundaryRadius < c.dominant

def theorem42Statement {E A : Type*} [Add E]
    (tiles : A → Set E) (translations : Set (E × A)) : Prop :=
  isTiling tiles translations

structure BoundaryDimensionBlock where
  alphabet : Type*
  dimension : ℝ
  formula : ℝ
  boundary_dimension : dimension = formula

def theorem44Statement (c : BoundaryDimensionBlock) : Prop :=
  c.dimension = c.formula

structure GeometricPropertyCriterionBlock where
  origin : ℕ × ℕ
  zeroExpansionNodes : Set (ℕ × ℕ)
  geometricPropertyF : zeroExpansionNodes ⊆ {p | p.1 = 0}
  exclusiveOrigin : origin ∈ zeroExpansionNodes
  equivalence : (zeroExpansionNodes ⊆ {p | p.1 = 0}) ↔
    origin ∈ zeroExpansionNodes
  finite_graph_characterization : (zeroExpansionNodes ⊆ {p | p.1 = 0}) ↔
    zeroExpansionNodes ⊆ {p | p.1 = 0}

def theorem46Statement {A E : Type*}
    (dual : Set (E × A) → Set (E × A))
    (lowerFaces translationSet : Set (E × A)) : Prop :=
  geometricPropertyF dual lowerFaces translationSet

def theorem47Statement (nodes : Set (ℕ × ℕ)) : Prop :=
  nodes ⊆ {p | p.1 = 0}

structure ConnectivityCriterionBlock where
  subtile_nodes : Set ℕ
  subtile_edge : ℕ → ℕ → Prop
  tile_nodes : Set ℕ
  tile_edge : ℕ → ℕ → Prop
  tile_refinement_nodes : Set ℕ
  tile_refinement_edge : ℕ → ℕ → Prop
  subtile_connected : graphIsStronglyConnected subtile_edge subtile_nodes
  tile_connected : graphIsStronglyConnected tile_edge tile_nodes
  tile_refinement_connected :
    graphIsStronglyConnected tile_refinement_edge tile_refinement_nodes
  subtile_iff :
    graphIsStronglyConnected subtile_edge subtile_nodes ↔
      graphIsStronglyConnected tile_refinement_edge tile_refinement_nodes
  tile_if :
    graphIsStronglyConnected tile_refinement_edge tile_refinement_nodes →
      graphIsStronglyConnected tile_edge tile_nodes

def theorem49Statement (c : ConnectivityCriterionBlock) : Prop :=
  graphIsStronglyConnected c.subtile_edge c.subtile_nodes ∧
    graphIsStronglyConnected c.tile_edge c.tile_nodes ∧
      graphIsStronglyConnected c.tile_refinement_edge c.tile_refinement_nodes

def centralTileContainsOrigin {E : Type*} [Zero E] [TopologicalSpace E]
    (tile : Set E) : Prop := 0 ∈ interior tile

def simpleConnectivityCriterion {E : Type*} [TopologicalSpace E]
    (tile : Set E) : Prop :=
  IsConnected tile ∧
    ∀ x, x ∈ tile → ∀ y, y ∈ tile →
      ∃ γ : ℝ → E, γ 0 = x ∧ γ 1 = y

def ballLikeCriterion {E : Type*} [TopologicalSpace E]
    (tile : Set E) : Prop :=
  Nonempty (tile ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

structure DisklikenessGraphChecklist where
  boundary_nodes : Set ℕ
  boundary_edge : ℕ → ℕ → Prop
  boundary_connectivity_simple_loop :
    ∃ v ∈ boundary_nodes, graphHasUniqueInfiniteWalk boundary_edge v
  boundary_refinement_nodes : Set ℕ
  boundary_refinement_edge : ℕ → ℕ → Prop
  boundary_refinement_empty_node_or_line :
    boundary_refinement_nodes = ∅ ∨
      ∃ v ∈ boundary_refinement_nodes,
        graphHasInfiniteWalk boundary_refinement_edge v
  triple_intersection_nodes : Set (ℕ × ℕ)
  triple_intersections_empty_or_singleton :
    ∀ p ∈ triple_intersection_nodes, p.1 = p.2
  sufficient :
    (∃ v ∈ boundary_nodes, graphHasUniqueInfiniteWalk boundary_edge v) ∧
      (boundary_refinement_nodes = ∅ ∨
        ∃ v ∈ boundary_refinement_nodes,
          graphHasInfiniteWalk boundary_refinement_edge v) ∧
      (∀ p ∈ triple_intersection_nodes, p.1 = p.2) →
      Set.Nonempty boundary_nodes

structure DiskLikenessCriterionBlock where
  dominantDegree : ℕ
  degree_three : dominantDegree = 3
  tiles : ℕ → Set (ℝ × ℝ)
  translations : Set ((ℝ × ℝ) × ℕ)
  tiling : isTiling tiles translations
  boundaryLoop : ∃ loop : Set (ℝ × ℝ), IsConnected loop
  boundaryRefinement : ∀ i, IsConnected (tiles i)
  tripleIntersections : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (tiles i ∩ tiles j ∩ tiles k).Subsingleton
  subtiles_are_closed_disks :
    isTiling tiles translations ∧
      (∃ loop : Set (ℝ × ℝ), IsConnected loop) ∧
        (∀ i, IsConnected (tiles i)) ∧
          (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
            (tiles i ∩ tiles j ∩ tiles k).Subsingleton) →
      ∀ i, Nonempty (tiles i ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

def theorem411Statement {E : Type*} [TopologicalSpace E]
    (tile : Set E) : Prop :=
  Nonempty (tile ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

def theorem413Statement {E : Type*} [TopologicalSpace E]
    (tile : Set E) : Prop :=
  Nonempty (tile ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

structure FundamentalGroupCriterionBlock where
  subtile : Type*
  fundamentalGroup : Set subtile → Type*
  uncountable : ¬ Countable (fundamentalGroup Set.univ)
  nonfree : ∀ S : Set subtile, Nonempty S → Nonempty (fundamentalGroup S)
  criterion : (¬ Countable (fundamentalGroup Set.univ)) ∧
    (∀ S : Set subtile, Nonempty S → Nonempty (fundamentalGroup S))

def theorem416Statement {E : Type*} [TopologicalSpace E]
    (tile : Set E) : Prop :=
  (∃ x, ¬ IsConnected (tile \ {x})) → ¬ IsConnected tile

structure ZeroExpansionGraphBlock (A E : Type*) where
  node : Type*
  edge : node → node → Prop
  translationSet : Set (E × A)
  node_value : node → E × A
  node_mem_translationSet : ∀ v, node_value v ∈ translationSet
  bounded : Set.Finite (Set.range node_value)
  infinite_walk : ∀ v : node, ∃ walk : ℕ → node, walk 0 = v

def theorem56Statement {E A : Type*}
    (B : BoundaryGraphBlock E A) : Prop := Set.Finite (boundaryGraph B)

def theorem57Statement {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    (h : E →ₗ[ℝ] E) (labels : ℕ → E) : Prop :=
  hAryRepresentation h labels (∑' n, h^[n] (labels n))

def proposition_5_5_statement {E A : Type*}
    (B : BoundaryGraphBlock E A) : Prop :=
  Set.Finite (boundaryGraph B)

structure SRBoundaryTheoremBlock (E A : Type*) [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] where
  node : A × E × A
  intersection : Set E
  compact : IsCompact intersection
  contraction : E → E
  gif_equation : intersection = contraction '' intersection
  tile_intersection : intersection.Nonempty
  boundary_union : ∃ boundary : Set E, boundary = intersection

def theorem57IntersectionStatement {E : Type*}
    (intersection : Set E) : Prop := intersection.Nonempty

def corollary59Statement {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    (h : E →ₗ[ℝ] E) (labels : ℕ → E) : Prop :=
  ∃ x, boundaryExpansionPoint h labels x

structure LatticeBoundaryGraphBlock (E A : Type*) where
  translationSet : Set (E × A)
  nodes : Set (A × E × A)
  edges : (A × E × A) → (A × E × A) → Prop
  intersection_criterion : ∀ n, n ∈ nodes ↔ ∃ m, edges n m
  period : E → E
  periodic_translation_set : ∀ q ∈ translationSet,
    (period q.1, q.2) ∈ translationSet

def proposition517Statement {V : Type*}
    (D S : Set V) (edge : V → V → Prop) : Prop :=
  Set.Finite (preContactGraph D S edge)

def proposition518Statement {V : Type*}
    (edge : V → V → Prop) (v : V) : Prop :=
  graphHasInfiniteWalk edge v

structure ContactGraphBlock (V : Type*) [DecidableEq V] where
  precontact : Set V
  reducedNodes : Finset V
  removed_self_intersections : ∀ v, v ∈ reducedNodes → v ∉ precontact
  removed_dead_ends : ∀ v, v ∈ reducedNodes → ∃ w, v ≠ w

def theorem520Statement {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    (h : E →ₗ[ℝ] E) (labels : ℕ → E) : Prop :=
  hAryRepresentation h labels (∑' n, h^[n] (labels n))

def proposition521Statement {V : Type*}
    (edge : V → V → Prop) (seed : Set V) : Prop :=
  Set.Nonempty (Foundations.RauzyBoundaryGraph.contactGraph edge seed)

def proposition533Statement {V : Type*}
    (edge : V → V → Prop) (v : V) : Prop :=
  graphHasUniqueInfiniteWalk edge v ∨ graphHasInfiniteWalk edge v

def lemma_5_23_statement {E : Type*} [Add E]
    (T₀ T₁ T₂ : Set E) (t₁ t₂ : E) : Prop :=
  (T₀ ∩ translateSet T₁ t₁ ∩ translateSet T₂ t₂).Nonempty

def theorem525Statement {E A : Type*}
    (G : TriplePointGraphBlock E A) : Prop := Set.Finite G.nodes

structure BoundaryRefinementConnectivityBlock (E : Type*) where
  nodes : Set (Set E × Set E)
  edges : (Set E × Set E) → (Set E × Set E) → Prop
  nontrivial_piece : ∀ e, e ∈ nodes → (e.1 ∩ e.2).Nonempty
  adjacency : ∀ x y, edges x y ↔ x ∈ nodes ∧ y ∈ nodes ∧
    x ≠ y ∧ (x.1 ∩ x.2 ∩ y.1 ∩ y.2).Nonempty

structure QuadruplePointGraphBlock (E A : Type*) where
  nodes : Set (A × E × A × E × A × E × A)
  edges : (A × E × A × E × A × E × A) →
    (A × E × A × E × A × E × A) → Prop
  representative :
    (A × E × A × E × A × E × A) →
      (A × E × A × E × A × E × A)
  finite : Set.Finite nodes
  infinite_walk_representation : ∀ n, n ∈ nodes →
    ∃ w : ℕ → (A × E × A × E × A × E × A), w 0 = n

def theorem_5_30_statement {E A : Type*}
    (nodes : Set (A × E × A × E × A × E × A)) : Prop :=
  Set.Finite nodes ∧ ∀ n ∈ nodes,
    ∃ w : ℕ → (A × E × A × E × A × E × A), w 0 = n

structure InfiniteWalkDecisionBlock where
  node : Type*
  infinite_walks : node → Set (ℕ → node)
  infinitely_many_points : ∀ n, (infinite_walks n).Infinite →
    Set.Infinite (infinite_walks n)
  finite_walks_ultimately_periodic : ∀ n, Set.Finite (infinite_walks n) →
    ∀ w ∈ infinite_walks n, ∃ p N, 0 < p ∧
      ∀ k, N ≤ k → w (k + p) = w k
  finite_decision : ∀ n, Set.Finite (infinite_walks n) ∨
    Set.Infinite (infinite_walks n)

def lemma67Statement {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (h : E →ₗ[ℝ] E) (digits : ℕ → E) : Prop :=
  hAryRepresentation h digits (∑' n, h^[n] (digits n))

def lemma_6_11_statement {E : Type*} [TopologicalSpace E]
    (sets : Fin 3 → Set E) : Prop :=
  ∀ i, IsConnected (sets i)

def lemma_6_12_statement {E : Type*}
    (sets : Fin 3 → Set E) : Prop :=
  formsCircularChain sets

/-!

   We now establish a criterion for the solution of a GIFS to be a simple closed curve.
To this matter we will use regular and circular chains, which were already used in
[122, 124]. Moreover, we will use the following results from topology.

Lemma 6.13 (Janiszewski’s first theorem, see [107, §61, I, Theorem 7]). – Suppose
that M1 and M2 are two compact subsets of R2 with |M1 \ M2 | = 1. If M1 [ M2
separates the plane then the same is true for M1 or for M2 .

   Note that S2 is a Janiszewski Space (see [107, §61, I, Theorem 2]). Thus the above
-/

def lemma_6_13_statement {E : Type*} [TopologicalSpace E]
    (M₁ M₂ : Set E) : Prop :=
  IsCompact M₁ ∧ IsCompact M₂ ∧ (M₁ ∩ M₂).Subsingleton →
    (¬ IsConnected (M₁ ∪ M₂) ∨ ¬ IsConnected M₁ ∨ ¬ IsConnected M₂)

def proposition_6_17_statement {E : Type*} [TopologicalSpace E]
    (tile : Set E) (boundaryPieces : Set (Set E)) : Prop :=
  tile = closure (interior tile) ∧ IsConnected tile ∧
    ∀ P ∈ boundaryPieces, IsConnected P

def theorem_6_18_statement {E : Type*} [TopologicalSpace E]
    (subtiles : Fin 3 → Set E) : Prop :=
  ∀ i, Nonempty (subtiles i ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

def lemma_6_20_statement {E : Type*} [TopologicalSpace E]
    (B₀ B₁ B₂ : Set E) : Prop :=
  IsConnected B₀ ∧ IsConnected B₁ ∧ IsConnected B₂ ∧
    ∃ U : Set E, IsConnected U ∧ U ⊆ B₀ ∪ B₁

def theorem_6_23_statement {E : Type*} [TopologicalSpace E]
    (tile : Set E) (intersection : Set E) : Prop :=
  IsConnected tile ∧ intersection.Nonempty ∧
    ∃ x y, x ∈ intersection ∧ y ∈ intersection ∧ x ≠ y

structure FundamentalGroupNontrivialCriterion where
  subtile : Type*
  three_tile_intersection : Set subtile
  two_distinct_points : ∃ x y, x ∈ three_tile_intersection ∧
    y ∈ three_tile_intersection ∧ x ≠ y
  topology : TopologicalSpace subtile
  interior_point : (interior three_tile_intersection).Nonempty
  return_separation : ∃ U : Set subtile, IsConnected U ∧
    U ⊆ three_tile_intersection
  nontrivial_fundamental_group : ∃ x y : subtile, x ≠ y

def theorem_6_26_statement {E : Type*} [TopologicalSpace E]
    (tile : Set E) (intersection : Set E) (x : E) : Prop :=
  theorem_6_23_statement tile intersection ∧
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ¬ IsConnected (tile \ {x})

structure FundamentalGroupUncountabilityCriterion (fundamentalGroup : Type*)
    [TopologicalSpace fundamentalGroup] where
  uncountable : ¬ Countable fundamentalGroup
  nonfree : ∀ x y : fundamentalGroup, x = y
  not_locally_simply_connected : ∀ x : fundamentalGroup,
    ∃ U : Set fundamentalGroup, IsOpen U ∧ x ∈ U
  no_universal_cover : Nonempty fundamentalGroup

structure BoundaryWalkExpansionBlock (E : Type*) [AddCommGroup E]
    [Module ℝ E] where
  walk : ℕ → E
  leftLabels : ℕ → E
  rightLabels : ℕ → E
  point : E
  expansion : ∃ N, point =
      convergentWalkExpansion (0 : E →ₗ[ℝ] E) leftLabels N -
    convergentWalkExpansion (0 : E →ₗ[ℝ] E) rightLabels N

structure BoundaryWalkConverseBlock (E : Type*) [Norm E] [AddCommMonoid E]
    [Module ℝ E] where
  initial : E
  walk : ℕ → E
  recursive_step : ∀ n, walk (n + 1) = walk n
  bounded : ∀ n, ‖walk n‖ ≤ ‖initial‖ + 1
  limiting_expansion : ∃ N, initial = (Finset.range N).sum (fun k => walk k)

structure SRBoundaryNodeInduction (E A : Type*) where
  source : A × E × A
  targetNode : A × E × A
  pre : E
  suffix : E
  source_mem : ∃ x, x = source
  target_mem : ∃ x, x = targetNode
  type_one_or_two : pre = suffix ∨ pre ≠ suffix
  translation_update : targetNode = source

structure SRBoundaryIntersectionRecursion (E A : Type*) where
  node : A × E × A
  child : A × E × A → A × E × A
  label : A × E × A → E
  recursive_intersection : ∀ n, child n ∈ Set.range child
  gif_solution : ∀ n, label n ∈ Set.range label

structure TriplePointExpansionProof (E A : Type*) where
  node : A × E × A × E × A
  finite_graph : Set.Finite {node}
  three_walks : ∃ w₁ w₂ w₃ : ℕ → (A × E × A × E × A),
    w₁ 0 = node ∧ w₂ 0 = node ∧ w₃ 0 = node
  expansion : ∃ x : E, x = node.2.1
  intersection_equivalence : ∀ x : E, x = node.2.1 → x = node.2.1

def lemma_7_1_statement {E : Type*} (Q : Set E) : Prop :=
  ∀ x ∈ Q, ∃! y, y ∈ Q ∧ y = x

def definition_7_2_statement {E A : Type*}
    (G : QuadruplePointGraphDefinition E A) : Prop :=
  ∀ n ∈ G.nodes,
    ∃ w : ℕ → (A × E × A × E × A × E × A), w 0 = n

def locallySimplyConnectedAt {E : Type*} [TopologicalSpace E]
    (X : Set E) (x : E) : Prop :=
  ∀ U, IsOpen U → x ∈ U → ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConnected V

def isCutPoint {E : Type*} [TopologicalSpace E]
    (X : Set E) (x : E) : Prop :=
  ¬ IsConnected (X \ {x})

def isHomeomorphicToClosedDisk {E : Type*} [TopologicalSpace E]
    (X : Set E) : Prop :=
  Nonempty (X ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

def interiorComponent {E : Type*} [TopologicalSpace E]
    (tile component : Set E) : Prop :=
  IsConnected component ∧ component ⊆ interior tile

def interiorComponentClosure {E : Type*} [TopologicalSpace E]
    (tile component : Set E) : Set E :=
  closure {x | x ∈ component ∧ component ⊆ interior tile}

def proposition58Statement {E : Type*}
    (piece boundary : Set E) : Prop :=
  piece.Subsingleton → piece ⊆ boundary

/-- A zero-expansion graph containing only zero translations gives an
exclusive origin in the self-replicating translation system. -/
theorem exclusiveOrigin_of_zeroGraphOnlyOrigin
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : RauzyCentralTile.CentralTileSetup B)
    (hzero : zeroGraphOnlyOrigin T) :
    exclusiveOrigin T := by
  intro q hq hmem
  apply hzero ‖q.1‖ q
  exact ⟨hq, le_rfl, hmem⟩

/-- Conversely, exclusive origin rules out every nonzero node in every bounded
zero-expansion graph. -/
theorem zeroGraphOnlyOrigin_of_exclusiveOrigin
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : RauzyCentralTile.CentralTileSetup B)
    (hex : exclusiveOrigin T) :
    zeroGraphOnlyOrigin T := by
  intro R q hq
  exact hex q hq.1 hq.2.2

/-- The bounded zero-graph condition is exactly the semantic exclusive-origin
condition. -/
theorem zeroGraphOnlyOrigin_iff_exclusiveOrigin
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : RauzyCentralTile.CentralTileSetup B) :
    zeroGraphOnlyOrigin T ↔ exclusiveOrigin T :=
  ⟨exclusiveOrigin_of_zeroGraphOnlyOrigin T,
   zeroGraphOnlyOrigin_of_exclusiveOrigin T⟩

/-- Exclusive origin plus uniqueness among zero-translation labels gives a
proof-relevant unique origin cover. -/
theorem origin_cover_unique_of_exclusiveOrigin
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : RauzyCentralTile.CentralTileSetup B)
    (hex : exclusiveOrigin T)
    (q0 : ↥T.split.Hc × B)
    (hzeroUnique :
      ∀ q : ↥T.split.Hc × B, q ∈ T.srs → q.1 = 0 → q = q0) :
    ∀ q : ↥T.split.Hc × B, q ∈ T.srs →
      (0 : B → ℝ) ∈ translatedTile (T.subtile q.2) q.1.1 →
      q = q0 := by
  intro q hq hcover
  exact hzeroUnique q hq (hex q hq hcover)

/-- Ambient version of the self-replicating translation set. -/
def centralTileAmbientTranslations
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : RauzyCentralTile.CentralTileSetup B) :
    Set ((B → ℝ) × B) :=
  {q | ∃ r : ↥T.split.Hc × B, r ∈ T.srs ∧ q = (r.1.1, r.2)}

/-- A zero-expansion graph plus uniqueness of the zero label gives uniqueness
of the actual origin cover in ambient Rauzy space. -/
theorem centralTile_origin_cover_unique_of_zeroGraph
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : RauzyCentralTile.CentralTileSetup B)
    (hzero : zeroGraphOnlyOrigin T)
    (r0 : ↥T.split.Hc × B) (_hr0 : r0 ∈ T.srs)
    (hzeroUnique :
      ∀ r : ↥T.split.Hc × B, r ∈ T.srs → r.1 = 0 → r = r0) :
    ∀ q : (B → ℝ) × B,
      q ∈ centralTileAmbientTranslations T →
      (0 : B → ℝ) ∈ translatedTile (T.subtile q.2) q.1 →
      q = (r0.1.1, r0.2) := by
  intro q hq hcover
  rcases hq with ⟨r, hr, rfl⟩
  have hex := exclusiveOrigin_of_zeroGraphOnlyOrigin T hzero
  have hrzero : r.1 = 0 := hex r hr hcover
  have hrr0 := hzeroUnique r hr hrzero
  subst r
  rfl

/-- **Zero graph + constant-multiplicity cover ⇒ degree-one tiling.** -/
theorem centralTile_isTiling_of_zeroGraph_and_multipleTiling
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : RauzyCentralTile.CentralTileSetup B)
    (hzero : zeroGraphOnlyOrigin T)
    (r0 : ↥T.split.Hc × B) (hr0 : r0 ∈ T.srs)
    (_hr0zero : r0.1 = 0)
    (hzeroUnique :
      ∀ r : ↥T.split.Hc × B, r ∈ T.srs → r.1 = 0 → r = r0)
    (horigin :
      (0 : B → ℝ) ∈ translatedTile (T.subtile r0.2) r0.1.1)
    (p : ℕ)
    (hmulti : isMultipleTiling T.subtile
      (centralTileAmbientTranslations T) p) :
    isTiling T.subtile (centralTileAmbientTranslations T) := by
  apply isTiling_of_isMultipleTiling_of_uniqueCover
    T.subtile (centralTileAmbientTranslations T) p hmulti
    (0 : B → ℝ) (r0.1.1, r0.2)
  · exact ⟨r0, hr0, rfl⟩
  · exact horigin
  · exact centralTile_origin_cover_unique_of_zeroGraph
      T hzero r0 hr0 hzeroUnique

/-- Region form of the central-tile criterion: a multiple tiling that is exact on a region
`Ω` containing the origin, with the zero-expansion graph having only the origin, is a tiling
on `Ω`.  The exact count is claimed only where it is true of tiles that touch along
boundaries; covering still holds on all of the carrier. -/
theorem centralTile_isTilingOn_of_zeroGraph_and_multipleTilingOn
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : RauzyCentralTile.CentralTileSetup B)
    (hzero : zeroGraphOnlyOrigin T)
    (r0 : ↥T.split.Hc × B) (hr0 : r0 ∈ T.srs)
    (_hr0zero : r0.1 = 0)
    (hzeroUnique :
      ∀ r : ↥T.split.Hc × B, r ∈ T.srs → r.1 = 0 → r = r0)
    (horigin :
      (0 : B → ℝ) ∈ translatedTile (T.subtile r0.2) r0.1.1)
    (Ω : Set (B → ℝ)) (h0Ω : (0 : B → ℝ) ∈ Ω)
    (p : ℕ)
    (hmulti : isMultipleTilingOn Ω T.subtile
      (centralTileAmbientTranslations T) p) :
    isTilingOn Ω T.subtile (centralTileAmbientTranslations T) := by
  apply isTilingOn_of_isMultipleTilingOn_of_uniqueCover Ω
    T.subtile (centralTileAmbientTranslations T) p hmulti
    (0 : B → ℝ) h0Ω (r0.1.1, r0.2)
  · exact ⟨r0, hr0, rfl⟩
  · exact horigin
  · exact centralTile_origin_cover_unique_of_zeroGraph
      T hzero r0 hr0 hzeroUnique

/-- A zero-coordinate canonical translation is literally zero in ambient space. -/
theorem centralTile_canonical_translation_eq_zero
    {B : Type*} [Fintype B] [DecidableEq B]
    (T : RauzyCentralTile.CentralTileSetup B)
    (r0 : ↥T.split.Hc × B) (hr0zero : r0.1 = 0) :
    r0.1.1 = (0 : B → ℝ) := by
  exact congrArg Subtype.val hr0zero

end RauzyBoundaryGraph
end Foundations
