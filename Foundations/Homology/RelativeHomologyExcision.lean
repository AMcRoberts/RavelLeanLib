import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance
import Foundations.Homology.BarycentricSubdivision

namespace Foundations.Homology.RelativeHomologyExcision
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.BarycentricSubdivision

variable {X : Type*} [TopologicalSpace X]

/-! ## JCT-4 — Relative homology and excision

/-! **Plain-language purpose of this block.**
Relative homology H_*(X,A) formally treats chains contained in A as zero. Excision says that
deleting a subset lying safely in the interior of A does not change H_*(X,A). The implementation
uses the small-simplices theorem to decompose chains according to an open cover, compares quotient
chain complexes, and then descends the comparison to homology.
-/

Relative chains, exactness of a pair, supported representatives, complement corestriction, and excision interfaces.
-/

/-! ## §4 relative chains — independent algebraic lane

This section can be developed independently of the remaining quantitative
small-simplices estimate.  Relative chains are the quotient of singular chains
by the image of chains in the subspace.  The ordinary boundary descends because
inclusion is a chain map.  Relative homology is then formed with the same
set-level `ker/range/quotient` construction used for absolute homology.
-/

noncomputable def subspaceInclusion (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def subspaceChains (A : Set X) (n : ℕ) : Submodule ℤ (SingularChain n X) :=
  LinearMap.range (chainMap n (subspaceInclusion (X := X) A))

abbrev RelChain (A : Set X) (n : ℕ) : Type _ :=
  SingularChain n X ⧸ subspaceChains (X := X) A n

noncomputable instance relChainAddCommGroup (A : Set X) (n : ℕ) :
    AddCommGroup (RelChain (X := X) A n) := inferInstance

noncomputable instance relChainModule (A : Set X) (n : ℕ) :
    Module ℤ (RelChain (X := X) A n) := inferInstance

noncomputable def relQuotient (A : Set X) (n : ℕ) :
    SingularChain n X →ₗ[ℤ] RelChain (X := X) A n :=
  (subspaceChains (X := X) A n).mkQ

@[simp] lemma relQuotient_apply (A : Set X) (n : ℕ) (c : SingularChain n X) :
    relQuotient (X := X) A n c = Submodule.Quotient.mk c := rfl

lemma partial_subspaceChains {A : Set X} (n : ℕ) :
    subspaceChains (X := X) A (n + 1) ≤
      Submodule.comap (chainBoundary (X := X) n) (subspaceChains (X := X) A n) := by
  intro c hc
  rcases hc with ⟨d, rfl⟩
  have hb := LinearMap.congr_fun
    (chainMap_boundary (X := A) n (subspaceInclusion (X := X) A)) d
  simp only [LinearMap.comp_apply] at hb
  refine ⟨chainBoundary (X := A) n d, ?_⟩
  exact hb

noncomputable def relBoundary (A : Set X) (n : ℕ) :
    RelChain (X := X) A (n + 1) →ₗ[ℤ] RelChain (X := X) A n :=
  Submodule.mapQ
    (subspaceChains (X := X) A (n + 1))
    (subspaceChains (X := X) A n)
    (chainBoundary (X := X) n)
    (partial_subspaceChains (X := X) (A := A) n)

@[simp] lemma relBoundary_mk (A : Set X) (n : ℕ) (c : SingularChain (n + 1) X) :
    relBoundary (X := X) A n (relQuotient (X := X) A (n + 1) c) =
      relQuotient (X := X) A n (chainBoundary (X := X) n c) := by
  rfl

lemma relBoundary_boundary {A : Set X} (n : ℕ) :
    (relBoundary (X := X) A n).comp (relBoundary (X := X) A (n + 1)) = 0 := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  simp only [LinearMap.comp_apply, ← relQuotient_apply, relBoundary_mk,
    LinearMap.zero_apply]
  have hbb := LinearMap.congr_fun (chainBoundary_comp_chainBoundary (X := X) n) c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
  rw [hbb, map_zero]

noncomputable def relCycles (A : Set X) : (n : ℕ) → Submodule ℤ (RelChain (X := X) A n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (relBoundary (X := X) A n)

noncomputable def relBoundaries (A : Set X) (n : ℕ) :
    Submodule ℤ (RelChain (X := X) A n) :=
  LinearMap.range (relBoundary (X := X) A n)

abbrev RelHomology (A : Set X) (n : ℕ) : Type _ :=
  (relCycles (X := X) A n : Submodule ℤ (RelChain (X := X) A n)) ⧸
    (relBoundaries (X := X) A n).comap (relCycles (X := X) A n).subtype

noncomputable instance relHomologyAddCommGroup (A : Set X) (n : ℕ) :
    AddCommGroup (RelHomology (X := X) A n) := inferInstance

noncomputable instance relHomologyModule (A : Set X) (n : ℕ) :
    Module ℤ (RelHomology (X := X) A n) := inferInstance

noncomputable def relHomologyClass (A : Set X) (n : ℕ)
    (c : RelChain (X := X) A n) (hc : c ∈ relCycles (X := X) A n) :
    RelHomology (X := X) A n :=
  Submodule.Quotient.mk ⟨c, hc⟩

lemma relBoundary_mem_relCycles {A : Set X} (n : ℕ)
    (c : RelChain (X := X) A (n + 1)) :
    relBoundary (X := X) A n c ∈ relCycles (X := X) A n := by
  cases n with
  | zero => simp [relCycles]
  | succ n =>
      change relBoundary (X := X) A n
        (relBoundary (X := X) A (n + 1) c) = 0
      have h := LinearMap.congr_fun (relBoundary_boundary (X := X) (A := A) n) c
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h

/-!
Auxiliary estimate (metric subdivision lane): if the next quantitative proof gets
stuck on identifying the extremal child simplex, instantiate the *linear*
subdivision over rational vertex coordinates for dimensions 1, 2, and 3 and dump:
  1. every generator in `linSubdivide n (single (linStdVertices n) 1)`,
  2. the vertex coordinates of each generator,
  3. for each generator, the largest pairwise squared Euclidean distance.
The useful observation is the exact rational contraction factor and which pair
of barycenters realizes it.  Do not dump singular maps into an arbitrary X;
this witness is only about the universal affine simplex in `Δⁿ`.
-/


/-! ### §4a: the canonical map from absolute to relative homology -/

lemma relQuotient_boundary (A : Set X) (n : ℕ) :
    (relBoundary (X := X) A n).comp (relQuotient (X := X) A (n + 1)) =
      (relQuotient (X := X) A n).comp (chainBoundary (X := X) n) := by
  apply LinearMap.ext
  intro c
  rfl

noncomputable def absToRelCycleMap (A : Set X) (n : ℕ) :
    cycles (X := X) n →ₗ[ℤ] relCycles (X := X) A n :=
  ((relQuotient (X := X) A n).domRestrict (cycles (X := X) n)).codRestrict
    (relCycles (X := X) A n) (by
      intro c
      cases n with
      | zero => simp [relCycles]
      | succ n =>
          change relBoundary (X := X) A n (relQuotient (X := X) A (n + 1) c) = 0
          rw [relBoundary_mk]
          rw [c.property, map_zero])

lemma absToRelCycleMap_boundary (A : Set X) (n : ℕ) :
    (boundaries (X := X) n).comap (cycles (X := X) n).subtype ≤
      ((relBoundaries (X := X) A n).comap (relCycles (X := X) A n).subtype).comap
        (absToRelCycleMap (X := X) A n) := by
  intro c hc
  rcases hc with ⟨d, hd⟩
  refine ⟨relQuotient (X := X) A (n + 1) d, ?_⟩
  change relBoundary (X := X) A n (relQuotient (X := X) A (n + 1) d) =
    relQuotient (X := X) A n ((cycles (X := X) n).subtype c)
  rw [relBoundary_mk, ← hd]

noncomputable def absToRelHomology (A : Set X) (n : ℕ) :
    Homology n X →ₗ[ℤ] RelHomology (X := X) A n :=
  Submodule.mapQ
    ((boundaries (X := X) n).comap (cycles (X := X) n).subtype)
    ((relBoundaries (X := X) A n).comap (relCycles (X := X) A n).subtype)
    (absToRelCycleMap (X := X) A n)
    (absToRelCycleMap_boundary (X := X) A n)

@[simp] lemma absToRelHomology_mk (A : Set X) (n : ℕ)
    (c : SingularChain n X) (hc : c ∈ cycles (X := X) n) :
    absToRelHomology (X := X) A n (homologyClass n c hc) =
      relHomologyClass (X := X) A n
        (relQuotient (X := X) A n c)
        ((absToRelCycleMap (X := X) A n ⟨c, hc⟩).property) := by
  rfl

noncomputable def subspaceHomologyMap (A : Set X) (n : ℕ) :
    Homology n A →ₗ[ℤ] Homology n X :=
  homologyMap n (subspaceInclusion (X := X) A)


/-! ### §4b: chain-level exactness data for the pair

These are the quotient facts needed before constructing the connecting map.  They are
independent of the remaining small-simplices/excision geometry.
-/

@[simp] lemma relQuotient_chainMap_subspace_zero (A : Set X) (n : ℕ)
    (d : SingularChain n A) :
    relQuotient (X := X) A n
        (chainMap n (subspaceInclusion (X := X) A) d) = 0 := by
  rw [relQuotient_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨d, rfl⟩

lemma ker_relQuotient (A : Set X) (n : ℕ) :
    LinearMap.ker (relQuotient (X := X) A n) = subspaceChains (X := X) A n := by
  ext c
  simp only [LinearMap.mem_ker, relQuotient_apply, Submodule.Quotient.mk_eq_zero]

lemma relQuotient_surjective (A : Set X) (n : ℕ) :
    Function.Surjective (relQuotient (X := X) A n) := by
  exact (subspaceChains (X := X) A n).mkQ_surjective


lemma subspaceSimplexMap_injective (A : Set X) (n : ℕ) :
    Function.Injective
      (fun σ : SingularSimplex n A => (subspaceInclusion (X := X) A).comp σ) := by
  intro σ τ h
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  exact DFunLike.congr_fun h t

lemma chainMap_subspaceInclusion_injective (A : Set X) (n : ℕ) :
    Function.Injective (chainMap n (subspaceInclusion (X := X) A)) := by
  unfold chainMap
  exact Finsupp.mapDomain_injective (subspaceSimplexMap_injective (X := X) A n)

lemma range_subspaceHomology_chain_eq_ker_relQuotient (A : Set X) (n : ℕ) :
    LinearMap.range (chainMap n (subspaceInclusion (X := X) A)) =
      LinearMap.ker (relQuotient (X := X) A n) := by
  rw [ker_relQuotient]
  rfl

lemma relCycle_has_boundary_lift (A : Set X) (n : ℕ)
    (q : RelChain (X := X) A (n + 1))
    (hq : q ∈ relCycles (X := X) A (n + 1)) :
    ∃ c : SingularChain (n + 1) X,
      relQuotient (X := X) A (n + 1) c = q ∧
      ∃ d : SingularChain n A,
        chainMap n (subspaceInclusion (X := X) A) d = chainBoundary (X := X) n c := by
  rcases relQuotient_surjective (X := X) A (n + 1) q with ⟨c, hc⟩
  refine ⟨c, hc, ?_⟩
  change relBoundary (X := X) A n q = 0 at hq
  rw [← hc, relBoundary_mk] at hq
  have hm : chainBoundary (X := X) n c ∈ subspaceChains (X := X) A n := by
    rw [← ker_relQuotient (X := X) A n]
    exact hq
  exact hm

lemma boundaryLift_is_cycle (A : Set X) (n : ℕ)
    (c : SingularChain (n + 1) X) (d : SingularChain n A)
    (hd : chainMap n (subspaceInclusion (X := X) A) d = chainBoundary (X := X) n c) :
    d ∈ cycles (X := A) n := by
  cases n with
  | zero => simp [cycles]
  | succ n =>
      change chainBoundary (X := A) n d = 0
      apply chainMap_subspaceInclusion_injective (X := X) A n
      have hb := LinearMap.congr_fun
        (chainMap_boundary (X := A) n (subspaceInclusion (X := X) A)) d
      have hbb := LinearMap.congr_fun (chainBoundary_comp_chainBoundary (X := X) n) c
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hb hbb
      rw [hb]
      rw [hd, hbb, map_zero]


/-! The next definitions choose representatives only as scaffolding for the hand-built
connecting homomorphism.  The eventual quotient proof must show the resulting homology
class is independent of both choices before it is exposed as a linear map. -/

noncomputable def relCycleRepresentative (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1)) : SingularChain (n + 1) X :=
  Classical.choose (relCycle_has_boundary_lift (X := X) A n q q.property)

lemma relCycleRepresentative_spec (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1)) :
    relQuotient (X := X) A (n + 1) (relCycleRepresentative (X := X) A n q) = q :=
  (Classical.choose_spec (relCycle_has_boundary_lift (X := X) A n q q.property)).1

noncomputable def relCycleBoundaryLift (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1)) : SingularChain n A :=
  Classical.choose
    (Classical.choose_spec
      (relCycle_has_boundary_lift (X := X) A n q q.property)).2

lemma relCycleBoundaryLift_spec (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1)) :
    chainMap n (subspaceInclusion (X := X) A)
        (relCycleBoundaryLift (X := X) A n q) =
      chainBoundary (X := X) n (relCycleRepresentative (X := X) A n q) :=
  Classical.choose_spec
    (Classical.choose_spec
      (relCycle_has_boundary_lift (X := X) A n q q.property)).2

lemma relCycleBoundaryLift_mem_cycles (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1)) :
    relCycleBoundaryLift (X := X) A n q ∈ cycles (X := A) n := by
  exact boundaryLift_is_cycle (X := X) A n
    (relCycleRepresentative (X := X) A n q)
    (relCycleBoundaryLift (X := X) A n q)
    (relCycleBoundaryLift_spec (X := X) A n q)

noncomputable def relConnectingClass (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1)) : Homology n A :=
  homologyClass n (relCycleBoundaryLift (X := X) A n q)
    (relCycleBoundaryLift_mem_cycles (X := X) A n q)

lemma absToRelHomology_subspace_zero (A : Set X) (n : ℕ)
    (c : SingularChain n A) (hc : c ∈ cycles (X := A) n) :
    absToRelHomology (X := X) A n
        (homologyMap n (subspaceInclusion (X := X) A) (homologyClass n c hc)) = 0 := by
  show Submodule.Quotient.mk
      (absToRelCycleMap (X := X) A n
        (cycleMap n (subspaceInclusion (X := X) A)
          (⟨c, hc⟩ : cycles (X := A) n))) = 0
  have hq : relQuotient (X := X) A n
      (chainMap n (subspaceInclusion (X := X) A) c) = 0 :=
    relQuotient_chainMap_subspace_zero (X := X) A n c
  have hz : absToRelCycleMap (X := X) A n
      (cycleMap n (subspaceInclusion (X := X) A) ⟨c, hc⟩) = 0 := by
    apply Subtype.ext
    exact hq
  rw [hz]
  rfl

lemma absToRelHomology_comp_subspaceHomologyMap (A : Set X) (n : ℕ) :
    (absToRelHomology (X := X) A n).comp
        (subspaceHomologyMap (X := X) A n) = 0 := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro c
  rcases c with ⟨c, hc⟩
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, subspaceHomologyMap] using
    (show absToRelHomology (X := X) A n
        (homologyMap n (subspaceInclusion (X := X) A)
          (Submodule.Quotient.mk ⟨c, hc⟩)) = 0 from
      absToRelHomology_subspace_zero (X := X) A n c hc)

/-!
Auxiliary estimate (remaining §3 metric lane): the contraction constant is already known
(`n/(n+1)`).  What is now useful is the *combinatorial normal form* of a child simplex.
Instantiate `linSubdivide n (single (linStdVertices n) 1)` over rational barycentric
coordinates for n = 2,3,4.  For every child generator, dump each vertex as the barycenter
of the subset/face of original vertices that produced it, and dump the cardinalities of
those nested subsets in vertex order.  We want to observe/prove that each child is a flag
of nested nonempty faces; that description is the clean route to the `n/(n+1)` mesh bound.
Do not optimize numerically here—the needed witness is the nested-face/cardinality pattern.
-/


/-! ### §4c: first connecting-map exactness and well-definedness facts -/

lemma subspaceHomologyMap_relConnectingClass_zero (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1)) :
    subspaceHomologyMap (X := X) A n (relConnectingClass (X := X) A n q) = 0 := by
  unfold subspaceHomologyMap relConnectingClass
  show Submodule.Quotient.mk
      (cycleMap n (subspaceInclusion (X := X) A)
        ⟨relCycleBoundaryLift (X := X) A n q,
          relCycleBoundaryLift_mem_cycles (X := X) A n q⟩) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  show chainMap n (subspaceInclusion (X := X) A)
      (relCycleBoundaryLift (X := X) A n q) ∈ boundaries (X := X) n
  rw [relCycleBoundaryLift_spec]
  exact ⟨relCycleRepresentative (X := X) A n q, rfl⟩

lemma boundaryLift_homologyClass_eq_of_subspace_difference (A : Set X) (n : ℕ)
    (c c' : SingularChain (n + 1) X) (d d' : SingularChain n A) (e : SingularChain (n + 1) A)
    (hd : chainMap n (subspaceInclusion (X := X) A) d = chainBoundary (X := X) n c)
    (hd' : chainMap n (subspaceInclusion (X := X) A) d' = chainBoundary (X := X) n c')
    (he : chainMap (n + 1) (subspaceInclusion (X := X) A) e = c - c') :
    homologyClass n d (boundaryLift_is_cycle (X := X) A n c d hd) =
      homologyClass n d' (boundaryLift_is_cycle (X := X) A n c' d' hd') := by
  apply (Submodule.Quotient.eq _).2
  change d - d' ∈ boundaries (X := A) n
  refine ⟨e, ?_⟩
  have hde : chainBoundary (X := A) n e = d - d' := by
    apply chainMap_subspaceInclusion_injective (X := X) A n
    have hb := LinearMap.congr_fun
      (chainMap_boundary (X := A) n (subspaceInclusion (X := X) A)) e
    simp only [LinearMap.comp_apply] at hb
    simp only [hb, he, map_sub, hd, hd']
  exact hde

lemma boundaryLift_homologyClass_eq_of_relQuotient_eq (A : Set X) (n : ℕ)
    (c c' : SingularChain (n + 1) X) (d d' : SingularChain n A)
    (hq : relQuotient (X := X) A (n + 1) c = relQuotient (X := X) A (n + 1) c')
    (hd : chainMap n (subspaceInclusion (X := X) A) d = chainBoundary (X := X) n c)
    (hd' : chainMap n (subspaceInclusion (X := X) A) d' = chainBoundary (X := X) n c') :
    homologyClass n d (boundaryLift_is_cycle (X := X) A n c d hd) =
      homologyClass n d' (boundaryLift_is_cycle (X := X) A n c' d' hd') := by
  have hm : c - c' ∈ subspaceChains (X := X) A (n + 1) := by
    apply (Submodule.Quotient.eq _).1
    simpa only [relQuotient_apply] using hq
  rcases hm with ⟨e, he⟩
  exact boundaryLift_homologyClass_eq_of_subspace_difference (X := X) A n
    c c' d d' e hd hd' he

/-!
Auxiliary estimate (metric flag lane): the exhaustive ℚ sweep already established that
children correspond to complete flags of nonempty faces with cardinalities n+1,n,...,1.
If the formal contraction proof stalls on choosing the "new vertex" at one flag step,
instantiate n=2,3,4 and dump, for every consecutive pair of flag subsets S ⊋ T:
  * the unique element of S \ T,
  * |S| and |T|,
  * the barycentric coordinate difference bary(S)-bary(T).
We want the proof to expose the coordinate formula
  bary(S)-bary(T) = (1/|S|)·e_new - (1/(|S||T|))·sum_{j∈T} e_j
(up to the chosen orientation), which is the telescoping ingredient for the n/(n+1) bound.
-/


/-! ### §4d: exactness consequences at the relative and subspace terms -/

lemma relConnectingClass_absToRelCycle_zero (A : Set X) (n : ℕ)
    (c : SingularChain (n + 1) X) (hc : c ∈ cycles (X := X) (n + 1)) :
    relConnectingClass (X := X) A n
        (absToRelCycleMap (X := X) A (n + 1)
          (⟨c, hc⟩ : cycles (X := X) (n + 1))) = 0 := by
  let q : relCycles (X := X) A (n + 1) :=
    absToRelCycleMap (X := X) A (n + 1)
      (⟨c, hc⟩ : cycles (X := X) (n + 1))
  have hq : relQuotient (X := X) A (n + 1)
      (relCycleRepresentative (X := X) A n q) =
      relQuotient (X := X) A (n + 1) c := by
    simpa [q, absToRelCycleMap] using relCycleRepresentative_spec (X := X) A n q
  have hd0 : chainMap n (subspaceInclusion (X := X) A) (0 : SingularChain n A) =
      chainBoundary (X := X) n c := by
    rw [map_zero, hc]
  have hclass := boundaryLift_homologyClass_eq_of_relQuotient_eq (X := X) A n
    (relCycleRepresentative (X := X) A n q) c
    (relCycleBoundaryLift (X := X) A n q) 0 hq
    (relCycleBoundaryLift_spec (X := X) A n q) hd0
  change homologyClass n (relCycleBoundaryLift (X := X) A n q)
      (relCycleBoundaryLift_mem_cycles (X := X) A n q) = 0
  have hmem := (Submodule.Quotient.eq _).1 hclass
  simpa [q, relConnectingClass, homologyClass] using hmem

lemma relConnectingClass_absToRelHomology_mk_zero (A : Set X) (n : ℕ)
    (c : SingularChain (n + 1) X) (hc : c ∈ cycles (X := X) (n + 1)) :
    relConnectingClass (X := X) A n
      (absToRelCycleMap (X := X) A (n + 1)
          (⟨c, hc⟩ : cycles (X := X) (n + 1))) = 0 :=
  relConnectingClass_absToRelCycle_zero (X := X) A n c hc


/-! ##  more §4 exactness data

The next lemma packages the algebraic content of a vanishing subspace homology class
without making any choice of relative representative yet.  It is the chain-level input
for exactness at `H_n(A)` once the connecting homomorphism has been descended to the
relative-homology quotient.
-/

lemma subspaceHomologyClass_zero_has_boundary (A : Set X) (n : ℕ)
    (d : SingularChain n A) (hd : d ∈ cycles (X := A) n)
    (hz : subspaceHomologyMap (X := X) A n (homologyClass n d hd) = 0) :
    ∃ c : SingularChain (n + 1) X,
      chainBoundary (X := X) n c = chainMap n (subspaceInclusion (X := X) A) d := by
  have hz' : Submodule.Quotient.mk
      (cycleMap n (subspaceInclusion (X := X) A)
        (⟨d, hd⟩ : cycles (X := A) n)) = 0 := hz
  rw [Submodule.Quotient.mk_eq_zero] at hz'
  have hz'' : chainMap n (subspaceInclusion (X := X) A) d ∈
      boundaries (X := X) n := hz'
  rcases hz'' with ⟨c, hc⟩
  exact ⟨c, hc⟩

lemma boundary_preimage_gives_relative_cycle (A : Set X) (n : ℕ)
    (d : SingularChain n A) (c : SingularChain (n + 1) X)
    (hc : chainBoundary (X := X) n c =
      chainMap n (subspaceInclusion (X := X) A) d) :
    relQuotient (X := X) A (n + 1) c ∈ relCycles (X := X) A (n + 1) := by
  change relBoundary (X := X) A n
      (relQuotient (X := X) A (n + 1) c) = 0
  rw [relBoundary_mk, hc, relQuotient_chainMap_subspace_zero]

lemma relConnectingClass_of_boundary_preimage (A : Set X) (n : ℕ)
    (d : SingularChain n A) (hd : d ∈ cycles (X := A) n)
    (c : SingularChain (n + 1) X)
    (hc : chainBoundary (X := X) n c =
      chainMap n (subspaceInclusion (X := X) A) d) :
    relConnectingClass (X := X) A n
        (⟨relQuotient (X := X) A (n + 1) c,
          boundary_preimage_gives_relative_cycle (X := X) A n d c hc⟩ :
          relCycles (X := X) A (n + 1)) =
      homologyClass n d hd := by
  let q : relCycles (X := X) A (n + 1) :=
    ⟨relQuotient (X := X) A (n + 1) c,
      boundary_preimage_gives_relative_cycle (X := X) A n d c hc⟩
  have hq : relQuotient (X := X) A (n + 1)
      (relCycleRepresentative (X := X) A n q) =
      relQuotient (X := X) A (n + 1) c := by
    simpa [q] using relCycleRepresentative_spec (X := X) A n q
  have hd' : chainMap n (subspaceInclusion (X := X) A) d =
      chainBoundary (X := X) n c := hc.symm
  have hclass := boundaryLift_homologyClass_eq_of_relQuotient_eq (X := X) A n
    (relCycleRepresentative (X := X) A n q) c
    (relCycleBoundaryLift (X := X) A n q) d hq
    (relCycleBoundaryLift_spec (X := X) A n q) hd'
  simpa [q, relConnectingClass] using hclass


/-! ##  §4 exactness data without quotient rewriting -/

lemma subspaceHomologyMap_homologyClass_zero_iff_boundary (A : Set X) (n : ℕ)
    (d : SingularChain n A) (hd : d ∈ cycles (X := A) n) :
    subspaceHomologyMap (X := X) A n (homologyClass n d hd) = 0 ↔
      ∃ c : SingularChain (n + 1) X,
        chainBoundary (X := X) n c = chainMap n (subspaceInclusion (X := X) A) d := by
  constructor
  · exact subspaceHomologyClass_zero_has_boundary (X := X) A n d hd
  · rintro ⟨c, hc⟩
    unfold subspaceHomologyMap
    show Submodule.Quotient.mk
        (cycleMap n (subspaceInclusion (X := X) A)
          (⟨d, hd⟩ : cycles (X := A) n)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    show chainMap n (subspaceInclusion (X := X) A) d ∈ boundaries (X := X) n
    exact ⟨c, hc⟩

lemma relConnectingClass_surjects_onto_subspace_kernel (A : Set X) (n : ℕ)
    (d : SingularChain n A) (hd : d ∈ cycles (X := A) n)
    (hz : subspaceHomologyMap (X := X) A n (homologyClass n d hd) = 0) :
    ∃ q : relCycles (X := X) A (n + 1),
      relConnectingClass (X := X) A n q = homologyClass n d hd := by
  rcases subspaceHomologyClass_zero_has_boundary (X := X) A n d hd hz with ⟨c, hc⟩
  let q : relCycles (X := X) A (n + 1) :=
    ⟨relQuotient (X := X) A (n + 1) c,
      boundary_preimage_gives_relative_cycle (X := X) A n d c hc⟩
  refine ⟨q, ?_⟩
  simpa [q] using relConnectingClass_of_boundary_preimage (X := X) A n d hd c hc


/-! ##  §4 exactness packaging -/

lemma subspaceHomologyMap_homologyClass_mem_kernel (A : Set X) (n : ℕ)
    (d : SingularChain n A) (hd : d ∈ cycles (X := A) n)
    (hz : ∃ c : SingularChain (n + 1) X,
      chainBoundary (X := X) n c = chainMap n (subspaceInclusion (X := X) A) d) :
    subspaceHomologyMap (X := X) A n (homologyClass n d hd) = 0 := by
  exact (subspaceHomologyMap_homologyClass_zero_iff_boundary
    (X := X) A n d hd).2 hz

lemma subspaceKernel_has_relative_connecting_preimage (A : Set X) (n : ℕ)
    (d : SingularChain n A) (hd : d ∈ cycles (X := A) n)
    (hz : subspaceHomologyMap (X := X) A n (homologyClass n d hd) = 0) :
    ∃ q : relCycles (X := X) A (n + 1),
      relConnectingClass (X := X) A n q = homologyClass n d hd :=
  relConnectingClass_surjects_onto_subspace_kernel (X := X) A n d hd hz

/-!
The next §4 hard step is quotient descent: prove that `relConnectingClass` kills relative
boundaries (equivalently, is constant on representatives differing by a relative
boundary), then package it as a linear map `RelHomology (n+1) →ₗ[ℤ] Homology n A`.
All chain-level lift existence and the exactness witness at `H_n(A)` are already present,
so no new choice principle is required beyond the existing representative machinery.
-/


/-! ##  §4 exactness at the subspace term -/

lemma relConnectingClass_hits_iff_subspaceHomologyClass_zero (A : Set X) (n : ℕ)
    (d : SingularChain n A) (hd : d ∈ cycles (X := A) n) :
    (∃ q : relCycles (X := X) A (n + 1),
        relConnectingClass (X := X) A n q = homologyClass n d hd) ↔
      subspaceHomologyMap (X := X) A n (homologyClass n d hd) = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    rw [← hq]
    exact subspaceHomologyMap_relConnectingClass_zero (X := X) A n q
  · intro hz
    exact subspaceKernel_has_relative_connecting_preimage (X := X) A n d hd hz

/-!
This is the representative-level exactness statement at `H_n(A)`.  Once
`relConnectingClass` is descended through relative boundaries to an honest linear map
`RelHomology (n+1) →ₗ[ℤ] Homology n A`, this lemma becomes the corresponding kernel/image
half of the long exact sequence without any new chain-level existence argument.
-/


/-! ##  §4 connecting-class algebra before quotient descent

The arbitrary representative choices are eliminated from calculations by the following
comparison lemma: any absolute representative of a relative cycle, together with any
subspace boundary lift, computes the same connecting class.  Additivity and scalar
compatibility can then be proved using explicit sums/scalar multiples of representatives.
-/

lemma relConnectingClass_eq_of_boundary_lift (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1))
    (c : SingularChain (n + 1) X) (d : SingularChain n A)
    (hq : relQuotient (X := X) A (n + 1) c = q)
    (hd : chainMap n (subspaceInclusion (X := X) A) d =
      chainBoundary (X := X) n c) :
    relConnectingClass (X := X) A n q =
      homologyClass n d (boundaryLift_is_cycle (X := X) A n c d hd) := by
  unfold relConnectingClass
  exact boundaryLift_homologyClass_eq_of_relQuotient_eq (X := X) A n
    (relCycleRepresentative (X := X) A n q) c
    (relCycleBoundaryLift (X := X) A n q) d
    (by rw [relCycleRepresentative_spec, hq])
    (relCycleBoundaryLift_spec (X := X) A n q) hd

lemma relConnectingClass_zero (A : Set X) (n : ℕ) :
    relConnectingClass (X := X) A n (0 : relCycles (X := X) A (n + 1)) = 0 := by
  let c : SingularChain (n + 1) X := 0
  let d : SingularChain n A := 0
  have hq : relQuotient (X := X) A (n + 1) c =
      (0 : relCycles (X := X) A (n + 1)) := by
    simp [c]
  have hd : chainMap n (subspaceInclusion (X := X) A) d =
      chainBoundary (X := X) n c := by simp [c, d]
  rw [relConnectingClass_eq_of_boundary_lift (X := X) A n _ c d hq hd]
  rfl

lemma relConnectingClass_add (A : Set X) (n : ℕ)
    (q r : relCycles (X := X) A (n + 1)) :
    relConnectingClass (X := X) A n (q + r) =
      relConnectingClass (X := X) A n q + relConnectingClass (X := X) A n r := by
  let c : SingularChain (n + 1) X :=
    relCycleRepresentative (X := X) A n q + relCycleRepresentative (X := X) A n r
  let d : SingularChain n A :=
    relCycleBoundaryLift (X := X) A n q + relCycleBoundaryLift (X := X) A n r
  have hq : relQuotient (X := X) A (n + 1) c = q + r := by
    simp only [c, map_add, relCycleRepresentative_spec]
  have hd : chainMap n (subspaceInclusion (X := X) A) d =
      chainBoundary (X := X) n c := by
    simp only [c, d, map_add, relCycleBoundaryLift_spec]
  rw [relConnectingClass_eq_of_boundary_lift (X := X) A n (q + r) c d hq hd]
  unfold relConnectingClass homologyClass
  rfl

lemma relConnectingClass_smul (A : Set X) (n : ℕ) (a : ℤ)
    (q : relCycles (X := X) A (n + 1)) :
    relConnectingClass (X := X) A n (a • q) =
      a • relConnectingClass (X := X) A n q := by
  let c : SingularChain (n + 1) X := a • relCycleRepresentative (X := X) A n q
  let d : SingularChain n A := a • relCycleBoundaryLift (X := X) A n q
  have hq : relQuotient (X := X) A (n + 1) c = a • q := by
    simp only [c, map_smul, relCycleRepresentative_spec]
  have hd : chainMap n (subspaceInclusion (X := X) A) d =
      chainBoundary (X := X) n c := by
    simp only [c, d, map_smul, relCycleBoundaryLift_spec]
  rw [relConnectingClass_eq_of_boundary_lift (X := X) A n (a • q) c d hq hd]
  unfold relConnectingClass homologyClass
  rfl

noncomputable def relConnectingCycleMap (A : Set X) (n : ℕ) :
    relCycles (X := X) A (n + 1) →ₗ[ℤ] Homology n A where
  toFun := relConnectingClass (X := X) A n
  map_add' := relConnectingClass_add (X := X) A n
  map_smul' := relConnectingClass_smul (X := X) A n

@[simp] lemma relConnectingCycleMap_apply (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1)) :
    relConnectingCycleMap (X := X) A n q = relConnectingClass (X := X) A n q := rfl

/-!
The remaining descent step is now purely quotient algebra: prove
`(relBoundaries A (n+1)).comap (relCycles A (n+1)).subtype ≤ ker relConnectingCycleMap`
and lift this linear map through the quotient defining `RelHomology`.  No further
representative-additivity proof should be needed.
-/


/-! ##  descend the connecting map to relative homology -/

lemma relConnectingCycleMap_boundary (A : Set X) (n : ℕ) :
    (relBoundaries (X := X) A (n + 1)).comap
        (relCycles (X := X) A (n + 1)).subtype ≤
      LinearMap.ker (relConnectingCycleMap (X := X) A n) := by
  intro q hq
  change relConnectingClass (X := X) A n q = 0
  rcases hq with ⟨r, hr⟩
  rcases relQuotient_surjective (X := X) A (n + 2) r with ⟨c, hc⟩
  have hqrep : relQuotient (X := X) A (n + 1)
      (chainBoundary (X := X) (n + 1) c) = q := by
    rw [← relBoundary_mk, hc, hr]
    simp [Submodule.coe_subtype]
  have hd : chainMap n (subspaceInclusion (X := X) A) (0 : SingularChain n A) =
      chainBoundary (X := X) n (chainBoundary (X := X) (n + 1) c) := by
    rw [map_zero]
    have hbb := LinearMap.congr_fun (chainBoundary_comp_chainBoundary (X := X) n) c
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hbb.symm
  rw [relConnectingClass_eq_of_boundary_lift (X := X) A n q
    (chainBoundary (X := X) (n + 1) c) 0 hqrep hd]
  rfl

/-- The connecting homomorphism of the pair, now genuinely defined on relative homology. -/
noncomputable def relConnectingHomology (A : Set X) (n : ℕ) :
    RelHomology (X := X) A (n + 1) →ₗ[ℤ] Homology n A :=
  ((relBoundaries (X := X) A (n + 1)).comap
      (relCycles (X := X) A (n + 1)).subtype).liftQ
    (relConnectingCycleMap (X := X) A n)
    (relConnectingCycleMap_boundary (X := X) A n)

@[simp] lemma relConnectingHomology_mk (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1)) :
    relConnectingHomology (X := X) A n (Submodule.Quotient.mk q) =
      relConnectingClass (X := X) A n q := by
  rfl

lemma subspaceHomologyMap_comp_relConnectingHomology (A : Set X) (n : ℕ) :
    (subspaceHomologyMap (X := X) A n).comp
        (relConnectingHomology (X := X) A n) = 0 := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro q
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, relConnectingHomology_mk]
  exact subspaceHomologyMap_relConnectingClass_zero (X := X) A n q

lemma relConnectingHomology_of_boundary_preimage (A : Set X) (n : ℕ)
    (d : SingularChain n A) (hd : d ∈ cycles (X := A) n)
    (c : SingularChain (n + 1) X)
    (hc : chainBoundary (X := X) n c =
      chainMap n (subspaceInclusion (X := X) A) d) :
    relConnectingHomology (X := X) A n
        (relHomologyClass (X := X) A (n + 1)
          (relQuotient (X := X) A (n + 1) c)
          (boundary_preimage_gives_relative_cycle (X := X) A n d c hc)) =
      homologyClass n d hd := by
  change relConnectingClass (X := X) A n
      (⟨relQuotient (X := X) A (n + 1) c,
        boundary_preimage_gives_relative_cycle (X := X) A n d c hc⟩ :
        relCycles (X := X) A (n + 1)) = homologyClass n d hd
  exact relConnectingClass_of_boundary_preimage (X := X) A n d hd c hc

/-! The next exactness step is now quotient-level rather than representative-level:
prove `ker subspaceHomologyMap ≤ range relConnectingHomology` by quotient induction on
`Homology n A` and `subspaceHomologyClass_zero_has_boundary`. -/


/-! ##  exactness at the subspace-homology term -/

lemma ker_subspaceHomologyMap_le_range_relConnectingHomology (A : Set X) (n : ℕ) :
    LinearMap.ker (subspaceHomologyMap (X := X) A n) ≤
      LinearMap.range (relConnectingHomology (X := X) A n) := by
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  rintro ⟨d, hd⟩ hz
  have hz' : subspaceHomologyMap (X := X) A n (homologyClass n d hd) = 0 := hz
  rcases subspaceHomologyClass_zero_has_boundary (X := X) A n d hd hz' with ⟨c, hc⟩
  refine ⟨relHomologyClass (X := X) A (n + 1)
      (relQuotient (X := X) A (n + 1) c)
      (boundary_preimage_gives_relative_cycle (X := X) A n d c hc), ?_⟩
  exact relConnectingHomology_of_boundary_preimage (X := X) A n d hd c hc

lemma range_relConnectingHomology_le_ker_subspaceHomologyMap (A : Set X) (n : ℕ) :
    LinearMap.range (relConnectingHomology (X := X) A n) ≤
      LinearMap.ker (subspaceHomologyMap (X := X) A n) := by
  rintro z ⟨q, rfl⟩
  change subspaceHomologyMap (X := X) A n
      (relConnectingHomology (X := X) A n q) = 0
  exact LinearMap.congr_fun
    (subspaceHomologyMap_comp_relConnectingHomology (X := X) A n) q

lemma ker_subspaceHomologyMap_eq_range_relConnectingHomology (A : Set X) (n : ℕ) :
    LinearMap.ker (subspaceHomologyMap (X := X) A n) =
      LinearMap.range (relConnectingHomology (X := X) A n) := by
  apply le_antisymm
  · exact ker_subspaceHomologyMap_le_range_relConnectingHomology (X := X) A n
  · exact range_relConnectingHomology_le_ker_subspaceHomologyMap (X := X) A n


/-! ##  exactness at the relative-homology term -/

lemma relConnectingHomology_comp_absToRelHomology (A : Set X) (n : ℕ) :
    (relConnectingHomology (X := X) A n).comp
        (absToRelHomology (X := X) A (n + 1)) = 0 := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  rintro ⟨c, hc⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, absToRelHomology_mk,
    relConnectingHomology_mk]
  exact relConnectingClass_absToRelCycle_zero (X := X) A n c hc

lemma range_absToRelHomology_le_ker_relConnectingHomology (A : Set X) (n : ℕ) :
    LinearMap.range (absToRelHomology (X := X) A (n + 1)) ≤
      LinearMap.ker (relConnectingHomology (X := X) A n) := by
  rintro z ⟨x, rfl⟩
  change relConnectingHomology (X := X) A n
      (absToRelHomology (X := X) A (n + 1) x) = 0
  exact LinearMap.congr_fun
    (relConnectingHomology_comp_absToRelHomology (X := X) A n) x

lemma relConnectingHomology_zero_has_absolute_cycle (A : Set X) (n : ℕ)
    (q : relCycles (X := X) A (n + 1))
    (hz : relConnectingHomology (X := X) A n (Submodule.Quotient.mk q) = 0) :
    ∃ c : SingularChain (n + 1) X, ∃ hc : c ∈ cycles (X := X) (n + 1),
      relQuotient (X := X) A (n + 1) c = q := by
  let d : SingularChain n A := relCycleBoundaryLift (X := X) A n q
  have hdcyc : d ∈ cycles (X := A) n := by
    exact relCycleBoundaryLift_mem_cycles (X := X) A n q
  have hzclass : homologyClass n d hdcyc = 0 := by
    simpa only [relConnectingHomology_mk, relConnectingClass, d] using hz
  have hdmem : d ∈ boundaries (X := A) n := by
    have hzq : Submodule.Quotient.mk (⟨d, hdcyc⟩ : cycles (X := A) n) = 0 := hzclass
    rw [Submodule.Quotient.mk_eq_zero] at hzq
    exact hzq
  rcases hdmem with ⟨e, he⟩
  let c : SingularChain (n + 1) X :=
    relCycleRepresentative (X := X) A n q -
      chainMap (n + 1) (subspaceInclusion (X := X) A) e
  have hc0 : chainBoundary (X := X) n c = 0 := by
    simp only [c, map_sub]
    have hcb := LinearMap.congr_fun
      (chainMap_boundary (X := A) n (subspaceInclusion (X := X) A)) e
    simp only [LinearMap.comp_apply] at hcb
    rw [← relCycleBoundaryLift_spec (X := X) A n q, ← hcb, he]
    exact sub_self _
  have hc : c ∈ cycles (X := X) (n + 1) := by
    exact hc0
  have hq : relQuotient (X := X) A (n + 1) c = q := by
    simp only [c, map_sub, relCycleRepresentative_spec,
      relQuotient_chainMap_subspace_zero, sub_zero]
  exact ⟨c, hc, hq⟩

lemma ker_relConnectingHomology_le_range_absToRelHomology (A : Set X) (n : ℕ) :
    LinearMap.ker (relConnectingHomology (X := X) A n) ≤
      LinearMap.range (absToRelHomology (X := X) A (n + 1)) := by
  intro z hz
  refine Submodule.Quotient.induction_on _ z ?_ hz
  intro q hq
  rcases relConnectingHomology_zero_has_absolute_cycle (X := X) A n q hq with
    ⟨c, hc, hrel⟩
  refine ⟨homologyClass (X := X) (n + 1) c hc, ?_⟩
  rw [absToRelHomology_mk]
  unfold relHomologyClass
  rw [Submodule.Quotient.eq]
  change relQuotient (X := X) A (n + 1) c - q ∈
    relBoundaries (X := X) A (n + 1)
  rw [hrel, sub_self]
  exact Submodule.zero_mem _

lemma ker_relConnectingHomology_eq_range_absToRelHomology (A : Set X) (n : ℕ) :
    LinearMap.ker (relConnectingHomology (X := X) A n) =
      LinearMap.range (absToRelHomology (X := X) A (n + 1)) := by
  apply le_antisymm
  · exact ker_relConnectingHomology_le_range_absToRelHomology (X := X) A n
  · exact range_absToRelHomology_le_ker_relConnectingHomology (X := X) A n


/-!
For the reverse inclusion `ker δ ≤ range(H_{n+1}(X) → H_{n+1}(X,A))`, the
representative construction is now completely determined: for a relative cycle `q` with
`δ[q]=0`, take `d := relCycleBoundaryLift q`; vanishing of its homology class gives
`e : SingularChain (n+1) A` with `∂e=d`.  Then
`c := relCycleRepresentative q - chainMap (subspaceInclusion A) e` is an absolute cycle,
and its relative quotient is exactly `q`.  This is the next §4 proof; no new choice or
snake-lemma ingredient is needed.
-/


/-! ##  finish pair exactness at absolute homology -/

/-- If an absolute homology class dies in relative homology, a representative differs
from a boundary by a chain coming from the subspace.  This is the chain-level witness
needed for the remaining exactness inclusion at `Homology n X`. -/
lemma absToRelHomology_zero_has_subspace_difference (A : Set X) (n : ℕ)
    (c : SingularChain n X) (hc : c ∈ cycles (X := X) n)
    (hz : absToRelHomology (X := X) A n (homologyClass n c hc) = 0) :
    ∃ b : SingularChain (n + 1) X, ∃ d : SingularChain n A,
      chainMap n (subspaceInclusion (X := X) A) d =
        chainBoundary (X := X) n b - c := by
  have hz' : Submodule.Quotient.mk
      (absToRelCycleMap (X := X) A n (⟨c, hc⟩ : cycles (X := X) n)) = 0 := hz
  rw [Submodule.Quotient.mk_eq_zero] at hz'
  rcases hz' with ⟨r, hr⟩
  rcases relQuotient_surjective (X := X) A (n + 1) r with ⟨b, rfl⟩
  have hq : relQuotient (X := X) A n
      (chainBoundary (X := X) n b - c) = 0 := by
    rw [map_sub, ← relBoundary_mk, hr]
    exact sub_self _
  have hm : chainBoundary (X := X) n b - c ∈ subspaceChains (X := X) A n := by
    rw [← ker_relQuotient (X := X) A n]
    exact hq
  rcases hm with ⟨d, hd⟩
  exact ⟨b, d, hd⟩

lemma absToRelHomology_zero_has_subspace_cycle (A : Set X) (n : ℕ)
    (c : SingularChain n X) (hc : c ∈ cycles (X := X) n)
    (hz : absToRelHomology (X := X) A n (homologyClass n c hc) = 0) :
    ∃ b : SingularChain (n + 1) X, ∃ d : SingularChain n A,
      d ∈ cycles (X := A) n ∧
      chainMap n (subspaceInclusion (X := X) A) d =
        chainBoundary (X := X) n b - c := by
  rcases absToRelHomology_zero_has_subspace_difference (X := X) A n c hc hz with
    ⟨b, d, hd⟩
  have hdcyc : d ∈ cycles (X := A) n := by
    cases n with
    | zero => simp [cycles]
    | succ n =>
        change chainBoundary (X := A) n d = 0
        apply chainMap_subspaceInclusion_injective (X := X) A n
        have hcb := LinearMap.congr_fun
          (chainMap_boundary (X := A) n (subspaceInclusion (X := X) A)) d
        have hbb := LinearMap.congr_fun (chainBoundary_comp_chainBoundary (X := X) n) b
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcb hbb
        rw [hcb, hd, map_sub, hbb, hc, sub_zero, map_zero]
  exact ⟨b, d, hdcyc, hd⟩

lemma ker_absToRelHomology_le_range_subspaceHomologyMap (A : Set X) (n : ℕ) :
    LinearMap.ker (absToRelHomology (X := X) A n) ≤
      LinearMap.range (subspaceHomologyMap (X := X) A n) := by
  intro z hz
  refine Submodule.Quotient.induction_on _ z ?_ hz
  intro q hq
  rcases q with ⟨c, hc⟩
  have hz' : absToRelHomology (X := X) A n (homologyClass n c hc) = 0 := hq
  rcases absToRelHomology_zero_has_subspace_cycle (X := X) A n c hc hz' with
    ⟨b, d, hdcyc, hd⟩
  refine ⟨homologyClass n (-d) (by simpa using Submodule.neg_mem _ hdcyc), ?_⟩
  unfold subspaceHomologyMap
  have himg : chainMap n (subspaceInclusion (X := X) A) (-d) =
      c - chainBoundary (X := X) n b := by
    rw [map_neg, hd]
    abel
  show Submodule.Quotient.mk
      (cycleMap n (subspaceInclusion (X := X) A)
        (⟨-d, by simpa using Submodule.neg_mem _ hdcyc⟩ : cycles (X := A) n)) =
      Submodule.Quotient.mk (⟨c, hc⟩ : cycles (X := X) n)
  rw [Submodule.Quotient.eq]
  change chainMap n (subspaceInclusion (X := X) A) (-d) - c ∈
    boundaries (X := X) n
  rw [himg]
  refine ⟨-b, ?_⟩
  simp

lemma range_subspaceHomologyMap_le_ker_absToRelHomology (A : Set X) (n : ℕ) :
    LinearMap.range (subspaceHomologyMap (X := X) A n) ≤
      LinearMap.ker (absToRelHomology (X := X) A n) := by
  rintro _ ⟨z, rfl⟩
  change absToRelHomology (X := X) A n
      (subspaceHomologyMap (X := X) A n z) = 0
  exact LinearMap.congr_fun
    (absToRelHomology_comp_subspaceHomologyMap (X := X) A n) z

lemma ker_absToRelHomology_eq_range_subspaceHomologyMap (A : Set X) (n : ℕ) :
    LinearMap.ker (absToRelHomology (X := X) A n) =
      LinearMap.range (subspaceHomologyMap (X := X) A n) := by
  apply le_antisymm
  · exact ker_absToRelHomology_le_range_subspaceHomologyMap (X := X) A n
  · exact range_subspaceHomologyMap_le_ker_absToRelHomology (X := X) A n

/-! The three consecutive exactness identities for the pair are now available as
`ker_absToRelHomology_eq_range_subspaceHomologyMap`,
`ker_relConnectingHomology_eq_range_absToRelHomology`, and
`ker_subspaceHomologyMap_eq_range_relConnectingHomology`.  This is the algebraic core
of the hand-built long exact sequence; degree shifting is only indexing/packaging. -/


/-! ## parallel packaging / selector lemmas -/

/-- The three kernel=image identities proved above, packaged at one degree.  This is the
six-term pair sequence's algebraic exactness data before the routine degree-shifted
presentation. -/
theorem pairExactnessAtDegree (A : Set X) (n : ℕ) :
    LinearMap.ker (absToRelHomology (X := X) A n) =
        LinearMap.range (subspaceHomologyMap (X := X) A n) ∧
      LinearMap.ker (relConnectingHomology (X := X) A n) =
        LinearMap.range (absToRelHomology (X := X) A (n + 1)) ∧
      LinearMap.ker (subspaceHomologyMap (X := X) A n) =
        LinearMap.range (relConnectingHomology (X := X) A n) := by
  exact ⟨ker_absToRelHomology_eq_range_subspaceHomologyMap (X := X) A n,
    ker_relConnectingHomology_eq_range_absToRelHomology (X := X) A n,
    ker_subspaceHomologyMap_eq_range_relConnectingHomology (X := X) A n⟩


/-!
§3 hard bridge still intentionally isolated: prove that every vertex of every generator
in `linSubdivide n (single (linStdVertices (n+1)) 1)` is the barycenter of a face in a
nested complete flag.  Once that support theorem is available, the already-green
coordinate formula `linBarycenter_stdVertices_vertex_coord` and
`barycentric_extremal_sq_eq_contraction` reduce the child-mesh estimate to the closed
scalar computation.  No additional concrete witness search is needed: earlier analytic work
already determined the flag shape and extremal pair exactly.
-/


/-! ##  all-degree packaging of the pair exact sequence -/

/-- The three exactness identities hold simultaneously in every degree.  This is the
all-degree form of the hand-built long exact sequence of a pair; the displayed six-term
windows are obtained by specializing at consecutive values of `n`. -/
theorem pairLongExactSequenceExact (A : Set X) :
    ∀ n : ℕ,
      LinearMap.ker (absToRelHomology (X := X) A n) =
          LinearMap.range (subspaceHomologyMap (X := X) A n) ∧
        LinearMap.ker (relConnectingHomology (X := X) A n) =
          LinearMap.range (absToRelHomology (X := X) A (n + 1)) ∧
        LinearMap.ker (subspaceHomologyMap (X := X) A n) =
          LinearMap.range (relConnectingHomology (X := X) A n) := by
  intro n
  exact pairExactnessAtDegree (X := X) A n

/-- A concrete two-degree window of the long exact sequence.  No new chain argument is
hidden here: it is exactly the already-proved exactness package at `n` and `n+1`. -/
theorem pairLongExactSequenceWindow (A : Set X) (n : ℕ) :
    (LinearMap.ker (absToRelHomology (X := X) A n) =
        LinearMap.range (subspaceHomologyMap (X := X) A n) ∧
      LinearMap.ker (relConnectingHomology (X := X) A n) =
        LinearMap.range (absToRelHomology (X := X) A (n + 1)) ∧
      LinearMap.ker (subspaceHomologyMap (X := X) A n) =
        LinearMap.range (relConnectingHomology (X := X) A n)) ∧
    (LinearMap.ker (absToRelHomology (X := X) A (n + 1)) =
        LinearMap.range (subspaceHomologyMap (X := X) A (n + 1)) ∧
      LinearMap.ker (relConnectingHomology (X := X) A (n + 1)) =
        LinearMap.range (absToRelHomology (X := X) A (n + 2)) ∧
      LinearMap.ker (subspaceHomologyMap (X := X) A (n + 1)) =
        LinearMap.range (relConnectingHomology (X := X) A (n + 1))) := by
  exact ⟨pairExactnessAtDegree (X := X) A n,
    pairExactnessAtDegree (X := X) A (n + 1)⟩


/-! ### §4/§5: expose excision and ordinary Mayer--Vietoris as immediate consumers of §3 -/





/-! ### §4/§5/§9 integration boundary -/


/-! ### §4/§5 excision lane: now safe to open independently of MayerVietoris quotient comparison -/

/-- The actual relative excision target, replacing the earlier provisional scheduling
statement for all new work. -/
def RelativeExcisionTarget.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (A U : Set X),
    closure U ⊆ interior A →
    ∀ n : ℕ, Nonempty
      (RelHomology (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n ≃ₗ[ℤ]
        RelHomology (X := X) A n)


/-! ### §4 excision: isolate relative small-chain quotient before consuming §3 -/


/-! ### §4 excision: introduce the honest relative-small chain quotient object -/

/-- Relative version of a small-chain module: quotient the small numerator by those small
chains already lying in the subspace-chain denominator. -/
abbrev SmallRelChain {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) : Type _ :=
  (smallChains (X := X) 𝒰 n : Submodule ℤ (SingularChain n X)) ⧸
    (subspaceChains (X := X) A n).comap (smallChains (X := X) 𝒰 n).subtype

/-- Inclusion of small relative chains into ordinary relative chains. -/
noncomputable def smallRelChainInclusion
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) :
    SmallRelChain 𝒰 A n →ₗ[ℤ] RelChain (X := X) A n :=
  Submodule.liftQ
    ((subspaceChains (X := X) A n).comap (smallChains (X := X) 𝒰 n).subtype)
    ((relQuotient (X := X) A n).comp (smallChains (X := X) 𝒰 n).subtype)
    (by
      intro c hc
      exact (Submodule.Quotient.mk_eq_zero _).2 hc)


/-! ### §4 excision: define the relative-small boundary map before homology -/

/-- Boundary on the small relative quotient induced from the ordinary chain boundary. -/
noncomputable def smallRelBoundary
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (hsmall :
      smallChains (X := X) 𝒰 (n + 1) ≤
        Submodule.comap (chainBoundary (X := X) n) (smallChains (X := X) 𝒰 n)) :
    SmallRelChain 𝒰 A (n + 1) →ₗ[ℤ] SmallRelChain 𝒰 A n :=
  Submodule.liftQ
    ((subspaceChains (X := X) A (n + 1)).comap
      (smallChains (X := X) 𝒰 (n + 1)).subtype)
    (((subspaceChains (X := X) A n).comap
        (smallChains (X := X) 𝒰 n).subtype).mkQ.comp
      (LinearMap.codRestrict (smallChains (X := X) 𝒰 n)
        (LinearMap.domRestrict (chainBoundary (X := X) n)
          (smallChains (X := X) 𝒰 (n + 1)))
        (fun c => hsmall c.2)))
    (by
      intro c hc
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      show chainBoundary (X := X) n (c : SingularChain (n + 1) X) ∈ subspaceChains (X := X) A n
      exact partial_subspaceChains n (Submodule.mem_comap.mp hc))


/-! ### §4: canonical relative-small boundary, eliminating the artificial hsmall argument -/

noncomputable def smallRelBoundaryCanonical
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) :
    SmallRelChain 𝒰 A (n + 1) →ₗ[ℤ] SmallRelChain 𝒰 A n :=
  smallRelBoundary 𝒰 A n (by
    intro c hc
    exact partial_mem_smallChains 𝒰 hc)

noncomputable def smallRelCycles
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) : (n : ℕ) → Submodule ℤ (SmallRelChain 𝒰 A n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (smallRelBoundaryCanonical 𝒰 A n)

noncomputable def smallRelBoundaries
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) :
    Submodule ℤ (SmallRelChain 𝒰 A n) :=
  LinearMap.range (smallRelBoundaryCanonical 𝒰 A n)

abbrev SmallRelHomology
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) : Type _ :=
  (smallRelCycles 𝒰 A n : Submodule ℤ (SmallRelChain 𝒰 A n)) ⧸
    (smallRelBoundaries 𝒰 A n).comap (smallRelCycles 𝒰 A n).subtype


/-! ### §4: prove the small-relative boundary squares to zero and inclusion is a chain map -/

lemma smallRelBoundaryCanonical_boundary
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) :
    (smallRelBoundaryCanonical 𝒰 A n).comp
      (smallRelBoundaryCanonical 𝒰 A (n + 1)) = 0 := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change chainBoundary (X := X) n
      (chainBoundary (X := X) (n + 1) (c : SingularChain (n + 2) X)) ∈
        subspaceChains (X := X) A n
  have hbb := LinearMap.congr_fun (chainBoundary_comp_chainBoundary (X := X) n)
    (c : SingularChain (n + 2) X)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
  rw [hbb]
  exact Submodule.zero_mem _

lemma smallRelChainInclusion_boundary
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (q : SmallRelChain 𝒰 A (n + 1)) :
    smallRelChainInclusion 𝒰 A n
        (smallRelBoundaryCanonical 𝒰 A n q) =
      relBoundary (X := X) A n
        (smallRelChainInclusion 𝒰 A (n + 1) q) := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  rfl

lemma smallRelBoundary_mem_cycles
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (q : SmallRelChain 𝒰 A (n + 1)) :
    smallRelBoundaryCanonical 𝒰 A n q ∈ smallRelCycles 𝒰 A n := by
  cases n with
  | zero =>
      simp [smallRelCycles]
  | succ n =>
      change smallRelBoundaryCanonical 𝒰 A n
          (smallRelBoundaryCanonical 𝒰 A (n + 1) q) = 0
      have h := LinearMap.congr_fun
        (smallRelBoundaryCanonical_boundary 𝒰 A n) q
      simpa [LinearMap.comp_apply] using h


/-! ### §4: induced map on relative-small homology -/

noncomputable def smallRelCycleInclusion
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) :
    smallRelCycles 𝒰 A n →ₗ[ℤ] relCycles (X := X) A n :=
  ((smallRelChainInclusion 𝒰 A n).comp
    (smallRelCycles 𝒰 A n).subtype).codRestrict
    (relCycles (X := X) A n) (fun c => by
      cases n with
      | zero => trivial
      | succ n =>
          change relBoundary (X := X) A n
            (smallRelChainInclusion 𝒰 A (n + 1) c) = 0
          rw [← smallRelChainInclusion_boundary 𝒰 A n,
            LinearMap.mem_ker.mp c.property, map_zero])

lemma smallRelCycleInclusion_boundary
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (c : (smallRelBoundaries 𝒰 A n).comap (smallRelCycles 𝒰 A n).subtype) :
    smallRelCycleInclusion 𝒰 A n c ∈
      (relBoundaries (X := X) A n).comap (relCycles (X := X) A n).subtype := by
  rcases c.property with ⟨d, hd⟩
  refine ⟨smallRelChainInclusion 𝒰 A (n + 1) d, ?_⟩
  change relBoundary (X := X) A n
      (smallRelChainInclusion 𝒰 A (n + 1) d) =
    (smallRelCycleInclusion 𝒰 A n c : RelChain (X := X) A n)
  rw [← smallRelChainInclusion_boundary 𝒰 A n]
  have hd' :
      smallRelBoundaryCanonical 𝒰 A n d =
        (c : SmallRelChain 𝒰 A n) :=
    hd
  rw [hd']
  rfl

noncomputable def smallRelHomologyInclusion
    {X : Type*} [TopologicalSpace X]
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) :
    SmallRelHomology 𝒰 A n →ₗ[ℤ] RelHomology (X := X) A n :=
  ((smallRelBoundaries 𝒰 A n).comap (smallRelCycles 𝒰 A n).subtype).liftQ
    (((relBoundaries (X := X) A n).comap
        (relCycles (X := X) A n).subtype).mkQ.comp
      (smallRelCycleInclusion 𝒰 A n))
    (by
      intro c hc
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact smallRelCycleInclusion_boundary 𝒰 A n ⟨c, hc⟩)


/-! ### §4 excision: expose the exact small-relative equivalence target -/

/-- Cover used in the relative excision proof: outside the closure of U together with
the interior of A. -/
def excisionSmallCover {X : Type*} [TopologicalSpace X]
    (A U : Set X) : Set (Set X) :=
  pairCover ((closure U)ᶜ) (interior A)

/-- The chain-level small-relative excision statement, before any small-to-full passage. -/
-- Proof note: Need complement-subtype chain maps descending to small relative homology, with inverse laws.
def SmallRelativeExcisionEquivalence.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (A U : Set X),
    closure U ⊆ interior A →
    ∀ n : ℕ, Nonempty
      (SmallRelHomology
          (excisionSmallCover A U)
          A n ≃ₗ[ℤ]
        SmallRelHomology
          (excisionSmallCover
            (Subtype.val ⁻¹' A)
            (∅ : Set (Uᶜ : Set X)))
          (Subtype.val ⁻¹' A) n)


/-! ### §4 excision: expose the chain-level decomposition actually needed -/

/-- Every small chain subordinate to the excision pair cover splits into an outside-closure
piece and an interior-A piece. -/
def ExcisionSmallChainSplit.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (A U : Set X) (n : ℕ)
    (c : smallChains (excisionSmallCover A U) n),
    ∃ cOut ∈ chainsInSet ((closure U)ᶜ) n,
      ∃ cIn ∈ chainsInSet (interior A) n,
        (c : SingularChain n X) = (cOut : SingularChain n X) + (cIn : SingularChain n X)

/-!
Proof note (§4 excision): the earlier development `excisionInteriorChain_rel_zero` was removed --
`subspaceChains_mono` does not exist.  The goal is `(c : SingularChain n X) ∈ subspaceChains A n`
for `c : chainsInSet (interior A) n`.  Prove it via: `chainsInSet W n ⊆ subspaceChains W n`
(a chain with image in `W` is in the range of the `W`-subspace inclusion; new lemma
needed) plus monotonicity of `subspaceChains` in the set argument (also new), applied to
`interior_subset : interior A ⊆ A`.
-/


/-! ### §4: prove the excision small-chain split from the existing pair-cover sup theorem -/

lemma excisionSmallChainSplit_holds :
    ExcisionSmallChainSplit := by
  intro X _ A U n c
  have hc :
      (c : SingularChain n X) ∈
        chainsInSet ((closure U)ᶜ) n ⊔ chainsInSet (interior A) n := by
    have hcp : (c : SingularChain n X) ∈ mvSmallChains ((closure U)ᶜ) (interior A) n :=
      c.property
    rwa [mvSmallChains_eq_sup_chainsInSet] at hcp
  rcases Submodule.mem_sup.mp hc with ⟨cOut, hcOut, cIn, hcIn, hsum⟩
  exact ⟨cOut, hcOut, cIn, hcIn, hsum.symm⟩


/-! ### §4: honest subspace-chain monotonicity and singleton-support embedding targets -/

/-- Inclusion of subspaces induces inclusion of the corresponding ambient subspace-chain
ranges. -/
def SubspaceChainsMonotone.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A B : Set X},
    A ⊆ B →
    ∀ n, subspaceChains (X := X) A n ≤ subspaceChains (X := X) B n

/-- A singular chain subordinate to the singleton cover `{A}` comes from the chain complex
of the subtype `A`. -/
def ChainsInSetLeSubspaceChains.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (A : Set X) (n : ℕ),
    chainsInSet A n ≤ subspaceChains (X := X) A n

lemma excisionInteriorChain_rel_zero_of_subspace.{u}
    (hmono : SubspaceChainsMonotone.{u})
    (hin : ChainsInSetLeSubspaceChains.{u})
    {X : Type u} [TopologicalSpace X]
    (A U : Set X) (n : ℕ)
    (c : chainsInSet (interior A) n) :
    relQuotient (X := X) A n (c : SingularChain n X) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact hmono interior_subset n (hin (interior A) n c.property)


/-! ### §4: actual subspace-chain monotonicity -/

lemma subspaceChainsMonotone_holds :
    SubspaceChainsMonotone := by
  intro X _ A B hAB n c hc
  rcases hc with ⟨d, rfl⟩
  let inc : C(A, B) :=
    ⟨fun x => ⟨x.1, hAB x.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨chainMap n inc d, ?_⟩
  have hcomp :
      (subspaceInclusion (X := X) B).comp inc =
        subspaceInclusion (X := X) A := by
    ext x
    rfl
  rw [← hcomp, chainMap_comp, LinearMap.comp_apply]

/-! ### §4: singleton-small chains really are chains from the subtype -/

lemma chainsInSetLeSubspaceChains_holds :
    ChainsInSetLeSubspaceChains := by
  intro X _ A n
  apply Submodule.span_le.2
  rintro c ⟨σ, hσ, rfl⟩
  rcases hσ with ⟨V, hV, hσV⟩
  have hVA : V = A := by simpa using hV
  subst V
  let τ : SingularSimplex n A :=
    ⟨fun x => ⟨σ x, hσV ⟨x, rfl⟩⟩,
      σ.continuous.subtype_mk _⟩
  refine ⟨Finsupp.single τ 1, ?_⟩
  rw [chainMap_single]
  congr 1

lemma excisionInteriorChain_rel_zero_holds
    {X : Type*} [TopologicalSpace X]
    (A U : Set X) (n : ℕ)
    (c : chainsInSet (interior A) n) :
    relQuotient (X := X) A n (c : SingularChain n X) = 0 :=
  excisionInteriorChain_rel_zero_of_subspace
    subspaceChainsMonotone_holds chainsInSetLeSubspaceChains_holds A U n c


/-! ### §4: every small relative class has an outside-closure representative -/

/-- Every class in the excision small-relative quotient can be represented by a chain
supported outside `closure U`; the interior-A summand vanishes in the denominator. -/
def ExcisionSmallRelativeOutsideRepresentative.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (A U : Set X) (n : ℕ)
    (q : SmallRelChain (excisionSmallCover A U) A n),
    ∃ cOut : chainsInSet ((closure U)ᶜ) n,
      q =
        Submodule.Quotient.mk
          (⟨(cOut : SingularChain n X),
            chainsInSet_le_mvSmallChains_left
              ((closure U)ᶜ) (interior A) n cOut.property⟩ :
            smallChains (excisionSmallCover A U) n)

lemma excisionSmallRelativeOutsideRepresentative_holds :
    ExcisionSmallRelativeOutsideRepresentative := by
  intro X _ A U n q
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  rcases excisionSmallChainSplit_holds A U n c with
    ⟨cOut, hcOut, cIn, hcIn, hsum⟩
  refine ⟨⟨cOut, hcOut⟩, ?_⟩
  refine (Submodule.Quotient.eq _).mpr ?_
  change (c : SingularChain n X) -
      (cOut : SingularChain n X) ∈ subspaceChains (X := X) A n
  rw [hsum]
  simp only [add_sub_cancel_left]
  exact subspaceChainsMonotone_holds interior_subset n
    (chainsInSetLeSubspaceChains_holds (interior A) n hcIn)


/-! ### §4 excision: isolate the exact simplex corestriction rather than choosing chains -/

/-- A singular simplex whose image lies outside `closure U` canonically corestricts to
`Uᶜ`, and inclusion back to X recovers the original simplex. -/
def OutsideClosureSimplexCorestriction.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (U : Set X) (n : ℕ)
    (σ : SingularSimplex n X),
    SmallSimplex ({(closure U)ᶜ} : Set (Set X)) σ →
    ∃ τ : SingularSimplex n (Uᶜ : Set X),
      chainMap n (subspaceInclusion (X := X) Uᶜ)
          (Finsupp.single τ 1) = Finsupp.single σ 1

lemma outsideClosureSimplexCorestriction_holds.{u} :
    OutsideClosureSimplexCorestriction.{u} := by
  intro X _ U n σ hσ
  obtain ⟨V, hV, hrange⟩ := hσ
  have hVeq : V = (closure U)ᶜ := Set.mem_singleton_iff.mp hV
  subst V
  have hout : ∀ t, σ t ∈ Uᶜ := by
    intro t ht
    exact (hrange ⟨t, rfl⟩) (subset_closure ht)
  let τ : SingularSimplex n (Uᶜ : Set X) :=
    ⟨fun t => ⟨σ t, hout t⟩, σ.continuous.subtype_mk hout⟩
  refine ⟨τ, ?_⟩
  rw [chainMap_single]
  have hcomp : (subspaceInclusion (X := X) Uᶜ).comp τ = σ := by
    ext t
    rfl
  rw [hcomp]



end Foundations.Homology.RelativeHomologyExcision
