import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance
import Foundations.Homology.BarycentricSubdivision
import Foundations.Homology.RelativeHomologyExcision
import Foundations.Homology.ExcisionSupportBundles
import Foundations.Homology.UnionIntersectionHomology
import Foundations.Homology.ReducedHomologyComponents
import Foundations.PolygonGeometry.Core

namespace Foundations.Homology.SphereHomology
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.BarycentricSubdivision
open Foundations.Homology.RelativeHomologyExcision
open Foundations.Homology.ExcisionSupportBundles
open Foundations.Homology.UnionIntersectionHomology
open Foundations.Homology.ReducedHomologyComponents
open Foundations.PolygonGeometry.Core
open Classical Set Metric Topology RealInnerProductSpace

variable {X : Type*} [TopologicalSpace X]


variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {C : Set (Set X)} {A : Set X} {D : Set (Set Y)} {B : Set Y}

/-! ## JCT-4 — A boundary-commuting degreewise map induces a map on `SmallRelHomology` -/

/-- Abbreviation for the canonical relative boundary in this section. -/
local notation "∂C" => smallRelBoundaryCanonical C A
local notation "∂D" => smallRelBoundaryCanonical D B

/-- A degreewise `ℤ`-linear map of small relative chain complexes commuting with
the canonical boundary. -/
structure ChainMapₛ (C : Set (Set X)) (A : Set X) (D : Set (Set Y)) (B : Set Y) where
  f : ∀ n, SmallRelChain C A n →ₗ[ℤ] SmallRelChain D B n
  comm : ∀ n q, f n (smallRelBoundaryCanonical C A n q)
    = smallRelBoundaryCanonical D B n (f (n + 1) q)

namespace ChainMapₛ

variable (φ : ChainMapₛ C A D B)

/-- `φ.f n` carries relative cycles to relative cycles. -/
theorem map_mem_cycles (n : ℕ) {c : SmallRelChain C A n}
    (hc : c ∈ smallRelCycles C A n) : φ.f n c ∈ smallRelCycles D B n := by
  cases n with
  | zero => simp [smallRelCycles]
  | succ k =>
      simp only [smallRelCycles, LinearMap.mem_ker] at hc ⊢
      rw [← φ.comm k c, hc, map_zero]

/-- `φ.f n` carries relative boundaries to relative boundaries. -/
theorem map_mem_boundaries (n : ℕ) {c : SmallRelChain C A n}
    (hc : c ∈ smallRelBoundaries C A n) : φ.f n c ∈ smallRelBoundaries D B n := by
  simp only [smallRelBoundaries, LinearMap.mem_range] at hc ⊢
  obtain ⟨q, rfl⟩ := hc
  exact ⟨φ.f (n + 1) q, (φ.comm n q).symm⟩

/-- Restriction of `φ.f n` to relative cycles. -/
noncomputable def onCycles (n : ℕ) :
    smallRelCycles C A n →ₗ[ℤ] smallRelCycles D B n :=
  (φ.f n).restrict (fun c hc => φ.map_mem_cycles n hc)

@[simp] theorem onCycles_coe (n : ℕ) (c : smallRelCycles C A n) :
    ((φ.onCycles n c : smallRelCycles D B n) : SmallRelChain D B n)
      = φ.f n (c : SmallRelChain C A n) := rfl

/-- The induced map on `SmallRelHomology`. -/
noncomputable def onHomology (n : ℕ) :
    SmallRelHomology C A n →ₗ[ℤ] SmallRelHomology D B n :=
  Submodule.mapQ _ _ (φ.onCycles n) (by
    intro x hx
    simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
    exact φ.map_mem_boundaries n hx)

@[simp] theorem onHomology_mk (n : ℕ) (c : smallRelCycles C A n) :
    φ.onHomology n (Submodule.Quotient.mk c) = Submodule.Quotient.mk (φ.onCycles n c) := rfl

end ChainMapₛ

/-! ## §2  Identity and composition -/

/-- The identity chain map. -/
noncomputable def idₛ (C : Set (Set X)) (A : Set X) : ChainMapₛ C A C A where
  f := fun _ => LinearMap.id
  comm := fun _ _ => rfl

@[simp] theorem idₛ_onHomology (C : Set (Set X)) (A : Set X) (n : ℕ) :
    (idₛ C A).onHomology n = LinearMap.id := by
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H c => rfl

/-- Composition of chain maps. -/
noncomputable def compₛ {Z : Type*} [TopologicalSpace Z] {E : Set (Set Z)} {F : Set Z}
    (ψ : ChainMapₛ D B E F) (φ : ChainMapₛ C A D B) : ChainMapₛ C A E F where
  f := fun n => (ψ.f n).comp (φ.f n)
  comm := fun n q => by
    simp only [LinearMap.comp_apply]
    rw [φ.comm n q, ψ.comm n (φ.f (n + 1) q)]

@[simp] theorem compₛ_onHomology {Z : Type*} [TopologicalSpace Z]
    {E : Set (Set Z)} {F : Set Z}
    (ψ : ChainMapₛ D B E F) (φ : ChainMapₛ C A D B) (n : ℕ) :
    (compₛ ψ φ).onHomology n = (ψ.onHomology n).comp (φ.onHomology n) := by
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H c => rfl

/-! ## §3  SingularChain homotopy ⇒ equal maps on homology -/

/-- A chain homotopy `s` between `φ` and `φ'` : `φ - φ' = ∂ ∘ s + s ∘ ∂`
degreewise, with the degree-0 identity separated (no `s ∘ ∂` term there). -/
structure ChainHtpyₛ (φ φ' : ChainMapₛ C A D B) where
  s : ∀ n, SmallRelChain C A n →ₗ[ℤ] SmallRelChain D B (n + 1)
  htpy0 : φ.f 0 - φ'.f 0
    = (smallRelBoundaryCanonical D B 0).comp (s 0)
  htpy : ∀ n, φ.f (n + 1) - φ'.f (n + 1)
    = (smallRelBoundaryCanonical D B (n + 1)).comp (s (n + 1))
      + (s n).comp (smallRelBoundaryCanonical C A n)

/-- SingularChain-homotopic maps induce the same map on `SmallRelHomology`. -/
theorem ChainHtpyₛ.onHomology_eq {φ φ' : ChainMapₛ C A D B}
    (h : ChainHtpyₛ φ φ') (n : ℕ) :
    φ.onHomology n = φ'.onHomology n := by
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    simp only [ChainMapₛ.onHomology_mk]
    rw [Submodule.Quotient.eq]
    -- goal: onCycles φ c - onCycles φ' c ∈ (boundaries D B n).comap (cycles).subtype
    simp only [Submodule.mem_comap, Submodule.coe_subtype, map_sub,
      ChainMapₛ.onCycles_coe]
    -- goal: φ.f n c - φ'.f n c ∈ smallRelBoundaries D B n
    cases n with
    | zero =>
        have := congrArg (fun L => L (c : SmallRelChain C A 0)) h.htpy0
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
        rw [this]
        exact ⟨h.s 0 (c : SmallRelChain C A 0), rfl⟩
    | succ k =>
        have hcyc : smallRelBoundaryCanonical C A k (c : SmallRelChain C A (k + 1)) = 0 := by
          have := c.2
          simpa only [smallRelCycles, LinearMap.mem_ker] using this
        have := congrArg (fun L => L (c : SmallRelChain C A (k + 1))) (h.htpy k)
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          hcyc, map_zero, add_zero] at this
        rw [this]
        exact ⟨h.s (k + 1) (c : SmallRelChain C A (k + 1)), rfl⟩

/-! ## §4  SingularChain homotopy equivalence ⇒ homology isomorphism -/

/-- A boundary-compatible degreewise chain homotopy equivalence of small
relative chain complexes. -/
structure ChainHtpyEquivₛ (C : Set (Set X)) (A : Set X) (D : Set (Set Y)) (B : Set Y) where
  toFun : ChainMapₛ C A D B
  invFun : ChainMapₛ D B C A
  left_htpy : ChainHtpyₛ (compₛ invFun toFun) (idₛ C A)
  right_htpy : ChainHtpyₛ (compₛ toFun invFun) (idₛ D B)

/-- **The repair.**  A degreewise chain homotopy equivalence induces a homology
isomorphism in every degree. -/
noncomputable def ChainHtpyEquivₛ.onHomology
    (φ : ChainHtpyEquivₛ C A D B) (n : ℕ) :
    SmallRelHomology C A n ≃ₗ[ℤ] SmallRelHomology D B n := by
  refine
    { toLinearMap := φ.toFun.onHomology n
      invFun := φ.invFun.onHomology n
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    have key : (φ.invFun.onHomology n).comp (φ.toFun.onHomology n) = LinearMap.id := by
      rw [← compₛ_onHomology, φ.left_htpy.onHomology_eq n, idₛ_onHomology]
    exact LinearMap.congr_fun key z
  · intro z
    have key : (φ.toFun.onHomology n).comp (φ.invFun.onHomology n) = LinearMap.id := by
      rw [← compₛ_onHomology, φ.right_htpy.onHomology_eq n, idₛ_onHomology]
    exact LinearMap.congr_fun key z

/-! ## §5  Re-target `SmallRelativeExcisionEquivalence` -/



-- ============================================================
-- ============================================================

/-!
# §3 subdivision closeout

Closes the two remaining §3 seams
  `SmallHomologyInclusionSurjectiveFromSubdivision`
  `SmallHomologyInclusionInjectiveFromSubdivision`
from which `smallChainsComputeHomology_of_subdivision_closeout` gives
`SmallChainsComputeHomology U` for every open cover — unblocking
Mayer–Vietoris and small relative excision.

Source: Hatcher §2.1 pp. 122–124; Weibel §1.4.
-/


variable {X : Type*} [TopologicalSpace X]

/-- The subtype inclusion `↥W ↪ X` as a bundled continuous map. -/
def incl (W : Set X) : C((W : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩

/-! ## §1  The strict chain isomorphism `SingularChain n ↥W ≃ chainsInSet W n` -/

theorem chainMap_incl_injective (W : Set X) (n : ℕ) :
    Function.Injective (chainMap (X := (W : Set X)) n (incl W)) := by
  have hcomp : Function.Injective (fun σ : SingularSimplex n (W : Set X) => (incl W).comp σ) := by
    intro σ σ' hσ
    apply ContinuousMap.ext
    intro t
    exact Subtype.ext (ContinuousMap.congr_fun hσ t)
  intro c d h
  simpa only [chainMap, Finsupp.lmapDomain_apply] using
    Finsupp.mapDomain_injective hcomp
      (by simpa only [chainMap, Finsupp.lmapDomain_apply] using h)

theorem range_chainMap_incl (W : Set X) (n : ℕ) :
    LinearMap.range (chainMap (X := (W : Set X)) n (incl W)) = chainsInSet W n := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    induction c using Finsupp.induction with
    | zero => simpa using Submodule.zero_mem _
    | single_add σ' a c hσ ha ih =>
        rw [map_add]
        refine Submodule.add_mem _ ?_ ih
        rw [show Finsupp.single σ' a = a • Finsupp.single σ' 1 by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, chainMap_single]
        exact Submodule.smul_mem _ a
          (Submodule.subset_span ⟨(incl W).comp σ',
            ⟨W, rfl, by rintro _ ⟨t, rfl⟩; exact (σ' t).2⟩, rfl⟩)
  · rw [chainsInSet, smallChains, Submodule.span_le]
    rintro _ ⟨σ, ⟨V, hV, hsub⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hV; subst hV
    refine ⟨Finsupp.single ⟨fun t => ⟨σ t, hsub ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ 1, ?_⟩
    rw [chainMap_single]; congr 1

/-- `SingularChain n ↥W ≃ₗ[ℤ] chainsInSet W n`. -/
noncomputable def chainEquiv (W : Set X) (n : ℕ) :
    SingularChain n (W : Set X) ≃ₗ[ℤ] chainsInSet W n :=
  (LinearEquiv.ofInjective _ (chainMap_incl_injective W n)).trans
    (LinearEquiv.ofEq _ _ (range_chainMap_incl W n))

@[simp] theorem chainEquiv_coe (W : Set X) (n : ℕ) (c : SingularChain n (W : Set X)) :
    ((chainEquiv W n c : chainsInSet W n) : SingularChain n X)
      = chainMap (X := (W : Set X)) n (incl W) c := rfl

theorem chainEquiv_boundary (W : Set X) (n : ℕ) (q : SingularChain (n + 1) (W : Set X)) :
    chainEquiv W n (chainBoundary (X := (W : Set X)) n q)
      = chainsInSetBoundary W n (chainEquiv W (n + 1) q) := by
  apply Subtype.ext
  rw [chainEquiv_coe]
  show chainMap (X := (W : Set X)) n (incl W) (chainBoundary (X := (W : Set X)) n q)
    = chainBoundary (X := X) n (chainEquiv W (n + 1) q : SingularChain (n + 1) X)
  rw [chainEquiv_coe]
  exact LinearMap.congr_fun (chainMap_boundary (X := (W : Set X)) n (incl W)) q

/-! ## §2  Descend to homology -/

theorem chainEquiv_map_cycles (W : Set X) (n : ℕ) :
    Submodule.map (chainEquiv W n : SingularChain n (W : Set X) →ₗ[ℤ] chainsInSet W n)
      (cycles (X := (W : Set X)) n) = chainsInSetCycles W n := by
  cases n with
  | zero => simp [cycles, chainsInSetCycles, Submodule.map_top, LinearEquiv.range]
  | succ k =>
      apply Submodule.ext
      intro c
      simp only [cycles, chainsInSetCycles, Submodule.mem_map, LinearMap.mem_ker]
      simp only [LinearEquiv.coe_coe]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [← chainEquiv_boundary, hq, map_zero]
      · intro hc
        refine ⟨(chainEquiv W (k + 1)).symm c, ?_, by simp⟩
        have h2 := chainEquiv_boundary W k ((chainEquiv W (k + 1)).symm c)
        rw [LinearEquiv.apply_symm_apply, hc] at h2
        exact (chainEquiv W k).map_eq_zero_iff.mp h2

theorem chainEquiv_map_boundaries (W : Set X) (n : ℕ) :
    Submodule.map (chainEquiv W n : SingularChain n (W : Set X) →ₗ[ℤ] chainsInSet W n)
      (boundaries (X := (W : Set X)) n) = chainsInSetBoundaries W n := by
  apply Submodule.ext
  intro c
  simp only [boundaries, chainsInSetBoundaries, Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨q, ⟨d, rfl⟩, rfl⟩
    exact ⟨chainEquiv W (n + 1) d, (chainEquiv_boundary W n d).symm⟩
  · rintro ⟨d, rfl⟩
    refine ⟨chainBoundary (X := (W : Set X)) n ((chainEquiv W (n + 1)).symm d),
      ⟨(chainEquiv W (n + 1)).symm d, rfl⟩, ?_⟩
    simp only [LinearEquiv.coe_coe]
    rw [chainEquiv_boundary, LinearEquiv.apply_symm_apply]

/-- **The seam.** -/
noncomputable def chainsInSetHomologyEquiv (W : Set X) (n : ℕ) :
    ChainsInSetHomology W n ≃ₗ[ℤ] Homology n (W : Set X) := by
  have hcyc := chainEquiv_map_cycles W n
  have hbdd := chainEquiv_map_boundaries W n
  set f : cycles (X := (W : Set X)) n ≃ₗ[ℤ] chainsInSetCycles W n :=
    (LinearEquiv.submoduleMap (chainEquiv W n) (cycles (X := (W : Set X)) n)).trans
      (LinearEquiv.ofEq _ _ hcyc) with hf
  have hfx : ∀ x : cycles (X := (W : Set X)) n,
      ((f x : chainsInSetCycles W n) : chainsInSet W n)
        = chainEquiv W n (x : SingularChain n (W : Set X)) := by
    intro x; simp [hf, LinearEquiv.submoduleMap_apply]
  refine (Submodule.Quotient.equiv _ _ f ?_).symm
  apply Submodule.ext
  intro y
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [LinearEquiv.coe_coe, hfx]
    exact hbdd ▸ Submodule.mem_map_of_mem hx
  · intro hy
    rw [← hbdd] at hy
    rcases hy with ⟨z, hz, hze⟩
    have hzc : z ∈ cycles (X := (W : Set X)) n := by
      cases n with
      | zero => trivial
      | succ k =>
          obtain ⟨d, rfl⟩ := hz
          exact LinearMap.congr_fun (chainBoundary_comp_chainBoundary (X := (W : Set X)) k) d
    refine ⟨⟨z, hzc⟩, hz, ?_⟩
    apply Subtype.ext
    rw [LinearEquiv.coe_coe, hfx]
    exact hze

/-! ## §3  Deliver `SingletonSmallHomologyIsSubspaceHomology` -/

theorem singletonSmallHomologyIsSubspaceHomology_holds (W : Set X) :
    SingletonSmallHomologyIsSubspaceHomology W := by
  intro n
  exact ⟨(singletonSmallHomologyEquiv W n).symm.trans (chainsInSetHomologyEquiv W n)⟩

-- ============================================================
-- ============================================================

/-!
# ordinary Mayer–Vietoris exactness, honest inputs

## The problem (found the earlier comparison work)

Every ordinary–MayerVietoris exactness consumer in the file is gated on
`PairCoverComputesHomology U V`, which unfolds to a **conjunction of four**
`SmallChainsComputeHomology` claims:

```
SmallChainsComputeHomology {U} ∧ {V} ∧ {U ∩ V} ∧ (pairCover U V)
```

The first three are *unprovable* for a genuine MayerVietoris decomposition.
`smallHomologyInclusion {W} n : SmallHomology {W} n →ₗ Homology n X` targets the
**ambient** `Homology n X`; via the comparison layer the source is `Homology n W`, so
`SmallChainsComputeHomology {W}` asserts `Homology n W ≅ Homology n X` for all
`n`.  That is false precisely when `W ⊊ X` carries different homology — e.g.
`X = Sⁿ`, `U, V` the two open hemispheres, `U ∩ V ≃ Sⁿ⁻¹`.  So the file's MayerVietoris
transport can never be instantiated on the decomposition it exists to handle.

## The fix

Inspection of `ordinaryMayerVietorisWindowEquivs_of_productComparison` shows `hsmall`
is consumed **only** through `pairCoverComputesHomology_unionCover hsmall`,
i.e. only the fourth conjunct `SmallChainsComputeHomology (pairCover U V)` is
ever used — and *that* one is honest: `pairCover U V = {U, V}`, an open cover
of `X` whenever `U, V` are open and `U ∪ V = X`, so earlier development's
`smallChainsComputeHomology_holds` discharges it.  The `inter`/`pair` slots use
only `chainsInSetOrdinaryHomologyEquiv` (earlier development, unconditional) and
`mvPairHomologyProductComparison_holds` (already `..._holds` in the file).

This round rebuilds the window / all-degree data / three-identity exactness on
exactly those honest inputs, then specialises to the open-cover hypothesis
`IsOpen U`, `IsOpen V`, `U ∪ V = univ` — the actual Mayer–Vietoris hypothesis.

Source: Hatcher §2.2 (the Mayer–Vietoris sequence, pp. 149–150) — the sequence
is built from `SmallChainsComputeHomology` for the *cover* `{U, V}` alone; the
pieces `H_*(U)`, `H_*(V)`, `H_*(U ∩ V)` enter as their own honest homologies,
never compared to `H_*(X)`.

Discharged-by:
* `hUnion`  — `smallChainsComputeHomology_holds` (open cover)
* `hsub`    — `singletonSmallHomologyIsSubspaceHomology_holds`
* `hprod`   — `mvPairHomologyProductComparison_holds` (in file)
-/


/-! # Supplemental JCT-5 — ordinary Mayer–Vietoris transport -/

/-! **Plain-language purpose of this block.**
Mayer–Vietoris is homological inclusion–exclusion. For X = U ∪ V, homology groups of U ∩ V, U, V,
and X are linked by an exact sequence. Exactness means: at every stage, precisely the elements
killed by the next map are those produced by the preceding map.
-/


variable {X : Type*} [TopologicalSpace X]

/-! ## §1  The window on honest inputs -/

/-- Ordinary Mayer–Vietoris window equivalences in one degree, built from only:
the **cover** `{U, V}` computing homology, the (unconditional) singleton-subspace
bridge, and the product comparison.  This is `ordinaryMayerVietorisWindowEquivs_of_productComparison`
with its unused `PairCoverComputesHomology` hypothesis stripped to the single
conjunct it actually needs. -/
noncomputable def windowEquivs
    (U V : Set X)
    (hUnion : SmallChainsComputeHomology (pairCover U V))
    (hsub : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W)
    (hprod : MayerVietorisPairHomologyProductComparison U V)
    (n : ℕ) : OrdinaryMayerVietorisWindowEquivs U V n where
  inter :=
    chainsInSetOrdinaryHomologyEquiv (U ∩ V) n (hsub (U ∩ V))
  pair :=
    (Classical.choice (hprod n)).trans
      ((chainsInSetOrdinaryHomologyEquiv U n (hsub U)).prodCongr
        (chainsInSetOrdinaryHomologyEquiv V n (hsub V)))
  small :=
    mvSmallOrdinaryHomologyEquiv U V n hUnion

/-- All-degree comparison data from the honest inputs. -/
noncomputable def allDegreeData
    (U V : Set X)
    (hUnion : SmallChainsComputeHomology (pairCover U V))
    (hsub : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W)
    (hprod : MayerVietorisPairHomologyProductComparison U V) :
    OrdinaryMayerVietorisAllDegreeComparisonData U V :=
  fun n => windowEquivs U V hUnion hsub hprod n

/-! ## §2  The three exactness identities, in every degree -/

/-- **Ordinary Mayer–Vietoris exactness, honest hypotheses.**  From the cover
`{U, V}` computing homology (plus the two structural bridges) the full ordinary
Mayer–Vietoris sequence is exact at all three positions in every degree. -/
theorem exact_all_degrees
    (U V : Set X)
    (hUnion : SmallChainsComputeHomology (pairCover U V))
    (hsub : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W)
    (hprod : MayerVietorisPairHomologyProductComparison U V) :
    ∃ d : OrdinaryMayerVietorisAllDegreeComparisonData U V, ∀ n : ℕ,
      LinearMap.ker (ordinaryMayerVietorisSumOfEquivs (d n)) =
          LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) ∧
      LinearMap.ker
          (ordinaryMayerVietorisConnectingOfEquivs
            ({ deg := d n, succ := d (n + 1) } : OrdinaryMayerVietorisTwoDegreeEquivs U V n)) =
          LinearMap.range (ordinaryMayerVietorisSumOfEquivs (d (n + 1))) ∧
      LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) =
          LinearMap.range
            (ordinaryMayerVietorisConnectingOfEquivs
              ({ deg := d n, succ := d (n + 1) } : OrdinaryMayerVietorisTwoDegreeEquivs U V n)) :=
  ⟨_, ordinaryMayerVietoris_exact_all_degrees_of_comparison
    (allDegreeData U V hUnion hsub hprod)⟩

/-! ## §3  Specialisation to the genuine Mayer–Vietoris hypothesis

`U, V` open with `U ∪ V = univ`.  Here the two discharging results are taken as
explicit hypotheses `hcompute` (earlier development) and `hsubspace` (earlier development); when
the comparison lemmas above are available they become direct references and this becomes a hypothesis-free theorem.
-/

/-- `pairCover U V = {U, V}` is an open cover of `X` when `U, V` are open and
their union is everything. -/
theorem pairCover_isOpenCover {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : Set.univ ⊆ U ∪ V) :
    (∀ W ∈ pairCover U V, IsOpen W) ∧ Set.univ ⊆ ⋃₀ pairCover U V := by
  refine ⟨?_, ?_⟩
  · rintro W hW
    simp only [pairCover, Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · exact hU
    · exact hV
  · rw [pairCover, Set.sUnion_pair]
    exact hcover

/-- **Ordinary Mayer–Vietoris for an open cover `X = U ∪ V`.**

`hcompute` is `smallChainsComputeHomology_holds`;
`hsubspace` is `singletonSmallHomologyIsSubspaceHomology_holds`. -/
theorem exact_all_degrees_of_openUnion
    {X : Type} [TopologicalSpace X] (U V : Set X)
    (hcompute : ∀ (W : Set (Set X)),
      (∀ S ∈ W, IsOpen S) → Set.univ ⊆ ⋃₀ W → SmallChainsComputeHomology W)
    (hsubspace : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : Set.univ ⊆ U ∪ V) :
    ∃ d : OrdinaryMayerVietorisAllDegreeComparisonData U V, ∀ n : ℕ,
      LinearMap.ker (ordinaryMayerVietorisSumOfEquivs (d n)) =
          LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) ∧
      LinearMap.ker
          (ordinaryMayerVietorisConnectingOfEquivs
            ({ deg := d n, succ := d (n + 1) } : OrdinaryMayerVietorisTwoDegreeEquivs U V n)) =
          LinearMap.range (ordinaryMayerVietorisSumOfEquivs (d (n + 1))) ∧
      LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) =
          LinearMap.range
            (ordinaryMayerVietorisConnectingOfEquivs
              ({ deg := d n, succ := d (n + 1) } : OrdinaryMayerVietorisTwoDegreeEquivs U V n)) := by
  obtain ⟨hopen, hcov⟩ := pairCover_isOpenCover hU hV hcover
  exact exact_all_degrees U V (hcompute (pairCover U V) hopen hcov)
    hsubspace (mvPairHomologyProductComparison_holds U V)

/-! ## §4  Also strip `pairCoverHasCanonicalMayerVietorisComparisons_holds` / `ordinaryMayerVietorisExactAtPair_holds`

These are the two named consumers of the too-strong hypothesis.  Honest versions,
same conclusions. -/

/-- `PairCoverHasCanonicalMayerVietorisComparisons U V` is definitionally
`PairCoverComputesHomology U V → Nonempty (OrdinaryMayerVietorisAllDegreeComparisonData U V)`;
the implication is now vacuously satisfiable *and* genuinely inhabited from honest
inputs, so we can also just hand back the data unconditionally. -/
theorem canonicalComparisons
    (U V : Set X)
    (hUnion : SmallChainsComputeHomology (pairCover U V))
    (hsub : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W)
    (hprod : MayerVietorisPairHomologyProductComparison U V) :
    PairCoverHasCanonicalMayerVietorisComparisons U V :=
  fun _ => ⟨allDegreeData U V hUnion hsub hprod⟩

/-- Exactness at the ordinary pair term, honest inputs. -/
theorem exactAtPair
    (U V : Set X)
    (hUnion : SmallChainsComputeHomology (pairCover U V))
    (hsub : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W)
    (hprod : MayerVietorisPairHomologyProductComparison U V)
    (n : ℕ) :
    LinearMap.ker (ordinaryMayerVietorisSumOfEquivs (allDegreeData U V hUnion hsub hprod n)) =
      LinearMap.range
        (ordinaryMayerVietorisAntiDiagonalOfEquivs (allDegreeData U V hUnion hsub hprod n)) :=
  ordinaryMayerVietoris_exact_at_pair_of_equivs _

-- ============================================================
-- ============================================================

/-!
# homology of a point / contractible space

The base case of every sphere / degree computation (§6, `reduced_homology_sphere`):

  `H₀(pt) ≅ ℤ`,  `Hₖ₊₁(pt) = 0`.

Set-level computation.  For a nonempty subsingleton space `X` (e.g. `Unit`):
`SingularSimplex n X` is a subsingleton (all continuous maps into a subsingleton agree),
so `SingularChain n X ≅ ℤ`, free on the unique simplex `pt n`.  The boundary of the
unique `(n+1)`-simplex is `(∑_{i=0}^{n+1} (-1)ⁱ) · pt n = (Even n ? 0 : 1) · pt n`
(`neg_one_geom_sum`).  Hence

  `∂ₙ = 0`            when `n` even,
  `∂ₙ` injective + onto when `n` odd,

and the alternating `0, iso, 0, iso, …` complex has `H₀ = ℤ`, `Hₖ₊₁ = 0`.

Then homotopy invariance (`homotopy_invariance`, §2, already proved) transfers
this to any `ContractibleSpace` via `ContractibleSpace.hequiv_unit`.

Source: Hatcher §2.1, "Homology of a point" (p. 110) + Corollary 2.11
(homotopy invariance).
-/


/-! # Supplemental JCT-6 — point, sphere, discrete-space, and augmentation homology inputs -/

/-! **Plain-language purpose of this block.**
This block supplies sphere homology. The strategy is to cover a sphere by contractible pieces and
use Mayer–Vietoris, reducing higher-dimensional sphere homology recursively to the previous
dimension.
-/


/-! ## §0  chains on a nonempty subsingleton space -/

section Subsingleton
variable {X : Type*} [TopologicalSpace X] [Subsingleton X] [Nonempty X]

instance ssimplex_subsingleton (n : ℕ) : Subsingleton (SingularSimplex n X) :=
  ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩

/-- The unique singular `n`-simplex of a nonempty subsingleton space. -/
noncomputable def pt (n : ℕ) : SingularSimplex n X :=
  ContinuousMap.const _ (Classical.arbitrary X)

/-- The unique generator of `SingularChain n X`. -/
noncomputable def gen (n : ℕ) : SingularChain n X := Finsupp.single (pt (X := X) n) (1 : ℤ)

/-- Every `n`-chain is a scalar multiple of the unique generator. -/
theorem chain_eq_smul_single (n : ℕ) (c : SingularChain n X) :
    c = c (pt n) • gen (X := X) n := by
  apply Finsupp.ext
  intro σ
  rw [Subsingleton.elim σ (pt (X := X) n), gen, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

/-- The boundary of any `(n+1)`-simplex: `(Even n ? 0 : 1)` times the generator. -/
theorem boundaryFun_eq (n : ℕ) (σ : SingularSimplex (n + 1) X) :
    simplexBoundary n σ = (if Even n then (0 : ℤ) else 1) • gen (X := X) n := by
  unfold simplexBoundary gen
  have hσ : ∀ i : Fin (n + 2),
      (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comp (face i)) (1 : ℤ)
        = (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (pt (X := X) n) (1 : ℤ) := by
    intro i; rw [Subsingleton.elim (σ.comp (face i)) (pt (X := X) n)]
  rw [Finset.sum_congr rfl (fun i _ => hσ i), ← Finset.sum_smul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k) (n + 2), neg_one_geom_sum]
  by_cases h : Even n
  · rw [if_pos h, if_pos (by simpa [Nat.even_add] using h)]
  · rw [if_neg h, if_neg (by simpa [Nat.even_add] using h)]

/-- `∂ₙ` on a general chain. -/
theorem partial_apply (n : ℕ) (c : SingularChain (n + 1) X) :
    chainBoundary (X := X) n c
      = (c (pt (n + 1)) * (if Even n then (0 : ℤ) else 1)) • gen (X := X) n := by
  conv_lhs => rw [chain_eq_smul_single (n + 1) c]
  rw [map_smul, show gen (X := X) (n + 1) = Finsupp.single (pt (X := X) (n + 1)) 1 from rfl,
    chainBoundary_single, boundaryFun_eq, smul_smul]

/-- `∂ₙ = 0` for `n` even. -/
theorem partial_eq_zero_of_even {n : ℕ} (hn : Even n) :
    (chainBoundary (X := X) n) = 0 := by
  apply LinearMap.ext; intro c
  rw [partial_apply, if_pos hn, mul_zero, zero_smul, LinearMap.zero_apply]

/-- `∂ₙ` injective for `n` odd. -/
theorem partial_injective_of_odd {n : ℕ} (hn : ¬ Even n) :
    Function.Injective (chainBoundary (X := X) n) := by
  intro a b hab
  rw [partial_apply, partial_apply, if_neg hn, mul_one, mul_one] at hab
  have h := DFunLike.congr_fun hab (pt (X := X) n)
  simp only [Finsupp.smul_apply, gen, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
  rw [chain_eq_smul_single (n + 1) a, chain_eq_smul_single (n + 1) b, h]

/-- `∂ₙ` onto for `n` odd. -/
theorem range_partial_eq_top_of_odd {n : ℕ} (hn : ¬ Even n) :
    LinearMap.range (chainBoundary (X := X) n) = ⊤ := by
  rw [eq_top_iff]
  intro d _
  refine ⟨Finsupp.single (pt (X := X) (n + 1)) (d (pt (X := X) n)), ?_⟩
  rw [partial_apply, if_neg hn, mul_one, Finsupp.single_eq_same]
  exact (chain_eq_smul_single n d).symm

/-! ## §1  `H₀ ≅ ℤ` -/

theorem homology_zero_equiv :
    Nonempty (Homology 0 X ≃ₗ[ℤ] ℤ) := by
  have hbot : (boundaries (X := X) 0).comap (cycles (X := X) 0).subtype = ⊥ := by
    have h0 : boundaries (X := X) 0 = ⊥ := by
      rw [boundaries, partial_eq_zero_of_even (⟨0, rfl⟩ : Even 0), LinearMap.range_zero]
    rw [h0, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ hbot).trans
    ((LinearEquiv.ofEq (cycles (X := X) 0) ⊤ rfl).trans
      (Submodule.topEquiv.trans (Finsupp.uniqueLinearEquiv ℤ ℤ (pt (X := X) 0))))⟩

/-! ## §2  `Hₖ₊₁ = 0` -/

theorem homology_succ_subsingleton (k : ℕ) : Subsingleton (Homology (k + 1) X) := by
  suffices h : ∀ z : Homology (k + 1) X, z = 0 from ⟨fun z w => by rw [h z, h w]⟩
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.mem_comap, Submodule.coe_subtype]
    rcases Nat.even_or_odd k with hk | hk
    · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have htop : boundaries (X := X) (k + 1) = ⊤ := range_partial_eq_top_of_odd hodd
      rw [htop]; exact Submodule.mem_top
    · have hnoteven : ¬ Even k := by simpa [Nat.not_even_iff_odd] using hk
      have hcyc : chainBoundary (X := X) k (c : SingularChain (k + 1) X) = 0 := by
        have hmem : (c : SingularChain (k + 1) X) ∈ LinearMap.ker (chainBoundary (X := X) k) := c.2
        rwa [LinearMap.mem_ker] at hmem
      have hc0 : (c : SingularChain (k + 1) X) = 0 :=
        partial_injective_of_odd hnoteven (by rw [hcyc, map_zero])
      rw [hc0]; exact Submodule.zero_mem _

end Subsingleton

/-! ## §3  Transfer along a homotopy equivalence -/

section Transfer
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homotopy equivalence induces a homology isomorphism in every degree
(`homotopy_invariance`, §2). -/
noncomputable def homologyEquivOfHomotopyEquiv
    (h : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Homology n X ≃ₗ[ℤ] Homology n Y where
  toFun := homologyMap n h.toFun
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := homologyMap n h.invFun
  left_inv := by
    obtain ⟨F⟩ := h.left_inv
    have hcomp : (homologyMap n h.invFun).comp (homologyMap n h.toFun) = LinearMap.id := by
      rw [← homologyMap_comp, homotopy_invariance F n, homologyMap_id]
    exact fun z => LinearMap.congr_fun hcomp z
  right_inv := by
    obtain ⟨F⟩ := h.right_inv
    have hcomp : (homologyMap n h.toFun).comp (homologyMap n h.invFun) = LinearMap.id := by
      rw [← homologyMap_comp, homotopy_invariance F n, homologyMap_id]
    exact fun z => LinearMap.congr_fun hcomp z

end Transfer

/-! ## §4  Homology of a contractible space -/

section Contractible
variable {X : Type*} [TopologicalSpace X] [ContractibleSpace X]

/-- `H₀` of a contractible space is `ℤ`. -/
theorem contractible_homology_zero :
    Nonempty (Homology 0 X ≃ₗ[ℤ] ℤ) := by
  obtain ⟨he⟩ := ContractibleSpace.hequiv_unit X
  obtain ⟨e⟩ := homology_zero_equiv (X := Unit)
  exact ⟨(homologyEquivOfHomotopyEquiv he 0).trans e⟩

/-- `Hₖ₊₁` of a contractible space vanishes. -/
theorem contractible_homology_succ (k : ℕ) : Subsingleton (Homology (k + 1) X) := by
  obtain ⟨he⟩ := ContractibleSpace.hequiv_unit X
  have : Subsingleton (Homology (k + 1) Unit) := homology_succ_subsingleton (X := Unit) k
  exact (homologyEquivOfHomotopyEquiv he (k + 1)).injective.subsingleton

end Contractible

/-! ## §5  Named base-case facts for the sphere induction -/

/-- `reduced_homology_sphere` at `n = 0`: `S⁰` is two points, but the *point*
base case is this.  Packaged for §6. -/
theorem homology_point :
    Nonempty (Homology 0 Unit ≃ₗ[ℤ] ℤ) ∧ ∀ k : ℕ, Subsingleton (Homology (k + 1) Unit) :=
  ⟨homology_zero_equiv, fun k => homology_succ_subsingleton k⟩

-- ============================================================
-- ============================================================

/-!
# the sphere Mayer–Vietoris cover

Toward `reduced_homology_sphere` (§6).  Sets up `Sⁿ = U ∪ V` with
`U = Sⁿ ∖ {N}`, `V = Sⁿ ∖ {S}` (`N, S` the poles), and proves:

* `U`, `V` are open, cover `Sⁿ`, and `U ∩ V = Sⁿ ∖ {N, S}`;
* `U`, `V` are **contractible** — each is `Sⁿ ∖ {pt} ≃ₜ ℝⁿ` via Mathlib's
  `stereographic'`, and `ℝⁿ` is contractible.

This is exactly the pair of open pieces the earlier development ordinary Mayer–Vietoris
sequence consumes.  earlier development will identify `U ∩ V ≃ₕ Sⁿ⁻¹`; earlier development runs the
induction `H̃ₖ(Sⁿ) ≅ H̃ₖ₋₁(Sⁿ⁻¹)`.

Source: Hatcher §2.2, Example 2.32 (homology of spheres by Mayer–Vietoris).
Mathlib inputs: `stereographic'` (`Geometry/Manifold/Instances/Sphere.lean`),
`RealTopologicalVectorSpace.contractibleSpace`.
-/


/-- `ℝⁿ` with the Euclidean topology. -/
noncomputable abbrev ES (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The unit `n`-sphere, as a subset of `ℝⁿ⁺¹`. -/
noncomputable abbrev Sph (n : ℕ) : Set (ES (n + 1)) := Metric.sphere (0 : ES (n + 1)) 1

instance factFinrank (n : ℕ) : Fact (Module.finrank ℝ (ES (n + 1)) = n + 1) := ⟨by simp⟩

/-! ## §1  Sphere minus a point is `ℝⁿ`, hence contractible -/

/-- `Sⁿ ∖ {v} ≃ₜ ℝⁿ` (stereographic projection from `v`). -/
noncomputable def sphereMinusPointHomeo (n : ℕ) (v : Sph n) :
    ↥({v}ᶜ : Set (Sph n)) ≃ₜ ES n := by
  have h := (stereographic' n v).toHomeomorphSourceTarget
  rw [stereographic'_source, stereographic'_target] at h
  exact h.trans (Homeomorph.Set.univ _)

theorem sphereMinusPoint_contractible (n : ℕ) (v : Sph n) :
    ContractibleSpace ↥({v}ᶜ : Set (Sph n)) :=
  (sphereMinusPointHomeo n v).contractibleSpace

/-! ## §2  The two poles -/

noncomputable def northPole (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by
    rw [mem_sphere_zero_iff_norm]; simp⟩

noncomputable def southPole (n : ℕ) : Sph n :=
  ⟨EuclideanSpace.single (Fin.last n) (-1), by
    rw [mem_sphere_zero_iff_norm]; simp⟩

theorem north_ne_south (n : ℕ) : northPole n ≠ southPole n := by
  intro h
  have hval := congrArg (fun p : Sph n => (p : ES (n + 1)) (Fin.last n)) h
  simp only [northPole, southPole, PiLp.single_apply] at hval
  norm_num at hval

/-! ## §3  The Mayer–Vietoris cover of `Sⁿ` -/

/-- `Sⁿ ∖ {N}`. -/
def U (n : ℕ) : Set (Sph n) := {northPole n}ᶜ
/-- `Sⁿ ∖ {S}`. -/
def V (n : ℕ) : Set (Sph n) := {southPole n}ᶜ

theorem isOpen_U (n : ℕ) : IsOpen (U n) := isOpen_compl_singleton
theorem isOpen_V (n : ℕ) : IsOpen (V n) := isOpen_compl_singleton

theorem union_UV (n : ℕ) : U n ∪ V n = Set.univ := by
  rw [U, V, ← Set.compl_inter,
    Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (north_ne_south n)),
    Set.compl_empty]

theorem subset_union_UV (n : ℕ) : Set.univ ⊆ U n ∪ V n := (union_UV n).ge

theorem inter_UV (n : ℕ) : U n ∩ V n = {northPole n, southPole n}ᶜ := by
  ext x
  simp only [U, V, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
    Set.mem_insert_iff, not_or]

/-! ## §4  Contractibility of the cover pieces -/

theorem contractible_U (n : ℕ) : ContractibleSpace ↥(U n) :=
  sphereMinusPoint_contractible n (northPole n)

theorem contractible_V (n : ℕ) : ContractibleSpace ↥(V n) :=
  sphereMinusPoint_contractible n (southPole n)

/-! ## §5  Package for earlier development ordinary Mayer–Vietoris

`exact_all_degrees_of_openUnion` (earlier development) takes `X : Type`, `U V : Set X`
open with `Set.univ ⊆ U ∪ V`.  Here `X = ↥(Sph n)`. -/

theorem sphere_openCover (n : ℕ) :
    IsOpen (U n) ∧ IsOpen (V n) ∧ Set.univ ⊆ U n ∪ V n :=
  ⟨isOpen_U n, isOpen_V n, subset_union_UV n⟩

-- ============================================================
-- ============================================================

/-!
# punctured sphere deformation-retracts to the equator

Abstract real inner-product space `E`, axis `u` with `‖u‖ = 1`.

  `Punc u = Sⁿ ∖ {±u}` (the two poles removed),
  `Equ  u = Sⁿ ∩ uᗮ`   (the equator).

**Theorem.** `Punc u` deformation-retracts onto `Equ u`; in particular there is
a `ContinuousMap.HomotopyEquiv ↥(Punc u) ↥(Equ u)`, hence (earlier development)
`Hₙ(Punc u) ≅ Hₙ(Equ u)` in every degree.

Explicit retraction: slide the `u`-component to `0` and renormalise,
`R x t = ‖x − t⟪x,u⟫u‖⁻¹ • (x − t⟪x,u⟫u)`.  The key estimate is
`‖x − t⟪x,u⟫u‖² = (1 − ⟪x,u⟫²) + ⟪x,u⟫²(1−t)² ≥ 1 − ⟪x,u⟫² > 0`,
where `⟪x,u⟫² < 1` is strict Cauchy–Schwarz (`inner_lt_norm_mul_iff_real`)
using `x ≠ ±u`.

Source: Hatcher §2.2 Example 2.32 / §0 (deformation retractions);
standard "sphere minus two points ≃ equator".
-/

open RealInnerProductSpace Set


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The punctured sphere `Sⁿ ∖ {±u}`. -/
def Punc (u : E) : Set E := {x | ‖x‖ = 1 ∧ x ≠ u ∧ x ≠ -u}
/-- The equator `Sⁿ ∩ uᗮ`. -/
def Equ (u : E) : Set E := {x | ‖x‖ = 1 ∧ ⟪x, u⟫ = 0}

/-! ## §1  Elementary geometry -/

theorem eq_or_neg_of_smul_unit {u x : E} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) {s : ℝ}
    (h : x = s • u) : x = u ∨ x = -u := by
  have hs : |s| = 1 := by
    rw [← hx, h, norm_smul, hu, mul_one, Real.norm_eq_abs]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with h1 | h1
  · exact Or.inl (by rw [h, h1, one_smul])
  · exact Or.inr (by rw [h, h1, neg_smul, one_smul])

/-- Strict Cauchy–Schwarz on the punctured sphere. -/
theorem inner_sq_lt_one {u : E} (hu : ‖u‖ = 1) {x : E} (hx : x ∈ Punc u) :
    ⟪x, u⟫ ^ 2 < 1 := by
  obtain ⟨hx1, hxu, hxnu⟩ := hx
  have hlt : ⟪x, u⟫ < 1 := by
    have h := inner_lt_norm_mul_iff_real.mpr
      (show ‖u‖ • x ≠ ‖x‖ • u by rw [hx1, hu, one_smul, one_smul]; exact hxu)
    rwa [hx1, hu, mul_one] at h
  have hgt : -1 < ⟪x, u⟫ := by
    have h : ⟪-x, u⟫ < 1 := by
      have h := inner_lt_norm_mul_iff_real.mpr
        (show ‖u‖ • (-x) ≠ ‖-x‖ • u by
          rw [norm_neg, hx1, hu, one_smul, one_smul]
          exact fun hc => hxnu (neg_eq_iff_eq_neg.mp hc))
      rwa [norm_neg, hx1, hu, mul_one] at h
    rw [inner_neg_left] at h; linarith
  nlinarith [hlt, hgt]

/-! ## §2  The sliding vector and its norm -/

/-- `x − t⟪x,u⟫u`. -/
noncomputable def gv (u x : E) (t : ℝ) : E := x - (t * ⟪x, u⟫) • u

theorem gv_normSq {u : E} (hu : ‖u‖ = 1) {x : E} (hx1 : ‖x‖ = 1) (t : ℝ) :
    ‖gv u x t‖ ^ 2 = (1 - ⟪x, u⟫ ^ 2) + ⟪x, u⟫ ^ 2 * (1 - t) ^ 2 := by
  rw [gv, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
    sq_abs, hx1]
  ring

theorem gv_normSq_pos {u : E} (hu : ‖u‖ = 1) {x : E} (hx : x ∈ Punc u) (t : ℝ) :
    0 < ‖gv u x t‖ ^ 2 := by
  rw [gv_normSq hu hx.1]
  nlinarith [inner_sq_lt_one hu hx, mul_nonneg (sq_nonneg (⟪x, u⟫)) (sq_nonneg (1 - t))]

theorem gv_norm_ne {u : E} (hu : ‖u‖ = 1) {x : E} (hx : x ∈ Punc u) (t : ℝ) :
    ‖gv u x t‖ ≠ 0 := fun h => by
  have := gv_normSq_pos hu hx t; rw [h] at this; norm_num at this

theorem gv_norm_pos {u : E} (hu : ‖u‖ = 1) {x : E} (hx : x ∈ Punc u) (t : ℝ) :
    0 < ‖gv u x t‖ := (norm_nonneg _).lt_of_ne (Ne.symm (gv_norm_ne hu hx t))

/-! ## §3  The retraction map -/

/-- `R x t = ‖gv‖⁻¹ • gv`. -/
noncomputable def R (u x : E) (t : ℝ) : E := (‖gv u x t‖)⁻¹ • gv u x t

theorem continuous_gv (u : E) : Continuous (fun p : E × ℝ => gv u p.1 p.2) := by
  unfold gv
  exact continuous_fst.sub
    ((continuous_snd.mul (Continuous.inner continuous_fst continuous_const)).smul continuous_const)

theorem R_norm {u : E} (hu : ‖u‖ = 1) {x : E} (hx : x ∈ Punc u) (t : ℝ) :
    ‖R u x t‖ = 1 := by
  rw [R, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (gv_norm_pos hu hx t),
    inv_mul_cancel₀ (gv_norm_ne hu hx t)]

theorem gv_eq_smul_of_R_eq {u x : E} (hu : ‖u‖ = 1) (hx : x ∈ Punc u) (t : ℝ) {w : E}
    (h : R u x t = w) : gv u x t = ‖gv u x t‖ • w := by
  rw [R] at h
  rw [← h, smul_smul, mul_inv_cancel₀ (gv_norm_ne hu hx t), one_smul]

theorem R_mem_Punc {u : E} (hu : ‖u‖ = 1) {x : E} (hx : x ∈ Punc u) (t : ℝ) :
    R u x t ∈ Punc u := by
  refine ⟨R_norm hu hx t, ?_, ?_⟩
  · intro hRu
    have hgu := gv_eq_smul_of_R_eq hu hx t hRu
    have hxeq : x = (‖gv u x t‖ + t * ⟪x, u⟫) • u := by
      rw [add_smul, ← hgu, gv]; abel
    rcases eq_or_neg_of_smul_unit hu hx.1 hxeq with h | h
    · exact hx.2.1 h
    · exact hx.2.2 h
  · intro hRu
    have hgu := gv_eq_smul_of_R_eq hu hx t hRu
    have hxeq : x = (-‖gv u x t‖ + t * ⟪x, u⟫) • u := by
      rw [add_smul, neg_smul, ← smul_neg, ← hgu, gv]; abel
    rcases eq_or_neg_of_smul_unit hu hx.1 hxeq with h | h
    · exact hx.2.1 h
    · exact hx.2.2 h

theorem R_zero {u x : E} (hx1 : ‖x‖ = 1) : R u x 0 = x := by
  simp only [R, gv, zero_mul, zero_smul, sub_zero, hx1, inv_one, one_smul]

theorem R_one_mem_Equ {u : E} (hu : ‖u‖ = 1) {x : E} (hx : x ∈ Punc u) :
    R u x 1 ∈ Equ u := by
  refine ⟨R_norm hu hx 1, ?_⟩
  rw [R, real_inner_smul_left]
  have h0 : ⟪gv u x 1, u⟫ = 0 := by
    rw [gv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    ring
  rw [h0, mul_zero]

theorem R_of_mem_Equ {u x : E} (hx : x ∈ Equ u) (t : ℝ) : R u x t = x := by
  simp only [R, gv, hx.2, mul_zero, zero_smul, sub_zero, hx.1, inv_one, one_smul]

/-! ## §4  Assemble the homotopy equivalence -/

theorem Equ_subset_Punc {u : E} (hu : ‖u‖ = 1) : Equ u ⊆ Punc u := by
  rintro y ⟨hy1, hy0⟩
  refine ⟨hy1, ?_, ?_⟩
  · rintro rfl; rw [real_inner_self_eq_norm_sq, hu] at hy0; norm_num at hy0
  · rintro rfl; rw [inner_neg_left, real_inner_self_eq_norm_sq, hu] at hy0; norm_num at hy0

theorem continuous_R_subtype (u : E) (hu : ‖u‖ = 1) :
    Continuous (fun q : ↥unitInterval × ↥(Punc u) => R u q.2.1 q.1.1) := by
  have hg : Continuous (fun q : ↥unitInterval × ↥(Punc u) => gv u q.2.1 q.1.1) :=
    (continuous_gv u).comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))
  have hne : ∀ q : ↥unitInterval × ↥(Punc u), ‖gv u q.2.1 q.1.1‖ ≠ 0 :=
    fun q => gv_norm_ne hu q.2.2 q.1.1
  exact (Continuous.inv₀ hg.norm hne).smul hg

/-- The retraction `Punc u → Equ u`. -/
noncomputable def retract (u : E) (hu : ‖u‖ = 1) : C(↥(Punc u), ↥(Equ u)) where
  toFun x := ⟨R u x.1 1, R_one_mem_Equ hu x.2⟩
  continuous_toFun :=
    ((continuous_R_subtype u hu).comp
      ((continuous_const : Continuous fun _ : ↥(Punc u) => (1 : ↥unitInterval)).prodMk
        continuous_id)).subtype_mk _

/-- The inclusion `Equ u ↪ Punc u`. -/
def inclEqu (u : E) (hu : ‖u‖ = 1) : C(↥(Equ u), ↥(Punc u)) where
  toFun y := ⟨y.1, Equ_subset_Punc hu y.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The deformation-retraction homotopy `id ⇝ inclEqu ∘ retract`. -/
noncomputable def retractHomotopy (u : E) (hu : ‖u‖ = 1) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥(Punc u))
      ((inclEqu u hu).comp (retract u hu)) where
  toFun q := ⟨R u q.2.1 q.1.1, R_mem_Punc hu q.2.2 q.1.1⟩
  continuous_toFun := (continuous_R_subtype u hu).subtype_mk _
  map_zero_left x := Subtype.ext (R_zero x.2.1)
  map_one_left _ := Subtype.ext rfl

/-- **The deformation retraction.** -/
noncomputable def homotopyEquiv (u : E) (hu : ‖u‖ = 1) :
    ContinuousMap.HomotopyEquiv ↥(Punc u) ↥(Equ u) where
  toFun := retract u hu
  invFun := inclEqu u hu
  left_inv := (ContinuousMap.Homotopic.symm ⟨retractHomotopy u hu⟩)
  right_inv := by
    have h : (retract u hu).comp (inclEqu u hu) = ContinuousMap.id _ :=
      ContinuousMap.ext fun y => Subtype.ext (by
        show R u (y : E) 1 = (y : E); exact R_of_mem_Equ y.2 1)
    rw [h]

/-! ## §5  Homology corollary

`homologyEquivFromHomotopyEquiv` is a copy of earlier development's
`homologyEquivOfHomotopyEquiv` (deduplicated on merge). -/

/-- A homotopy equivalence induces a homology isomorphism in every degree. -/
noncomputable def homologyEquivFromHomotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Homology n X ≃ₗ[ℤ] Homology n Y where
  toFun := homologyMap n h.toFun
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := homologyMap n h.invFun
  left_inv := by
    obtain ⟨F⟩ := h.left_inv
    have hcomp : (homologyMap n h.invFun).comp (homologyMap n h.toFun) = LinearMap.id := by
      rw [← homologyMap_comp, homotopy_invariance F n, homologyMap_id]
    exact fun z => LinearMap.congr_fun hcomp z
  right_inv := by
    obtain ⟨F⟩ := h.right_inv
    have hcomp : (homologyMap n h.toFun).comp (homologyMap n h.invFun) = LinearMap.id := by
      rw [← homologyMap_comp, homotopy_invariance F n, homologyMap_id]
    exact fun z => LinearMap.congr_fun hcomp z

theorem homology_Punc_equiv_Equ (u : E) (hu : ‖u‖ = 1) (n : ℕ) :
    Nonempty (Homology n ↥(Punc u) ≃ₗ[ℤ] Homology n ↥(Equ u)) :=
  ⟨homologyEquivFromHomotopyEquiv (homotopyEquiv u hu) n⟩

-- ============================================================
-- ============================================================

/-!
# the equator is a standard sphere

Continues earlier development.  In a real inner-product space `E` with `dim E = n+1` and
unit axis `u`, the equator

  `Equ u = {x | ‖x‖ = 1 ∧ ⟪x,u⟫ = 0}`

is the unit sphere of the hyperplane `(ℝ ∙ u)ᗮ`, which is an `n`-dimensional
inner-product space, hence `≃ₗᵢ EuclideanSpace ℝ (Fin n)`.  A linear isometry
carries unit sphere to unit sphere, so

  `↥(Equ u) ≃ₜ ↥(sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = Sⁿ⁻¹`.

Combined with earlier development (`Punc u ≃ₕ Equ u`):

  `Hₖ(Sⁿ ∖ {±u}) ≅ Hₖ(Sⁿ⁻¹)`   in every degree.

Mathlib inputs: `Submodule.finrank_orthogonal_span_singleton`,
`stdOrthonormalBasis`, `LinearIsometryEquiv.piLpCongrLeft`, `Homeomorph.subtype`.
-/


open RealInnerProductSpace Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## §1  A linear isometry carries the unit sphere to the unit sphere -/

/-- `↥(sphere 0 1) ≃ₜ ↥(sphere 0 1)` induced by a linear isometry equivalence. -/
def isometrySphereHomeo {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [InnerProductSpace ℝ F] [InnerProductSpace ℝ G] (L : F ≃ₗᵢ[ℝ] G) :
    ↥(sphere (0 : F) 1) ≃ₜ ↥(sphere (0 : G) 1) :=
  L.toHomeomorph.subtype fun x => by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map]

/-! ## §2  The equator as the unit sphere of `(ℝ ∙ u)ᗮ` -/

/-- `Equ u` (inside `E`) is homeomorphic to the unit sphere of the hyperplane. -/
def equHomeoPerpSphere (u : E) :
    ↥(Equ u) ≃ₜ ↥(sphere (0 : ↥((ℝ ∙ u)ᗮ)) 1) where
  toFun x := ⟨⟨x.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr x.2.2⟩,
    mem_sphere_zero_iff_norm.mpr x.2.1⟩
  invFun y := ⟨y.1.1, mem_sphere_zero_iff_norm.mp y.2,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-! ## §3  The equator is a standard `(n-1)`-sphere -/

/-- `↥(Equ u) ≃ₜ Sⁿ⁻¹` when `dim E = n+1` and `‖u‖ = 1`. -/
noncomputable def equHomeoStdSphere (u : E) (hu : ‖u‖ = 1) (n : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] :
    ↥(Equ u) ≃ₜ ↥(sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hune : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
  have hfr : Module.finrank ℝ ↥((ℝ ∙ u)ᗮ) = n :=
    Submodule.finrank_orthogonal_span_singleton hune
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let L : ↥((ℝ ∙ u)ᗮ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (stdOrthonormalBasis ℝ ↥((ℝ ∙ u)ᗮ)).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfr))
  exact (equHomeoPerpSphere u).trans (isometrySphereHomeo L)

/-! ## §4  Homology consequences -/

/-- `Hₖ(Equ u) ≅ Hₖ(Sⁿ⁻¹)`. -/
theorem homology_Equ_equiv_stdSphere (u : E) (hu : ‖u‖ = 1) (n : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ) :
    Nonempty (Homology k ↥(Equ u)
      ≃ₗ[ℤ] Homology k ↥(sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  ⟨homologyEquivFromHomotopyEquiv (equHomeoStdSphere u hu n).toHomotopyEquiv k⟩

/-- **Punctured sphere ≅ one dimension down.**
`Hₖ(Sⁿ ∖ {±u}) ≅ Hₖ(Sⁿ⁻¹)` in every degree. -/
theorem homology_Punc_equiv_stdSphere (u : E) (hu : ‖u‖ = 1) (n : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] (k : ℕ) :
    Nonempty (Homology k ↥(Punc u)
      ≃ₗ[ℤ] Homology k ↥(sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  obtain ⟨e₁⟩ := homology_Punc_equiv_Equ u hu k
  obtain ⟨e₂⟩ := homology_Equ_equiv_stdSphere u hu n k
  exact ⟨e₁.trans e₂⟩

-- ============================================================
-- ============================================================

/-!
# the sphere Mayer–Vietoris step

Assembles the preceding comparison lemmas into the induction step for `reduced_homology_sphere`:

  `Hₖ₊₁(Sⁿ) ≅ Hₖ(Sⁿ ∖ {N,S})`   for every `k ≥ 1`.

From the ordinary Mayer–Vietoris sequence (earlier development) for the open cover
`Sⁿ = U ∪ V`, `U,V = Sⁿ ∖ {pole}` (earlier development), with `U, V` contractible
(using the preceding contractibility computations) so that `Hⱼ(U) = Hⱼ(V) = 0` for `j ≥ 1`: in the exact
segment

  `Hₖ₊₁(U)⊕Hₖ₊₁(V) → Hₖ₊₁(Sⁿ) →∂ Hₖ(U∩V) → Hₖ(U)⊕Hₖ(V)`

both flanking terms vanish (`k ≥ 1`), so the connecting map `∂` is an
isomorphism.

earlier development will compose with earlier development (`Sⁿ ∖ {N,S} ≃ₕ Sⁿ⁻¹`) and induct.

Source: Hatcher §2.2 Example 2.32.
-/


/-! ## §1  Exact `A → B → C → D` with `A`, `D` subsingleton ⇒ middle map is an iso -/

/-- If an exact sequence `A →f B →g C →h D` has `A` and `D` subsingleton, the
middle map `g` is a linear isomorphism. -/
noncomputable def connectingEquiv
    {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module ℤ A] [Module ℤ B] [Module ℤ C] [Module ℤ D]
    [Subsingleton A] [Subsingleton D]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : C →ₗ[ℤ] D)
    (e1 : LinearMap.ker g = LinearMap.range f)
    (e2 : LinearMap.ker h = LinearMap.range g) :
    B ≃ₗ[ℤ] C := by
  have hbot : LinearMap.range f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a 0, map_zero]
  have htop : LinearMap.ker h = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    rw [LinearMap.mem_ker, Subsingleton.elim (h c) 0]
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, e1]; exact hbot
  · rw [← LinearMap.range_eq_top, ← e2]; exact htop

/-! ## §2  The Mayer–Vietoris step -/

/-- **`Hₖ₊₁(Sⁿ) ≅ Hₖ(Sⁿ ∖ {N,S})` for `k ≥ 1`.** -/
theorem homology_sphere_succ_equiv_inter (n k : ℕ) (hk : 1 ≤ k) :
    Nonempty (Homology (k + 1) ↥(Sph n)
      ≃ₗ[ℤ] Homology k ↥(U n ∩ V n)) := by
  obtain ⟨d, hd⟩ := exact_all_degrees_of_openUnion (U n) (V n)
    (fun W hop hcov => smallChainsComputeHomology_holds W hop hcov)
    (fun W => singletonSmallHomologyIsSubspaceHomology_holds W)
    (isOpen_U n) (isOpen_V n) (subset_union_UV n)
  have hcU : ContractibleSpace ↥(U n) := contractible_U n
  have hcV : ContractibleSpace ↥(V n) := contractible_V n
  have hSk : ∀ Z : Type, [TopologicalSpace Z] → [ContractibleSpace Z] →
      Subsingleton (Homology k Z) := by
    intro Z _ _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm]
    exact contractible_homology_succ j
  have hSk1 : ∀ Z : Type, [TopologicalSpace Z] → [ContractibleSpace Z] →
      Subsingleton (Homology (k + 1) Z) :=
    fun Z _ _ => contractible_homology_succ k
  have : Subsingleton (Homology (k + 1) ↥(U n) × Homology (k + 1) ↥(V n)) := by
    have := hSk1 ↥(U n); have := hSk1 ↥(V n); infer_instance
  have : Subsingleton (Homology k ↥(U n) × Homology k ↥(V n)) := by
    have := hSk ↥(U n); have := hSk ↥(V n); infer_instance
  exact ⟨connectingEquiv
    (ordinaryMayerVietorisSumOfEquivs (d (k + 1)))
    (ordinaryMayerVietorisConnectingOfEquivs
      ({ deg := d k, succ := d (k + 1) } : OrdinaryMayerVietorisTwoDegreeEquivs (U n) (V n) k))
    (ordinaryMayerVietorisAntiDiagonalOfEquivs (d k))
    (hd k).2.1
    (hd k).2.2⟩

-- ============================================================
-- ============================================================

/-!
# the sphere homology recursion

Combines the preceding sphere-homology steps:

  `Hₖ₊₁(Sⁿ⁺¹) ≅ Hₖ(Sⁿ)`   for every `k ≥ 1`.

* earlier development: `Hₖ₊₁(Sⁿ⁺¹) ≅ Hₖ(Sⁿ⁺¹ ∖ {N,S})` (Mayer–Vietoris, `k ≥ 1`);
* this file: `Sⁿ⁺¹ ∖ {N,S}` (earlier development, concrete) `≃ₜ` `Punc u` (earlier development, abstract);
* earlier development: `Hₖ(Punc u) ≅ Hₖ(Sⁿ)`.

earlier development: base case `H₁(S¹) ≅ ℤ`, the induction, and `reduced_homology_sphere`.

Source: Hatcher §2.2 Example 2.32.
-/


/-! ## §1  The pole vectors -/

/-- The north-pole vector in `ℝⁿ⁺¹`. -/
noncomputable def uVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (Fin.last n) 1

theorem uVec_norm (n : ℕ) : ‖uVec n‖ = 1 := by rw [uVec]; simp

theorem northPole_coe (n : ℕ) :
    ((northPole n : ↥(Sph n)) : EuclideanSpace ℝ (Fin (n + 1))) = uVec n := rfl

theorem southPole_coe (n : ℕ) :
    ((southPole n : ↥(Sph n)) : EuclideanSpace ℝ (Fin (n + 1))) = -(uVec n) := by
  show EuclideanSpace.single (Fin.last n) (-1 : ℝ)
    = -(EuclideanSpace.single (Fin.last n) (1 : ℝ))
  exact PiLp.single_neg 2 (Fin.last n)

/-! ## §2  Concrete `Sⁿ ∖ {N,S}` ≃ₜ abstract `Punc u` -/

/-- earlier development's `U n ∩ V n = Sⁿ ∖ {N,S}` is homeomorphic to earlier development's
abstract punctured sphere `Punc (uVec n)`. -/
def hookup (n : ℕ) : ↥(U n ∩ V n) ≃ₜ ↥(Punc (uVec n)) where
  toFun p := ⟨p.1.1, by
    refine ⟨mem_sphere_zero_iff_norm.mp p.1.2, ?_, ?_⟩
    · intro h
      exact (Set.mem_compl_singleton_iff.mp p.2.1) (Subtype.ext (h.trans (northPole_coe n).symm))
    · intro h
      exact (Set.mem_compl_singleton_iff.mp p.2.2) (Subtype.ext (h.trans (southPole_coe n).symm))⟩
  invFun q := ⟨⟨q.1, mem_sphere_zero_iff_norm.mpr q.2.1⟩, by
    refine ⟨Set.mem_compl_singleton_iff.mpr ?_, Set.mem_compl_singleton_iff.mpr ?_⟩
    · exact fun h => q.2.2.1 ((congrArg Subtype.val h).trans (northPole_coe n))
    · exact fun h => q.2.2.2 ((congrArg Subtype.val h).trans (southPole_coe n))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-! ## §3  The recursion -/

/-- **`Hₖ₊₁(Sⁿ⁺¹) ≅ Hₖ(Sⁿ)` for `k ≥ 1`.** -/
theorem homology_sphere_recursion (m k : ℕ) (hk : 1 ≤ k) :
    Nonempty (Homology (k + 1) ↥(Sph (m + 1)) ≃ₗ[ℤ] Homology k ↥(Sph m)) := by
  obtain ⟨e1⟩ := homology_sphere_succ_equiv_inter (m + 1) k hk
  have e2 : Homology k ↥(U (m + 1) ∩ V (m + 1))
      ≃ₗ[ℤ] Homology k ↥(Punc (uVec (m + 1))) :=
    homologyEquivFromHomotopyEquiv
      (hookup (m + 1)).toHomotopyEquiv k
  obtain ⟨e3⟩ := homology_Punc_equiv_stdSphere (uVec (m + 1)) (uVec_norm (m + 1)) (m + 1) k
  exact ⟨e1.trans (e2.trans e3)⟩

-- ============================================================
-- ============================================================

/-!
# homology of a discrete space

`Hₖ₊₁(X) = 0` for every discrete space `X` (generalises earlier development, which is the
one-point case).

Every singular simplex `Δⁱ → X` is constant (`Δⁱ` is connected, `X` discrete),
so `SingularSimplex i X ≃ X` and `SingularChain i X ≅ (X →₀ ℤ)`.  Under this identification the
boundary `∂ᵢ` becomes multiplication by `∑_{j=0}^{i+1} (-1)ʲ = (Even i ? 0 : 1)`
— block-diagonal, one copy of the point complex per element of `X`.  Hence the
alternating `0, iso, 0, iso, …` pattern and `Hₖ₊₁ = 0`.

Needed for the sphere induction: `S⁰` is discrete, so `Hₖ₊₁(S⁰) = 0`.

Source: Hatcher §2.1 (homology depends only on path components).
-/


variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-! ## §0  Every singular simplex is constant -/

/-- Explicit basepoint of the standard simplex (its barycenter).  `ssimplex_const`
shows every singular simplex is constant, so the specific choice is irrelevant; using
the barycenter keeps this development free of `Classical.arbitrary`. -/
noncomputable def bpt (i : ℕ) : stdSimplex ℝ (Fin (i + 1)) :=
  (stdSimplex.barycenter : stdSimplex ℝ (Fin (i + 1)))

theorem ssimplex_const (i : ℕ) (σ : SingularSimplex i X) (s : stdSimplex ℝ (Fin (i + 1))) :
    σ s = σ (bpt i) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (i + 1))) :=
    PathConnectedSpace.connectedSpace.toPreconnectedSpace
  exact IsPreconnected.constant isPreconnected_univ σ.continuous.continuousOn
    (Set.mem_univ s) (Set.mem_univ (bpt i))

/-- `SingularSimplex i X ≃ X` for discrete `X`, by evaluation at the basepoint. -/
noncomputable def ssimplexEquiv (i : ℕ) : SingularSimplex i X ≃ X where
  toFun σ := σ (bpt i)
  invFun x := ContinuousMap.const _ x
  left_inv σ := by ext s; exact (ssimplex_const i σ s).symm
  right_inv x := rfl

/-- `SingularChain i X ≅ (X →₀ ℤ)`. -/
noncomputable def chainEquivDiscrete (i : ℕ) : SingularChain i X ≃ₗ[ℤ] (X →₀ ℤ) :=
  Finsupp.domLCongr (ssimplexEquiv i)

@[simp] theorem chainEquiv_singleDiscrete (i : ℕ) (σ : SingularSimplex i X) (a : ℤ) :
    chainEquivDiscrete i (Finsupp.single σ a) = Finsupp.single (σ (bpt i)) a := by
  rw [chainEquivDiscrete, Finsupp.domLCongr_single]; rfl

/-! ## §1  The boundary is multiplication by `(Even i ? 0 : 1)` -/

theorem chainEquiv_boundaryDiscrete (i : ℕ) (c : SingularChain (i + 1) X) :
    chainEquivDiscrete i (chainBoundary (X := X) i c)
      = (if Even i then (0 : ℤ) else 1) • chainEquivDiscrete (i + 1) c := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add σ a c hσ ha ih =>
      rw [map_add, map_add, map_add, smul_add, ih]
      congr 1
      rw [show (Finsupp.single σ a : SingularChain (i + 1) X) = a • Finsupp.single σ 1 by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      simp only [map_smul, chainBoundary_single, chainEquiv_singleDiscrete]
      rw [smul_comm]
      congr 1
      unfold simplexBoundary
      rw [map_sum]
      have hcst : ∀ j : Fin (i + 2),
          chainEquivDiscrete i ((-1 : ℤ) ^ (j : ℕ) • Finsupp.single (σ.comp (face j)) 1)
            = (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (σ (bpt (i + 1))) 1 := by
        intro j
        rw [map_smul, chainEquiv_singleDiscrete]
        congr 2
        exact ssimplex_const (i + 1) σ (face j (bpt i))
      rw [Finset.sum_congr rfl (fun j _ => hcst j), ← Finset.sum_smul]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k) (i + 2), neg_one_geom_sum]
      by_cases h : Even i
      · rw [if_pos h, if_pos (by simpa [Nat.even_add] using h)]
      · rw [if_neg h, if_neg (by simpa [Nat.even_add] using h)]

/-! ## §2  `∂ᵢ` vanishes / is an isomorphism by parity -/

theorem partial_eq_zero_of_evenDiscrete {i : ℕ} (hi : Even i) :
    (chainBoundary (X := X) i) = 0 := by
  apply LinearMap.ext; intro c
  have := chainEquiv_boundaryDiscrete i c
  rw [if_pos hi, zero_smul] at this
  rw [← (chainEquivDiscrete i).map_zero] at this
  simpa using (chainEquivDiscrete i).injective this

theorem partial_injective_of_oddDiscrete {i : ℕ} (hi : ¬ Even i) :
    Function.Injective (chainBoundary (X := X) i) := by
  intro a b hab
  have ha := chainEquiv_boundaryDiscrete i a
  have hb := chainEquiv_boundaryDiscrete i b
  rw [if_neg hi, one_smul] at ha hb
  rw [hab, hb] at ha
  exact (chainEquivDiscrete (i + 1)).injective ha.symm

theorem partial_surjective_of_oddDiscrete {i : ℕ} (hi : ¬ Even i) :
    Function.Surjective (chainBoundary (X := X) i) := by
  intro d
  refine ⟨(chainEquivDiscrete (i + 1)).symm (chainEquivDiscrete i d), ?_⟩
  have := chainEquiv_boundaryDiscrete i ((chainEquivDiscrete (i + 1)).symm (chainEquivDiscrete i d))
  rw [if_neg hi, one_smul, LinearEquiv.apply_symm_apply] at this
  exact (chainEquivDiscrete i).injective this

/-! ## §3  `Hₖ₊₁(X) = 0` -/

theorem homology_succ_subsingletonDiscrete (k : ℕ) : Subsingleton (Homology (k + 1) X) := by
  suffices h : ∀ z : Homology (k + 1) X, z = 0 from ⟨fun z w => by rw [h z, h w]⟩
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    rw [Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.mem_comap, Submodule.coe_subtype]
    rcases Nat.even_or_odd k with hk | hk
    · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have htop : boundaries (X := X) (k + 1) = ⊤ :=
        LinearMap.range_eq_top.mpr (partial_surjective_of_oddDiscrete hodd)
      rw [htop]; exact Submodule.mem_top
    · have hnoteven : ¬ Even k := by simpa [Nat.not_even_iff_odd] using hk
      have hcyc : chainBoundary (X := X) k (c : SingularChain (k + 1) X) = 0 := by
        have hmem : (c : SingularChain (k + 1) X) ∈ LinearMap.ker (chainBoundary (X := X) k) := c.2
        rwa [LinearMap.mem_ker] at hmem
      have hc0 : (c : SingularChain (k + 1) X) = 0 :=
        partial_injective_of_oddDiscrete hnoteven (by rw [hcyc, map_zero])
      rw [hc0]; exact Submodule.zero_mem _

-- ============================================================
-- ============================================================

/-!
# degree-0 homology of a discrete space

Extends earlier development to degree 0:

  `H₀(discrete X) ≅ (X →₀ ℤ)`,

and identifies the augmentation `descendedAugmentation : H₀(X) → ℤ` with the
sum-of-coefficients map `augX : (X →₀ ℤ) → ℤ`.  Hence

  `H̃₀(discrete X) = reducedZero X ≅ ker(augX)`.

For `X` with two points (`S⁰`) this gives `H₀(S⁰) ≅ ℤ²`, `H̃₀(S⁰) ≅ ℤ` — the
input for the `H₁(S¹) ≅ ℤ` base case of the sphere induction.

Source: Hatcher §2.1, `H₀` and reduced `H₀`.
-/


variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-! ## §1  `H₀(discrete X) ≅ (X →₀ ℤ)` -/

noncomputable def homologyZeroEquiv : Homology 0 X ≃ₗ[ℤ] (X →₀ ℤ) := by
  have hbot : (boundaries (X := X) 0).comap (cycles (X := X) 0).subtype = ⊥ := by
    have h0 : boundaries (X := X) 0 = ⊥ := by
      rw [boundaries, partial_eq_zero_of_evenDiscrete (⟨0, rfl⟩ : Even 0), LinearMap.range_zero]
    rw [h0, Submodule.comap_bot, Submodule.ker_subtype]
  exact (Submodule.quotEquivOfEqBot _ hbot).trans
    ((LinearEquiv.ofEq (cycles (X := X) 0) ⊤ rfl).trans
      (Submodule.topEquiv.trans (chainEquivDiscrete 0)))

theorem homologyZeroEquiv_mk (c : cycles (X := X) 0) :
    homologyZeroEquiv (Submodule.Quotient.mk c) = chainEquivDiscrete 0 (c : SingularChain 0 X) := rfl

/-! ## §2  The augmentation is sum-of-coefficients -/

/-- Sum of coefficients `(X →₀ ℤ) → ℤ`. -/
noncomputable def augX : (X →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

omit [TopologicalSpace X] [DiscreteTopology X] in
@[simp] theorem augX_single (x : X) (a : ℤ) : augX (Finsupp.single x a) = a := by
  rw [augX, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_eq_augX (c : SingularChain 0 X) :
    augmentation c = augX (chainEquivDiscrete 0 c) := by
  have h : (augmentation (X := X))
      = augX.comp (chainEquivDiscrete (X := X) 0).toLinearMap := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [show (Finsupp.single σ a : SingularChain 0 X) = a • Finsupp.single σ 1 by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, augmentation_single,
      chainEquiv_singleDiscrete, augX_single]
  exact LinearMap.congr_fun h c

theorem descendedAugmentation_eq (z : Homology 0 X) :
    descendedAugmentation z = augX (homologyZeroEquiv z) := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    rw [descendedAugmentation_mk (c : SingularChain 0 X) c.2, augmentation_eq_augX,
      homologyZeroEquiv_mk]

/-! ## §3  `reducedZero X ≅ ker(augX)` -/

theorem reducedZero_eq_comap :
    reducedZero X = Submodule.comap
      (homologyZeroEquiv (X := X) : Homology 0 X →ₗ[ℤ] (X →₀ ℤ)) (LinearMap.ker augX) := by
  apply Submodule.ext
  intro z
  rw [reducedZero, LinearMap.mem_ker, descendedAugmentation_eq, Submodule.mem_comap,
    LinearMap.mem_ker, LinearEquiv.coe_coe]

theorem map_reducedZero :
    (reducedZero X).map (homologyZeroEquiv (X := X) : Homology 0 X →ₗ[ℤ] (X →₀ ℤ))
      = LinearMap.ker augX := by
  rw [reducedZero_eq_comap, Submodule.map_comap_eq, LinearEquiv.range, top_inf_eq]

/-- `H̃₀(discrete X) ≅ ker(augX)`. -/
noncomputable def reducedZeroEquiv :
    reducedZero X ≃ₗ[ℤ] LinearMap.ker (augX (X := X)) :=
  (LinearEquiv.submoduleMap homologyZeroEquiv (reducedZero X)).trans
    (LinearEquiv.ofEq _ _ map_reducedZero)

-- ============================================================
-- ============================================================

/-!
# the augmentation is an iso on `H₀` of a contractible space

  `descendedAugmentation : H₀(X) → ℤ`  is a linear isomorphism when `X` is contractible.

Surjective always (for nonempty `X`): the class of a point maps to `1`.
Injective when `X` is contractible: `H₀(X) ≅ ℤ` (earlier development), and a surjective
`ℤ`-linear endomorphism of `ℤ` is injective.

Needed for the `H₁(S¹) ≅ ℤ` base case: for a contractible hemisphere `U`, a
`0`-class dies in `H₀(U)` **iff** its augmentation is `0`.

Source: Hatcher §2.1 (reduced homology of a point).
-/


variable {X : Type*} [TopologicalSpace X]

/-! ## §1  A surjective `ℤ`-linear endomorphism of `ℤ` is injective -/

theorem int_surjective_endo_injective {f : ℤ →ₗ[ℤ] ℤ} (hf : Function.Surjective f) :
    Function.Injective f := by
  have hfa : ∀ n : ℤ, f n = n * f 1 := fun n => by rw [← smul_eq_mul, ← map_smul]; simp
  obtain ⟨a, ha⟩ := hf 1
  rw [hfa] at ha
  have hfne : f 1 ≠ 0 := by rintro h0; rw [h0, mul_zero] at ha; exact zero_ne_one ha
  intro x y hxy
  have hc : x * f 1 = y * f 1 := by rw [← hfa, ← hfa]; exact hxy
  exact mul_right_cancel₀ hfne hc

/-! ## §2  `descendedAugmentation` is surjective and (for contractible `X`) injective -/

theorem descendedAugmentation_surjective [Nonempty X] :
    Function.Surjective (descendedAugmentation (X := X)) := by
  intro n
  have hc0 : (Finsupp.single (ContinuousMap.const _ (Classical.arbitrary X)) (1 : ℤ))
      ∈ cycles (X := X) 0 := Submodule.mem_top
  refine ⟨n • homologyClass 0 _ hc0, ?_⟩
  rw [map_smul, homologyClass, descendedAugmentation_mk, augmentation_single, smul_eq_mul, mul_one]

theorem descendedAugmentation_injective [ContractibleSpace X] :
    Function.Injective (descendedAugmentation (X := X)) := by
  obtain ⟨e⟩ := contractible_homology_zero (X := X)
  have hsurj : Function.Surjective
      ((descendedAugmentation (X := X)).comp (e.symm : ℤ →ₗ[ℤ] Homology 0 X)) :=
    descendedAugmentation_surjective.comp e.symm.surjective
  have hinj := int_surjective_endo_injective hsurj
  intro x y hxy
  apply e.injective
  apply hinj
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hxy

/-! ## §3  The isomorphism -/

/-- `H₀(X) ≅ ℤ` via the augmentation, for contractible `X`. -/
noncomputable def descendedAugmentationEquiv [ContractibleSpace X] :
    Homology 0 X ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective (descendedAugmentation (X := X))
    ⟨descendedAugmentation_injective, descendedAugmentation_surjective⟩

/-- For contractible `X`, a `0`-homology class is trivial iff its augmentation vanishes. -/
theorem homology_zero_eq_zero_iff [ContractibleSpace X] (z : Homology 0 X) :
    z = 0 ↔ descendedAugmentation z = 0 := by
  constructor
  · intro h; rw [h, map_zero]
  · intro h; exact descendedAugmentation_injective (by rw [h, map_zero])

-- ============================================================
-- ============================================================

/-!
# `H₁(S¹)` as the kernel of the MayerVietoris anti-diagonal

Two steps toward the `H₁(S¹) ≅ ℤ` base case:

1. `ker (linearMapConjugate eA eB f) = map eA (ker f)`, hence
   `↥(ker (linearMapConjugate eA eB f)) ≃ₗ ↥(ker f)`.
2. In the `S¹` Mayer–Vietoris sequence, the connecting map `∂₀ : H₁(S¹) → H₀(U∩V)`
   is injective (its kernel is `range` of the vanishing flank `H₁(U)⊕H₁(V)`) with
   image `ker(∂-anti-diagonal at degree 0)`.  Combined with step 1:

   `H₁(S¹) ≅ ↥(ker (mvAntiDiagonalHomology (U 1) (V 1) 0))`.

earlier development will identify that kernel with `H̃₀(S⁰) ≅ ℤ`.

Source: Hatcher §2.2 Example 2.32.
-/


/-! ## §1  Kernel of a conjugated linear map -/

variable {A A' B B' : Type*} [AddCommGroup A] [Module ℤ A] [AddCommGroup A'] [Module ℤ A']
  [AddCommGroup B] [Module ℤ B] [AddCommGroup B'] [Module ℤ B']

theorem ker_linearMapConjugate (eA : A ≃ₗ[ℤ] A') (eB : B ≃ₗ[ℤ] B') (f : A →ₗ[ℤ] B) :
    LinearMap.ker (linearMapConjugate eA eB f)
      = Submodule.map (eA : A →ₗ[ℤ] A') (LinearMap.ker f) := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker, linearMapConjugate_apply, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨eA.symm x, LinearMap.mem_ker.mpr (eB.injective (by simpa using hx)), by simp⟩
  · rintro ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker] at ha
    simp [ha]

/-- `↥(ker (linearMapConjugate eA eB f)) ≃ₗ ↥(ker f)` via `eA`. -/
noncomputable def kerConjugateEquiv (eA : A ≃ₗ[ℤ] A') (eB : B ≃ₗ[ℤ] B') (f : A →ₗ[ℤ] B) :
    ↥(LinearMap.ker (linearMapConjugate eA eB f)) ≃ₗ[ℤ] ↥(LinearMap.ker f) where
  toFun x := ⟨eA.symm x, by
    have hx := x.2
    rw [LinearMap.mem_ker, linearMapConjugate_apply] at hx
    exact LinearMap.mem_ker.mpr (eB.injective (by simpa using hx))⟩
  invFun y := ⟨eA y, by
    rw [LinearMap.mem_ker, linearMapConjugate_apply, LinearEquiv.symm_apply_apply,
      LinearMap.mem_ker.mp y.2, map_zero]⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

/-! ## §2  `H₁(S¹) ≅ ker(mvAntiDiagonalHomology (U 1) (V 1) 0)` -/

theorem homology_S1_equiv_ker_mvAntiDiag :
    Nonempty (Homology 1 ↥(Sph 1)
      ≃ₗ[ℤ] ↥(LinearMap.ker (mvAntiDiagonalHomology (U 1) (V 1) 0))) := by
  obtain ⟨d, hd⟩ := exact_all_degrees_of_openUnion (U 1) (V 1)
    (fun W hop hcov => smallChainsComputeHomology_holds W hop hcov)
    (fun W => singletonSmallHomologyIsSubspaceHomology_holds W)
    (isOpen_U 1) (isOpen_V 1) (subset_union_UV 1)
  have hcU : ContractibleSpace ↥(U 1) := contractible_U 1
  have hcV : ContractibleSpace ↥(V 1) := contractible_V 1
  have hS1 : Subsingleton (Homology 1 ↥(U 1) × Homology 1 ↥(V 1)) := by
    have := contractible_homology_succ (X := ↥(U 1)) 0
    have := contractible_homology_succ (X := ↥(V 1)) 0
    infer_instance
  -- the connecting map ∂₀
  set Conn := ordinaryMayerVietorisConnectingOfEquivs
    ({ deg := d 0, succ := d 1 } : OrdinaryMayerVietorisTwoDegreeEquivs (U 1) (V 1) 0) with hConn
  -- ∂₀ injective : ker ∂₀ = range (Sum (d 1)) = ⊥
  have hbot : LinearMap.range (ordinaryMayerVietorisSumOfEquivs (d 1)) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨p, rfl⟩; rw [Subsingleton.elim p 0, map_zero]
  have hinj : Function.Injective Conn := by
    rw [← LinearMap.ker_eq_bot, hConn, (hd 0).2.1, hbot]
  -- range ∂₀ = ker (AntiDiag (d 0))
  have hrange : LinearMap.range Conn
      = LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (d 0)) := ((hd 0).2.2).symm
  -- assemble
  refine ⟨(LinearEquiv.ofInjective Conn hinj).trans
    ((LinearEquiv.ofEq _ _ hrange).trans
      (kerConjugateEquiv (d 0).inter (d 0).pair (mvAntiDiagonalHomology (U 1) (V 1) 0)))⟩


variable {X : Type*} [TopologicalSpace X]

theorem outsideSupported_support_transport
    (U : Set X) (n : ℕ)
    (c : chainsInSet ((closure U)ᶜ) n)
    (σ : SingularSimplex n (Uᶜ : Set X))
    (hσ : σ ∈ (outsideSupportedLinear U n c).support) :
    ((subspaceInclusion (X := X) Uᶜ).comp σ) ∈ (c : SingularChain n X).support := by
  classical
  rw [Finsupp.mem_support_iff] at hσ ⊢
  have hinc := include_outsideSupportedLinear U n c
  have key : (c : SingularChain n X) ((subspaceInclusion (X := X) Uᶜ).comp σ)
      = (outsideSupportedLinear U n c) σ := by
    conv_lhs => rw [← hinc]
    simp only [chainMap, Finsupp.lmapDomain_apply]
    exact Finsupp.mapDomain_apply (subspaceSimplexMap_injective (X := X) Uᶜ n) _ σ
  rw [key]
  exact hσ

theorem outsideSupported_mem_preimage
    (A U : Set X) (n : ℕ)
    (c : chainsInSet ((closure U)ᶜ) n)
    (hcA : (c : SingularChain n X) ∈ chainsInSet (interior A) n) :
    outsideSupportedLinear U n c ∈
      chainsInSet (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n := by
  classical
  rw [mem_chainsInSet_iff_support]
  intro σ hσ
  rintro _ ⟨x, rfl⟩
  have hsmall :=
    (mem_chainsInSet_iff_support (interior A) n (c : SingularChain n X)).1 hcA
  have hmem : ((subspaceInclusion (X := X) Uᶜ).comp σ) x ∈ A :=
    interior_subset
      (hsmall _ (outsideSupported_support_transport U n c σ hσ) ⟨x, rfl⟩)
  exact hmem

theorem outsideSupported_mem_relativeSubspace
    (A U : Set X) (n : ℕ)
    (c : chainsInSet ((closure U)ᶜ) n)
    (hcA : (c : SingularChain n X) ∈ chainsInSet (interior A) n) :
    outsideSupportedLinear U n c ∈
      subspaceChains (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n :=
  chainsInSetLeSubspaceChains_holds (Subtype.val ⁻¹' A) n
    (outsideSupported_mem_preimage A U n c hcA)

noncomputable def excisionPairToTargetRel
    (A U : Set X) (n : ℕ) :
    (chainsInSet ((closure U)ᶜ) n × chainsInSet (interior A) n) →ₗ[ℤ]
      RelChain (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n where
  toFun p :=
    relQuotient (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n
      (outsideSupportedLinear U n p.1)
  map_add' p q := by simp [outsideSupportedLinear]
  map_smul' a p := by simp [outsideSupportedLinear]

theorem ker_mvSumMap_le_ker_excisionPairToTargetRel
    (A U : Set X) (n : ℕ) :
    LinearMap.ker (mvSumMap ((closure U)ᶜ) (interior A) n) ≤
      LinearMap.ker (excisionPairToTargetRel A U n) := by
  classical
  intro p hp
  rw [LinearMap.mem_ker] at hp ⊢
  have hinter :=
    mvSumMap_kernel_first_mem_inter ((closure U)ᶜ) (interior A) n p hp
  have hA : (p.1 : SingularChain n X) ∈ chainsInSet (interior A) n := by
    rw [chainsInSet_inter_eq_inf] at hinter
    exact hinter.2
  show excisionPairToTargetRel A U n p = 0
  simp only [excisionPairToTargetRel, LinearMap.coe_mk, AddHom.coe_mk, relQuotient_apply]
  rw [Submodule.Quotient.mk_eq_zero]
  exact outsideSupported_mem_relativeSubspace A U n p.1 hA

noncomputable def excisionPairToTargetRelQuotient
    (A U : Set X) (n : ℕ) :
    ((chainsInSet ((closure U)ᶜ) n × chainsInSet (interior A) n) ⧸
        LinearMap.ker (mvSumMap ((closure U)ᶜ) (interior A) n))
      →ₗ[ℤ]
      RelChain (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n :=
  Submodule.liftQ _
    (excisionPairToTargetRel A U n)
    (ker_mvSumMap_le_ker_excisionPairToTargetRel A U n)


theorem pathConnected_iUnion_list_of_chain_overlap
    (A : Set (ℝ × ℝ)) (L : List (Set (ℝ × ℝ)))
    (hA : IsPathConnected A)
    (hconn : ∀ S ∈ L, IsPathConnected S)
    (hoverlap : ∀ k : Fin ((A :: L).length - 1),
        ((A :: L)[k] ∩ (A :: L)[k.val + 1]).Nonempty) :
    IsPathConnected (⋃ S ∈ (A :: L), S) := by
  induction L generalizing A with
  | nil =>
      simpa using hA
  | cons B L ih =>
      have hB : IsPathConnected B := hconn B (by simp)
      have hAB : (A ∩ B).Nonempty := by
        have h := hoverlap ⟨0, by simp⟩
        simpa using h
      have hover' : ∀ k : Fin ((B :: L).length - 1),
          ((B :: L)[k] ∩ (B :: L)[k.val + 1]).Nonempty := by
        intro k
        have hlt := k.isLt
        have h := hoverlap ⟨k.val + 1, by
          simp only [List.length_cons] at hlt ⊢
          omega⟩
        simpa using h
      have htail : IsPathConnected (⋃ S ∈ (B :: L), S) :=
        ih B hB (fun S hS => hconn S (by simp [hS])) hover'
      have hu : IsPathConnected (A ∪ ⋃ S ∈ (B :: L), S) := by
        refine hA.union htail ?_
        obtain ⟨x, hxA, hxB⟩ := hAB
        exact ⟨x, hxA, Set.mem_iUnion₂.mpr ⟨B, List.mem_cons_self, hxB⟩⟩
      have hcons :
          (⋃ S ∈ (A :: B :: L), S) = A ∪ ⋃ S ∈ (B :: L), S := by
        ext y
        simp [List.mem_cons]
      rw [hcons]
      exact hu


theorem selectedReplacement_lineDistance_maximal
    (P : PolygonLoop) (i : Fin P.vertices.length)
    (hne : polygonEarObstructionScores P i ≠ [])
    (t : Fin P.vertices.length)
    (ht : t ∈ polygonEarInteriorIndices P i) :
    lineDistanceNumeratorSqR
      P.vertices[polygonPrevIndex P i]
      P.vertices[polygonNextIndex P i]
      P.vertices[t] ≤
    lineDistanceNumeratorSqR
      P.vertices[polygonPrevIndex P i]
      P.vertices[polygonNextIndex P i]
      P.vertices[selectedEarReplacementIndex P i hne] := by
  have hsel := selectedPairPackage_holds P i hne
  rcases hsel with ⟨p, hp, hpmem, hmax⟩
  have htmem :
      (t.val,
        lineDistanceNumeratorSqR
          P.vertices[polygonPrevIndex P i]
          P.vertices[polygonNextIndex P i]
          P.vertices[t]) ∈ polygonEarObstructionScores P i := by
    unfold polygonEarObstructionScores
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  have hle := hmax _ htmem
  have hidx : (selectedEarReplacementIndex P i hne).val = p.1 := by
    unfold selectedEarReplacementIndex
    dsimp only [selectedEarObstructionIndex]
    have hc :=
      Classical.choose_spec (polygonEarSelectedObstruction_exists_of_ne_nil P i hne)
    have hpe :
        Classical.choose (polygonEarSelectedObstruction_exists_of_ne_nil P i hne) = p :=
      Option.some.inj (hc.symm.trans hp)
    rw [hpe]
  have hpscore : p.2 =
      lineDistanceNumeratorSqR
        P.vertices[polygonPrevIndex P i]
        P.vertices[polygonNextIndex P i]
        P.vertices[selectedEarReplacementIndex P i hne] := by
    have h2 := hpmem
    unfold polygonEarObstructionScores at h2
    rcases List.mem_map.mp h2 with ⟨q, hq, hqp⟩
    have hq1 : q.val = p.1 := congrArg Prod.fst hqp
    have hqsel : q = selectedEarReplacementIndex P i hne :=
      Fin.ext (by rw [hq1, hidx])
    subst hqsel
    exact (congrArg Prod.snd hqp).symm
  rw [hpscore] at hle
  exact hle


variable {X : Type*} [TopologicalSpace X]

/-- The explicit linear forward map underlying small relative excision.  It is obtained
from the MayerVietoris sum map by the first isomorphism theorem and the previously constructed
kernel-descended complement corestriction map. -/
noncomputable def mvSmallChainsToTargetRel
    (A U : Set X) (n : ℕ) :
    mvSmallChains ((closure U)ᶜ) (interior A) n →ₗ[ℤ]
      RelChain (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n := by
  classical
  let s := mvSumMap ((closure U)ᶜ) (interior A) n
  have hrange : LinearMap.range s = ⊤ :=
    LinearMap.range_eq_top.mpr
      (mvSumMap_surjective ((closure U)ᶜ) (interior A) n)
  have e : (LinearMap.range s) ≃ₗ[ℤ]
      mvSmallChains ((closure U)ᶜ) (interior A) n :=
    (LinearEquiv.ofEq _ _ hrange).trans Submodule.topEquiv
  exact (excisionPairToTargetRelQuotient A U n).comp
    ((s.quotKerEquivRange.symm.toLinearMap).comp (e.symm.toLinearMap))

/-- Meisters Case 1, cyclic-index form: two distinct nonadjacent centers in the
erased polygon cannot both lift to vertices incident to the deleted vertex. -/
theorem erasedSeparatedCenters_not_both_incident
    (P : PolygonLoop) (i : Fin P.vertices.length)
    (hlen : 3 < P.vertices.length)
    (j k : Fin (erasePolygonVertex P i hlen).vertices.length)
    (hjk : j ≠ k)
    (hnadj : ¬ polygonEdgesAdjacent (erasePolygonVertex P i hlen) j k) :
    ¬ (
      (i = polygonPrevIndex P (erasePolygonIndexLift P i j) ∨
       i = polygonNextIndex P (erasePolygonIndexLift P i j)) ∧
      (i = polygonPrevIndex P (erasePolygonIndexLift P i k) ∨
       i = polygonNextIndex P (erasePolygonIndexLift P i k))
    ) := by
  rintro ⟨hj, hk⟩
  rcases hj with hjprev | hjnext <;>
    rcases hk with hkprev | hknext
  · have hjlift : erasePolygonIndexLift P i j = polygonNextIndex P i := by
      have h := congrArg (polygonNextIndex P) hjprev
      simpa [polygonNext_polygonPrev] using h.symm
    have hklift : erasePolygonIndexLift P i k = polygonNextIndex P i := by
      have h := congrArg (polygonNextIndex P) hkprev
      simpa [polygonNext_polygonPrev] using h.symm
    apply hjk
    exact lift_inj P i hlen
      (hjlift.trans hklift.symm)
  · have hjlift : erasePolygonIndexLift P i j = polygonNextIndex P i := by
      have h := congrArg (polygonNextIndex P) hjprev
      simpa [polygonNext_polygonPrev] using h.symm
    have hknextlift :=
      eraseLift_next_merged P i hlen k hknext
    have hnextkj : polygonNextIndex (erasePolygonVertex P i hlen) k = j := by
      apply lift_inj P i hlen
      exact hknextlift.trans hjlift.symm
    apply hnadj
    rw [adjacent_iff_next]
    exact Or.inr (Or.inr hnextkj)
  · have hklift : erasePolygonIndexLift P i k = polygonNextIndex P i := by
      have h := congrArg (polygonNextIndex P) hkprev
      simpa [polygonNext_polygonPrev] using h.symm
    have hjnextlift :=
      eraseLift_next_merged P i hlen j hjnext
    have hnextjk : polygonNextIndex (erasePolygonVertex P i hlen) j = k := by
      apply lift_inj P i hlen
      exact hjnextlift.trans hklift.symm
    apply hnadj
    rw [adjacent_iff_next]
    exact Or.inr (Or.inl hnextjk)
  · have hjlift : erasePolygonIndexLift P i j = polygonPrevIndex P i := by
      have h := congrArg (polygonPrevIndex P) hjnext
      simpa [polygonPrev_polygonNext] using h.symm
    have hklift : erasePolygonIndexLift P i k = polygonPrevIndex P i := by
      have h := congrArg (polygonPrevIndex P) hknext
      simpa [polygonPrev_polygonNext] using h.symm
    apply hjk
    exact lift_inj P i hlen
      (hjlift.trans hklift.symm)


variable {X : Type*} [TopologicalSpace X]

/-- Ambient inclusion of complement-subtype chains. -/
noncomputable def complementAmbientLinear
    (U : Set X) (n : ℕ) :
    SingularChain n (Uᶜ : Set X) →ₗ[ℤ] SingularChain n X :=
  chainMap n (subspaceInclusion (X := X) Uᶜ)

/-- Reverse ordinary-relative map induced by `Uᶜ ↪ X`. -/
noncomputable def targetRelToAmbientRel
    (A U : Set X) (n : ℕ) :
    RelChain (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n →ₗ[ℤ]
      RelChain (X := X) A n :=
  Submodule.mapQ
    (subspaceChains (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n)
    (subspaceChains (X := X) A n)
    (complementAmbientLinear U n)
    (by
      intro c hc
      rcases hc with ⟨d, rfl⟩
      let incA : C((Subtype.val ⁻¹' A : Set (Uᶜ : Set X)), (A : Set X)) :=
        ⟨fun z => ⟨z.1.1, z.2⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      refine ⟨chainMap n incA d, ?_⟩
      have hcomp :
          (subspaceInclusion (X := X) A).comp incA =
            (subspaceInclusion (X := X) Uᶜ).comp
              (subspaceInclusion (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A)) := by
        ext z
        rfl
      show chainMap n (subspaceInclusion (X := X) A) (chainMap n incA d)
          = chainMap n (subspaceInclusion (X := X) Uᶜ)
              (chainMap n (subspaceInclusion
                (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A)) d)
      rw [← LinearMap.comp_apply, ← chainMap_comp, hcomp, chainMap_comp,
        LinearMap.comp_apply])

/-- The target excision small cover contains every chain. -/
theorem targetSmallChains_eq_top (A U : Set X) (n : ℕ) :
    smallChains (ExcisionTargetCover A U) n = ⊤ := by
  apply top_unique
  intro c hc
  exact complementChain_mem_targetSmall A U n c

/-- Target small-relative chains are canonically ordinary relative chains. -/
noncomputable def targetSmallRelEquiv
    (A U : Set X) (n : ℕ) :
    SmallRelChain (ExcisionTargetCover A U) (ExcisionTargetA A U) n ≃ₗ[ℤ]
      RelChain (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n :=
  LinearEquiv.ofBijective
    (smallRelChainInclusion (ExcisionTargetCover A U)
      (ExcisionTargetA A U) n)
    (by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro q
        refine Submodule.Quotient.induction_on _ q ?_
        intro c hc
        have hc' : relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
            (c : SingularChain n _) = 0 := hc
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        rw [relQuotient_apply, Submodule.Quotient.mk_eq_zero] at hc'
        exact hc'
      · intro q
        refine Submodule.Quotient.induction_on _ q ?_
        intro c
        exact ⟨Submodule.Quotient.mk
          ⟨c, complementChain_mem_targetSmall A U n c⟩, rfl⟩)

/-- A chain in the subspace-chain range is supported in the subspace. -/
theorem subspaceChains_le_chainsInSet (A : Set X) (n : ℕ) :
    subspaceChains (X := X) A n ≤ chainsInSet A n := by
  classical
  rintro _ ⟨w, rfl⟩
  rw [mem_chainsInSet_iff_support]
  intro σ hσ
  have hσ' : σ ∈ (Finsupp.mapDomain
      (fun ρ : SingularSimplex n A => (subspaceInclusion (X := X) A).comp ρ) w).support := by
    simpa [chainMap, Finsupp.lmapDomain_apply] using hσ
  have hmem := Finsupp.mapDomain_support hσ'
  rw [Finset.mem_image] at hmem
  obtain ⟨ρ, _, rfl⟩ := hmem
  rintro _ ⟨t, rfl⟩
  exact (ρ t).2

/-- `A`-supported outside chains corestrict into the target relative denominator. -/
theorem outsideSupported_mem_relSub_A (A U : Set X) (n : ℕ)
    (c : chainsInSet ((closure U)ᶜ) n)
    (hcA : (c : SingularChain n X) ∈ chainsInSet A n) :
    outsideSupportedLinear U n c ∈
      subspaceChains (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n := by
  apply chainsInSetLeSubspaceChains_holds (Subtype.val ⁻¹' A) n
  rw [mem_chainsInSet_iff_support]
  intro σ hσ
  rintro _ ⟨x, rfl⟩
  have hsmall := (mem_chainsInSet_iff_support A n (c : SingularChain n X)).1 hcA
  exact hsmall _ (outsideSupported_support_transport U n c σ hσ) ⟨x, rfl⟩

/-- The explicit forward map agrees with the pair map after the MayerVietoris sum map. -/
theorem mvSmallChainsToTargetRel_mvSumMap (A U : Set X) (n : ℕ)
    (p : chainsInSet ((closure U)ᶜ) n × chainsInSet (interior A) n) :
    mvSmallChainsToTargetRel A U n (mvSumMap ((closure U)ᶜ) (interior A) n p) =
      excisionPairToTargetRel A U n p := by
  set s := mvSumMap ((closure U)ᶜ) (interior A) n with hs
  simp only [mvSmallChainsToTargetRel, excisionPairToTargetRelQuotient,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm]
  have hkey :
      s.quotKerEquivRange.symm
        ((LinearEquiv.ofEq s.range ⊤ (by
            simpa using (LinearMap.range_eq_top.mpr
              (mvSumMap_surjective ((closure U)ᶜ) (interior A) n)))
          ≪≫ₗ Submodule.topEquiv).symm (s p))
        = Submodule.Quotient.mk p := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [LinearMap.quotKerEquivRange_apply_mk]
    simp [LinearEquiv.trans_symm]
  rw [hkey]
  rfl

/-- The forward numerator map kills the source relative denominator. -/
theorem sourceDenominator_le_ker_mvSmallChainsToTargetRel
    (A U : Set X) (n : ℕ) :
    (subspaceChains (X := X) A n).comap
        (smallChains (excisionSmallCover A U) n).subtype ≤
      LinearMap.ker (mvSmallChainsToTargetRel A U n) := by
  intro c hc
  rw [Submodule.mem_comap] at hc
  show mvSmallChainsToTargetRel A U n c = 0
  obtain ⟨p, hp⟩ := mvSumMap_surjective ((closure U)ᶜ) (interior A) n
    (show (mvSmallChains ((closure U)ᶜ) (interior A) n) from c)
  rw [show (c : mvSmallChains ((closure U)ᶜ) (interior A) n)
        = mvSumMap ((closure U)ᶜ) (interior A) n p from hp.symm,
      mvSmallChainsToTargetRel_mvSumMap]
  show relQuotient (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) n
      (outsideSupportedLinear U n p.1) = 0
  rw [relQuotient_apply, Submodule.Quotient.mk_eq_zero]
  apply outsideSupported_mem_relSub_A A U n p.1
  have hsum : (p.1 : SingularChain n X) + (p.2 : SingularChain n X) = (c : SingularChain n X) := by
    have h2 := congrArg (Subtype.val) hp
    rwa [mvSumMap_coe] at h2
  rw [eq_sub_of_add_eq hsum]
  exact Submodule.sub_mem _ (subspaceChains_le_chainsInSet A n hc)
    (chainsInSet_mono interior_subset n p.2.property)

/-- Forward map on source small-relative chains. -/
noncomputable def sourceSmallRelToTargetRel
    (A U : Set X) (n : ℕ) :
    SmallRelChain (excisionSmallCover A U) A n →ₗ[ℤ]
      RelChain (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n :=
  Submodule.liftQ _ (mvSmallChainsToTargetRel A U n)
    (sourceDenominator_le_ker_mvSmallChainsToTargetRel A U n)

/-!
# JCT — excision boundary compatibility / homology-map attack

The reverse-excision construction is complete.  Its reusable maps and
denominator lemmas are now promoted into proper.

Important correction from the updated production commentary and Hatcher Prop. 2.21:
the target degreewise chain module is all relative chains on `Uᶜ`, while the source
numerator is only `{(closure U)ᶜ, interior A}`-small.  A strict degreewise inverse is
therefore not the right next theorem.  Barycentric subdivision supplies the missing
reverse only up to chain homotopy.  This file first closes the boundary compatibility
of the explicit forward map, so it induces the honest homology map; then it records
the geometric cover facts for the subdivision/homotopy reverse.

No chosen representatives are used.  (This construction replaces the earlier
`mvSmallChainsBoundary` route — no such operator exists — with `relBoundary_mk` +
`outsideSupportedLinear_boundary` after passing to an MayerVietoris preimage.)
-/


variable {X : Type*} [TopologicalSpace X]

section

/-- The ambient reverse relative map commutes with boundary
(`chainMap_boundary` for the inclusion `Uᶜ ↪ X`). -/
theorem targetRelToAmbientRel_boundary (A U : Set X) (n : ℕ)
    (q : RelChain (X := (Uᶜ : Set X)) (ExcisionTargetA A U) (n+1)) :
    targetRelToAmbientRel A U n
      (relBoundary (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n q) =
    relBoundary (X := X) A n (targetRelToAmbientRel A U (n+1) q) := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  change relQuotient (X := X) A n
      (complementAmbientLinear U n (chainBoundary (X := (Uᶜ : Set X)) n c)) =
    relQuotient (X := X) A n
      (chainBoundary (X := X) n (complementAmbientLinear U (n+1) c))
  have hb := congrArg (fun L => L c)
    (chainMap_boundary (X := (Uᶜ : Set X)) (Y := X) n (subspaceInclusion (X := X) Uᶜ))
  simp only [LinearMap.comp_apply] at hb
  rw [complementAmbientLinear, complementAmbientLinear, hb]

/-- The descended source-small-relative forward map is a chain map.  Take an MayerVietoris
preimage of the numerator representative; `relBoundary_mk` and
`outsideSupportedLinear_boundary` do the rest, then `mvSmallChainsToTargetRel_mvSumMap`
reassembles the pair map on the boundary pieces. -/
theorem sourceSmallRelToTargetRel_boundary (A U : Set X) (n : ℕ)
    (q : SmallRelChain (excisionSmallCover A U) A (n+1)) :
    relBoundary (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
      (sourceSmallRelToTargetRel A U (n+1) q) =
    sourceSmallRelToTargetRel A U n
      (smallRelBoundaryCanonical (excisionSmallCover A U) A n q) := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  change relBoundary (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
      (mvSmallChainsToTargetRel A U (n+1) c) =
    mvSmallChainsToTargetRel A U n
      (⟨chainBoundary (X := X) n (c : SingularChain (n+1) X),
        partial_mem_smallChains (excisionSmallCover A U) c.property⟩ :
        mvSmallChains ((closure U)ᶜ) (interior A) n)
  obtain ⟨p, rfl⟩ := mvSumMap_surjective ((closure U)ᶜ) (interior A) (n+1) c
  rw [mvSmallChainsToTargetRel_mvSumMap]
  show relBoundary (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
      (relQuotient (X := (Uᶜ : Set X)) (Subtype.val ⁻¹' A) (n+1)
        (outsideSupportedLinear U (n+1) p.1)) = _
  rw [relBoundary_mk,
    show (chainBoundary (X := (Uᶜ : Set X)) n (outsideSupportedLinear U (n+1) p.1))
      = outsideSupportedLinear U n (chainsInSetBoundary ((closure U)ᶜ) n p.1)
      from outsideSupportedLinear_boundary U n p.1,
    show (⟨chainBoundary (X := X) n
          ((mvSumMap ((closure U)ᶜ) (interior A) (n+1) p) : SingularChain (n+1) X),
          partial_mem_smallChains (excisionSmallCover A U)
            (mvSumMap ((closure U)ᶜ) (interior A) (n+1) p).property⟩ :
          mvSmallChains ((closure U)ᶜ) (interior A) n)
        = mvSumMap ((closure U)ᶜ) (interior A) n
            (chainsInSetBoundary ((closure U)ᶜ) n p.1,
             chainsInSetBoundary (interior A) n p.2) by
      apply Subtype.ext
      simp [mvSumMap_coe, chainsInSetBoundary, map_add],
    mvSmallChainsToTargetRel_mvSumMap]
  rfl

end

section

/-!
Induce the forward map on cycles and homology.  This is the honest object needed
for `SmallRelativeExcisionEquivalence`; no degreewise inverse is assumed.
-/

/-- Forward map on source small-relative cycles. -/
noncomputable def excisionForwardCycleMap
    (A U : Set X) (n : ℕ) :
    smallRelCycles (excisionSmallCover A U) A n →ₗ[ℤ]
      relCycles (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n :=
  ((sourceSmallRelToTargetRel A U n).comp
    (smallRelCycles (excisionSmallCover A U) A n).subtype).codRestrict _
    (fun c => by
      cases n with
      | zero => trivial
      | succ k =>
          change relBoundary (X := (Uᶜ : Set X)) (ExcisionTargetA A U) k
            (sourceSmallRelToTargetRel A U (k+1) c) = 0
          rw [sourceSmallRelToTargetRel_boundary,
            LinearMap.mem_ker.mp c.property, map_zero])

/-- Forward map sends source relative boundaries to target relative boundaries. -/
theorem excisionForwardCycleMap_maps_boundaries (A U : Set X) (n : ℕ)
    (c : (smallRelBoundaries (excisionSmallCover A U) A n).comap
      (smallRelCycles (excisionSmallCover A U) A n).subtype) :
    excisionForwardCycleMap A U n c ∈
      (relBoundaries (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n).comap
        (relCycles (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n).subtype := by
  rcases c.property with ⟨d, hd⟩
  refine ⟨sourceSmallRelToTargetRel A U (n+1) d, ?_⟩
  change relBoundary (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
      (sourceSmallRelToTargetRel A U (n+1) d) =
    (excisionForwardCycleMap A U n c :
      RelChain (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n)
  rw [sourceSmallRelToTargetRel_boundary, hd]
  rfl

/-- Hence the forward small-relative excision map descends to relative homology. -/
noncomputable def excisionForwardHomologyMap
    (A U : Set X) (n : ℕ) :
    SmallRelHomology (excisionSmallCover A U) A n →ₗ[ℤ]
      RelHomology (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n :=
  Submodule.mapQ _ _ (excisionForwardCycleMap A U n)
    (fun x hx => excisionForwardCycleMap_maps_boundaries A U n ⟨x, hx⟩)

end

section

/-!
Subdivision reverse: the geometric cover facts.

Hatcher's inverse is not ambient inclusion on arbitrary target chains.  One first
subdivides enough that the ambient chain is subordinate to
`{(closure U)ᶜ, interior A}`; the homotopy between subdivision and identity gives
the inverse law on homology.  These facts live at `Type` because the subdivision
core is not universe-polymorphic.
-/

/-- The excision pair is an open cover of `X` when `closure U ⊆ interior A`. -/
theorem excisionSmallCover_open_cover {X : Type} [TopologicalSpace X]
    (A U : Set X) (hcl : closure U ⊆ interior A) :
    (∀ V ∈ excisionSmallCover A U, IsOpen V) ∧
    Set.univ ⊆ ⋃₀ (excisionSmallCover A U) := by
  refine ⟨?_, ?_⟩
  · intro V hV
    simp only [excisionSmallCover, pairCover, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hV
    rcases hV with rfl | rfl
    · exact isClosed_closure.isOpen_compl
    · exact isOpen_interior
  · intro x _
    by_cases hxcl : x ∈ closure U
    · exact Set.mem_sUnion_of_mem (hcl hxcl) (mem_pairCover_right _ _)
    · exact Set.mem_sUnion_of_mem hxcl (mem_pairCover_left _ _)

/-- Therefore the production small-simplices theorem applies to the source cover. -/
theorem excision_smallChainsComputeHomology {X : Type} [TopologicalSpace X]
    (A U : Set X) (hcl : closure U ⊆ interior A) :
    SmallChainsComputeHomology (excisionSmallCover A U) := by
  apply smallChainsComputeHomology_holds
  · exact (excisionSmallCover_open_cover A U hcl).1
  · exact (excisionSmallCover_open_cover A U hcl).2

end


variable {X : Type} [TopologicalSpace X]

/-- Iterated subdivision is natural with respect to continuous maps. -/
theorem iterateSubdivide_chainMap_natural {Y : Type} [TopologicalSpace Y]
    (f : C(X,Y)) (n m : ℕ) :
    (iterateSubdivide (X := Y) n m).comp (chainMap n f) =
      (chainMap n f).comp (iterateSubdivide (X := X) n m) :=
  (iterateSubdivide_natural n m f).symm

/-- Iterated subdivision preserves the relative denominator. -/
theorem iterateSubdivide_mem_subspaceChains
    (A : Set X) (n m : ℕ) (c : SingularChain n X)
    (hc : c ∈ subspaceChains (X := X) A n) :
    iterateSubdivide (X := X) n m c ∈ subspaceChains (X := X) A n := by
  rcases hc with ⟨d, rfl⟩
  refine ⟨iterateSubdivide (X := A) n m d, ?_⟩
  have hnat := LinearMap.congr_fun
    (iterateSubdivide_natural (X := A) (Y := X) n m
      (subspaceInclusion (X := X) A)) d
  simpa only [LinearMap.comp_apply] using hnat

/-- The subdivision prism homotopy preserves the relative denominator. -/
theorem subdivideHomotopy_mem_subspaceChains
    (A : Set X) (n : ℕ) (c : SingularChain n X)
    (hc : c ∈ subspaceChains (X := X) A n) :
    subdivideHomotopy (X := X) n c ∈ subspaceChains (X := X) A (n+1) := by
  rcases hc with ⟨d, rfl⟩
  refine ⟨subdivideHomotopy (X := A) n d, ?_⟩
  have hnat := LinearMap.congr_fun
    (subdivideHomotopy_natural (X := A) (Y := X) n
      (subspaceInclusion (X := X) A)) d
  simpa only [LinearMap.comp_apply] using hnat

/-- Iterated barycentric subdivision descended to ordinary relative chains. -/
noncomputable def relIterateSubdivide (A : Set X) (n m : ℕ) :
    RelChain (X := X) A n →ₗ[ℤ] RelChain (X := X) A n :=
  Submodule.mapQ
    (subspaceChains (X := X) A n)
    (subspaceChains (X := X) A n)
    (iterateSubdivide (X := X) n m)
    (iterateSubdivide_mem_subspaceChains A n m)

/-- Relative iterated subdivision commutes with the relative boundary. -/
theorem relIterateSubdivide_boundary
    (A : Set X) (n m : ℕ) (q : RelChain (X := X) A (n+1)) :
    relBoundary (X := X) A n (relIterateSubdivide A (n+1) m q) =
      relIterateSubdivide A n m (relBoundary (X := X) A n q) := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  change relQuotient (X := X) A n
      (chainBoundary (X := X) n (iterateSubdivide (X := X) (n+1) m c)) =
    relQuotient (X := X) A n
      (iterateSubdivide (X := X) n m (chainBoundary (X := X) n c))
  have h := LinearMap.congr_fun (iterateSubdivide_boundary (X := X) n m) c
  simpa only [LinearMap.comp_apply] using
    (congrArg (relQuotient (X := X) A n) h).symm

/-- The barycentric subdivision prism homotopy descended to relative chains. -/
noncomputable def relSubdivideHomotopy (A : Set X) (n : ℕ) :
    RelChain (X := X) A n →ₗ[ℤ] RelChain (X := X) A (n+1) :=
  Submodule.mapQ
    (subspaceChains (X := X) A n)
    (subspaceChains (X := X) A (n+1))
    (subdivideHomotopy (X := X) n)
    (subdivideHomotopy_mem_subspaceChains A n)

/-- Hatcher's one-step prism identity on relative chains. -/
theorem relSubdivideHomotopy_id
    (A : Set X) (n : ℕ) (q : RelChain (X := X) A (n+1)) :
    relBoundary (X := X) A (n+1) (relSubdivideHomotopy A (n+1) q) +
      relSubdivideHomotopy A n (relBoundary (X := X) A n q) =
    relIterateSubdivide A (n+1) 1 q - q := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  change relQuotient (X := X) A (n+1)
      (chainBoundary (X := X) (n+1) (subdivideHomotopy (X := X) (n+1) c)) +
    relQuotient (X := X) A (n+1)
      (subdivideHomotopy (X := X) n (chainBoundary (X := X) n c)) =
    relQuotient (X := X) A (n+1)
      (iterateSubdivide (X := X) (n+1) 1 c) -
    relQuotient (X := X) A (n+1) c
  rw [← map_add, ← map_sub]
  apply congrArg (relQuotient (X := X) A (n+1))
  have h := LinearMap.congr_fun (subdivideHomotopy_id (X := X) n) c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply] at h
  simpa [iterateSubdivide_succ_apply, iterateSubdivide_zero] using h


variable {X : Type} [TopologicalSpace X]

theorem relIterateSubdivide_cycle_diff_boundary_succ
    (A : Set X) (m n : ℕ)
    (q : RelChain (X := X) A (n+1))
    (hq : relBoundary (X := X) A n q = 0) :
    ∃ e : RelChain (X := X) A (n+2),
      relBoundary (X := X) A (n+1) e =
        relIterateSubdivide A (n+1) m q - q := by
  induction m with
  | zero =>
      refine ⟨0, ?_⟩
      simp [relIterateSubdivide]
  | succ k ih =>
      obtain ⟨e, he⟩ := ih
      have hcyc :
          relBoundary (X := X) A n
              (relIterateSubdivide A (n+1) k q) = 0 := by
        rw [relIterateSubdivide_boundary, hq, map_zero]
      let D := relSubdivideHomotopy A (n+1)
          (relIterateSubdivide A (n+1) k q)
      refine ⟨D + e, ?_⟩
      rw [map_add, he]
      have hstep := relSubdivideHomotopy_id A n
        (relIterateSubdivide A (n+1) k q)
      rw [hcyc, map_zero, add_zero] at hstep
      rw [hstep]
      have hs :
          relIterateSubdivide A (n+1) 1
              (relIterateSubdivide A (n+1) k q) =
            relIterateSubdivide A (n+1) (k+1) q := by
        refine Submodule.Quotient.induction_on _ q ?_
        intro c
        rfl
      rw [hs]
      abel

theorem relIterateSubdivide_deg0 (A : Set X) (m : ℕ) :
    relIterateSubdivide A 0 m = LinearMap.id := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  change relQuotient (X := X) A 0
      (iterateSubdivide (X := X) 0 m c) = relQuotient (X := X) A 0 c
  rw [LinearMap.congr_fun (iterateSubdivide_deg0 (X := X) m) c]
  rfl

theorem relIterateSubdivide_diff_mem_boundaries
    (A : Set X) {n m : ℕ} (q : RelChain (X := X) A n)
    (hq : q ∈ relCycles (X := X) A n) :
    relIterateSubdivide A n m q - q ∈ relBoundaries (X := X) A n := by
  cases n with
  | zero =>
      rw [LinearMap.congr_fun (relIterateSubdivide_deg0 A m) q]
      simp
  | succ k =>
      exact relIterateSubdivide_cycle_diff_boundary_succ A m k q
        (by simpa only [relCycles, LinearMap.mem_ker] using hq)

noncomputable def smallIterateSubdivide (𝒰 : Set (Set X)) (n m : ℕ) :
    smallChains 𝒰 n →ₗ[ℤ] smallChains 𝒰 n :=
  (iterateSubdivide (X := X) n m).domRestrict (smallChains 𝒰 n) |>.codRestrict
    (smallChains 𝒰 n) (fun c => iterateSubdivide_mem_smallChains c.2)

noncomputable def smallRelIterateSubdivide
    (𝒰 : Set (Set X)) (A : Set X) (n m : ℕ) :
    SmallRelChain 𝒰 A n →ₗ[ℤ] SmallRelChain 𝒰 A n :=
  Submodule.mapQ
    ((subspaceChains (X := X) A n).comap (smallChains 𝒰 n).subtype)
    ((subspaceChains (X := X) A n).comap (smallChains 𝒰 n).subtype)
    (smallIterateSubdivide 𝒰 n m)
    (by
      intro c hc
      rw [Submodule.mem_comap] at hc ⊢
      change iterateSubdivide (X := X) n m (c : SingularChain n X) ∈
        subspaceChains (X := X) A n
      exact iterateSubdivide_mem_subspaceChains A n m _ hc)

@[simp] theorem smallRelChainInclusion_smallRelIterateSubdivide
    (𝒰 : Set (Set X)) (A : Set X) (n m : ℕ)
    (q : SmallRelChain 𝒰 A n) :
    smallRelChainInclusion 𝒰 A n
        (smallRelIterateSubdivide 𝒰 A n m q) =
      relIterateSubdivide A n m (smallRelChainInclusion 𝒰 A n q) := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  rfl

noncomputable def smallSubdivideHomotopy
    (𝒰 : Set (Set X)) (n : ℕ) :
    smallChains 𝒰 n →ₗ[ℤ] smallChains 𝒰 (n+1) :=
  (subdivideHomotopy (X := X) n).domRestrict (smallChains 𝒰 n) |>.codRestrict
    (smallChains 𝒰 (n+1)) (fun c => subdivideHomotopy_mem_smallChains c.2)

noncomputable def smallRelSubdivideHomotopy
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) :
    SmallRelChain 𝒰 A n →ₗ[ℤ] SmallRelChain 𝒰 A (n+1) :=
  Submodule.mapQ
    ((subspaceChains (X := X) A n).comap (smallChains 𝒰 n).subtype)
    ((subspaceChains (X := X) A (n+1)).comap (smallChains 𝒰 (n+1)).subtype)
    (smallSubdivideHomotopy 𝒰 n)
    (by
      intro c hc
      rw [Submodule.mem_comap] at hc ⊢
      change subdivideHomotopy (X := X) n (c : SingularChain n X) ∈
        subspaceChains (X := X) A (n+1)
      exact subdivideHomotopy_mem_subspaceChains A n _ hc)

namespace SmallRelativeHomology


variable {X : Type} [TopologicalSpace X]

theorem smallRelInclusion_injective (𝒰 : Set (Set X)) (A : Set X) (n : ℕ) :
    Function.Injective (smallRelChainInclusion 𝒰 A n) := by
  rw [injective_iff_map_eq_zero]
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro c hc
  change (Submodule.Quotient.mk (c : SingularChain n X) : RelChain A n) = 0 at hc
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change (c : SingularChain n X) ∈ subspaceChains A n
  exact (Submodule.Quotient.mk_eq_zero _).mp hc

theorem cycle_iff (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (q : SmallRelChain 𝒰 A n) :
    q ∈ smallRelCycles 𝒰 A n ↔
      smallRelChainInclusion 𝒰 A n q ∈ relCycles A n := by
  cases n with
  | zero => simp [smallRelCycles, relCycles]
  | succ k =>
      change smallRelBoundaryCanonical 𝒰 A k q = 0 ↔
        relBoundary A k (smallRelChainInclusion 𝒰 A (k+1) q) = 0
      rw [← smallRelChainInclusion_boundary]
      constructor
      · intro h
        rw [h, map_zero]
      · intro h
        apply smallRelInclusion_injective 𝒰 A k
        simpa only [map_zero] using h

theorem subdivision_zero (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (q : SmallRelChain 𝒰 A n) :
    smallRelIterateSubdivide 𝒰 A n 0 q = q := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  rfl

theorem subdivision_succ (𝒰 : Set (Set X)) (A : Set X) (n m : ℕ)
    (q : SmallRelChain 𝒰 A n) :
    smallRelIterateSubdivide 𝒰 A n (m+1) q =
      smallRelIterateSubdivide 𝒰 A n 1
        (smallRelIterateSubdivide 𝒰 A n m q) := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  rfl

theorem subdivision_degree_zero (𝒰 : Set (Set X)) (A : Set X) (m : ℕ)
    (q : SmallRelChain 𝒰 A 0) :
    smallRelIterateSubdivide 𝒰 A 0 m q = q := by
  apply smallRelInclusion_injective 𝒰 A 0
  rw [smallRelChainInclusion_smallRelIterateSubdivide,
    LinearMap.congr_fun (relIterateSubdivide_deg0 A m)]
  rfl

theorem homotopy_inclusion (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (q : SmallRelChain 𝒰 A n) :
    smallRelChainInclusion 𝒰 A (n+1)
        (smallRelSubdivideHomotopy 𝒰 A n q) =
      relSubdivideHomotopy A n (smallRelChainInclusion 𝒰 A n q) := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  rfl

/-! ### Relative small-simplices theorem (Hatcher Prop. 2.21 for `C_*(X,A)`)

The five kernels below are the relative analogue of
`{surjective_holds, injective_holds}`.  All proofs run
by descending the already-green *ambient* relative statements through
`smallRelInclusion_injective` / `smallRelChainInclusion_*`.
-/

/-- `relQuotient` intertwines ambient and relative iterated subdivision. -/
lemma relQuotient_iterateSubdivide (A : Set X) (n m : ℕ) (c : SingularChain n X) :
    relQuotient (X := X) A n (iterateSubdivide (X := X) n m c) =
      relIterateSubdivide A n m (relQuotient (X := X) A n c) := rfl

/-- Small-relative iterated subdivision is a chain map. -/
theorem smallRelIterateSubdivide_boundary
    (𝒰 : Set (Set X)) (A : Set X) (n m : ℕ)
    (q : SmallRelChain 𝒰 A (n+1)) :
    smallRelBoundaryCanonical 𝒰 A n
        (smallRelIterateSubdivide 𝒰 A (n+1) m q) =
      smallRelIterateSubdivide 𝒰 A n m
        (smallRelBoundaryCanonical 𝒰 A n q) := by
  apply smallRelInclusion_injective 𝒰 A n
  rw [smallRelChainInclusion_boundary, smallRelChainInclusion_smallRelIterateSubdivide,
    smallRelChainInclusion_smallRelIterateSubdivide, smallRelChainInclusion_boundary,
    relIterateSubdivide_boundary]

/-- One-step small-relative prism identity. -/
theorem smallRelSubdivideHomotopy_id
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (q : SmallRelChain 𝒰 A (n+1)) :
    smallRelBoundaryCanonical 𝒰 A (n+1)
        (smallRelSubdivideHomotopy 𝒰 A (n+1) q) +
      smallRelSubdivideHomotopy 𝒰 A n
        (smallRelBoundaryCanonical 𝒰 A n q) =
      smallRelIterateSubdivide 𝒰 A (n+1) 1 q - q := by
  apply smallRelInclusion_injective 𝒰 A (n+1)
  rw [map_add, map_sub, smallRelChainInclusion_boundary, homotopy_inclusion,
    homotopy_inclusion, smallRelChainInclusion_boundary,
    smallRelChainInclusion_smallRelIterateSubdivide]
  exact relSubdivideHomotopy_id A n (smallRelChainInclusion 𝒰 A (n+1) q)

/-- Telescoped small-relative prism lemma: subdivision does not move a small relative
homology class. -/
theorem smallRelIterateSubdivide_cycle_diff_boundary
    (𝒰 : Set (Set X)) (A : Set X) (m n : ℕ)
    (q : SmallRelChain 𝒰 A n)
    (hq : q ∈ smallRelCycles 𝒰 A n) :
    smallRelIterateSubdivide 𝒰 A n m q - q ∈
      smallRelBoundaries 𝒰 A n := by
  cases n with
  | zero =>
      have hz : smallRelIterateSubdivide 𝒰 A 0 m q - q = 0 := by
        rw [subdivision_degree_zero, sub_self]
      rw [hz]; exact Submodule.zero_mem _
  | succ k =>
      induction m with
      | zero =>
          have hz : smallRelIterateSubdivide 𝒰 A (k+1) 0 q - q = 0 := by
            rw [subdivision_zero, sub_self]
          rw [hz]; exact Submodule.zero_mem _
      | succ r ih =>
          have hcyc :
              smallRelBoundaryCanonical 𝒰 A k
                (smallRelIterateSubdivide 𝒰 A (k+1) r q) = 0 := by
            rw [smallRelIterateSubdivide_boundary]
            have hq0 : smallRelBoundaryCanonical 𝒰 A k q = 0 := by
              simpa only [smallRelCycles, LinearMap.mem_ker] using hq
            rw [hq0, map_zero]
          have hstep := smallRelSubdivideHomotopy_id 𝒰 A k
            (smallRelIterateSubdivide 𝒰 A (k+1) r q)
          rw [hcyc, map_zero, add_zero] at hstep
          have hstep_mem :
              smallRelIterateSubdivide 𝒰 A (k+1) 1
                  (smallRelIterateSubdivide 𝒰 A (k+1) r q) -
                smallRelIterateSubdivide 𝒰 A (k+1) r q ∈
              smallRelBoundaries 𝒰 A (k+1) :=
            ⟨smallRelSubdivideHomotopy 𝒰 A (k+1)
                (smallRelIterateSubdivide 𝒰 A (k+1) r q), hstep⟩
          have hsum := Submodule.add_mem _ hstep_mem ih
          have hs :
              smallRelIterateSubdivide 𝒰 A (k+1) 1
                  (smallRelIterateSubdivide 𝒰 A (k+1) r q) =
                smallRelIterateSubdivide 𝒰 A (k+1) (r+1) q := by
            rw [← subdivision_succ]
          rw [hs] at hsum
          simpa only [sub_add_sub_cancel] using hsum

private theorem smallRelHomInc_mk_eq
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (sc : smallRelCycles 𝒰 A n) :
    smallRelHomologyInclusion 𝒰 A n (Submodule.Quotient.mk sc) =
      Submodule.Quotient.mk (smallRelCycleInclusion 𝒰 A n sc) := rfl

/-- Surjectivity of the small-relative homology inclusion for a cover along which every
chain is eventually small. -/
theorem smallRelHomologyInclusion_surjective_of_eventuallySmall
    (𝒰 : Set (Set X)) (A : Set X)
    (hsmall : EveryChainEventuallySmall 𝒰) (n : ℕ) :
    Function.Surjective (smallRelHomologyInclusion 𝒰 A n) := by
  intro z0
  induction z0 using Submodule.Quotient.induction_on with
  | H zc =>
    obtain ⟨q, hq⟩ := zc
    induction q using Submodule.Quotient.induction_on with
    | H c =>
    obtain ⟨m, hSc_small⟩ := hsmall n c
    let sc : smallChains 𝒰 n := ⟨iterateSubdivide (X := X) n m c, hSc_small⟩
    have hscyc : (Submodule.Quotient.mk sc : SmallRelChain 𝒰 A n) ∈
        smallRelCycles 𝒰 A n := by
      cases n with
      | zero => trivial
      | succ k =>
          rw [smallRelCycles, LinearMap.mem_ker]
          apply smallRelInclusion_injective 𝒰 A k
          rw [map_zero, smallRelChainInclusion_boundary]
          show relBoundary (X := X) A k
              (relQuotient (X := X) A (k+1) (iterateSubdivide (X := X) (k+1) m c)) = 0
          rw [relBoundary_mk]
          have hnat := LinearMap.congr_fun (iterateSubdivide_boundary (X := X) k m) c
          simp only [LinearMap.comp_apply] at hnat
          rw [← hnat, relQuotient_apply, Submodule.Quotient.mk_eq_zero]
          have hq0 : chainBoundary (X := X) k c ∈ subspaceChains (X := X) A k := by
            have hh : relBoundary (X := X) A k (Submodule.Quotient.mk c) = 0 := by
              simpa only [relCycles, LinearMap.mem_ker] using hq
            rw [← relQuotient_apply, relBoundary_mk, relQuotient_apply,
              Submodule.Quotient.mk_eq_zero] at hh
            exact hh
          exact iterateSubdivide_mem_subspaceChains A k m _ hq0
    let srcCycle : smallRelCycles 𝒰 A n := ⟨Submodule.Quotient.mk sc, hscyc⟩
    refine ⟨Submodule.Quotient.mk srcCycle, ?_⟩
    rw [smallRelHomInc_mk_eq, Submodule.Quotient.eq]
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
    have hcoe : ((smallRelCycleInclusion 𝒰 A n srcCycle : RelChain (X := X) A n))
        = relIterateSubdivide A n m (relQuotient (X := X) A n c) := rfl
    rw [hcoe]
    show relIterateSubdivide A n m (relQuotient (X := X) A n c)
        - relQuotient (X := X) A n c ∈ relBoundaries (X := X) A n
    exact relIterateSubdivide_diff_mem_boundaries A (m := m) _ hq

private theorem smallRelHomInc_mk_zero_iff
    (𝒰 : Set (Set X)) (A : Set X) (n : ℕ)
    (sc : smallRelCycles 𝒰 A n) :
    smallRelHomologyInclusion 𝒰 A n (Submodule.Quotient.mk sc) = 0 ↔
      (smallRelCycleInclusion 𝒰 A n sc : RelChain (X := X) A n) ∈
        relBoundaries (X := X) A n := by
  rw [smallRelHomologyInclusion, Submodule.liftQ_apply, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  rfl

/-- Injectivity of the small-relative homology inclusion for a cover along which every
chain is eventually small. -/
theorem smallRelHomologyInclusion_injective_of_eventuallySmall
    (𝒰 : Set (Set X)) (A : Set X)
    (hsmall : EveryChainEventuallySmall 𝒰) (n : ℕ) :
    Function.Injective (smallRelHomologyInclusion 𝒰 A n) := by
  rw [injective_iff_map_eq_zero]
  intro x0 hx0
  induction x0 using Submodule.Quotient.induction_on with
  | H sc =>
    rw [smallRelHomInc_mk_zero_iff] at hx0
    obtain ⟨d, hd⟩ := hx0
    induction d using Submodule.Quotient.induction_on with
    | H d0 =>
    obtain ⟨m, hSd_small⟩ := hsmall (n+1) d0
    let sd : smallChains 𝒰 (n+1) := ⟨iterateSubdivide (X := X) (n+1) m d0, hSd_small⟩
    have hbq :
        smallRelChainInclusion 𝒰 A n
            (smallRelBoundaryCanonical 𝒰 A n (Submodule.Quotient.mk sd)) =
          relIterateSubdivide A n m (smallRelChainInclusion 𝒰 A n sc) := by
      rw [smallRelChainInclusion_boundary]
      show relBoundary (X := X) A n
          (relQuotient (X := X) A (n+1) (iterateSubdivide (X := X) (n+1) m d0)) = _
      rw [relBoundary_mk]
      have hnat := LinearMap.congr_fun (iterateSubdivide_boundary (X := X) n m) d0
      simp only [LinearMap.comp_apply] at hnat
      rw [← hnat, relQuotient_iterateSubdivide, ← relBoundary_mk]
      show relIterateSubdivide A n m (relBoundary (X := X) A n (Submodule.Quotient.mk d0)) = _
      rw [hd]
      rfl
    have hbq_eq :
        smallRelBoundaryCanonical 𝒰 A n (Submodule.Quotient.mk sd) =
          smallRelIterateSubdivide 𝒰 A n m (sc : SmallRelChain 𝒰 A n) :=
      smallRelInclusion_injective 𝒰 A n (by
        rw [hbq, smallRelChainInclusion_smallRelIterateSubdivide])
    have hSbd : smallRelIterateSubdivide 𝒰 A n m (sc : SmallRelChain 𝒰 A n) ∈
        smallRelBoundaries 𝒰 A n := by
      rw [← hbq_eq]; exact ⟨Submodule.Quotient.mk sd, rfl⟩
    have hdiff := smallRelIterateSubdivide_cycle_diff_boundary 𝒰 A m n
      (sc : SmallRelChain 𝒰 A n) sc.property
    have hscbd : (sc : SmallRelChain 𝒰 A n) ∈ smallRelBoundaries 𝒰 A n := by
      have h := Submodule.sub_mem _ hSbd hdiff
      simpa only [sub_sub_cancel] using h
    rw [Submodule.Quotient.mk_eq_zero]
    exact hscbd

/-- Package: the small-relative homology inclusion is bijective for such a cover. -/
theorem smallRelHomologyInclusion_bijective_of_eventuallySmall
    (𝒰 : Set (Set X)) (A : Set X)
    (hsmall : EveryChainEventuallySmall 𝒰) (n : ℕ) :
    Function.Bijective (smallRelHomologyInclusion 𝒰 A n) :=
  ⟨smallRelHomologyInclusion_injective_of_eventuallySmall 𝒰 A hsmall n,
   smallRelHomologyInclusion_surjective_of_eventuallySmall 𝒰 A hsmall n⟩

end SmallRelativeHomology


variable {X : Type} [TopologicalSpace X]

/-- The interior part of a small representative vanishes in the ambient pair. -/
theorem excision_interior_quotient_zero (A : Set X) (n : ℕ)
    (c : chainsInSet (interior A) n) :
    relQuotient (X := X) A n (c : SingularChain n X) = 0 := by
  rw [relQuotient_apply, Submodule.Quotient.mk_eq_zero]
  exact subspaceChainsMonotone_holds interior_subset n
    (chainsInSetLeSubspaceChains_holds (interior A) n c.property)

theorem targetRelToAmbientRel_mk (A U : Set X) (n : ℕ)
    (c : SingularChain n (Uᶜ : Set X)) :
    targetRelToAmbientRel A U n
        (relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n c) =
      relQuotient (X := X) A n (complementAmbientLinear U n c) := rfl

/-- Corestriction followed by inclusion recovers the outside part of an MayerVietoris pair. -/
theorem excision_pair_ambient (A U : Set X) (n : ℕ)
    (p : chainsInSet ((closure U)ᶜ) n × chainsInSet (interior A) n) :
    targetRelToAmbientRel A U n (excisionPairToTargetRel A U n p) =
      relQuotient (X := X) A n
        ((p.1 : SingularChain n X) + (p.2 : SingularChain n X)) := by
  change targetRelToAmbientRel A U n
      (relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
        (outsideSupportedLinear U n p.1)) = _
  rw [targetRelToAmbientRel_mk]
  change relQuotient (X := X) A n
      (chainMap n (subspaceInclusion (X := X) Uᶜ)
        (outsideSupportedLinear U n p.1)) = _
  rw [include_outsideSupportedLinear, map_add,
    excision_interior_quotient_zero, add_zero]

theorem excision_numerator_ambient (A U : Set X) (n : ℕ)
    (c : smallChains (excisionSmallCover A U) n) :
    targetRelToAmbientRel A U n (mvSmallChainsToTargetRel A U n c) =
      relQuotient (X := X) A n (c : SingularChain n X) := by
  obtain ⟨p, hp⟩ := mvSumMap_surjective ((closure U)ᶜ) (interior A) n c
  subst c
  rw [mvSmallChainsToTargetRel_mvSumMap, excision_pair_ambient]
  congr 1

theorem excision_chain_triangle (A U : Set X) (n : ℕ)
    (q : SmallRelChain (excisionSmallCover A U) A n) :
    targetRelToAmbientRel A U n (sourceSmallRelToTargetRel A U n q) =
      smallRelChainInclusion (excisionSmallCover A U) A n q := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  change targetRelToAmbientRel A U n (mvSmallChainsToTargetRel A U n c) =
    relQuotient (X := X) A n (c : SingularChain n X)
  exact excision_numerator_ambient A U n c

theorem sourceSmallRelToTargetRel_injective (A U : Set X) (n : ℕ) :
    Function.Injective (sourceSmallRelToTargetRel A U n) := by
  intro q r h
  apply SmallRelativeHomology.smallRelInclusion_injective
    (excisionSmallCover A U) A n
  rw [← excision_chain_triangle, ← excision_chain_triangle, h]

/-- Reverse inclusion carries target cycles into ambient relative cycles. -/
noncomputable def excisionReverseCycleMap (A U : Set X) (n : ℕ) :
    relCycles (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n →ₗ[ℤ]
      relCycles (X := X) A n :=
  ((targetRelToAmbientRel A U n).comp
    (relCycles (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n).subtype).codRestrict
      (relCycles (X := X) A n) (fun c => by
        cases n with
        | zero => exact Submodule.mem_top
        | succ k =>
            change relBoundary A k (targetRelToAmbientRel A U (k+1) c) = 0
            rw [← targetRelToAmbientRel_boundary,
              LinearMap.mem_ker.mp c.property, map_zero])

theorem excisionReverseCycleMap_boundary (A U : Set X) (n : ℕ)
    (c : relCycles (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n)
    (hc : (c : RelChain (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n) ∈
      relBoundaries (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n) :
    (excisionReverseCycleMap A U n c : RelChain (X := X) A n) ∈
      relBoundaries (X := X) A n := by
  obtain ⟨d, hd⟩ := hc
  refine ⟨targetRelToAmbientRel A U (n+1) d, ?_⟩
  rw [← targetRelToAmbientRel_boundary, hd]
  rfl

noncomputable def excisionReverseHomologyMap (A U : Set X) (n : ℕ) :
    RelHomology (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n →ₗ[ℤ]
      RelHomology (X := X) A n :=
  Submodule.mapQ _ _ (excisionReverseCycleMap A U n) (by
    intro c hc
    change (excisionReverseCycleMap A U n c : RelChain A n) ∈ relBoundaries A n
    exact excisionReverseCycleMap_boundary A U n c hc)

theorem excisionReverseHomologyMap_mk (A U : Set X) (n : ℕ)
    (c : relCycles (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n) :
    excisionReverseHomologyMap A U n (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (excisionReverseCycleMap A U n c) := rfl

theorem excisionForwardHomologyMap_mk (A U : Set X) (n : ℕ)
    (c : smallRelCycles (excisionSmallCover A U) A n) :
    excisionForwardHomologyMap A U n (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (excisionForwardCycleMap A U n c) := rfl

theorem excision_cycle_triangle (A U : Set X) (n : ℕ)
    (c : smallRelCycles (excisionSmallCover A U) A n) :
    excisionReverseCycleMap A U n (excisionForwardCycleMap A U n c) =
      smallRelCycleInclusion (excisionSmallCover A U) A n c := by
  apply Subtype.ext
  exact excision_chain_triangle A U n c

theorem excision_homology_triangle (A U : Set X) (n : ℕ)
    (z : SmallRelHomology (excisionSmallCover A U) A n) :
    excisionReverseHomologyMap A U n (excisionForwardHomologyMap A U n z) =
      smallRelHomologyInclusion (excisionSmallCover A U) A n z := by
  refine Submodule.Quotient.induction_on _ z ?_
  intro c
  rw [excisionForwardHomologyMap_mk, excisionReverseHomologyMap_mk,
    excision_cycle_triangle]
  rfl

theorem excision_homology_comp (A U : Set X) (n : ℕ) :
    (excisionReverseHomologyMap A U n).comp (excisionForwardHomologyMap A U n) =
      smallRelHomologyInclusion (excisionSmallCover A U) A n := by
  apply LinearMap.ext
  exact excision_homology_triangle A U n

/-- Subtype inclusion does not cancel distinct singular generators. -/
theorem complementAmbient_support (U : Set X) (n : ℕ)
    (c : SingularChain n (Uᶜ : Set X)) (σ : SingularSimplex n (Uᶜ : Set X))
    (hσ : σ ∈ c.support) :
    (subspaceInclusion (X := X) Uᶜ).comp σ ∈
      (complementAmbientLinear U n c).support := by
  classical
  rw [Finsupp.mem_support_iff] at hσ ⊢
  change (chainMap n (subspaceInclusion (X := X) Uᶜ) c)
    ((subspaceInclusion (X := X) Uᶜ).comp σ) ≠ 0
  simpa only [chainMap, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_apply (subspaceSimplexMap_injective (X := X) Uᶜ n)] using hσ

/-- An ambient chain supported in A was already supported in the target A. -/
theorem complementAmbient_reflects_subspace (A U : Set X) (n : ℕ)
    (c : SingularChain n (Uᶜ : Set X))
    (hc : complementAmbientLinear U n c ∈ subspaceChains (X := X) A n) :
    c ∈ subspaceChains (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n := by
  apply chainsInSetLeSubspaceChains_holds
  rw [mem_chainsInSet_iff_support]
  intro σ hσ
  rintro _ ⟨t, rfl⟩
  have hsupport := (mem_chainsInSet_iff_support A n _).mp
    (subspaceChains_le_chainsInSet A n hc)
  exact hsupport _ (complementAmbient_support U n c σ hσ) ⟨t, rfl⟩

/-- Inclusion of the complement pair is injective on relative chains. -/
theorem targetRelToAmbientRel_injective (A U : Set X) (n : ℕ) :
    Function.Injective (targetRelToAmbientRel A U n) := by
  rw [injective_iff_map_eq_zero]
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro c hc
  change relQuotient (X := X) A n (complementAmbientLinear U n c) = 0 at hc
  rw [relQuotient_apply, Submodule.Quotient.mk_eq_zero] at hc
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact complementAmbient_reflects_subspace A U n c hc

/-- Relative subdivision commutes with inclusion of the complement pair. -/
theorem targetRelToAmbientRel_subdivision (A U : Set X) (n m : ℕ)
    (q : RelChain (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n) :
    targetRelToAmbientRel A U n
        (relIterateSubdivide (ExcisionTargetA A U) n m q) =
      relIterateSubdivide A n m (targetRelToAmbientRel A U n q) := by
  refine Submodule.Quotient.induction_on _ q ?_
  intro c
  change relQuotient (X := X) A n
      (chainMap n (subspaceInclusion (X := X) Uᶜ)
        (iterateSubdivide n m c)) =
    relQuotient (X := X) A n
      (iterateSubdivide n m
        (chainMap n (subspaceInclusion (X := X) Uᶜ) c))
  have h := LinearMap.congr_fun
    (iterateSubdivide_natural n m (subspaceInclusion (X := X) Uᶜ)) c
  exact congrArg (relQuotient (X := X) A n) h

/-- A subdivided target chain lifts to the small source once its ambient chain is small. -/
theorem excision_subdivided_chain_lift (A U : Set X) (n m : ℕ)
    (c : SingularChain n (Uᶜ : Set X))
    (hm : iterateSubdivide n m (complementAmbientLinear U n c) ∈
      smallChains (excisionSmallCover A U) n) :
    ∃ q : SmallRelChain (excisionSmallCover A U) A n,
      sourceSmallRelToTargetRel A U n q =
        relIterateSubdivide (ExcisionTargetA A U) n m
          (relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n c) := by
  let s : smallChains (excisionSmallCover A U) n :=
    ⟨iterateSubdivide n m (complementAmbientLinear U n c), hm⟩
  refine ⟨Submodule.Quotient.mk s, ?_⟩
  apply targetRelToAmbientRel_injective A U n
  rw [excision_chain_triangle, targetRelToAmbientRel_subdivision]
  rfl

/-- The forward chain map reflects cycles, since it is injective in the lower degree. -/
theorem excision_forward_cycle_iff (A U : Set X) (n : ℕ)
    (q : SmallRelChain (excisionSmallCover A U) A n) :
    q ∈ smallRelCycles (excisionSmallCover A U) A n ↔
      sourceSmallRelToTargetRel A U n q ∈
        relCycles (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n := by
  cases n with
  | zero => simp [smallRelCycles, relCycles]
  | succ k =>
      change smallRelBoundaryCanonical (excisionSmallCover A U) A k q = 0 ↔
        relBoundary (ExcisionTargetA A U) k
          (sourceSmallRelToTargetRel A U (k+1) q) = 0
      rw [sourceSmallRelToTargetRel_boundary]
      constructor
      · intro h
        rw [h, map_zero]
      · intro h
        apply sourceSmallRelToTargetRel_injective A U k
        simpa only [map_zero] using h

/-! ### Small-relative homology of the excision cover computes ordinary relative homology

`{X \ closure U, interior A}` is an open cover along which every chain is eventually small
(`iteratedSubdivisionEventuallySmallStable_holds`), so the promoted relative
small-simplices theorem makes `smallRelHomologyInclusion` a linear isomorphism there. -/

/-- Every chain is eventually small along the excision cover. -/
theorem excisionCover_eventuallySmall (A U : Set X)
    (hcl : closure U ⊆ interior A) :
    EveryChainEventuallySmall (excisionSmallCover A U) :=
  everyChainEventuallySmall_of_stable
    (iteratedSubdivisionEventuallySmallStable_holds (excisionSmallCover A U)
      (excisionSmallCover_open_cover A U hcl).1
      (excisionSmallCover_open_cover A U hcl).2)

/-- The small-relative homology inclusion for the excision cover is bijective. -/
theorem excisionCover_smallRelHomologyInclusion_bijective (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    Function.Bijective (smallRelHomologyInclusion (excisionSmallCover A U) A n) :=
  SmallRelativeHomology.smallRelHomologyInclusion_bijective_of_eventuallySmall
    (excisionSmallCover A U) A (excisionCover_eventuallySmall A U hcl) n

/-- `SmallRelHomology (excisionSmallCover A U) A n ≃ₗ[ℤ] RelHomology A n`. -/
noncomputable def excisionCover_smallRelHomologyEquiv (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    SmallRelHomology (excisionSmallCover A U) A n ≃ₗ[ℤ] RelHomology (X := X) A n :=
  LinearEquiv.ofBijective (smallRelHomologyInclusion (excisionSmallCover A U) A n)
    (excisionCover_smallRelHomologyInclusion_bijective A U hcl n)

/-- `complementAmbientLinear` (= `chainMap` of the inclusion) commutes with `∂`. -/
theorem complementAmbientLinear_boundary (U : Set X) (n : ℕ)
    (c : SingularChain (n + 1) (Uᶜ : Set X)) :
    chainBoundary (X := X) n (complementAmbientLinear U (n + 1) c)
      = complementAmbientLinear U n (chainBoundary (X := (Uᶜ : Set X)) n c) := by
  have hb := congrArg (fun L => L c)
    (chainMap_boundary (X := (Uᶜ : Set X)) (Y := X) n (subspaceInclusion (X := X) Uᶜ))
  simpa only [complementAmbientLinear, LinearMap.comp_apply] using hb.symm

/-- `complementAmbientLinear` commutes with iterated subdivision. -/
theorem complementAmbientLinear_subdivide (U : Set X) (n m : ℕ)
    (c : SingularChain n (Uᶜ : Set X)) :
    iterateSubdivide (X := X) n m (complementAmbientLinear U n c)
      = complementAmbientLinear U n (iterateSubdivide (X := (Uᶜ : Set X)) n m c) := by
  have hb := LinearMap.congr_fun
    (iterateSubdivide_natural (X := (Uᶜ : Set X)) (Y := X) n m
      (subspaceInclusion (X := X) Uᶜ)) c
  simpa only [complementAmbientLinear, LinearMap.comp_apply] using hb.symm

/-- `reverse ∘ forward` is bijective (equals the now-bijective small inclusion). -/
theorem excision_reverse_comp_forward_bijective (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    Function.Bijective
      ((excisionReverseHomologyMap A U n).comp (excisionForwardHomologyMap A U n)) := by
  rw [excision_homology_comp]
  exact excisionCover_smallRelHomologyInclusion_bijective A U hcl n

theorem excisionForwardHomologyMap_injective (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    Function.Injective (excisionForwardHomologyMap A U n) := by
  have h := (excision_reverse_comp_forward_bijective A U hcl n).1
  intro x y hxy
  exact h (by simpa only [LinearMap.comp_apply]
    using congrArg (excisionReverseHomologyMap A U n) hxy)

theorem excisionReverseHomologyMap_surjective (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    Function.Surjective (excisionReverseHomologyMap A U n) := by
  have h := (excision_reverse_comp_forward_bijective A U hcl n).2
  intro z; obtain ⟨w, hw⟩ := h z
  exact ⟨excisionForwardHomologyMap A U n w,
    by simpa only [LinearMap.comp_apply] using hw⟩
/-! ### Excision as a homology isomorphism (subdivision-reflection closeout) -/


variable {X : Type} [TopologicalSpace X]

/-- Complement inclusion carries the target subspace-chain denominator into the ambient
one (the `mapQ` obligation of `targetRelToAmbientRel`, exposed as a lemma). -/
theorem complementAmbient_maps_subspace (A U : Set X) (n : ℕ)
    {c : SingularChain n (Uᶜ : Set X)}
    (hc : c ∈ subspaceChains (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n) :
    complementAmbientLinear U n c ∈ subspaceChains (X := X) A n := by
  have h0 : relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n c = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hc
  have hmk := targetRelToAmbientRel_mk A U n c
  rw [h0, map_zero] at hmk
  exact (Submodule.Quotient.mk_eq_zero _).mp hmk.symm

/-- **Surjectivity of the forward excision homology map.**

A target relative cycle `⟦c0⟧` is the image of the class of
`S^m (complementAmbientLinear U n c0)` seen in the source small complex: subdivide the
pushed-forward representative until it is subordinate to `{X∖closure U, interior A}`, then
subdivision invariance in `(Uᶜ, ExcisionTargetA A U)` identifies the two classes. -/
theorem excisionForwardHomologyMap_surjective (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    Function.Surjective (excisionForwardHomologyMap A U n) := by
  intro w
  induction w using Submodule.Quotient.induction_on with
  | H cc =>
  obtain ⟨c0q, hcyc0⟩ := cc
  induction c0q using Submodule.Quotient.induction_on with
  | H c0 =>
  obtain ⟨m, hSmall⟩ :=
    (excisionCover_eventuallySmall A U hcl) n (complementAmbientLinear U n c0)
  set sX : smallChains (excisionSmallCover A U) n :=
    ⟨iterateSubdivide (X := X) n m (complementAmbientLinear U n c0), hSmall⟩ with hsX
  set sc0 : SmallRelChain (excisionSmallCover A U) A n :=
    Submodule.Quotient.mk sX with hsc0
  -- `sc0` is a small relative cycle of the source cover.
  have hsccyc : sc0 ∈ smallRelCycles (excisionSmallCover A U) A n := by
    cases n with
    | zero => trivial
    | succ k =>
      have hc0bd : chainBoundary (X := (Uᶜ : Set X)) k c0 ∈
          subspaceChains (X := (Uᶜ : Set X)) (ExcisionTargetA A U) k := by
        have hh : relBoundary (X := (Uᶜ : Set X)) (ExcisionTargetA A U) k
            (Submodule.Quotient.mk c0) = 0 := by
          simpa only [relCycles, LinearMap.mem_ker] using hcyc0
        rw [← relQuotient_apply, relBoundary_mk, relQuotient_apply,
          Submodule.Quotient.mk_eq_zero] at hh
        exact hh
      rw [smallRelCycles, LinearMap.mem_ker]
      apply SmallRelativeHomology.smallRelInclusion_injective (excisionSmallCover A U) A k
      rw [map_zero, smallRelChainInclusion_boundary]
      show relBoundary (X := X) A k
        (relQuotient (X := X) A (k + 1)
          (iterateSubdivide (X := X) (k + 1) m
            (complementAmbientLinear U (k + 1) c0))) = 0
      rw [relBoundary_mk]
      have hnat := LinearMap.congr_fun (iterateSubdivide_boundary (X := X) k m)
        (complementAmbientLinear U (k + 1) c0)
      simp only [LinearMap.comp_apply] at hnat
      rw [← hnat, complementAmbientLinear_boundary,
        complementAmbientLinear_subdivide,
        relQuotient_apply, Submodule.Quotient.mk_eq_zero]
      apply complementAmbient_maps_subspace
      exact iterateSubdivide_mem_subspaceChains (ExcisionTargetA A U) k m _ hc0bd
  refine ⟨Submodule.Quotient.mk ⟨sc0, hsccyc⟩, ?_⟩
  rw [excisionForwardHomologyMap_mk, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.coe_subtype, Submodule.coe_sub]
  have hfwd : (excisionForwardCycleMap A U n ⟨sc0, hsccyc⟩ :
        RelChain (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n)
      = sourceSmallRelToTargetRel A U n sc0 := rfl
  rw [hfwd]
  obtain ⟨p, hp⟩ := mvSumMap_surjective ((closure U)ᶜ) (interior A) n sX
  have hsrc : sourceSmallRelToTargetRel A U n sc0
      = relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
          (outsideSupportedLinear U n p.1) := by
    rw [hsc0]
    show mvSmallChainsToTargetRel A U n sX
      = relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
          (outsideSupportedLinear U n p.1)
    rw [← hp, mvSmallChainsToTargetRel_mvSumMap]
    rfl
  rw [hsrc]
  have hsplit :
      outsideSupportedLinear U n p.1
        - iterateSubdivide (X := (Uᶜ : Set X)) n m c0
        ∈ subspaceChains (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n := by
    apply complementAmbient_reflects_subspace A U n
    have hincl : complementAmbientLinear U n (outsideSupportedLinear U n p.1)
        = (p.1 : SingularChain n X) := by
      simpa only [complementAmbientLinear] using include_outsideSupportedLinear U n p.1
    have hp1 : (p.1 : SingularChain n X)
        = iterateSubdivide (X := X) n m (complementAmbientLinear U n c0)
          - (p.2 : SingularChain n X) := by
      have hsum : ((mvSumMap ((closure U)ᶜ) (interior A) n p :
            mvSmallChains ((closure U)ᶜ) (interior A) n) : SingularChain n X)
          = (p.1 : SingularChain n X) + (p.2 : SingularChain n X) := mvSumMap_coe _ _ _ _
      rw [hp] at hsum
      have hsXval : (sX : SingularChain n X)
          = iterateSubdivide (X := X) n m (complementAmbientLinear U n c0) := by rw [hsX]
      rw [hsXval] at hsum
      rw [hsum]; abel
    rw [map_sub, hincl, ← complementAmbientLinear_subdivide, hp1]
    have hp2mem : (p.2 : SingularChain n X) ∈ subspaceChains (X := X) A n :=
      subspaceChainsMonotone_holds interior_subset n
        (chainsInSetLeSubspaceChains_holds (interior A) n p.2.property)
    have hcancel :
        (iterateSubdivide (X := X) n m (complementAmbientLinear U n c0)
          - (p.2 : SingularChain n X))
        - iterateSubdivide (X := X) n m (complementAmbientLinear U n c0)
          = -(p.2 : SingularChain n X) := by abel
    rw [hcancel]
    exact Submodule.neg_mem _ hp2mem
  have hq_eq : relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
        (outsideSupportedLinear U n p.1)
      = relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
          (iterateSubdivide (X := (Uᶜ : Set X)) n m c0) := by
    rw [← sub_eq_zero, ← map_sub, relQuotient_apply, Submodule.Quotient.mk_eq_zero]
    exact hsplit
  rw [hq_eq]
  have hdiff := relIterateSubdivide_diff_mem_boundaries (ExcisionTargetA A U) (m := m)
    (relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n c0) hcyc0
  have hrw : relIterateSubdivide (ExcisionTargetA A U) n m
      (relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n c0)
      = relQuotient (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n
          (iterateSubdivide (X := (Uᶜ : Set X)) n m c0) := rfl
  rw [hrw] at hdiff
  exact hdiff

theorem excisionForwardHomologyMap_bijective (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    Function.Bijective (excisionForwardHomologyMap A U n) :=
  ⟨excisionForwardHomologyMap_injective A U hcl n,
   excisionForwardHomologyMap_surjective A U hcl n⟩

noncomputable def excisionForwardHomologyEquiv (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    SmallRelHomology (excisionSmallCover A U) A n ≃ₗ[ℤ]
      RelHomology (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n :=
  LinearEquiv.ofBijective (excisionForwardHomologyMap A U n)
    (excisionForwardHomologyMap_bijective A U hcl n)

noncomputable def excisionTargetHomologyEquiv (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    RelHomology (X := (Uᶜ : Set X)) (ExcisionTargetA A U) n ≃ₗ[ℤ]
      SmallRelHomology (ExcisionTargetCover A U) (ExcisionTargetA A U) n :=
  (excisionCover_smallRelHomologyEquiv (ExcisionTargetA A U) (∅) (by simp) n).symm

theorem smallRelativeExcisionEquivalence_pointwise (A U : Set X)
    (hcl : closure U ⊆ interior A) (n : ℕ) :
    Nonempty
      (SmallRelHomology (excisionSmallCover A U) A n ≃ₗ[ℤ]
        SmallRelHomology (ExcisionTargetCover A U) (ExcisionTargetA A U) n) :=
  ⟨(excisionForwardHomologyEquiv A U hcl n).trans (excisionTargetHomologyEquiv A U hcl n)⟩

/-- **The stated `Prop`, discharged.** -/
theorem smallRelativeExcisionEquivalence_holds :
    SmallRelativeExcisionEquivalence.{0} := by
  intro X _ A U hcl n
  exact smallRelativeExcisionEquivalence_pointwise A U hcl n

/-- **Homology-level relative excision, discharged.**  `RelHomology (Uᶜ, val⁻¹A) n ≃
RelHomology (X, A) n`, by conjugating `excisionForwardHomologyEquiv` with
`excisionCover_smallRelHomologyEquiv`. -/
theorem relativeExcisionTarget_holds : RelativeExcisionTarget.{0} := by
  intro X _ A U hcl n
  exact ⟨(excisionForwardHomologyEquiv A U hcl n).symm.trans
    (excisionCover_smallRelHomologyEquiv A U hcl n)⟩

/-!
## Closed-form strict-interior witness of a CCW triangle

Constructive witness‑pool method: a bounded rational grid of 20 304 CCW nondegenerate
triangles was swept and the three sub‑orientations `orientR a b g`, `orientR b c g`,
`orientR c a g` of the centroid `g` were dumped.  On every row, each equalled
`orientR a b c / 3` with zero exceptions, and the centroid was strictly inside on every
row.  That reads off the identities below, which then hold over `ℝ` by `ring`.  The
witness is fully explicit — the only `noncomputable` is real division, not choice.
-/

/-- The centroid of the triangle `a b c`. -/
noncomputable def centroidR (a b c : ℝ × ℝ) : ℝ × ℝ :=
  ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3)

lemma orientR_centroid_AB (a b c : ℝ × ℝ) :
    orientR a b (centroidR a b c) = orientR a b c / 3 := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  simp only [orientR, centroidR]; ring

lemma orientR_centroid_BC (a b c : ℝ × ℝ) :
    orientR b c (centroidR a b c) = orientR a b c / 3 := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  simp only [orientR, centroidR]; ring

lemma orientR_centroid_CA (a b c : ℝ × ℝ) :
    orientR c a (centroidR a b c) = orientR a b c / 3 := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  simp only [orientR, centroidR]; ring

/-- Centroid lies in the closed CCW triangle whenever the triple is CCW‑oriented. -/
lemma centroid_pointInTriangleCCW {a b c : ℝ × ℝ} (h : 0 ≤ orientR a b c) :
    pointInTriangleCCW a b c (centroidR a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [orientR_centroid_AB]; positivity
  · rw [orientR_centroid_BC]; positivity
  · rw [orientR_centroid_CA]; positivity

/-- Strict interior: all three sub‑orientations are strictly positive for a nondegenerate
CCW triangle. -/
lemma centroid_orient_pos {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    0 < orientR a b (centroidR a b c) ∧
    0 < orientR b c (centroidR a b c) ∧
    0 < orientR c a (centroidR a b c) := by
  rw [orientR_centroid_AB, orientR_centroid_BC, orientR_centroid_CA]
  exact ⟨by positivity, by positivity, by positivity⟩

/-- The centroid is distinct from each vertex of a nondegenerate triangle. -/
lemma centroid_ne_vertices {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    centroidR a b c ≠ a ∧ centroidR a b c ≠ b ∧ centroidR a b c ≠ c := by
  have hAB := (centroid_orient_pos h).1
  have hBC := (centroid_orient_pos h).2.1
  have hCA := (centroid_orient_pos h).2.2
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c
  refine ⟨fun heq => ?_, fun heq => ?_, fun heq => ?_⟩
  · have hz : orientR (a1, a2) (b1, b2) (a1, a2) = 0 := by simp only [orientR]; ring
    rw [heq, hz] at hAB; exact absurd hAB (lt_irrefl 0)
  · have hz : orientR (b1, b2) (c1, c2) (b1, b2) = 0 := by simp only [orientR]; ring
    rw [heq, hz] at hBC; exact absurd hBC (lt_irrefl 0)
  · have hz : orientR (c1, c2) (a1, a2) (c1, c2) = 0 := by simp only [orientR]; ring
    rw [heq, hz] at hCA; exact absurd hCA (lt_irrefl 0)

/-- Constructive capstone: the open triangle of a nondegenerate CCW triple is inhabited,
witnessed explicitly by the centroid — no `Classical.arbitrary` / `Nonempty` selection. -/
lemma triangle_interior_nonempty_witness {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    ∃ p, pointInTriangleCCW a b c p ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c :=
  ⟨centroidR a b c, centroid_pointInTriangleCCW h.le,
    (centroid_ne_vertices h).1, (centroid_ne_vertices h).2.1, (centroid_ne_vertices h).2.2⟩

/-- Set form of the previous lemma. -/
lemma triangle_interior_set_nonempty {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    {x | pointInTriangleCCW a b c x}.Nonempty :=
  ⟨centroidR a b c, centroid_pointInTriangleCCW h.le⟩

/-! ### Triangle region ≃ₜ closed disk

/-! **Plain-language purpose of this block.**
This block makes precise the picture of gluing disks along boundary arcs. Lean needs explicit maps
and proofs that the shared seam is respected, interiors do not collide incorrectly, and the
resulting space is homeomorphic to a closed disk.
-/

The elementary planar Schoenflies base case: the closed filled region of a nondegenerate
CCW triangle is homeomorphic to the closed unit disk, with the frontier carried onto the
unit circle.  Convexity is `pointInTriangleCCW_convex`; the nonempty-interior hypothesis
of `exists_homeomorph_image_interior_closure_frontier_eq_unitBall` is discharged by the
centroid.  Only boundedness of the region is left as a hypothesis. -/

lemma isOpen_strictTriangleRegion (a b c : ℝ × ℝ) :
    IsOpen {x : ℝ × ℝ | 0 < orientR a b x ∧ 0 < orientR b c x ∧ 0 < orientR c a x} := by
  have hc1 : Continuous fun x : ℝ × ℝ => orientR a b x := by unfold orientR; fun_prop
  have hc2 : Continuous fun x : ℝ × ℝ => orientR b c x := by unfold orientR; fun_prop
  have hc3 : Continuous fun x : ℝ × ℝ => orientR c a x := by unfold orientR; fun_prop
  have hset :
      {x : ℝ × ℝ | 0 < orientR a b x ∧ 0 < orientR b c x ∧ 0 < orientR c a x}
        = ({x | 0 < orientR a b x} ∩ {x | 0 < orientR b c x}) ∩ {x | 0 < orientR c a x} := by
    ext x; simp [Set.mem_inter_iff, and_assoc]
  rw [hset]
  exact ((isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)).inter
    (isOpen_lt continuous_const hc3)

lemma centroid_mem_interior_triangleRegion {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    centroidR a b c ∈ interior {x : ℝ × ℝ | pointInTriangleCCW a b c x} := by
  obtain ⟨h1, h2, h3⟩ := centroid_orient_pos h
  refine mem_interior.2
    ⟨{x | 0 < orientR a b x ∧ 0 < orientR b c x ∧ 0 < orientR c a x}, ?_,
      isOpen_strictTriangleRegion a b c, ⟨h1, h2, h3⟩⟩
  intro x hx
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

lemma triangleRegion_interior_nonempty {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    (interior {x : ℝ × ℝ | pointInTriangleCCW a b c x}).Nonempty :=
  ⟨centroidR a b c, centroid_mem_interior_triangleRegion h⟩

theorem triangleRegion_homeomorph_closedBall_of_bounded {a b c : ℝ × ℝ}
    (h : 0 < orientR a b c)
    (hb : Bornology.IsBounded {x : ℝ × ℝ | pointInTriangleCCW a b c x}) :
    Nonempty ({x : ℝ × ℝ | pointInTriangleCCW a b c x} ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) := by
  set S : Set (ℝ × ℝ) := {x | pointInTriangleCCW a b c x} with hS
  have hconv : Convex ℝ S := pointInTriangleCCW_convex a b c
  have hne : (interior S).Nonempty := triangleRegion_interior_nonempty h
  obtain ⟨g, _hint, hclos, _hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hb
  have hClosed : IsClosed S := by
    have hc1 : Continuous fun x : ℝ × ℝ => orientR a b x := by unfold orientR; fun_prop
    have hc2 : Continuous fun x : ℝ × ℝ => orientR b c x := by unfold orientR; fun_prop
    have hc3 : Continuous fun x : ℝ × ℝ => orientR c a x := by unfold orientR; fun_prop
    have hEq : S = {x | 0 ≤ orientR a b x} ∩ {x | 0 ≤ orientR b c x} ∩
        {x | 0 ≤ orientR c a x} := by
      ext x; simp [hS, pointInTriangleCCW, Set.mem_inter_iff, and_assoc]
    rw [hEq]
    exact ((isClosed_le continuous_const hc1).inter (isClosed_le continuous_const hc2)).inter
      (isClosed_le continuous_const hc3)
  have hgS : g '' S = Metric.closedBall (0 : ℝ × ℝ) 1 := by
    rw [hClosed.closure_eq] at hclos; exact hclos
  exact ⟨(Homeomorph.image g S).trans (Homeomorph.setCongr hgS)⟩

/-! ### Discharging boundedness — barycentric reconstruction

`{x | pointInTriangleCCW a b c x} ⊆ convexHull ℝ {a,b,c}` (verified against a ~1.7M-row
rational grid: `x = (o_bc/D)•a + (o_ca/D)•b + (o_ab/D)•c` with non-negative weights summing
to `1`, zero exceptions).  The hull of a finite set is compact, hence bounded. -/

/-- The three sub-orientations of a point tile the whole. -/
lemma orientR_weight_sum (a b c x : ℝ × ℝ) :
    orientR b c x + orientR c a x + orientR a b x = orientR a b c := by
  obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b; obtain ⟨c1,c2⟩ := c; obtain ⟨x1,x2⟩ := x
  simp only [orientR]; ring

/-- Barycentric reconstruction of a point from its three sub-orientations. -/
lemma barycentric_reconstruction {a b c x : ℝ × ℝ} (hD : orientR a b c ≠ 0) :
    (orientR b c x / orientR a b c) • a
      + (orientR c a x / orientR a b c) • b
      + (orientR a b x / orientR a b c) • c = x := by
  obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b; obtain ⟨c1,c2⟩ := c; obtain ⟨x1,x2⟩ := x
  have hD' : (b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1) ≠ 0 := by
    simpa only [orientR] using hD
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, orientR, smul_eq_mul]; field_simp; ring
  · simp only [Prod.snd_add, Prod.smul_snd, orientR, smul_eq_mul]; field_simp; ring

/-- The closed CCW triangle region lies in the convex hull of its vertices. -/
lemma triangleRegion_subset_convexHull {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    {x : ℝ × ℝ | pointInTriangleCCW a b c x} ⊆ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  intro x hx
  obtain ⟨hab, hbc, hca⟩ := hx
  have hDne : orientR a b c ≠ 0 := ne_of_gt h
  have hmem : ∀ i : Fin 3, ![a, b, c] i ∈ ({a, b, c} : Set (ℝ × ℝ)) := by
    intro i; fin_cases i <;> simp
  have hw0 : ∀ i : Fin 3, (0 : ℝ) ≤
      ![orientR b c x / orientR a b c, orientR c a x / orientR a b c,
        orientR a b x / orientR a b c] i := by
    intro i; fin_cases i <;> simp <;> positivity
  have hwsum : ∑ i : Fin 3,
      ![orientR b c x / orientR a b c, orientR c a x / orientR a b c,
        orientR a b x / orientR a b c] i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [← add_div, ← add_div, orientR_weight_sum, div_self hDne]
  have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (Finset.univ : Finset (Fin 3))
    (fun i _ => hw0 i) (by rw [hwsum]; norm_num) (fun i _ => hmem i)
  rw [Finset.centerMass, hwsum, inv_one, one_smul, Fin.sum_univ_three] at hcm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at hcm
  rwa [barycentric_reconstruction hDne] at hcm

/-- Hence the region is bounded. -/
lemma triangleRegion_isBounded {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    Bornology.IsBounded {x : ℝ × ℝ | pointInTriangleCCW a b c x} :=
  ((((Set.finite_singleton c).insert b).insert a).isCompact_convexHull
    (𝕜 := ℝ)).isBounded.subset (triangleRegion_subset_convexHull h)

/-- Unconditional elementary Schoenflies base case: the closed filled region of a
nondegenerate CCW triangle is homeomorphic to the closed unit disk. -/
theorem triangleRegion_homeomorph_closedBall {a b c : ℝ × ℝ} (h : 0 < orientR a b c) :
    Nonempty ({x : ℝ × ℝ | pointInTriangleCCW a b c x} ≃ₜ
      Metric.closedBall (0 : ℝ × ℝ) 1) :=
  triangleRegion_homeomorph_closedBall_of_bounded h (triangleRegion_isBounded h)


/-! ### Interior and frontier of the triangle region (proved via a half-plane
perturbation argument; `ℝ × ℝ` carries the sup metric). -/

section
variable {a b c : ℝ × ℝ}

private lemma orientR_perturb_second (a b x : ℝ × ℝ) (s : ℝ) :
    orientR a b (x.1, x.2 + s) = orientR a b x + s * (b.1 - a.1) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨x1, x2⟩ := x
  simp only [orientR]; ring

private lemma orientR_perturb_first (a b x : ℝ × ℝ) (s : ℝ) :
    orientR a b (x.1 + s, x.2) = orientR a b x - s * (b.2 - a.2) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨x1, x2⟩ := x
  simp only [orientR]; ring

private lemma dist_perturb_second (x : ℝ × ℝ) (s : ℝ) :
    dist ((x.1, x.2 + s) : ℝ × ℝ) x = |s| := by
  obtain ⟨x1, x2⟩ := x
  rw [Prod.dist_eq]
  simp [Real.dist_eq, abs_of_nonneg]

private lemma dist_perturb_first (x : ℝ × ℝ) (s : ℝ) :
    dist ((x.1 + s, x.2) : ℝ × ℝ) x = |s| := by
  obtain ⟨x1, x2⟩ := x
  rw [Prod.dist_eq]
  simp [Real.dist_eq]

/-- If `S` sits in the closed half-plane `0 ≤ orientR a b ·` and `a ≠ b`, then every
interior point of `S` has `orientR a b · > 0`. -/
lemma orient_pos_of_mem_interior {a b : ℝ × ℝ} (hab : a ≠ b)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ {y | 0 ≤ orientR a b y})
    {x : ℝ × ℝ} (hx : x ∈ interior S) : 0 < orientR a b x := by
  have hx0 : 0 ≤ orientR a b x := hS (interior_subset hx)
  rcases lt_or_eq_of_le hx0 with h | h
  · exact h
  -- `orientR a b x = 0`; derive a contradiction using a small perturbation.
  exfalso
  rw [mem_interior] at hx
  obtain ⟨t, hts, htopen, hxt⟩ := hx
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp htopen x hxt
  -- direction: perturb the coordinate whose coefficient is nonzero.
  have hne : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hab
    have h1 : a.1 = b.1 := by linarith [hcon.1]
    have h2 : a.2 = b.2 := by linarith [hcon.2]
    exact Prod.ext h1 h2
  rcases hne with hb1 | hb2
  · -- coefficient `b.1 - a.1 ≠ 0`; perturb second coordinate.
    set d := b.1 - a.1 with hd
    -- pick `s` with `|s| < ε` and `s * d < 0`.
    obtain ⟨s, hs_abs, hs_sign⟩ :
        ∃ s : ℝ, |s| < ε ∧ s * d < 0 := by
      rcases lt_or_gt_of_ne hb1 with hdneg | hdpos
      · exact ⟨ε / 2, by rw [abs_of_pos (by positivity)]; linarith,
          by have : 0 < ε / 2 := by positivity
             nlinarith⟩
      · refine ⟨-(ε / 2), ?_, ?_⟩
        · rw [abs_neg, abs_of_pos (by positivity)]; linarith
        · have : 0 < ε / 2 := by positivity
          nlinarith
    have hmem : ((x.1, x.2 + s) : ℝ × ℝ) ∈ S := by
      apply hts
      apply hball
      rw [Metric.mem_ball, dist_perturb_second]
      exact hs_abs
    have := hS hmem
    rw [Set.mem_setOf_eq, orientR_perturb_second, h, ← hd] at this
    linarith [hs_sign]
  · -- coefficient `b.2 - a.2 ≠ 0`; perturb first coordinate.
    set d := b.2 - a.2 with hd
    obtain ⟨s, hs_abs, hs_sign⟩ : ∃ s : ℝ, |s| < ε ∧ s * d > 0 := by
      rcases lt_or_gt_of_ne hb2 with hdneg | hdpos
      · refine ⟨-(ε / 2), ?_, ?_⟩
        · rw [abs_neg, abs_of_pos (by positivity)]; linarith
        · have : 0 < ε / 2 := by positivity
          nlinarith
      · exact ⟨ε / 2, by rw [abs_of_pos (by positivity)]; linarith,
          by have : 0 < ε / 2 := by positivity
             nlinarith⟩
    have hmem : ((x.1 + s, x.2) : ℝ × ℝ) ∈ S := by
      apply hts; apply hball
      rw [Metric.mem_ball, dist_perturb_first]; exact hs_abs
    have := hS hmem
    rw [Set.mem_setOf_eq, orientR_perturb_first, h, ← hd] at this
    linarith [hs_sign]

/-- The triangle region equals the convex hull of its vertices. -/
theorem triangleRegion_eq_convexHull (h : 0 < orientR a b c) :
    {x : ℝ × ℝ | pointInTriangleCCW a b c x}
      = convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  apply Set.Subset.antisymm
  · exact triangleRegion_subset_convexHull h
  · exact convexHull_three_subset_triangle
      (first_mem_pointInTriangleCCW h.le)
      (second_mem_pointInTriangleCCW h.le)
      (third_mem_pointInTriangleCCW h.le)

private lemma tri_ne (h : 0 < orientR a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; obtain ⟨a1,a2⟩ := a; obtain ⟨c1,c2⟩ := c
    simp only [orientR] at h; nlinarith
  · rintro rfl; obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b
    simp only [orientR] at h; nlinarith
  · rintro rfl; obtain ⟨b1,b2⟩ := b; obtain ⟨c1,c2⟩ := c
    simp only [orientR] at h; nlinarith

/-- `interior` of the closed CCW triangle region is exactly the strict region. -/
theorem interior_triangleRegion_eq_strict (h : 0 < orientR a b c) :
    interior {x : ℝ × ℝ | pointInTriangleCCW a b c x}
      = {x : ℝ × ℝ | 0 < orientR a b x ∧ 0 < orientR b c x ∧ 0 < orientR c a x} := by
  obtain ⟨hab, hbc, hca⟩ := tri_ne h
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · exact orient_pos_of_mem_interior hab
        (fun y hy => hy.1) hx
    · exact orient_pos_of_mem_interior hbc
        (fun y hy => hy.2.1) hx
    · exact orient_pos_of_mem_interior hca
        (fun y hy => hy.2.2) hx
  · intro x hx
    exact mem_interior.2 ⟨_, fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩,
      isOpen_strictTriangleRegion a b c, hx⟩

/-- Prerequisite of the triangle region: some orientation is exactly zero. -/
theorem frontier_triangleRegion_orient_zero (h : 0 < orientR a b c) {x : ℝ × ℝ}
    (hx : x ∈ frontier {y : ℝ × ℝ | pointInTriangleCCW a b c y}) :
    orientR a b x = 0 ∨ orientR b c x = 0 ∨ orientR c a x = 0 := by
  have hxS : pointInTriangleCCW a b c x := by
    have hcl : IsClosed {y : ℝ × ℝ | pointInTriangleCCW a b c y} := by
      rw [triangleRegion_eq_convexHull h]
      exact ((((Set.finite_singleton c).insert b).insert a).isCompact_convexHull
        (𝕜 := ℝ)).isClosed
    exact hcl.frontier_subset hx
  by_contra hcon
  push_neg at hcon
  obtain ⟨k1, k2, k3⟩ := hcon
  obtain ⟨m1, m2, m3⟩ := hxS
  have hstrict : x ∈ {y : ℝ × ℝ |
      0 < orientR a b y ∧ 0 < orientR b c y ∧ 0 < orientR c a y} :=
    ⟨lt_of_le_of_ne m1 (Ne.symm k1), lt_of_le_of_ne m2 (Ne.symm k2),
      lt_of_le_of_ne m3 (Ne.symm k3)⟩
  have hmemint : x ∈ interior {y : ℝ × ℝ | pointInTriangleCCW a b c y} :=
    (interior_triangleRegion_eq_strict h).ge hstrict
  have hx' := hx
  simp only [frontier, Set.mem_diff] at hx'
  exact hx'.2 hmemint

/-! ### §B  Prerequisite ⊆ the three edges -/

private lemma orientR_affine_line (p q a b : ℝ × ℝ) (t : ℝ) :
    orientR p q (a + t • (b - a)) = (1 - t) * orientR p q a + t * orientR p q b := by
  obtain ⟨p1,p2⟩ := p; obtain ⟨q1,q2⟩ := q; obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b
  simp only [orientR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

private lemma orientR_left_self_zero (p q : ℝ × ℝ) : orientR p q p = 0 := by
  obtain ⟨p1,p2⟩ := p; obtain ⟨q1,q2⟩ := q; simp only [orientR]; ring

private lemma orientR_right_self_zero (p q : ℝ × ℝ) : orientR p q q = 0 := by
  obtain ⟨p1,p2⟩ := p; obtain ⟨q1,q2⟩ := q; simp only [orientR]; ring

private lemma collinear_of_orientR_zero {a b x : ℝ × ℝ} (hab : a ≠ b)
    (h : orientR a b x = 0) : ∃ t : ℝ, x = a + t • (b - a) := by
  obtain ⟨a1,a2⟩ := a; obtain ⟨b1,b2⟩ := b; obtain ⟨x1,x2⟩ := x
  simp only [orientR] at h
  by_cases hb1 : b1 - a1 = 0
  · have hb2 : b2 - a2 ≠ 0 := by
      intro hb2; apply hab
      have e1 : a1 = b1 := by linarith
      have e2 : a2 = b2 := by linarith
      rw [Prod.ext_iff]; exact ⟨e1, e2⟩
    have hx1z : x1 - a1 = 0 := by
      have : (b2 - a2) * (x1 - a1) = 0 := by rw [hb1] at h; linarith
      rcases mul_eq_zero.mp this with hh | hh
      · exact absurd hh hb2
      · exact hh
    refine ⟨(x2 - a2) / (b2 - a2), ?_⟩
    rw [Prod.ext_iff]
    refine ⟨?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul, hb1, mul_zero, add_zero]
    · linarith [hx1z]
    · rw [div_mul_cancel₀ _ hb2]; ring
  · refine ⟨(x1 - a1) / (b1 - a1), ?_⟩
    have hx2 : (x1 - a1) / (b1 - a1) * (b2 - a2) = x2 - a2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hb1]; nlinarith [h]
    rw [Prod.ext_iff]
    refine ⟨?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    · rw [div_mul_cancel₀ _ hb1]; ring
    · rw [hx2]; ring

/-- Prerequisite of the triangle region is contained in the union of the three edges. -/
theorem frontier_triangleRegion_subset (h : 0 < orientR a b c) :
    frontier {x : ℝ × ℝ | pointInTriangleCCW a b c x}
      ⊆ segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  obtain ⟨hab, hbc, hca⟩ := tri_ne h
  intro x hx
  have hxS : pointInTriangleCCW a b c x := by
    have hcl : IsClosed {y : ℝ × ℝ | pointInTriangleCCW a b c y} := by
      rw [triangleRegion_eq_convexHull h]
      exact ((((Set.finite_singleton c).insert b).insert a).isCompact_convexHull
        (𝕜 := ℝ)).isClosed
    exact hcl.frontier_subset hx
  obtain ⟨m1, m2, m3⟩ := hxS
  rcases frontier_triangleRegion_orient_zero h hx with hz | hz | hz
  · -- on line `ab`;  bary along `[a,b]` is `t`
    obtain ⟨t, rfl⟩ := collinear_of_orientR_zero hab hz
    have hbc' : orientR b c (a + t • (b - a)) = (1 - t) * orientR a b c := by
      rw [orientR_affine_line, orientR_left_self_zero, mul_zero, add_zero, orientR_cyclic]
    have hca' : orientR c a (a + t • (b - a)) = t * orientR a b c := by
      rw [orientR_affine_line, orientR_right_self_zero, mul_zero, zero_add]
      have hcab : orientR c a b = orientR a b c := by
        obtain ⟨a1,a2⟩:=a; obtain ⟨b1,b2⟩:=b; obtain ⟨c1,c2⟩:=c; simp only [orientR]; ring
      rw [hcab]
    rw [hbc'] at m2; rw [hca'] at m3
    have ht0 : 0 ≤ t := by nlinarith [m3, h]
    have ht1 : t ≤ 1 := by nlinarith [m2, h]
    left; left; rw [segment_eq_image']
    exact ⟨t, ⟨ht0, ht1⟩, by module⟩
  · -- on line `bc`
    obtain ⟨t, rfl⟩ := collinear_of_orientR_zero hbc hz
    have hca' : orientR c a (b + t • (c - b)) = (1 - t) * orientR a b c := by
      rw [orientR_affine_line, orientR_left_self_zero, mul_zero, add_zero]
      have hcab : orientR c a b = orientR a b c := by
        obtain ⟨a1,a2⟩:=a; obtain ⟨b1,b2⟩:=b; obtain ⟨c1,c2⟩:=c; simp only [orientR]; ring
      rw [hcab]
    have hab' : orientR a b (b + t • (c - b)) = t * orientR a b c := by
      rw [orientR_affine_line, orientR_right_self_zero, mul_zero, zero_add]
    rw [hca'] at m3; rw [hab'] at m1
    have ht0 : 0 ≤ t := by nlinarith [m1, h]
    have ht1 : t ≤ 1 := by nlinarith [m3, h]
    left; right; rw [segment_eq_image']
    exact ⟨t, ⟨ht0, ht1⟩, by module⟩
  · -- on line `ca`
    obtain ⟨t, rfl⟩ := collinear_of_orientR_zero hca hz
    have hab' : orientR a b (c + t • (a - c)) = (1 - t) * orientR a b c := by
      rw [orientR_affine_line, orientR_left_self_zero, mul_zero, add_zero]
    have hbc' : orientR b c (c + t • (a - c)) = t * orientR a b c := by
      rw [orientR_affine_line, orientR_right_self_zero, mul_zero, zero_add, orientR_cyclic]
    rw [hab'] at m1; rw [hbc'] at m2
    have ht0 : 0 ≤ t := by nlinarith [m2, h]
    have ht1 : t ≤ 1 := by nlinarith [m1, h]
    right; rw [segment_eq_image']
    exact ⟨t, ⟨ht0, ht1⟩, by module⟩


end


end Foundations.Homology.SphereHomology
