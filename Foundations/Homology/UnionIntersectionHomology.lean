import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance
import Foundations.Homology.BarycentricSubdivision
import Foundations.Homology.RelativeHomologyExcision

namespace Foundations.Homology.UnionIntersectionHomology
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.BarycentricSubdivision
open Foundations.Homology.RelativeHomologyExcision

variable {X : Type*} [TopologicalSpace X]

/-! ## JCT-5 — Mayer–Vietoris

/-! **Plain-language purpose of this block.**
Mayer–Vietoris is homological inclusion–exclusion. For X = U ∪ V, homology groups of U ∩ V, U, V,
and X are linked by an exact sequence. Exactness means: at every stage, precisely the elements
killed by the next map are those produced by the preceding map.
-/

Historical attribution: Walther Mayer obtained the Betti-number result in 1929 after discussions
with Leopold Vietoris; Vietoris proved the homology-group version in 1930.  The modern long exact
sequence packaging is the later standard formulation, notably in Eilenberg--Steenrod.

Small-chain Mayer–Vietoris, connecting classes, exactness, and comparison with ordinary homology.
-/

/-! ##  Mayer--Vietoris chain-level interface -/


lemma mvSmallChains_boundary {U V : Set X} {n : ℕ}
    {c : SingularChain (n + 1) X} (hc : c ∈ mvSmallChains U V (n + 1)) :
    chainBoundary (X := X) n c ∈ mvSmallChains U V n := by
  exact partial_mem_smallChains (U := pairCover U V) hc

/-!
This opens §5 without assuming excision: first prove the algebraic Mayer--Vietoris short
exact sequence on `mvSmallChains U V`; after §3 supplies sufficiently-small subdivision,
replace the small complex by the full singular complex for an open cover.  No Jordan
curve separation conclusion is assumed here.
-/


/-! ##  Mayer--Vietoris small-chain summand vocabulary -/


lemma chainsInSet_boundary {U : Set X} {n : ℕ} {c : SingularChain (n + 1) X}
    (hc : c ∈ chainsInSet U (n + 1)) :
    chainBoundary (X := X) n c ∈ chainsInSet U n := by
  exact partial_mem_smallChains (U := ({U} : Set (Set X))) hc



/-!
The next §5 algebraic target is the generatorwise decomposition
`mvSmallChains U V n = chainsInSet U n ⊔ chainsInSet V n` at the level needed for the
sum map.  Its proof is a finite-support partition using `smallSimplex_pairCover_iff`;
no excision or topology enters.  Once that is available, the kernel of addition is the
anti-diagonal copy of `chainsInSet (U ∩ V) n`, giving the Mayer--Vietoris short exact
sequence on the small complex.
-/


/-! #### §5: Mayer--Vietoris decomposition consequences -/

/-- Membership in the two-set small complex can be rewritten purely as membership in
the supremum of the two one-set chain submodules.  This is the form used by the
addition-map surjectivity proof. -/
lemma mem_mvSmallChains_iff_mem_sup {X : Type*} [TopologicalSpace X]
    {U V : Set X} {n : ℕ} {c : SingularChain n X} :
    c ∈ mvSmallChains U V n ↔ c ∈ chainsInSet U n ⊔ chainsInSet V n := by
  rw [mvSmallChains_eq_sup_chainsInSet]

/-- The intersection one-set complex maps into both summands of the two-set small
complex.  This is the domain of the anti-diagonal map in Mayer--Vietoris. -/
lemma chainsInSet_inter_le_left {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    chainsInSet (U ∩ V) n ≤ chainsInSet U n := by
  intro c hc
  exact smallChains_mono (by
    intro W hW
    simp only [Set.mem_singleton_iff] at hW
    subst W
    exact ⟨U, by simp, Set.inter_subset_left⟩) hc

lemma chainsInSet_inter_le_right {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    chainsInSet (U ∩ V) n ≤ chainsInSet V n := by
  intro c hc
  exact smallChains_mono (by
    intro W hW
    simp only [Set.mem_singleton_iff] at hW
    subst W
    exact ⟨V, by simp, Set.inter_subset_right⟩) hc

/-!
With `mvSmallChains_eq_sup_chainsInSet` and the two intersection inclusions above, the
remaining chain-level Mayer--Vietoris SES is the standard algebraic anti-diagonal/sum
sequence.  No excision input is used at this stage.
-/

/-! #### §5: concrete Mayer--Vietoris anti-diagonal and sum maps -/

/-- Addition of the two one-set small-chain summands, viewed first in the ambient
singular chain group. -/
noncomputable def mvSumAmbientMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (chainsInSet U n × chainsInSet V n) →ₗ[ℤ] SingularChain n X where
  toFun p := (p.1 : SingularChain n X) + (p.2 : SingularChain n X)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    abel
  map_smul' a p := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
      Submodule.coe_smul, smul_add]

/-- The intersection complex maps anti-diagonally into the two summands. -/
noncomputable def mvAntiDiagonalMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    chainsInSet (U ∩ V) n →ₗ[ℤ] (chainsInSet U n × chainsInSet V n) where
  toFun c :=
    (⟨(c : SingularChain n X), chainsInSet_inter_le_left U V n c.property⟩,
      ⟨-(c : SingularChain n X),
        Submodule.neg_mem _ (chainsInSet_inter_le_right U V n c.property)⟩)
  map_add' c d := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      show -((c : SingularChain n X) + d) = -(c : SingularChain n X) + -(d : SingularChain n X)
      abel
  map_smul' a c := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      simp

/-- The Mayer--Vietoris anti-diagonal is killed by addition. -/
lemma mvSumAmbientMap_comp_mvAntiDiagonalMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvSumAmbientMap U V n).comp (mvAntiDiagonalMap U V n) = 0 := by
  ext c σ
  simp [mvSumAmbientMap, mvAntiDiagonalMap]

/-- Addition of two one-set small chains lands in the two-set small complex. -/
lemma mvSumAmbientMap_mem {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (p : chainsInSet U n × chainsInSet V n) :
    mvSumAmbientMap U V n p ∈ mvSmallChains U V n := by
  rw [mvSmallChains_eq_sup_chainsInSet]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left p.1.property)
    (Submodule.mem_sup_right p.2.property)

/-!
This is the concrete chain-level core of the Mayer--Vietoris SES.  The next algebraic
step is to cod-restrict `mvSumAmbientMap` to `mvSmallChains` and identify its kernel with
the range of `mvAntiDiagonalMap`; `mvSmallChains_eq_sup_chainsInSet` supplies
surjectivity.
-/


/-! ### §5: support characterization and the full small-chain Mayer--Vietoris SES -/

/-- Ambient chains all of whose basis simplices are carried by `U`.  This support
presentation is equivalent to `chainsInSet`; unlike a raw span membership it can be
intersected coefficientwise. -/
noncomputable def chainsSupportedInSet {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) : Submodule ℤ (SingularChain n X) where
  carrier := {c | ∀ σ ∈ c.support, Set.range σ ⊆ U}
  zero_mem' := by simp
  add_mem' := by
    intro c d hc hd σ hσ
    by_cases hcs : σ ∈ c.support
    · exact hc σ hcs
    · have hds : σ ∈ d.support := by
        rw [Finsupp.mem_support_iff] at hσ ⊢
        rw [Finsupp.add_apply] at hσ
        have hc0 : c σ = 0 := Finsupp.notMem_support_iff.mp hcs
        rw [hc0, zero_add] at hσ
        exact hσ
      exact hd σ hds
  smul_mem' := by
    intro a c hc σ hσ
    have hcs : σ ∈ c.support := by
      rw [Finsupp.mem_support_iff] at hσ ⊢
      rw [Finsupp.smul_apply] at hσ
      intro hc0
      rw [hc0, smul_zero] at hσ
      exact hσ rfl
    exact hc σ hcs

lemma smallChainGenerator_mem_chainsSupportedInSet {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) {c : SingularChain n X}
    (hc : c ∈ smallChainGenerators ({U} : Set (Set X)) n) :
    c ∈ chainsSupportedInSet U n := by
  rcases hc with ⟨σ, hσ, rfl⟩
  have hU : Set.range σ ⊆ U := by
    rcases hσ with ⟨W, hWU, hsub⟩
    simp only [Set.mem_singleton_iff] at hWU
    simpa [hWU] using hsub
  intro τ hτ
  simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hτ
  by_cases hτσ : τ = σ
  · simpa [hτσ] using hU
  · simp [hτσ] at hτ

lemma chainsInSet_le_supported {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    chainsInSet U n ≤ chainsSupportedInSet U n := by
  unfold chainsInSet smallChains
  apply Submodule.span_le.2
  intro c hc
  exact smallChainGenerator_mem_chainsSupportedInSet U n hc

lemma chainsSupportedInSet_le_chainsInSet {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    chainsSupportedInSet U n ≤ chainsInSet U n := by
  classical
  intro c hc
  induction c using Finsupp.induction with
  | zero => exact Submodule.zero_mem _
  | @single_add σ coeff rest hnotmem hcoeff ih =>
      have hσU : Set.range σ ⊆ U := by
        apply hc σ
        rw [Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.single_eq_same,
          Finsupp.notMem_support_iff.mp hnotmem, add_zero]
        exact hcoeff
      have hsmall : SmallSimplex ({U} : Set (Set X)) σ :=
        ⟨U, by simp, hσU⟩
      have hsingle1 : Finsupp.single σ (1 : ℤ) ∈ chainsInSet U n :=
        small_single_mem ({U} : Set (Set X)) hsmall
      have hsingle : Finsupp.single σ coeff ∈ chainsInSet U n := by
        have heq : Finsupp.single σ coeff = coeff • Finsupp.single σ (1 : ℤ) := by
          simp [Finsupp.smul_single']
        rw [heq]
        exact Submodule.smul_mem _ coeff hsingle1
      apply Submodule.add_mem _ hsingle
      apply ih
      intro τ hτ
      exact hc τ (by
        have hne : τ ≠ σ := by
          intro heq
          subst heq
          exact hnotmem hτ
        rw [Finsupp.mem_support_iff] at hτ ⊢
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
        exact hτ)

lemma chainsInSet_eq_supported {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    chainsInSet U n = chainsSupportedInSet U n := by
  apply le_antisymm
  · exact chainsInSet_le_supported U n
  · exact chainsSupportedInSet_le_chainsInSet U n

lemma mem_chainsInSet_iff_support {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (c : SingularChain n X) :
    c ∈ chainsInSet U n ↔ ∀ σ ∈ c.support, Set.range σ ⊆ U := by
  rw [chainsInSet_eq_supported]
  rfl

lemma chainsInSet_inter_eq_inf {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    chainsInSet (U ∩ V) n = chainsInSet U n ⊓ chainsInSet V n := by
  ext c
  simp only [mem_chainsInSet_iff_support, Submodule.mem_inf]
  constructor
  · intro h
    constructor <;> intro σ hσ
    · exact fun x hx => (h σ hσ hx).1
    · exact fun x hx => (h σ hσ hx).2
  · rintro ⟨hU, hV⟩ σ hσ x hx
    exact ⟨hU σ hσ hx, hV σ hσ hx⟩

/-- Addition cod-restricted to the two-set small-chain complex. -/
noncomputable def mvSumMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (chainsInSet U n × chainsInSet V n) →ₗ[ℤ] mvSmallChains U V n where
  toFun p := ⟨mvSumAmbientMap U V n p, mvSumAmbientMap_mem U V n p⟩
  map_add' p q := by
    apply Subtype.ext
    simp [mvSumAmbientMap]
    abel
  map_smul' a p := by
    apply Subtype.ext
    simp [mvSumAmbientMap]

@[simp] lemma mvSumMap_coe {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (p : chainsInSet U n × chainsInSet V n) :
    ((mvSumMap U V n p : mvSmallChains U V n) : SingularChain n X) =
      (p.1 : SingularChain n X) + (p.2 : SingularChain n X) := rfl

lemma mvAntiDiagonalMap_injective {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    Function.Injective (mvAntiDiagonalMap U V n) := by
  intro c d h
  have hfst : (mvAntiDiagonalMap U V n c).1 = (mvAntiDiagonalMap U V n d).1 :=
    congrArg Prod.fst h
  exact Subtype.ext (congrArg (fun z : chainsInSet U n => (z : SingularChain n X)) hfst)

lemma mvSumMap_surjective {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    Function.Surjective (mvSumMap U V n) := by
  intro c
  have hc : (c : SingularChain n X) ∈ chainsInSet U n ⊔ chainsInSet V n := by
    rw [← mvSmallChains_eq_sup_chainsInSet]
    exact c.property
  rcases Submodule.mem_sup.mp hc with ⟨u, hu, v, hv, huv⟩
  let up : chainsInSet U n := ⟨u, hu⟩
  let vp : chainsInSet V n := ⟨v, hv⟩
  refine ⟨(up, vp), ?_⟩
  apply Subtype.ext
  simpa [mvSumMap, mvSumAmbientMap] using huv

lemma mvSumMap_kernel_pair_relation {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ)
    (p : chainsInSet U n × chainsInSet V n)
    (hp : mvSumMap U V n p = 0) :
    (p.1 : SingularChain n X) = -(p.2 : SingularChain n X) := by
  have h := congrArg (fun z : mvSmallChains U V n => (z : SingularChain n X)) hp
  simp only [mvSumMap_coe, Submodule.coe_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma mvSumMap_kernel_first_mem_inter {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ)
    (p : chainsInSet U n × chainsInSet V n)
    (hp : mvSumMap U V n p = 0) :
    (p.1 : SingularChain n X) ∈ chainsInSet (U ∩ V) n := by
  rw [chainsInSet_inter_eq_inf]
  refine ⟨p.1.property, ?_⟩
  have heq := mvSumMap_kernel_pair_relation U V n p hp
  have hvneg : -(p.2 : SingularChain n X) ∈ chainsInSet V n :=
    Submodule.neg_mem _ p.2.property
  simpa [heq] using hvneg

lemma ker_mvSumMap_le_range_mvAntiDiagonalMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    LinearMap.ker (mvSumMap U V n) ≤ LinearMap.range (mvAntiDiagonalMap U V n) := by
  intro p hp
  let c : chainsInSet (U ∩ V) n :=
    ⟨(p.1 : SingularChain n X), mvSumMap_kernel_first_mem_inter U V n p hp⟩
  refine ⟨c, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    have heq := mvSumMap_kernel_pair_relation U V n p hp
    have hneg : -(p.1 : SingularChain n X) = (p.2 : SingularChain n X) := by
      calc
        -(p.1 : SingularChain n X) = -(-(p.2 : SingularChain n X)) := congrArg Neg.neg heq
        _ = (p.2 : SingularChain n X) := neg_neg _
    exact hneg

lemma range_mvAntiDiagonalMap_le_ker_mvSumMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    LinearMap.range (mvAntiDiagonalMap U V n) ≤ LinearMap.ker (mvSumMap U V n) := by
  rintro p ⟨c, rfl⟩
  change mvSumMap U V n (mvAntiDiagonalMap U V n c) = 0
  apply Subtype.ext
  simp [mvSumMap, mvSumAmbientMap, mvAntiDiagonalMap]

lemma ker_mvSumMap_eq_range_mvAntiDiagonalMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    LinearMap.ker (mvSumMap U V n) = LinearMap.range (mvAntiDiagonalMap U V n) := by
  apply le_antisymm
  · exact ker_mvSumMap_le_range_mvAntiDiagonalMap U V n
  · exact range_mvAntiDiagonalMap_le_ker_mvSumMap U V n

/-- SingularChain-level Mayer--Vietoris short exactness on the two-set small complex, packaged
without relying on a library `ShortExact` wrapper. -/
theorem mvSmallChains_shortExact {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    Function.Injective (mvAntiDiagonalMap U V n) ∧
      LinearMap.ker (mvSumMap U V n) = LinearMap.range (mvAntiDiagonalMap U V n) ∧
      Function.Surjective (mvSumMap U V n) := by
  exact ⟨mvAntiDiagonalMap_injective U V n,
    ker_mvSumMap_eq_range_mvAntiDiagonalMap U V n,
    mvSumMap_surjective U V n⟩


/-! ### §5: promote the small-chain SES to a short exact sequence of chain complexes -/

noncomputable def chainsInSetBoundary {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) : chainsInSet U (n + 1) →ₗ[ℤ] chainsInSet U n where
  toFun c := ⟨chainBoundary (X := X) n c, chainsInSet_boundary c.property⟩
  map_add' c d := by
    apply Subtype.ext
    simp
  map_smul' a c := by
    apply Subtype.ext
    simp

noncomputable def mvSmallBoundary {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : mvSmallChains U V (n + 1) →ₗ[ℤ] mvSmallChains U V n where
  toFun c := ⟨chainBoundary (X := X) n c, mvSmallChains_boundary c.property⟩
  map_add' c d := by
    apply Subtype.ext
    simp
  map_smul' a c := by
    apply Subtype.ext
    simp

noncomputable def mvPairBoundary {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (chainsInSet U (n + 1) × chainsInSet V (n + 1)) →ₗ[ℤ]
      (chainsInSet U n × chainsInSet V n) where
  toFun p := (chainsInSetBoundary U n p.1, chainsInSetBoundary V n p.2)
  map_add' p q := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [chainsInSetBoundary, map_add]
  map_smul' a p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [chainsInSetBoundary, map_smul]

lemma mvAntiDiagonal_boundary_commutes {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvPairBoundary U V n).comp (mvAntiDiagonalMap U V (n + 1)) =
      (mvAntiDiagonalMap U V n).comp (chainsInSetBoundary (U ∩ V) n) := by
  apply LinearMap.ext
  intro c
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [mvPairBoundary, mvAntiDiagonalMap, chainsInSetBoundary]

lemma mvSum_boundary_commutes {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvSmallBoundary U V n).comp (mvSumMap U V (n + 1)) =
      (mvSumMap U V n).comp (mvPairBoundary U V n) := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  apply Subtype.ext
  simp [mvSmallBoundary, mvSumMap, mvSumAmbientMap, mvPairBoundary,
    chainsInSetBoundary, map_add]

lemma chainsInSetBoundary_boundary {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    (chainsInSetBoundary U n).comp (chainsInSetBoundary U (n + 1)) = 0 := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  have hbb := LinearMap.congr_fun (chainBoundary_comp_chainBoundary (X := X) n) (c : SingularChain (n + 2) X)
  simpa [chainsInSetBoundary, LinearMap.comp_apply] using hbb

lemma mvSmallBoundary_boundary {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvSmallBoundary U V n).comp (mvSmallBoundary U V (n + 1)) = 0 := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  have hbb := LinearMap.congr_fun (chainBoundary_comp_chainBoundary (X := X) n) (c : SingularChain (n + 2) X)
  simpa [mvSmallBoundary, LinearMap.comp_apply] using hbb

/-- The degreewise short exact sequence plus boundary compatibility, i.e. the complete
chain-complex input needed for the Mayer--Vietoris connecting-map construction. -/
theorem mvSmallChains_chainSES {X : Type*} [TopologicalSpace X]
    (U V : Set X) :
    (∀ n, Function.Injective (mvAntiDiagonalMap U V n)) ∧
    (∀ n, LinearMap.ker (mvSumMap U V n) = LinearMap.range (mvAntiDiagonalMap U V n)) ∧
    (∀ n, Function.Surjective (mvSumMap U V n)) ∧
    (∀ n, (mvPairBoundary U V n).comp (mvAntiDiagonalMap U V (n + 1)) =
      (mvAntiDiagonalMap U V n).comp (chainsInSetBoundary (U ∩ V) n)) ∧
    (∀ n, (mvSmallBoundary U V n).comp (mvSumMap U V (n + 1)) =
      (mvSumMap U V n).comp (mvPairBoundary U V n)) := by
  exact ⟨fun n => mvAntiDiagonalMap_injective U V n,
    fun n => ker_mvSumMap_eq_range_mvAntiDiagonalMap U V n,
    fun n => mvSumMap_surjective U V n,
    fun n => mvAntiDiagonal_boundary_commutes U V n,
    fun n => mvSum_boundary_commutes U V n⟩


/-! ### §5b: homology objects of the one-set and two-set small complexes -/

noncomputable def chainsInSetCycles {X : Type*} [TopologicalSpace X]
    (U : Set X) : (n : ℕ) → Submodule ℤ (chainsInSet U n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (chainsInSetBoundary U n)

noncomputable def chainsInSetBoundaries {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) : Submodule ℤ (chainsInSet U n) :=
  LinearMap.range (chainsInSetBoundary U n)

abbrev ChainsInSetHomology {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) : Type _ :=
  (chainsInSetCycles U n : Submodule ℤ (chainsInSet U n)) ⧸
    (chainsInSetBoundaries U n).comap (chainsInSetCycles U n).subtype

noncomputable def mvSmallCycles {X : Type*} [TopologicalSpace X]
    (U V : Set X) : (n : ℕ) → Submodule ℤ (mvSmallChains U V n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (mvSmallBoundary U V n)

noncomputable def mvSmallBoundaries {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Submodule ℤ (mvSmallChains U V n) :=
  LinearMap.range (mvSmallBoundary U V n)

abbrev MayerVietorisSmallHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Type _ :=
  (mvSmallCycles U V n : Submodule ℤ (mvSmallChains U V n)) ⧸
    (mvSmallBoundaries U V n).comap (mvSmallCycles U V n).subtype

lemma chainsInSetBoundaries_le_cycles {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    (chainsInSetBoundaries U n).comap (chainsInSetCycles U n).subtype ≤
      (chainsInSetCycles U n).comap (chainsInSetCycles U n).subtype := by
  intro c hc
  exact c.property

lemma chainsInSet_boundary_mem_cycles {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (c : chainsInSet U (n + 1)) :
    chainsInSetBoundary U n c ∈ chainsInSetCycles U n := by
  cases n with
  | zero => trivial
  | succ n =>
      change chainsInSetBoundary U n (chainsInSetBoundary U (n + 1) c) = 0
      have h := LinearMap.congr_fun (chainsInSetBoundary_boundary U n) c
      simpa [LinearMap.comp_apply] using h

lemma mvSmall_boundary_mem_cycles {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (c : mvSmallChains U V (n + 1)) :
    mvSmallBoundary U V n c ∈ mvSmallCycles U V n := by
  cases n with
  | zero => trivial
  | succ n =>
      change mvSmallBoundary U V n (mvSmallBoundary U V (n + 1) c) = 0
      have h := LinearMap.congr_fun (mvSmallBoundary_boundary U V n) c
      simpa [LinearMap.comp_apply] using h

/-!
The next §5 step can now be attacked at the quotient level in the same style as §4:
construct the connecting class from a two-set small cycle by choosing a preimage under
`mvSumMap`, taking its pair-boundary, using `ker mvSum = range antiDiagonal`, and lifting
the resulting intersection cycle.  All three ingredients are present in
`mvSmallChains_chainSES`; no excision or full-chain small-simplices theorem is needed for
that algebraic connecting map.
-/


/-! ### §5c: Mayer--Vietoris connecting-class representative machinery -/

lemma mvPairBoundary_boundary {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvPairBoundary U V n).comp (mvPairBoundary U V (n + 1)) = 0 := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  apply Prod.ext
  · apply Subtype.ext
    have h := LinearMap.congr_fun (chainsInSetBoundary_boundary U n) u
    simpa [mvPairBoundary, LinearMap.comp_apply] using h
  · apply Subtype.ext
    have h := LinearMap.congr_fun (chainsInSetBoundary_boundary V n) v
    simpa [mvPairBoundary, LinearMap.comp_apply] using h

noncomputable def mvCyclePreimage {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1)) :
    chainsInSet U (n + 1) × chainsInSet V (n + 1) :=
  Classical.choose (mvSumMap_surjective U V (n + 1) (q : mvSmallChains U V (n + 1)))

lemma mvCyclePreimage_spec {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1)) :
    mvSumMap U V (n + 1) (mvCyclePreimage U V n q) = q :=
  Classical.choose_spec (mvSumMap_surjective U V (n + 1)
    (q : mvSmallChains U V (n + 1)))

lemma mvCyclePreimage_boundary_mem_kernel {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1)) :
    mvPairBoundary U V n (mvCyclePreimage U V n q) ∈
      LinearMap.ker (mvSumMap U V n) := by
  change mvSumMap U V n (mvPairBoundary U V n (mvCyclePreimage U V n q)) = 0
  have hcomm := LinearMap.congr_fun (mvSum_boundary_commutes U V n)
    (mvCyclePreimage U V n q)
  simp only [LinearMap.comp_apply] at hcomm
  rw [← hcomm, mvCyclePreimage_spec]
  exact q.property

noncomputable def mvConnectingIntersectionChain {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1)) :
    chainsInSet (U ∩ V) n :=
  Classical.choose ((show mvPairBoundary U V n (mvCyclePreimage U V n q) ∈
      LinearMap.range (mvAntiDiagonalMap U V n) by
    rw [← ker_mvSumMap_eq_range_mvAntiDiagonalMap U V n]
    exact mvCyclePreimage_boundary_mem_kernel U V n q))

lemma mvConnectingIntersectionChain_spec {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1)) :
    mvAntiDiagonalMap U V n (mvConnectingIntersectionChain U V n q) =
      mvPairBoundary U V n (mvCyclePreimage U V n q) :=
  Classical.choose_spec ((show mvPairBoundary U V n (mvCyclePreimage U V n q) ∈
      LinearMap.range (mvAntiDiagonalMap U V n) by
    rw [← ker_mvSumMap_eq_range_mvAntiDiagonalMap U V n]
    exact mvCyclePreimage_boundary_mem_kernel U V n q))

lemma mvConnectingIntersectionChain_mem_cycles {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1)) :
    mvConnectingIntersectionChain U V n q ∈ chainsInSetCycles (U ∩ V) n := by
  cases n with
  | zero => trivial
  | succ n =>
      change chainsInSetBoundary (U ∩ V) n (mvConnectingIntersectionChain U V (n + 1) q) = 0
      apply mvAntiDiagonalMap_injective U V n
      have hcomm := LinearMap.congr_fun (mvAntiDiagonal_boundary_commutes U V n)
        (mvConnectingIntersectionChain U V (n + 1) q)
      simp only [LinearMap.comp_apply] at hcomm
      rw [← hcomm, mvConnectingIntersectionChain_spec]
      have hbb := LinearMap.congr_fun (mvPairBoundary_boundary U V n)
        (mvCyclePreimage U V (n + 1) q)
      simpa [LinearMap.comp_apply] using hbb

noncomputable def chainsInSetHomologyClass {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (c : chainsInSet U n)
    (hc : c ∈ chainsInSetCycles U n) : ChainsInSetHomology U n :=
  Submodule.Quotient.mk ⟨c, hc⟩

noncomputable def mvConnectingClass {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1)) :
    ChainsInSetHomology (U ∩ V) n :=
  chainsInSetHomologyClass (U ∩ V) n (mvConnectingIntersectionChain U V n q)
    (mvConnectingIntersectionChain_mem_cycles U V n q)

/-!
The remaining §5 algebra is now the same quotient-independence problem already solved for
the pair in §4: prove `mvConnectingClass` is additive/scalar and kills
`mvSmallBoundaries`, then descend it through `MayerVietorisSmallHomology`.  The representative
construction itself no longer depends on excision or on the §3 metric theorem.
-/

/-! ### §5d: arbitrary-lift comparison for the Mayer--Vietoris connecting class -/

lemma mvIntersectionLift_mem_cycles_of_spec {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1))
    (p : chainsInSet U (n + 1) × chainsInSet V (n + 1))
    (d : chainsInSet (U ∩ V) n)
    (hp : mvSumMap U V (n + 1) p = q)
    (hd : mvAntiDiagonalMap U V n d = mvPairBoundary U V n p) :
    d ∈ chainsInSetCycles (U ∩ V) n := by
  cases n with
  | zero => trivial
  | succ n =>
      change chainsInSetBoundary (U ∩ V) n d = 0
      apply mvAntiDiagonalMap_injective U V n
      have hcomm := LinearMap.congr_fun (mvAntiDiagonal_boundary_commutes U V n) d
      simp only [LinearMap.comp_apply] at hcomm
      have hbb := LinearMap.congr_fun (mvPairBoundary_boundary U V n) p
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
      rw [← hcomm, hd, hbb, map_zero]

lemma mvConnectingClass_eq_of_preimage_lift {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1))
    (p : chainsInSet U (n + 1) × chainsInSet V (n + 1))
    (d : chainsInSet (U ∩ V) n)
    (hp : mvSumMap U V (n + 1) p = q)
    (hd : mvAntiDiagonalMap U V n d = mvPairBoundary U V n p) :
    mvConnectingClass U V n q =
      chainsInSetHomologyClass (U ∩ V) n d
        (mvIntersectionLift_mem_cycles_of_spec U V n q p d hp hd) := by
  unfold mvConnectingClass chainsInSetHomologyClass
  apply (Submodule.Quotient.eq _).2
  change mvConnectingIntersectionChain U V n q - d ∈ chainsInSetBoundaries (U ∩ V) n
  let p0 := mvCyclePreimage U V n q
  have hker : p0 - p ∈ LinearMap.ker (mvSumMap U V (n + 1)) := by
    change mvSumMap U V (n + 1) (p0 - p) = 0
    rw [map_sub, mvCyclePreimage_spec, hp, sub_self]
  have hrange : p0 - p ∈ LinearMap.range (mvAntiDiagonalMap U V (n + 1)) := by
    rw [← ker_mvSumMap_eq_range_mvAntiDiagonalMap U V (n + 1)]
    exact hker
  rcases hrange with ⟨e, he⟩
  refine ⟨e, ?_⟩
  apply mvAntiDiagonalMap_injective U V n
  have hcomm := LinearMap.congr_fun (mvAntiDiagonal_boundary_commutes U V n) e
  simp only [LinearMap.comp_apply] at hcomm
  calc
    mvAntiDiagonalMap U V n
        (chainsInSetBoundary (U ∩ V) n e) =
        mvPairBoundary U V n (mvAntiDiagonalMap U V (n + 1) e) := hcomm.symm
    _ = mvPairBoundary U V n (p0 - p) := by rw [he]
    _ = mvPairBoundary U V n p0 - mvPairBoundary U V n p := by rw [map_sub]
    _ = mvAntiDiagonalMap U V n (mvConnectingIntersectionChain U V n q) -
        mvAntiDiagonalMap U V n d := by
          rw [mvConnectingIntersectionChain_spec, hd]
    _ = mvAntiDiagonalMap U V n (mvConnectingIntersectionChain U V n q - d) := by
          rw [map_sub]

lemma mvConnectingClass_zero {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    mvConnectingClass U V n (0 : mvSmallCycles U V (n + 1)) = 0 := by
  let p : chainsInSet U (n + 1) × chainsInSet V (n + 1) := 0
  let d : chainsInSet (U ∩ V) n := 0
  have hp : mvSumMap U V (n + 1) p = (0 : mvSmallCycles U V (n + 1)) := by
    simp [p]
  have hd : mvAntiDiagonalMap U V n d = mvPairBoundary U V n p := by
    simp [p, d]
  rw [mvConnectingClass_eq_of_preimage_lift U V n _ p d hp hd]
  rfl

lemma mvConnectingClass_add {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q r : mvSmallCycles U V (n + 1)) :
    mvConnectingClass U V n (q + r) =
      mvConnectingClass U V n q + mvConnectingClass U V n r := by
  let p := mvCyclePreimage U V n q + mvCyclePreimage U V n r
  let d := mvConnectingIntersectionChain U V n q + mvConnectingIntersectionChain U V n r
  have hp : mvSumMap U V (n + 1) p = q + r := by
    simp only [p, map_add, mvCyclePreimage_spec]
  have hd : mvAntiDiagonalMap U V n d = mvPairBoundary U V n p := by
    simp only [d, p, map_add, mvConnectingIntersectionChain_spec]
  rw [mvConnectingClass_eq_of_preimage_lift U V n (q + r) p d hp hd]
  unfold mvConnectingClass chainsInSetHomologyClass
  rfl

lemma mvConnectingClass_smul {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (a : ℤ) (q : mvSmallCycles U V (n + 1)) :
    mvConnectingClass U V n (a • q) = a • mvConnectingClass U V n q := by
  let p := a • mvCyclePreimage U V n q
  let d := a • mvConnectingIntersectionChain U V n q
  have hp : mvSumMap U V (n + 1) p = a • q := by
    simp only [p, map_smul, mvCyclePreimage_spec]
  have hd : mvAntiDiagonalMap U V n d = mvPairBoundary U V n p := by
    simp only [d, p, map_smul, mvConnectingIntersectionChain_spec]
  rw [mvConnectingClass_eq_of_preimage_lift U V n (a • q) p d hp hd]
  unfold mvConnectingClass chainsInSetHomologyClass
  rfl

noncomputable def mvConnectingCycleMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    mvSmallCycles U V (n + 1) →ₗ[ℤ] ChainsInSetHomology (U ∩ V) n where
  toFun := mvConnectingClass U V n
  map_add' := mvConnectingClass_add U V n
  map_smul' := mvConnectingClass_smul U V n

@[simp] lemma mvConnectingCycleMap_apply {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1)) :
    mvConnectingCycleMap U V n q = mvConnectingClass U V n q := rfl

lemma mvConnectingCycleMap_boundary {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvSmallBoundaries U V (n + 1)).comap (mvSmallCycles U V (n + 1)).subtype ≤
      LinearMap.ker (mvConnectingCycleMap U V n) := by
  intro q hq
  change mvConnectingClass U V n q = 0
  rcases hq with ⟨r, hr⟩
  rcases mvSumMap_surjective U V (n + 2) r with ⟨p, hp⟩
  let p' := mvPairBoundary U V (n + 1) p
  let d : chainsInSet (U ∩ V) n := 0
  have hp' : mvSumMap U V (n + 1) p' = q := by
    apply Subtype.ext
    have hcomm := LinearMap.congr_fun (mvSum_boundary_commutes U V (n + 1)) p
    simp only [LinearMap.comp_apply] at hcomm
    have hhp := congrArg (mvSmallBoundary U V (n + 1)) hp
    exact congrArg Subtype.val (hcomm.symm.trans (hhp.trans hr))
  have hd : mvAntiDiagonalMap U V n d = mvPairBoundary U V n p' := by
    simp only [d, map_zero]
    have hbb := LinearMap.congr_fun (mvPairBoundary_boundary U V n) p
    simpa only [p', LinearMap.comp_apply, LinearMap.zero_apply] using hbb.symm
  rw [mvConnectingClass_eq_of_preimage_lift U V n q p' d hp' hd]
  rfl

noncomputable def mvConnectingHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    MayerVietorisSmallHomology U V (n + 1) →ₗ[ℤ] ChainsInSetHomology (U ∩ V) n :=
  ((mvSmallBoundaries U V (n + 1)).comap (mvSmallCycles U V (n + 1)).subtype).liftQ
    (mvConnectingCycleMap U V n)
    (mvConnectingCycleMap_boundary U V n)

@[simp] lemma mvConnectingHomology_mk {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1)) :
    mvConnectingHomology U V n (Submodule.Quotient.mk q) = mvConnectingClass U V n q := by
  rfl


/-! ### §5: complete homology-level maps for the small Mayer--Vietoris SES -/

noncomputable def mvPairCycles {X : Type*} [TopologicalSpace X]
    (U V : Set X) : (n : ℕ) → Submodule ℤ (chainsInSet U n × chainsInSet V n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (mvPairBoundary U V n)

noncomputable def mvPairBoundaries {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Submodule ℤ (chainsInSet U n × chainsInSet V n) :=
  LinearMap.range (mvPairBoundary U V n)

abbrev MayerVietorisPairHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : Type _ :=
  (mvPairCycles U V n : Submodule ℤ (chainsInSet U n × chainsInSet V n)) ⧸
    (mvPairBoundaries U V n).comap (mvPairCycles U V n).subtype

lemma mvPair_boundary_mem_cycles {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (p : chainsInSet U (n + 1) × chainsInSet V (n + 1)) :
    mvPairBoundary U V n p ∈ mvPairCycles U V n := by
  cases n with
  | zero => trivial
  | succ n =>
      change mvPairBoundary U V n (mvPairBoundary U V (n + 1) p) = 0
      have h := LinearMap.congr_fun (mvPairBoundary_boundary U V n) p
      simpa [LinearMap.comp_apply] using h

noncomputable def mvAntiDiagonalCycleMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    chainsInSetCycles (U ∩ V) n →ₗ[ℤ] mvPairCycles U V n :=
  ((mvAntiDiagonalMap U V n).comp (chainsInSetCycles (U ∩ V) n).subtype).codRestrict
    (mvPairCycles U V n) (fun c => by
      cases n with
      | zero => trivial
      | succ n =>
          change mvPairBoundary U V n
            (mvAntiDiagonalMap U V (n + 1) ((chainsInSetCycles (U ∩ V) (n + 1)).subtype c)) = 0
          have hcomm := LinearMap.congr_fun (mvAntiDiagonal_boundary_commutes U V n)
            ((chainsInSetCycles (U ∩ V) (n + 1)).subtype c)
          simp only [LinearMap.comp_apply] at hcomm
          have hc : chainsInSetBoundary (U ∩ V) n c = 0 := c.property
          rw [hcomm]
          apply congrArg (mvAntiDiagonalMap U V n) at hc
          simpa [map_zero] using hc)

noncomputable def mvSumCycleMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    mvPairCycles U V n →ₗ[ℤ] mvSmallCycles U V n :=
  ((mvSumMap U V n).comp (mvPairCycles U V n).subtype).codRestrict
    (mvSmallCycles U V n) (fun p => by
      cases n with
      | zero => trivial
      | succ n =>
          change mvSmallBoundary U V n
            (mvSumMap U V (n + 1) ((mvPairCycles U V (n + 1)).subtype p)) = 0
          have hcomm := LinearMap.congr_fun (mvSum_boundary_commutes U V n)
            ((mvPairCycles U V (n + 1)).subtype p)
          simp only [LinearMap.comp_apply] at hcomm
          have hp : mvPairBoundary U V n p = 0 := p.property
          rw [hcomm]
          apply congrArg (mvSumMap U V n) at hp
          simpa [map_zero] using hp)

/-- Quotient projection after the anti-diagonal cycle map.  This is the map that really
kills intersection boundaries; the raw cycle map is not expected to do so. -/
noncomputable def mvAntiDiagonalClassMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    chainsInSetCycles (U ∩ V) n →ₗ[ℤ] MayerVietorisPairHomology U V n :=
  ((mvPairBoundaries U V n).comap (mvPairCycles U V n).subtype).mkQ.comp
    (mvAntiDiagonalCycleMap U V n)

/-- Quotient projection after the sum cycle map. -/
noncomputable def mvSumClassMap {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    mvPairCycles U V n →ₗ[ℤ] MayerVietorisSmallHomology U V n :=
  ((mvSmallBoundaries U V n).comap (mvSmallCycles U V n).subtype).mkQ.comp
    (mvSumCycleMap U V n)

lemma mvAntiDiagonalClassMap_boundary {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (chainsInSetBoundaries (U ∩ V) n).comap (chainsInSetCycles (U ∩ V) n).subtype ≤
      LinearMap.ker (mvAntiDiagonalClassMap U V n) := by
  intro c hc
  unfold mvAntiDiagonalClassMap
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.mk_eq_zero]
  change mvAntiDiagonalMap U V n c ∈ mvPairBoundaries U V n
  rcases hc with ⟨d, hd⟩
  have hcomm := LinearMap.congr_fun (mvAntiDiagonal_boundary_commutes U V n) d
  simp only [LinearMap.comp_apply] at hcomm
  refine ⟨mvAntiDiagonalMap U V (n + 1) d, ?_⟩
  rw [hcomm, hd]
  rfl

lemma mvSumClassMap_boundary {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvPairBoundaries U V n).comap (mvPairCycles U V n).subtype ≤
      LinearMap.ker (mvSumClassMap U V n) := by
  intro p hp
  unfold mvSumClassMap
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.mk_eq_zero]
  change mvSumMap U V n p ∈ mvSmallBoundaries U V n
  rcases hp with ⟨q, hq⟩
  have hcomm := LinearMap.congr_fun (mvSum_boundary_commutes U V n) q
  simp only [LinearMap.comp_apply] at hcomm
  refine ⟨mvSumMap U V (n + 1) q, ?_⟩
  rw [hcomm, hq]
  rfl

noncomputable def mvAntiDiagonalHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    ChainsInSetHomology (U ∩ V) n →ₗ[ℤ] MayerVietorisPairHomology U V n :=
  ((chainsInSetBoundaries (U ∩ V) n).comap (chainsInSetCycles (U ∩ V) n).subtype).liftQ
    (mvAntiDiagonalClassMap U V n) (mvAntiDiagonalClassMap_boundary U V n)

noncomputable def mvSumHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    MayerVietorisPairHomology U V n →ₗ[ℤ] MayerVietorisSmallHomology U V n :=
  ((mvPairBoundaries U V n).comap (mvPairCycles U V n).subtype).liftQ
    (mvSumClassMap U V n) (mvSumClassMap_boundary U V n)

@[simp] lemma mvAntiDiagonalHomology_mk {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (c : chainsInSetCycles (U ∩ V) n) :
    mvAntiDiagonalHomology U V n (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (mvAntiDiagonalCycleMap U V n c) := by
  rfl

@[simp] lemma mvSumHomology_mk {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (p : mvPairCycles U V n) :
    mvSumHomology U V n (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (mvSumCycleMap U V n p) := by
  rfl

/-- The first consecutive Mayer--Vietoris composite is zero on homology. -/
lemma mvSumHomology_comp_mvAntiDiagonalHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvSumHomology U V n).comp (mvAntiDiagonalHomology U V n) = 0 := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro c
  rw [LinearMap.comp_apply, mvAntiDiagonalHomology_mk, mvSumHomology_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hz : mvSumCycleMap U V n (mvAntiDiagonalCycleMap U V n c) = 0 := by
    apply Subtype.ext
    have h := LinearMap.congr_fun (mvSumAmbientMap_comp_mvAntiDiagonalMap U V n) c
    simpa [mvSumCycleMap, mvAntiDiagonalCycleMap, mvSumMap, mvAntiDiagonalMap] using h
  rw [hz]
  exact Submodule.zero_mem _

/-- The connecting map kills classes in the image of the sum map. -/
lemma mvConnectingHomology_comp_mvSumHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvConnectingHomology U V n).comp (mvSumHomology U V (n + 1)) = 0 := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro p
  rw [LinearMap.comp_apply, mvSumHomology_mk, mvConnectingHomology_mk]
  change mvConnectingClass U V n (mvSumCycleMap U V (n + 1) p) = 0
  let pair : chainsInSet U (n + 1) × chainsInSet V (n + 1) := p
  let d : chainsInSet (U ∩ V) n := 0
  have hp : mvSumMap U V (n + 1) pair = mvSumCycleMap U V (n + 1) p := by rfl
  have hd : mvAntiDiagonalMap U V n d = mvPairBoundary U V n pair := by
    simp only [d, map_zero]
    have hpcyc : mvPairBoundary U V n p = 0 := p.property
    exact hpcyc.symm
  rw [mvConnectingClass_eq_of_preimage_lift U V n _ pair d hp hd]
  rfl

/-- The next consecutive Mayer--Vietoris composite is zero. -/
lemma mvAntiDiagonalHomology_comp_mvConnectingHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvAntiDiagonalHomology U V n).comp (mvConnectingHomology U V n) = 0 := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro q
  rw [LinearMap.comp_apply, mvConnectingHomology_mk]
  unfold mvConnectingClass chainsInSetHomologyClass
  rw [mvAntiDiagonalHomology_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change mvAntiDiagonalMap U V n (mvConnectingIntersectionChain U V n q) ∈
    mvPairBoundaries U V n
  exact ⟨mvCyclePreimage U V n q, (mvConnectingIntersectionChain_spec U V n q).symm⟩

/-- The homology-level small Mayer--Vietoris sequence now has all three maps and all
three consecutive composites.  Exactness of the three terms is the remaining quotient
lifting argument, with no further chain-complex construction required. -/
theorem mvSmallHomology_sequence_complex {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (mvSumHomology U V n).comp (mvAntiDiagonalHomology U V n) = 0 ∧
    (mvConnectingHomology U V n).comp (mvSumHomology U V (n + 1)) = 0 ∧
    (mvAntiDiagonalHomology U V n).comp (mvConnectingHomology U V n) = 0 := by
  exact ⟨mvSumHomology_comp_mvAntiDiagonalHomology U V n,
    mvConnectingHomology_comp_mvSumHomology U V n,
    mvAntiDiagonalHomology_comp_mvConnectingHomology U V n⟩


/-! ### §5 exactness targets after the structural quotient-map repair -/

/-- Exactness at the small-complex homology term, exposed as the next quotient argument. -/
def MayerVietorisExactAtSmall {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) : Prop :=
  LinearMap.ker (mvConnectingHomology U V n) =
    LinearMap.range (mvSumHomology U V (n + 1))

/-- Exactness at the pair homology term. -/
def MayerVietorisExactAtPair {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) : Prop :=
  LinearMap.ker (mvSumHomology U V n) =
    LinearMap.range (mvAntiDiagonalHomology U V n)

/-- Exactness at the intersection homology term. -/
def MayerVietorisExactAtIntersection {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) : Prop :=
  LinearMap.ker (mvAntiDiagonalHomology U V n) =
    LinearMap.range (mvConnectingHomology U V n)

/-- Once the three independent reverse inclusions are proved, the small-chain
Mayer--Vietoris LES is exact in every degree. -/
theorem mvSmallHomology_exact_package {X : Type*} [TopologicalSpace X]
    (U V : Set X)
    (hsmall : ∀ n, MayerVietorisExactAtSmall U V n)
    (hpair : ∀ n, MayerVietorisExactAtPair U V n)
    (hinter : ∀ n, MayerVietorisExactAtIntersection U V n) :
    ∀ n, MayerVietorisExactAtSmall U V n ∧ MayerVietorisExactAtPair U V n ∧ MayerVietorisExactAtIntersection U V n := by
  intro n
  exact ⟨hsmall n, hpair n, hinter n⟩


/-! ### §5e: the three reverse exactness inclusions on small Mayer--Vietoris homology -/

lemma range_mvSumHomology_le_ker_mvConnectingHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    LinearMap.range (mvSumHomology U V (n + 1)) ≤
      LinearMap.ker (mvConnectingHomology U V n) := by
  rintro _ ⟨z, rfl⟩
  change mvConnectingHomology U V n (mvSumHomology U V (n + 1) z) = 0
  exact LinearMap.congr_fun (mvConnectingHomology_comp_mvSumHomology U V n) z

lemma range_mvAntiDiagonalHomology_le_ker_mvSumHomology {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    LinearMap.range (mvAntiDiagonalHomology U V n) ≤
      LinearMap.ker (mvSumHomology U V n) := by
  rintro _ ⟨z, rfl⟩
  change mvSumHomology U V n (mvAntiDiagonalHomology U V n z) = 0
  exact LinearMap.congr_fun (mvSumHomology_comp_mvAntiDiagonalHomology U V n) z

lemma range_mvConnectingHomology_le_ker_mvAntiDiagonalHomology
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.range (mvConnectingHomology U V n) ≤
      LinearMap.ker (mvAntiDiagonalHomology U V n) := by
  rintro _ ⟨z, rfl⟩
  change mvAntiDiagonalHomology U V n (mvConnectingHomology U V n z) = 0
  exact LinearMap.congr_fun (mvAntiDiagonalHomology_comp_mvConnectingHomology U V n) z

/-- Vanishing of the connecting class lets us correct the chosen pair preimage by an
anti-diagonal boundary and obtain an actual pair cycle mapping to the original small
cycle.  This is the representative-level content of exactness at `MayerVietorisSmallHomology`. -/
lemma mvConnectingHomology_zero_has_pair_cycle {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (q : mvSmallCycles U V (n + 1))
    (hz : mvConnectingHomology U V n (Submodule.Quotient.mk q) = 0) :
    ∃ p : chainsInSet U (n + 1) × chainsInSet V (n + 1),
      ∃ hpcyc : p ∈ mvPairCycles U V (n + 1), mvSumMap U V (n + 1) p = q := by
  have hzclass : mvConnectingClass U V n q = 0 := by
    simpa only [mvConnectingHomology_mk] using hz
  unfold mvConnectingClass chainsInSetHomologyClass at hzclass
  have hdmem : mvConnectingIntersectionChain U V n q ∈
      chainsInSetBoundaries (U ∩ V) n := by
    have hzq : Submodule.Quotient.mk
        (⟨mvConnectingIntersectionChain U V n q,
          mvConnectingIntersectionChain_mem_cycles U V n q⟩ :
          chainsInSetCycles (U ∩ V) n) = 0 := hzclass
    rw [Submodule.Quotient.mk_eq_zero] at hzq
    exact hzq
  rcases hdmem with ⟨e, he⟩
  let p : chainsInSet U (n + 1) × chainsInSet V (n + 1) :=
    mvCyclePreimage U V n q - mvAntiDiagonalMap U V (n + 1) e
  have hpbd : mvPairBoundary U V n p = 0 := by
    simp only [p, map_sub]
    have hcomm := LinearMap.congr_fun (mvAntiDiagonal_boundary_commutes U V n) e
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, he, mvConnectingIntersectionChain_spec, sub_self]
  have hpcyc : p ∈ mvPairCycles U V (n + 1) := by
    exact hpbd
  have hsum : mvSumMap U V (n + 1) p = q := by
    apply Subtype.ext
    have hzanti := LinearMap.congr_fun (mvSumAmbientMap_comp_mvAntiDiagonalMap U V (n + 1)) e
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hzanti
    simp only [p, map_sub, mvSumMap, mvCyclePreimage_spec]
    show (mvSumAmbientMap U V (n + 1) (mvCyclePreimage U V n q) : SingularChain (n + 1) X) -
      mvSumAmbientMap U V (n + 1) (mvAntiDiagonalMap U V (n + 1) e) = (q : SingularChain (n + 1) X)
    rw [hzanti, sub_zero]
    exact congrArg Subtype.val (mvCyclePreimage_spec U V n q)
  exact ⟨p, hpcyc, hsum⟩

lemma ker_mvConnectingHomology_le_range_mvSumHomology
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.ker (mvConnectingHomology U V n) ≤
      LinearMap.range (mvSumHomology U V (n + 1)) := by
  intro z hz
  refine Submodule.Quotient.induction_on _ z ?_ hz
  intro q hq
  rcases mvConnectingHomology_zero_has_pair_cycle U V n q hq with
    ⟨p, hpcyc, hsum⟩
  refine ⟨Submodule.Quotient.mk (⟨p, hpcyc⟩ : mvPairCycles U V (n + 1)), ?_⟩
  rw [mvSumHomology_mk]
  apply (Submodule.Quotient.eq _).2
  change mvSumMap U V (n + 1) p - q ∈ mvSmallBoundaries U V (n + 1)
  rw [hsum, sub_self]
  exact Submodule.zero_mem _

lemma mvExactAtSmall {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    MayerVietorisExactAtSmall U V n := by
  unfold MayerVietorisExactAtSmall
  apply le_antisymm
  · exact ker_mvConnectingHomology_le_range_mvSumHomology U V n
  · exact range_mvSumHomology_le_ker_mvConnectingHomology U V n

/-- If a pair-cycle class has zero sum class, correct it by the boundary of a lifted
small boundary; the corrected pair lies literally in `ker mvSumMap`, hence in the
anti-diagonal range. -/
lemma mvSumHomology_zero_has_antidiagonal_cycle {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) (p : mvPairCycles U V n)
    (hz : mvSumHomology U V n (Submodule.Quotient.mk p) = 0) :
    ∃ d : chainsInSet (U ∩ V) n, ∃ hdcyc : d ∈ chainsInSetCycles (U ∩ V) n,
      Submodule.Quotient.mk (mvAntiDiagonalCycleMap U V n ⟨d, hdcyc⟩) =
        (Submodule.Quotient.mk p : MayerVietorisPairHomology U V n) := by
  rw [mvSumHomology_mk] at hz
  have hsumMem : mvSumMap U V n p ∈ mvSmallBoundaries U V n := by
    rw [Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  rcases hsumMem with ⟨r, hr⟩
  rcases mvSumMap_surjective U V (n + 1) r with ⟨w, hw⟩
  let k : chainsInSet U n × chainsInSet V n := p - mvPairBoundary U V n w
  have hk0 : mvSumMap U V n k = 0 := by
    simp only [k, map_sub]
    have hcomm := LinearMap.congr_fun (mvSum_boundary_commutes U V n) w
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, hw, hr, sub_self]
  have hkrange : k ∈ LinearMap.range (mvAntiDiagonalMap U V n) := by
    rw [← ker_mvSumMap_eq_range_mvAntiDiagonalMap U V n]
    exact hk0
  rcases hkrange with ⟨d, hd⟩
  have hdcyc : d ∈ chainsInSetCycles (U ∩ V) n := by
    cases n with
    | zero => trivial
    | succ m =>
        change chainsInSetBoundary (U ∩ V) m d = 0
        apply mvAntiDiagonalMap_injective U V m
        have hcomm := LinearMap.congr_fun (mvAntiDiagonal_boundary_commutes U V m) d
        simp only [LinearMap.comp_apply] at hcomm
        have hpcyc : mvPairBoundary U V m p = 0 := p.property
        have hbb := LinearMap.congr_fun (mvPairBoundary_boundary U V m) w
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hbb
        rw [← hcomm, hd]
        simp only [k, map_sub]
        rw [hpcyc, hbb, sub_zero, map_zero]
  refine ⟨d, hdcyc, ?_⟩
  apply (Submodule.Quotient.eq _).2
  change mvAntiDiagonalMap U V n d - p ∈ mvPairBoundaries U V n
  rw [hd]
  refine ⟨-w, ?_⟩
  simp [k]

lemma ker_mvSumHomology_le_range_mvAntiDiagonalHomology
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.ker (mvSumHomology U V n) ≤
      LinearMap.range (mvAntiDiagonalHomology U V n) := by
  intro z hz
  refine Submodule.Quotient.induction_on _ z ?_ hz
  intro p hp
  rcases mvSumHomology_zero_has_antidiagonal_cycle U V n p hp with
    ⟨d, hdcyc, heq⟩
  refine ⟨Submodule.Quotient.mk
      (⟨d, hdcyc⟩ : chainsInSetCycles (U ∩ V) n), ?_⟩
  rw [mvAntiDiagonalHomology_mk]
  exact heq

lemma mvExactAtPair {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    MayerVietorisExactAtPair U V n := by
  unfold MayerVietorisExactAtPair
  apply le_antisymm
  · exact ker_mvSumHomology_le_range_mvAntiDiagonalHomology U V n
  · exact range_mvAntiDiagonalHomology_le_ker_mvSumHomology U V n

/-- If an intersection class dies after the anti-diagonal map, represent that
anti-diagonal cycle as a pair boundary.  Summing its pair primitive gives a small cycle
whose connecting class is exactly the original intersection class. -/
lemma mvAntiDiagonalHomology_zero_has_connecting_preimage
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (d : chainsInSetCycles (U ∩ V) n)
    (hz : mvAntiDiagonalHomology U V n (Submodule.Quotient.mk d) = 0) :
    ∃ q : mvSmallCycles U V (n + 1),
      mvConnectingHomology U V n (Submodule.Quotient.mk q) =
        (Submodule.Quotient.mk d : ChainsInSetHomology (U ∩ V) n) := by
  rw [mvAntiDiagonalHomology_mk] at hz
  have hanti : mvAntiDiagonalMap U V n d ∈ mvPairBoundaries U V n := by
    rw [Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  rcases hanti with ⟨p, hp⟩
  let q0 : mvSmallChains U V (n + 1) := mvSumMap U V (n + 1) p
  have hqcyc : q0 ∈ mvSmallCycles U V (n + 1) := by
    change mvSmallBoundary U V n q0 = 0
    have hcomm := LinearMap.congr_fun (mvSum_boundary_commutes U V n) p
    simp only [LinearMap.comp_apply] at hcomm
    rw [show mvSmallBoundary U V n q0 = mvSmallBoundary U V n (mvSumMap U V (n + 1) p) from rfl,
      hcomm, hp]
    apply Subtype.ext
    have hzanti := LinearMap.congr_fun (mvSumAmbientMap_comp_mvAntiDiagonalMap U V n) d
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hzanti
    simpa [mvSumMap] using hzanti
  let q : mvSmallCycles U V (n + 1) := ⟨q0, hqcyc⟩
  refine ⟨q, ?_⟩
  rw [mvConnectingHomology_mk]
  have hpre : mvSumMap U V (n + 1) p = q := by rfl
  have hlift : mvAntiDiagonalMap U V n d = mvPairBoundary U V n p := hp.symm
  rw [mvConnectingClass_eq_of_preimage_lift U V n q p d hpre hlift]
  rfl

lemma ker_mvAntiDiagonalHomology_le_range_mvConnectingHomology
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.ker (mvAntiDiagonalHomology U V n) ≤
      LinearMap.range (mvConnectingHomology U V n) := by
  intro z hz
  refine Submodule.Quotient.induction_on _ z ?_ hz
  intro d hd
  rcases mvAntiDiagonalHomology_zero_has_connecting_preimage U V n d hd with ⟨q, hq⟩
  exact ⟨Submodule.Quotient.mk q, hq⟩

lemma mvExactAtIntersection {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) : MayerVietorisExactAtIntersection U V n := by
  unfold MayerVietorisExactAtIntersection
  apply le_antisymm
  · exact ker_mvAntiDiagonalHomology_le_range_mvConnectingHomology U V n
  · exact range_mvConnectingHomology_le_ker_mvAntiDiagonalHomology U V n

/-- The small-chain Mayer--Vietoris long exact sequence is exact at all three recurring
terms in every degree. -/
theorem mvSmallHomology_exact {X : Type*} [TopologicalSpace X]
    (U V : Set X) :
    ∀ n, MayerVietorisExactAtSmall U V n ∧ MayerVietorisExactAtPair U V n ∧ MayerVietorisExactAtIntersection U V n := by
  intro n
  exact ⟨mvExactAtSmall U V n, mvExactAtPair U V n, mvExactAtIntersection U V n⟩


/-! ### §5f: reusable exactness packaging for the small Mayer--Vietoris sequence -/

/-- A four-term window of the small-chain Mayer--Vietoris long exact sequence. -/
theorem mvSmallHomology_exact_window {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    LinearMap.ker (mvConnectingHomology U V n) =
        LinearMap.range (mvSumHomology U V (n + 1)) ∧
    LinearMap.ker (mvSumHomology U V n) =
        LinearMap.range (mvAntiDiagonalHomology U V n) ∧
    LinearMap.ker (mvAntiDiagonalHomology U V n) =
        LinearMap.range (mvConnectingHomology U V n) := by
  exact ⟨mvExactAtSmall U V n, mvExactAtPair U V n, mvExactAtIntersection U V n⟩

/-- Exactness repeats in every degree, so any finite degree window is immediate. -/
theorem mvSmallHomology_exact_two_degrees {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (MayerVietorisExactAtSmall U V n ∧ MayerVietorisExactAtPair U V n ∧ MayerVietorisExactAtIntersection U V n) ∧
    (MayerVietorisExactAtSmall U V (n + 1) ∧ MayerVietorisExactAtPair U V (n + 1) ∧
      MayerVietorisExactAtIntersection U V (n + 1)) := by
  exact ⟨mvSmallHomology_exact U V n, mvSmallHomology_exact U V (n + 1)⟩

/-! ### §5g: package the already-proved small Mayer--Vietoris exactness for transport -/

/-- A named all-degree exactness package whose only remaining bridge to ordinary singular
homology is `PairCoverComputesHomology`. -/
def SmallMayerVietorisExactPackage {X : Type*} [TopologicalSpace X]
    (U V : Set X) : Prop :=
  ∀ n, MayerVietorisExactAtSmall U V n ∧ MayerVietorisExactAtPair U V n ∧ MayerVietorisExactAtIntersection U V n

lemma smallMayerVietorisExactPackage {X : Type*} [TopologicalSpace X] (U V : Set X) :
    SmallMayerVietorisExactPackage U V :=
  mvSmallHomology_exact U V

/-- The small-chain Mayer--Vietoris package and the four homology-computation hypotheses
are logically independent pieces; this is the exact pair of inputs required by the
ordinary-homology transport step. -/
def OrdinaryMayerVietorisTransportReady {X : Type*} [TopologicalSpace X]
    (U V : Set X) : Prop :=
  SmallMayerVietorisExactPackage U V ∧ PairCoverComputesHomology U V

lemma ordinaryMayerVietorisTransportReady_of_smallChainsCompute
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (h : PairCoverComputesHomology U V) : OrdinaryMayerVietorisTransportReady U V :=
  ⟨smallMayerVietorisExactPackage U V, h⟩


/-! ### §5h: explicit transport data for ordinary Mayer--Vietoris -/

/-- The three small-complex maps together with the four comparison equivalences are the
complete algebraic data needed to transport Mayer--Vietoris to ordinary homology.  This
structure intentionally contains no exactness assumption: exactness is already proved by
`mvSmallHomology_exact`. -/
structure OrdinaryMayerVietorisComparisonData {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) where
  interEquiv : ChainsInSetHomology (U ∩ V) n ≃ₗ[ℤ] Homology n (U ∩ V : Set X)
  leftEquiv : ChainsInSetHomology U n ≃ₗ[ℤ] Homology n U
  rightEquiv : ChainsInSetHomology V n ≃ₗ[ℤ] Homology n V
  unionEquiv : MayerVietorisSmallHomology U V n ≃ₗ[ℤ] Homology n X

/-- Exactness of the small Mayer--Vietoris sequence remains available independently of
any chosen comparison equivalences. -/
lemma smallMayerVietorisExactPackage_at {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    MayerVietorisExactAtSmall U V n ∧ MayerVietorisExactAtPair U V n ∧ MayerVietorisExactAtIntersection U V n := by
  exact mvSmallHomology_exact U V n

/-- A degree-shifted pair of small-MayerVietoris exactness windows, useful when conjugating the
connecting map, whose source lives one degree above its target. -/
lemma smallMayerVietorisExactPackage_two_degrees {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (MayerVietorisExactAtSmall U V n ∧ MayerVietorisExactAtPair U V n ∧ MayerVietorisExactAtIntersection U V n) ∧
    (MayerVietorisExactAtSmall U V (n + 1) ∧ MayerVietorisExactAtPair U V (n + 1) ∧
      MayerVietorisExactAtIntersection U V (n + 1)) := by
  exact ⟨mvSmallHomology_exact U V n, mvSmallHomology_exact U V (n + 1)⟩


/-! ### §5i: generic exactness transport under linear equivalences -/

section LinearExactnessTransport

variable {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
  [AddCommGroup C] [Module ℤ C] [AddCommGroup A'] [Module ℤ A']
  [AddCommGroup B'] [Module ℤ B'] [AddCommGroup C'] [Module ℤ C']

/-- Conjugate a linear map by chosen source and target equivalences. -/
noncomputable def linearMapConjugate
    (eA : A ≃ₗ[ℤ] A') (eB : B ≃ₗ[ℤ] B') (f : A →ₗ[ℤ] B) : A' →ₗ[ℤ] B' :=
  eB.toLinearMap.comp (f.comp eA.symm.toLinearMap)

@[simp] lemma linearMapConjugate_apply
    (eA : A ≃ₗ[ℤ] A') (eB : B ≃ₗ[ℤ] B') (f : A →ₗ[ℤ] B) (x : A') :
    linearMapConjugate eA eB f x = eB (f (eA.symm x)) := rfl

/-- Kernel=image exactness is invariant under independent linear equivalences on the
three consecutive terms. -/
lemma linearMapConjugate_exact
    (eA : A ≃ₗ[ℤ] A') (eB : B ≃ₗ[ℤ] B') (eC : C ≃ₗ[ℤ] C')
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C)
    (hfg : LinearMap.ker g = LinearMap.range f) :
    LinearMap.ker (linearMapConjugate eB eC g) =
      LinearMap.range (linearMapConjugate eA eB f) := by
  ext y
  constructor
  · intro hy
    rw [LinearMap.mem_ker] at hy
    have hgy : g (eB.symm y) = 0 := by
      apply eC.injective
      simpa [linearMapConjugate] using hy
    have hmem : eB.symm y ∈ LinearMap.ker g := by
      exact hgy
    rw [hfg] at hmem
    rcases hmem with ⟨x, hx⟩
    refine ⟨eA x, ?_⟩
    simp only [linearMapConjugate_apply, LinearEquiv.symm_apply_apply]
    rw [hx, LinearEquiv.apply_symm_apply]
  · rintro ⟨x, hx⟩
    rw [LinearMap.mem_ker]
    have hfx : f (eA.symm x) = eB.symm y := by
      apply eB.injective
      simpa [linearMapConjugate] using hx
    have hmem : eB.symm y ∈ LinearMap.range f := ⟨eA.symm x, hfx⟩
    rw [← hfg] at hmem
    change eC (g (eB.symm y)) = 0
    rw [hmem, map_zero]

end LinearExactnessTransport

/-- Comparison data for one consecutive Mayer--Vietoris window, with the pair term
already bundled as one equivalence.  This avoids re-proving exactness while the concrete
small-to-ordinary comparison maps are being assembled. -/
structure OrdinaryMayerVietorisWindowEquivs {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) where
  inter : ChainsInSetHomology (U ∩ V) n ≃ₗ[ℤ] Homology n (U ∩ V : Set X)
  pair : MayerVietorisPairHomology U V n ≃ₗ[ℤ] (Homology n U × Homology n V)
  small : MayerVietorisSmallHomology U V n ≃ₗ[ℤ] Homology n X

/-- The conjugated anti-diagonal map in ordinary homology. -/
noncomputable def ordinaryMayerVietorisAntiDiagonalOfEquivs
    {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (d : OrdinaryMayerVietorisWindowEquivs U V n) :
    Homology n (U ∩ V : Set X) →ₗ[ℤ] (Homology n U × Homology n V) :=
  linearMapConjugate d.inter d.pair (mvAntiDiagonalHomology U V n)

/-- The conjugated sum map in ordinary homology. -/
noncomputable def ordinaryMayerVietorisSumOfEquivs
    {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (d : OrdinaryMayerVietorisWindowEquivs U V n) :
    (Homology n U × Homology n V) →ₗ[ℤ] Homology n X :=
  linearMapConjugate d.pair d.small (mvSumHomology U V n)

lemma ordinaryMayerVietoris_exact_at_pair_of_equivs
    {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (d : OrdinaryMayerVietorisWindowEquivs U V n) :
    LinearMap.ker (ordinaryMayerVietorisSumOfEquivs d) =
      LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs d) := by
  exact linearMapConjugate_exact d.inter d.pair d.small
    (mvAntiDiagonalHomology U V n) (mvSumHomology U V n)
    (mvExactAtPair U V n)


/-! ### §5j: all three ordinary Mayer--Vietoris exactness identities by conjugation -/

/-- Degree-shifted comparison data needed to transport the complete three-map exactness
window from the small Mayer--Vietoris complex to ordinary singular homology. -/
structure OrdinaryMayerVietorisTwoDegreeEquivs {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) where
  deg : OrdinaryMayerVietorisWindowEquivs U V n
  succ : OrdinaryMayerVietorisWindowEquivs U V (n + 1)

/-- The ordinary connecting map is the conjugate of the already-constructed small-chain
Mayer--Vietoris connecting map. -/
noncomputable def ordinaryMayerVietorisConnectingOfEquivs
    {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (d : OrdinaryMayerVietorisTwoDegreeEquivs U V n) :
    Homology (n + 1) X →ₗ[ℤ] Homology n (U ∩ V : Set X) :=
  linearMapConjugate d.succ.small d.deg.inter (mvConnectingHomology U V n)

lemma ordinaryMayerVietoris_exact_at_small_of_equivs
    {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (d : OrdinaryMayerVietorisTwoDegreeEquivs U V n) :
    LinearMap.ker (ordinaryMayerVietorisConnectingOfEquivs d) =
      LinearMap.range (ordinaryMayerVietorisSumOfEquivs d.succ) := by
  exact linearMapConjugate_exact d.succ.pair d.succ.small d.deg.inter
    (mvSumHomology U V (n + 1)) (mvConnectingHomology U V n)
    (mvExactAtSmall U V n)

lemma ordinaryMayerVietoris_exact_at_inter_of_equivs
    {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (d : OrdinaryMayerVietorisTwoDegreeEquivs U V n) :
    LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs d.deg) =
      LinearMap.range (ordinaryMayerVietorisConnectingOfEquivs d) := by
  exact linearMapConjugate_exact d.succ.small d.deg.inter d.deg.pair
    (mvConnectingHomology U V n) (mvAntiDiagonalHomology U V n)
    (mvExactAtIntersection U V n)

/-- All three consecutive exactness identities in the ordinary Mayer--Vietoris window,
transported from the already-proved small-chain sequence. -/
theorem ordinaryMayerVietoris_exact_window_of_equivs
    {X : Type*} [TopologicalSpace X] {U V : Set X} {n : ℕ}
    (d : OrdinaryMayerVietorisTwoDegreeEquivs U V n) :
    LinearMap.ker (ordinaryMayerVietorisSumOfEquivs d.deg) =
        LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs d.deg) ∧
      LinearMap.ker (ordinaryMayerVietorisConnectingOfEquivs d) =
        LinearMap.range (ordinaryMayerVietorisSumOfEquivs d.succ) ∧
      LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs d.deg) =
        LinearMap.range (ordinaryMayerVietorisConnectingOfEquivs d) := by
  exact ⟨ordinaryMayerVietoris_exact_at_pair_of_equivs d.deg,
    ordinaryMayerVietoris_exact_at_small_of_equivs d,
    ordinaryMayerVietoris_exact_at_inter_of_equivs d⟩


/-! ### §5k: ordinary Mayer--Vietoris exactness needs only canonical comparison data -/

/-- All-degree comparison data sufficient to transport the small-chain Mayer--Vietoris
sequence to ordinary singular homology. -/
def OrdinaryMayerVietorisAllDegreeComparisonData
    {X : Type*} [TopologicalSpace X] (U V : Set X) : Type _ :=
  ∀ n : ℕ, OrdinaryMayerVietorisWindowEquivs U V n

/-- All three exactness identities in every degree follow from all-degree comparison data,
without any further chain-level argument. -/
theorem ordinaryMayerVietoris_exact_all_degrees_of_comparison
    {X : Type*} [TopologicalSpace X] {U V : Set X}
    (d : OrdinaryMayerVietorisAllDegreeComparisonData U V) :
    ∀ n : ℕ,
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
  intro n
  exact ordinaryMayerVietoris_exact_window_of_equivs
    ({ deg := d n, succ := d (n + 1) } : OrdinaryMayerVietorisTwoDegreeEquivs U V n)

/-- The exact remaining comparison problem for §5: produce the all-degree equivalences
canonically from the four small-chain homology computations. -/
def PairCoverHasCanonicalMayerVietorisComparisons
    {X : Type*} [TopologicalSpace X] (U V : Set X) : Prop :=
  PairCoverComputesHomology U V →
    Nonempty (OrdinaryMayerVietorisAllDegreeComparisonData U V)

lemma ordinaryMayerVietoris_exact_all_degrees_of_canonical_comparisons
    {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hcmp : PairCoverHasCanonicalMayerVietorisComparisons U V)
    (hsmall : PairCoverComputesHomology U V) :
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
  rcases hcmp hsmall with ⟨d⟩
  exact ⟨d, ordinaryMayerVietoris_exact_all_degrees_of_comparison d⟩

/-- The exact small-chain hypothesis needed for a two-set ordinary Mayer--Vietoris window
in every degree. -/
def PairCoverSmallSimplicesReady
    {X : Type*} [TopologicalSpace X] (U V : Set X) : Prop :=
  PairCoverComputesHomology U V ∧ PairCoverHasCanonicalMayerVietorisComparisons U V
lemma ordinaryMayerVietoris_exact_all_degrees_of_ready
    {X : Type*} [TopologicalSpace X] {U V : Set X}
    (h : PairCoverSmallSimplicesReady U V) :
    ∃ d : OrdinaryMayerVietorisAllDegreeComparisonData U V, ∀ n : ℕ,
      LinearMap.ker (ordinaryMayerVietorisSumOfEquivs (d n)) =
          LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) ∧
      LinearMap.ker
          (ordinaryMayerVietorisConnectingOfEquivs
            ({ deg := d n, succ := d (n + 1) } :
              OrdinaryMayerVietorisTwoDegreeEquivs U V n)) =
          LinearMap.range (ordinaryMayerVietorisSumOfEquivs (d (n + 1))) ∧
      LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (d n)) =
          LinearMap.range
            (ordinaryMayerVietorisConnectingOfEquivs
              ({ deg := d n, succ := d (n + 1) } :
                OrdinaryMayerVietorisTwoDegreeEquivs U V n)) :=
  ordinaryMayerVietoris_exact_all_degrees_of_canonical_comparisons h.2 h.1


/-! ### §5l: comparison construction split into singleton and pair pieces -/

/-- The singleton-cover identification is the only extra equivalence needed for each
one-set term in ordinary Mayer--Vietoris. -/
def SingletonSmallHomologyComparison
    {X : Type*} [TopologicalSpace X] (W : Set X) : Prop :=
  ∀ n : ℕ, Nonempty
    (ChainsInSetHomology W n ≃ₗ[ℤ] SmallHomology ({W} : Set (Set X)) n)

/-- The pair-small identification isolates the analogous comparison for the middle small
complex. -/
def PairSmallHomologyComparison
    {X : Type*} [TopologicalSpace X] (U V : Set X) : Prop :=
  ∀ n : ℕ, Nonempty
    (MayerVietorisSmallHomology U V n ≃ₗ[ℤ] SmallHomology (pairCover U V) n)



/-! ### §5m: separate comparison existence from exactness once and for all -/

/-- The two purely definitional small-complex comparisons are enough to manufacture all
ordinary Mayer--Vietoris comparison data, provided small chains compute homology. -/
def MayerVietorisDefinitionalComparisonCore.{u} : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (U V : Set X),
    SingletonSmallHomologyComparison U ∧
    SingletonSmallHomologyComparison V ∧
    SingletonSmallHomologyComparison (U ∩ V) ∧
    PairSmallHomologyComparison U V




/-! ### §5: attack the singleton comparison at the actual chain-complex level -/

/-- The chain modules underlying `chainsInSet W` and the singleton-cover small complex are
definitionally the same. -/
noncomputable def chainsInSetSmallChainsEquiv
    {X : Type*} [TopologicalSpace X] (W : Set X) (n : ℕ) :
    chainsInSet W n ≃ₗ[ℤ] smallChains ({W} : Set (Set X)) n :=
  LinearEquiv.refl ℤ _

@[simp] lemma chainsInSetSmallChainsEquiv_apply
    {X : Type*} [TopologicalSpace X] (W : Set X) (n : ℕ)
    (c : chainsInSet W n) :
    chainsInSetSmallChainsEquiv W n c = c := rfl

/-- Boundary compatibility of the definitional singleton-cover identification. -/
lemma chainsInSetSmallChains_boundary
    {X : Type*} [TopologicalSpace X] (W : Set X) (n : ℕ)
    (c : chainsInSet W (n + 1)) :
    chainsInSetSmallChainsEquiv W n (chainsInSetBoundary W n c) =
      smallBoundary ({W} : Set (Set X)) n
        (chainsInSetSmallChainsEquiv W (n + 1) c) := by
  apply Subtype.ext
  rfl


/-! ### §5: discharge the two definitional homology comparisons directly -/

/-- The singleton-cover chain complexes are definitionally identical all the way through
cycles, boundaries, and the quotient.  This is intentionally proved by exposing the
definitions rather than constructing an unnecessary quotient map. -/
lemma singletonSmallHomologyComparison_holds
    {X : Type*} [TopologicalSpace X] (W : Set X) :
    SingletonSmallHomologyComparison W := by
  intro n
  refine ⟨?_⟩
  unfold ChainsInSetHomology SmallHomology
  unfold chainsInSetCycles smallCycles chainsInSetBoundaries smallBoundaries
  unfold chainsInSetBoundary chainsInSet
  exact LinearEquiv.refl ℤ _

/-- Likewise the pair-cover middle complex is literally `smallChains (pairCover U V)`;
the two homology quotient presentations therefore coincide definitionally. -/
lemma pairSmallHomologyComparison_holds
    {X : Type*} [TopologicalSpace X] (U V : Set X) :
    PairSmallHomologyComparison U V := by
  intro n
  refine ⟨?_⟩
  unfold MayerVietorisSmallHomology SmallHomology
  unfold mvSmallCycles smallCycles mvSmallBoundaries smallBoundaries
  unfold mvSmallBoundary mvSmallChains
  exact LinearEquiv.refl ℤ _


/-! ### §5: consume those comparisons immediately rather than stopping at packaging -/


/-!
The lemma above is deliberately only a consumer, not a claim that the ordinary comparison
has been proved.  The next §5 proof operation should instantiate
`PairCoverHasCanonicalMayerVietorisComparisons` from `smallHomologyEquiv` plus the four now-concrete
comparison equivalences; only if that construction bottoms out should a auxiliary proof request
be added.
-/

/-! ### §5-A: finish the easy comparison half all the way to ordinary homology -/

/-- Singleton small homology is now not merely known to be equivalent: choose the
canonical definitional equivalence proved in earlier development. -/
noncomputable def singletonSmallHomologyEquiv
    {X : Type*} [TopologicalSpace X] (W : Set X) (n : ℕ) :
    ChainsInSetHomology W n ≃ₗ[ℤ] SmallHomology ({W} : Set (Set X)) n :=
  Classical.choice (singletonSmallHomologyComparison_holds W n)

/-- Bridge formulation (parameterized).  Small chains subordinate to the singleton
cover `{W}` compute the homology of the *subspace* `W`.  `smallHomologyEquiv {W}` only
compares to the ambient `Homology n X`, which is the wrong target for the MayerVietoris window's
`inter`/`pair` slots (see `OrdinaryMayerVietorisWindowEquivs`).  Supplied as a hypothesis until the
chain-level corestriction isomorphism `chainsInSet W ≃ SingularChain n ↥W` is built and pushed
through homology.  NOTE: `PairCoverComputesHomology`'s singleton conjuncts compare to
`Homology n X` and are therefore also not the right hypothesis for this window. -/
def SingletonSmallHomologyIsSubspaceHomology
    {X : Type*} [TopologicalSpace X] (W : Set X) : Prop :=
  ∀ n : ℕ, Nonempty
    (SmallHomology ({W} : Set (Set X)) n ≃ₗ[ℤ] Homology n (W : Set X))

/-- Compose the singleton identification with the subspace small-homology bridge. -/
noncomputable def chainsInSetOrdinaryHomologyEquiv
    {X : Type*} [TopologicalSpace X] (W : Set X) (n : ℕ)
    (hW : SingletonSmallHomologyIsSubspaceHomology W) :
    ChainsInSetHomology W n ≃ₗ[ℤ] Homology n W :=
  (singletonSmallHomologyEquiv W n).trans (Classical.choice (hW n))

/-- Pair-cover small homology is likewise canonically the already-used middle small
complex. -/
noncomputable def pairSmallHomologyEquiv
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    MayerVietorisSmallHomology U V n ≃ₗ[ℤ] SmallHomology (pairCover U V) n :=
  Classical.choice (pairSmallHomologyComparison_holds U V n)

/-- The middle small term therefore compares directly with ordinary homology of `X`
whenever the pair cover computes homology. -/
noncomputable def mvSmallOrdinaryHomologyEquiv
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (hUV : SmallChainsComputeHomology (pairCover U V)) :
    MayerVietorisSmallHomology U V n ≃ₗ[ℤ] Homology n X :=
  (pairSmallHomologyEquiv U V n).trans
    (smallHomologyEquiv (pairCover U V) n hUV)

/-- The only comparison not covered by definitional equality is the standard fact that
homology of the product chain complex is the product of the two homologies.  Isolating
this exact proposition prevents the §5 bridge from hiding any additional work. -/
def MayerVietorisPairHomologyProductComparison
    {X : Type*} [TopologicalSpace X] (U V : Set X) : Prop :=
  ∀ n : ℕ, Nonempty
    (MayerVietorisPairHomology U V n ≃ₗ[ℤ]
      (ChainsInSetHomology U n × ChainsInSetHomology V n))

/-- Once the genuine quotient/product comparison is supplied, all ordinary MayerVietoris window
equivalences are constructed explicitly; no exactness argument occurs here. -/
noncomputable def ordinaryMayerVietorisWindowEquivs_of_productComparison
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hsmall : PairCoverComputesHomology U V)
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
    mvSmallOrdinaryHomologyEquiv U V n
      (pairCoverComputesHomology_unionCover hsmall)

/-- The product-comparison theorem is exactly sufficient for the previously isolated
canonical-comparison interface. -/
lemma pairCoverHasCanonicalMayerVietorisComparisons_of_productComparison.{u}
    (hsub : ∀ {X : Type u} [TopologicalSpace X] (W : Set X),
      SingletonSmallHomologyIsSubspaceHomology W)
    (hprod : ∀ {X : Type u} [TopologicalSpace X] (U V : Set X),
      MayerVietorisPairHomologyProductComparison U V) :
    ∀ {X : Type u} [TopologicalSpace X] (U V : Set X),
      PairCoverHasCanonicalMayerVietorisComparisons U V := by
  intro X hX U V hsmall
  refine ⟨fun n => ?_⟩
  exact ordinaryMayerVietorisWindowEquivs_of_productComparison U V hsmall
    (fun W => hsub W) (hprod U V) n


/-! ### §5-B: close the definitional-comparison bundle immediately -/

lemma mvDefinitionalComparisonCore_holds.{u} :
    MayerVietorisDefinitionalComparisonCore.{u} := by
  intro X hX U V
  exact ⟨singletonSmallHomologyComparison_holds U,
    singletonSmallHomologyComparison_holds V,
    singletonSmallHomologyComparison_holds (U ∩ V),
    pairSmallHomologyComparison_holds U V⟩

/-! ### §5: quotient-of-product comparison — build the cycle-level equivalence first -/

/-!
Proof note (§5 quotient-of-product): the earlier development `mvPairCyclesProductEquiv` and
`MayerVietorisPairBoundaryProductCorrespondence` were removed -- the cycle-level equivalence had the
degree index off by one (`chainsInSetBoundary U n` was applied to a degree-`n` element)
and `MayerVietorisPairBoundaryProductCorrespondence` used `z \in mvPairBoundaries` on a cycle-subtype
value.  Rebuild the cycle equivalence with correct degree bookkeeping: `mvPairCycles U V n`
is `ker` of the componentwise `mvPairBoundary` at the appropriate degree; then descend
through the quotient (twice `Submodule.liftQ`) to `MayerVietorisPairHomologyProductComparison`.
-/

/-! ### §5/§6 bridge: make the eventual Alexander-duality dependency explicit

/-! **Plain-language purpose of this block.**
Alexander duality is the algebraic bridge from a compact subset of a sphere to the topology of its
complement. For an embedded circle, its one-dimensional homology becomes reduced H₀ of the
complement, which is exactly the invariant that counts components after removing the global base
copy of ℤ.
-/

Historical attribution: Alexander duality was introduced by J. W. Alexander in 1922 for finite
polyhedra; P. S. Aleksandrov extended the result to arbitrary closed sets in 1927. -/


/-- Pure algebraic model of reduced H₀ for a set of path components. -/
noncomputable def finsuppAugmentation (ι : Type*) :
    (ι →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun _ : ι => LinearMap.id)

/-- Once reduced H₀ is identified with the augmentation kernel on path components, the
pure algebra above is sufficient for the two-component conclusion. -/
def ReducedZeroToPi0AugmentationBridge : Prop :=
  ∀ (Y : Type*) [TopologicalSpace Y],
    Nonempty
      (reducedZero Y ≃ₗ[ℤ]
        LinearMap.ker (finsuppAugmentation (ZerothHomotopy Y)))


/-! ### §5-A: rebuild the product comparison with degree bookkeeping exposed -/

/-- Pointwise description of a pair-cycle.  This avoids prematurely guessing a
`LinearEquiv` constructor while the types determine the degree indices. -/
def MayerVietorisPairCyclePointwise : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (p : mvPairCycles U V n),
    p.1.1 ∈ chainsInSetCycles U n ∧
    p.1.2 ∈ chainsInSetCycles V n


/-! ### §5-A: make the cycle-product map itself the next concrete object -/

def MayerVietorisPairCyclesProductMapExists : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ),
    Nonempty
      (mvPairCycles U V n ≃ₗ[ℤ]
        (chainsInSetCycles U n × chainsInSetCycles V n))


/-! ### §5-A: pair cycles are coordinatewise cycles -/

lemma mvPairCyclePointwise_holds :
    MayerVietorisPairCyclePointwise := by
  intro X _ U V n p
  cases n with
  | zero =>
      constructor <;> trivial
  | succ n =>
      have hp : mvPairBoundary U V n p.1 = 0 := p.2
      constructor
      · change chainsInSetBoundary U n p.1.1 = 0
        exact congrArg Prod.fst hp
      · change chainsInSetBoundary V n p.1.2 = 0
        exact congrArg Prod.snd hp

noncomputable def mvPairCyclesToProduct {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    mvPairCycles U V n →ₗ[ℤ]
      (chainsInSetCycles U n × chainsInSetCycles V n) where
  toFun p :=
    (⟨p.1.1, (mvPairCyclePointwise_holds U V n p).1⟩,
      ⟨p.1.2, (mvPairCyclePointwise_holds U V n p).2⟩)
  map_add' p q := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_smul' a p := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

noncomputable def mvPairCyclesFromProduct {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    (chainsInSetCycles U n × chainsInSetCycles V n) →ₗ[ℤ]
      mvPairCycles U V n where
  toFun p := by
    refine ⟨(p.1.1, p.2.1), ?_⟩
    cases n with
    | zero => trivial
    | succ n =>
        change mvPairBoundary U V n (p.1.1, p.2.1) = 0
        apply Prod.ext
        · exact p.1.2
        · exact p.2.2
  map_add' p q := by
    apply Subtype.ext
    rfl
  map_smul' a p := by
    apply Subtype.ext
    rfl

noncomputable def mvPairCyclesProductEquiv {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    mvPairCycles U V n ≃ₗ[ℤ]
      (chainsInSetCycles U n × chainsInSetCycles V n) :=
  LinearEquiv.ofLinear
    (mvPairCyclesToProduct U V n)
    (mvPairCyclesFromProduct U V n)
    (by
      apply LinearMap.ext
      intro p
      apply Prod.ext <;> apply Subtype.ext <;> rfl)
    (by
      apply LinearMap.ext
      intro p
      apply Subtype.ext
      rfl)

lemma mvPairCyclesProductMapExists_holds :
    MayerVietorisPairCyclesProductMapExists := by
  intro X _ U V n
  exact ⟨mvPairCyclesProductEquiv U V n⟩

/-!
Proof organization (§5-A): after the cycle equivalence compiles, characterize the image of
`mvPairBoundaries U V n` under `mvPairCyclesProductEquiv` as the product of
`chainsInSetBoundaries U n` and `chainsInSetBoundaries V n` (each comapped into cycles).
Then descend this exact equivalence to `MayerVietorisPairHomologyProductComparison`.  This is now
the only §5-A quotient step.
-/

/-! ### §5-A: correctly typed boundary correspondence inside the cycle modules -/

/-- The actual denominator submodule of the pair-cycle quotient. -/
noncomputable def mvPairCycleBoundaries {X : Type*} [TopologicalSpace X]
    (U V : Set X) (n : ℕ) :
    Submodule ℤ (mvPairCycles U V n) :=
  (mvPairBoundaries U V n).comap (mvPairCycles U V n).subtype

/-- Product of the two actual denominator submodules on the coordinate cycle modules. -/
noncomputable def chainsInSetCycleBoundaryProduct
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Submodule ℤ (chainsInSetCycles U n × chainsInSetCycles V n) :=
  ((chainsInSetBoundaries U n).comap (chainsInSetCycles U n).subtype).prod
    ((chainsInSetBoundaries V n).comap (chainsInSetCycles V n).subtype)

/-- Membership in pair boundaries is exactly componentwise boundary membership. -/
lemma mvPairCycleBoundary_iff
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (z : mvPairCycles U V n) :
    z ∈ mvPairCycleBoundaries U V n ↔
      (mvPairCyclesProductEquiv U V n z).1 ∈
          (chainsInSetBoundaries U n).comap (chainsInSetCycles U n).subtype ∧
      (mvPairCyclesProductEquiv U V n z).2 ∈
          (chainsInSetBoundaries V n).comap (chainsInSetCycles V n).subtype := by
  constructor
  · intro hz
    rcases hz with ⟨p, hp⟩
    constructor
    · refine ⟨p.1, ?_⟩
      have h := congrArg Prod.fst hp
      exact h
    · refine ⟨p.2, ?_⟩
      have h := congrArg Prod.snd hp
      exact h
  · rintro ⟨hU, hV⟩
    rcases hU with ⟨cU, hcU⟩
    rcases hV with ⟨cV, hcV⟩
    refine ⟨(cU, cV), ?_⟩
    apply Prod.ext
    · exact hcU
    · exact hcV

/-- The cycle equivalence maps the pair denominator exactly onto the product denominator. -/
lemma mvPairCycleBoundaries_map_eq
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Submodule.map (mvPairCyclesProductEquiv U V n).toLinearMap
      (mvPairCycleBoundaries U V n) =
      chainsInSetCycleBoundaryProduct U V n := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact (mvPairCycleBoundary_iff U V n x).1 hx
  · intro y hy
    let x := (mvPairCyclesProductEquiv U V n).symm y
    have hx : x ∈ mvPairCycleBoundaries U V n := by
      apply (mvPairCycleBoundary_iff U V n x).2
      simpa [x, chainsInSetCycleBoundaryProduct, Submodule.mem_prod,
        LinearEquiv.apply_symm_apply] using hy
    refine ⟨x, hx, ?_⟩
    simp [x]


/-! ### §5-A: descend the pair-cycle equivalence through the quotient explicitly -/

/-- Coordinatewise quotient projection from the product cycle module. -/
noncomputable def mvProductCycleQuotientMap
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (chainsInSetCycles U n × chainsInSetCycles V n) →ₗ[ℤ]
      (ChainsInSetHomology U n × ChainsInSetHomology V n) where
  toFun z :=
    (Submodule.Quotient.mk z.1, Submodule.Quotient.mk z.2)
  map_add' z w := by
    apply Prod.ext <;> simp
  map_smul' a z := by
    apply Prod.ext <;> simp

/-- The kernel of the product quotient map is exactly the product denominator. -/
lemma ker_mvProductCycleQuotientMap
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.ker (mvProductCycleQuotientMap U V n) =
      chainsInSetCycleBoundaryProduct U V n := by
  ext z
  constructor
  · intro hz
    have hzU := congrArg Prod.fst hz
    have hzV := congrArg Prod.snd hz
    change Submodule.Quotient.mk z.1 = 0 at hzU
    change Submodule.Quotient.mk z.2 = 0 at hzV
    constructor
    · exact (Submodule.Quotient.mk_eq_zero _).1 hzU
    · exact (Submodule.Quotient.mk_eq_zero _).1 hzV
  · intro hz
    apply Prod.ext
    · change Submodule.Quotient.mk z.1 = 0
      exact (Submodule.Quotient.mk_eq_zero _).2 hz.1
    · change Submodule.Quotient.mk z.2 = 0
      exact (Submodule.Quotient.mk_eq_zero _).2 hz.2

/-- The coordinatewise quotient map is surjective. -/
lemma mvProductCycleQuotientMap_surjective
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Function.Surjective (mvProductCycleQuotientMap U V n) := by
  rintro ⟨x, y⟩
  refine Submodule.Quotient.induction_on _ x ?_
  intro x'
  refine Submodule.Quotient.induction_on _ y ?_
  intro y'
  exact ⟨(x', y'), rfl⟩

/-- Compose the pair-cycle equivalence with the coordinatewise quotient projection. -/
noncomputable def mvPairCycleToProductHomology
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    mvPairCycles U V n →ₗ[ℤ]
      (ChainsInSetHomology U n × ChainsInSetHomology V n) :=
  (mvProductCycleQuotientMap U V n).comp
    (mvPairCyclesProductEquiv U V n).toLinearMap

lemma ker_mvPairCycleToProductHomology
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    LinearMap.ker (mvPairCycleToProductHomology U V n) =
      mvPairCycleBoundaries U V n := by
  ext z
  change mvProductCycleQuotientMap U V n
      (mvPairCyclesProductEquiv U V n z) = 0 ↔
    z ∈ mvPairCycleBoundaries U V n
  rw [← LinearMap.mem_ker, ker_mvProductCycleQuotientMap,
    chainsInSetCycleBoundaryProduct, Submodule.mem_prod]
  exact (mvPairCycleBoundary_iff U V n z).symm


/-! ### §5-A: lift the already-green pair-cycle map to homology -/

/-- The pair-cycle map kills exactly the denominator, so it descends to pair homology. -/
noncomputable def mvPairHomologyToProduct
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    MayerVietorisPairHomology U V n →ₗ[ℤ]
      (ChainsInSetHomology U n × ChainsInSetHomology V n) :=
  Submodule.liftQ (mvPairCycleBoundaries U V n)
    (mvPairCycleToProductHomology U V n)
    (ker_mvPairCycleToProductHomology U V n).symm.le

lemma mvPairCycleToProductHomology_surjective
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Function.Surjective (mvPairCycleToProductHomology U V n) := by
  intro y
  rcases mvProductCycleQuotientMap_surjective U V n y with ⟨z, rfl⟩
  exact ⟨(mvPairCyclesProductEquiv U V n).symm z, by simp [mvPairCycleToProductHomology]⟩

lemma mvPairHomologyToProduct_surjective
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Function.Surjective (mvPairHomologyToProduct U V n) := by
  intro y
  rcases mvPairCycleToProductHomology_surjective U V n y with ⟨z, hz⟩
  refine ⟨Submodule.Quotient.mk z, ?_⟩
  show mvPairCycleToProductHomology U V n z = y
  exact hz

lemma mvPairHomologyToProduct_injective
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Function.Injective (mvPairHomologyToProduct U V n) := by
  intro q₁ q₂ hq
  obtain ⟨c₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨c₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  have hq' : mvPairCycleToProductHomology U V n c₁
      = mvPairCycleToProductHomology U V n c₂ := hq
  rw [Submodule.Quotient.eq]
  change c₁ - c₂ ∈ mvPairCycleBoundaries U V n
  rw [← ker_mvPairCycleToProductHomology U V n,
    LinearMap.mem_ker, map_sub, hq', sub_self]

noncomputable def mvPairHomologyProductEquiv
    {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    MayerVietorisPairHomology U V n ≃ₗ[ℤ]
      (ChainsInSetHomology U n × ChainsInSetHomology V n) :=
  LinearEquiv.ofBijective (mvPairHomologyToProduct U V n)
    ⟨mvPairHomologyToProduct_injective U V n,
      mvPairHomologyToProduct_surjective U V n⟩

lemma mvPairHomologyProductComparison_holds
    {X : Type*} [TopologicalSpace X] (U V : Set X) :
    MayerVietorisPairHomologyProductComparison U V := by
  intro n
  exact ⟨mvPairHomologyProductEquiv U V n⟩


/-! ### §5: product comparison is closed; package the ordinary MayerVietoris consequences immediately -/

/-- The established product comparison supplies canonical MayerVietoris comparison windows whenever
the small-chain hypotheses are available. -/
lemma pairCoverHasCanonicalMayerVietorisComparisons_holds
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hsmall : PairCoverComputesHomology U V)
    (hsub : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W) :
    PairCoverHasCanonicalMayerVietorisComparisons U V :=
  fun _ => ⟨fun n => ordinaryMayerVietorisWindowEquivs_of_productComparison U V hsmall hsub
    (mvPairHomologyProductComparison_holds U V) n⟩

/-- Exactness at the ordinary pair term follows directly from the canonical window. -/
lemma ordinaryMayerVietorisExactAtPair_holds
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hsmall : PairCoverComputesHomology U V)
    (hsub : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W)
    (n : ℕ) :
    let d := Classical.choice
      (pairCoverHasCanonicalMayerVietorisComparisons_holds U V hsmall hsub hsmall) n
    LinearMap.ker (ordinaryMayerVietorisSumOfEquivs d) =
      LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs d) := by
  exact ordinaryMayerVietoris_exact_at_pair_of_equivs _


/-! ### §5 ordinary Mayer–Vietoris: package both degrees and all three exactness spots -/

noncomputable def ordinaryMayerVietorisTwoDegreeEquivs_holds
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hsmall : PairCoverComputesHomology U V)
    (hsub : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W)
    (n : ℕ) : OrdinaryMayerVietorisTwoDegreeEquivs U V n where
  deg := ordinaryMayerVietorisWindowEquivs_of_productComparison U V hsmall hsub
    (mvPairHomologyProductComparison_holds U V) n
  succ := ordinaryMayerVietorisWindowEquivs_of_productComparison U V hsmall hsub
    (mvPairHomologyProductComparison_holds U V) (n + 1)

theorem ordinaryMayerVietoris_exact_window_holds
    {X : Type*} [TopologicalSpace X] (U V : Set X)
    (hsmall : PairCoverComputesHomology U V)
    (hsub : ∀ W : Set X, SingletonSmallHomologyIsSubspaceHomology W)
    (n : ℕ) :
    let d := ordinaryMayerVietorisTwoDegreeEquivs_holds U V hsmall hsub n
    LinearMap.ker (ordinaryMayerVietorisSumOfEquivs d.deg) =
        LinearMap.range (ordinaryMayerVietorisAntiDiagonalOfEquivs d.deg) ∧
      LinearMap.ker (ordinaryMayerVietorisConnectingOfEquivs d) =
        LinearMap.range (ordinaryMayerVietorisSumOfEquivs d.succ) ∧
      LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs d.deg) =
        LinearMap.range (ordinaryMayerVietorisConnectingOfEquivs d) := by
  dsimp
  exact ordinaryMayerVietoris_exact_window_of_equivs
    (ordinaryMayerVietorisTwoDegreeEquivs_holds U V hsmall hsub n)

/-!
§5 algebraic MayerVietoris is now fully packaged.  The only remaining §5 dependency is the §3
small-simplices theorem supplying the comparison hypotheses; do not reopen product or
snake-lemma algebra.
-/



end Foundations.Homology.UnionIntersectionHomology
