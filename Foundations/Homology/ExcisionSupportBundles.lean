import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance
import Foundations.Homology.BarycentricSubdivision
import Foundations.Homology.RelativeHomologyExcision
import Foundations.Homology.UnionIntersectionHomology

namespace Foundations.Homology.ExcisionSupportBundles
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.BarycentricSubdivision
open Foundations.Homology.UnionIntersectionHomology
open Foundations.Homology.RelativeHomologyExcision

variable {X : Type*} [TopologicalSpace X]

/-! ## JCT-3/JCT-4 support bridge — affine subdivision transport and complement corestriction

This block contains the affine realization transport used by subdivision together with the
complement corestriction chain map consumed by excision.  It is kept intact because the two
namespaces were proved as one dependency block.
-/

noncomputable def pushSimplex {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (v : LinSimplex r (stdSimplex ℝ (Fin (n + 1)))) :
    LinSimplex r (stdSimplex ℝ (Fin (m + 1))) :=
  fun i => linRealizePoint parent (v i)

noncomputable def pushChain {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    LinChain r (stdSimplex ℝ (Fin (n + 1))) →ₗ[ℤ]
      LinChain r (stdSimplex ℝ (Fin (m + 1))) :=
  Finsupp.lmapDomain ℤ ℤ (pushSimplex parent)

@[simp] lemma pushChain_single {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (v : LinSimplex r (stdSimplex ℝ (Fin (n + 1)))) :
    pushChain parent (Finsupp.single v 1) =
      Finsupp.single (pushSimplex parent v) 1 := by
  simp [pushChain]

lemma push_stdVertices {m n : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    pushSimplex parent (linStdVertices n) = parent := by
  funext i
  exact linRealizePoint_vertex parent i

lemma realize_push {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (v : LinSimplex r (stdSimplex ℝ (Fin (n + 1)))) :
    linRealize (pushSimplex parent v) =
      (linRealize parent).comp (linRealize v) := by
  ext t j
  change
    (∑ a : Fin (r + 1), t a *
      (∑ b : Fin (n + 1), v a b * parent b j)) =
    ∑ b : Fin (n + 1),
      (∑ a : Fin (r + 1), t a * v a b) * parent b j
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext b
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

lemma realizeChain_push_linear {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    (linRealizeChain (m := m) (n := r)).comp (pushChain parent) =
      (chainMap r (linRealize parent)).comp
        (linRealizeChain (m := n) (n := r)) := by
  classical
  apply Finsupp.lhom_ext
  intro v a
  rw [show (fun₀ | v => a) = a • Finsupp.single v 1 by simp]
  simp only [LinearMap.comp_apply, map_smul, pushChain_single,
    linRealizeChain_single, chainMap_single]
  rw [realize_push]

lemma realizeChain_push {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (c : LinChain r (stdSimplex ℝ (Fin (n + 1)))) :
    linRealizeChain (pushChain parent c) =
      chainMap r (linRealize parent) (linRealizeChain c) := by
  exact LinearMap.congr_fun (realizeChain_push_linear parent) c

lemma push_face {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (v : LinSimplex (r + 1) (stdSimplex ℝ (Fin (n + 1))))
    (i : Fin (r + 2)) :
    linFace i (pushSimplex parent v) =
      pushSimplex parent (linFace i v) := by
  funext k
  rfl

lemma push_boundaryFun {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (v : LinSimplex (r + 1) (stdSimplex ℝ (Fin (n + 1)))) :
    pushChain parent (linBoundaryFun r v) =
      linBoundaryFun r (pushSimplex parent v) := by
  classical
  unfold linBoundaryFun
  simp_rw [map_sum, map_smul, pushChain_single, push_face]

/-- Barycenter transport is just realization naturality evaluated at the standard barycenter. -/
lemma push_barycenter {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (v : LinSimplex r (stdSimplex ℝ (Fin (n + 1)))) :
    linRealizePoint parent (linBarycenter v) =
      linBarycenter (pushSimplex parent v) := by
  have h := congrArg
    (fun f : SingularSimplex r (stdSimplex ℝ (Fin (m + 1))) =>
      f (stdSimplex.barycenter : stdSimplex ℝ (Fin (r + 1))))
    (realize_push parent v)
  exact h.symm

lemma push_coneSimplex {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (b : stdSimplex ℝ (Fin (n + 1)))
    (v : LinSimplex r (stdSimplex ℝ (Fin (n + 1)))) :
    pushSimplex parent (linConeSimplex b v) =
      linConeSimplex (linRealizePoint parent b) (pushSimplex parent v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma push_cone_linear {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (b : stdSimplex ℝ (Fin (n + 1))) :
    (pushChain (r := r + 1) parent).comp (linCone b r) =
      (linCone (linRealizePoint parent b) r).comp
        (pushChain (r := r) parent) := by
  classical
  apply Finsupp.lhom_ext
  intro v a
  rw [show (fun₀ | v => a) = a • Finsupp.single v 1 by simp]
  simp only [LinearMap.comp_apply, map_smul, linCone_single, pushChain_single]
  rw [push_coneSimplex]

lemma push_cone {m n r : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1))))
    (b : stdSimplex ℝ (Fin (n + 1)))
    (c : LinChain r (stdSimplex ℝ (Fin (n + 1)))) :
    pushChain parent (linCone b r c) =
      linCone (linRealizePoint parent b) r (pushChain parent c) := by
  exact LinearMap.congr_fun (push_cone_linear parent b) c

/-- Candidate full affine naturality.  All ingredients except this induction were green in
earlier development; the order of the induction and boundary rewrites follows the residual exactly. -/
lemma subdivide_push {m n : ℕ}
    (parent : LinSimplex n (stdSimplex ℝ (Fin (m + 1)))) :
    ∀ r : ℕ,
      (pushChain (r := r) parent).comp (linSubdivide (m := n) r) =
        (linSubdivide (m := m) r).comp (pushChain (r := r) parent) := by
  intro r
  induction r with
  | zero =>
      ext c
      simp
  | succ r ih =>
      classical
      apply Finsupp.lhom_ext
      intro v a
      rw [show (fun₀ | v => a) = a • Finsupp.single v 1 by simp]
      simp only [LinearMap.comp_apply, map_smul, linSubdivide_succ_single]
      rw [push_cone, push_barycenter]
      have ihv := LinearMap.congr_fun ih (linBoundaryFun r v)
      simp only [LinearMap.comp_apply] at ihv
      rw [ihv, push_boundaryFun, pushChain_single, linSubdivide_succ_single]

/-- Candidate closure of the generator affine/singular bridge. -/
lemma generator_intertwining : LinRealizeSubdivisionIntertwiningSingle := by
  intro n parent
  rw [subdivide_single]
  unfold subdivideSimplex universalSubdivision
  calc
    chainMap n (linRealize parent)
        (linRealizeChain (linSubdivide n (Finsupp.single (linStdVertices n) 1)))
        = linRealizeChain
            (pushChain parent (linSubdivide n (Finsupp.single (linStdVertices n) 1))) := by
              symm
              exact realizeChain_push parent _
    _ = linRealizeChain
          (linSubdivide n (pushChain parent (Finsupp.single (linStdVertices n) 1))) := by
              have hnat := LinearMap.congr_fun (subdivide_push parent n)
                (Finsupp.single (linStdVertices n) 1)
              simp only [LinearMap.comp_apply] at hnat
              exact congrArg linRealizeChain hnat
    _ = linRealizeChain (linSubdivide n (Finsupp.single parent 1)) := by
              rw [pushChain_single, push_stdVertices]

lemma universalSubdivisionMeshPowerBound_from_generatorIntertwining : UniversalSubdivisionMeshPowerBound :=
  universalSubdivisionMeshPowerBound_of_single_intertwining generator_intertwining

lemma universalSubdivisionMeshEventuallyBelow_from_powerBound : UniversalSubdivisionMeshEventuallyBelow :=
  universalSubdivisionMeshEventuallyBelow_of_powerBound universalSubdivisionMeshPowerBound_from_generatorIntertwining

/-! The earlier development observer also certified the generator-level complement corestriction
machinery.  We promote it here, including the boundary-single proof with the redundant
post-`congr` tactics removed. -/
noncomputable def outsideSimplex {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (σ : SingularSimplex n X)
    (hσ : Set.range σ ⊆ (closure U)ᶜ) : SingularSimplex n (Uᶜ : Set X) :=
  ⟨fun t => ⟨σ t, fun hU => hσ ⟨t, rfl⟩ (subset_closure hU)⟩,
    σ.continuous.subtype_mk (fun t => fun hU => hσ ⟨t, rfl⟩ (subset_closure hU))⟩

lemma outsideSimplex_include {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (σ : SingularSimplex n X)
    (hσ : Set.range σ ⊆ (closure U)ᶜ) :
    (subspaceInclusion (X := X) Uᶜ).comp (outsideSimplex U n σ hσ) = σ := by
  ext t
  rfl

noncomputable def outsideGen {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (σ : SingularSimplex n X) : SingularChain n (Uᶜ : Set X) := by
  classical
  exact if hσ : Set.range σ ⊆ (closure U)ᶜ then
    Finsupp.single (outsideSimplex U n σ hσ) 1
  else 0

noncomputable def outsideLinear {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) : SingularChain n X →ₗ[ℤ] SingularChain n (Uᶜ : Set X) :=
  Finsupp.linearCombination ℤ (outsideGen U n)

@[simp] lemma outsideLinear_single_good {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (σ : SingularSimplex n X)
    (hσ : Set.range σ ⊆ (closure U)ᶜ) :
    outsideLinear U n (Finsupp.single σ 1) =
      Finsupp.single (outsideSimplex U n σ hσ) 1 := by
  simp [outsideLinear, outsideGen, hσ]

lemma include_outsideLinear_single_good {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (σ : SingularSimplex n X)
    (hσ : Set.range σ ⊆ (closure U)ᶜ) :
    chainMap n (subspaceInclusion (X := X) Uᶜ)
      (outsideLinear U n (Finsupp.single σ 1)) = Finsupp.single σ 1 := by
  rw [outsideLinear_single_good U n σ hσ, chainMap_single, outsideSimplex_include]

lemma face_range_outside {X : Type*} [TopologicalSpace X]
    (U : Set X) {n : ℕ} (σ : SingularSimplex (n + 1) X)
    (hσ : Set.range σ ⊆ (closure U)ᶜ) (i : Fin (n + 2)) :
    Set.range (σ.comp (face i)) ⊆ (closure U)ᶜ := by
  intro x hx
  rcases hx with ⟨t, rfl⟩
  exact hσ ⟨face i t, rfl⟩

lemma outsideLinear_partial_single_good {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (σ : SingularSimplex (n + 1) X)
    (hσ : Set.range σ ⊆ (closure U)ᶜ) :
    chainBoundary (X := (Uᶜ : Set X)) n
      (outsideLinear U (n + 1) (Finsupp.single σ 1)) =
    outsideLinear U n (chainBoundary (X := X) n (Finsupp.single σ 1)) := by
  rw [outsideLinear_single_good U (n + 1) σ hσ]
  simp only [chainBoundary_single]
  unfold simplexBoundary
  simp_rw [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [outsideLinear_single_good U n (σ.comp (face i)) (face_range_outside U σ hσ i)]
  congr 2

lemma support_tail_of_single_add {α : Type*} [DecidableEq α]
    (σ τ : α) (a : ℤ) (c : α →₀ ℤ)
    (hσ : σ ∉ c.support) (ha : a ≠ 0)
    (hτ : τ ∈ c.support) : τ ∈ (Finsupp.single σ a + c).support := by
  rw [Finsupp.mem_support_iff] at hτ ⊢
  by_cases hτσ : τ = σ
  · subst τ
    have hc0 : c σ = 0 := Finsupp.notMem_support_iff.mp hσ
    simp [hc0, ha]
  · simp [hτσ, hτ]

lemma support_head_of_single_add {α : Type*} [DecidableEq α]
    (σ : α) (a : ℤ) (c : α →₀ ℤ)
    (hσ : σ ∉ c.support) (ha : a ≠ 0) :
    σ ∈ (Finsupp.single σ a + c).support := by
  rw [Finsupp.mem_support_iff]
  have hc0 : c σ = 0 := Finsupp.notMem_support_iff.mp hσ
  simp [hc0, ha]


/-- Inclusion after corestriction is the identity on every chain supported outside
`closure U`.  This uses the production support characterization, not a formalization axiom. -/
lemma include_outsideLinear_supported {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (c : SingularChain n X)
    (hc : c ∈ chainsInSet ((closure U)ᶜ) n) :
    chainMap n (subspaceInclusion (X := X) Uᶜ) (outsideLinear U n c) = c := by
  classical
  have hsupp := (mem_chainsInSet_iff_support ((closure U)ᶜ) n c).1 hc
  induction c using Finsupp.induction with
  | zero => simp
  | @single_add σ a c hσ ha ih =>
      have hgood : Set.range σ ⊆ (closure U)ᶜ :=
        hsupp σ (support_head_of_single_add σ a c hσ ha)
      have hsuppTail : ∀ τ ∈ c.support, Set.range τ ⊆ (closure U)ᶜ := by
        intro τ hτ
        exact hsupp τ (support_tail_of_single_add σ τ a c hσ ha hτ)
      have hcgood : c ∈ chainsInSet ((closure U)ᶜ) n :=
        (mem_chainsInSet_iff_support ((closure U)ᶜ) n c).2 hsuppTail
      rw [map_add, map_add, ih hcgood hsuppTail]
      have hs : Finsupp.single σ a = a • Finsupp.single σ (1 : ℤ) := by
        ext x
        by_cases hx : x = σ <;> simp [hx]
      rw [hs, map_smul, map_smul, include_outsideLinear_single_good U n σ hgood]

/-- The complement corestriction commutes with the singular boundary on chains supported
outside `closure U`. -/
lemma outsideLinear_boundary_supported {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (c : SingularChain (n + 1) X)
    (hc : c ∈ chainsInSet ((closure U)ᶜ) (n + 1)) :
    chainBoundary (X := (Uᶜ : Set X)) n (outsideLinear U (n + 1) c) =
      outsideLinear U n (chainBoundary (X := X) n c) := by
  classical
  have hsupp := (mem_chainsInSet_iff_support ((closure U)ᶜ) (n + 1) c).1 hc
  induction c using Finsupp.induction with
  | zero => simp
  | @single_add σ a c hσ ha ih =>
      have hgood : Set.range σ ⊆ (closure U)ᶜ :=
        hsupp σ (support_head_of_single_add σ a c hσ ha)
      have hsuppTail : ∀ τ ∈ c.support, Set.range τ ⊆ (closure U)ᶜ := by
        intro τ hτ
        exact hsupp τ (support_tail_of_single_add σ τ a c hσ ha hτ)
      have hcgood : c ∈ chainsInSet ((closure U)ᶜ) (n + 1) :=
        (mem_chainsInSet_iff_support ((closure U)ᶜ) (n + 1) c).2 hsuppTail
      rw [map_add, map_add, map_add, ih hcgood hsuppTail]
      have hs : Finsupp.single σ a = a • Finsupp.single σ (1 : ℤ) := by
        ext x
        by_cases hx : x = σ <;> simp [hx]
      rw [hs]
      simp only [map_smul]
      rw [outsideLinear_partial_single_good U n σ hgood]
      simp only [map_add, map_smul]

/-! # Supplemental JCT-3 — subdivision closeout and analytic smallness -/

/-! ## promote the completed analytic core and excision support chain map -/

/-- earlier development closed the affine/singular generator intertwining theorem; hence the
universal subdivision power estimate is now unconditional. -/
lemma universalSubdivisionMeshPowerBound_holds : UniversalSubdivisionMeshPowerBound :=
  universalSubdivisionMeshPowerBound_from_generatorIntertwining

/-- Realization commutes with one barycentric subdivision step on every affine chain. -/
lemma linRealizeSubdivisionIntertwining_holds : LinRealizeSubdivisionIntertwining :=
  linRealizeSubdivisionIntertwining_of_single generator_intertwining

/-- The universal subdivision mesh decays to zero. -/
lemma universalSubdivisionDecayCore_holds : UniversalSubdivisionDecayCore :=
  universalSubdivisionDecayCore_of_powerBound universalSubdivisionMeshPowerBound_holds

/-- Universal barycentric subdivision mesh tends below every positive threshold. -/
lemma universalSubdivisionMeshEventuallyBelow_holds : UniversalSubdivisionMeshEventuallyBelow :=
  universalSubdivisionMeshEventuallyBelow_of_powerBound
    universalSubdivisionMeshPowerBound_holds

/-- The corrected open-cover analytic core is fully closed. -/
lemma openCoverSmallSimplicesAnalyticCore_holds :
    OpenCoverSmallSimplicesAnalyticCore :=
  openCoverSmallSimplicesAnalyticCore_of_mesh
    universalSubdivisionMeshEventuallyBelow_holds

/-- Consequently every singular simplex becomes stably subordinate to any open cover
of the ambient space after enough barycentric subdivisions. -/
lemma iteratedSubdivisionEventuallySmallStable_holds
    {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) (hopen : ∀ V ∈ U, IsOpen V)
    (hcover : Set.univ ⊆ ⋃₀ U) :
    IteratedSubdivisionEventuallySmallStable U :=
  iteratedSubdivisionEventuallySmallStable_of_mesh
    universalSubdivisionMeshEventuallyBelow_holds U hopen hcover

/-- Named production form of the complement-corestriction boundary theorem. -/
lemma outsideClosureCorestriction_commutes_boundary
    {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (c : SingularChain (n + 1) X)
    (hc : c ∈ chainsInSet ((closure U)ᶜ) (n + 1)) :
    chainBoundary (X := (Uᶜ : Set X)) n
        (outsideLinear U (n + 1) c) =
      outsideLinear U n
        (chainBoundary (X := X) n c) :=
  outsideLinear_boundary_supported U n c hc

open Classical

variable {X : Type*} [TopologicalSpace X]

/-! ## §0  `subdivide` in degree 0 is the identity -/

theorem subdivide_deg0 : subdivide (X := X) 0 = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro σ a
  rw [show (Finsupp.single σ a) = a • Finsupp.single σ 1 by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, subdivide_single,
    LinearMap.id_apply]
  congr 1
  show subdivideSimplex 0 σ = Finsupp.single σ 1
  unfold subdivideSimplex universalSubdivision
  rw [linSubdivide_zero, LinearMap.id_apply, linRealizeChain_single, chainMap_single,
    linStdVertices_realize_holds, ContinuousMap.comp_id]

theorem iterateSubdivide_deg0 (m : ℕ) :
    iterateSubdivide (X := X) 0 m = LinearMap.id := by
  induction m with
  | zero => exact iterateSubdivide_zero 0
  | succ k ih =>
      apply LinearMap.ext; intro c
      rw [iterateSubdivide_succ_apply, ih, LinearMap.id_apply,
        show subdivide (X := X) 0 = LinearMap.id from subdivide_deg0, LinearMap.id_apply]

lemma simplexDiam_mono_range {X : Type*} [PseudoMetricSpace X]
    {n m : ℕ} {σ : SingularSimplex n X} {τ : SingularSimplex m X}
    (hsub : Set.range τ ⊆ Set.range σ) :
    simplexDiam τ ≤ simplexDiam σ := by
  exact Metric.diam_mono hsub (simplexRange_isBounded σ)

lemma smallSimplex_mono_range {X : Type*} [TopologicalSpace X]
    (U : Set (Set X)) {n m : ℕ} {σ : SingularSimplex n X} {τ : SingularSimplex m X}
    (hσ : SmallSimplex U σ) (hsub : Set.range τ ⊆ Set.range σ) :
    SmallSimplex U τ := by
  rcases hσ with ⟨V, hVU, hV⟩
  exact ⟨V, hVU, hsub.trans hV⟩

/-! ## §1  `subdivide` and `subdivideHomotopy` preserve smallness -/

theorem subdivideSimplex_mem_smallChains {U : Set (Set X)} {n : ℕ}
    {σ : SingularSimplex n X} (hσ : SmallSimplex U σ) :
    subdivideSimplex n σ ∈ smallChains U n := by
  unfold subdivideSimplex
  rw [chainMap, Finsupp.lmapDomain_apply]
  refine chain_mem_smallChains_of_support_small U n _ (fun τ hτ => ?_)
  obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hτ)
  exact smallSimplex_mono_range U hσ (by rintro _ ⟨t, rfl⟩; exact ⟨ρ t, rfl⟩)

theorem subdivideHomotopySimplex_mem_smallChains {U : Set (Set X)} {n : ℕ}
    {σ : SingularSimplex n X} (hσ : SmallSimplex U σ) :
    subdivideHomotopySimplex n σ ∈ smallChains U (n + 1) := by
  unfold subdivideHomotopySimplex
  rw [chainMap, Finsupp.lmapDomain_apply]
  refine chain_mem_smallChains_of_support_small U (n + 1) _ (fun τ hτ => ?_)
  obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hτ)
  exact smallSimplex_mono_range U hσ (by rintro _ ⟨t, rfl⟩; exact ⟨ρ t, rfl⟩)

theorem subdivide_mem_smallChains {U : Set (Set X)} {n : ℕ} {c : SingularChain n X}
    (hc : c ∈ smallChains U n) : subdivide n c ∈ smallChains U n := by
  refine Submodule.span_induction (p := fun x _ => subdivide n x ∈ smallChains U n)
    ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [subdivide_single]; exact subdivideSimplex_mem_smallChains hσ
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem iterateSubdivide_mem_smallChains {U : Set (Set X)} {n m : ℕ} {c : SingularChain n X}
    (hc : c ∈ smallChains U n) : iterateSubdivide n m c ∈ smallChains U n := by
  induction m with
  | zero => rwa [iterateSubdivide_zero, LinearMap.id_apply]
  | succ k ih => rw [iterateSubdivide_succ_apply]; exact subdivide_mem_smallChains ih

theorem subdivideHomotopy_mem_smallChains {U : Set (Set X)} {n : ℕ} {c : SingularChain n X}
    (hc : c ∈ smallChains U n) : subdivideHomotopy n c ∈ smallChains U (n + 1) := by
  refine Submodule.span_induction (p := fun x _ => subdivideHomotopy n x ∈ smallChains U (n + 1))
    ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [subdivideHomotopy_single]; exact subdivideHomotopySimplex_mem_smallChains hσ
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-! ## §2  Telescoped subdivision homotopy, small version -/

/-- `Sᵐ c − c` bounds *within the small subcomplex* when `c` is a small cycle
in positive degree.  Same induction as
`iterateSubdivide_cycle_difference_mem_boundaries_succ`, tracking smallness of
the bounding chain (`subdivideHomotopy` preserves smallness). -/
theorem iterateSubdivide_cycle_diff_smallBoundary_succ {U : Set (Set X)} (m n : ℕ)
    (c : smallChains U (n + 1)) (hc : chainBoundary (X := X) n (c : SingularChain (n + 1) X) = 0) :
    ∃ e : smallChains U (n + 2),
      chainBoundary (X := X) (n + 1) (e : SingularChain (n + 2) X)
        = iterateSubdivide (X := X) (n + 1) m (c : SingularChain (n + 1) X)
          - (c : SingularChain (n + 1) X) := by
  induction m with
  | zero =>
      refine ⟨0, ?_⟩
      simp [iterateSubdivide_zero]
  | succ k ih =>
      obtain ⟨e, he⟩ := ih
      -- cycle at depth k
      have hcyc : chainBoundary (X := X) n
          (iterateSubdivide (X := X) (n + 1) k (c : SingularChain (n + 1) X)) = 0 :=
        iterateSubdivide_preserves_cycles_succ (X := X) k n _ hc
      -- one-step: subdivide (Sᵏ c) − Sᵏ c = ∂ (D (Sᵏ c))
      have hstep : chainBoundary (X := X) (n + 1)
            (subdivideHomotopy (X := X) (n + 1)
              (iterateSubdivide (X := X) (n + 1) k (c : SingularChain (n + 1) X)))
          = subdivide (X := X) (n + 1)
              (iterateSubdivide (X := X) (n + 1) k (c : SingularChain (n + 1) X))
            - iterateSubdivide (X := X) (n + 1) k (c : SingularChain (n + 1) X) := by
        have h := LinearMap.congr_fun (subdivideHomotopy_id (X := X) n)
          (iterateSubdivide (X := X) (n + 1) k (c : SingularChain (n + 1) X))
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply] at h
        rw [hcyc, map_zero, add_zero] at h
        exact h
      -- Sᵏ c is small
      have hSkc_small : iterateSubdivide (X := X) (n + 1) k (c : SingularChain (n + 1) X)
          ∈ smallChains U (n + 1) := iterateSubdivide_mem_smallChains c.2
      -- D (Sᵏ c) is small
      have hD_small : subdivideHomotopy (X := X) (n + 1)
          (iterateSubdivide (X := X) (n + 1) k (c : SingularChain (n + 1) X))
          ∈ smallChains U (n + 2) := subdivideHomotopy_mem_smallChains hSkc_small
      refine ⟨⟨_, Submodule.add_mem _ hD_small e.2⟩, ?_⟩
      simp only [map_add, hstep, he, iterateSubdivide_succ_apply]
      abel


/-! ## §3  Surjectivity and injectivity of `smallHomologyInclusion` -/

/-- `Sᵐ z − z` is an ordinary boundary for every `z` (cycle or not in deg 0;
cycle in positive degree). -/
theorem iterateSubdivide_diff_mem_boundaries {n m : ℕ} (z : SingularChain n X)
    (hz : z ∈ cycles (X := X) n) :
    iterateSubdivide (X := X) n m z - z ∈ boundaries (X := X) n := by
  cases n with
  | zero =>
      rw [show iterateSubdivide (X := X) 0 m z = z from
        LinearMap.congr_fun (iterateSubdivide_deg0 m) z, sub_self]
      exact Submodule.zero_mem _
  | succ k =>
      exact iterateSubdivide_cycle_difference_mem_boundaries_succ m k z
        (by simpa only [cycles, LinearMap.mem_ker] using hz)

theorem surjective_holds : SmallHomologyInclusionSurjectiveFromSubdivision.{0} := by
  intro X _ U hsmall n z0
  induction z0 using Submodule.Quotient.induction_on with
  | H zc =>
    obtain ⟨z, hz⟩ := zc
    obtain ⟨m, hSz_small⟩ := hsmall n z
    have hSz_cyc : (⟨iterateSubdivide (X := X) n m z, hSz_small⟩ : smallChains U n)
        ∈ smallCycles U n := by
      cases n with
      | zero => trivial
      | succ k =>
          apply Subtype.ext
          rw [smallBoundary_coe]
          exact iterateSubdivide_preserves_cycles_succ (X := X) m k z
            (by simpa only [cycles, LinearMap.mem_ker] using hz)
    refine ⟨Submodule.Quotient.mk ⟨⟨iterateSubdivide (X := X) n m z, hSz_small⟩, hSz_cyc⟩, ?_⟩
    show smallHomologyInclusion (X := X) U n (Submodule.Quotient.mk _) = Submodule.Quotient.mk _
    rw [smallHomologyInclusion, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
      AddSubgroupClass.coe_sub]
    have hcoe : ((smallCycleInclusion U n
        ⟨⟨iterateSubdivide (X := X) n m z, hSz_small⟩, hSz_cyc⟩ : cycles (X := X) n) : SingularChain n X)
        = iterateSubdivide (X := X) n m z := by cases n <;> rfl
    rw [hcoe]
    exact iterateSubdivide_diff_mem_boundaries (n := n) (m := m) z hz

private theorem smallHomInc_mk_zero_iff {X : Type*} [TopologicalSpace X]
    {U : Set (Set X)} {n : ℕ} (sc : smallCycles U n) :
    smallHomologyInclusion (X := X) U n (Submodule.Quotient.mk sc) = 0 ↔
      ((sc : smallChains U n) : SingularChain n X) ∈ boundaries (X := X) n := by
  rw [smallHomologyInclusion, Submodule.liftQ_apply, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype]
  constructor
  · intro h; exact by cases n <;> exact h
  · intro h; exact by cases n <;> exact h

theorem injective_holds : SmallHomologyInclusionInjectiveFromSubdivision.{0} := by
  intro X _ U hsmall n
  rw [injective_iff_map_eq_zero]
  intro x0 hx0
  induction x0 using Submodule.Quotient.induction_on with
  | H sc =>
    rw [smallHomInc_mk_zero_iff] at hx0
    obtain ⟨d, hd⟩ := hx0            -- hd : chainBoundary n d = ((sc : smallChains U n) : SingularChain n X)
    obtain ⟨m, hSd_small⟩ := hsmall (n + 1) d
    set scC : SingularChain n X := ((sc : smallChains U n) : SingularChain n X) with hscC
    have hbd : chainBoundary (X := X) n (iterateSubdivide (X := X) (n + 1) m d)
        = iterateSubdivide (X := X) n m scC := by
      have h := LinearMap.congr_fun (iterateSubdivide_boundary (X := X) n m) d
      simp only [LinearMap.comp_apply] at h
      rw [← h, hd]
    have hSscMem : iterateSubdivide (X := X) n m scC ∈ smallChains U n :=
      iterateSubdivide_mem_smallChains sc.1.2
    have hSsc_bd :
        (⟨iterateSubdivide (X := X) n m scC, hSscMem⟩ : smallChains U n) ∈ smallBoundaries U n :=
      ⟨⟨iterateSubdivide (X := X) (n + 1) m d, hSd_small⟩,
        Subtype.ext (by rw [smallBoundary_coe, hbd])⟩
    have hdiff_bd :
        (sc.1 - ⟨iterateSubdivide (X := X) n m scC, hSscMem⟩ : smallChains U n)
          ∈ smallBoundaries U n := by
      cases n with
      | zero =>
          have : (sc.1 - ⟨iterateSubdivide (X := X) 0 m scC, hSscMem⟩ : smallChains U 0) = 0 := by
            apply Subtype.ext
            show (sc.1 : SingularChain 0 X) - iterateSubdivide (X := X) 0 m scC
              = ((0 : smallChains U 0) : SingularChain 0 X)
            rw [LinearMap.congr_fun (iterateSubdivide_deg0 (X := X) m) scC]
            show scC - scC = ((0 : smallChains U 0) : SingularChain 0 X)
            simp
          rw [this]; exact Submodule.zero_mem _
      | succ k =>
          have hkercyc : (sc.1 : smallChains U (k + 1)) ∈ LinearMap.ker (smallBoundary U k) := sc.2
          rw [LinearMap.mem_ker] at hkercyc
          have hsccyc : chainBoundary (X := X) k ((sc.1 : smallChains U (k + 1)) : SingularChain (k + 1) X) = 0 := by
            have := congrArg Subtype.val hkercyc
            rwa [smallBoundary_coe] at this
          obtain ⟨e, he⟩ :=
            iterateSubdivide_cycle_diff_smallBoundary_succ (X := X) m k sc.1 hsccyc
          refine ⟨-e, ?_⟩
          apply Subtype.ext
          have hcoe : ((smallBoundary U (k + 1) (-e) : smallChains U (k + 1)) : SingularChain (k + 1) X)
              = - chainBoundary (X := X) (k + 1) (e : SingularChain (k + 2) X) := by
            rw [map_neg]; simp [smallBoundary_coe]
          rw [hcoe, he]
          simp only [AddSubgroupClass.coe_sub, hscC]
          abel
    have hsub : (sc.1 : smallChains U n) ∈ smallBoundaries U n := by
      have := Submodule.add_mem _ hdiff_bd hSsc_bd
      simpa using this
    rw [Submodule.Quotient.mk_eq_zero]
    exact hsub

/-! ## §4  `SmallChainsComputeHomology` for every open cover -/

theorem smallChainsComputeHomology_holds
    {X : Type} [TopologicalSpace X] (U : Set (Set X))
    (hopen : ∀ V ∈ U, IsOpen V) (hcover : Set.univ ⊆ ⋃₀ U) :
    SmallChainsComputeHomology U := by
  have hsmall : EveryChainEventuallySmall U :=
    everyChainEventuallySmall_of_stable
      (iteratedSubdivisionEventuallySmallStable_holds U hopen hcover)
  exact smallChainsComputeHomology_of_subdivision_closeout
    surjective_holds injective_holds U hsmall

-- ============================================================
-- ============================================================

/-!
# `SingletonSmallHomologyIsSubspaceHomology`

The last open algebra seam of the ordinary Mayer–Vietoris window
(`MayerVietorisPairHomologyProductComparison` is already `..._holds`; the four
`SmallChainsComputeHomology` covers are earlier development):

  `SingletonSmallHomologyIsSubspaceHomology W`
    = ∀ n, Nonempty (SmallHomology {W} n ≃ₗ Homology n W)

`SmallHomology {W} n` is (definitionally) the homology of `chainsInSet W`,
so it suffices to build

  `chainsInSetHomologyEquiv W n : ChainsInSetHomology W n ≃ₗ[ℤ] Homology n W`

from the strict chain isomorphism `chainsInSet W ≅ SingularChain n ↥W`
(`chainMap` of the subtype inclusion `↥W ↪ X`, which is injective with range
exactly `chainsInSet W n`).  No subdivision, no analysis.

Source: the "chains supported in a subspace compute that subspace's homology"
fact — Hatcher §2.1 (the inclusion of subspace chains); Spanier §4.1.
-/


/-! # Supplemental JCT-4 — excision, chain equivalence, and subspace comparison -/

/-! ## supported complement corestriction as an honest chain-level map -/

/-- Corestriction, now with its natural supported domain made explicit.  This is the
chain-level map needed for the inverse direction in small relative excision. -/
noncomputable def outsideSupportedLinear {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) :
    chainsInSet ((closure U)ᶜ) n →ₗ[ℤ] SingularChain n (Uᶜ : Set X) where
  toFun c := outsideLinear U n (c : SingularChain n X)
  map_add' c d := by
    simp
  map_smul' a c := by
    simp

/-- Inclusion back into the ambient space is a left inverse on the supported domain. -/
lemma include_outsideSupportedLinear {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ) (c : chainsInSet ((closure U)ᶜ) n) :
    chainMap n (subspaceInclusion (X := X) Uᶜ)
        (outsideSupportedLinear U n c) = (c : SingularChain n X) := by
  exact include_outsideLinear_supported U n c c.property

/-- The supported corestriction commutes with boundary. -/
lemma outsideSupportedLinear_boundary {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ)
    (c : chainsInSet ((closure U)ᶜ) (n + 1)) :
    chainBoundary (X := (Uᶜ : Set X)) n
        (outsideSupportedLinear U (n + 1) c) =
      outsideSupportedLinear U n
        (chainsInSetBoundary ((closure U)ᶜ) n c) := by
  exact outsideLinear_boundary_supported U n c c.property

/-- The two previous lemmas package the precise chain-map infrastructure needed before
quotient descent in small relative excision. -/
def OutsideSupportedCorestrictionChainPackage : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (U : Set X) (n : ℕ)
    (c : chainsInSet ((closure U)ᶜ) (n + 1)),
    chainMap (n + 1) (subspaceInclusion (X := X) Uᶜ)
        (outsideSupportedLinear U (n + 1) c) = (c : SingularChain (n + 1) X) ∧
    chainBoundary (X := (Uᶜ : Set X)) n
        (outsideSupportedLinear U (n + 1) c) =
      outsideSupportedLinear U n
        (chainsInSetBoundary ((closure U)ᶜ) n c)

lemma outsideSupportedCorestrictionChainPackage_holds :
    OutsideSupportedCorestrictionChainPackage := by
  intro X _ U n c
  exact ⟨include_outsideSupportedLinear U (n + 1) c,
    outsideSupportedLinear_boundary U n c⟩




lemma outsideSupported_boundary_comm
    {X : Type*} [TopologicalSpace X]
    (U : Set X) (n : ℕ)
    (c : chainsInSet ((closure U)ᶜ) (n+1)) :
    chainBoundary (X := (Uᶜ : Set X)) n (outsideSupportedLinear U (n+1) c) =
      outsideSupportedLinear U n (chainsInSetBoundary ((closure U)ᶜ) n c) :=
  outsideSupportedLinear_boundary U n c


lemma chainsInSet_univ_eq_top {X : Type*} [TopologicalSpace X] (n : ℕ) :
    chainsInSet (Set.univ : Set X) n = ⊤ := by
  ext c
  constructor <;> intro h
  · trivial
  · rw [mem_chainsInSet_iff_support]
    intro σ hσ x hx
    trivial




lemma chainsInSet_mono {U V : Set X} (hUV : U ⊆ V) (n : ℕ) :
    chainsInSet U n ≤ chainsInSet V n := by
  intro c hc
  rw [mem_chainsInSet_iff_support] at hc ⊢
  intro σ hσ x hx
  exact hUV (hc σ hσ hx)


noncomputable def chainsInSetInclusion {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hUV : U ⊆ V) (n : ℕ) :
    chainsInSet U n →ₗ[ℤ] chainsInSet V n where
  toFun c := ⟨c, chainsInSet_mono hUV n c.property⟩
  map_add' c d := by apply Subtype.ext; rfl
  map_smul' a c := by apply Subtype.ext; rfl


lemma chainsInSetInclusion_boundary {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hUV : U ⊆ V) (n : ℕ) :
    (chainsInSetBoundary V n).comp (chainsInSetInclusion hUV (n+1)) =
      (chainsInSetInclusion hUV n).comp (chainsInSetBoundary U n) := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  rfl


noncomputable def supportedInclusion {U V : Set X}
    (hUV : U ⊆ V) (n : ℕ) :
    chainsInSet U n →ₗ[ℤ] chainsInSet V n where
  toFun c := ⟨c, chainsInSet_mono hUV n c.property⟩
  map_add' c d := by apply Subtype.ext; rfl
  map_smul' a c := by apply Subtype.ext; rfl


lemma supportedInclusion_boundary {U V : Set X}
    (hUV : U ⊆ V) (n : ℕ) :
    (chainsInSetBoundary V n).comp (supportedInclusion hUV (n+1)) =
      (supportedInclusion hUV n).comp (chainsInSetBoundary U n) := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  rfl


lemma supportedInclusion_boundary_apply {U V : Set X}
    (hUV : U ⊆ V) (n : ℕ) (c : chainsInSet U (n+1)) :
    chainsInSetBoundary V n (supportedInclusion hUV (n+1) c) =
      supportedInclusion hUV n (chainsInSetBoundary U n c) := by
  have h := LinearMap.congr_fun (supportedInclusion_boundary hUV n) c
  simpa [LinearMap.comp_apply] using h


lemma chainsInSet_inter_le_left (U V : Set X) (n : ℕ) :
    chainsInSet (U ∩ V) n ≤ chainsInSet U n :=
  chainsInSet_mono Set.inter_subset_left n


lemma chainsInSet_inter_le_right (U V : Set X) (n : ℕ) :
    chainsInSet (U ∩ V) n ≤ chainsInSet V n :=
  chainsInSet_mono Set.inter_subset_right n


noncomputable def supportedChainInclusion {U V : Set X} (hUV : U ⊆ V) (n : ℕ) :
    chainsInSet U n →ₗ[ℤ] chainsInSet V n :=
  supportedInclusion hUV n


lemma supportedChainInclusion_boundary {U V : Set X} (hUV : U ⊆ V)
    (n : ℕ) :
    (chainsInSetBoundary V n).comp (supportedChainInclusion hUV (n+1)) =
      (supportedChainInclusion hUV n).comp (chainsInSetBoundary U n) := by
  exact supportedInclusion_boundary hUV n


noncomputable def supportedCycleInclusion {U V : Set X}
    (hUV : U ⊆ V) (n : ℕ) :
    chainsInSetCycles U n →ₗ[ℤ] chainsInSetCycles V n :=
  ((supportedInclusion hUV n).comp (chainsInSetCycles U n).subtype).codRestrict
    (chainsInSetCycles V n) (fun c => by
      cases n with
      | zero => trivial
      | succ n =>
          change chainsInSetBoundary V n (supportedInclusion hUV (n+1) c) = 0
          rw [supportedInclusion_boundary_apply hUV n,
              LinearMap.mem_ker.mp c.property, map_zero])


lemma supportedCycleInclusion_boundary {U V : Set X}
    (hUV : U ⊆ V) (n : ℕ)
    (c : (chainsInSetBoundaries U n).comap (chainsInSetCycles U n).subtype) :
    supportedCycleInclusion hUV n c ∈
      (chainsInSetBoundaries V n).comap (chainsInSetCycles V n).subtype := by
  rcases c.property with ⟨d, hd⟩
  refine ⟨supportedInclusion hUV (n+1) d, ?_⟩
  change chainsInSetBoundary V n (supportedInclusion hUV (n+1) d) =
    (supportedCycleInclusion hUV n c : chainsInSet V n)
  rw [supportedInclusion_boundary_apply hUV n]
  rw [hd]
  rfl


noncomputable def supportedHomologyMap {U V : Set X}
    (hUV : U ⊆ V) (n : ℕ) :
    ChainsInSetHomology U n →ₗ[ℤ] ChainsInSetHomology V n :=
  ((chainsInSetBoundaries U n).comap (chainsInSetCycles U n).subtype).liftQ
    (((chainsInSetBoundaries V n).comap (chainsInSetCycles V n).subtype).mkQ.comp
      (supportedCycleInclusion hUV n))
    (by
      intro c hc
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
      exact supportedCycleInclusion_boundary hUV n ⟨c, hc⟩)


noncomputable def supportedHomologyInclusion {U V : Set X} (hUV : U ⊆ V) (n : ℕ) :
    ChainsInSetHomology U n →ₗ[ℤ] ChainsInSetHomology V n :=
  supportedHomologyMap hUV n


noncomputable def supportedChainMapOfSubset {U V : Set X}
    (hUV : U ⊆ V) (n : ℕ) : chainsInSet U n →ₗ[ℤ] chainsInSet V n :=
  supportedChainInclusion hUV n


lemma supportedChainMapOfSubset_boundary {U V : Set X}
    (hUV : U ⊆ V) (n : ℕ) :
    supportedChainMapOfSubset hUV n ∘ₗ chainsInSetBoundary U n =
      chainsInSetBoundary V n ∘ₗ supportedChainMapOfSubset hUV (n+1) :=
  supportedChainInclusion_boundary hUV n


noncomputable def supportedHomologyMapOfSubset {U V : Set X}
    (hUV : U ⊆ V) (n : ℕ) :
    ChainsInSetHomology U n →ₗ[ℤ] ChainsInSetHomology V n :=
  supportedHomologyInclusion hUV n


structure SupportedPair (X : Type*) [TopologicalSpace X] where
  small : Set X
  large : Set X
  inclusion : small ⊆ large

namespace SupportedPair

noncomputable def chainMap (P : SupportedPair X) (n : ℕ) :
    chainsInSet P.small n →ₗ[ℤ] chainsInSet P.large n :=
  supportedChainMapOfSubset P.inclusion n

noncomputable def homologyMap (P : SupportedPair X) (n : ℕ) :
    ChainsInSetHomology P.small n →ₗ[ℤ] ChainsInSetHomology P.large n :=
  supportedHomologyMapOfSubset P.inclusion n

lemma chainMap_boundary (P : SupportedPair X) (n : ℕ) :
    P.chainMap n ∘ₗ chainsInSetBoundary P.small n =
      chainsInSetBoundary P.large n ∘ₗ P.chainMap (n+1) :=
  supportedChainMapOfSubset_boundary P.inclusion n

end SupportedPair


abbrev ExcisionTargetA (A U : Set X) : Set (Uᶜ : Set X) :=
  Subtype.val ⁻¹' A


abbrev ExcisionTargetCover (A U : Set X) : Set (Set (Uᶜ : Set X)) :=
  excisionSmallCover (ExcisionTargetA A U) (∅ : Set (Uᶜ : Set X))


theorem complementChain_mem_univ
    (U : Set X) (n : ℕ) (c : SingularChain n (Uᶜ : Set X)) :
    c ∈ chainsInSet (Set.univ : Set (Uᶜ : Set X)) n := by
  rw [chainsInSet_univ_eq_top]
  trivial


theorem complementChain_mem_targetSmall
    (A U : Set X) (n : ℕ) (c : SingularChain n (Uᶜ : Set X)) :
    c ∈ smallChains (ExcisionTargetCover A U) n := by
  apply chainsInSet_le_mvSmallChains_left
  simpa using complementChain_mem_univ U n c


end Foundations.Homology.ExcisionSupportBundles
