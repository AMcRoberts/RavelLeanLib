/- Ravel Project, various models
Vanishing in one fixed linear system along the increasing original orbit kernels. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitKernelClosure
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceSections

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames

open AlgebraicGeometry CategoryTheory Matrix Betti TopologicalSpace
open scoped CategoryTheory.MonObj BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem finite_system_stabilizes {F E : Type} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (V : ℕ → Submodule F E)
    (anti : Antitone V) : ∃ n, ∀ m ≥ n, V m = V n := by
  obtain ⟨n,h⟩ := IsArtinian.monotone_stabilizes
    (⟨V,anti⟩ : ℕ →o (Submodule F E)ᵒᵈ)
  exact ⟨n,fun m hm => (h m hm).symm⟩

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis H

variable {I J : Type} [Fintype J] {U : I → (totalSpace A).Opens} {B : Cocycle U}

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem origin_section_mem {x : Quad A} {O : (totalSpace A).Opens}
    (hx : originEvaluate A x ∈ O) : ⊤ ≤ (orderedPoint A x).left ⁻¹ᵁ O := by
  intro y _
  have : Subsingleton closedOrigin.left := inferInstanceAs (Subsingleton (Spec (.of Closure)))
  have e : y = IsLocalRing.closedPoint Closure := Subsingleton.elim _ _
  rw [e]
  exact hx

private def originSectionEval (x : Quad A) {O : (totalSpace A).Opens}
    (hx : originEvaluate A x ∈ O) : Γ(totalSpace A,O) →+* Closure :=
  sectionAt (orderedPoint A x).left (origin_section_mem A hx)

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem originSectionEval_scalar (x : Quad A) {O : (totalSpace A).Opens}
    (hx : originEvaluate A x ∈ O) (c : Closure) :
    originSectionEval A x hx ((totalBase A).appLE ⊤ O
      (by rw [Scheme.Hom.preimage_top]; exact le_top) ((Scheme.ΓSpecIso (.of Closure)).inv c)) = c := by
  let a := (orderedPoint A x).left
  have ea : a ≫ totalBase A = 𝟙 _ := (orderedPoint A x).w
  let hs : O ≤ (totalBase A) ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
  let ht : ⊤ ≤ a ⁻¹ᵁ O := origin_section_mem A hx
  change (((Scheme.ΓSpecIso (.of Closure)).inv ≫
      ((totalBase A).appLE ⊤ O hs ≫ a.appLE O ⊤ ht)) ≫ (Scheme.ΓSpecIso (.of Closure)).hom) c = c
  rw [Scheme.Hom.appLE_comp_appLE]
  have eq : (a ≫ totalBase A).appLE ⊤ ⊤ _ = (a ≫ totalBase A).appTop := Scheme.Hom.appLE_eq_app _
  rw [eq, ea, Scheme.Hom.id_appTop]
  let e := Scheme.ΓSpecIso (.of Closure)
  change ((e.inv ≫ 𝟙 _) ≫ e.hom) c = c
  rw [Category.comp_id, Iso.inv_hom_id]
  rfl

private def originLinearRead (s : J → BundleSection B) (i : I) (x : Quad A)
    (hx : originEvaluate A x ∈ U i) : (J → Closure) →ₗ[Closure] Closure where
  toFun c := ∑ j, c j * originSectionEval A x hx ((s j).value i)
  map_add' c e := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    change (∑ j, (r * c j) * originSectionEval A x hx ((s j).value i)) =
      r * ∑ j, c j * originSectionEval A x hx ((s j).value i)
    rw [Finset.mul_sum]
    simp only [mul_assoc]

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
private theorem originLinearRead_eval (s : J → BundleSection B) (i : I) (x : Quad A)
    (hx : originEvaluate A x ∈ U i) (c : J → Closure) :
    originLinearRead A s i x hx c =
      originSectionEval A x hx ((BundleSection.linearCombination (totalBase A) s c).value i) := by
  change (∑ j, c j * originSectionEval A x hx ((s j).value i)) =
    originSectionEval A x hx (∑ j, (totalBase A).appLE ⊤ (U i) _ ((Scheme.ΓSpecIso (.of Closure)).inv (c j)) *
      (s j).value i)
  simp only [map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· * originSectionEval A x hx ((s j).value i))
    (originSectionEval_scalar A x hx (c j)).symm

/-- Coefficients of one fixed system whose section vanishes on the nth
orbit kernel, read on every chart containing each geometric point. -/
def orbitSystemKernel (s : J → BundleSection B) (n : ℕ) : Submodule Closure (J → Closure) :=
  ⨅ (i : I) (x : {x : Quad A // x ∈ (K) n ∧ originEvaluate A x ∈ U i}),
    (originLinearRead A s i x.val x.property.2).ker

theorem orbitSystemKernel_antitone (s : J → BundleSection B) :
    Antitone (orbitSystemKernel A d s) := by
  intro m n mn c h
  simp only [orbitSystemKernel, Submodule.mem_iInf, LinearMap.mem_ker] at h ⊢
  intro i x
  exact h i ⟨x.val,kernel_mono A d.basis H mn x.property.1,x.property.2⟩

/-- Stabilization precedes any use of density, and the stabilized space
is exactly the space vanishing on the closure of the growing kernel. -/
theorem orbitSystemKernel_stabilizes (s : J → BundleSection B) :
    ∃ n₀, ∀ n ≥ n₀, orbitSystemKernel A d s n = orbitSystemKernel A d s n₀ :=
  finite_system_stabilizes (orbitSystemKernel A d s) (orbitSystemKernel_antitone A d s)

theorem orbitSystemKernel_closure (s : J → BundleSection B) (c : J → Closure) :
    (∀ n, c ∈ orbitSystemKernel A d s n) ↔
      orbitKernelClosure A d ⊆ ((BundleSection.linearCombination (totalBase A) s c).nonvanishing : Set _ )ᶜ := by
  let q := BundleSection.linearCombination (totalBase A) s c
  constructor
  · intro h
    apply closure_minimal _ q.nonvanishing.isOpen.isClosed_compl
    rintro _ ⟨v,⟨n,hn⟩,rfl⟩ mem
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp mem
    have hu : originEvaluate A v ∈ U i := (totalSpace A).basicOpen_le _ hi
    have e := h n
    simp only [orbitSystemKernel, Submodule.mem_iInf, LinearMap.mem_ker] at e
    have zero := (originLinearRead_eval A s i v hu c).symm.trans (e i ⟨v,hn,hu⟩)
    exact (sectionAt_eq_zero_iff (orderedPoint A v).left (origin_section_mem A hu) _).mp zero hi
  · intro h n
    simp only [orbitSystemKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i x
    rw [originLinearRead_eval]
    apply (sectionAt_eq_zero_iff (orderedPoint A x.val).left
      (origin_section_mem A x.property.2) _).mpr
    intro mem
    exact h (originEvaluate_mem_orbitKernelClosure A d x.property.1)
      (Opens.mem_iSup.mpr ⟨i,mem⟩)

/-- If the closed support is the full fourfold, every later kernel
detects the zero section in this fixed system. Dependencies among the
generating sections are allowed. -/
theorem fixed_system_zero_of_dense_kernel (s : J → BundleSection B)
    (dense : orbitKernelClosure A d = Set.univ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ c, c ∈ orbitSystemKernel A d s n →
      ∀ i, (BundleSection.linearCombination (totalBase A) s c).value i = 0 := by
  obtain ⟨n₀,hn₀⟩ := orbitSystemKernel_stabilizes A d s
  refine ⟨n₀,fun n hn c hc i => ?_⟩
  have all (m : ℕ) : c ∈ orbitSystemKernel A d s m := by
    have big : c ∈ orbitSystemKernel A d s (max n m) := by
      rw [hn₀ _ (hn.trans (le_max_left _ _)), ← hn₀ n hn]
      exact hc
    exact orbitSystemKernel_antitone A d s (le_max_right _ _) big
  have cl := (orbitSystemKernel_closure A d s c).mp all
  rw [dense, Set.univ_subset_iff] at cl
  have : IsIntegral (totalSpace A) := total_integral A
  apply eq_zero_of_basicOpen_eq_bot
  apply bot_unique
  intro x hx
  have out : x ∉ (BundleSection.linearCombination (totalBase A) s c).nonvanishing := by
    change x ∈ ((BundleSection.linearCombination (totalBase A) s c).nonvanishing : Set _)ᶜ
    rw [cl]
    trivial
  exact (out (Opens.mem_iSup.mpr ⟨i,hx⟩)).elim

/-- A fixed invariant neighbourhood for the unbounded tower cannot
remain a proper open when the orbit closure is dense. The proof uses a
translated kernel through a point of its closed complement. -/
theorem fixed_invariant_open_of_dense_kernel (U₀ : (totalSpace A).Opens)
    (dense : orbitKernelClosure A d = Set.univ) (hn : (U₀ : Set (totalSpace A)).Nonempty)
    (fixed : ∀ n, ∀ v ∈ (K) n, (originTranslate A v).left ⁻¹ᵁ U₀ = U₀) :
    U₀ = ⊤ := by
  have : JacobsonSpace (totalSpace A) := LocallyOfFiniteType.jacobsonSpace (totalBase A)
  by_contra notop
  have closed : IsClosed ((U₀ : Set (totalSpace A))ᶜ) := U₀.isOpen.isClosed_compl
  have nonempty : ((U₀ : Set (totalSpace A))ᶜ).Nonempty := by
    by_contra e
    apply notop
    ext x
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    by_contra h
    exact e ⟨x,h⟩
  obtain ⟨z,hz,cz⟩ := nonempty_inter_closedPoints nonempty closed.isLocallyClosed
  let a := pointOfClosedPoint (totalBase A) z cz
  let b : closedOrigin ⟶ totalObject A := Over.homMk a (pointOfClosedPoint_comp _ _ _)
  obtain ⟨w,ew⟩ := ordered_surj A b
  have ez : originEvaluate A w = z :=
    (congrArg (fun t : closedOrigin ⟶ totalObject A => t.left (IsLocalRing.closedPoint Closure)) ew).trans
      (pointOfClosedPoint_apply (totalBase A) z cz _)
  have sub : originEvaluate A '' {x : Quad A | ∃ u ∈ eventualKernel A d, x = u+w} ⊆
      (U₀ : Set (totalSpace A))ᶜ := by
    rintro _ ⟨x,⟨u,⟨n,hu⟩,rfl⟩,rfl⟩
    intro h
    have trans := originTranslate_evaluate A w u
    rw [add_comm w u] at trans
    have mem : originEvaluate A w ∈ (originTranslate A u).left ⁻¹ᵁ U₀ := by
      change (originTranslate A u).left (originEvaluate A w) ∈ U₀
      rw [trans]
      exact h
    rw [fixed n u hu, ez] at mem
    exact hz mem
  have all := closure_minimal sub closed
  rw [orbitKernelClosure_translate A d w,dense,Set.image_univ] at all
  have : IsIso (originTranslate A w).left :=
    (Over.forget _).map_isIso (originTranslationIso A w).hom
  obtain ⟨x,hx⟩ := hn
  exact all ((originTranslate A w).left.surjective x) hx

/-- A section in one fixed system cannot separate the zero kernel coset
from a translate at arbitrarily large depths once the closure is dense. -/
theorem fixed_system_no_late_separator (s : J → BundleSection B)
    (dense : orbitKernelClosure A d = Set.univ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ c : J → Closure,
      (∀ u ∈ (K) n, originEvaluate A u ∉
        (BundleSection.linearCombination (totalBase A) s c).nonvanishing) →
      ∀ v : Quad A, originEvaluate A v ∉
        (BundleSection.linearCombination (totalBase A) s c).nonvanishing := by
  obtain ⟨n₀,h⟩ := fixed_system_zero_of_dense_kernel A d s dense
  refine ⟨n₀,fun n hn c van v => ?_⟩
  have ker : c ∈ orbitSystemKernel A d s n := by
    simp only [orbitSystemKernel, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i x
    rw [originLinearRead_eval]
    apply (sectionAt_eq_zero_iff (orderedPoint A x.val).left
      (origin_section_mem A x.property.2) _).mpr
    intro mem
    exact van x.val x.property.1 (Opens.mem_iSup.mpr ⟨i,mem⟩)
  have zero := h n hn c ker
  intro mem
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp mem
  rw [zero i, Scheme.basicOpen_zero] at hi
  exact hi

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface.LineBundleFrames
