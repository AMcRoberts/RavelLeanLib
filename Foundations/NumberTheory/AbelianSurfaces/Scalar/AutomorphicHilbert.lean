/- Ravel Project, various models
The unitary translation action and closed discrete constituents in
L². Constant terms are imposed on representatives and all their
translates before taking the closed span, never on a.e. classes. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SphericalOccurrence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
open MeasureTheory Filter
open scoped InnerProductSpace
noncomputable section
variable {X G : Type} [MeasurableSpace X] [Group G] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]

def regular (G : Type) [Group G] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] : G →* Module.End ℂ (Lp ℂ 2 μ) where
  toFun g := Lp.compMeasurePreservingₗ ℂ (g⁻¹ • ·) (measurePreserving_smul g⁻¹ μ)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving v (measurePreserving_smul (1:G)⁻¹ μ)).trans
      (by simp; exact EventuallyEq.rfl)
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    have e : (fun x : X => (g*h)⁻¹ • x) = (h⁻¹ • ·) ∘ (g⁻¹ • ·) := by
      funext x; simp [mul_smul]
    change Lp.compMeasurePreserving _ _ v = _
    simp only [e]
    exact Lp.compMeasurePreserving_comp_apply v (measurePreserving_smul h⁻¹ μ)
      (measurePreserving_smul g⁻¹ μ)

theorem regular_inner (g : G) (x y : Lp ℂ 2 μ) :
    ⟪regular μ G g x,regular μ G g y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_smul g⁻¹ μ)).inner_map_map x y

theorem regular_cont (g : G) : Continuous (regular μ G g) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_smul g⁻¹ μ)).continuous

omit [SMulInvariantMeasure G X μ] in
theorem toLp_sum {I : Type} (s : Finset I) (f : I → X → ℂ)
    (mem : ∀ i, MemLp (f i) 2 μ) (all : MemLp (∑ i ∈ s, f i) 2 μ) :
    (∑ i ∈ s, (mem i).toLp (f i)) = all.toLp _ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have sub : MemLp (∑ i ∈ s, f i) 2 μ := by
      rw [show (∑ i ∈ s, f i) = (fun a => ∑ i ∈ s, f i a) by funext a; rw [Finset.sum_apply]]
      exact memLp_finsetSum _ (fun i _ => mem i)
    rw [Finset.sum_insert ha,ih sub,← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (by rw [Finset.sum_insert ha])

theorem hecke_l2 {I : Type} [Fintype I] (g : I → G) (f : X → ℂ)
    (hf : MemLp f 2 μ) (c : ℂ) (law : ∀ x, ∑ i, f ((g i)⁻¹ • x) = c * f x) :
    ∑ i, regular μ G (g i) (hf.toLp f) = c • hf.toLp f := by
  let a : I → X → ℂ := fun i x => f ((g i)⁻¹ • x)
  have h (i) : MemLp (a i) 2 μ := hf.comp_measurePreserving (measurePreserving_smul (g i)⁻¹ μ)
  have eq : (∑ i, a i) = c • f := by funext x; rw [Finset.sum_apply]; exact law x
  have m : MemLp (∑ i, a i) 2 μ := eq.symm ▸ hf.const_smul c
  change (∑ i, (h i).toLp (a i)) = _
  rw [toLp_sum μ _ a h m,← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq eq)

variable {P : Type} {Y : P → Type} [∀ p, MeasurableSpace (Y p)] (ν : ∀ p, Measure (Y p)) (sample : ∀ p, Y p → X)

/-- Each sample parametrizes an integration orbit. Integrability is
required because the Bochner integral otherwise defaults to zero. -/
def vanishes (G : Type) [Group G] [MulAction G X] (f : X → ℂ) : Prop :=
  ∀ p g, Integrable (fun t => f ((g : G) • sample p t)) (ν p) ∧
    (∫ t, f (g • sample p t) ∂ν p) = 0

def periodKernel (G : Type) [Group G] [MulAction G X] : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ {v | ∃ (f : X → ℂ) (hf : MemLp f 2 μ),
    vanishes ν sample G f ∧ hf.toLp f = v}).topologicalClosure

theorem orbit_in_kernel (G : Type) [Group G] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] (f : X → ℂ) (hf : MemLp f 2 μ) (zero : vanishes ν sample G f) :
    cyclic (regular μ G) (hf.toLp f) ≤ periodKernel μ ν sample G := by
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨_,hf.comp_measurePreserving (measurePreserving_smul g⁻¹ μ),?_,rfl⟩
  intro p h
  simpa only [mul_smul,Function.comp_apply] using zero p (g⁻¹*h)

theorem discrete_period_occurrence {T : Type} (J : T → Type) [∀ t, Fintype (J t)]
    (g : ∀ t, J t → G) (c : T → ℂ)
    [FiniteDimensional ℂ (joint (regular μ G) J g c)]
    (f : X → ℂ) (hf : MemLp f 2 μ) (nz : ¬ f =ᵐ[μ] 0)
    (zero : vanishes ν sample G f)
    (law : ∀ t x, ∑ i, f ((g t i)⁻¹ • x) = c t * f x) :
    ∃ v ∈ joint (regular μ G) J g c, v ≠ 0 ∧
      cyclic (regular μ G) v ≤ periodKernel μ ν sample G ∧
      irreducible (regular μ G) (cyclic (regular μ G) v) := by
  have live : hf.toLp f ≠ 0 := fun h =>
    nz ((MemLp.toLp_eq_toLp_iff hf (MemLp.zero : MemLp (0 : X → ℂ) 2 μ)).mp h)
  obtain ⟨v,eq,nv,inc,irr⟩ := joint_occurs (regular μ G) (regular_inner μ)
    (regular_cont μ) J g c _ (fun t => hecke_l2 μ (g t) f hf (c t) (law t)) live
  exact ⟨v,eq,nv,inc.trans (orbit_in_kernel μ ν sample G f hf zero),irr⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Discrete
