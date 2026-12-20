/- Ravel Project, various models
The semisimple scalar-commutant step in the proofs of
prop:classical-section-spin and prop:scalar-two-solvable-descent.
The theorem about geometric endomorphisms is not assumed as an axiom. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GramSelection
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SpinTransfer
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
open Matrix TraceComparison
noncomputable section
variable {G K n : Type} [Group G] [Field K] [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n K)

def underlying : Representation K G (n → K) := Matrix.toLinAlgEquiv'.toMonoidHom.comp ρ

abbrev Space := (underlying ρ).asModule
abbrev Intertwiners := Module.End (MonoidAlgebra K G) (Space ρ)

def ScalarEnd : Prop := ∀ L : Intertwiners ρ, ∃ c : K, ∀ x : Space ρ, L x = c • x

theorem algebra_span (r : MonoidAlgebra K G) :
    LinearMap.toMatrixAlgEquiv' ((underlying ρ).asAlgebraHom r) ∈
      Submodule.span K (Set.range ρ) := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    rw [Representation.asAlgebraHom_of]
    change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' (ρ g)) ∈ _
    rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
    exact Submodule.subset_span (Set.mem_range_self _)
  | add x y a b => rw [map_add,map_add]; exact Submodule.add_mem _ a b
  | smul c x a => rw [map_smul,map_smul]; exact Submodule.smul_mem _ c a

theorem dense_of_scalar [IsSemisimpleModule (MonoidAlgebra K G) (Space ρ)]
    (scalar : ScalarEnd ρ) : Submodule.span K (Set.range ρ) = ⊤ := by
  classical
  let e := (underlying ρ).asModuleEquiv
  apply top_unique
  intro M _
  let L := e.symm.toLinearMap.comp ((Matrix.toLinAlgEquiv' M).comp e.toLinearMap)
  let f : Module.End (Intertwiners ρ) (Space ρ) := {
    toFun := L
    map_add' := L.map_add
    map_smul' := by
      intro a x
      change L (a x) = a (L x)
      obtain ⟨c,hc⟩ := scalar a
      rw [hc,hc,map_smul] }
  let v := fun i => e.symm (Pi.basisFun K n i)
  obtain ⟨r,hr⟩ := jacobson_density f (Finset.univ.image v)
  have hit : Matrix.toLinAlgEquiv' M = (underlying ρ).asAlgebraHom r := by
    apply (Pi.basisFun K n).ext
    intro i
    have h := congrArg e (hr (v i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    change e (e.symm (Matrix.toLinAlgEquiv' M (e (v i)))) =
      (underlying ρ).asAlgebraHom r (e (v i)) at h
    simpa only [v,LinearEquiv.apply_symm_apply] using h
  have h := algebra_span ρ r
  rwa [← hit,LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] at h

theorem select_from_ends [IsSemisimpleModule (MonoidAlgebra K G) (Space ρ)]
    (scalar : ScalarEnd ρ) :
    ∃ a : Fin (Fintype.card n * Fintype.card n) → G, (gram (ρ ∘ a)).det ≠ 0 :=
  select_words _ (dense_of_scalar ρ scalar)

/-- Any comparison with a split sum yields either an explicit differing
trace on a product of test elements, a nonscalar endomorphism, or a failure
of semisimplicity. No packet classification enters this disjunction. -/
theorem split_alternatives [Nonempty n] (σ : G →* Matrix n n K)
    (P : Matrix n n K) (idem : P*P = P) (nz : P ≠ 0) (proper : P ≠ 1)
    (comm : ∀ g, σ g * P = P * σ g) :
    (¬ IsSemisimpleModule (MonoidAlgebra K G) (Space ρ)) ∨
    (∃ L : Intertwiners ρ, ∀ c : K, ∃ x : Space ρ, L x ≠ c • x) ∨
    ∃ g h, (ρ (g*h)).trace ≠ (σ (g*h)).trace := by
  classical
  by_cases h : IsSemisimpleModule (MonoidAlgebra K G) (Space ρ)
  · by_cases s : ScalarEnd ρ
    · obtain ⟨a,full⟩ := select_from_ends ρ s
      obtain ⟨i,j,e⟩ := no_split ρ σ a (by simp) full P idem nz proper comm
      exact Or.inr (Or.inr ⟨a i,a j,e⟩)
    · unfold ScalarEnd at s
      push Not at s
      exact Or.inr (Or.inl s)
  · exact Or.inl h

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
