/- Ravel Project, various models
Absolute irreducibility from the fourth-power orbit over any fixed
number field. Coefficient extensions require no topology. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IsogenySequence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix TraceComparison IntermediateField Spin
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)

theorem invariant_space {E : Type} [Field E] (emb : ℚ_[p] →+* E)
    (a : Fin 16 → H) (nz : (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0)
    (W : Submodule E (Index → E))
    (stable : ∀ g : H, ∀ x ∈ W, extend (matrixAction b (action A)) emb g *ᵥ x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases zero : W = ⊥
  · exact Or.inl zero
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot zero
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nx
  change x j ≠ 0 at hj
  let R := extend (matrixAction b (action A)) emb
  have act (M : Four E) : M *ᵥ x ∈ W := by
    obtain ⟨c,rfl⟩ := (full (fun i => R (a i)) (by simp [Index])
      (gram_preserved _ H emb a nz)).2 M
    change (∑ i, c i • R (a i)) *ᵥ x ∈ W
    rw [Matrix.sum_mulVec]
    apply Submodule.sum_mem
    intro i _
    rw [smul_mulVec]
    exact W.smul_mem _ (stable (a i) x hx)
  right
  apply top_unique
  intro y _
  let M : Four E := Matrix.of fun i k => if j = k then y i / x j else 0
  have e : M *ᵥ x = y := by
    funext i
    simp [M,mulVec,dotProduct,ite_mul,div_mul_cancel₀ _ hj]
  exact e ▸ act M

theorem proper_subspace_escape (sc : scalarEndomorphisms A)
    {E : Type} [Field E] (emb : ℚ_[p] →+* E)
    (W : Submodule E (Index → E)) (nz : W ≠ ⊥) (pr : W ≠ ⊤)
    (stable : ∀ g : H, ∀ x ∈ W, extend (matrixAction b (action A)) emb g *ᵥ x ∈ W) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i j, i < j →
      ∀ (Y Z : ClosedVariety) [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z],
        presentsOrbit A b H (s j) Y → presentsOrbit A b H (s i) Z →
        ∀ e : Y ≅ Z, ¬ IsMonHom e.hom := by
  have no : ¬ ∃ a : Fin 16 → H, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0 := by
    rintro ⟨a,h⟩
    exact (invariant_space A b H emb a h W stable).elim nz pr
  obtain ⟨s,mono,sep⟩ := separated_depths A b H (scalar_on_points A sc) no
  refine ⟨s,mono,?_⟩
  intro i j lt Y Z _ _ _ _ hY hZ iso hom
  exact sep i j lt (isomorphic_return A b H hY hZ iso)

/-- This is the exact alternative on a single surface, with no
semisimplicity, open-image, or isogeny-finiteness assumption. -/
theorem arithmetic_alternative (sc : scalarEndomorphisms A) :
    allComparisons A b ∨
    ∃ L : IntermediateField ℚ Closure, NumberField L ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧
        (∀ i, Set.Finite (orbitKernel A b L.fixingSubgroup (s i) : Set (Quad A))) ∧
        (∀ i (g : L.fixingSubgroup) x, x ∈ orbitKernel A b L.fixingSubgroup (s i) →
          diagonalAction A g.val x ∈ orbitKernel A b L.fixingSubgroup (s i)) ∧
        ∀ i j, i < j → ∀ (Y Z : ClosedVariety) [GrpObj Y] [IsCommMonObj Y]
          [GrpObj Z] [IsCommMonObj Z],
          presentsOrbit A b L.fixingSubgroup (s j) Y →
          presentsOrbit A b L.fixingSubgroup (s i) Z →
          ∀ e : Y ≅ Z, ¬ IsMonHom e.hom :=
  or_iff_not_imp_left.mpr (arithmetic_sequence A b sc)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
