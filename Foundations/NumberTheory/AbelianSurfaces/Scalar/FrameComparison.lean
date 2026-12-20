/- Ravel Project, various models
One geometric calculation for all ground fields. Failure of any comparison
forces a missing joint torsion tuple and a quantitative orbit deficit. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FrameReturns
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))

def allComparisons : Prop :=
    (∀ (F : Type) [Field F] [NumberField F] (bad : Finset (Place F))
       (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
       (emb : ℚ_[p] →+* E), Continuous emb →
      let R := extend (matrixAction b (action A)) emb
      let r := extend (baseAction F A b) emb
      (∀ σ τ : baseSubgroup F →* Two E, Continuous σ → Continuous τ →
        ∃ v : Away F p bad, (localMatrix A b (placesFrob F p bad) v).charpoly.map emb ≠
          (blocks σ τ (goodElement F bad v)).charpoly) ∧
      (∀ χ : baseSubgroup F →* E, Continuous χ → χ ≠ 1 →
        ∃ v : Away F p bad, (r (goodElement F bad v)).charpoly ≠
          (χ (goodElement F bad v) • r (goodElement F bad v)).charpoly) ∧
      (∀ σ : Galois →* Four E, Continuous σ →
        (∀ v : Away F p bad, (localMatrix A b (placesFrob F p bad) v).charpoly.map emb =
          (σ (placesFrob F p bad v)).charpoly) →
        ∃! χ : Galois →* E, correctionSpec F R σ χ ∧ Continuous χ ∧
          (∀ g, χ g ^ (core F).index = 1) ∧
          ∀ g, ((χ g)⁻¹ • σ g).charpoly = (R g).charpoly))

theorem compare_frames (frames : uniformFrames A b) : allComparisons A b := by
  intro F _ _ bad E _ _ _ _ emb ce
  exact ⟨uniform_split A b F bad emb frames ce, uniform_twist A b F bad emb frames ce,
    uniform_descent A b F bad emb frames ce⟩

theorem frame_comparison (hp : 5 ≤ p) :
    ((∃ z ∈ returns (Tate.levelOne b), z ∉ Set.range (snapshot A b 1)) ∧
      Nat.card (Stage A b 1) * p ≤ Module.finrank ℚ (formField A b) *
        Nat.card (symplecticGroup (Fin 2) (ZMod p))) ∨
    allComparisons A b := by
  classical
  by_cases hit : groundFour A b
  · exact Or.inr (compare_frames A b (frames_of_four A b hp hit))
  refine Or.inl ⟨?_,?_⟩
  · rw [← returns_iff] at hit
    push Not at hit
    exact hit
  · rw [orbit_degree]
    exact le_of_not_gt (fun h => hit (ground_of_degree A b h))

/-- No first-level test that requires a nonidentity image can be requested
on every extension at a fixed prime. The frame field itself kills it. -/
theorem frame_field_trivial (g : Galois)
    (fixes : ∀ z : frameField A b, g z.val = z.val) :
    frameAction A b g = 1 := by
  have h : g ∈ (frameField A b).fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr (fun z hz => fixes ⟨z,hz⟩)
  have : IsGalois ℚ Closure := absoluteGalois
  have e : (frameField A b).fixingSubgroup = (frameAction A b).toHomUnits.ker :=
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨_,Subgroup.isClosed_of_isOpen _ (frame_open A b)⟩
  rw [e] at h
  exact congrArg Units.val (show (frameAction A b).toHomUnits g = 1 from h)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
