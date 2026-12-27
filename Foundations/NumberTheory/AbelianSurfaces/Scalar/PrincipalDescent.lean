/- Ravel Project, various models
The Pisot pair and the descended isogeny tower. In the failure branch
the same field, source, prime and missing tuple work at every depth. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SmoothOrbit
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti IntermediateField Spin
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem principal_descent (σ : PisotSpec.Subst 4) (h : σ.InvertiblePisot)
    (e : Fin 4 ≃ Index) (i j : Index) :
    let X := placedIncidence σ e
    let Y := X + Matrix.single i j 1
    ∃ (a : Fin 16 → List Bool) (k : ℕ), wordDiscriminant X Y a ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime],
        let t := if (p : ℤ) ∣ wordDiscriminant X Y a then k else 1
        ∀ (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
          (d : FirstLevel A p), scalarEndomorphisms A →
        let L := principalField A d.basis
        let T := X.map (Int.castRingHom ℤ_[p])
        let U := Y.map (Int.castRingHom ℤ_[p])
        NumberField L ∧
        (∀ n, IsProper (arithObject A d L n).hom ∧ Smooth (arithObject A d L n).hom ∧
          IsIntegral (arithObject A d L n).left ∧
          IsIntegral ((Over.pullback (fieldExtension L)).obj (arithObject A d L n)).left ∧
          IsMonHom (arithIsogeny A d L n) ∧ IsFinite (arithIsogeny A d L n).left ∧
          Flat (arithIsogeny A d L n).left ∧ Surjective (arithIsogeny A d L n).left) ∧
        ((hitPair A d.basis t T U ∧ allComparisons A d.basis ∧
          (∀ J : Subgroup Galois, J.FiniteIndex → ∀ (E : Type) [Field E] (emb : ℚ_[p] →+* E),
            Representation.IsIrreducible (underlying ((extend (matrixAction d.basis (action A)) emb).comp
              J.subtype)))) ∨
          ((∀ m n : ℕ, m < n → ∀ f : arithObject A d L n ≅ arithObject A d L m, ¬ IsMonHom f.hom) ∧
            ((∀ n, matrixPoints A d.basis t T ∉ orbitKernel A d.basis L.fixingSubgroup n) ∨
             (∀ n, matrixPoints A d.basis t U ∉ orbitKernel A d.basis L.fixingSubgroup n)) ∧
            ∃ u v, ∀ n, pointProjection A d L.fixingSubgroup n (axial A d u v) ≠ 0)) := by
  intro X Y
  obtain ⟨a,k,nz,hn⟩ := common_precision σ h e i j
  refine ⟨a,k,nz,?_⟩
  intro p _ t A _ _ _ d sc L T U
  have good := digits_at p t X Y a (hn p)
  have test := hit_iff_uniform A d.basis t T U good
  refine ⟨principal_number A d.basis,arithmetic_abelian_family A d L,?_⟩
  by_cases fr : uniformFrames A d.basis
  · exact Or.inl ⟨test.mpr fr,compare_frames A d.basis fr,
      fun J _ E _ emb => absolute_from_frame A d.basis fr J emb⟩
  have miss := (pair_or_separation A d sc t T U good).resolve_left (fun w => fr (test.mp w.1))
  right
  refine ⟨fun _ _ lt f _ => fr (principal_collision A d sc lt f),?_⟩
  rw [show L.fixingSubgroup = principalFrame A d.basis from principal_group A d.basis]
  exact ⟨miss.1,(persistent_iff A d).mp fr⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
