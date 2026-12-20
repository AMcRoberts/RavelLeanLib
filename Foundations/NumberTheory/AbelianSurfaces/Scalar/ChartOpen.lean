/- Ravel Project, various models
The descended arrows are open immersions.  Their images pull back
exactly to the original open charts, including nonclosed points. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.InvariantOpen
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti MonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem pair_open {X Y Z W : ClosedVariety} (f : X ⟶ Y) (g : Z ⟶ W)
    [IsOpenImmersion f.left] [IsOpenImmersion g.left] :
    IsOpenImmersion (f ⊗ₘ g).left := by
  rw [Over.tensorHom_left]; infer_instance

theorem spec_open_of_open {X Y : Scheme} [IsAffine X] [IsAffine Y]
    (j : X ⟶ Y) [IsOpenImmersion j] :
    IsOpenImmersion (spectrumArrow j.appTop.hom) := by
  have e : Spec.map j.appTop = inv X.toSpecΓ ≫ j ≫ Y.toSpecΓ := by
    rw [Scheme.toSpecΓ_naturality,IsIso.inv_hom_id_assoc]
  change IsOpenImmersion (Spec.map j.appTop)
  rw [e]; infer_instance

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois) (n : ℕ)
  {U V : Index → (baseExt A).Opens}
  (u : fixedPatches (p := p) A n U) (v : fixedPatches (p := p) A n V)

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
instance chart_open (e : U ≤ V) : IsOpenImmersion (chartInclusion A e) := by
  have hi (i : Index) : IsOpenImmersion (patchInclusion A e i).left := by
    rw [patch_left]; infer_instance
  unfold chartInclusion fourHom
  have h₁ := pair_open (patchInclusion A e (.inl 0)) (patchInclusion A e (.inl 1))
  have h₂ := pair_open (patchInclusion A e (.inr 0)) (patchInclusion A e (.inr 1))
  exact pair_open _ _

theorem chart_equivariant (e : U ≤ V) (g : deckGroup A b H n) (a : chartRing A V) :
    deckPull A b H n u g ((chartInclusion A e).appTop.hom a) =
      (chartInclusion A e).appTop.hom (deckPull A b H n v g a) :=
  congrArg (fun k => k.appTop.hom a) (deck_natural A b H n u v e g.toAdd)

variable [IsAffine (chartSpace A U)]

theorem projection_onto : Function.Surjective (chartProjection A b H n u) := by
  intro y
  obtain ⟨z,hz⟩ := (local_spectrum A b H n u).2.1.surjective y
  obtain ⟨x,hx⟩ := (chartSpace A U).toSpecΓ.surjective z
  refine ⟨x,?_⟩
  rw [chartProjection,Scheme.Hom.comp_apply,hx]; exact hz

theorem chart_fixed_map (e : U ≤ V) :
    letI := deckAction A b H n u
    letI := deckAction A b H n v
    descendInclusion A b H n u v e = spectrumArrow
      (fixedArrow (chartInclusion A e).appTop.hom (chart_equivariant A b H n u v e)) := by
  let := deckAction A b H n u
  let := deckAction A b H n v
  symm
  apply (quotient_arrow A b H n u v e).choose_spec.2
  rw [chartProjection,chartProjection,Category.assoc,← Category.assoc (chartInclusion A e),
    Scheme.toSpecΓ_naturality,Category.assoc]
  unfold spectrumArrow
  rw [← Spec.map_comp,← Spec.map_comp]
  rfl

variable [IsAffine (chartSpace A V)]
instance quotient_open (e : U ≤ V) : IsOpenImmersion (descendInclusion A b H n u v e) := by
  let := deckAction A b H n u
  let := deckAction A b H n v
  have : Finite (orbitKernel A b H n) := kernel_finite A b H n
  have := spec_open_of_open (chartInclusion A e)
  rw [chart_fixed_map A b H n u v e]
  exact fixed_open _ (chart_equivariant A b H n u v e)

theorem exact_preimage (e : U ≤ V) (x : chartSpace A V) :
    chartProjection A b H n v x ∈ Set.range (descendInclusion A b H n u v e) ↔
    x ∈ Set.range (chartInclusion A e) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := projection_onto A b H n u y
    rw [← Scheme.Hom.comp_apply,projection_square] at hy
    let := deckAction A b H n u
    let := deckAction A b H n v
    have : Finite (orbitKernel A b H n) := kernel_finite A b H n
    let i := chartInclusion A e
    let P := (chartSpace A U).toSpecΓ z
    let Q := (chartSpace A V).toSpecΓ x
    rw [chartProjection,← Category.assoc,Scheme.toSpecΓ_naturality] at hy
    obtain ⟨w,hw⟩ := saturated_range i.appTop.hom (chart_equivariant A b H n u v e) P Q hy
    obtain ⟨t,rfl⟩ := (chartSpace A U).toSpecΓ.surjective w
    refine ⟨t,(chartSpace A V).toSpecΓ.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,Scheme.toSpecΓ_naturality]
    exact hw
  · rintro ⟨y,rfl⟩
    exact ⟨chartProjection A b H n u y,by rw [← Scheme.Hom.comp_apply,projection_square]; rfl⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
