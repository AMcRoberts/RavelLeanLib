/- Ravel Project, various models
Recognize affine open immersions by the actual localization maps,
in both directions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.InvariantLocalization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory PrimeSpectrum
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]
abbrev spectrumArrow (f : R →+* S) := Spec.map (CommRingCat.ofHom f)
abbrev principalArrow (x : R) := spectrumArrow (algebraMap R (Localization.Away x))

theorem principal_square (f : R →+* S) (x : R) :
    principalArrow (f x) ≫ spectrumArrow f =
      spectrumArrow (Localization.awayMap f x) ≫ principalArrow x := by
  unfold principalArrow spectrumArrow
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change algebraMap S (Localization.Away (f x)) (f a) = Localization.awayMap f x (algebraMap R (Localization.Away x) a)
  exact (IsLocalization.map_eq _ _).symm

theorem principal_bijective (f : R →+* S) [IsOpenImmersion (spectrumArrow f)]
    (x : R) (cover : (basicOpen x : Set (PrimeSpectrum R)) ⊆ Set.range (comap f)) :
    Function.Bijective (Localization.awayMap f x) := by
  let i := principalArrow (f x) ≫ spectrumArrow f
  let j := principalArrow x
  have eq : Set.range i = Set.range j := by
    change Set.range (comap f ∘ comap (algebraMap S (Localization.Away (f x)))) =
      Set.range (comap (algebraMap R (Localization.Away x)))
    rw [Set.range_comp,localization_away_comap_range _ (f x),localization_away_comap_range _ x]
    exact Set.image_preimage_eq_of_subset cover
  let e := IsOpenImmersion.isoOfRangeEq i j eq
  have fac : spectrumArrow (Localization.awayMap f x) = e.hom := by
    apply (cancel_mono j).mp
    exact (principal_square f x).symm.trans
      (IsOpenImmersion.isoOfRangeEq_hom_fac i j eq).symm
  let invF := Spec.preimage e.inv
  let F := CommRingCat.ofHom (Localization.awayMap f x)
  have l : F ≫ invF = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_id,show Spec.map F = e.hom from fac,
      show Spec.map invF = e.inv from Spec.map_preimage _,e.inv_hom_id]
  have r : invF ≫ F = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_id,show Spec.map F = e.hom from fac,
      show Spec.map invF = e.inv from Spec.map_preimage _,e.hom_inv_id]
  exact ⟨Function.LeftInverse.injective (g := invF.hom) (fun a =>
    congrArg (fun q => q.hom a) l),Function.RightInverse.surjective (g := invF.hom)
    (fun a => congrArg (fun q => q.hom a) r)⟩

theorem immersion_of_principal (f : R →+* S)
    (cover : ∀ P : PrimeSpectrum S, ∃ x : R, f x ∉ P.asIdeal ∧
      Function.Bijective (Localization.awayMap f x)) :
    IsOpenImmersion (spectrumArrow f) := by
  have good (x : R) (h : Function.Bijective (Localization.awayMap f x)) :
      IsOpenImmersion (principalArrow (f x) ≫ spectrumArrow f) := by
    rw [principal_square]
    have : IsIso (CommRingCat.ofHom (Localization.awayMap f x)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr h
    unfold spectrumArrow
    infer_instance
  apply IsOpenImmersion.of_forall_source_exists
  · intro P Q eq
    change comap f P = comap f Q at eq
    obtain ⟨x,hx,b⟩ := cover P
    have hq : f x ∉ Q.asIdeal := by
      change x ∉ (comap f Q).asIdeal
      rw [← eq]; exact hx
    have ran : Set.range (principalArrow (f x)) = (basicOpen (f x) : Set (PrimeSpectrum S)) :=
      localization_away_comap_range _ _
    obtain ⟨p,rfl⟩ := (show P ∈ Set.range (principalArrow (f x)) from ran.symm ▸
      (show P ∈ (basicOpen (f x) : Set (PrimeSpectrum S)) from hx))
    obtain ⟨q,rfl⟩ := (show Q ∈ Set.range (principalArrow (f x)) from ran.symm ▸
      (show Q ∈ (basicOpen (f x) : Set (PrimeSpectrum S)) from hq))
    have := good x b
    exact congrArg (principalArrow (f x)) ((principalArrow (f x) ≫ spectrumArrow f).isOpenEmbedding.injective eq)
  · intro P
    obtain ⟨x,hx,b⟩ := cover P
    refine ⟨_,principalArrow (f x),inferInstance,?_,good x b⟩
    change P ∈ Set.range (comap (algebraMap S (Localization.Away (f x))))
    rw [localization_away_comap_range _ (f x)]
    exact hx
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
