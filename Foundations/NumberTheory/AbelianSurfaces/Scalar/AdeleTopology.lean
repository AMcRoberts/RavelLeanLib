/- Ravel Project, various models
The restricted product has countably many principal charts, each
embedded in the countable ordinary product of local completions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FiniteLocal
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiDomain
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Places
open NumberField IsDedekindDomain HeightOneSpectrum Topology Filter Set
open scoped NumberField.AdeleRing
noncomputable section

theorem restricted_countable {I : Type} [Countable I] (R : I → Type) (A : ∀ i, Set (R i))
    [∀ i, TopologicalSpace (R i)] [∀ i, SecondCountableTopology (R i)]
    (op : ∀ i, IsOpen (A i)) : SecondCountableTopology (RestrictedProduct R A cofinite) := by
  classical
  have h (s : Finset I) : cofinite ≤ 𝓟 (s : Set I)ᶜ :=
    le_principal_iff.mpr (by simp [Filter.mem_cofinite])
  let U := fun s => Set.range (RestrictedProduct.inclusion R A (h s))
  have c (s : Finset I) : SecondCountableTopology (U s) := by
    have : SecondCountableTopology (RestrictedProduct R A (𝓟 (s : Set I)ᶜ)) :=
      (RestrictedProduct.isEmbedding_coe_of_principal (R := R) (A := A)
        (S := (s : Set I)ᶜ)).secondCountableTopology
    exact (RestrictedProduct.isEmbedding_inclusion_principal (R := R) (A := A)
      (h s)).toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun s => (RestrictedProduct.isOpenEmbedding_inclusion_principal op (h s)).isOpen_range)
  apply eq_univ_iff_forall.mpr
  intro x
  have ex : {i | x i ∉ A i}.Finite := x.property
  refine mem_iUnion.mpr ⟨ex.toFinset,?_⟩
  unfold U
  rw [RestrictedProduct.range_inclusion]
  exact eventually_principal.mpr fun i hi => by simpa using hi

variable (F : Type) [Field F] [NumberField F]
theorem count_places : Countable (HeightOneSpectrum (𝓞 F)) := by
  classical
  have : Countable F := Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have : Countable (𝓞 F) := Function.Injective.countable
    (FaithfulSMul.algebraMap_injective (𝓞 F) F)
  have : Countable (Ideal (𝓞 F)) := by
    let span : Finset (𝓞 F) → Ideal (𝓞 F) := fun s => Submodule.span _ (s : Set (𝓞 F))
    have onto : Function.Surjective span := fun I => IsNoetherian.noetherian I
    exact onto.countable
  exact Function.Injective.countable (f := fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h

theorem finite_t2 : T2Space 𝔸ᶠ[F] :=
  inferInstanceAs (T2Space (RestrictedProduct (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) cofinite))

theorem finite_lc : LocallyCompactSpace 𝔸ᶠ[F] := by
  have : T2Space 𝔸ᶠ[F] := finite_t2 F
  have : ∀ v : HeightOneSpectrum (𝓞 F), ProperSpace (v.adicCompletion F) := proper
  have : WeaklyLocallyCompactSpace 𝔸ᶠ[F] :=
    RestrictedProduct.weaklyLocallyCompactSpace_of_cofinite
      (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
      (fun _ => Valued.isOpen_valuationSubring _)
      (Eventually.of_forall fun v => isCompact_iff_compactSpace.mpr (integer_compact v))
  infer_instance

theorem finite_countable : SecondCountableTopology 𝔸ᶠ[F] := by
  have : Countable (HeightOneSpectrum (𝓞 F)) := count_places F
  have : ∀ v : HeightOneSpectrum (𝓞 F), ProperSpace (v.adicCompletion F) := proper
  exact restricted_countable (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (fun _ => Valued.isOpen_valuationSubring _)

omit [NumberField F] in
theorem infinite_t2 : T2Space (InfiniteAdeleRing F) := by
  exact inferInstanceAs (T2Space (∀ w : InfinitePlace F, w.Completion))

theorem infinite_countable : SecondCountableTopology (InfiniteAdeleRing F) := by
  have : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion :=
    fun w => (InfinitePlace.Completion.isometry_extensionEmbedding w).isEmbedding.secondCountableTopology
  exact inferInstanceAs (SecondCountableTopology (∀ w : InfinitePlace F, w.Completion))

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Places
