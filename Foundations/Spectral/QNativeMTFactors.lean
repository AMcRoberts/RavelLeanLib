import Mathlib
import Foundations.Substitutions.Geometry.QNativeAdelicRealization
import Foundations.Substitutions.Geometry.ProperExactQRealization

/-!
# MT representation from the stable and local factors' bounds

Generic in the substitution: the stable and local-field realizations, each with
bounded images of the letters, assemble into the finite-adelic MT representation.
The factors themselves are the downstream spectral modules' inputs.
-/

namespace Foundations
namespace Spectral

open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry
open Foundations.WordSubstitution

theorem qNativeMT_qImage_bounded_of_factor_bounds
    {B : Type*} [Fintype B] [DecidableEq B]
    {F : DisplayedFiniteAdelicCompletionFamily}
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (K : QNativeLocalFieldRealization F L)
    (hstable : ∀ b, Bornology.IsBounded
      ((stableExactQRealization P).qImage b))
    (hlocal : ∀ b, Bornology.IsBounded
      ((K.exactQRealization F AT weight hweight).qImage b)) :
    ∀ b, Bornology.IsBounded
      (((stableExactQRealization P).prod
        (K.exactQRealization F AT weight hweight)).qImage b) := by
  intro b
  have hprod : Bornology.IsBounded
      ((stableExactQRealization P).qImage b ×ˢ
        (K.exactQRealization F AT weight hweight).qImage b) :=
    (hstable b).prod (hlocal b)
  apply hprod.subset
  rintro z ⟨x, hx, rfl⟩
  change ((stableExactQRealization P).point x,
      (K.exactQRealization F AT weight hweight).point x) ∈ _
  exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

noncomputable def qNativeMTRepresentation_of_factor_bounds
    {B : Type*} [Fintype B] [DecidableEq B]
    (F : DisplayedFiniteAdelicCompletionFamily)
    {σ : Substitution B} (P : PerronData σ)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring σ weight)
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (stable : QNativeStableRealization P)
    (K : QNativeLocalFieldRealization F L)
    (hstable : ∀ b, Bornology.IsBounded
      ((stableExactQRealization P).qImage b))
    (hlocal : ∀ b, Bornology.IsBounded
      ((K.exactQRealization F AT weight hweight).qImage b)) :
    QNativeMTRepresentation F P AT weight hweight L where
  stable := stable
  localField := K
  qImage_bounded := qNativeMT_qImage_bounded_of_factor_bounds
    P AT weight hweight K hstable hlocal


end Spectral
end Foundations
