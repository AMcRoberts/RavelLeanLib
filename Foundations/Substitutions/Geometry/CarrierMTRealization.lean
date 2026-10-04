import Foundations.Substitutions.Geometry.QNativeAdelicRealization

/-! # Carrier-parametric stable and MT factors

The Archimedean carrier is explicit; it need not be the full letter space.
The old letter-space realization is a compatibility adapter only.
-/

namespace Foundations.Substitutions.Geometry

open Foundations.WordSubstitution Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.ExactQCarrier

universe u
variable {B : Type u} [Fintype B] [DecidableEq B]

structure QNativeStableFactor (sigma : Substitution B) where
  Space : Type u
  [metric : PseudoMetricSpace Space]
  [t2 : T2Space Space]
  [proper : ProperSpace Space]
  exact : ExactQAffineRealization sigma Space
  affineHomeomorph : PrefixSuffixStep B → Space ≃ₜ Space
  affineHomeomorph_apply : ∀ e z, affineHomeomorph e z = exact.affine e z

attribute [instance] QNativeStableFactor.metric QNativeStableFactor.t2 QNativeStableFactor.proper

noncomputable def QNativeStableRealization.toFactor {sigma : Substitution B}
    (P : PerronData sigma) (R : QNativeStableRealization P) : QNativeStableFactor sigma where
  Space := B → ℝ
  exact := stableExactQRealization P
  affineHomeomorph := R.affineHomeomorph
  affineHomeomorph_apply := R.affineHomeomorph_apply

structure QNativeCarrierMTRepresentation (F : DisplayedFiniteAdelicCompletionFamily)
    {sigma : Substitution B} (P : PerronData sigma)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring sigma weight)
    (L : Type*) [PseudoMetricSpace L] [T2Space L] [ProperSpace L] where
  stable : QNativeStableFactor sigma
  localField : QNativeLocalFieldRealization F L
  qImage_bounded : ∀ b, Bornology.IsBounded
    ((stable.exact.prod (localField.exactQRealization F AT weight hweight)).qImage b)

namespace QNativeCarrierMTRepresentation

variable {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]

noncomputable def exact (F : DisplayedFiniteAdelicCompletionFamily)
    {sigma : Substitution B} (P : PerronData sigma) (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring sigma weight)
    (R : QNativeCarrierMTRepresentation F P AT weight hweight L) :
    ExactQAffineRealization sigma (R.stable.Space × L) :=
  R.stable.exact.prod (R.localField.exactQRealization F AT weight hweight)

noncomputable def affineHomeomorph (F : DisplayedFiniteAdelicCompletionFamily)
    {sigma : Substitution B} (P : PerronData sigma) (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring sigma weight)
    (R : QNativeCarrierMTRepresentation F P AT weight hweight L) (e : PrefixSuffixStep B) :
    (R.stable.Space × L) ≃ₜ (R.stable.Space × L) :=
  Homeomorph.prodCongr (R.stable.affineHomeomorph e)
    (R.localField.affineHomeomorph (e.powerBasisDigit F.ring.rank weight))

theorem affineHomeomorph_apply (F : DisplayedFiniteAdelicCompletionFamily)
    {sigma : Substitution B} (P : PerronData sigma) (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring sigma weight)
    (R : QNativeCarrierMTRepresentation F P AT weight hweight L) (e : PrefixSuffixStep B)
    (z : R.stable.Space × L) :
    R.affineHomeomorph F P AT weight hweight e z = (R.exact F P AT weight hweight).affine e z := by
  apply Prod.ext
  · exact R.stable.affineHomeomorph_apply e z.1
  · rfl

noncomputable def proper (F : DisplayedFiniteAdelicCompletionFamily)
    {sigma : Substitution B} (P : PerronData sigma) (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring sigma weight)
    (R : QNativeCarrierMTRepresentation F P AT weight hweight L) :
    ProperExactQAffineRealization sigma AT (R.stable.Space × L) where
  exact := R.exact F P AT weight hweight
  affine_continuous e := (R.affineHomeomorph F P AT weight hweight e).continuous.congr
    (fun z => R.affineHomeomorph_apply F P AT weight hweight e z)
  qImage_bounded := R.qImage_bounded

end QNativeCarrierMTRepresentation

/-- Compatibility for already certified irreducible-letter-space callers.
Their proved boundedness is retained, but new callers need not use that space. -/
noncomputable def QNativeMTRepresentation.toCarrier
    (F : DisplayedFiniteAdelicCompletionFamily) {sigma : Substitution B} (P : PerronData sigma)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring sigma weight)
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (R : QNativeMTRepresentation F P AT weight hweight L) :
    QNativeCarrierMTRepresentation F P AT weight hweight L where
  stable := R.stable.toFactor P
  localField := R.localField
  qImage_bounded := R.qImage_bounded

noncomputable def carrierMTRepresentation_of_factor_bounds
    (F : DisplayedFiniteAdelicCompletionFamily) {sigma : Substitution B} (P : PerronData sigma)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hweight : ExactWeightTransportValid F.ring sigma weight)
    {L : Type*} [PseudoMetricSpace L] [T2Space L] [ProperSpace L]
    (stable : QNativeStableFactor sigma) (K : QNativeLocalFieldRealization F L)
    (hs : ∀ b, Bornology.IsBounded (stable.exact.qImage b))
    (hk : ∀ b, Bornology.IsBounded ((K.exactQRealization F AT weight hweight).qImage b)) :
    QNativeCarrierMTRepresentation F P AT weight hweight L where
  stable := stable
  localField := K
  qImage_bounded b := by
    apply ((hs b).prod (hk b)).subset
    rintro z ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩

end Foundations.Substitutions.Geometry
