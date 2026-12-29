import research.CausalCylinderWordMoments
import research.CausalCylinderContinuum

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words
open YangMills MeasureTheory Filter Topology Function
open scoped Classical InnerProductSpace ContDiff
noncomputable section

variable {g : GaugeGroup} {C : WilsonFamily g} {L : FieldLabels}
    {H : HilbertSpace} {T : TranslationAction H} {A : Labels L}

/-- Scalar data sharing the original insertion labels and all spectator slots. -/
structure Channels (C : WilsonFamily g) (L : FieldLabels) where
  Field : ℕ → Type
  [fieldAdd (d : ℕ) : NormedAddCommGroup (Field d)]
  [fieldSpace (d : ℕ) : NormedSpace ℂ (Field d)]
  [fieldFinite (d : ℕ) : FiniteDimensional ℂ (Field d)]
  toLabel (d : ℕ) : Field d →ₗ[ℂ] L.carrier
  project : C.Token → (Σ d, Field d)
  Character : Type
  [characterMetric : MetricSpace Character]
  [characterSets : MeasurableSpace Character]
  [characterBorel : BorelSpace Character]
  [characterCompact : CompactSpace Character]
  phaseMeasure : Measure Character
  selected : Character
  correlation {n : ℕ} : Option Character → (Fin n → Σ d, Field d) → Points n → ℂ
  continuation {n : ℕ} : (Fin n → Σ d, Field d) → (Fin n → ℂ) → (Fin n → Space) → ℂ
  Channel : ℕ → Type
  [finiteChannels (d : ℕ) : Fintype (Channel d)]
  actor (d : ℕ) : Channel d → Field d
  coefficient {I : Type} [Fintype I] (a : I → Σ d, Field d) (j : ℕ) :
    Channel j → (I → Spacetime) → Spacetime → ℂ
  centeredTrace : Field 4
attribute [instance] Channels.fieldAdd Channels.fieldSpace Channels.fieldFinite
  Channels.finiteChannels Channels.characterMetric Channels.characterSets
  Channels.characterBorel Channels.characterCompact


namespace Channels
variable (D : Channels C L)
abbrev Tag := Σ d, D.Field d

def build (M : Moments T A) : Hierarchy C where
  H := H
  labels := L
  theory := M.readings.theory
  Field := D.Field
  toLabel := D.toLabel
  project := D.project
  Character := D.Character
  phaseMeasure := D.phaseMeasure
  selected := D.selected
  correlation := D.correlation
  continuation := D.continuation
  Channel := D.Channel
  actor := D.actor
  coefficient := D.coefficient
  centeredTrace := D.centeredTrace

open Hierarchy
structure Compatibility (M : Moments T A) : Prop where
  local_swap : M.Local
  detects : M.Detects
  injective (d : ℕ) : Injective (D.toLabel d)
  covers : Surjective (fun a : D.Tag => D.toLabel a.1 a.2)
  represents : Surjective D.project
  normalized : IsProbabilityMeasure D.phaseMeasure
  fullSupport : D.phaseMeasure.IsOpenPosMeasure
  purePermutation (s : D.Character) {n : ℕ} (a : Fin n → D.Tag)
      (x : Points n) (hx : x ∈ WilsonFamily.separated n) (π : Equiv.Perm (Fin n)) :
    D.correlation (some s) (a ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = D.correlation (some s) a x
  smooth (s : Option D.Character) {n : ℕ} (a : Fin n → D.Tag) :
    ContDiffOn ℝ ∞ (D.correlation s a) (WilsonFamily.separated n)
  characterContinuity {n : ℕ} (a : Fin n → D.Tag) (x : Points n)
      (h : x ∈ WilsonFamily.separated n) : Continuous (fun i => D.correlation (some i) a x)
  mixture {n : ℕ} (a : Fin n → D.Tag) (x : Points n) (h : x ∈ WilsonFamily.separated n) :
    (∫ i, D.correlation (some i) a x ∂D.phaseMeasure) = D.correlation none a x
  analytic {n : ℕ} (v : Fin n → D.Tag) (space : OPESpacePoints n) :
    DifferentiableOn ℂ (fun z => D.continuation v z space) (orderedTube n)
  root {n : ℕ} (v : Fin n → D.Tag) (x : Points n) (h : StrictMono fun i => time (x i)) :
    D.continuation v (imaginaryTimes x) (spatialPoints x) = D.correlation (some D.selected) v x
  boundary {n : ℕ} (v : Fin n → D.Tag) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → YangMills.TestFunction) :
    Tendsto (fun r => ∫ x : Points n, D.continuation v (complexShift r height x) (spatialPoints x) *
      tensorTest tests x) (𝓝[>] 0)
      (𝓝 (M.value (List.ofFn fun i => (D.toLabel (v i).1 (v i).2, tests i))))

/-- The phase average inherits permutation symmetry on the same separated
configuration, including simultaneous permutations of all spectator slots. -/
theorem Compatibility.permutation {D : Channels C L} {M : Moments T A} (h : D.Compatibility M)
    (s : Option D.Character) {n : ℕ} (a : Fin n → D.Tag) (x : Points n)
    (hx : x ∈ WilsonFamily.separated n) (π : Equiv.Perm (Fin n)) :
    D.correlation s (a ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = D.correlation s a x := by
  cases s with
  | some i => exact h.purePermutation i a x hx π
  | none =>
    have sep : WithLp.toLp 2 (x.ofLp ∘ π) ∈ WilsonFamily.separated n :=
      (show Function.Injective x.ofLp from hx).comp π.injective
    rw [← h.mixture _ _ sep,← h.mixture _ _ hx]
    exact integral_congr_ae (Eventually.of_forall fun i => h.purePermutation i a x hx π)

#print axioms Compatibility.permutation

/-- Generic reconstruction needs a nonzero label. In the calibrated
observer construction the trace itself supplies that label. -/
structure Laws (M : Moments T A) : Prop extends D.Compatibility M where
  nonzero : ∃ l : L.carrier, l ≠ 0

theorem reconstruct {M : Moments T A} (h : D.Laws M) (unit : ‖M.v []‖ = 1)
    (zero : (Frequency.joint T).projection (YangMills.time ⁻¹' Set.Iio 0) = 0)
    (fixed : ∀ x, (∀ p, T.operator p x = x) → ∃ c : ℂ, c • M.v [] = x) :
    (D.build M).Reconstructed where
  axioms := M.readings.word_axioms unit (M.exchange h.local_swap) zero fixed
  faithful := M.faithful h.detects
  injective := h.injective
  acts := by
    obtain ⟨l,ne⟩ := h.nonzero
    obtain ⟨a,ha⟩ := h.covers l
    obtain ⟨f,hf⟩ := M.faithful h.detects l ne
    refine ⟨a,f,?_⟩
    change M.readings.theory.fields.field (D.toLabel a.1 a.2) f ≠ 0
    change D.toLabel a.1 a.2 = l at ha
    rwa [ha]
  covers := h.covers
  represents := h.represents
  normalized := h.normalized
  fullSupport := h.fullSupport
  permutation := h.toCompatibility.permutation
  smooth := h.smooth
  characterContinuity := h.characterContinuity
  mixture := h.mixture
  analytic := h.analytic
  root := h.root
  boundary := by
    intro n v height inc tests
    have lim := h.boundary v height inc tests
    rw [← M.boundary (fun i => D.toLabel (v i).1 (v i).2) tests] at lim
    exact lim

end Channels
#print axioms Channels.reconstruct

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words

