import Foundations.Substitutions.ComponentActions.HistoryTopology
import Foundations.Substitutions.Geometry.HistoryPhysicalRealization

/-! Continuity and measurability of the actual history-to-physical producer.
The seed topology forgets the radius/depth certificate. No physical spectrum,
multiplicity-one hypothesis, or measurability of the realization is assumed. -/
namespace Foundations.Substitutions.Geometry.PhysicalWordRealization
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.WordSubstitution
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry.HistoryPhysicalRealization

variable {A : Type*} [Fintype A] [DecidableEq A]
  [TopologicalSpace A] [DiscreteTopology A]

instance configurationTopology (σ : Substitution A) (length : A → ℝ) :
    TopologicalSpace (Configuration σ length) :=
  TopologicalSpace.induced (fun C => (C.label,C.endpoint)) inferInstance

instance physicalTopology (σ : Substitution A) (length : A → ℝ) :
    TopologicalSpace (PhysicalTiling σ length) :=
  inferInstanceAs (TopologicalSpace (Quotient (physicalSetoid σ length)))

instance physicalMeasurableSpace (σ : Substitution A) (length : A → ℝ) :
    MeasurableSpace (PhysicalTiling σ length) := borel (PhysicalTiling σ length)

instance physicalBorelSpace (σ : Substitution A) (length : A → ℝ) :
    BorelSpace (PhysicalTiling σ length) := ⟨rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem continuous_forwardMass (length : A → ℝ) (n : ℕ) :
    Continuous (fun word : ℤ → A => forwardMass length word n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ih.add ((continuous_of_discreteTopology : Continuous length).comp
      (continuous_apply (n : ℤ)))

omit [Fintype A] [DecidableEq A] in
theorem continuous_backwardMass (length : A → ℝ) (n : ℕ) :
    Continuous (fun word : ℤ → A => backwardMass length word n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ih.add ((continuous_of_discreteTopology : Continuous length).comp
      (continuous_apply (-((n : ℤ)+1))))

omit [Fintype A] [DecidableEq A] in
theorem continuous_endpoint (length : A → ℝ) (i : ℤ) :
    Continuous (fun p : (ℤ → A) × ℝ => endpoint length p.1 p.2 i) := by
  cases i with
  | ofNat n => exact continuous_snd.add ((continuous_forwardMass length n).comp continuous_fst)
  | negSucc n => exact continuous_snd.sub ((continuous_backwardMass length (n+1)).comp continuous_fst)

/-- The indexed tiling is continuously produced from the actual stream and
origin. Finite endpoints depend on finitely many decoded letters. -/
theorem continuous_history_realization (σ : Substitution A) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) :
    Continuous (fun p : CofinalHistory σ × ℝ => realizeHistory p.1 length positive p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : CofinalHistory σ × ℝ =>
    (p.1.label, fun i => endpoint length p.1.label p.2 i))
  have decoded : Continuous (fun p : CofinalHistory σ × ℝ => p.1.label) :=
    continuous_decoded_word.comp continuous_fst
  have source : Continuous (fun p : CofinalHistory σ × ℝ => (p.1.label,p.2)) :=
    decoded.prodMk continuous_snd
  exact decoded.prodMk (continuous_pi (fun i => (continuous_endpoint length i).comp source))

theorem continuous_physical_history_realization (σ : Substitution A) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) :
    Continuous (fun p : CofinalHistory σ × ℝ => realizeHistoryPhysical p.1 length positive p.2) :=
  continuous_quot_mk.comp (continuous_history_realization σ length positive)

/-- Measurability is supplied by the producer's proved continuity and its
natural Borel spaces, rather than being an unproved physical contract field. -/
theorem measurable_physical_history_realization (σ : Substitution A) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) :
    Measurable (fun p : CofinalHistory σ × ℝ => realizeHistoryPhysical p.1 length positive p.2) :=
  (continuous_physical_history_realization σ length positive).measurable

/-- Any proved measurable phase-to-seed producer now automatically supplies
the physical realization's measurability leg. Its existence and translation
compatibility remain genuine independent coverage obligations. -/
theorem measurable_of_phase_history_producer {X : Type*} [MeasurableSpace X]
    (σ : Substitution A) (length : A → ℝ) (positive : ∀ a, 0 < length a)
    (produce : X → CofinalHistory σ × ℝ) (measurable : Measurable produce) :
    Measurable (fun x => realizeHistoryPhysical (produce x).1 length positive (produce x).2) :=
  (measurable_physical_history_realization σ length positive).comp measurable

#print axioms continuous_history_realization
#print axioms measurable_physical_history_realization
end Foundations.Substitutions.Geometry.PhysicalWordRealization
