import Foundations.Substitutions.ComponentActions.NestedSourceHistory

/-! Finite-cylinder topology of actual source histories. The radius/depth
certificate is invisible: the topology records only ancestors and occurrences.
Physical letter decoding is continuous because any decoded letter has a
finite persistent source witness. -/
namespace Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.WordSubstitution Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.ComponentActions.PointedHistory
open Topology Filter

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

instance occurrenceTopology : TopologicalSpace (PrefixSuffixStep A) := ⊥
instance occurrenceDiscrete : DiscreteTopology (PrefixSuffixStep A) := ⟨rfl⟩
instance markedWordTopology : TopologicalSpace (MarkedWord A) := ⊥
instance markedWordDiscrete : DiscreteTopology (MarkedWord A) := ⟨rfl⟩

instance occurrenceCountable [Countable A] : Countable (PrefixSuffixStep A) := by
  have injection : Function.Injective
      (fun e : PrefixSuffixStep A => (e.parent,e.letter,e.pre,e.suffix)) := by
    intro e f same
    cases e; cases f
    simp only [Prod.mk.injEq] at same
    obtain ⟨parent,letter,pre,suffix⟩ := same
    cases parent; cases letter; cases pre; cases suffix
    rfl
  exact injection.countable

instance historyTopology (σ : Substitution A) : TopologicalSpace (History σ) :=
  TopologicalSpace.induced (fun H => (H.ancestor,H.occurrence)) inferInstance

instance cofinalHistoryTopology (σ : Substitution A) : TopologicalSpace (CofinalHistory σ) :=
  TopologicalSpace.induced CofinalHistory.toHistory inferInstance

instance historySecondCountable [Countable A] (σ : Substitution A) :
    SecondCountableTopology (History σ) :=
  TopologicalSpace.secondCountableTopology_induced _ _ (fun H : History σ => (H.ancestor,H.occurrence))

instance cofinalHistorySecondCountable [Countable A] (σ : Substitution A) :
    SecondCountableTopology (CofinalHistory σ) :=
  TopologicalSpace.secondCountableTopology_induced _ _ CofinalHistory.toHistory

instance cofinalHistoryMeasurableSpace (σ : Substitution A) : MeasurableSpace (CofinalHistory σ) :=
  borel (CofinalHistory σ)

instance cofinalHistoryBorelSpace (σ : Substitution A) : BorelSpace (CofinalHistory σ) := ⟨rfl⟩

omit [DiscreteTopology A] in
theorem continuous_ancestor {σ : Substitution A} (n : ℕ) :
    Continuous (fun H : History σ => H.ancestor n) := by
  have data : Continuous (fun H : History σ => (H.ancestor,H.occurrence)) := continuous_induced_dom
  exact (continuous_apply n).comp (continuous_fst.comp data)

omit [DiscreteTopology A] in
theorem continuous_occurrence {σ : Substitution A} (n : ℕ) :
    Continuous (fun H : History σ => H.occurrence n) := by
  have data : Continuous (fun H : History σ => (H.ancestor,H.occurrence)) := continuous_induced_dom
  exact (continuous_apply n).comp (continuous_snd.comp data)

theorem continuous_level {σ : Substitution A} (n : ℕ) :
    Continuous (fun H : History σ => H.level n) := by
  induction n with
  | zero =>
    exact (continuous_of_discreteTopology : Continuous (fun a : A => (⟨[],a,[]⟩ : MarkedWord A))).comp
      (continuous_ancestor 0)
  | succ n ih =>
    let wrap : MarkedWord A × PrefixSuffixStep A → MarkedWord A :=
      fun p => extend p.1 (expandWord σ n p.2.pre) (expandWord σ n p.2.suffix)
    exact (continuous_of_discreteTopology : Continuous wrap).comp
      (ih.prodMk (continuous_occurrence n))

theorem continuous_cofinal_level {σ : Substitution A} (n : ℕ) :
    Continuous (fun H : CofinalHistory σ => H.toHistory.level n) :=
  (continuous_level n).comp continuous_induced_dom

/-- The selected depth may differ between seeds; an existing finite source
observation still fixes the decoded letter throughout a neighbourhood. -/
theorem continuous_decoded_letter {σ : Substitution A} (i : ℤ) :
    Continuous (fun H : CofinalHistory σ => H.label i) := by
  rw [continuous_iff_continuousAt]
  intro H
  let n := H.selectedDepth i
  have constant_level : IsLocallyConstant (fun K : CofinalHistory σ => K.toHistory.level n) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_cofinal_level n)
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [constant_level.eventually_eq H] with K same
  have present : centeredAt (K.toHistory.level n) i = some (H.label i) := by
    rw [same]
    exact H.selectedLevel_decodes i
  exact K.agrees_with_every_level n i (H.label i) present

theorem continuous_decoded_word {σ : Substitution A} :
    Continuous (fun H : CofinalHistory σ => H.label) :=
  continuous_pi continuous_decoded_letter

omit [TopologicalSpace A] [DiscreteTopology A] in
/-- The decoding does not depend on which finite-depth certificate is used. -/
theorem decoded_word_independent_of_depth {σ : Substitution A} (H K : CofinalHistory σ)
    (same_history : H.toHistory = K.toHistory) : H.label = K.label := by
  funext i
  have present : centeredAt (K.toHistory.level (H.selectedDepth i)) i = some (H.label i) := by
    rw [← same_history]
    exact H.selectedLevel_decodes i
  exact (K.agrees_with_every_level _ i _ present).symm

#print axioms continuous_decoded_letter
#print axioms decoded_word_independent_of_depth
end Foundations.Substitutions.ComponentActions.NestedSourceHistory
