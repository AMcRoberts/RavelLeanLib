-- Directly maintained Lean proof of geometric fibres and phase clocks.
import Foundations.Substitutions.Geometry.ProperExactQRealization
import Foundations.Substitutions.Geometry.MeasureCoincidence
import Foundations.Substitutions.ComponentActions.PointedHistory
namespace Foundations.Substitutions.ComponentActions.GeometricFibres
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.MeasureCoincidence.DegreeOneMeasure
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.Substitutions.ComponentActions.PointedHistory
universe u v
variable {A : Type u} [Fintype A] [DecidableEq A]
variable {X : Type v} [PseudoMetricSpace X] [T2Space X] [ProperSpace X]
variable {σ : Substitution A} {AT : AlphabetTable A}

theorem completed_fibre_iff_source_approximation
    (R : ProperExactQAffineRealization σ AT X) (b : A) (z : X) :
    z ∈ R.subtile b ↔
      ∀ U : Set X, IsOpen U → z ∈ U →
        ∃ path : List (PrefixSuffixStep A),
          MTZeroLeftExtendablePath σ b path ∧
          R.exact.point (mtPathLatticeAddress σ path) ∈ U := by
  change z ∈ closure (R.exact.qImage b) ↔ _
  rw [mem_closure_iff]
  constructor
  · intro member U openU contains
    obtain ⟨y, present, ⟨x, ⟨path, admissible, rfl⟩, rfl⟩⟩ := member U openU contains
    exact ⟨path, admissible, present⟩
  · intro approximate U openU contains
    obtain ⟨path, admissible, present⟩ := approximate U openU contains
    exact ⟨R.exact.point (mtPathLatticeAddress σ path), present,
      ⟨mtPathLatticeAddress σ path, ⟨path, admissible, rfl⟩, rfl⟩⟩

def applySourceStep (s : MarkedWord A) (e : PrefixSuffixStep A) : MarkedWord A :=
  ⟨substituteWord σ s.pre ++ e.pre, e.letter,
    e.suffix ++ substituteWord σ s.post⟩

theorem source_step_full_word (s : MarkedWord A) (e : PrefixSuffixStep A)
    (actual : e.Valid σ) (parent : e.parent = s.label) :
    (applySourceStep (σ := σ) s e).full = substituteWord σ s.full := by
  have hsource : σ s.label = e.pre ++ e.letter :: e.suffix := by
    simpa only [PrefixSuffixStep.Valid, parent, List.singleton_append, List.append_assoc] using actual
  simp only [MarkedWord.full, applySourceStep, substituteWord_append]
  change (substituteWord σ s.pre ++ e.pre) ++
      e.letter :: (e.suffix ++ substituteWord σ s.post) =
    substituteWord σ s.pre ++ (σ s.label ++ substituteWord σ s.post)
  rw [hsource]
  simp only [List.append_assoc, List.cons_append]

theorem source_step_geometric_prefix (R : ProperExactQAffineRealization σ AT X)
    (s : MarkedWord A) (e : PrefixSuffixStep A) :
    R.exact.point (wordVector (applySourceStep (σ := σ) s e).pre) =
      R.exact.affine e (R.exact.point (wordVector s.pre)) := by
  change R.exact.point (wordVector (substituteWord σ s.pre ++ e.pre)) = _
  rw [wordVector_append, wordVector_substituteWord]
  have h := R.exact.step e (wordVector s.pre)
  simpa only [mtExactStep, PrefixSuffixStep.digit, add_comm] using h

theorem completed_membership_iff (R : ProperExactQAffineRealization σ AT X)
    (b : A) (z : X) :
    z ∈ R.subtile b ↔
      (MTZeroLeftExtendablePath σ b [] ∧ z = R.exact.point 0) ∨
      ∃ e ∈ AT.steps σ, e.letter = b ∧
        ∃ y ∈ R.subtile e.parent, z = R.exact.affine e y := by
  rw [R.subtile_eq_completedRHS b]
  change (_ ∨ z ∈ R.completedBranchUnion (R.incomingSteps b)) ↔ _
  rw [R.mem_completedBranchUnion_incoming_iff]
  constructor
  · rintro (h | ⟨e, he, hb, y, hy, hz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, hb, y, hy, hz.symm⟩
  · rintro (h | ⟨e, he, hb, y, hy, hz⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, hb, y, hy, hz.symm⟩

inductive Refinement (R : ProperExactQAffineRealization σ AT X) : ℕ → A → X → Type (max u v)
  | stop (b : A) (z : X) (member : z ∈ R.subtile b) : Refinement R 0 b z
  | base (n : ℕ) (b : A) (extendable : MTZeroLeftExtendablePath σ b []) :
      Refinement R (n+1) b (R.exact.point 0)
  | branch {n : ℕ} (e : PrefixSuffixStep A) (actual : e ∈ AT.steps σ)
      (y : X) (past : Refinement R n e.parent y) :
      Refinement R (n+1) e.letter (R.exact.affine e y)

theorem Refinement.member (R : ProperExactQAffineRealization σ AT X)
    {n : ℕ} {b : A} {z : X} (t : Refinement R n b z) : z ∈ R.subtile b := by
  induction t with
  | stop b z member => exact member
  | base n b extendable =>
      exact (completed_membership_iff R b _).2 (Or.inl ⟨extendable, rfl⟩)
  | branch e actual y past ih =>
      exact (completed_membership_iff R e.letter _).2
        (Or.inr ⟨e, actual, rfl, y, ih, rfl⟩)

theorem completed_fibre_refinement_iff (R : ProperExactQAffineRealization σ AT X)
    (n : ℕ) (b : A) (z : X) :
    z ∈ R.subtile b ↔ Nonempty (Refinement R n b z) := by
  constructor
  · intro member
    induction n generalizing b z with
    | zero => exact ⟨Refinement.stop b z member⟩
    | succ n ih =>
        rcases (completed_membership_iff R b z).1 member with
          ⟨extendable, hz⟩ | ⟨e, actual, hb, y, hy, hz⟩
        · subst z
          exact ⟨Refinement.base n b extendable⟩
        · subst b
          subst z
          obtain ⟨past⟩ := ih e.parent y hy
          exact ⟨Refinement.branch e actual y past⟩
  · rintro ⟨t⟩
    exact t.member R

def Refinement.branches (R : ProperExactQAffineRealization σ AT X)
    {n : ℕ} {b : A} {z : X} : Refinement R n b z → List (PrefixSuffixStep A)
  | .stop _ _ _ => []
  | .base _ _ _ => []
  | .branch e _ _ past => past.branches R ++ [e]

def Refinement.leafPoint (R : ProperExactQAffineRealization σ AT X)
    {n : ℕ} {b : A} {z : X} : Refinement R n b z → X
  | .stop _ z _ => z
  | .base _ _ _ => R.exact.point 0
  | .branch _ _ _ past => past.leafPoint R

theorem Refinement.actual_branches (R : ProperExactQAffineRealization σ AT X)
    {n : ℕ} {b : A} {z : X} (t : Refinement R n b z) :
    ∀ e ∈ t.branches R, e ∈ AT.steps σ := by
  induction t with
  | stop b z member => simp [Refinement.branches]
  | base n b extendable => simp [Refinement.branches]
  | branch e actual y past ih =>
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact ih f hf
      · have hfe : f = e := List.mem_singleton.mp hf
        subst f
        exact actual

theorem Refinement.replay (R : ProperExactQAffineRealization σ AT X)
    {n : ℕ} {b : A} {z : X} (t : Refinement R n b z) :
    (t.branches R).foldl (fun x e => R.exact.affine e x) (t.leafPoint R) = z := by
  induction t with
  | stop b z member => rfl
  | base n b extendable => rfl
  | branch e actual y past ih =>
      simpa only [Refinement.branches, Refinement.leafPoint, List.foldl_append,
        List.foldl_cons, List.foldl_nil] using congrArg (R.exact.affine e) ih

noncomputable def multiplicity (R : ProperExactQAffineRealization σ AT X) (z : X) : ℕ :=
  pointCoverCount Finset.univ R.subtile z

theorem multiplicity_gt_one_iff (R : ProperExactQAffineRealization σ AT X) (z : X) :
    1 < multiplicity R z ↔
      ∃ b c : A, b ≠ c ∧ z ∈ R.subtile b ∧ z ∈ R.subtile c := by
  classical
  unfold multiplicity pointCoverCount
  rw [Finset.one_lt_card_iff]
  simp only [mem_coveringIndices_iff, Finset.mem_univ, true_and]
  tauto

theorem multiplicity_gt_one_iff_refinements
    (R : ProperExactQAffineRealization σ AT X) (n : ℕ) (z : X) :
    1 < multiplicity R z ↔
      ∃ b c : A, b ≠ c ∧ Nonempty (Refinement R n b z) ∧
        Nonempty (Refinement R n c z) := by
  rw [multiplicity_gt_one_iff]
  simp only [completed_fibre_refinement_iff R n]

def taggedSubtile {H : Type*} (R : ProperExactQAffineRealization σ AT X)
    (phase : A → H) (b : A) : Set (X × H) := R.subtile b ×ˢ {phase b}

theorem taggedSubtile_is_actual_closure {H : Type*} [TopologicalSpace H] [T1Space H]
    (R : ProperExactQAffineRealization σ AT X) (phase : A → H) (b : A) :
    taggedSubtile R phase b = closure (R.exact.qImage b ×ˢ {phase b}) := by
  rw [closure_prod_eq, closure_singleton]
  rfl

noncomputable def taggedMultiplicity {H : Type*}
    (R : ProperExactQAffineRealization σ AT X) (phase : A → H) (z : X × H) : ℕ :=
  pointCoverCount Finset.univ (taggedSubtile R phase) z

theorem tagged_multiplicity_gt_one_iff {H : Type*}
    (R : ProperExactQAffineRealization σ AT X) (phase : A → H) (z : X × H) :
    1 < taggedMultiplicity R phase z ↔
      ∃ b c : A, b ≠ c ∧ z.1 ∈ R.subtile b ∧ z.1 ∈ R.subtile c ∧
        z.2 = phase b ∧ phase b = phase c := by
  classical
  unfold taggedMultiplicity pointCoverCount
  rw [Finset.one_lt_card_iff]
  simp only [mem_coveringIndices_iff, Finset.mem_univ, true_and,
    taggedSubtile, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b,c,⟨hb,hphaseb⟩,⟨hc,hphasec⟩,hne⟩
    exact ⟨b,c,hne,hb,hc,hphaseb,hphaseb.symm.trans hphasec⟩
  · rintro ⟨b,c,hne,hb,hc,hphaseb,hphasebc⟩
    exact ⟨b,c,⟨hb,hphaseb⟩,⟨hc,hphaseb.trans hphasebc⟩,hne⟩

structure PhaseClock (σ : Substitution A) (h : ℕ) where
  period_pos : 0 < h
  scale : ZMod h
  shift : ZMod h
  phase : A → ZMod h
  length_residue : ∀ a, ((σ a).length : ZMod h) = scale
  occurrence : ∀ a (i : Fin (σ a).length),
    phase ((σ a).get i) = scale * phase a + shift + (i.val : ZMod h)

theorem PhaseClock.substituted_length {h : ℕ} (C : PhaseClock σ h) (w : List A) :
    ((substituteWord σ w).length : ZMod h) = C.scale * (w.length : ZMod h) := by
  induction w with
  | nil => simp [substituteWord]
  | cons a w ih =>
      change (((σ a ++ substituteWord σ w).length : ℕ) : ZMod h) = _
      rw [List.length_append, Nat.cast_add, C.length_residue, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

def PhaseClock.state {h : ℕ} (C : PhaseClock σ h) (s : MarkedWord A) : ZMod h :=
  C.phase s.label - (s.pre.length : ZMod h)

theorem PhaseClock.descend_state {h : ℕ} (C : PhaseClock σ h)
    (s : MarkedWord A) (i : Fin (σ s.label).length) :
    C.state (s.descend ⟨σ⟩ i) = C.scale * C.state s + C.shift := by
  unfold PhaseClock.state
  simp only [MarkedWord.descend]
  rw [C.occurrence, List.length_append, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt i.isLt), Nat.cast_add, C.substituted_length]
  ring

theorem PhaseClock.history_state {h : ℕ} (C : PhaseClock σ h)
    {s t : MarkedWord A} {es : List (Edge (⟨σ⟩ : Input A))}
    (history : LegalHistory ⟨σ⟩ s es t) :
    C.state t = (fun x => C.scale*x+C.shift)^[es.length] (C.state s) := by
  exact (StateModel.history ⟨σ⟩
    (⟨C.state, (fun x => C.scale*x+C.shift), C.descend_state⟩ :
      StateModel ⟨σ⟩ (ZMod h)) history)

theorem PhaseClock.actual_step_phase {h : ℕ} (C : PhaseClock σ h)
    (e : PrefixSuffixStep A) (actual : e ∈ AT.steps σ) :
    C.phase e.letter = C.scale*C.phase e.parent+C.shift+(e.pre.length : ZMod h) := by
  have decomposition := AT.mem_steps_decomposition σ actual
  have bound : e.pre.length < (σ e.parent).length := by
    rw [decomposition]
    simp only [List.length_append, List.length_singleton]
    omega
  let i : Fin (σ e.parent).length := ⟨e.pre.length, bound⟩
  have label : (σ e.parent).get i = e.letter := by
    simp [i, List.get_eq_getElem, decomposition]
  simpa only [label] using C.occurrence e.parent i

def PhaseClock.geometricAffine {h : ℕ} (C : PhaseClock σ h)
    (R : ProperExactQAffineRealization σ AT X) (e : PrefixSuffixStep A)
    (z : X × ZMod h) : X × ZMod h :=
  (R.exact.affine e z.1, C.scale*z.2+C.shift+(e.pre.length : ZMod h))

theorem PhaseClock.tagged_branch_image {h : ℕ} (C : PhaseClock σ h)
    (R : ProperExactQAffineRealization σ AT X) (e : PrefixSuffixStep A)
    (actual : e ∈ AT.steps σ) :
    C.geometricAffine R e '' taggedSubtile R C.phase e.parent =
      (R.exact.affine e '' R.subtile e.parent) ×ˢ {C.phase e.letter} := by
  ext z
  constructor
  · rintro ⟨p, ⟨member, phase⟩, rfl⟩
    refine ⟨⟨p.1,member,rfl⟩,?_⟩
    change C.scale*p.2+C.shift+(e.pre.length : ZMod h) = C.phase e.letter
    rw [phase, C.actual_step_phase e actual]
  · rintro ⟨⟨y,member,point⟩,phase⟩
    refine ⟨(y,C.phase e.parent),⟨member,rfl⟩,?_⟩
    apply Prod.ext
    · exact point
    · change C.scale*C.phase e.parent+C.shift+(e.pre.length : ZMod h) = z.2
      exact (C.actual_step_phase e actual).symm.trans phase.symm

def Refinement.leafLabel (R : ProperExactQAffineRealization σ AT X)
    {n : ℕ} {b : A} {z : X} : Refinement R n b z → A
  | .stop b _ _ => b
  | .base _ b _ => b
  | .branch _ _ _ past => past.leafLabel R

theorem PhaseClock.tagged_replay {h : ℕ} (C : PhaseClock σ h)
    (R : ProperExactQAffineRealization σ AT X) {n : ℕ} {b : A} {z : X}
    (t : Refinement R n b z) :
    (t.branches R).foldl (fun x e => C.geometricAffine R e x)
      (t.leafPoint R,C.phase (t.leafLabel R)) = (z,C.phase b) := by
  induction t with
  | stop b z member => rfl
  | base n b extendable => rfl
  | branch e actual y past ih =>
      simp only [Refinement.branches, Refinement.leafPoint, Refinement.leafLabel,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih]
      apply Prod.ext
      · rfl
      · exact (C.actual_step_phase e actual).symm

def observedWord {H : Type*} [AddCommMonoid H] (length : A → H) (w : List A) : H :=
  (w.map length).sum

theorem observedWord_append {H : Type*} [AddCommMonoid H] (length : A → H)
    (u v : List A) : observedWord length (u ++ v) = observedWord length u + observedWord length v := by
  simp [observedWord]

structure WeightedPhaseClock (σ : Substitution A) (h : ℕ) (length : A → ZMod h) where
  period_pos : 0 < h
  scale : ZMod h
  shift : ZMod h
  phase : A → ZMod h
  transport : ∀ a, observedWord length (σ a) = scale*length a
  occurrence : ∀ a (i : Fin (σ a).length),
    phase ((σ a).get i) = scale*phase a+shift+observedWord length ((σ a).take i.val)

theorem WeightedPhaseClock.substituted_length {h : ℕ} {length : A → ZMod h}
    (C : WeightedPhaseClock σ h length) (w : List A) :
    observedWord length (substituteWord σ w) = C.scale*observedWord length w := by
  induction w with
  | nil => simp [substituteWord, observedWord]
  | cons a w ih =>
      change observedWord length (σ a ++ substituteWord σ w) = _
      rw [observedWord_append, C.transport, ih]
      simp only [observedWord, List.map_cons, List.sum_cons]
      ring

def WeightedPhaseClock.state {h : ℕ} {length : A → ZMod h}
    (C : WeightedPhaseClock σ h length) (s : MarkedWord A) : ZMod h :=
  C.phase s.label-observedWord length s.pre

theorem WeightedPhaseClock.descend_state {h : ℕ} {length : A → ZMod h}
    (C : WeightedPhaseClock σ h length) (s : MarkedWord A) (i : Fin (σ s.label).length) :
    C.state (s.descend ⟨σ⟩ i) = C.scale*C.state s+C.shift := by
  unfold WeightedPhaseClock.state
  simp only [MarkedWord.descend]
  rw [C.occurrence, observedWord_append, C.substituted_length]
  ring

theorem WeightedPhaseClock.history_state {h : ℕ} {length : A → ZMod h}
    (C : WeightedPhaseClock σ h length) {s t : MarkedWord A}
    {es : List (Edge (⟨σ⟩ : Input A))} (history : LegalHistory ⟨σ⟩ s es t) :
    C.state t = (fun x => C.scale*x+C.shift)^[es.length] (C.state s) := by
  exact (StateModel.history ⟨σ⟩
    (⟨C.state, (fun x => C.scale*x+C.shift), C.descend_state⟩ :
      StateModel ⟨σ⟩ (ZMod h)) history)

section TranslatedFibres
variable {H : Type*} [AddCommGroup H] [AddCommGroup X]
def translatedTaggedTile (R : ProperExactQAffineRealization σ AT X)
    (phase : A → H) (root : (X × H) × A) : Set (X × H) :=
  {z | (z.1-root.1.1,z.2-root.1.2) ∈ taggedSubtile R phase root.2}
noncomputable def translatedMultiplicity (R : ProperExactQAffineRealization σ AT X)
    (phase : A → H) (roots : Finset ((X × H) × A)) (z : X × H) : ℕ :=
  pointCoverCount roots (translatedTaggedTile R phase) z

theorem translated_multiplicity_gt_one_iff (R : ProperExactQAffineRealization σ AT X)
    (phase : A → H) (roots : Finset ((X × H) × A)) (n : ℕ) (z : X × H) :
    1 < translatedMultiplicity R phase roots z ↔
      ∃ p ∈ roots, ∃ q ∈ roots, p ≠ q ∧
        Nonempty (Refinement R n p.2 (z.1-p.1.1)) ∧
        Nonempty (Refinement R n q.2 (z.1-q.1.1)) ∧
        z.2-p.1.2 = phase p.2 ∧ z.2-q.1.2 = phase q.2 := by
  classical
  unfold translatedMultiplicity pointCoverCount
  rw [Finset.one_lt_card]
  simp only [mem_coveringIndices_iff, translatedTaggedTile, Set.mem_setOf_eq,
    taggedSubtile, Set.mem_prod, Set.mem_singleton_iff,
    completed_fibre_refinement_iff R n]
  constructor
  · rintro ⟨p,⟨hp,pp,phasep⟩,q,⟨hq,qq,phaseq⟩,hne⟩
    exact ⟨p,hp,q,hq,hne,pp,qq,phasep,phaseq⟩
  · rintro ⟨p,hp,q,hq,hne,pp,qq,phasep,phaseq⟩
    exact ⟨p,⟨hp,pp,phasep⟩,q,⟨hq,qq,phaseq⟩,hne⟩
end TranslatedFibres

def periodicSource : Substitution (Fin 4) := ![[3,0,1],[2,3,0],[1,2,3],[0,1,2]]
def periodicClock : PhaseClock periodicSource 4 where
  period_pos := by decide
  scale := 3
  shift := 3
  phase := fun a => a.val
  length_residue := by decide
  occurrence := by decide
theorem periodic_phase_distinguishes_labels : Function.Injective periodicClock.phase := by decide
def originalPeriodicSource : Substitution (Fin 2) := ![[1,0,1,0,1],[0]]
def originalLengthObservation : Fin 2 → ZMod 4 := ![3,1]
def originalPhysicalClock : WeightedPhaseClock originalPeriodicSource 4 originalLengthObservation where
  period_pos := by decide
  scale := 3
  shift := 3
  phase := ![0,3]
  transport := by decide
  occurrence := by decide
def swappedSource : Substitution (Fin 4) := ![[0,3,1],[3,2,0],[2,1,3],[1,0,2]]
theorem synchronized_swap_preserves_incidence :
    incidenceMatrix periodicSource = incidenceMatrix swappedSource := by decide
def swappedStart : MarkedWord (Fin 4) := ⟨[],0,[]⟩
def swappedLeft1 := swappedStart.descend ⟨swappedSource⟩ ⟨0, by decide⟩
def swappedLeft2 := swappedLeft1.descend ⟨swappedSource⟩ ⟨2, by decide⟩
def swappedRight1 := swappedStart.descend ⟨swappedSource⟩ ⟨1, by decide⟩
def swappedRight2 := swappedRight1.descend ⟨swappedSource⟩ ⟨0, by decide⟩
def swappedLeftEdges : List (Edge (⟨swappedSource⟩ : Input (Fin 4))) :=
  [swappedStart.edge ⟨swappedSource⟩ ⟨0, by decide⟩,
   swappedLeft1.edge ⟨swappedSource⟩ ⟨2, by decide⟩]
def swappedRightEdges : List (Edge (⟨swappedSource⟩ : Input (Fin 4))) :=
  [swappedStart.edge ⟨swappedSource⟩ ⟨1, by decide⟩,
   swappedRight1.edge ⟨swappedSource⟩ ⟨0, by decide⟩]
theorem swappedLeftLegal : LegalHistory ⟨swappedSource⟩ swappedStart swappedLeftEdges swappedLeft2 :=
  LegalHistory.cons swappedStart ⟨0, by decide⟩
    (LegalHistory.cons swappedLeft1 ⟨2, by decide⟩ (LegalHistory.nil swappedLeft2))
theorem swappedRightLegal : LegalHistory ⟨swappedSource⟩ swappedStart swappedRightEdges swappedRight2 :=
  LegalHistory.cons swappedStart ⟨1, by decide⟩
    (LegalHistory.cons swappedRight1 ⟨0, by decide⟩ (LegalHistory.nil swappedRight2))
theorem swapped_clock_must_be_trivial {h : ℕ} (C : PhaseClock swappedSource h) :
    (1 : ZMod h) = 0 := by
  have hl := C.history_state swappedLeftLegal
  have hr := C.history_state swappedRightLegal
  have heq : C.state swappedLeft2 = C.state swappedRight2 := hl.trans hr.symm
  change C.phase 1 - 2 = C.phase 1 - 3 at heq
  have h23 : (2 : ZMod h) = 3 := by
    have hz := congrArg (fun x : ZMod h => C.phase 1 - x) heq
    simpa only [sub_sub_cancel] using hz
  calc
    (1 : ZMod h) = 3 - 2 := by ring
    _ = 2 - 2 := congrArg (fun x : ZMod h => x - 2) h23.symm
    _ = 0 := sub_self _
#eval List.ofFn periodicClock.phase
#print axioms completed_fibre_refinement_iff
#print axioms multiplicity_gt_one_iff_refinements
#print axioms PhaseClock.history_state
#print axioms completed_fibre_iff_source_approximation
#print axioms swapped_clock_must_be_trivial
#print axioms PhaseClock.tagged_replay
#print axioms WeightedPhaseClock.history_state
#print axioms translated_multiplicity_gt_one_iff
end Foundations.Substitutions.ComponentActions.GeometricFibres
