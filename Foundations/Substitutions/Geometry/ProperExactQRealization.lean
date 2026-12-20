import Mathlib
import Foundations.Substitutions.Dynamics.ExactQCarrier
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers
import Foundations.Spectral.PerronCoordinate

/-! Proper Q-native MT representation and exact-subtile geometry. -/

namespace Foundations.Substitutions.Geometry

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral
open scoped BigOperators Matrix

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Legacy letter-space realization of exact Q-states. For Parry
presentations with extra incidence factors this is NOT the beta-conjugate
stable factor; use the weight-based factor in WeightedPowerBasisStable. -/
noncomputable def stableExactQRealization
    {σ : Substitution B} (P : PerronData σ) :
    ExactQAffineRealization σ (B → ℝ) where
  point := stableLatticeRealization P
  affine e z := stablePrefixVector P e.pre + incidenceApplyReal σ z
  step e x := stableLatticeRealization_mtExactStep P e x


/-! ### Proper Q-native MT realization

The completed Minervino--Thuswaldner subtile is not an infinite-address object.
It is the closure of the exact `Q(b)` image in the representation space.  The
correct semantic package therefore starts from an `ExactQAffineRealization` and
requires properness, bounded exact images, and continuous affine branches.
Compactness of the completed subtiles supplies closed branch images.
-/

/-- A Q-native MT representation in a proper metric space.  Each constructor
edge acts continuously on the representation space and the exact
Q-image is bounded.  These are the mathematical ingredients from which
compactness and branch closedness are derived. -/
structure ProperExactQAffineRealization
    (σ : Substitution B) (AT : AlphabetTable B)
    (X : Type*) [PseudoMetricSpace X] [T2Space X] [ProperSpace X] where
  exact : ExactQAffineRealization σ X
  /- Overstrong: invertibility is unnecessary for the completed-subtile
  equation. A continuous image of the compact subtile is compact and closed.
  affineHomeomorph : PrefixSuffixStep B → X ≃ₜ X
  affineHomeomorph_apply : ∀ e x,
    affineHomeomorph e x = exact.affine e x
  -/
  affine_continuous : ∀ e, Continuous (exact.affine e)
  qImage_bounded : ∀ b : B, Bornology.IsBounded (exact.qImage b)

namespace ProperExactQAffineRealization

variable {X : Type*} [PseudoMetricSpace X] [T2Space X] [ProperSpace X]

/-- The MT subtile attached to `b` is, by definition, the closure of the exact
represented `Q(b)` set. -/
def subtile {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) (b : B) : Set X :=
  closure (R.exact.qImage b)

/-- Q-native MT subtiles are compact.  This is the hard closedness input used
by the graph-directed equation, derived here from bounded exact Q-data and
properness of the actual representation space. -/
theorem subtile_isCompact {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) (b : B) :
    IsCompact (R.subtile b) := by
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (R.qImage_bounded b).closure

/-- In particular every Q-native MT subtile is closed. -/
theorem subtile_isClosed {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) (b : B) :
    IsClosed (R.subtile b) :=
  (R.subtile_isCompact b).isClosed

/- Retired overstrong route: the branch equation below uses compactness and
continuity via `image_closure_of_isCompact`, without an inverse map.

/-- Homeomorphisms take closures to closures.  We prove the statement in the
form needed by the MT branch equation, so branch closedness is no longer a
separate hypothesis. -/
theorem image_closure_eq_closure_image
    (f : X ≃ₜ X) (S : Set X) :
    f '' closure S = closure (f '' S) := by
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact mem_closure_image f.continuous.continuousAt hx
  · apply closure_minimal
    · exact Set.image_mono subset_closure
    · have hclosed : IsClosed (f.symm ⁻¹' closure S) :=
        isClosed_closure.preimage f.symm.continuous
      have himage : f '' closure S = f.symm ⁻¹' closure S := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
        · intro hy
          refine ⟨f.symm y, ?_, ?_⟩
          · simpa using hy
          · simp
      simpa [himage] using hclosed
-/

/-- Every MT affine branch sends the completed source subtile to the closure of
its exact branch image.  Both sides are Q-native; no infinite-history semantic
object occurs. -/
theorem affine_subtile_eq_closure_exactBranch
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X)
    (e : PrefixSuffixStep B) (a : B) :
    R.exact.affine e '' R.subtile a =
      closure (R.exact.affine e '' R.exact.qImage a) := by
  rw [subtile]
  exact image_closure_of_isCompact (R.subtile_isCompact a)
    (R.affine_continuous e).continuousOn

/-- Consequently every completed branch image is compact, hence closed. -/
theorem affine_subtile_isClosed
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X)
    (e : PrefixSuffixStep B) (a : B) :
    IsClosed (R.exact.affine e '' R.subtile a) := by
  rw [R.affine_subtile_eq_closure_exactBranch e a]
  exact isClosed_closure

/-- Finite union of completed branch images.  Defining the union by
recursion on the executable edge list makes finiteness structural rather than a
separate theorem assumption. -/
def completedBranchUnion
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) :
    List (PrefixSuffixStep B) → Set X
  | [] => ∅
  | e :: tail =>
      (R.exact.affine e '' R.subtile e.parent) ∪ R.completedBranchUnion tail

@[simp] theorem mem_completedBranchUnion
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X)
    (edges : List (PrefixSuffixStep B)) (z : X) :
    z ∈ R.completedBranchUnion edges ↔
      ∃ e ∈ edges, z ∈ R.exact.affine e '' R.subtile e.parent := by
  induction edges with
  | nil => simp [completedBranchUnion]
  | cons e tail ih =>
      simp [completedBranchUnion, ih, or_assoc]

/-- A finite branch union is closed because every Q-native affine branch is a
homeomorphic image of a compact subtile. -/
theorem completedBranchUnion_isClosed
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X)
    (edges : List (PrefixSuffixStep B)) :
    IsClosed (R.completedBranchUnion edges) := by
  induction edges with
  | nil => simp [completedBranchUnion]
  | cons e tail ih =>
      exact (R.affine_subtile_isClosed e e.parent).union
        (by simpa [completedBranchUnion] using ih)

/-- Certified finite list of incoming edges for a target letter. -/
def incomingSteps
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) (b : B) :
    List (PrefixSuffixStep B) :=
  (AT.steps σ).filter (fun e => decide (e.letter = b))

/-- Completed graph-directed right hand side over the certified finite incoming
edge list. -/
def completedRHS
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) (b : B) : Set X :=
  {z | MTZeroLeftExtendablePath σ b [] ∧ z = R.exact.point 0} ∪
    R.completedBranchUnion (R.incomingSteps b)

/-- Exact represented Q-membership can be stated using the finite certified
edge table. -/
theorem mem_qImage_iff_finite_base_or_step
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) (b : B) (z : X) :
    z ∈ R.exact.qImage b ↔
      (MTZeroLeftExtendablePath σ b [] ∧ z = R.exact.point 0) ∨
        ∃ e ∈ AT.steps σ, e.letter = b ∧
          ∃ y ∈ R.exact.qImage e.parent, z = R.exact.affine e y := by
  rw [R.exact.mem_qImage_iff_base_or_step b z]
  constructor
  · rintro (⟨h0, hz⟩ | ⟨a, e, y, hev, hp, hl, hy, hz⟩)
    · exact Or.inl ⟨h0, hz⟩
    · subst a
      exact Or.inr ⟨e, AT.valid_mem_steps σ e hev, hl, y, hy, hz⟩
  · rintro (hbase | ⟨e, heT, hl, y, hy, hz⟩)
    · exact Or.inl ⟨hbase.1, hbase.2⟩
    · exact Or.inr ⟨e.parent, e, y,
        AT.mem_steps_decomposition σ heT, rfl, hl, hy, hz⟩

/-- Membership in an incoming completed branch can be stated without exposing
list-filter implementation details. -/
theorem mem_completedBranchUnion_incoming_iff
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) (b : B) (z : X) :
    z ∈ R.completedBranchUnion (R.incomingSteps b) ↔
      ∃ e ∈ AT.steps σ, e.letter = b ∧
        z ∈ R.exact.affine e '' R.subtile e.parent := by
  rw [R.mem_completedBranchUnion]
  simp only [incomingSteps, List.mem_filter, decide_eq_true_eq]
  tauto

/-- The finite completed right-hand side is closed, by compactness of the
subtiles and continuity of their affine branches. -/
theorem completedRHS_isClosed
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) (b : B) :
    IsClosed (R.completedRHS b) := by
  have hbase : IsClosed {z : X |
      MTZeroLeftExtendablePath σ b [] ∧ z = R.exact.point 0} := by
    by_cases h0 : MTZeroLeftExtendablePath σ b []
    · convert isClosed_singleton (x := R.exact.point 0) using 1 <;> ext z <;> simp [h0]
    · have hempty : {z : X |
        MTZeroLeftExtendablePath σ b [] ∧ z = R.exact.point 0} = ∅ := by
          ext z; simp [h0]
      simpa [hempty] using (isClosed_empty : IsClosed (∅ : Set X))
  exact hbase.union (R.completedBranchUnion_isClosed (R.incomingSteps b))

/-- **Genuine completed MT graph-directed equation.** Properness and
continuous affine branches turn the exact finite Q-recursion into the ordinary MT
set equation with no outer closure and no infinite-address intermediate. -/
theorem subtile_eq_completedRHS
    {σ : Substitution B} {AT : AlphabetTable B}
    (R : ProperExactQAffineRealization σ AT X) (b : B) :
    R.subtile b = R.completedRHS b := by
  apply Set.Subset.antisymm
  · rw [subtile]
    apply closure_minimal
    · intro z hz
      rw [R.mem_qImage_iff_finite_base_or_step b z] at hz
      rcases hz with hbase | ⟨e, he, hl, y, hy, rfl⟩
      · exact Or.inl hbase
      · refine Or.inr ((R.mem_completedBranchUnion_incoming_iff b _).2 ?_)
        exact ⟨e, he, hl, y, subset_closure hy, rfl⟩
    · exact R.completedRHS_isClosed b
  · intro z hz
    rcases hz with hbase | hbranches
    · rcases hbase with ⟨h0, rfl⟩
      exact subset_closure ((R.exact.mem_qImage_iff_base_or_step b _).2
        (Or.inl ⟨h0, rfl⟩))
    · rw [R.mem_completedBranchUnion_incoming_iff b z] at hbranches
      rcases hbranches with ⟨e, he, hl, y, hy, rfl⟩
      have hmem : R.exact.affine e y ∈ R.exact.affine e '' R.subtile e.parent :=
        ⟨y, hy, rfl⟩
      rw [R.affine_subtile_eq_closure_exactBranch e e.parent] at hmem
      have hsub : R.exact.affine e '' R.exact.qImage e.parent ⊆ R.exact.qImage b := by
        intro w hw
        rcases hw with ⟨x, hx, rfl⟩
        rw [R.exact.mem_qImage_iff_base_or_step b _]
        exact Or.inr ⟨e.parent, e, x,
          AT.mem_steps_decomposition σ he, rfl, hl, hx, rfl⟩
      exact closure_mono hsub hmem

end ProperExactQAffineRealization

end Foundations.Substitutions.Geometry
