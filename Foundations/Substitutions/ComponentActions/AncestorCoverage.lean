import Foundations.Substitutions.ComponentActions.HistoryComponents
import Foundations.Substitutions.RelationConstructorFamily

/-! Universal reachability in the actual ancestor graph from the full
irreducible incidence operator. No canonical word order is selected. This
proves graph coverage, not a measurable translation-equivariant phase selector. -/
namespace Foundations.Substitutions.ComponentActions.AncestorCoverage
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.Substitutions.ComponentActions
open Foundations.FiniteAdelicCarrier.Executable

variable {A : Type*} [Fintype A] [DecidableEq A]

def Reachable (I : Input A) (root a : A) : Prop :=
  ∃ depth : ℕ, a ∈ substituteIterate I.substitution depth root

omit [Fintype A] [DecidableEq A] in
theorem reachable_self (I : Input A) (root : A) : Reachable I root root :=
  ⟨0,by simp⟩

omit [Fintype A] [DecidableEq A] in
theorem reachable_child (I : Input A) {root a b : A}
    (parent : Reachable I root a) (child : b ∈ I.substitution a) : Reachable I root b := by
  obtain ⟨depth,present⟩ := parent
  refine ⟨depth+1,?_⟩
  rw [substituteIterate_succ]
  exact List.mem_flatMap.mpr ⟨a,present,child⟩

def supported (S : Set A) : Submodule ℚ (Coord A) where
  carrier := {v | ∀ a, a ∉ S → v a = 0}
  zero_mem' := by intro a _; rfl
  add_mem' := by
    intro v w hv hw a outside
    change v a+w a = 0
    rw [hv a outside,hw a outside,add_zero]
  smul_mem' := by intro c v hv a outside; change c*v a = 0; rw [hv a outside,mul_zero]

theorem supported_stable (I : Input A) (S : Set A)
    (closed : ∀ a ∈ S, ∀ b ∈ I.substitution a, b ∈ S) :
    ∀ v ∈ supported S, sourceOperator I v ∈ supported S := by
  classical
  intro v hv b outside
  change ∑ a : A, (incidence I b a : ℚ)*v a = 0
  apply Finset.sum_eq_zero
  intro a _
  by_cases inside : a ∈ S
  · have absent : b ∉ I.substitution a := fun present => outside (closed a inside b present)
    simp [incidence,List.count_eq_zero.mpr absent]
  · have zero : v a = 0 := hv a inside
    rw [zero,mul_zero]

omit [Fintype A] in
theorem basis_supported {S : Set A} {a : A} (inside : a ∈ S) : basis a ∈ supported S := by
  intro b outside
  have distinct : b ≠ a := by intro same; exact outside (same ▸ inside)
  simp [basis,distinct]

/-- Every letter is reached from every supplied root. Otherwise the reachable
letters span a proper nonzero rational invariant component of the full source. -/
theorem every_letter_reachable (I : Input A)
    (irreducible : Irreducible (sourceOperator I).charpoly) (root a : A) :
    Reachable I root a := by
  classical
  let S : Set A := {b | Reachable I root b}
  have closed : ∀ b ∈ S, ∀ c ∈ I.substitution b, c ∈ S := by
    intro b reached c present
    exact reachable_child I reached present
  rcases invariant_subspace_trivial_of_irreducible_charpoly (sourceOperator I) irreducible
      (supported S) (supported_stable I S closed) with zero | whole
  · have present : basis root ∈ supported S := basis_supported (reachable_self I root)
    rw [zero] at present
    have vector_zero : basis root = 0 := present
    have h := congrFun vector_zero root
    simp [basis] at h
  · by_contra outside
    have present : basis a ∈ supported S := whole ▸ Submodule.mem_top
    have h := present a outside
    simp [basis] at h

/-- Exact, terminating search. The existence proof supplies termination;
execution tests the actual finite source words, starting at depth zero. -/
def firstReachingDepth (I : Input A) (root a : A) (coverage : Reachable I root a) : ℕ :=
  Nat.find coverage

omit [Fintype A] in
theorem firstReachingDepth_correct (I : Input A) (root a : A) (coverage : Reachable I root a) :
    a ∈ substituteIterate I.substitution (firstReachingDepth I root a coverage) root :=
  Nat.find_spec coverage

def coveredReachingDepth (I : Input A)
    (irreducible : Irreducible (sourceOperator I).charpoly) (root a : A) : ℕ :=
  firstReachingDepth I root a (every_letter_reachable I irreducible root a)

theorem coveredReachingDepth_correct (I : Input A)
    (irreducible : Irreducible (sourceOperator I).charpoly) (root a : A) :
    a ∈ substituteIterate I.substitution (coveredReachingDepth I irreducible root a) root :=
  firstReachingDepth_correct I root a _

theorem source_matrix_invertible (I : Input A)
    (constant : (sourceOperator I).charpoly.coeff 0 ≠ 0) : (sourceMatrix I).det ≠ 0 := by
  rw [sourceOperator_charpoly] at constant
  rw [Matrix.det_eq_sign_charpoly_coeff]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) constant

/-- The inverse ancestor step cannot reject a letter when the full source
operator has nonzero constant term. -/
theorem every_letter_has_parent (I : Input A)
    (constant : (sourceOperator I).charpoly.coeff 0 ≠ 0) (a : A) :
    ∃ parent : A, a ∈ I.substitution parent := by
  classical
  by_contra none
  push Not at none
  have row : ∀ parent, sourceMatrix I a parent = 0 := by
    intro parent
    simp [sourceMatrix,incidenceMatrix,List.count_eq_zero.mpr (none parent)]
  exact source_matrix_invertible I constant (Matrix.det_eq_zero_of_row_eq_zero a row)

theorem source_nonerasing (I : Input A)
    (constant : (sourceOperator I).charpoly.coeff 0 ≠ 0) :
    ∀ a, I.substitution a ≠ [] := by
  intro a empty
  have column : ∀ b, sourceMatrix I b a = 0 := by
    intro b
    simp [sourceMatrix,incidenceMatrix,empty]
  exact source_matrix_invertible I constant (Matrix.det_eq_zero_of_column_eq_zero a column)

/-- The actual finite ancestor table, retaining prefix and suffix order. -/
def searchParent (I : Input A) (table : AlphabetTable A) (a : A) :
    Option (PrefixSuffixStep A) :=
  (table.steps I.substitution).find? (fun e => decide (e.letter = a))

omit [Fintype A] in
theorem searchParent_correct (I : Input A) (table : AlphabetTable A) (a : A)
    (e : PrefixSuffixStep A) (found : searchParent I table a = some e) :
    e.Valid I.substitution ∧ e.letter = a := by
  have present := List.mem_of_find?_eq_some found
  have letter := List.find?_some found
  exact ⟨mem_substitutionSteps_valid table.letters I.substitution present,
    of_decide_eq_true letter⟩

/-- No valid letter is rejected by the exact inverse-step producer. -/
theorem searchParent_covered (I : Input A) (table : AlphabetTable A)
    (constant : (sourceOperator I).charpoly.coeff 0 ≠ 0) (a : A) :
    (searchParent I table a).isSome = true := by
  obtain ⟨parent,present⟩ := every_letter_has_parent I constant a
  obtain ⟨pre,post,decomposition⟩ := List.mem_iff_append.mp present
  let e : PrefixSuffixStep A := ⟨parent,a,pre,post⟩
  have valid : e.Valid I.substitution := by
    change I.substitution parent = pre ++ [a] ++ post
    simpa only [List.singleton_append,List.append_assoc] using decomposition
  apply List.find?_isSome.mpr
  exact ⟨e,table.valid_mem_steps I.substitution e valid,by simp [e]⟩

theorem chosen_source_constant_nonzero {rel : List ℤ}
    (C : Foundations.Substitutions.ChosenRelationSource rel) (constant : rel.getD 0 0 ≠ 0) :
    (sourceOperator C.input).charpoly.coeff 0 ≠ 0 := by
  have positive : 0 < rel.length := by
    have h := C.incidence.checked
    simp only [Foundations.Substitutions.relationMatrixCheck,Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1
  rw [C.full_charpoly,Foundations.Substitutions.relation_low_coefficient rel 0 positive]
  exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr constant)

/-- Coverage applies to every realization choice of the full relation. -/
theorem chosen_source_ancestor_coverage {rel : List ℤ}
    (C : Foundations.Substitutions.ChosenRelationSource rel)
    (law : Irreducible (Foundations.RootIsolation.quotientRelationPolynomial rel).toPolynomial)
    (root a : Fin rel.length) : Reachable C.input root a :=
  every_letter_reachable C.input (C.irreducible_operator law) root a

/-- Exact countercontrol: a compatible reducible matrix has separate letter
components. Its existence does not contradict the irreducible graph theorem. -/
def disconnectedRule : Substitution (Fin 2) := ![[0,0],[1]]

def disconnectedSource : Foundations.Substitutions.ChosenRelationSource [-2,3] :=
  Foundations.Substitutions.constructRelationFamily [-2,3]
    ⟨![![2,0],![0,1]],by decide +kernel⟩
    ⟨disconnectedRule,by
      intro a b; fin_cases a <;> fin_cases b <;> simp [disconnectedRule]⟩

theorem disconnected_source_not_reachable :
    ¬ Reachable disconnectedSource.input (0 : Fin 2) 1 := by
  have absent : ∀ n : ℕ, (1 : Fin 2) ∉ substituteIterate disconnectedRule n 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro present
      rw [substituteIterate_succ] at present
      obtain ⟨parent,ancestor,child⟩ := List.mem_flatMap.mp present
      fin_cases parent
      · simpa [disconnectedRule] using child
      · exact ih ancestor
  rintro ⟨n,present⟩
  exact absent n present

#print axioms every_letter_reachable
#print axioms chosen_source_ancestor_coverage
#print axioms coveredReachingDepth_correct
#print axioms every_letter_has_parent
#print axioms searchParent_covered
#print axioms disconnected_source_not_reachable
end Foundations.Substitutions.ComponentActions.AncestorCoverage
