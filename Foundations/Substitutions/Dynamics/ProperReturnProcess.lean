import Mathlib
import Foundations.WordSubstitution
import Foundations.WordCombinatorics
import Foundations.Substitutions.Dynamics.BargeKwapiszCore
import Foundations.Substitutions.Dynamics.FiniteStrand
import Foundations.Substitutions.Dynamics.FiniteEdgeCoincidence
import Foundations.Substitutions.Dynamics.CoincidenceWitness
import Foundations.Substitutions.Dynamics.BalancedPair
import Foundations.Substitutions.Dynamics.BalancedPairEnumeration
import Foundations.Substitutions.Dynamics.InfiniteStrand
import Foundations.Substitutions.Dynamics.IntegerLattice
import Foundations.Substitutions.Dynamics.RecurrenceLattice
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers
import Foundations.FiniteDescent
import Foundations.RauzySubstitutionCombinatorics
open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.BargeKwapiszCore
open Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators Matrix

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

/-!
## Source map

This unit contains the constructive finite return, first-entry, avoidance,
renewal, and transfer-process calculus corresponding to the return and
coincidence steps in Barge--Kwapisz §§3--4. It is independent of any named
substitution family and works over the parameterized source data supplied by
the constructor.
-/
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
variable {A : Type*} [Fintype A] [DecidableEq A]

structure Input (A : Type*) where
  substitution : Substitution A

abbrev Coord (A : Type*) := A → ℚ

def basis (a : A) : Coord A := fun b => if b = a then 1 else 0

def word (w : List A) : Coord A := fun a => (parikh w a : ℚ)

@[simp] theorem word_nil : word ([] : List A) = 0 := by
  funext a
  simp [word, parikh]

theorem word_append (u v : List A) : word (u ++ v) = word u + word v := by
  funext a
  simp [word, parikh_append, Nat.cast_add, Pi.add_apply]

/-- Incidence is extracted from actual substitution images. -/
def incidence (I : Input A) (a b : A) : ℤ := ((I.substitution b).count a : ℤ)

def act (I : Input A) (v : Coord A) : Coord A :=
  fun a => ∑ b : A, (incidence I a b : ℚ) * v b

@[simp] theorem act_zero (I : Input A) : act I 0 = 0 := by
  funext a
  simp [act]

theorem act_add (I : Input A) (x y : Coord A) :
    act I (x + y) = act I x + act I y := by
  funext a
  simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem act_neg (I : Input A) (x : Coord A) : act I (-x) = -(act I x) := by
  funext a
  simp [act, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem act_sub (I : Input A) (x y : Coord A) :
    act I (x - y) = act I x - act I y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, act_add, act_neg]

/-- The defining source-derived algebraic identity. -/
theorem word_substitute (I : Input A) (w : List A) :
    word (substituteWord I.substitution w) = act I (word w) := by
  funext a
  have h := parikh_substituteWord_fintypeSum I.substitution w a
  simp only [word, act, incidence]
  rw [h]
  norm_cast

def iterate (I : Input A) : ℕ → Coord A → Coord A
  | 0, v => v
  | n + 1, v => act I (iterate I n v)

@[simp] theorem iterate_zero (I : Input A) (v : Coord A) : iterate I 0 v = v := rfl
@[simp] theorem iterate_succ (I : Input A) (n : ℕ) (v : Coord A) :
    iterate I (n + 1) v = act I (iterate I n v) := rfl

theorem iterate_add (I : Input A) (n : ℕ) (x y : Coord A) :
    iterate I n (x + y) = iterate I n x + iterate I n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, ih, act_add, iterate_succ, iterate_succ]

theorem iterate_sub (I : Input A) (n : ℕ) (x y : Coord A) :
    iterate I n (x - y) = iterate I n x - iterate I n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, ih, act_sub, iterate_succ, iterate_succ]

theorem iterate_comp (I : Input A) (n m : ℕ) (x : Coord A) :
    iterate I n (iterate I m x) = iterate I (n + m) x := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
      simpa [iterate, Nat.succ_add] using congrArg (act I) ih

/-- Prime support comes from the *actual incidence determinant*. For a zero
determinant, it is not asserted to be a finite set. -/
def incidenceMatrixZ (I : Input A) : Matrix A A ℤ := fun a b => incidence I a b

def determinant (I : Input A) : ℤ := (incidenceMatrixZ I).det

def primeSupport (I : Input A) : Set ℕ :=
  {p | Nat.Prime p ∧ p ∣ (determinant I).natAbs}

def IsUnimodular (I : Input A) : Prop := (determinant I).natAbs = 1

theorem unimodular_no_prime (I : Input A) (h : IsUnimodular I)
    (p : ℕ) : p ∉ primeSupport I := by
  intro hp
  have hdet : (determinant I).natAbs = 1 := h
  have hdiv := hp.2
  rw [hdet] at hdiv
  have hone : p = 1 := Nat.dvd_one.mp hdiv
  exact hp.1.ne_one hone

/-- Every edge is an actual occurrence, not a free digit. -/
structure Edge (I : Input A) where
  source : A
  position : Fin (I.substitution source).length

def Edge.target (I : Input A) (e : Edge I) : A :=
  (I.substitution e.source).get e.position

def Edge.prefix (I : Input A) (e : Edge I) : List A :=
  (I.substitution e.source).take e.position

def Edge.digit (I : Input A) (e : Edge I) : Coord A := word (e.prefix I)

inductive Legal (I : Input A) : A → List (Edge I) → A → Prop
  | nil (a : A) : Legal I a [] a
  | cons (e : Edge I) {es : List (Edge I)} {b : A}
      (h : Legal I (e.target I) es b) : Legal I e.source (e :: es) b

theorem Legal.append (I : Input A) {a b c : A} {u v : List (Edge I)}
    (hu : Legal I a u b) (hv : Legal I b v c) : Legal I a (u ++ v) c := by
  induction hu with
  | nil _ => simpa using hv
  | cons e h ih => simpa [List.append_assoc] using Legal.cons e (ih hv)

/-- All finite labels use the same incidence action. -/
def value (I : Input A) : List (Edge I) → Coord A
  | [] => 0
  | e :: es => e.digit I + act I (value I es)

@[simp] theorem value_nil (I : Input A) : value I [] = 0 := rfl
@[simp] theorem value_cons (I : Input A) (e : Edge I) (es : List (Edge I)) :
    value I (e :: es) = e.digit I + act I (value I es) := rfl

theorem value_append (I : Input A) (u v : List (Edge I)) :
    value I (u ++ v) = value I u + iterate I u.length (value I v) := by
  induction u with
  | nil => simp [value, iterate]
  | cons e u ih =>
      simp only [List.cons_append, value_cons, List.length_cons, iterate_succ, ih]
      rw [act_add]
      abel

def displacement (I : Input A) (u v : List (Edge I)) : Coord A :=
  value I u - value I v

theorem displacement_cons (I : Input A) (e f : Edge I)
    (u v : List (Edge I)) :
    displacement I (e :: u) (f :: v) =
      (e.digit I - f.digit I) + act I (displacement I u v) := by
  unfold displacement
  rw [value_cons, value_cons, act_sub]
  abel

theorem displacement_append (I : Input A)
    (u v s t : List (Edge I)) (h : u.length = v.length) :
    displacement I (u ++ s) (v ++ t) =
      displacement I u v + iterate I u.length (displacement I s t) := by
  unfold displacement
  rw [value_append, value_append, ← h, iterate_sub]
  abel

/-- Finite prefixes retain nonzero exact Q-native tails. -/
def completeValue (I : Input A) (u : List (Edge I)) (r : Coord A) : Coord A :=
  value I u + iterate I u.length r

theorem completeValue_append (I : Input A)
    (u v : List (Edge I)) (r : Coord A) :
    completeValue I (u ++ v) r = completeValue I u (completeValue I v r) := by
  unfold completeValue
  rw [value_append, List.length_append, iterate_add, iterate_comp]
  abel

theorem completeDifference (I : Input A)
    (u v : List (Edge I)) (ru rv : Coord A) (h : u.length = v.length) :
    completeValue I u ru - completeValue I v rv =
      displacement I u v + iterate I u.length (ru - rv) := by
  unfold completeValue displacement
  rw [← h, iterate_sub]
  abel

/-- All-level returns are computed from occurrences in actual substituted
supertiles, not supplied as an abstract return group. -/
structure SuperEdge (I : Input A) where
  depth : ℕ
  source : A
  position : Fin (substituteIterate I.substitution depth source).length

def SuperEdge.target (I : Input A) (e : SuperEdge I) : A :=
  (substituteIterate I.substitution e.depth e.source).get e.position

def SuperEdge.prefix (I : Input A) (e : SuperEdge I) : List A :=
  (substituteIterate I.substitution e.depth e.source).take e.position

def SuperEdge.digit (I : Input A) (e : SuperEdge I) : Coord A := word (e.prefix I)

def SameSuperReturn (I : Input A) (e f : SuperEdge I) : Prop :=
  e.depth = f.depth ∧ e.source = f.source ∧ e.target I = f.target I

def superReturn (I : Input A) (e f : SuperEdge I) : Coord A :=
  e.digit I - f.digit I

def allLevelReturns (I : Input A) : AddSubgroup (Coord A) :=
  AddSubgroup.closure {v | ∃ e f : SuperEdge I,
    SameSuperReturn I e f ∧ v = superReturn I e f}

theorem superReturn_mem (I : Input A) (e f : SuperEdge I)
    (h : SameSuperReturn I e f) :
    superReturn I e f ∈ allLevelReturns I := by
  apply AddSubgroup.subset_closure
  exact ⟨e, f, h, rfl⟩

/-- Forward closure is derived from all actual return generators. -/
def returnCarrier (I : Input A) : AddSubgroup (Coord A) :=
  AddSubgroup.closure {v | ∃ n : ℕ, ∃ r ∈ allLevelReturns I,
    v = iterate I n r}

theorem act_return_mem (I : Input A) {v : Coord A}
    (h : v ∈ returnCarrier I) : act I v ∈ returnCarrier I := by
  induction h using AddSubgroup.closure_induction with
  | mem v hv =>
      obtain ⟨n, r, hr, rfl⟩ := hv
      apply AddSubgroup.subset_closure
      exact ⟨n + 1, r, hr, rfl⟩
  | zero => rw [act_zero]; exact (returnCarrier I).zero_mem
  | neg v hv ih => rw [act_neg]; exact (returnCarrier I).neg_mem ih
  | add x y hx hy ihx ihy =>
      rw [act_add]
      exact (returnCarrier I).add_mem ihx ihy

def ReturnRelated (I : Input A) (x y : Coord A) : Prop :=
  x - y ∈ returnCarrier I

theorem returnRelated_act (I : Input A) {x y : Coord A}
    (h : ReturnRelated I x y) :
    ReturnRelated I (act I x) (act I y) := by
  change act I x - act I y ∈ returnCarrier I
  rw [← act_sub]
  exact act_return_mem I h

/-- The generic affine holonomy has no ABA or 2-adic parameter. -/
def affineReturnOrbit (I : Input A) (d : Coord A) : ℕ → Coord A
  | 0 => 0
  | n + 1 => d + act I (affineReturnOrbit I d n)

theorem affineReturnOrbit_concat (I : Input A) (d : Coord A) (n m : ℕ) :
    affineReturnOrbit I d (n + m) =
      affineReturnOrbit I d n + iterate I n (affineReturnOrbit I d m) := by
  induction n with
  | zero => simp [affineReturnOrbit, iterate]
  | succ n ih =>
      rw [Nat.succ_add]
      change d + act I (affineReturnOrbit I d (n + m)) =
        (d + act I (affineReturnOrbit I d n)) +
          act I (iterate I n (affineReturnOrbit I d m))
      rw [ih, act_add]
      abel

theorem affineReturnOrbit_mem (I : Input A) (d : Coord A)
    (hd : d ∈ returnCarrier I) (n : ℕ) :
    affineReturnOrbit I d n ∈ returnCarrier I := by
  induction n with
  | zero => exact (returnCarrier I).zero_mem
  | succ n ih =>
      change d + act I (affineReturnOrbit I d n) ∈ returnCarrier I
      exact (returnCarrier I).add_mem hd (act_return_mem I ih)

/-- Genuine source-generated finite histories; there is no padding edge. -/
def outgoing (I : Input A) (a : A) : List (Edge I) :=
  List.ofFn (fun i : Fin (I.substitution a).length => (⟨a, i⟩ : Edge I))

def histories (I : Input A) : ℕ → A → List (List (Edge I))
  | 0, _ => [[]]
  | n + 1, a => (outgoing I a).flatMap fun e =>
      (histories I n (e.target I)).map fun es => e :: es

/-- First-entry cylinders are derived by stopping at the first hit. The
stationary measure and contradiction induction have not been assumed. -/
def firstEntryWords (I : Input A) (target : A → Bool) :
    ℕ → A → List (List (Edge I))
  | 0, _ => []
  | n + 1, a => (outgoing I a).flatMap fun e =>
      if target (e.target I) then [[e]]
      else (firstEntryWords I target n (e.target I)).map (e :: ·)

def firstEntryCount (I : Input A) (target : A → Bool) (n : ℕ) (a : A) : ℕ :=
  (firstEntryWords I target n a).length

/-- A power-basis interpretation must prove compatibility on actual letters.
No independent beta arithmetic is bundled into the substitution constructor. -/
def coordinateMap (I : Input A) {n : ℕ} (weights : A → QCoordinateState n) :
    Coord A → QCoordinateState n :=
  fun v => ∑ a : A, v a • weights a

def LetterIntertwines (I : Input A) (R : ExactPowerBasisRing)
    (weights : A → QCoordinateState R.rank) : Prop :=
  ∀ a : A, coordinateMap I weights (act I (basis a)) =
    rationalBetaMul R (weights a)

/-- A proved letter intertwiner extends to the whole rational Parikh module.
The condition is a mathematical identity to derive from the input's incidence,
not an assumed spectral conclusion. -/
theorem coordinateMap_add (I : Input A) {n : ℕ}
    (weights : A → QCoordinateState n) (x y : Coord A) :
    coordinateMap I weights (x + y) =
      coordinateMap I weights x + coordinateMap I weights y := by
  unfold coordinateMap
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]



/-- The basis letter evaluates to its chosen coordinate. -/
theorem coordinateMap_basis (I : Input A) {n : ℕ}
    (weights : A → QCoordinateState n) (a : A) :
    coordinateMap I weights (basis a) = weights a := by
  simp [coordinateMap, basis, eq_comm]

/-- All rational Parikh vectors are finite sums of their actual letters. -/
theorem basis_decomposition (v : Coord A) :
    v = ∑ a : A, v a • basis a := by
  funext b
  simp [basis, Finset.sum_apply, eq_comm]

theorem act_smul (I : Input A) (c : ℚ) (v : Coord A) :
    act I (c • v) = c • act I v := by
  funext a
  simp [act, Pi.smul_apply, mul_comm, mul_left_comm, mul_assoc,
    Finset.mul_sum]

theorem coordinateMap_smul (I : Input A) {n : ℕ}
    (weights : A → QCoordinateState n) (c : ℚ) (v : Coord A) :
    coordinateMap I weights (c • v) =
      c • coordinateMap I weights v := by
  unfold coordinateMap
  simp [Pi.smul_apply, smul_smul, Finset.smul_sum, mul_comm]

theorem coordinateMap_sub (I : Input A) {n : ℕ}
    (weights : A → QCoordinateState n) (x y : Coord A) :
    coordinateMap I weights (x - y) =
      coordinateMap I weights x - coordinateMap I weights y := by
  unfold coordinateMap
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- Checking the actual substitution incidence columns is sufficient: the
candidate arithmetic action then intertwines *every* Q-native source. -/
theorem coordinateMap_act (I : Input A)
    (R : ExactPowerBasisRing) (weights : A → QCoordinateState R.rank)
    (h : LetterIntertwines I R weights) (v : Coord A) :
    coordinateMap I weights (act I v) =
      rationalBetaMul R (coordinateMap I weights v) := by
  have hactSum (s : Finset A) (f : A → Coord A) :
      act I (∑ a ∈ s, f a) = ∑ a ∈ s, act I (f a) := by
    induction s using Finset.induction_on with
    | empty => simp [act_zero]
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, act_add, ih]
  have hmapSum (s : Finset A) (f : A → Coord A) :
      coordinateMap I weights (∑ a ∈ s, f a) =
        ∑ a ∈ s, coordinateMap I weights (f a) := by
    induction s using Finset.induction_on with
    | empty => simp [coordinateMap]
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, coordinateMap_add, ih]
  have hbetaSum (s : Finset A) (f : A → QCoordinateState R.rank) :
      rationalBetaMul R (∑ a ∈ s, f a) =
        ∑ a ∈ s, rationalBetaMul R (f a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, rationalBetaMul_add, ih]
  rw [basis_decomposition v]
  rw [hactSum Finset.univ, hmapSum Finset.univ,
    hmapSum Finset.univ, hbetaSum Finset.univ]
  apply Finset.sum_congr rfl
  intro a ha
  rw [act_smul, coordinateMap_smul, coordinateMap_smul,
    rationalBetaMul_smul, coordinateMap_basis, h a]

/-- All substitution depths transport through the same proved intertwiner. -/
theorem coordinateMap_iterate (I : Input A)
    (R : ExactPowerBasisRing) (weights : A → QCoordinateState R.rank)
    (h : LetterIntertwines I R weights) (n : ℕ) (v : Coord A) :
    coordinateMap I weights (iterate I n v) =
      rationalBetaPowMul R n (coordinateMap I weights v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ, coordinateMap_act I R weights h, ih]
      rfl

/-- Under an actual intertwiner, the contact defect has one and the same
semantic interpretation at every depth, retaining both nonzero tails. -/
theorem coordinateMap_completeDifference (I : Input A)
    (R : ExactPowerBasisRing) (weights : A → QCoordinateState R.rank)
    (h : LetterIntertwines I R weights)
    (u v : List (Edge I)) (ru rv : Coord A)
    (hlen : u.length = v.length) :
    coordinateMap I weights (completeValue I u ru - completeValue I v rv) =
      coordinateMap I weights (displacement I u v) +
      rationalBetaPowMul R u.length (coordinateMap I weights (ru - rv)) := by
  rw [completeDifference I u v ru rv hlen, coordinateMap_add,
    coordinateMap_iterate I R weights h]

/-- The all-level forward carrier is constructed in rational coordinates;
semantic transport cannot manufacture a new return independently. -/
theorem superReturn_source_related (I : Input A) (e f : SuperEdge I)
    (h : SameSuperReturn I e f) :
    ReturnRelated I (e.digit I) (f.digit I) := by
  change superReturn I e f ∈ returnCarrier I
  apply AddSubgroup.subset_closure
  exact ⟨0, superReturn I e f, superReturn_mem I e f h, rfl⟩

/-- A finite first-entry recursion on actual transition occurrences. -/
@[simp] theorem firstEntryCount_zero (I : Input A)
    (target : A → Bool) (a : A) :
    firstEntryCount I target 0 a = 0 := rfl

@[simp] theorem firstEntryWords_succ (I : Input A)
    (target : A → Bool) (n : ℕ) (a : A) :
    firstEntryWords I target (n + 1) a =
      (outgoing I a).flatMap (fun e =>
        if target (e.target I) then [[e]]
        else (firstEntryWords I target n (e.target I)).map (e :: ·)) := rfl

/-- Generic finite legal histories are computed, not supplied as certificates. -/
def firstEdge (I : Input A)
    (hne : ∀ a : A, 0 < (I.substitution a).length) (a : A) : Edge I :=
  ⟨a, ⟨0, hne a⟩⟩

def firstHistory (I : Input A)
    (hne : ∀ a : A, 0 < (I.substitution a).length) :
    ℕ → A → List (Edge I)
  | 0, _ => []
  | n + 1, a =>
      let e := firstEdge I hne a
      e :: firstHistory I hne n (e.target I)

@[simp] theorem firstHistory_length (I : Input A)
    (hne : ∀ a : A, 0 < (I.substitution a).length)
    (n : ℕ) (a : A) :
    (firstHistory I hne n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [firstHistory, ih]

theorem firstHistory_legal (I : Input A)
    (hne : ∀ a : A, 0 < (I.substitution a).length)
    (n : ℕ) (a : A) :
    ∃ b : A, Legal I a (firstHistory I hne n a) b := by
  induction n generalizing a with
  | zero => exact ⟨a, Legal.nil a⟩
  | succ n ih =>
      let e := firstEdge I hne a
      obtain ⟨b, hb⟩ := ih (e.target I)
      exact ⟨b, Legal.cons e hb⟩


/-! ## Exact finite path certification and paired-history generation -/

/-- Every enumerated history has the correct depth and a genuine endpoint. -/
theorem histories_sound (I : Input A) (n : ℕ) (a : A)
    (w : List (Edge I)) (hw : w ∈ histories I n a) :
    w.length = n ∧ ∃ b : A, Legal I a w b := by
  induction n generalizing a w with
  | zero =>
      have heq : w = [] := by simpa [histories] using hw
      subst w
      exact ⟨rfl, a, Legal.nil a⟩
  | succ n ih =>
      rcases List.mem_flatMap.mp hw with ⟨e, he, hmap⟩
      rcases List.mem_map.mp hmap with ⟨es, hes, hword⟩
      have hsource : e.source = a := by
        unfold outgoing at he
        simp only [List.mem_ofFn] at he
        rcases he with ⟨i, rfl⟩
        rfl
      obtain ⟨hlen, b, hlegal⟩ := ih (e.target I) es hes
      have hw' : w = e :: es := hword.symm
      subst w
      refine ⟨by simp [hlen], b, ?_⟩
      rw [← hsource]
      exact Legal.cons e hlegal

/-- The paired process is a product of two actually generated finite paths;
no independent pair-transition certificate is accepted as constructor data. -/
def pairedHistories (I : Input A) (n : ℕ) (a b : A) :
    List (List (Edge I) × List (Edge I)) :=
  (histories I n a).flatMap fun u =>
    (histories I n b).map fun v => (u, v)

/-- Both paired branches have exactly the same cocycle time. -/
theorem pairedHistories_depth (I : Input A) (n : ℕ) (a b : A)
    (u v : List (Edge I)) (h : (u, v) ∈ pairedHistories I n a b) :
    u.length = n ∧ v.length = n := by
  rcases List.mem_flatMap.mp h with ⟨u', hu, hv⟩
  rcases List.mem_map.mp hv with ⟨v', hv', hp⟩
  have hp' : (u', v') = (u, v) := hp
  obtain ⟨hu', hv''⟩ := Prod.mk.inj hp'
  subst u
  subst v
  exact ⟨(histories_sound I n a u' hu).1,
    (histories_sound I n b v' hv').1⟩

/-! ## Strong approximation as a downstream semantic theorem

The domain of computation is always `Coord A`; completed spaces appear only in
the theorem's target. In particular the arithmetic neighborhood-hitting
hypothesis is visible, not installed as a successful machine field. -/
section Approximation
variable (I : Input A)
variable {L Y Q : Type*} [TopologicalSpace L]
  [TopologicalSpace Y] [TopologicalSpace Q]

/-- A property of an independently constructed semantic evaluator. -/
def OpenHit (eval : L → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → U.Nonempty → ∃ ell : L, eval ell ∈ U

/-- The exact point in the open preimage is made explicit. -/
theorem source_open_hit (source : Coord A → L) (eval : L → Y)
    (hsource : DenseRange source) (heval : Continuous eval)
    (hhit : OpenHit eval) :
    ∀ U : Set Y, IsOpen U → U.Nonempty →
      ∃ q : Coord A, eval (source q) ∈ U := by
  intro U hU hne
  obtain ⟨ell, hell⟩ := hhit U hU hne
  have hpre : IsOpen (eval ⁻¹' U) := hU.preimage heval
  obtain ⟨q, hq⟩ := hsource.exists_mem_open hpre ⟨ell, hell⟩
  exact ⟨q, hq⟩

/-- Every nonempty semantic open set is hit by an exact Q-native source. -/
theorem source_dense (source : Coord A → L) (eval : L → Y)
    (hsource : DenseRange source) (heval : Continuous eval)
    (hhit : OpenHit eval) :
    DenseRange (fun q : Coord A => eval (source q)) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hne
  obtain ⟨q, hq⟩ := source_open_hit source eval hsource heval hhit U hU hne
  exact ⟨eval (source q), hq, ⟨q, rfl⟩⟩

/-- Only an exact factorization, not normalization, transports this density. -/
theorem factorized_dense (source : Coord A → L) (eval : L → Y)
    (adelicEval : Coord A → Y)
    (hsource : DenseRange source) (heval : Continuous eval)
    (hhit : OpenHit eval)
    (hfactor : ∀ q, eval (source q) = adelicEval q) :
    DenseRange adelicEval := by
  have hdense := source_dense source eval hsource heval hhit
  convert hdense using 1
  funext q
  exact (hfactor q).symm

end Approximation


/-! ## Return classes of genuinely generated paired histories -/

/-- Forward return closure persists through every substitution depth. -/
theorem iterate_return_mem (I : Input A) (n : ℕ) {r : Coord A}
    (hr : r ∈ returnCarrier I) : iterate I n r ∈ returnCarrier I := by
  induction n with
  | zero => exact hr
  | succ n ih =>
      rw [iterate_succ]
      exact act_return_mem I ih

/-- The digit relation is checked on actual occurrence edges, not on an
independent alphabet of admissible arithmetic labels. -/
def EdgeReturnRelated (I : Input A) (e f : Edge I) : Prop :=
  e.digit I - f.digit I ∈ returnCarrier I

/-- A paired finite word satisfies the return relation at every actual step. -/
inductive PairedReturnPath (I : Input A) :
    List (Edge I) → List (Edge I) → Prop
  | nil : PairedReturnPath I [] []
  | cons (e f : Edge I) {u v : List (Edge I)}
      (hd : EdgeReturnRelated I e f)
      (ht : PairedReturnPath I u v) :
      PairedReturnPath I (e :: u) (f :: v)

/-- The paired path relation always records equal cocycle time. -/
theorem PairedReturnPath.equal_length (I : Input A)
    {u v : List (Edge I)} (h : PairedReturnPath I u v) :
    u.length = v.length := by
  induction h with
  | nil => rfl
  | cons e f hd ht ih => simp [ih]

/-- The contact difference of every return-compatible paired path belongs to
its source-derived return carrier. This is an induction on the actual paired
occurrences, with no finite-graph closure certificate supplied as an input. -/
theorem PairedReturnPath.displacement_mem (I : Input A)
    {u v : List (Edge I)} (h : PairedReturnPath I u v) :
    displacement I u v ∈ returnCarrier I := by
  induction h with
  | nil =>
      simpa [displacement, value] using (returnCarrier I).zero_mem
  | cons e f hd ht ih =>
      rw [displacement_cons]
      exact (returnCarrier I).add_mem hd (act_return_mem I ih)

/-- Transport of the entire arithmetic contact, including two nonzero tails.
The last condition is the residual relation, not a claim of coincidence. -/
theorem PairedReturnPath.complete_related (I : Input A)
    {u v : List (Edge I)} (h : PairedReturnPath I u v)
    {ru rv : Coord A} (hr : ReturnRelated I ru rv) :
    ReturnRelated I (completeValue I u ru) (completeValue I v rv) := by
  have hlen := h.equal_length I
  rw [ReturnRelated, completeDifference I u v ru rv hlen]
  have htail := iterate_return_mem I u.length hr
  exact (returnCarrier I).add_mem (h.displacement_mem I) htail

/-! ## First entry as a proved finite source process -/

/-- A first-entry word reaches the target on its final edge and avoids it
at all earlier edge targets. Its legality is part of its derivation. -/
inductive FirstHit (I : Input A) (target : A → Bool) :
    A → List (Edge I) → A → Prop
  | hit (e : Edge I) (he : target (e.target I) = true) :
      FirstHit I target e.source [e] (e.target I)
  | step (e : Edge I) {u : List (Edge I)} {b : A}
      (hne : target (e.target I) = false)
      (hu : FirstHit I target (e.target I) u b) :
      FirstHit I target e.source (e :: u) b

/-- Every first-entry witness is a genuine legal path. -/
theorem FirstHit.legal (I : Input A) (target : A → Bool)
    {a b : A} {u : List (Edge I)} (h : FirstHit I target a u b) :
    Legal I a u b := by
  induction h with
  | hit e he => exact Legal.cons e (Legal.nil (e.target I))
  | step e hne hu ih => exact Legal.cons e ih

/-- Its final endpoint is in the selected target, irrespective of depth. -/
theorem FirstHit.target_true (I : Input A) (target : A → Bool)
    {a b : A} {u : List (Edge I)} (h : FirstHit I target a u b) :
    target b = true := by
  induction h with
  | hit e he => exact he
  | step e hne hu ih => exact ih

/-- No first-entry witness is an empty word. -/
theorem FirstHit.nonempty (I : Input A) (target : A → Bool)
    {a b : A} {u : List (Edge I)} (h : FirstHit I target a u b) :
    u ≠ [] := by
  cases h with
  | hit e he => simp
  | step e hne hu => simp

/-- The bounded first-entry enumerator is sound: each output comes with an
actual endpoint and an explicit first-hit derivation. -/
theorem firstEntryWords_sound (I : Input A) (target : A → Bool)
    (n : ℕ) (a : A) (u : List (Edge I))
    (hu : u ∈ firstEntryWords I target n a) :
    ∃ b : A, FirstHit I target a u b := by
  induction n generalizing a u with
  | zero =>
      simp [firstEntryWords] at hu
  | succ n ih =>
      rw [firstEntryWords] at hu
      obtain ⟨e, he, hbranch⟩ := List.mem_flatMap.mp hu
      have hsource : e.source = a := by
        unfold outgoing at he
        simp only [List.mem_ofFn] at he
        rcases he with ⟨i, rfl⟩
        rfl
      cases ht : target (e.target I) with
      | true =>
          have hu : u = [e] := by simpa [ht] using hbranch
          subst u
          refine ⟨e.target I, ?_⟩
          rw [← hsource]
          exact FirstHit.hit e ht
      | false =>
          simp only [ht] at hbranch
          obtain ⟨v, hv, hcons⟩ := List.mem_map.mp hbranch
          have huv : u = e :: v := hcons.symm
          subst u
          obtain ⟨b, hb⟩ := ih (e.target I) v hv
          refine ⟨b, ?_⟩
          rw [← hsource]
          exact FirstHit.step e ht hb

/-- The first-entry bound does not overcount lengths: the stopping event
has occurred by the requested finite horizon. -/
theorem firstEntryWords_length_le (I : Input A) (target : A → Bool)
    (n : ℕ) (a : A) (u : List (Edge I))
    (hu : u ∈ firstEntryWords I target n a) : u.length ≤ n := by
  induction n generalizing a u with
  | zero => simp [firstEntryWords] at hu
  | succ n ih =>
      rw [firstEntryWords] at hu
      obtain ⟨e, he, hbranch⟩ := List.mem_flatMap.mp hu
      cases ht : target (e.target I) with
      | true =>
          have hu : u = [e] := by simpa [ht] using hbranch
          subst u
          simp
      | false =>
          simp only [ht] at hbranch
          obtain ⟨v, hv, hcons⟩ := List.mem_map.mp hbranch
          have huv : u = e :: v := hcons.symm
          subst u
          have hvlen := ih (e.target I) v hv
          simp only [List.length_cons]
          exact Nat.succ_le_succ hvlen


/-- Enumeration of the product graph supplies the legal endpoints of both
branches. This is the source-derived product transition, not a free pair graph. -/
theorem pairedHistories_legal (I : Input A) (n : ℕ) (a b : A)
    (u v : List (Edge I)) (h : (u, v) ∈ pairedHistories I n a b) :
    (∃ a', Legal I a u a') ∧ (∃ b', Legal I b v b') := by
  obtain ⟨u', hu, hv⟩ := List.mem_flatMap.mp h
  obtain ⟨v', hv', hp⟩ := List.mem_map.mp hv
  have hp' : (u', v') = (u, v) := hp
  obtain ⟨hu', hv''⟩ := Prod.mk.inj hp'
  subst u
  subst v
  exact ⟨(histories_sound I n a u' hu).2,
    (histories_sound I n b v' hv').2⟩

/-- The first-entry enumerator produces a legal source path ending in the
specified target, with no appeal to a measure or a recurrent-class oracle. -/
theorem firstEntryWords_legal_target (I : Input A)
    (target : A → Bool) (n : ℕ) (a : A) (u : List (Edge I))
    (hu : u ∈ firstEntryWords I target n a) :
    ∃ b : A, Legal I a u b ∧ target b = true := by
  obtain ⟨b, hb⟩ := firstEntryWords_sound I target n a u hu
  exact ⟨b, hb.legal I target, hb.target_true I target⟩

/-- Return congruence is an equivalence relation, directly from the derived
additive carrier. It is not a coincidence or a geometric separation claim. -/
theorem returnRelated_refl (I : Input A) (x : Coord A) :
    ReturnRelated I x x := by
  change x - x ∈ returnCarrier I
  rw [sub_self]
  exact (returnCarrier I).zero_mem

theorem returnRelated_symm (I : Input A) {x y : Coord A}
    (h : ReturnRelated I x y) : ReturnRelated I y x := by
  change y - x ∈ returnCarrier I
  have heq : y - x = -(x - y) := by abel
  rw [heq]
  exact (returnCarrier I).neg_mem h

theorem returnRelated_trans (I : Input A) {x y z : Coord A}
    (hxy : ReturnRelated I x y) (hyz : ReturnRelated I y z) :
    ReturnRelated I x z := by
  change x - z ∈ returnCarrier I
  have hsum := (returnCarrier I).add_mem hxy hyz
  have heq : (x - y) + (y - z) = x - z := by abel
  rw [heq] at hsum
  exact hsum

/-! ## The paired first-entry process is generated by the substitution itself.

A paired step retains both occurrence edges; its target and Q-native difference
are calculated, not supplied as unrelated transition labels. The finite first-hit
relation records the last edge and every preceding avoidance explicitly.
-/

abbrev PairedStep (I : Input A) := Edge I × Edge I

def pairedSource (I : Input A) (s : PairedStep I) : A × A :=
  (s.1.source, s.2.source)

def pairedTarget (I : Input A) (s : PairedStep I) : A × A :=
  (s.1.target I, s.2.target I)

def pairedDigit (I : Input A) (s : PairedStep I) : Coord A :=
  s.1.digit I - s.2.digit I

def pairedOutgoing (I : Input A) (a b : A) : List (PairedStep I) :=
  (outgoing I a).flatMap fun e =>
    (outgoing I b).map fun f => (e, f)

/-- All finite paths in the paired transition graph have a derivation from
actual occurrences on both sides. -/
inductive PairedLegal (I : Input A) : (A × A) → List (PairedStep I) → (A × A) → Prop
  | nil (s : A × A) : PairedLegal I s [] s
  | cons (e : PairedStep I) {u : List (PairedStep I)} {t : A × A}
      (h : PairedLegal I (pairedTarget I e) u t) :
      PairedLegal I (pairedSource I e) (e :: u) t

/-- The paired graph is exactly the synchronous product of the two legal
substitution-edge graphs. No independent product graph is assumed. -/
theorem PairedLegal.projections (I : Input A)
    {s t : A × A} {u : List (PairedStep I)}
    (h : PairedLegal I s u t) :
    Legal I s.1 (u.map Prod.fst) t.1 ∧
    Legal I s.2 (u.map Prod.snd) t.2 := by
  induction h with
  | nil s =>
      exact ⟨Legal.nil s.1, Legal.nil s.2⟩
  | @cons e es t h ih =>
      exact ⟨Legal.cons e.1 ih.1, Legal.cons e.2 ih.2⟩

/-- The paired value is the exact difference of the two original finite
addresses, not a new independently specified cocycle. -/
def pairedValue (I : Input A) : List (PairedStep I) → Coord A
  | [] => 0
  | s :: u => pairedDigit I s + act I (pairedValue I u)

theorem pairedValue_eq_displacement (I : Input A)
    (u : List (PairedStep I)) :
    pairedValue I u = displacement I (u.map Prod.fst) (u.map Prod.snd) := by
  induction u with
  | nil => simp [pairedValue, displacement, value]
  | cons s u ih =>
      simp only [pairedValue, List.map_cons]
      rw [displacement_cons, ih]
      rfl

/-- A first return is a positive-length paired path whose earlier endpoints
avoid the target. The terminal hit is a genuine occurrence step. -/
inductive PairedFirstHit (I : Input A) (target : A × A → Bool) :
    (A × A) → List (PairedStep I) → (A × A) → Prop
  | hit (s : PairedStep I) (hs : target (pairedTarget I s) = true) :
      PairedFirstHit I target (pairedSource I s) [s] (pairedTarget I s)
  | step (s : PairedStep I) {u : List (PairedStep I)} {t : A × A}
      (hs : target (pairedTarget I s) = false)
      (hu : PairedFirstHit I target (pairedTarget I s) u t) :
      PairedFirstHit I target (pairedSource I s) (s :: u) t

theorem PairedFirstHit.legal (I : Input A) (target : A × A → Bool)
    {s t : A × A} {u : List (PairedStep I)}
    (h : PairedFirstHit I target s u t) : PairedLegal I s u t := by
  induction h with
  | hit e he => exact PairedLegal.cons e (PairedLegal.nil (pairedTarget I e))
  | step e he hu ih => exact PairedLegal.cons e ih

theorem PairedFirstHit.target_true (I : Input A) (target : A × A → Bool)
    {s t : A × A} {u : List (PairedStep I)}
    (h : PairedFirstHit I target s u t) : target t = true := by
  induction h with
  | hit e he => exact he
  | step e he hu ih => exact ih

theorem PairedFirstHit.nonempty (I : Input A) (target : A × A → Bool)
    {s t : A × A} {u : List (PairedStep I)}
    (h : PairedFirstHit I target s u t) : u ≠ [] := by
  cases h with
  | hit e he => simp
  | step e he hu => simp

/-- The executable paired first-entry recursion stops at a real hit and
retains every preceding edge rather than replacing it by a count. -/
def pairedFirstEntryWords (I : Input A) (target : A × A → Bool) :
    ℕ → A × A → List (List (PairedStep I))
  | 0, _ => []
  | n + 1, s => (pairedOutgoing I s.1 s.2).flatMap fun e =>
      if target (pairedTarget I e) then [[e]]
      else (pairedFirstEntryWords I target n (pairedTarget I e)).map (e :: ·)

/-- Every enumerated word admits the displayed first-hit derivation. -/
theorem pairedFirstEntryWords_sound (I : Input A) (target : A × A → Bool)
    (n : ℕ) (s : A × A) (u : List (PairedStep I))
    (hu : u ∈ pairedFirstEntryWords I target n s) :
    ∃ t : A × A, PairedFirstHit I target s u t := by
  induction n generalizing s u with
  | zero =>
      simp [pairedFirstEntryWords] at hu
  | succ n ih =>
      rw [pairedFirstEntryWords] at hu
      obtain ⟨e, he, hbranch⟩ := List.mem_flatMap.mp hu
      have hsource : pairedSource I e = s := by
        unfold pairedOutgoing at he
        obtain ⟨e₁, he₁, he₂⟩ := List.mem_flatMap.mp he
        obtain ⟨e₂, he₂, hp⟩ := List.mem_map.mp he₂
        have h₁ : e₁.source = s.1 := by
          unfold outgoing at he₁
          simp only [List.mem_ofFn] at he₁
          rcases he₁ with ⟨i, rfl⟩
          rfl
        have h₂ : e₂.source = s.2 := by
          unfold outgoing at he₂
          simp only [List.mem_ofFn] at he₂
          rcases he₂ with ⟨i, rfl⟩
          rfl
        have heq : (e₁, e₂) = e := hp
        subst e
        exact Prod.ext h₁ h₂
      cases ht : target (pairedTarget I e) with
      | true =>
          have hu : u = [e] := by simpa [ht] using hbranch
          subst u
          refine ⟨pairedTarget I e, ?_⟩
          rw [← hsource]
          exact PairedFirstHit.hit e ht
      | false =>
          simp only [ht] at hbranch
          obtain ⟨v, hv, hcons⟩ := List.mem_map.mp hbranch
          have huv : u = e :: v := hcons.symm
          subst u
          obtain ⟨t, htail⟩ := ih (pairedTarget I e) v hv
          refine ⟨t, ?_⟩
          rw [← hsource]
          exact PairedFirstHit.step e ht htail

/-- The bounded search never mistakes a truncated path for a first hit. -/
theorem pairedFirstEntryWords_length_le (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A)
    (u : List (PairedStep I))
    (hu : u ∈ pairedFirstEntryWords I target n s) : u.length ≤ n := by
  induction n generalizing s u with
  | zero => simp [pairedFirstEntryWords] at hu
  | succ n ih =>
      rw [pairedFirstEntryWords] at hu
      obtain ⟨e, he, hbranch⟩ := List.mem_flatMap.mp hu
      cases ht : target (pairedTarget I e) with
      | true =>
          have hu : u = [e] := by simpa [ht] using hbranch
          subst u
          simp
      | false =>
          simp only [ht] at hbranch
          obtain ⟨v, hv, hcons⟩ := List.mem_map.mp hbranch
          have huv : u = e :: v := hcons.symm
          subst u
          exact Nat.succ_le_succ (ih (pairedTarget I e) v hv)

/-- Each paired first-entry cylinder has the same displacement obtained by
running the two genuine symbolic histories through the original cocycle. -/
theorem pairedFirstEntryWords_displacement (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A)
    (u : List (PairedStep I))
    (hu : u ∈ pairedFirstEntryWords I target n s) :
    ∃ t : A × A,
      PairedLegal I s u t ∧ target t = true ∧
      pairedValue I u = displacement I (u.map Prod.fst) (u.map Prod.snd) := by
  obtain ⟨t, h⟩ := pairedFirstEntryWords_sound I target n s u hu
  exact ⟨t, h.legal I target, h.target_true I target,
    pairedValue_eq_displacement I u⟩

/-- The first-entry count is the exact sum of the true-hit contribution and
all surviving source-generated branches. It is not a probabilistic assumption. -/
def pairedFirstEntryCount (I : Input A) (target : A × A → Bool)
    (n : ℕ) (s : A × A) : ℕ :=
  (pairedFirstEntryWords I target n s).length

theorem pairedFirstEntryCount_succ (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A) :
    pairedFirstEntryCount I target (n + 1) s =
      ((pairedOutgoing I s.1 s.2).map fun e =>
        if target (pairedTarget I e) then 1
        else pairedFirstEntryCount I target n (pairedTarget I e)).sum := by
  unfold pairedFirstEntryCount
  rw [pairedFirstEntryWords, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  split
  · rfl
  · simp [pairedFirstEntryCount]

/-! ## An online arithmetic lift, with no family-specific return law.

The snapshot retains the unquotiented rational Parikh difference. Its update
is determined by the current source-generated paired edge and the actual
substitution depth. Reduction modulo a finite-place lattice is a separate
interpretation of this exact state, never its definition.
-/

structure ContactSnapshot (I : Input A) where
  endpoint : A × A
  depth : ℕ
  difference : Coord A

def initialContact (I : Input A) (s : A × A) : ContactSnapshot I :=
  ⟨s, 0, 0⟩

def contactAdvance (I : Input A) (z : ContactSnapshot I)
    (e : PairedStep I) : ContactSnapshot I :=
  ⟨pairedTarget I e, z.depth + 1,
    z.difference + iterate I z.depth (pairedDigit I e)⟩

def contactRun (I : Input A) (z : ContactSnapshot I)
    (u : List (PairedStep I)) : ContactSnapshot I :=
  u.foldl (contactAdvance I) z

/-- Commutativity of the powers with their generating incidence action is
proved here from the actual recursive definition, not supplied as matrix data. -/
theorem iterate_act (I : Input A) (n : ℕ) (v : Coord A) :
    iterate I n (act I v) = act I (iterate I n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ, ih, iterate_succ]

theorem iterate_succ_right (I : Input A) (n : ℕ) (v : Coord A) :
    iterate I (n + 1) v = iterate I n (act I v) := by
  rw [iterate_act, iterate_succ]

/-- Running a complete suffix from an arbitrary snapshot adds exactly its
shifted Q-native address. This is the central online/closed-form agreement. -/
theorem iterate_zero_vector (I : Input A) (n : ℕ) :
    iterate I n (0 : Coord A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, ih, act_zero]

theorem contactRun_difference (I : Input A) (z : ContactSnapshot I)
    (u : List (PairedStep I)) :
    (contactRun I z u).difference =
      z.difference + iterate I z.depth (pairedValue I u) := by
  induction u generalizing z with
  | nil =>
      simp [contactRun, pairedValue, iterate_zero_vector]
  | cons e u ih =>
      change (contactRun I (contactAdvance I z e) u).difference =
        z.difference + iterate I z.depth
          (pairedDigit I e + act I (pairedValue I u))
      rw [ih]
      change (z.difference + iterate I z.depth (pairedDigit I e)) +
          iterate I (z.depth + 1) (pairedValue I u) = _
      rw [iterate_succ_right, iterate_add]
      abel

/-- Depth and endpoints are transported by genuine paired paths, independently
of the arithmetic interpretation. -/
theorem contactRun_depth (I : Input A) (z : ContactSnapshot I)
    (u : List (PairedStep I)) :
    (contactRun I z u).depth = z.depth + u.length := by
  induction u generalizing z with
  | nil => simp [contactRun]
  | cons e u ih =>
      change (contactRun I (contactAdvance I z e) u).depth = _
      rw [ih]
      change (z.depth + 1) + u.length = z.depth + (u.length + 1)
      omega

theorem contactRun_endpoint (I : Input A) (z : ContactSnapshot I)
    {s t : A × A} {u : List (PairedStep I)}
    (h : PairedLegal I s u t) (hz : z.endpoint = s) :
    (contactRun I z u).endpoint = t := by
  induction h generalizing z with
  | nil s =>
      simpa [contactRun] using hz
  | @cons e es t h ih =>
      change (contactRun I (contactAdvance I z e) _).endpoint = _
      apply ih
      rfl

/-- The lift computes the same displacement as the original two symbolic
histories, with full integral content retained in rational coordinates. -/
theorem contactRun_initial (I : Input A) (s : A × A)
    (u : List (PairedStep I)) :
    (contactRun I (initialContact I s) u).difference =
      displacement I (u.map Prod.fst) (u.map Prod.snd) := by
  rw [contactRun_difference, pairedValue_eq_displacement]
  simp [initialContact]

/-- An actual first-entry witness gives a source-generated snapshot with
correct target, exact depth and the unquotiented arithmetic displacement. -/
theorem pairedFirstHit_snapshot (I : Input A)
    (target : A × A → Bool) {s t : A × A}
    {u : List (PairedStep I)} (h : PairedFirstHit I target s u t) :
    (contactRun I (initialContact I s) u).endpoint = t ∧
    (contactRun I (initialContact I s) u).depth = u.length ∧
    (contactRun I (initialContact I s) u).difference =
      displacement I (u.map Prod.fst) (u.map Prod.snd) := by
  refine ⟨contactRun_endpoint I _ (h.legal I target) rfl, ?_,
    contactRun_initial I s u⟩
  simpa [initialContact] using contactRun_depth I (initialContact I s) u

/-- A finite first-hit search can therefore be inspected without ever
replacing its contact vector by a residue or a Boolean coincidence flag. -/
def pairedFirstEntrySnapshots (I : Input A) (target : A × A → Bool)
    (n : ℕ) (s : A × A) : List (ContactSnapshot I) :=
  (pairedFirstEntryWords I target n s).map
    (contactRun I (initialContact I s))


/-! ## Completeness of the source-generated paired first-entry search

The preceding soundness theorem proves that the enumerator never invents a hit.
Conversely, a finite first-hit derivation is enumerated at its exact length.
This turns a bounded first-entry transcript into exhaustive finite evidence at
that horizon, without asserting that the horizon captures infinite histories. -/

theorem pairedOutgoing_contains (I : Input A) (e : PairedStep I) :
    e ∈ pairedOutgoing I e.1.source e.2.source := by
  apply List.mem_flatMap.mpr
  refine ⟨e.1, ?_, ?_⟩
  · unfold outgoing
    exact List.mem_ofFn.mpr ⟨e.1.position, rfl⟩
  · apply List.mem_map.mpr
    refine ⟨e.2, ?_, rfl⟩
    unfold outgoing
    exact List.mem_ofFn.mpr ⟨e.2.position, rfl⟩

/-- Completeness is induction on the actual first-hit derivation, not on an
uninterpreted reachability predicate. Each recursive step is the corresponding
source-generated occurrence branch of the executable enumerator. -/
theorem PairedFirstHit.enumerated (I : Input A)
    (target : A × A → Bool) {s t : A × A}
    {u : List (PairedStep I)} (h : PairedFirstHit I target s u t) :
    u ∈ pairedFirstEntryWords I target u.length s := by
  induction h with
  | hit e he =>
      change [e] ∈ pairedFirstEntryWords I target 1 (pairedSource I e)
      unfold pairedFirstEntryWords
      apply List.mem_flatMap.mpr
      refine ⟨e, pairedOutgoing_contains I e, ?_⟩
      simp [he]
  | step e he hu ih =>
      change (e :: _) ∈ pairedFirstEntryWords I target (_ + 1) (pairedSource I e)
      unfold pairedFirstEntryWords
      apply List.mem_flatMap.mpr
      refine ⟨e, pairedOutgoing_contains I e, ?_⟩
      simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_map]
      exact ⟨_, ih, rfl⟩

/-- At the exact horizon, executable membership and an inductively exposed
first-hit derivation are equivalent. This is a finite completeness theorem,
not a recurrence, density, or coincidence theorem. -/
theorem pairedFirstEntry_exact_iff (I : Input A)
    (target : A × A → Bool) (s : A × A)
    (u : List (PairedStep I)) :
    u ∈ pairedFirstEntryWords I target u.length s ↔
      ∃ t, PairedFirstHit I target s u t := by
  constructor
  · intro hu
    exact pairedFirstEntryWords_sound I target u.length s u hu
  · rintro ⟨t, h⟩
    exact h.enumerated I target

/-- Increasing the search horizon preserves every already completed first hit.
The stopped branch contributes its original singleton, while an avoiding
branch is extended using the induction hypothesis at its actual target. -/
theorem pairedFirstEntryWords_mono (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A)
    (u : List (PairedStep I))
    (hu : u ∈ pairedFirstEntryWords I target n s) :
    u ∈ pairedFirstEntryWords I target (n + 1) s := by
  induction n generalizing s u with
  | zero =>
      simp [pairedFirstEntryWords] at hu
  | succ n ih =>
      rw [pairedFirstEntryWords] at hu
      obtain ⟨e, he, hbranch⟩ := List.mem_flatMap.mp hu
      rw [pairedFirstEntryWords]
      apply List.mem_flatMap.mpr
      refine ⟨e, he, ?_⟩
      cases ht : target (pairedTarget I e) with
      | true =>
          simpa [ht] using hbranch
      | false =>
          simp only [ht] at hbranch ⊢
          obtain ⟨v, hv, hcons⟩ := List.mem_map.mp hbranch
          apply List.mem_map.mpr
          exact ⟨v, ih (pairedTarget I e) v hv, hcons⟩

/-- A path that truly first hits the target by the requested horizon is
present in the bounded exhaustive search. No infinite-recurrence hypothesis is
needed; the extension from the exact hitting depth is purely finite. -/
theorem PairedFirstHit.enumerated_le (I : Input A)
    (target : A × A → Bool) {s t : A × A}
    {u : List (PairedStep I)} (h : PairedFirstHit I target s u t)
    (n : ℕ) (hn : u.length ≤ n) :
    u ∈ pairedFirstEntryWords I target n s := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  subst n
  induction k with
  | zero => simpa using h.enumerated I target
  | succ k ih =>
      have hmono :=
        pairedFirstEntryWords_mono I target (u.length + k) s u
          (ih (Nat.le_add_right _ _))
      exact hmono

/-- Soundness and completeness at a bounded horizon, retaining the actual
source-generated path and its inductive first-entry explanation. -/
theorem pairedFirstEntry_bounded_iff (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A)
    (u : List (PairedStep I)) :
    u ∈ pairedFirstEntryWords I target n s ↔
      ∃ t, PairedFirstHit I target s u t ∧ u.length ≤ n := by
  constructor
  · intro hu
    obtain ⟨t, ht⟩ := pairedFirstEntryWords_sound I target n s u hu
    exact ⟨t, ht, pairedFirstEntryWords_length_le I target n s u hu⟩
  · rintro ⟨t, ht, hlen⟩
    exact ht.enumerated_le I target n hlen


/-! ## The complementary avoidance language

First entry alone cannot account for all finite histories: a path can fail to
hit its target within the observation horizon. The source-generated avoidance
language records exactly those paths. Its inductive explanation keeps every
actual paired occurrence and does not infer recurrence from bounded search.
-/

inductive PairedAvoid (I : Input A) (target : A × A → Bool) :
    (A × A) → List (PairedStep I) → (A × A) → Prop
  | nil (s : A × A) : PairedAvoid I target s [] s
  | cons (e : PairedStep I) {u : List (PairedStep I)} {t : A × A}
      (hne : target (pairedTarget I e) = false)
      (hu : PairedAvoid I target (pairedTarget I e) u t) :
      PairedAvoid I target (pairedSource I e) (e :: u) t

/-- These are all words of exactly the specified length that avoid the target
at every positive time. In particular, the empty word is retained at depth zero.
-/
def pairedAvoidWords (I : Input A) (target : A × A → Bool) :
    ℕ → A × A → List (List (PairedStep I))
  | 0, _ => [[]]
  | n + 1, s => (pairedOutgoing I s.1 s.2).flatMap fun e =>
      if target (pairedTarget I e) then []
      else (pairedAvoidWords I target n (pairedTarget I e)).map (e :: ·)

theorem PairedAvoid.legal (I : Input A) (target : A × A → Bool)
    {s t : A × A} {u : List (PairedStep I)}
    (h : PairedAvoid I target s u t) : PairedLegal I s u t := by
  induction h with
  | nil s => exact PairedLegal.nil s
  | cons e hne hu ih => exact PairedLegal.cons e ih

theorem pairedAvoidWords_sound (I : Input A) (target : A × A → Bool)
    (n : ℕ) (s : A × A) (u : List (PairedStep I))
    (hu : u ∈ pairedAvoidWords I target n s) :
    ∃ t, PairedAvoid I target s u t ∧ u.length = n := by
  induction n generalizing s u with
  | zero =>
      have heq : u = [] := by simpa [pairedAvoidWords] using hu
      subst u
      exact ⟨s, PairedAvoid.nil s, rfl⟩
  | succ n ih =>
      rw [pairedAvoidWords] at hu
      obtain ⟨e, he, hbranch⟩ := List.mem_flatMap.mp hu
      have hsource : pairedSource I e = s := by
        unfold pairedOutgoing at he
        obtain ⟨e₁, he₁, he₂⟩ := List.mem_flatMap.mp he
        obtain ⟨e₂, he₂, hp⟩ := List.mem_map.mp he₂
        have h₁ : e₁.source = s.1 := by
          unfold outgoing at he₁
          simp only [List.mem_ofFn] at he₁
          rcases he₁ with ⟨i, rfl⟩
          rfl
        have h₂ : e₂.source = s.2 := by
          unfold outgoing at he₂
          simp only [List.mem_ofFn] at he₂
          rcases he₂ with ⟨i, rfl⟩
          rfl
        have heq : (e₁, e₂) = e := hp
        subst e
        exact Prod.ext h₁ h₂
      cases ht : target (pairedTarget I e) with
      | true => simp [ht] at hbranch
      | false =>
          simp only [ht] at hbranch
          obtain ⟨v, hv, huv⟩ := List.mem_map.mp hbranch
          have hword : u = e :: v := huv.symm
          subst u
          obtain ⟨t, havoid, hlen⟩ := ih (pairedTarget I e) v hv
          refine ⟨t, ?_, ?_⟩
          · rw [← hsource]
            exact PairedAvoid.cons e ht havoid
          · simp [hlen]

/-- Every inductively explained avoidance path is generated at its exact
length. The proof follows its occurrence edges rather than a Boolean oracle. -/
theorem PairedAvoid.enumerated (I : Input A) (target : A × A → Bool)
    {s t : A × A} {u : List (PairedStep I)}
    (h : PairedAvoid I target s u t) :
    u ∈ pairedAvoidWords I target u.length s := by
  induction h with
  | nil s => simp [pairedAvoidWords]
  | cons e hne hu ih =>
      change (e :: _) ∈ pairedAvoidWords I target (_ + 1) (pairedSource I e)
      unfold pairedAvoidWords
      apply List.mem_flatMap.mpr
      refine ⟨e, pairedOutgoing_contains I e, ?_⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_map]
      exact ⟨_, ih, rfl⟩

/-- Finite avoidance is both sound and complete; in contrast with a measured
recurrence assertion, this equivalence holds without a primitivity hypothesis.
-/
theorem pairedAvoidWords_iff (I : Input A) (target : A × A → Bool)
    (n : ℕ) (s : A × A) (u : List (PairedStep I)) :
    u ∈ pairedAvoidWords I target n s ↔
      ∃ t, PairedAvoid I target s u t ∧ u.length = n := by
  constructor
  · exact pairedAvoidWords_sound I target n s u
  · rintro ⟨t, h, hlen⟩
    rw [← hlen]
    exact h.enumerated I target

/-- The finite observation retains full Q-native contact coordinates also on
surviving paths, rather than discarding them in a count or residue class. -/
def pairedAvoidSnapshots (I : Input A) (target : A × A → Bool)
    (n : ℕ) (s : A × A) : List (ContactSnapshot I) :=
  (pairedAvoidWords I target n s).map
    (contactRun I (initialContact I s))

theorem pairedAvoid_snapshot (I : Input A) (target : A × A → Bool)
    {s t : A × A} {u : List (PairedStep I)}
    (h : PairedAvoid I target s u t) :
    (contactRun I (initialContact I s) u).endpoint = t ∧
    (contactRun I (initialContact I s) u).depth = u.length ∧
    (contactRun I (initialContact I s) u).difference =
      displacement I (u.map Prod.fst) (u.map Prod.snd) := by
  refine ⟨contactRun_endpoint I _ (h.legal I target) rfl, ?_,
    contactRun_initial I s u⟩
  simpa [initialContact] using contactRun_depth I (initialContact I s) u


/-! ## First-entry decomposition of every legal finite history

This is the exact finite combinatorial splitting behind a first-return/Markov
argument: a history either avoids the target at every positive time, or has a
first hit followed by an unconstrained legal suffix. No probability, recurrence,
or spectral assertion is used to obtain the decomposition.
-/

theorem PairedLegal.avoid_or_firstHit (I : Input A)
    (target : A × A → Bool) {s t : A × A}
    {u : List (PairedStep I)} (h : PairedLegal I s u t) :
    (PairedAvoid I target s u t) ∨
      (∃ v w : List (PairedStep I), ∃ r : A × A,
        u = v ++ w ∧ PairedFirstHit I target s v r ∧
          PairedLegal I r w t) := by
  induction h with
  | nil s =>
      exact Or.inl (PairedAvoid.nil s)
  | cons e h ih =>
      cases ht : target (pairedTarget I e) with
      | true =>
          right
          refine ⟨[e], _, pairedTarget I e, rfl, ?_, h⟩
          exact PairedFirstHit.hit e ht
      | false =>
          rcases ih with ha | ⟨v, w, r, heq, hf, hw⟩
          · exact Or.inl (PairedAvoid.cons e ht ha)
          · right
            refine ⟨e :: v, w, r, ?_, ?_, hw⟩
            · simp [heq]
            · exact PairedFirstHit.step e ht hf


/-- The paired cocycle also splits at an arbitrary first-entry cut. This is
transported from the proved two-word identity; it does not assume a new
independently specified displacement. -/
theorem pairedValue_append (I : Input A)
    (u v : List (PairedStep I)) :
    pairedValue I (u ++ v) =
      pairedValue I u + iterate I u.length (pairedValue I v) := by
  rw [pairedValue_eq_displacement, List.map_append, List.map_append]
  have hlength : (u.map Prod.fst).length = (u.map Prod.snd).length := by
    simp
  rw [displacement_append I _ _ _ _ hlength]
  rw [← pairedValue_eq_displacement, ← pairedValue_eq_displacement]
  simp

/-- At the first-hit cut, the exact contact consists of the hit-prefix
contribution plus the shifted suffix contribution. A Markov first-return
operator may count the first term, but cannot identify it with the full
contact unless the suffix is separately controlled. -/
theorem pairedFirstHit_cut (I : Input A) (target : A × A → Bool)
    {s r t : A × A} {v w : List (PairedStep I)}
    (_hv : PairedFirstHit I target s v r)
    (_hw : PairedLegal I r w t) :
    pairedValue I (v ++ w) =
      pairedValue I v + iterate I v.length (pairedValue I w) := by
  exact pairedValue_append I v w


/-! ## Exact finite renewal, retaining the full arithmetic suffix

The complete length-`n` language is enumerated from the same occurrence edges as
first entry and survival. It is not a separate abstract Markov chain. The
renewal split is a statement about every source-generated word; no measure or
asymptotic assertion is used. -/

theorem pairedOutgoing_source (I : Input A) (s : A × A)
    (e : PairedStep I) (he : e ∈ pairedOutgoing I s.1 s.2) :
    pairedSource I e = s := by
  unfold pairedOutgoing at he
  obtain ⟨e₁, he₁, he₂⟩ := List.mem_flatMap.mp he
  obtain ⟨e₂, he₂, hp⟩ := List.mem_map.mp he₂
  have h₁ : e₁.source = s.1 := by
    unfold outgoing at he₁
    simp only [List.mem_ofFn] at he₁
    rcases he₁ with ⟨i, rfl⟩
    rfl
  have h₂ : e₂.source = s.2 := by
    unfold outgoing at he₂
    simp only [List.mem_ofFn] at he₂
    rcases he₂ with ⟨i, rfl⟩
    rfl
  have hp' : (e₁, e₂) = e := hp
  subst e
  exact Prod.ext h₁ h₂

/-- The full finite paired language, at exactly the specified depth. -/
def pairedAllWords (I : Input A) :
    ℕ → A × A → List (List (PairedStep I))
  | 0, _ => [[]]
  | n + 1, s => (pairedOutgoing I s.1 s.2).flatMap fun e =>
      (pairedAllWords I n (pairedTarget I e)).map (e :: ·)

/-- Each enumerated word is a legal pair of real substitution histories. -/
theorem pairedAllWords_sound (I : Input A) (n : ℕ) (s : A × A)
    (u : List (PairedStep I)) (hu : u ∈ pairedAllWords I n s) :
    ∃ t, PairedLegal I s u t ∧ u.length = n := by
  induction n generalizing s u with
  | zero =>
      have heq : u = [] := by simpa [pairedAllWords] using hu
      subst u
      exact ⟨s, PairedLegal.nil s, rfl⟩
  | succ n ih =>
      rw [pairedAllWords] at hu
      obtain ⟨e, he, hbranch⟩ := List.mem_flatMap.mp hu
      obtain ⟨v, hv, huv⟩ := List.mem_map.mp hbranch
      have hsource := pairedOutgoing_source I s e he
      have hword : u = e :: v := huv.symm
      subst u
      obtain ⟨t, hlegal, hlength⟩ := ih (pairedTarget I e) v hv
      refine ⟨t, ?_, ?_⟩
      · rw [← hsource]
        exact PairedLegal.cons e hlegal
      · simp [hlength]

/-- Every genuine legal history occurs in the complete source enumeration at
its exact length. This is the converse needed for an exhaustive renewal law. -/
theorem PairedLegal.enumerated (I : Input A) {s t : A × A}
    {u : List (PairedStep I)} (h : PairedLegal I s u t) :
    u ∈ pairedAllWords I u.length s := by
  induction h with
  | nil s => simp [pairedAllWords]
  | cons e h ih =>
      change (e :: _) ∈ pairedAllWords I (_ + 1) (pairedSource I e)
      unfold pairedAllWords
      apply List.mem_flatMap.mpr
      refine ⟨e, pairedOutgoing_contains I e, ?_⟩
      exact List.mem_map.mpr ⟨_, ih, rfl⟩

/-- The complete enumeration is equivalent to legal source-generated paths,
not only sound in the forward direction. -/
theorem pairedAllWords_iff (I : Input A) (n : ℕ) (s : A × A)
    (u : List (PairedStep I)) :
    u ∈ pairedAllWords I n s ↔
      ∃ t, PairedLegal I s u t ∧ u.length = n := by
  constructor
  · exact pairedAllWords_sound I n s u
  · rintro ⟨t, h, hlen⟩
    rw [← hlen]
    exact h.enumerated I

/-- Finite renewal is an exhaustive dichotomy on the actual input-derived
language. In the hit branch, the entire legal suffix is preserved. -/
theorem pairedAllWords_renewal (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A)
    (u : List (PairedStep I))
    (hu : u ∈ pairedAllWords I n s) :
    (∃ t, PairedAvoid I target s u t) ∨
      (∃ v w : List (PairedStep I), ∃ r t : A × A,
        u = v ++ w ∧ PairedFirstHit I target s v r ∧
        PairedLegal I r w t ∧
        pairedValue I u =
          pairedValue I v + iterate I v.length (pairedValue I w)) := by
  obtain ⟨t, hlegal, _⟩ := pairedAllWords_sound I n s u hu
  rcases hlegal.avoid_or_firstHit I target with ha | ⟨v, w, r, heq, hf, hw⟩
  · exact Or.inl ⟨t, ha⟩
  · right
    refine ⟨v, w, r, t, heq, hf, hw, ?_⟩
    rw [heq]
    exact pairedValue_append I v w

/-- Conversely, each avoiding word at the exact horizon belongs to the full
language. No witness can be inserted into the renewal split by fiat. -/
theorem pairedAvoid_in_all (I : Input A)
    (target : A × A → Bool) {s t : A × A}
    {u : List (PairedStep I)} (h : PairedAvoid I target s u t) :
    u ∈ pairedAllWords I u.length s :=
  (h.legal I target).enumerated I

/-- Concatenating legal paired histories uses their actual intermediate
endpoint, so a first-hit cut has no invented restart state. -/
theorem PairedLegal.append (I : Input A) {s r t : A × A}
    {v w : List (PairedStep I)}
    (hv : PairedLegal I s v r) (hw : PairedLegal I r w t) :
    PairedLegal I s (v ++ w) t := by
  induction hv with
  | nil s => simpa using hw
  | cons e h ih => simpa using PairedLegal.cons e (ih hw)

/-- A first hit followed by an actual legal suffix also belongs to the full
language, and its Q-native contact is the explicitly shifted sum. -/
theorem pairedFirstHit_suffix_in_all (I : Input A)
    (target : A × A → Bool) {s r t : A × A}
    {v w : List (PairedStep I)}
    (hv : PairedFirstHit I target s v r)
    (hw : PairedLegal I r w t) :
    (v ++ w) ∈ pairedAllWords I (v ++ w).length s ∧
    pairedValue I (v ++ w) =
      pairedValue I v + iterate I v.length (pairedValue I w) := by
  exact ⟨((hv.legal I target).append I hw).enumerated I,
    pairedValue_append I v w⟩


/-! ## The arithmetic obstruction retained by renewal

An endpoint first return does not imply arithmetic return. When the hit-prefix
contact lies in the input-derived return subgroup, the complete contact lies
there precisely when the shifted suffix does. No cancellation of the incidence
power is invoked: the action need not be invertible over the integral return
subgroup, especially in the non-unit strata. -/

/-- The full paired contact is the actual two-edge displacement, so a return
path proven in the original edge alphabet transports without a fresh codec. -/
theorem PairedReturnPath.pairedValue_mem (I : Input A)
    {u : List (PairedStep I)}
    (h : PairedReturnPath I (u.map Prod.fst) (u.map Prod.snd)) :
    pairedValue I u ∈ returnCarrier I := by
  rw [pairedValue_eq_displacement]
  exact h.displacement_mem I

/-- A complete contact differs from its first-entry prefix by exactly its
shifted suffix. The forward implication subtracts the known return prefix;
the reverse implication adds it. -/
theorem pairedReturn_cut_iff (I : Input A)
    (v w : List (PairedStep I))
    (hv : pairedValue I v ∈ returnCarrier I) :
    pairedValue I (v ++ w) ∈ returnCarrier I ↔
      iterate I v.length (pairedValue I w) ∈ returnCarrier I := by
  rw [pairedValue_append]
  constructor
  · intro htotal
    have htail := (returnCarrier I).sub_mem htotal hv
    simpa [add_sub_cancel_left] using htail
  · intro htail
    exact (returnCarrier I).add_mem hv htail

/-- The first-entry statement uses the actual inductive first-hit witness. It
concludes only membership of the shifted tail, never coincidence or unshifted
return membership. -/
theorem PairedFirstHit.return_cut_iff (I : Input A)
    (target : A × A → Bool) {s r t : A × A}
    {v w : List (PairedStep I)}
    (_hv : PairedFirstHit I target s v r)
    (_hw : PairedLegal I r w t)
    (hreturn : pairedValue I v ∈ returnCarrier I) :
    pairedValue I (v ++ w) ∈ returnCarrier I ↔
      iterate I v.length (pairedValue I w) ∈ returnCarrier I := by
  exact pairedReturn_cut_iff I v w hreturn


/-! ## Source-derived finite transfer operator

No stationary measure is chosen here. The operator is the counting action of
actual paired occurrence edges. A target test deletes an edge only after its
true successor has been computed. Thus avoidance and first entry are two
channels of the same substitution-derived graph, not independently specified
Markov chains. -/

/-- One-step first-hit flux at a source state, counted with occurrence
multiplicity rather than with deduplicated endpoint labels. -/
def pairedHitFlux (I : Input A) (target : A × A → Bool)
    (s : A × A) : ℕ :=
  ((pairedOutgoing I s.1 s.2).filter fun e => target (pairedTarget I e)).length

/-- The substochastic, integer-valued avoidance transfer operator. Its
coefficient of a successor counts actual ordered occurrence pairs. -/
def pairedAvoidTransfer (I : Input A) (target : A × A → Bool)
    (f : A × A → ℕ) (s : A × A) : ℕ :=
  ((pairedOutgoing I s.1 s.2).map fun e =>
    if target (pairedTarget I e) then 0 else f (pairedTarget I e)).sum

/-- This is the exact number of source-generated avoiding words, including
multiplicity when distinct occurrences happen to have the same endpoint. -/
def pairedAvoidCount (I : Input A) (target : A × A → Bool)
    (n : ℕ) (s : A × A) : ℕ :=
  (pairedAvoidWords I target n s).length

@[simp] theorem pairedAvoidCount_zero (I : Input A)
    (target : A × A → Bool) (s : A × A) :
    pairedAvoidCount I target 0 s = 1 := by
  rfl

/-- The finite survival recursion is obtained by expanding the actual list of
occurrences. It is not a probabilistic recurrence imported from a Markov
interface. -/
theorem pairedAvoidCount_succ (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A) :
    pairedAvoidCount I target (n + 1) s =
      pairedAvoidTransfer I target (pairedAvoidCount I target n) s := by
  unfold pairedAvoidCount pairedAvoidTransfer
  rw [pairedAvoidWords, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  cases ht : target (pairedTarget I e) with
  | true => simp [ht]
  | false => simp [ht]

/-- Exact finite iteration of the source-generated avoidance operator. -/
def pairedAvoidTransferOrbit (I : Input A) (target : A × A → Bool) :
    ℕ → (A × A → ℕ)
  | 0 => fun _ => 1
  | n + 1 => pairedAvoidTransfer I target (pairedAvoidTransferOrbit I target n)

/-- The recursively counted process agrees at every input state with the
exhaustive path enumerator, not merely at the tested parameter values. -/
theorem pairedAvoidCount_orbit (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A) :
    pairedAvoidCount I target n s = pairedAvoidTransferOrbit I target n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [pairedAvoidCount_succ]
      change pairedAvoidTransfer I target (pairedAvoidCount I target n) s =
        pairedAvoidTransfer I target (pairedAvoidTransferOrbit I target n) s
      unfold pairedAvoidTransfer
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      cases ht : target (pairedTarget I e) with
      | true => simp [ht]
      | false => simp [ht, ih]

/-- Counting all paths uses the same source-derived transition operator
without killing any successor. -/
def pairedAllCount (I : Input A) (n : ℕ) (s : A × A) : ℕ :=
  (pairedAllWords I n s).length

@[simp] theorem pairedAllCount_zero (I : Input A) (s : A × A) :
    pairedAllCount I 0 s = 1 := rfl

theorem pairedAllCount_succ (I : Input A) (n : ℕ) (s : A × A) :
    pairedAllCount I (n + 1) s =
      ((pairedOutgoing I s.1 s.2).map fun e =>
        pairedAllCount I n (pairedTarget I e)).sum := by
  unfold pairedAllCount
  rw [pairedAllWords, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  simp

/-! The first-hit mass is a source-generated exit flux plus the same
survival operator applied to shorter first-hit histories. This is a finite
renewal identity, not an asymptotic or a probabilistic assertion. -/

def pairedExitFlux (I : Input A) (target : A × A → Bool)
    (s : A × A) : ℕ :=
  ((pairedOutgoing I s.1 s.2).map fun e =>
    if target (pairedTarget I e) then 1 else 0).sum

/-- Pointwise splitting of a first-step branch into an immediate hit and a
surviving branch. The proof is by induction over actual occurrence pairs. -/
theorem pairedBranch_split (I : Input A) (target : A × A → Bool)
    (f : A × A → ℕ) (es : List (PairedStep I)) :
    (es.map fun e => if target (pairedTarget I e) then 1
       else f (pairedTarget I e)).sum =
      (es.map fun e => if target (pairedTarget I e) then 1 else 0).sum +
      (es.map fun e => if target (pairedTarget I e) then 0
        else f (pairedTarget I e)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      cases ht : target (pairedTarget I e) with
      | true => simp [ht, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      | false => simp [ht, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Exact bounded first-entry renewal in the derived paired edge graph. The
first summand is immediate target entry; the second preserves all paths whose
first step avoids the target. -/
theorem pairedFirstEntryCount_renewal (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A) :
    pairedFirstEntryCount I target (n + 1) s =
      pairedExitFlux I target s +
        pairedAvoidTransfer I target (pairedFirstEntryCount I target n) s := by
  rw [pairedFirstEntryCount_succ]
  exact pairedBranch_split I target (pairedFirstEntryCount I target n)
    (pairedOutgoing I s.1 s.2)

/-- At horizon zero there is no positive-time first entry. -/
@[simp] theorem pairedFirstEntryCount_zero (I : Input A)
    (target : A × A → Bool) (s : A × A) :
    pairedFirstEntryCount I target 0 s = 0 := rfl

/-- Efficient first-entry count using the same finite transition operator;
this does not enumerate exponentially many complete words. -/
def pairedFirstCountOrbit (I : Input A) (target : A × A → Bool) :
    ℕ → (A × A → ℕ)
  | 0 => fun _ => 0
  | n + 1 => fun s => pairedExitFlux I target s +
      pairedAvoidTransfer I target (pairedFirstCountOrbit I target n) s

theorem pairedFirstEntryCount_orbit (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A) :
    pairedFirstEntryCount I target n s = pairedFirstCountOrbit I target n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [pairedFirstEntryCount_renewal]
      change pairedExitFlux I target s +
          pairedAvoidTransfer I target (pairedFirstEntryCount I target n) s =
        pairedExitFlux I target s +
          pairedAvoidTransfer I target (pairedFirstCountOrbit I target n) s
      congr 1
      unfold pairedAvoidTransfer
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      cases ht : target (pairedTarget I e) with
      | true => simp [ht]
      | false => simp [ht, ih]

/-- A positive survival count gives a real legal, target-avoiding history;
its converse follows from completeness of the executable enumeration. -/
theorem pairedAvoidCount_pos_iff (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A) :
    0 < pairedAvoidCount I target n s ↔
      ∃ u t, PairedAvoid I target s u t ∧ u.length = n := by
  unfold pairedAvoidCount
  rw [List.length_pos_iff]
  constructor
  · intro hne
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨t, h, hn⟩ := pairedAvoidWords_sound I target n s u hu
    exact ⟨u, t, h, hn⟩
  · rintro ⟨u, t, h, hn⟩
    exact List.ne_nil_of_mem
      ((pairedAvoidWords_iff I target n s u).2 ⟨t, h, hn⟩)

/-- The observable state at the end of an avoiding history is still the
actual endpoint of the original paired substitution process. -/
def pairedAvoidEndpointCount (I : Input A) (target : A × A → Bool)
    (n : ℕ) (s t : A × A) : ℕ :=
  ((pairedAvoidWords I target n s).filter fun u =>
    (contactRun I (initialContact I s) u).endpoint == t).length



/-! ## The avoidance operator and finite-state recurrences

The first-entry observations are evaluations of a finite linear operator,
not evidence for an independently postulated Markov chain.  These proofs use
only occurrence multiplicities and the source-derived paired transition graph.
The coefficients remain natural counts, so no stationary measure or spectral
assumption is introduced. -/

private theorem list_sum_pointwise_add {B : Type*} (es : List B)
    (f g : B → ℕ) :
    (es.map fun e => f e + g e).sum =
      (es.map f).sum + (es.map g).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The avoidance transfer preserves addition because each actual occurrence
is counted once on each side. -/
theorem pairedAvoidTransfer_add (I : Input A)
    (target : A × A → Bool) (f g : A × A → ℕ) (s : A × A) :
    pairedAvoidTransfer I target (fun t => f t + g t) s =
      pairedAvoidTransfer I target f s +
        pairedAvoidTransfer I target g s := by
  unfold pairedAvoidTransfer
  let es := pairedOutgoing I s.1 s.2
  have hstep (e : PairedStep I) :
      (if target (pairedTarget I e) then 0
        else f (pairedTarget I e) + g (pairedTarget I e)) =
      (if target (pairedTarget I e) then 0 else f (pairedTarget I e)) +
        (if target (pairedTarget I e) then 0 else g (pairedTarget I e)) := by
    cases ht : target (pairedTarget I e) with
    | true => rfl
    | false => rfl
  change (es.map fun e => if target (pairedTarget I e) then 0
      else f (pairedTarget I e) + g (pairedTarget I e)).sum = _
  calc
    _ = (es.map fun e =>
        (if target (pairedTarget I e) then 0 else f (pairedTarget I e)) +
        (if target (pairedTarget I e) then 0 else g (pairedTarget I e))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro e he
          exact hstep e
    _ = _ := list_sum_pointwise_add es _ _

/-- Iterate the actual avoidance operator from arbitrary initial endpoint
weights.  The previously proved survival counts are the special case of
initial weight one. -/
def pairedTransferFrom (I : Input A) (target : A × A → Bool)
    (f : A × A → ℕ) : ℕ → A × A → ℕ
  | 0 => f
  | n + 1 => pairedAvoidTransfer I target (pairedTransferFrom I target f n)

@[simp] theorem pairedTransferFrom_zero (I : Input A)
    (target : A × A → Bool) (f : A × A → ℕ) (s : A × A) :
    pairedTransferFrom I target f 0 s = f s := rfl

@[simp] theorem pairedTransferFrom_succ (I : Input A)
    (target : A × A → Bool) (f : A × A → ℕ) (n : ℕ) (s : A × A) :
    pairedTransferFrom I target f (n + 1) s =
      pairedAvoidTransfer I target (pairedTransferFrom I target f n) s := rfl

theorem pairedTransferFrom_add (I : Input A)
    (target : A × A → Bool) (f g : A × A → ℕ) (n : ℕ) (s : A × A) :
    pairedTransferFrom I target (fun t => f t + g t) n s =
      pairedTransferFrom I target f n s +
        pairedTransferFrom I target g n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      simp only [pairedTransferFrom_succ]
      have hfn : pairedTransferFrom I target (fun t => f t + g t) n =
          (fun t => pairedTransferFrom I target f n t +
            pairedTransferFrom I target g n t) := by
        funext t
        exact ih t
      rw [hfn]
      exact pairedAvoidTransfer_add I target _ _ s

/-- Acting for m steps and then n steps is the same finite occurrence
transfer as acting for m+n steps. -/
theorem pairedTransferFrom_comp (I : Input A)
    (target : A × A → Bool) (f : A × A → ℕ) (m n : ℕ) (s : A × A) :
    pairedTransferFrom I target (pairedTransferFrom I target f m) n s =
      pairedTransferFrom I target f (n + m) s := by
  induction n generalizing s with
  | zero => simp [pairedTransferFrom]
  | succ n ih =>
      simp only [pairedTransferFrom_succ]
      have hfn : pairedTransferFrom I target (pairedTransferFrom I target f m) n =
          pairedTransferFrom I target f (n + m) := by
        funext t
        exact ih t
      rw [hfn]
      rw [Nat.succ_add]
      rfl

/-- A finite state relation among the first four transferred weight vectors
propagates to every subsequent depth.  The premise is a concrete finite
operator identity, *not* a guessed scalar recurrence from one start state.
The equality is pointwise at all states, retaining occurrence multiplicity. -/
theorem pairedTransferFrom_tribonacci_of_seed (I : Input A)
    (target : A × A → Bool) (f : A × A → ℕ)
    (hseed : ∀ s : A × A,
      pairedTransferFrom I target f 3 s =
        pairedTransferFrom I target f 2 s +
          pairedTransferFrom I target f 1 s + f s)
    (n : ℕ) (s : A × A) :
    pairedTransferFrom I target f (n + 3) s =
      pairedTransferFrom I target f (n + 2) s +
        pairedTransferFrom I target f (n + 1) s +
          pairedTransferFrom I target f n s := by
  induction n generalizing s with
  | zero => simpa using hseed s
  | succ n ih =>
      have hv : pairedTransferFrom I target f (n + 3) =
          (fun t => pairedTransferFrom I target f (n + 2) t +
            pairedTransferFrom I target f (n + 1) t +
              pairedTransferFrom I target f n t) := by
        funext t
        exact ih t
      have h := congrArg (fun g : A × A → ℕ =>
          pairedAvoidTransfer I target g s) hv
      rw [pairedAvoidTransfer_add, pairedAvoidTransfer_add] at h
      simpa only [Nat.succ_eq_add_one, ← Nat.add_assoc,
        pairedTransferFrom_succ] using h

/-- The same recurrence may begin only after one transfer. This distinction
matters when the initial source state belongs to a target component: avoidance
kills target successors, but the initial unit weight has not yet been killed.
The premise is again a pointwise finite-state identity, not a scalar sample. -/
theorem pairedTransferFrom_tribonacci_after_one (I : Input A)
    (target : A × A → Bool) (f : A × A → ℕ)
    (hseed : ∀ s : A × A,
      pairedTransferFrom I target f 4 s =
        pairedTransferFrom I target f 3 s +
          pairedTransferFrom I target f 2 s +
            pairedTransferFrom I target f 1 s)
    (n : ℕ) (s : A × A) :
    pairedTransferFrom I target f (n + 4) s =
      pairedTransferFrom I target f (n + 3) s +
        pairedTransferFrom I target f (n + 2) s +
          pairedTransferFrom I target f (n + 1) s := by
  induction n generalizing s with
  | zero => simpa using hseed s
  | succ n ih =>
      have hv : pairedTransferFrom I target f (n + 4) =
          (fun t => pairedTransferFrom I target f (n + 3) t +
            pairedTransferFrom I target f (n + 2) t +
              pairedTransferFrom I target f (n + 1) t) := by
        funext t
        exact ih t
      have h := congrArg (fun g : A × A → ℕ =>
          pairedAvoidTransfer I target g s) hv
      rw [pairedAvoidTransfer_add, pairedAvoidTransfer_add] at h
      simpa only [Nat.succ_eq_add_one, pairedTransferFrom_succ,
        Nat.add_assoc] using h

/-- Exact agreement of transfer from constant unit weights with the existing
source-generated exhaustive survival count. -/
theorem pairedTransferFrom_one (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A) :
    pairedTransferFrom I target (fun _ => 1) n s =
      pairedAvoidCount I target n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      simp only [pairedTransferFrom_succ, pairedAvoidCount_succ]
      unfold pairedAvoidTransfer
      apply congrArg List.sum
      apply List.map_congr_left
      intro e he
      cases ht : target (pairedTarget I e) with
      | true => simp [ht]
      | false => simp [ht, ih]

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## First-entry flux as the exact increment of the renewal orbit

This is the finite counting identity needed before any probabilistic or
asymptotic interpretation.  The increment is the actual source-generated exit
flux transported through surviving paths; no suffix mass is discarded. -/

/-- The new first entries at depth `n + 1` are exactly the exit flux carried
through `n` earlier avoidance transitions. -/
theorem pairedFirstCountOrbit_increment (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A) :
    pairedFirstCountOrbit I target (n + 1) s =
      pairedFirstCountOrbit I target n s +
        pairedTransferFrom I target (pairedExitFlux I target) n s := by
  induction n generalizing s with
  | zero =>
      simp [pairedFirstCountOrbit, pairedTransferFrom, pairedAvoidTransfer]
  | succ n ih =>
      have hpoint : pairedFirstCountOrbit I target (n + 1) =
          (fun t => pairedFirstCountOrbit I target n t +
            pairedTransferFrom I target (pairedExitFlux I target) n t) := by
        funext t
        exact ih t
      calc
        pairedFirstCountOrbit I target (n + 2) s =
            pairedExitFlux I target s +
              pairedAvoidTransfer I target
                (pairedFirstCountOrbit I target (n + 1)) s := rfl
        _ = pairedExitFlux I target s +
              pairedAvoidTransfer I target
                (fun t => pairedFirstCountOrbit I target n t +
                  pairedTransferFrom I target (pairedExitFlux I target) n t) s := by
              rw [hpoint]
        _ = (pairedExitFlux I target s +
              pairedAvoidTransfer I target
                (pairedFirstCountOrbit I target n) s) +
              pairedAvoidTransfer I target
                (pairedTransferFrom I target (pairedExitFlux I target) n) s := by
              rw [pairedAvoidTransfer_add, Nat.add_assoc]
        _ = pairedFirstCountOrbit I target (n + 1) s +
              pairedTransferFrom I target (pairedExitFlux I target) (n + 1) s := rfl

/-- The same exact increment identity for the exhaustive first-hit language,
not only for the faster finite-state recurrence. -/
theorem pairedFirstEntryCount_increment (I : Input A)
    (target : A × A → Bool) (n : ℕ) (s : A × A) :
    pairedFirstEntryCount I target (n + 1) s =
      pairedFirstEntryCount I target n s +
        pairedTransferFrom I target (pairedExitFlux I target) n s := by
  rw [pairedFirstEntryCount_orbit I target (n + 1) s,
    pairedFirstEntryCount_orbit I target n s]
  exact pairedFirstCountOrbit_increment I target n s

/-- A relation observed for the *unit-weight survival vector* after the first
transition propagates to every later depth.  This does not assert the same
polynomial identity for arbitrary endpoint weights. -/
theorem pairedAvoidCount_tribonacci_after_one (I : Input A)
    (target : A × A → Bool)
    (hseed : ∀ s : A × A,
      pairedAvoidCount I target 4 s =
        pairedAvoidCount I target 3 s +
          pairedAvoidCount I target 2 s +
            pairedAvoidCount I target 1 s)
    (n : ℕ) (s : A × A) :
    pairedAvoidCount I target (n + 4) s =
      pairedAvoidCount I target (n + 3) s +
        pairedAvoidCount I target (n + 2) s +
          pairedAvoidCount I target (n + 1) s := by
  have hvector : ∀ t : A × A,
      pairedTransferFrom I target (fun _ => 1) 4 t =
        pairedTransferFrom I target (fun _ => 1) 3 t +
          pairedTransferFrom I target (fun _ => 1) 2 t +
            pairedTransferFrom I target (fun _ => 1) 1 t := by
    intro t
    simpa only [pairedTransferFrom_one] using hseed t
  have h := pairedTransferFrom_tribonacci_after_one I target
    (fun _ => 1) hvector n s
  simpa only [pairedTransferFrom_one] using h

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Source-derived avoidance adjacency

The operator's coefficients are actual paired-occurrence multiplicities.  The
finite endpoint graph below is extracted from precisely the same edges.  It is
not an independently supplied Markov chain, and it does not identify endpoint
return with arithmetic or geometric coincidence. -/

/-- All non-target successors, retaining occurrence multiplicity. -/
def pairedAvoidSuccessors (I : Input A) (target : A × A → Bool)
    (s : A × A) : List (A × A) :=
  ((pairedOutgoing I s.1 s.2).filter fun e =>
    !target (pairedTarget I e)).map (pairedTarget I)

/-- The exact source-generated coefficient of a successor in the avoidance
transfer.  Distinct occurrence pairs at the same endpoint count separately. -/
def pairedAvoidMultiplicity (I : Input A) (target : A × A → Bool)
    (s t : A × A) : ℕ :=
  (pairedAvoidSuccessors I target s).count t

/-- The finite endpoint transition underlying the already proved counting
operator: its entries are obtained by evaluating on endpoint basis weights. -/
theorem pairedAvoidMultiplicity_eq_transfer (I : Input A)
    (target : A × A → Bool) (s t : A × A) :
    pairedAvoidMultiplicity I target s t =
      pairedAvoidTransfer I target (fun u => if u = t then 1 else 0) s := by
  unfold pairedAvoidMultiplicity pairedAvoidSuccessors pairedAvoidTransfer
  induction (pairedOutgoing I s.1 s.2) with
  | nil => rfl
  | cons e es ih =>
      cases ht : target (pairedTarget I e) with
      | true => simp [ht, ih]
      | false =>
          by_cases he : pairedTarget I e = t
          · have htt : target t = false := by
              rw [← he]
              exact ht
            simp [htt, he, ih, Nat.add_comm]
          · simp [ht, he, ih]

/-- Endpoint support reached in exactly `n` non-target transitions. This
retains duplicates, so its length is an occurrence count, not a state count. -/
def pairedAvoidEndpointWords (I : Input A) (target : A × A → Bool)
    (s : A × A) : ℕ → List (A × A)
  | 0 => [s]
  | n + 1 => (pairedAvoidSuccessors I target s).flatMap fun t =>
      pairedAvoidEndpointWords I target t n

/-- Source-generated reachability is a property of the actual endpoint paths,
not a guessed contact graph. -/
def pairedAvoidReaches (I : Input A) (target : A × A → Bool)
    (s t : A × A) (n : ℕ) : Prop :=
  t ∈ pairedAvoidEndpointWords I target s n

@[simp] theorem pairedAvoidReaches_zero (I : Input A)
    (target : A × A → Bool) (s t : A × A) :
    pairedAvoidReaches I target s t 0 ↔ t = s := by
  simp [pairedAvoidReaches, pairedAvoidEndpointWords, eq_comm]

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Closed avoidance components and persistent source histories

The component is a subset of the *derived* paired endpoint graph. No separate
Markov transition or contact-cocycle data is introduced. The two hypotheses
below are concrete properties of the computed outgoing occurrence lists;
neither follows from mutual reachability alone. -/

/-- A set closed under every actual avoidance successor. -/
def AvoidanceClosed (I : Input A) (target : A × A → Bool)
    (C : Set (A × A)) : Prop :=
  ∀ s, s ∈ C → ∀ t, t ∈ pairedAvoidSuccessors I target s → t ∈ C

/-- Every point has a genuine outgoing avoidance occurrence staying in the set.
This extra condition rules out terminal singleton components. -/
def AvoidanceHasNext (I : Input A) (target : A × A → Bool)
    (C : Set (A × A)) : Prop :=
  ∀ s, s ∈ C → ∃ t, t ∈ pairedAvoidSuccessors I target s ∧ t ∈ C

/-- An actual outgoing avoidance edge cannot end in the excluded target. -/
theorem avoidance_successor_non_target (I : Input A)
    (target : A × A → Bool) (s t : A × A)
    (ht : t ∈ pairedAvoidSuccessors I target s) : target t = false := by
  unfold pairedAvoidSuccessors at ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  have hf := (List.mem_filter.mp he).2
  cases h : target (pairedTarget I e) with
  | false => rfl
  | true => simp [h] at hf

/-- Every finite avoidance path from a closed set remains in that set. The
induction exposes the first actual successor rather than using reachability
as an opaque transfer theorem. -/
theorem avoidance_closed_paths (I : Input A)
    (target : A × A → Bool) (C : Set (A × A))
    (hclosed : AvoidanceClosed I target C) :
    ∀ n s t, s ∈ C →
      t ∈ pairedAvoidEndpointWords I target s n → t ∈ C := by
  intro n
  induction n with
  | zero =>
      intro s t hs ht
      have hts : t = s := (pairedAvoidReaches_zero I target s t).mp ht
      simpa [hts] using hs
  | succ n ih =>
      intro s t hs ht
      change t ∈ (pairedAvoidSuccessors I target s).flatMap
        (fun u => pairedAvoidEndpointWords I target u n) at ht
      obtain ⟨u, hu, hut⟩ := List.mem_flatMap.mp ht
      exact ih u t (hclosed s hs u hu) hut

/-- A closed component with an outgoing occurrence at every state supports
arbitrarily long *actual* avoidance histories. It is a combinatorial
persistence theorem, not a geometric noncoincidence claim. -/
theorem avoidance_histories_all_depths (I : Input A)
    (target : A × A → Bool) (C : Set (A × A))
    (hnext : AvoidanceHasNext I target C) :
    ∀ n s, s ∈ C → ∃ t, t ∈ C ∧
      t ∈ pairedAvoidEndpointWords I target s n := by
  intro n
  induction n with
  | zero =>
      intro s hs
      exact ⟨s, hs, by simp [pairedAvoidEndpointWords]⟩
  | succ n ih =>
      intro s hs
      obtain ⟨u, hu, huC⟩ := hnext s hs
      obtain ⟨t, htC, hut⟩ := ih u huC
      refine ⟨t, htC, ?_⟩
      change t ∈ (pairedAvoidSuccessors I target s).flatMap
        (fun v => pairedAvoidEndpointWords I target v n)
      exact List.mem_flatMap.mpr ⟨u, hu, hut⟩

/-- The same persistence has a proof-bearing path witness of exact length,
via the already established soundness of the source-generated enumerator. -/
theorem avoidance_histories_have_words (I : Input A)
    (target : A × A → Bool) (C : Set (A × A))
    (hnext : AvoidanceHasNext I target C)
    (n : ℕ) (s : A × A) (hs : s ∈ C) :
    ∃ u : List (PairedStep I), u ∈ pairedAvoidWords I target n s ∧
      u.length = n := by
  induction n generalizing s with
  | zero => exact ⟨[], by simp [pairedAvoidWords], rfl⟩
  | succ n ih =>
      obtain ⟨t, ht, htC⟩ := hnext s hs
      obtain ⟨e, he, het⟩ : ∃ e, e ∈ pairedOutgoing I s.1 s.2 ∧
          pairedTarget I e = t := by
        unfold pairedAvoidSuccessors at ht
        obtain ⟨e, he, hte⟩ := List.mem_map.mp ht
        exact ⟨e, (List.mem_filter.mp he).1, hte⟩
      obtain ⟨v, hv, hlen⟩ := ih t htC
      refine ⟨e :: v, ?_, by simp [hlen]⟩
      simp only [pairedAvoidWords]
      apply List.mem_flatMap.mpr
      refine ⟨e, he, ?_⟩
      have hnot : target (pairedTarget I e) = false := by
        rw [het]
        exact avoidance_successor_non_target I target s t ht
      have hnot' : target t = false := by
        rw [← het]
        exact hnot
      simp [hnot, hnot', het, hv]

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Source-derived affine holonomy modulo the return carrier

A paired edge has an exact rational Parikh difference, and its affine action is
obtained from the substitution. In particular, a potential cannot be tested by
the *untwisted* equation `digit = potential(target) - potential(source)` unless
the action on the potential has first been accounted for. The following
calculations retain that action throughout. No potential or recurrence witness
is installed as constructor data. -/

/-- The exact affine gauge defect of an actual paired occurrence edge.
The sign is chosen so that the defect vanishes precisely when
`g(source) = digit + act(g(target))`. -/
def pairedAffineGaugeDefect (I : Input A)
    (g : A × A → Coord A) (e : PairedStep I) : Coord A :=
  pairedDigit I e + act I (g (pairedTarget I e)) - g (pairedSource I e)

/-- The affine potential equation is equivalent to zero defect, not an
additional form of coincidence. -/
theorem pairedAffineGaugeDefect_zero_iff (I : Input A)
    (g : A × A → Coord A) (e : PairedStep I) :
    pairedAffineGaugeDefect I g e = 0 ↔
      g (pairedSource I e) =
        pairedDigit I e + act I (g (pairedTarget I e)) := by
  unfold pairedAffineGaugeDefect
  constructor
  · intro h
    have h' := congrArg (fun x : Coord A => x + g (pairedSource I e)) h
    simpa only [sub_add_cancel, zero_add] using h'.symm
  · intro h
    rw [← h]
    exact sub_self _

/-- Iterated incidence preserves the actual derived return carrier. -/
theorem iterate_return_mem_components (I : Input A) (n : ℕ) {v : Coord A}
    (hv : v ∈ returnCarrier I) : iterate I n v ∈ returnCarrier I := by
  induction n with
  | zero => exact hv
  | succ n ih => exact act_return_mem I ih

/-- The endpoint error of a path is its complete twisted holonomy, not its
bare digit sum. -/
def pairedAffinePathDefect (I : Input A)
    (g : A × A → Coord A) (s t : A × A)
    (u : List (PairedStep I)) : Coord A :=
  pairedValue I u + iterate I u.length (g t) - g s

/-- One genuine occurrence transition advances the complete affine defect.
The proof uses the actual digit and the actual incidence action. -/
theorem pairedAffinePathDefect_cons (I : Input A)
    (g : A × A → Coord A) (e : PairedStep I)
    (u : List (PairedStep I)) (t : A × A) :
    pairedAffinePathDefect I g (pairedSource I e) t (e :: u) =
      pairedAffineGaugeDefect I g e +
        act I (pairedAffinePathDefect I g (pairedTarget I e) t u) := by
  unfold pairedAffinePathDefect pairedAffineGaugeDefect
  simp only [pairedValue, List.length_cons, iterate_succ]
  rw [act_sub, act_add]
  abel

/-- The affine gauge identity telescopes along a *genuine* paired legal path.
Every edge defect is transported by the incidence action at its position.
No simplification of `iterate I n` to the identity is used. -/
theorem pairedAffinePathDefect_mem (I : Input A)
    (g : A × A → Coord A)
    (hedge : ∀ e : PairedStep I,
      pairedAffineGaugeDefect I g e ∈ returnCarrier I)
    {s t : A × A} {u : List (PairedStep I)}
    (hu : PairedLegal I s u t) :
    pairedAffinePathDefect I g s t u ∈ returnCarrier I := by
  induction hu with
  | nil s =>
      change (0 + g s - g s) ∈ returnCarrier I
      simp
  | cons e h ih =>
      rw [pairedAffinePathDefect_cons]
      exact (returnCarrier I).add_mem (hedge e) (act_return_mem I ih)

/-- A closed path has the affine period `g(s) - M^n g(s)` modulo returns.
A nonzero raw displacement can therefore be only a gauge/coordinate effect. -/
theorem pairedClosed_affine_period (I : Input A)
    (g : A × A → Coord A)
    (hedge : ∀ e : PairedStep I,
      pairedAffineGaugeDefect I g e ∈ returnCarrier I)
    (s : A × A) (u : List (PairedStep I))
    (hu : PairedLegal I s u s) :
    pairedValue I u - (g s - iterate I u.length (g s)) ∈
      returnCarrier I := by
  have h := pairedAffinePathDefect_mem I g hedge hu
  change pairedValue I u + iterate I u.length (g s) - g s ∈
    returnCarrier I at h
  convert h using 1 <;> abel

/-- The exact affine obstruction: a closed period outside its expected
potential contribution rules out *every* potential solving the edge equations
modulo the actual source-generated return carrier. -/
theorem pairedClosed_obstructs_affine_gauge (I : Input A)
    (s : A × A) (u : List (PairedStep I))
    (hu : PairedLegal I s u s) (g : A × A → Coord A)
    (hperiod : pairedValue I u -
      (g s - iterate I u.length (g s)) ∉ returnCarrier I) :
    ¬ (∀ e : PairedStep I,
      pairedAffineGaugeDefect I g e ∈ returnCarrier I) := by
  intro hedge
  exact hperiod (pairedClosed_affine_period I g hedge s u hu)

/-- Conversely, if all edge defects vanish modulo returns, the full
source-generated first-hit history obeys the same affine transport. The
first-entry condition does not change the arithmetic identity. -/
theorem pairedFirstHit_affine_transport (I : Input A)
    (g : A × A → Coord A)
    (hedge : ∀ e : PairedStep I,
      pairedAffineGaugeDefect I g e ∈ returnCarrier I)
    (target : A × A → Bool)
    {s t : A × A} {u : List (PairedStep I)}
    (hu : PairedFirstHit I target s u t) :
    pairedAffinePathDefect I g s t u ∈ returnCarrier I := by
  exact pairedAffinePathDefect_mem I g hedge (hu.legal I target)

/-- The action-free reduction is valid only when the potential itself is
fixed modulo returns by the incidence action. This is the precise hypothesis
under which the integer spanning-forest gauge applies to our twisted lift. -/
theorem pairedAffineGaugeDefect_untwist (I : Input A)
    (g : A × A → Coord A)
    (hfixed : ∀ s : A × A, act I (g s) - g s ∈ returnCarrier I)
    (e : PairedStep I) :
    pairedAffineGaugeDefect I g e ∈ returnCarrier I ↔
      pairedDigit I e + g (pairedTarget I e) - g (pairedSource I e) ∈
        returnCarrier I := by
  have hf := hfixed (pairedTarget I e)
  have heq : pairedAffineGaugeDefect I g e =
      (pairedDigit I e + g (pairedTarget I e) - g (pairedSource I e)) +
        (act I (g (pairedTarget I e)) - g (pairedTarget I e)) := by
    unfold pairedAffineGaugeDefect
    abel
  rw [heq]
  constructor
  · intro h
    have h' := (returnCarrier I).sub_mem h hf
    convert h' using 1 <;> abel
  · intro h
    exact (returnCarrier I).add_mem h hf

/-- Two actual paired histories with identical endpoints and length have the
same complete Q-native displacement modulo returns whenever an affine gauge
exists. This is stronger than comparing raw loop sums and does not invert M. -/
theorem pairedEqualDepth_gauge_congruence (I : Input A)
    (g : A × A → Coord A)
    (hedge : ∀ e : PairedStep I,
      pairedAffineGaugeDefect I g e ∈ returnCarrier I)
    {s t : A × A} {u v : List (PairedStep I)}
    (hu : PairedLegal I s u t) (hv : PairedLegal I s v t)
    (hlen : u.length = v.length) :
    pairedValue I u - pairedValue I v ∈ returnCarrier I := by
  have hleft := pairedAffinePathDefect_mem I g hedge hu
  have hright := pairedAffinePathDefect_mem I g hedge hv
  have hdiff := (returnCarrier I).sub_mem hleft hright
  have heq :
      pairedAffinePathDefect I g s t u -
        pairedAffinePathDefect I g s t v =
          pairedValue I u - pairedValue I v := by
    unfold pairedAffinePathDefect
    rw [hlen]
    abel
  rw [heq] at hdiff
  exact hdiff

/-- A non-return difference between same-length paths is an explicit
source-generated obstruction to every affine gauge modulo the return carrier.
The witness is two legal histories, not a guessed holonomy label. -/
theorem pairedEqualDepth_obstructs_gauge (I : Input A)
    {s t : A × A} {u v : List (PairedStep I)}
    (hu : PairedLegal I s u t) (hv : PairedLegal I s v t)
    (hlen : u.length = v.length)
    (hperiod : pairedValue I u - pairedValue I v ∉ returnCarrier I) :
    ¬ ∃ g : A × A → Coord A,
      ∀ e : PairedStep I,
        pairedAffineGaugeDefect I g e ∈ returnCarrier I := by
  rintro ⟨g, hedge⟩
  exact hperiod (pairedEqualDepth_gauge_congruence I g hedge hu hv hlen)

/-- The raw affine path difference is stable under adding an arbitrary common
legal suffix to both histories: the shifted suffix contribution cancels.
This is the exact arithmetic compatibility required by a contact refinement. -/
theorem pairedEqualDepth_append_difference (I : Input A)
    (u v w : List (PairedStep I)) (hlen : u.length = v.length) :
    pairedValue I (u ++ w) - pairedValue I (v ++ w) =
      pairedValue I u - pairedValue I v := by
  rw [pairedValue_append, pairedValue_append, hlen]
  abel

/-- A first-entry comparison at equal depth has the same obstruction. The
first-hit property is used only to identify the histories, not to hide a
probabilistic or spectral conclusion. -/
theorem pairedFirstHit_equalDepth_congruence (I : Input A)
    (g : A × A → Coord A)
    (hedge : ∀ e : PairedStep I,
      pairedAffineGaugeDefect I g e ∈ returnCarrier I)
    (target : A × A → Bool)
    {s t : A × A} {u v : List (PairedStep I)}
    (hu : PairedFirstHit I target s u t)
    (hv : PairedFirstHit I target s v t)
    (hlen : u.length = v.length) :
    pairedValue I u - pairedValue I v ∈ returnCarrier I := by
  exact pairedEqualDepth_gauge_congruence I g hedge
    (hu.legal I target) (hv.legal I target) hlen

/-- Local gauge transport requires equations only for the edges actually
traversed. Thus a finite recurrent component need not provide a gauge on
transient or unreachable parts of the substitution graph. -/
theorem pairedAffinePathDefect_mem_of_edges (I : Input A)
    (g : A × A → Coord A)
    {s t : A × A} {u : List (PairedStep I)}
    (hu : PairedLegal I s u t)
    (hedges : ∀ e, e ∈ u →
      pairedAffineGaugeDefect I g e ∈ returnCarrier I) :
    pairedAffinePathDefect I g s t u ∈ returnCarrier I := by
  induction hu with
  | nil s =>
      change (0 + g s - g s) ∈ returnCarrier I
      simp
  | cons e h ih =>
      have he : pairedAffineGaugeDefect I g e ∈ returnCarrier I :=
        hedges e (List.mem_cons_self)
      rw [pairedAffinePathDefect_cons]
      apply (returnCarrier I).add_mem he
      apply act_return_mem I
      apply ih
      intro f hf
      exact hedges f (List.mem_cons_of_mem _ hf)

/-- Comparing two local histories demands only the two explicitly checked
edge lists. This is the form that accepts a finite spanning-forest witness. -/
theorem pairedEqualDepth_local_gauge_congruence (I : Input A)
    (g : A × A → Coord A)
    {s t : A × A} {u v : List (PairedStep I)}
    (hu : PairedLegal I s u t) (hv : PairedLegal I s v t)
    (hlen : u.length = v.length)
    (huEdges : ∀ e, e ∈ u →
      pairedAffineGaugeDefect I g e ∈ returnCarrier I)
    (hvEdges : ∀ e, e ∈ v →
      pairedAffineGaugeDefect I g e ∈ returnCarrier I) :
    pairedValue I u - pairedValue I v ∈ returnCarrier I := by
  have hleft := pairedAffinePathDefect_mem_of_edges I g hu huEdges
  have hright := pairedAffinePathDefect_mem_of_edges I g hv hvEdges
  have hdiff := (returnCarrier I).sub_mem hleft hright
  have heq :
      pairedAffinePathDefect I g s t u -
        pairedAffinePathDefect I g s t v =
          pairedValue I u - pairedValue I v := by
    unfold pairedAffinePathDefect
    rw [hlen]
    abel
  rw [heq] at hdiff
  exact hdiff

/-- The observed finite graph must supply an actual potential on its visited
edges. A proposed value assignment alone cannot establish the local gauge:
each incidence-twisted edge equation remains an explicit proof obligation. -/
theorem pairedLocalGauge_obstructed (I : Input A)
    {s t : A × A} {u v : List (PairedStep I)}
    (hu : PairedLegal I s u t) (hv : PairedLegal I s v t)
    (hlen : u.length = v.length)
    (hperiod : pairedValue I u - pairedValue I v ∉ returnCarrier I) :
    ¬ ∃ g : A × A → Coord A,
      (∀ e, e ∈ u → pairedAffineGaugeDefect I g e ∈ returnCarrier I) ∧
      (∀ e, e ∈ v → pairedAffineGaugeDefect I g e ∈ returnCarrier I) := by
  rintro ⟨g, huEdges, hvEdges⟩
  exact hperiod (pairedEqualDepth_local_gauge_congruence I g
    hu hv hlen huEdges hvEdges)

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Constructive root equations for recurrent affine holonomy

The original Ravel component classifier solves the affine equations with an
*unanchored* root.  In the BK forward convention, paths directed TO the root
are preferable: their values give an affine expression in the root without
assuming the incidence matrix invertible.  The finite path language already
enumerates every actual paired occurrence history.  These equations are the
mathematical content of the root solver, and are not new constructor fields.
-/

/-- Enumerate all actual histories of length at most `bound` from `s` whose
computed endpoint is `root`.  There is no independently specified graph. -/
def pairedToRootCandidates (I : Input A) (root : A × A)
    (bound : ℕ) (s : A × A) : List (List (PairedStep I)) :=
  (List.range (bound + 1)).flatMap fun k =>
    (pairedAllWords I k s).filter fun u =>
      decide ((contactRun I (initialContact I s) u).endpoint = root)

/-- Any candidate printed by the finite root search is a genuine legal path
to the indicated root, with a length within the search horizon. -/
theorem pairedToRootCandidates_sound (I : Input A) (root : A × A)
    (bound : ℕ) (s : A × A) (u : List (PairedStep I))
    (hu : u ∈ pairedToRootCandidates I root bound s) :
    PairedLegal I s u root ∧ u.length ≤ bound := by
  unfold pairedToRootCandidates at hu
  obtain ⟨k, hk, hfiltered⟩ := List.mem_flatMap.mp hu
  have hbound : k ≤ bound :=
    Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  have hword := (List.mem_filter.mp hfiltered).1
  have hend : (contactRun I (initialContact I s) u).endpoint = root := by
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp hfiltered).2
  obtain ⟨t, hlegal, hlength⟩ := pairedAllWords_sound I k s u hword
  have hcomputed := contactRun_endpoint I (initialContact I s) hlegal rfl
  have ht : t = root := hcomputed.symm.trans hend
  subst t
  have hlegal' : PairedLegal I s u root := by simpa [ht] using hlegal
  exact ⟨hlegal', hlength.trans_le hbound⟩

/-- The exact forward affine expression assigned to a vertex by any chosen
path from that vertex to the root.  In particular, the root value remains free.
-/
def rootPathExpression (I : Input A) (u : List (PairedStep I))
    (rootValue : Coord A) : Coord A :=
  pairedValue I u + iterate I u.length rootValue

/-- Prefixing a genuine edge expands the root expression by precisely the
source-derived edge digit and incidence action. -/
theorem rootPathExpression_cons (I : Input A) (e : PairedStep I)
    (u : List (PairedStep I)) (r : Coord A) :
    rootPathExpression I (e :: u) r =
      pairedDigit I e + act I (rootPathExpression I u r) := by
  unfold rootPathExpression
  simp only [pairedValue, List.length_cons, iterate_succ, act_add]
  abel

/-- Root expressions are compatible with concatenation of actual histories.
This is why spanning paths can be constructed and checked independently. -/
theorem rootPathExpression_append (I : Input A)
    (u v : List (PairedStep I)) (r : Coord A) :
    rootPathExpression I (u ++ v) r =
      rootPathExpression I u (rootPathExpression I v r) := by
  unfold rootPathExpression
  rw [pairedValue_append, List.length_append, iterate_add, iterate_comp]
  abel

/-- The finite root-equation residual attached to an actual edge.  It uses
only rational coordinates, the source-derived action, and paths TO the root.
-/
def rootEdgeResidual (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (r : Coord A) (e : PairedStep I) : Coord A :=
  pairedDigit I e +
    act I (rootPathExpression I (toRoot (pairedTarget I e)) r) -
      rootPathExpression I (toRoot (pairedSource I e)) r

/-- The root equation is exactly the previously proved affine gauge equation
for the explicitly constructed potential; no separate certificate theorem is
being assumed. -/
theorem rootEdgeResidual_eq_gauge (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (r : Coord A) (e : PairedStep I) :
    rootEdgeResidual I toRoot r e =
      pairedAffineGaugeDefect I
        (fun s => rootPathExpression I (toRoot s) r) e := rfl

/-- A component's root equations are a finite collection of *linear* rational
coordinate identities.  All the recurrence information remains in `toRoot`.
-/
theorem rootEdgeResidual_linear_equation (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (r : Coord A) (e : PairedStep I) :
    rootEdgeResidual I toRoot r e =
      (iterate I (toRoot (pairedTarget I e)).length.succ r -
         iterate I (toRoot (pairedSource I e)).length r) +
      (pairedDigit I e +
         act I (pairedValue I (toRoot (pairedTarget I e))) -
         pairedValue I (toRoot (pairedSource I e))) := by
  unfold rootEdgeResidual rootPathExpression
  rw [act_add]
  change _ = (act I (iterate I (toRoot (pairedTarget I e)).length r) -
    iterate I (toRoot (pairedSource I e)).length r) + _
  abel

/-- An exact gauge on actual edges telescopes to every legal history.
This is the zero-defect specialization of the return-carrier transport, with
no quotienting of a possibly nonzero period. -/
theorem pairedAffinePathDefect_zero_of_edges (I : Input A)
    (g : A × A → Coord A)
    {s t : A × A} {u : List (PairedStep I)}
    (hu : PairedLegal I s u t)
    (hedges : ∀ e, e ∈ u → pairedAffineGaugeDefect I g e = 0) :
    pairedAffinePathDefect I g s t u = 0 := by
  revert hedges
  induction hu with
  | nil s =>
      intro _
      simp [pairedAffinePathDefect, pairedValue, iterate]
  | cons e h ih =>
      intro hedges
      rw [pairedAffinePathDefect_cons]
      have he : pairedAffineGaugeDefect I g e = 0 :=
        hedges e (List.mem_cons_self)
      rw [he,
        ih (fun f hf => hedges f (List.mem_cons_of_mem e hf)),
        act_zero, add_zero]

/-- Every genuine exact gauge is reconstructed by the path-to-root formula.
In particular, anchoring the root at zero *without solving its equation* is
not a valid test of affine cohomology. -/
theorem rootPathExpression_of_gauge (I : Input A)
    (g : A × A → Coord A) (root s : A × A)
    (u : List (PairedStep I))
    (hu : PairedLegal I s u root)
    (hedges : ∀ e, e ∈ u → pairedAffineGaugeDefect I g e = 0) :
    g s = rootPathExpression I u (g root) := by
  have hz := pairedAffinePathDefect_zero_of_edges I g hu hedges
  unfold pairedAffinePathDefect at hz
  unfold rootPathExpression
  have h := congrArg (fun x : Coord A => x + g s) hz
  simpa only [sub_add_cancel, zero_add] using h.symm

/-- The root search does not merely sample legal paths: any legal path to the
root within the bound is included in the finite candidates. -/
theorem pairedToRootCandidates_complete (I : Input A) (root : A × A)
    (bound : ℕ) (s : A × A) (u : List (PairedStep I))
    (hu : PairedLegal I s u root) (hlen : u.length ≤ bound) :
    u ∈ pairedToRootCandidates I root bound s := by
  unfold pairedToRootCandidates
  apply List.mem_flatMap.mpr
  refine ⟨u.length, ?_, ?_⟩
  · exact List.mem_range.mpr (Nat.lt_succ_iff.mpr hlen)
  · apply List.mem_filter.mpr
    constructor
    · exact hu.enumerated I
    · have hend := contactRun_endpoint I (initialContact I s) hu rfl
      simpa [hend]

/-- A candidate path can be selected without an oracle.  Failure means only
that the finite horizon did not find one; it is not classified as holonomy. -/
def pairedToRootFirst? (I : Input A) (root : A × A)
    (bound : ℕ) (s : A × A) : Option (List (PairedStep I)) :=
  (pairedToRootCandidates I root bound s).head?

theorem pairedToRootFirst_sound (I : Input A) (root : A × A)
    (bound : ℕ) (s : A × A) (u : List (PairedStep I))
    (h : pairedToRootFirst? I root bound s = some u) :
    PairedLegal I s u root ∧ u.length ≤ bound := by
  unfold pairedToRootFirst? at h
  cases hc : pairedToRootCandidates I root bound s with
  | nil => simp [hc] at h
  | cons v vs =>
      simp [hc] at h
      subst u
      exact pairedToRootCandidates_sound I root bound s v (by simp [hc])

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Component classification from actual source-generated paths

The root paths are computational output of `pairedToRootCandidates`; the
hypotheses below verify their legality and confinement to the component.  The
conclusion of the classification is *derived* from the edge equations.  No
component is declared a coboundary by a structure field.
-/

/-- All edges considered in a component come from the actual paired
substitution graph, and both their endpoints must lie in that component. -/
def PairedInternalEdge (I : Input A) (C : Set (A × A))
    (e : PairedStep I) : Prop :=
  pairedSource I e ∈ C ∧ pairedTarget I e ∈ C

/-- Every selected path is genuine and confined to the component. -/
def PathsToRootInside (I : Input A) (C : Set (A × A))
    (root : A × A) (toRoot : A × A → List (PairedStep I)) : Prop :=
  ∀ s ∈ C, PairedLegal I s (toRoot s) root ∧
    ∀ e ∈ toRoot s, PairedInternalEdge I C e

/-- The source-derived return carrier is the congruence used by the affine
component equations; no quotient of the raw contact state is needed to run
the candidate calculation. -/
def RootEquationsModuloReturn (I : Input A) (C : Set (A × A))
    (toRoot : A × A → List (PairedStep I)) (r : Coord A) : Prop :=
  ∀ e : PairedStep I, PairedInternalEdge I C e →
    rootEdgeResidual I toRoot r e ∈ returnCarrier I

/-- Any successful root equation creates a gauge on precisely the component
where it was verified. -/
theorem rootEquations_give_component_gauge (I : Input A)
    (C : Set (A × A)) (toRoot : A × A → List (PairedStep I))
    (r : Coord A) (hr : RootEquationsModuloReturn I C toRoot r) :
    ∀ e : PairedStep I, PairedInternalEdge I C e →
      pairedAffineGaugeDefect I
        (fun s => rootPathExpression I (toRoot s) r) e ∈ returnCarrier I := by
  intro e he
  rw [← rootEdgeResidual_eq_gauge]
  exact hr e he

/-- The exact discrepancy between a proposed root expression and an existing
potential is the already-proved affine path defect. -/
theorem rootPath_difference_eq_defect (I : Input A)
    (g : A × A → Coord A) (root s : A × A)
    (u : List (PairedStep I)) :
    rootPathExpression I u (g root) - g s =
      pairedAffinePathDefect I g s root u := rfl

/-- A component gauge forces the root-path expression of each of its vertices
to agree with it modulo the actual return carrier.  This holds without any
assumption that the incidence action is invertible. -/
theorem rootPath_agrees_mod_return (I : Input A)
    (C : Set (A × A)) (root : A × A)
    (toRoot : A × A → List (PairedStep I))
    (hpaths : PathsToRootInside I C root toRoot)
    (g : A × A → Coord A)
    (hg : ∀ e : PairedStep I, PairedInternalEdge I C e →
      pairedAffineGaugeDefect I g e ∈ returnCarrier I)
    (s : A × A) (hs : s ∈ C) :
    rootPathExpression I (toRoot s) (g root) - g s ∈ returnCarrier I := by
  obtain ⟨hu, hinside⟩ := hpaths s hs
  rw [rootPath_difference_eq_defect]
  exact pairedAffinePathDefect_mem_of_edges I g hu
    (by intro e he; exact hg e (hinside e he))

/-- Conversely, every gauge on the component gives a root value satisfying
all the component's root equations.  The proof retains the two endpoint
errors separately and uses only forward closure of the return carrier. -/
theorem component_gauge_gives_rootEquations (I : Input A)
    (C : Set (A × A)) (root : A × A)
    (toRoot : A × A → List (PairedStep I))
    (hpaths : PathsToRootInside I C root toRoot)
    (g : A × A → Coord A)
    (hg : ∀ e : PairedStep I, PairedInternalEdge I C e →
      pairedAffineGaugeDefect I g e ∈ returnCarrier I) :
    RootEquationsModuloReturn I C toRoot (g root) := by
  intro e he
  let p : A × A → Coord A :=
    fun s => rootPathExpression I (toRoot s) (g root)
  have hsource : p (pairedSource I e) - g (pairedSource I e) ∈ returnCarrier I :=
    rootPath_agrees_mod_return I C root toRoot hpaths g hg _ he.1
  have htarget : p (pairedTarget I e) - g (pairedTarget I e) ∈ returnCarrier I :=
    rootPath_agrees_mod_return I C root toRoot hpaths g hg _ he.2
  have hshift := act_return_mem I htarget
  have hsum := (returnCarrier I).add_mem (hg e he) hshift
  have hsum' := (returnCarrier I).sub_mem hsum hsource
  have heq : rootEdgeResidual I toRoot (g root) e =
      pairedAffineGaugeDefect I g e +
        act I (p (pairedTarget I e) - g (pairedTarget I e)) -
        (p (pairedSource I e) - g (pairedSource I e)) := by
    rw [rootEdgeResidual_eq_gauge]
    unfold pairedAffineGaugeDefect
    rw [act_sub]
    abel
  rw [heq]
  exact hsum'

/-- A complete component-level classification: on a component for which
source-generated paths to the chosen root have been found, solving the
finite root equations is equivalent to the existence of a return-modulo
affine potential.  The theorem constructs both directions, rather than
supplying the desired conclusion as part of a certificate. -/
theorem component_affine_gauge_iff_root_solution (I : Input A)
    (C : Set (A × A)) (root : A × A)
    (toRoot : A × A → List (PairedStep I))
    (hpaths : PathsToRootInside I C root toRoot) :
    (∃ r : Coord A, RootEquationsModuloReturn I C toRoot r) ↔
      (∃ g : A × A → Coord A,
        ∀ e : PairedStep I, PairedInternalEdge I C e →
          pairedAffineGaugeDefect I g e ∈ returnCarrier I) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨fun s => rootPathExpression I (toRoot s) r,
      rootEquations_give_component_gauge I C toRoot r hr⟩
  · rintro ⟨g, hg⟩
    exact ⟨g root, component_gauge_gives_rootEquations I C root toRoot hpaths g hg⟩

/-- In particular, if a component admits no root value satisfying the derived
linear equations, no affine gauge on its actual edges exists.  This is the
classification's *obstruction*, not the mere observation of a nonzero loop. -/
theorem component_root_inconsistent_obstructs_gauge (I : Input A)
    (C : Set (A × A)) (root : A × A)
    (toRoot : A × A → List (PairedStep I))
    (hpaths : PathsToRootInside I C root toRoot)
    (hbad : ∀ r : Coord A, ¬ RootEquationsModuloReturn I C toRoot r) :
    ¬ ∃ g : A × A → Coord A,
      ∀ e : PairedStep I, PairedInternalEdge I C e →
        pairedAffineGaugeDefect I g e ∈ returnCarrier I := by
  intro hg
  obtain ⟨r, hr⟩ :=
    (component_affine_gauge_iff_root_solution I C root toRoot hpaths).2 hg
  exact hbad r hr

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## A selected finite component root search

The input still consists only of the substitution, a finite list of component
vertices, and a root.  The actual paths are selected from the already proved
exhaustive occurrence-language enumerator.  The `some` condition below is a
finitely decidable report, not a supplied infinite-history theorem.
-/

def selectedToRoot (I : Input A) (root : A × A) (bound : ℕ)
    (s : A × A) : List (PairedStep I) :=
  (pairedToRootFirst? I root bound s).getD []

theorem selectedToRoot_sound (I : Input A) (root : A × A)
    (bound : ℕ) (s : A × A)
    (hfound : (pairedToRootFirst? I root bound s).isSome = true) :
    PairedLegal I s (selectedToRoot I root bound s) root ∧
      (selectedToRoot I root bound s).length ≤ bound := by
  cases h : pairedToRootFirst? I root bound s with
  | none => simp [h] at hfound
  | some u =>
      simpa [selectedToRoot, h] using
        pairedToRootFirst_sound I root bound s u h

/-- The selected paths can certify all paths-to-root obligations using only
finite, source-derived edge membership and endpoint checks. -/
theorem selectedToRoot_inside (I : Input A) (C : Set (A × A))
    (root : A × A) (bound : ℕ)
    (hfound : ∀ s ∈ C,
      (pairedToRootFirst? I root bound s).isSome = true)
    (hinside : ∀ s ∈ C, ∀ e ∈ selectedToRoot I root bound s,
      PairedInternalEdge I C e) :
    PathsToRootInside I C root (selectedToRoot I root bound) := by
  intro s hs
  exact ⟨(selectedToRoot_sound I root bound s (hfound s hs)).1,
    hinside s hs⟩

/-- The finite source-derived root-search result feeds directly into the
complete affine component classification.  It does not choose a worked
example, assume a potential, or omit the return-lattice congruence. -/
theorem selected_component_classification (I : Input A)
    (C : Set (A × A)) (root : A × A) (bound : ℕ)
    (hfound : ∀ s ∈ C,
      (pairedToRootFirst? I root bound s).isSome = true)
    (hinside : ∀ s ∈ C, ∀ e ∈ selectedToRoot I root bound s,
      PairedInternalEdge I C e) :
    (∃ r : Coord A,
      RootEquationsModuloReturn I C (selectedToRoot I root bound) r) ↔
      (∃ g : A × A → Coord A,
        ∀ e : PairedStep I, PairedInternalEdge I C e →
          pairedAffineGaugeDefect I g e ∈ returnCarrier I) := by
  exact component_affine_gauge_iff_root_solution I C root _
    (selectedToRoot_inside I C root bound hfound hinside)

/-! ## Three distinct cocycles on the same source-generated paired carrier

The Ravel classification checks left, right, and difference independently.
Difference-gauge triviality does not imply either one-sided projection is
single-valued.  The following identities retain that information instead of
collapsing it into a single difference label at graph construction time.
-/

def pairedLeftValue (I : Input A) (u : List (PairedStep I)) : Coord A :=
  value I (u.map Prod.fst)

def pairedRightValue (I : Input A) (u : List (PairedStep I)) : Coord A :=
  value I (u.map Prod.snd)

theorem pairedValue_left_sub_right (I : Input A)
    (u : List (PairedStep I)) :
    pairedValue I u = pairedLeftValue I u - pairedRightValue I u := by
  exact pairedValue_eq_displacement I u

/-- Individual projected histories have their own root expressions, with the
same action and actual occurrence digits as the paired-difference history. -/
def leftRootExpression (I : Input A) (u : List (PairedStep I))
    (r : Coord A) : Coord A :=
  pairedLeftValue I u + iterate I u.length r

def rightRootExpression (I : Input A) (u : List (PairedStep I))
    (r : Coord A) : Coord A :=
  pairedRightValue I u + iterate I u.length r

theorem rootPathExpression_left_sub_right (I : Input A)
    (u : List (PairedStep I)) (rl rr : Coord A) :
    rootPathExpression I u (rl - rr) =
      leftRootExpression I u rl - rightRootExpression I u rr := by
  unfold rootPathExpression leftRootExpression rightRootExpression
  rw [pairedValue_left_sub_right, iterate_sub]
  abel

/-- Independent left and right affine gauge defects.  These are not inferred
from the difference gauge or supplied as extra substitution data. -/
def pairedLeftGaugeDefect (I : Input A)
    (g : A × A → Coord A) (e : PairedStep I) : Coord A :=
  e.1.digit I + act I (g (pairedTarget I e)) - g (pairedSource I e)

def pairedRightGaugeDefect (I : Input A)
    (g : A × A → Coord A) (e : PairedStep I) : Coord A :=
  e.2.digit I + act I (g (pairedTarget I e)) - g (pairedSource I e)

theorem pairedGaugeDefect_difference (I : Input A)
    (gl gr : A × A → Coord A) (e : PairedStep I) :
    pairedAffineGaugeDefect I (fun s => gl s - gr s) e =
      pairedLeftGaugeDefect I gl e - pairedRightGaugeDefect I gr e := by
  unfold pairedAffineGaugeDefect pairedLeftGaugeDefect
    pairedRightGaugeDefect pairedDigit
  rw [act_sub]
  simp only [Pi.sub_apply, sub_eq_add_neg, smul_add, neg_smul]
  abel

/-- Two individually verified projections imply the difference equation.
The converse is intentionally absent: difference holonomy can vanish even
when the left/right frontier projections remain ambiguous. -/
theorem paired_individual_gauges_imply_difference (I : Input A)
    (C : Set (A × A)) (gl gr : A × A → Coord A)
    (hleft : ∀ e, PairedInternalEdge I C e →
      pairedLeftGaugeDefect I gl e ∈ returnCarrier I)
    (hright : ∀ e, PairedInternalEdge I C e →
      pairedRightGaugeDefect I gr e ∈ returnCarrier I) :
    ∀ e, PairedInternalEdge I C e →
      pairedAffineGaugeDefect I (fun s => gl s - gr s) e ∈ returnCarrier I := by
  intro e he
  rw [pairedGaugeDefect_difference]
  exact (returnCarrier I).sub_mem (hleft e he) (hright e he)

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Recurrent-component relation derived from the same avoidance language

The recurrent graph is derived from the finite source-generated avoidance language,
not from an independently postulated transition matrix.  The following lemmas show that
reachability and strongly connected components therefore refer to the same occurrence
histories used in the Barge--Kwapisz return construction. -/

/-- Exact-length avoidance reachability composes by concatenating actual
occurrence histories.  Repetition and occurrence multiplicity are retained. -/
theorem pairedAvoidEndpointWords_comp (I : Input A)
    (target : A × A → Bool) (n m : ℕ) (s t u : A × A)
    (hst : t ∈ pairedAvoidEndpointWords I target s n)
    (htu : u ∈ pairedAvoidEndpointWords I target t m) :
    u ∈ pairedAvoidEndpointWords I target s (n + m) := by
  induction n generalizing s with
  | zero =>
      have heq : t = s := by
        simpa [pairedAvoidEndpointWords] using hst
      subst t
      simpa using htu
  | succ n ih =>
      change t ∈ (pairedAvoidSuccessors I target s).flatMap
        (fun v => pairedAvoidEndpointWords I target v n) at hst
      obtain ⟨v, hv, hvt⟩ := List.mem_flatMap.mp hst
      have hvu := ih v hvt
      rw [Nat.succ_add]
      change u ∈ (pairedAvoidSuccessors I target s).flatMap
        (fun w => pairedAvoidEndpointWords I target w (n + m))
      exact List.mem_flatMap.mpr ⟨v, hv, hvu⟩

/-- Unbounded graph reachability is the union of the already proved finite
source-generated endpoint languages. -/
def PairedAvoidReach (I : Input A) (target : A × A → Bool)
    (s t : A × A) : Prop :=
  ∃ n : ℕ, t ∈ pairedAvoidEndpointWords I target s n

theorem pairedAvoidReach_refl (I : Input A)
    (target : A × A → Bool) (s : A × A) :
    PairedAvoidReach I target s s := by
  exact ⟨0, by simp [pairedAvoidEndpointWords]⟩

theorem pairedAvoidReach_trans (I : Input A)
    (target : A × A → Bool) (s t u : A × A)
    (hst : PairedAvoidReach I target s t)
    (htu : PairedAvoidReach I target t u) :
    PairedAvoidReach I target s u := by
  obtain ⟨n, hn⟩ := hst
  obtain ⟨m, hm⟩ := htu
  exact ⟨n + m, pairedAvoidEndpointWords_comp I target n m s t u hn hm⟩

/-- Membership in one recurrent component is mutual reachability, rather
than a nonzero-cycle diagnostic or a guessed classification label. -/
def PairedSameRecurrentComponent (I : Input A)
    (target : A × A → Bool) (s t : A × A) : Prop :=
  PairedAvoidReach I target s t ∧ PairedAvoidReach I target t s

theorem pairedSameComponent_refl (I : Input A)
    (target : A × A → Bool) (s : A × A) :
    PairedSameRecurrentComponent I target s s := by
  exact ⟨pairedAvoidReach_refl I target s,
    pairedAvoidReach_refl I target s⟩

theorem pairedSameComponent_symm (I : Input A)
    (target : A × A → Bool) (s t : A × A)
    (h : PairedSameRecurrentComponent I target s t) :
    PairedSameRecurrentComponent I target t s := ⟨h.2, h.1⟩

theorem pairedSameComponent_trans (I : Input A)
    (target : A × A → Bool) (s t u : A × A)
    (hst : PairedSameRecurrentComponent I target s t)
    (htu : PairedSameRecurrentComponent I target t u) :
    PairedSameRecurrentComponent I target s u :=
  ⟨pairedAvoidReach_trans I target s t u hst.1 htu.1,
   pairedAvoidReach_trans I target u t s htu.2 hst.2⟩

/-- The actual SCC relation is an equivalence relation on input-derived
paired endpoints, whether or not the component is cyclic.  Cyclicity is a
separate finite check, as in the original Ravel classifier. -/
def pairedRecurrentSetoid (I : Input A)
    (target : A × A → Bool) : Setoid (A × A) where
  r := PairedSameRecurrentComponent I target
  iseqv := {
    refl := fun s => pairedSameComponent_refl I target s
    symm := by
      intro s t h
      exact pairedSameComponent_symm I target s t h
    trans := by
      intro s t u hst htu
      exact pairedSameComponent_trans I target s t u hst htu }

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Explicit rational-coordinate rows of the affine root system

The original component test is a finite linear solve.  Here its coefficient
rows are derived from the incidence matrix, the selected source histories,
and the ordinary rational basis.  This makes the linear system available for
an explicit Gaussian elimination rather than hiding it in a generic gauge
structure or assuming the root value exists.
-/

/-- Rational scalar multiplication commutes with every substitution depth. -/
theorem iterate_smul (I : Input A) (n : ℕ) (c : ℚ) (v : Coord A) :
    iterate I n (c • v) = c • iterate I n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ, ih, act_smul, iterate_succ]

/-- Every iterate is determined by the images of the actual letter basis.
This is a finite Q-native formula, not a geometric-eigenvector assumption. -/
theorem iterate_basis_decomposition (I : Input A) (n : ℕ)
    (v : Coord A) :
    iterate I n v = ∑ a : A, v a • iterate I n (basis a) := by
  have hsum (S : Finset A) (f : A → Coord A) :
      iterate I n (∑ a ∈ S, f a) = ∑ a ∈ S, iterate I n (f a) := by
    induction S using Finset.induction_on with
    | empty =>
        induction n with
        | zero => simp
        | succ n ih => simpa [iterate, act_zero] using congrArg (act I) ih
    | @insert a S ha ih =>
        simp only [Finset.sum_insert ha, iterate_add, ih]
  calc
    iterate I n v = iterate I n (∑ a : A, v a • basis a) := by
      rw [← basis_decomposition v]
    _ = ∑ a : A, iterate I n (v a • basis a) := by
      simpa using hsum Finset.univ (fun a => v a • basis a)
    _ = ∑ a : A, v a • iterate I n (basis a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact iterate_smul I n (v a) (basis a)

/-- The rational coefficient of the root coordinate `a` in the edge equation
at output coordinate `b`. -/
def rootLinearCoefficient (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (e : PairedStep I) (b a : A) : ℚ :=
  (iterate I ((toRoot (pairedTarget I e)).length + 1) (basis a)) b -
  (iterate I (toRoot (pairedSource I e)).length (basis a)) b

/-- The exact constant term of that row, derived from prefix occurrences. -/
def rootLinearConstant (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (e : PairedStep I) (b : A) : ℚ :=
  (pairedDigit I e +
    act I (pairedValue I (toRoot (pairedTarget I e))) -
    pairedValue I (toRoot (pairedSource I e))) b

/-- The coordinate equation is explicitly linear in the unknown rational root.
It is this row that the finite solver must use; in particular solving
`L*r + c = 0` means `L*r = -c`, not `L*r = c`. -/
theorem rootResidual_rational_row (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (r : Coord A) (e : PairedStep I) (b : A) :
    (rootEdgeResidual I toRoot r e) b =
      (∑ a : A, rootLinearCoefficient I toRoot e b a * r a) +
        rootLinearConstant I toRoot e b := by
  rw [rootEdgeResidual_linear_equation]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [iterate_basis_decomposition I ((toRoot (pairedTarget I e)).length + 1) r,
    iterate_basis_decomposition I (toRoot (pairedSource I e)).length r]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  simp only [rootLinearCoefficient, rootLinearConstant]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- A component's candidate equation is precisely a finite collection of
rational coordinate rows, not a special theorem for any named substitution. -/
theorem rootResidual_zero_iff_rows (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (r : Coord A) (e : PairedStep I) :
    rootEdgeResidual I toRoot r e = 0 ↔
      ∀ b : A,
        (∑ a : A, rootLinearCoefficient I toRoot e b a * r a) =
          -rootLinearConstant I toRoot e b := by
  constructor
  · intro h b
    have hb := congrArg (fun v : Coord A => v b) h
    rw [rootResidual_rational_row] at hb
    change _ + _ = 0 at hb
    exact add_eq_zero_iff_eq_neg.mp hb
  · intro h
    funext b
    rw [rootResidual_rational_row, h b]
    exact neg_add_cancel _

/-- Enumerate precisely the internal paired occurrence edges of a finite
component.  The component itself is a finite subset of the derived endpoint
type; the graph edges are not freely specified data. -/
noncomputable def pairedInternalEdges (I : Input A) (C : List (A × A)) :
    List (PairedStep I) :=
  C.flatMap fun s =>
    (pairedOutgoing I s.1 s.2).filter fun e =>
      decide (pairedTarget I e ∈ C)

theorem pairedInternalEdges_sound (I : Input A)
    (C : List (A × A)) (e : PairedStep I)
    (he : e ∈ pairedInternalEdges I C) :
    PairedInternalEdge I {s | s ∈ C} e := by
  unfold pairedInternalEdges at he
  obtain ⟨s, hs, he'⟩ := List.mem_flatMap.mp he
  have hout := (List.mem_filter.mp he').1
  have htgt : pairedTarget I e ∈ C := by
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp he').2
  have hsrc := pairedOutgoing_source I s e hout
  constructor
  · simpa [hsrc] using hs
  · exact htgt

theorem pairedInternalEdges_complete (I : Input A)
    (C : List (A × A)) (e : PairedStep I)
    (he : PairedInternalEdge I {s | s ∈ C} e) :
    e ∈ pairedInternalEdges I C := by
  unfold pairedInternalEdges
  apply List.mem_flatMap.mpr
  refine ⟨pairedSource I e, he.1, ?_⟩
  apply List.mem_filter.mpr
  constructor
  · simpa [pairedSource] using pairedOutgoing_contains I e
  · simpa using he.2

/-- Finite component-edge enumeration is exhaustive, with occurrence
multiplicity retained, as required for the Markov/holonomy bridge. -/
theorem pairedInternalEdges_iff (I : Input A)
    (C : List (A × A)) (e : PairedStep I) :
    e ∈ pairedInternalEdges I C ↔
      PairedInternalEdge I {s | s ∈ C} e := by
  constructor
  · exact pairedInternalEdges_sound I C e
  · exact pairedInternalEdges_complete I C e

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Completeness of the executable root selection

A finite strongly connected component yields paths to its root; conversely,
a path within the chosen horizon is detected by the actual source-language
search.  The classifier must distinguish an exhausted finite search from a
negative affine-consistency result.
-/

def PairedRootReachWithin (I : Input A) (root : A × A)
    (bound : ℕ) (s : A × A) : Prop :=
  ∃ u : List (PairedStep I), PairedLegal I s u root ∧ u.length ≤ bound

theorem pairedToRootFirst_some_iff (I : Input A) (root : A × A)
    (bound : ℕ) (s : A × A) :
    (∃ u, pairedToRootFirst? I root bound s = some u) ↔
      PairedRootReachWithin I root bound s := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, pairedToRootFirst_sound I root bound s u hu⟩
  · rintro ⟨u, hlegal, hlen⟩
    have hmem := pairedToRootCandidates_complete I root bound s u hlegal hlen
    unfold pairedToRootFirst?
    cases hc : pairedToRootCandidates I root bound s with
    | nil => simp [hc] at hmem
    | cons v vs => exact ⟨v, by simp [hc]⟩

/-- The finite root-search success flag expresses the mathematical
bounded-reachability condition exactly.  There is no opaque reachability
certificate or unproved completion assertion at this stage. -/
theorem pairedToRootFirst_isSome_iff (I : Input A) (root : A × A)
    (bound : ℕ) (s : A × A) :
    (pairedToRootFirst? I root bound s).isSome = true ↔
      PairedRootReachWithin I root bound s := by
  rw [← pairedToRootFirst_some_iff]
  cases h : pairedToRootFirst? I root bound s with
  | none => simp [h]
  | some v => simp [h]

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Avoidance-restricted root paths

For a non-diagonal recurrent component, the unrestricted paired graph may
reach its chosen root *through the diagonal*.  Such a path is not a component
path.  The root search must therefore use the already established avoidance
language rather than post-filtering an unrestricted spanning tree.
-/

def pairedAvoidToRootCandidates (I : Input A)
    (target : A × A → Bool) (root : A × A)
    (bound : ℕ) (s : A × A) : List (List (PairedStep I)) :=
  (List.range (bound + 1)).flatMap fun k =>
    (pairedAvoidWords I target k s).filter fun u =>
      decide ((contactRun I (initialContact I s) u).endpoint = root)

/-- Each reported component-root path is an actual avoiding history and
reaches the root at the advertised finite horizon. -/
theorem pairedAvoidToRootCandidates_sound (I : Input A)
    (target : A × A → Bool) (root : A × A)
    (bound : ℕ) (s : A × A) (u : List (PairedStep I))
    (hu : u ∈ pairedAvoidToRootCandidates I target root bound s) :
    PairedAvoid I target s u root ∧ u.length ≤ bound := by
  unfold pairedAvoidToRootCandidates at hu
  obtain ⟨k, hk, hfiltered⟩ := List.mem_flatMap.mp hu
  have hbound : k ≤ bound := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  have hword := (List.mem_filter.mp hfiltered).1
  have hend : (contactRun I (initialContact I s) u).endpoint = root := by
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp hfiltered).2
  obtain ⟨t, havoid, hlen⟩ := pairedAvoidWords_sound I target k s u hword
  have hcomputed := contactRun_endpoint I (initialContact I s)
    (havoid.legal I target) rfl
  have ht : t = root := hcomputed.symm.trans hend
  subst t
  have havoid' : PairedAvoid I target s u root := by simpa [ht] using havoid
  exact ⟨havoid', hlen.trans_le hbound⟩

/-- The avoidance-root enumerator is exhaustive at its finite horizon. -/
theorem pairedAvoidToRootCandidates_complete (I : Input A)
    (target : A × A → Bool) (root : A × A)
    (bound : ℕ) (s : A × A) (u : List (PairedStep I))
    (hu : PairedAvoid I target s u root) (hlen : u.length ≤ bound) :
    u ∈ pairedAvoidToRootCandidates I target root bound s := by
  unfold pairedAvoidToRootCandidates
  apply List.mem_flatMap.mpr
  refine ⟨u.length, List.mem_range.mpr (Nat.lt_succ_iff.mpr hlen), ?_⟩
  apply List.mem_filter.mpr
  constructor
  · exact hu.enumerated I target
  · have hend := contactRun_endpoint I (initialContact I s)
      (hu.legal I target) rfl
    simpa [hend]

/-- The first avoiding root path is selected by actual enumeration, not by
postulating an affine-potential witness. -/
def selectedAvoidToRoot (I : Input A)
    (target : A × A → Bool) (root : A × A)
    (bound : ℕ) (s : A × A) : Option (List (PairedStep I)) :=
  (pairedAvoidToRootCandidates I target root bound s).head?

theorem selectedAvoidToRoot_sound (I : Input A)
    (target : A × A → Bool) (root : A × A)
    (bound : ℕ) (s : A × A) (u : List (PairedStep I))
    (h : selectedAvoidToRoot I target root bound s = some u) :
    PairedAvoid I target s u root ∧ u.length ≤ bound := by
  unfold selectedAvoidToRoot at h
  cases hc : pairedAvoidToRootCandidates I target root bound s with
  | nil => simp [hc] at h
  | cons v vs =>
      simp [hc] at h
      subst u
      exact pairedAvoidToRootCandidates_sound I target root bound s v (by simp [hc])

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Finite exact affine-root equations

These are the equations *before* quotienting by the return subgroup.  The
exact rational solver may discharge them, and its successful result yields a
return-modulo gauge.  The converse for a return-modulo gauge is deliberately
not asserted: a nonzero return residual is not the zero rational row.
-/

/-- The finite system is extracted exclusively from component edges and the
source-derived rational incidence action. -/
def FiniteExactRootRows (I : Input A) (C : List (A × A))
    (toRoot : A × A → List (PairedStep I)) (r : Coord A) : Prop :=
  ∀ e ∈ pairedInternalEdges I C, ∀ b : A,
    (∑ a : A, rootLinearCoefficient I toRoot e b a * r a) =
      -rootLinearConstant I toRoot e b

/-- The finite row list is exhaustive for exact component affine equations. -/
theorem finiteExactRootRows_iff (I : Input A) (C : List (A × A))
    (toRoot : A × A → List (PairedStep I)) (r : Coord A) :
    FiniteExactRootRows I C toRoot r ↔
      ∀ e : PairedStep I, PairedInternalEdge I {s | s ∈ C} e →
        rootEdgeResidual I toRoot r e = 0 := by
  constructor
  · intro h e he
    exact (rootResidual_zero_iff_rows I toRoot r e).2
      (h e ((pairedInternalEdges_iff I C e).2 he))
  · intro h e he
    exact (rootResidual_zero_iff_rows I toRoot r e).1
      (h e ((pairedInternalEdges_iff I C e).1 he))

/-- A successful exact rational solve supplies the component gauge, with no
independent gauge witness or selected example in the theorem statement. -/
theorem finiteExactRootRows_give_gauge (I : Input A) (C : List (A × A))
    (toRoot : A × A → List (PairedStep I)) (r : Coord A)
    (h : FiniteExactRootRows I C toRoot r) :
    ∀ e : PairedStep I, PairedInternalEdge I {s | s ∈ C} e →
      pairedAffineGaugeDefect I
        (fun s => rootPathExpression I (toRoot s) r) e ∈ returnCarrier I := by
  intro e he
  rw [← rootEdgeResidual_eq_gauge]
  rw [(finiteExactRootRows_iff I C toRoot r).1 h e he]
  exact (returnCarrier I).zero_mem

/-- One rational row is evaluated without any abstract matrix or extra
arithmetic realization. -/
def rationalRowValue (c r : Coord A) : ℚ :=
  ∑ a : A, c a * r a

/-- Explicit row subtraction is a value-preserving elementary operation. -/
theorem rationalRowValue_sub (c d r : Coord A) :
    rationalRowValue (c - d) r =
      rationalRowValue c r - rationalRowValue d r := by
  simp only [rationalRowValue, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- A pivot equation and a reduced equation are equivalent to the original
two equations. This is the algebraic step used in rational elimination; it
retains the actual row relation rather than concealing it behind a solver. -/
theorem rationalRow_elimination (c d r : Coord A) (u v k : ℚ) :
    (rationalRowValue c r = u ∧ rationalRowValue d r = v) ↔
    (rationalRowValue c r = u ∧
      rationalRowValue (d - k • c) r = v - k * u) := by
  have hscale : rationalRowValue (k • c) r = k * rationalRowValue c r := by
    simp only [rationalRowValue, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [Finset.mul_sum]
  rw [rationalRowValue_sub, hscale]
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨hc, by rw [hd, hc]⟩
  · rintro ⟨hc, hd⟩
    refine ⟨hc, ?_⟩
    rw [hc] at hd
    have hcancel := congrArg (fun x : ℚ => x + k * u) hd
    simpa only [sub_add_cancel] using hcancel

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Q-native return congruence and component equations

The ambient type is always `Coord A = A → ℚ`. The subgroup is generated by
actual substitution returns, not by a preselected coordinate lattice. In
particular the rational linear span is *not* substituted for this subgroup:
that would destroy the finite-index and divisibility information carried by
its exact additive relation. These proofs work on the rational coordinates
and the genuine source-generated carrier throughout.
-/

/-- The root equations are congruences in the actual Q-native return carrier.
The finite edge enumeration is exhaustive for the selected component. -/
theorem componentRootRows_return_iff (I : Input A)
    (C : List (A × A)) (toRoot : A × A → List (PairedStep I))
    (r : Coord A) :
    RootEquationsModuloReturn I {s | s ∈ C} toRoot r ↔
      ∀ e ∈ pairedInternalEdges I C,
        rootEdgeResidual I toRoot r e ∈ returnCarrier I := by
  constructor
  · intro h e he
    exact h e ((pairedInternalEdges_iff I C e).1 he)
  · intro h e he
    exact h e ((pairedInternalEdges_iff I C e).2 he)

/-- Equal rational coefficient rows with different constants obstruct an
exact-zero root. No conclusion about the return quotient follows from this
calculation alone. -/
theorem equalRows_obstruct_exactRoot (c d : Coord A) (u v : ℚ)
    (hcoeff : c = d) (hrhs : u ≠ v) (r : Coord A) :
    ¬ (rationalRowValue c r = u ∧ rationalRowValue d r = v) := by
  rintro ⟨hc, hd⟩
  apply hrhs
  calc
    u = rationalRowValue c r := hc.symm
    _ = rationalRowValue d r := by rw [hcoeff]
    _ = v := hd

/-- Subtraction of two valid return-valued equations produces an actual
source-return relation, not merely a relation in a rational linear span. -/
theorem rootResidual_difference_return (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (r : Coord A) (e f : PairedStep I)
    (he : rootEdgeResidual I toRoot r e ∈ returnCarrier I)
    (hf : rootEdgeResidual I toRoot r f ∈ returnCarrier I) :
    rootEdgeResidual I toRoot r e -
      rootEdgeResidual I toRoot r f ∈ returnCarrier I :=
  (returnCarrier I).sub_mem he hf

/-- Every displayed generator that is an actual return belongs to the
Q-native return carrier; no coordinate-integrality replacement is made. -/
theorem finiteSourceReturns_le (I : Input A) (generators : Finset (Coord A))
    (hactual : ∀ v ∈ generators, v ∈ allLevelReturns I) :
    AddSubgroup.closure (generators : Set (Coord A)) ≤ returnCarrier I := by
  apply (AddSubgroup.closure_le _).2
  intro v hv
  have hr : v ∈ allLevelReturns I := hactual v hv
  apply AddSubgroup.subset_closure
  exact ⟨0, v, hr, rfl⟩

/-- A finite collection of genuine returns can be recognized as complete
without replacing the ambient space by an integer lattice. The two necessary
mathematical conditions are source-generator coverage and forward incidence
closure. They are statements about the input substitution, not independent
constructor fields or claims about a particular example. -/
theorem returnCarrier_eq_finiteSourceClosure (I : Input A)
    (generators : Finset (Coord A))
    (hactual : ∀ v ∈ generators, v ∈ allLevelReturns I)
    (hcover : ∀ e f : SuperEdge I, SameSuperReturn I e f →
      superReturn I e f ∈ AddSubgroup.closure (generators : Set (Coord A)))
    (hstable : ∀ v ∈ AddSubgroup.closure (generators : Set (Coord A)),
      act I v ∈ AddSubgroup.closure (generators : Set (Coord A))) :
    returnCarrier I = AddSubgroup.closure (generators : Set (Coord A)) := by
  let H : AddSubgroup (Coord A) :=
    AddSubgroup.closure (generators : Set (Coord A))
  have hreturns : allLevelReturns I ≤ H := by
    apply (AddSubgroup.closure_le _).2
    intro v hv
    obtain ⟨e, f, hef, rfl⟩ := hv
    exact hcover e f hef
  have hiterate : ∀ n : ℕ, ∀ v ∈ H, iterate I n v ∈ H := by
    intro n
    induction n with
    | zero =>
        intro v hv
        simpa [iterate] using hv
    | succ n ih =>
        intro v hv
        rw [iterate_succ]
        exact hstable _ (ih v hv)
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).2
    intro v hv
    obtain ⟨n, r, hr, rfl⟩ := hv
    exact hiterate n r (hreturns hr)
  · exact finiteSourceReturns_le I generators hactual

/-- The finite component solver can use a *proved* complete generator set,
while the unspecialized root equations continue to refer only to the actual
Q-native source-generated return carrier. -/
theorem componentRootRows_finiteSource_iff (I : Input A)
    (generators : Finset (Coord A))
    (hactual : ∀ v ∈ generators, v ∈ allLevelReturns I)
    (hcover : ∀ e f : SuperEdge I, SameSuperReturn I e f →
      superReturn I e f ∈ AddSubgroup.closure (generators : Set (Coord A)))
    (hstable : ∀ v ∈ AddSubgroup.closure (generators : Set (Coord A)),
      act I v ∈ AddSubgroup.closure (generators : Set (Coord A)))
    (C : List (A × A)) (toRoot : A × A → List (PairedStep I))
    (r : Coord A) :
    RootEquationsModuloReturn I {s | s ∈ C} toRoot r ↔
      ∀ e ∈ pairedInternalEdges I C,
        rootEdgeResidual I toRoot r e ∈
          AddSubgroup.closure (generators : Set (Coord A)) := by
  rw [componentRootRows_return_iff,
    returnCarrier_eq_finiteSourceClosure I generators hactual hcover hstable]

/-- Return-relatedness is equality modulo the *actual* rational-coordinate
subgroup; it is not reduced to coordinatewise integer membership. -/
theorem returnRelated_finiteSource_iff (I : Input A)
    (generators : Finset (Coord A))
    (hactual : ∀ v ∈ generators, v ∈ allLevelReturns I)
    (hcover : ∀ e f : SuperEdge I, SameSuperReturn I e f →
      superReturn I e f ∈ AddSubgroup.closure (generators : Set (Coord A)))
    (hstable : ∀ v ∈ AddSubgroup.closure (generators : Set (Coord A)),
      act I v ∈ AddSubgroup.closure (generators : Set (Coord A)))
    (x y : Coord A) :
    ReturnRelated I x y ↔
      x - y ∈ AddSubgroup.closure (generators : Set (Coord A)) := by
  unfold ReturnRelated
  rw [returnCarrier_eq_finiteSourceClosure I generators hactual hcover hstable]

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Source-return translation invariance of affine component classification

The exact finite contact classifier in Ravel keeps the affine root free.  Here
its freedom is expressed in the *actual Q-native return subgroup*, not in a
rational span or an imposed integer-coordinate lattice.  The forward incidence
action preserves that subgroup, so changing a root by a genuine return cannot
change any component congruence.  These are explicit identities, not output
from the finite root search.
-/

/-- A root translation propagates through the full finite history by the
source-derived incidence action, without discarding its depth. -/
theorem rootPathExpression_translate (I : Input A)
    (u : List (PairedStep I)) (r h : Coord A) :
    rootPathExpression I u (r + h) =
      rootPathExpression I u r + iterate I u.length h := by
  unfold rootPathExpression
  rw [iterate_add]
  abel

/-- The change of an affine edge equation under a root translation is an
exact difference of two iterated returns. -/
theorem rootEdgeResidual_translate (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (r h : Coord A) (e : PairedStep I) :
    rootEdgeResidual I toRoot (r + h) e =
      rootEdgeResidual I toRoot r e +
        (iterate I ((toRoot (pairedTarget I e)).length + 1) h -
          iterate I (toRoot (pairedSource I e)).length h) := by
  unfold rootEdgeResidual
  rw [rootPathExpression_translate, rootPathExpression_translate, act_add]
  change _ = _ + (act I (iterate I (toRoot (pairedTarget I e)).length h) - _)
  abel

/-- A translation by a source-generated return contributes only an actual
return to each root equation, even for a non-unimodular incidence action. -/
theorem rootEdgeResidual_translate_return (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (r h : Coord A) (e : PairedStep I)
    (hh : h ∈ returnCarrier I) :
    rootEdgeResidual I toRoot (r + h) e -
      rootEdgeResidual I toRoot r e ∈ returnCarrier I := by
  rw [rootEdgeResidual_translate]
  have ht := iterate_return_mem_components I
    ((toRoot (pairedTarget I e)).length + 1) hh
  have hs := iterate_return_mem_components I
    (toRoot (pairedSource I e)).length hh
  have hret := (returnCarrier I).sub_mem ht hs
  convert hret using 1 <;> abel

/-- The component's *complete* congruence system is independent of the
representative of the rational root modulo its genuine return carrier. -/
theorem rootEquations_translate_return_iff (I : Input A)
    (C : Set (A × A)) (toRoot : A × A → List (PairedStep I))
    (r h : Coord A) (hh : h ∈ returnCarrier I) :
    RootEquationsModuloReturn I C toRoot (r + h) ↔
      RootEquationsModuloReturn I C toRoot r := by
  constructor
  · intro hr e he
    have hdiff := rootEdgeResidual_translate_return I toRoot r h e hh
    have hnew := hr e he
    have hsub := (returnCarrier I).sub_mem hnew hdiff
    convert hsub using 1 <;> abel
  · intro hr e he
    have hdiff := rootEdgeResidual_translate_return I toRoot r h e hh
    have hsum := (returnCarrier I).add_mem (hr e he) hdiff
    have heq : rootEdgeResidual I toRoot (r + h) e =
        rootEdgeResidual I toRoot r e +
          (rootEdgeResidual I toRoot (r + h) e -
            rootEdgeResidual I toRoot r e) := by abel
    rw [heq]
    exact hsum

/-- The equation above can be read as a quotient-root classification without
introducing a second arithmetic carrier: any return-related rational root
has exactly the same accepted edge equations. -/
theorem rootEquations_returnRelated_iff (I : Input A)
    (C : Set (A × A)) (toRoot : A × A → List (PairedStep I))
    (r s : Coord A) (h : ReturnRelated I r s) :
    RootEquationsModuloReturn I C toRoot r ↔
      RootEquationsModuloReturn I C toRoot s := by
  have hh : r - s ∈ returnCarrier I := h
  have hsum : s + (r - s) = r := by abel
  rw [← hsum]
  exact rootEquations_translate_return_iff I C toRoot s (r - s) hh

/-- The linear part of a finite root row is the source-derived affine action
on its actual path lengths, not a matrix chosen independently of the input. -/
def rootLinearPart (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (e : PairedStep I) (r : Coord A) : Coord A :=
  iterate I ((toRoot (pairedTarget I e)).length + 1) r -
    iterate I (toRoot (pairedSource I e)).length r

/-- The constant part uses the two actual occurrence-prefix histories. -/
def rootConstantPart (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (e : PairedStep I) : Coord A :=
  pairedDigit I e +
    act I (pairedValue I (toRoot (pairedTarget I e))) -
    pairedValue I (toRoot (pairedSource I e))

theorem rootEdgeResidual_linear_split (I : Input A)
    (toRoot : A × A → List (PairedStep I))
    (r : Coord A) (e : PairedStep I) :
    rootEdgeResidual I toRoot r e =
      rootLinearPart I toRoot e r + rootConstantPart I toRoot e := by
  simpa only [rootLinearPart, rootConstantPart] using
    rootEdgeResidual_linear_equation I toRoot r e

/-- An equal-linear-part contradiction is a genuine quotient obstruction only
when the difference of the two constants is *outside* the actual return
subgroup.  Merely unequal exact constants is insufficient. -/
theorem equalLinearParts_obstruct_returnRoot (I : Input A)
    (C : Set (A × A)) (toRoot : A × A → List (PairedStep I))
    (e f : PairedStep I)
    (he : PairedInternalEdge I C e) (hf : PairedInternalEdge I C f)
    (hlinear : ∀ r : Coord A,
      rootLinearPart I toRoot e r = rootLinearPart I toRoot f r)
    (hnonreturn : rootConstantPart I toRoot e -
      rootConstantPart I toRoot f ∉ returnCarrier I) :
    ¬ ∃ r : Coord A, RootEquationsModuloReturn I C toRoot r := by
  rintro ⟨r, hr⟩
  have hre := hr e he
  have hrf := hr f hf
  rw [rootEdgeResidual_linear_split] at hre hrf
  have hsub := (returnCarrier I).sub_mem hre hrf
  have hcancel : (rootLinearPart I toRoot e r + rootConstantPart I toRoot e) -
      (rootLinearPart I toRoot f r + rootConstantPart I toRoot f) =
      rootConstantPart I toRoot e - rootConstantPart I toRoot f := by
    rw [hlinear r]
    abel
  exact hnonreturn (hcancel ▸ hsub)

/-- A verified quotient-row obstruction excludes every affine potential on
the component, by the already proved root/gauge equivalence. -/
theorem equalLinearParts_obstruct_componentGauge (I : Input A)
    (C : Set (A × A)) (root : A × A)
    (toRoot : A × A → List (PairedStep I))
    (hpaths : PathsToRootInside I C root toRoot)
    (e f : PairedStep I)
    (he : PairedInternalEdge I C e) (hf : PairedInternalEdge I C f)
    (hlinear : ∀ r : Coord A,
      rootLinearPart I toRoot e r = rootLinearPart I toRoot f r)
    (hnonreturn : rootConstantPart I toRoot e -
      rootConstantPart I toRoot f ∉ returnCarrier I) :
    ¬ ∃ g : A × A → Coord A,
      ∀ d : PairedStep I, PairedInternalEdge I C d →
        pairedAffineGaugeDefect I g d ∈ returnCarrier I := by
  intro hg
  obtain ⟨r, hr⟩ :=
    (component_affine_gauge_iff_root_solution I C root toRoot hpaths).2 hg
  exact equalLinearParts_obstruct_returnRoot I C toRoot e f he hf
    hlinear hnonreturn ⟨r, hr⟩

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Independence of the selected component paths

A finite affine gauge may be represented by choosing one root path to each state.
Those paths are auxiliary choices, not part of the contact relation itself.  The lemmas
below identify the path changes whose discrepancy lies in the return carrier, proving
that the resulting gauge class is independent of the chosen spanning paths.
-/

/-- At equal substitution depth the root contribution cancels identically;
the discrepancy of two path expressions is exactly the difference of their
source-generated prefix displacements. -/
theorem rootPathExpression_equalDepth_difference (I : Input A)
    (u v : List (PairedStep I)) (r : Coord A)
    (hlen : u.length = v.length) :
    rootPathExpression I u r - rootPathExpression I v r =
      pairedValue I u - pairedValue I v := by
  unfold rootPathExpression
  rw [hlen]
  abel

/-- Two equal-depth paths with a genuine return-related displacement choose
identical root potentials *modulo the actual return carrier*. -/
theorem rootPathExpression_equalDepth_return (I : Input A)
    (u v : List (PairedStep I)) (r : Coord A)
    (hlen : u.length = v.length)
    (hreturn : pairedValue I u - pairedValue I v ∈ returnCarrier I) :
    rootPathExpression I u r - rootPathExpression I v r ∈ returnCarrier I := by
  rw [rootPathExpression_equalDepth_difference I u v r hlen]
  exact hreturn

/-- Replacing the spanning paths by any other paths whose evaluated root
expressions are return-related changes every edge equation by a return. -/
theorem rootEdgeResidual_changePaths_return (I : Input A)
    (toRoot₁ toRoot₂ : A × A → List (PairedStep I))
    (r : Coord A) (e : PairedStep I)
    (ht : rootPathExpression I (toRoot₂ (pairedTarget I e)) r -
      rootPathExpression I (toRoot₁ (pairedTarget I e)) r ∈ returnCarrier I)
    (hs : rootPathExpression I (toRoot₂ (pairedSource I e)) r -
      rootPathExpression I (toRoot₁ (pairedSource I e)) r ∈ returnCarrier I) :
    rootEdgeResidual I toRoot₂ r e -
      rootEdgeResidual I toRoot₁ r e ∈ returnCarrier I := by
  have hact := act_return_mem I ht
  have hsub := (returnCarrier I).sub_mem hact hs
  have heq : rootEdgeResidual I toRoot₂ r e -
      rootEdgeResidual I toRoot₁ r e =
      act I (rootPathExpression I (toRoot₂ (pairedTarget I e)) r -
        rootPathExpression I (toRoot₁ (pairedTarget I e)) r) -
      (rootPathExpression I (toRoot₂ (pairedSource I e)) r -
        rootPathExpression I (toRoot₁ (pairedSource I e)) r) := by
    unfold rootEdgeResidual
    rw [act_sub]
    abel
  rw [heq]
  exact hsub

/-- The result of component classification is invariant under any verified
return-related change of spanning paths.  In particular it is not a Boolean
property of an arbitrary BFS or DFS ordering. -/
theorem rootEquations_changePaths_return_iff (I : Input A)
    (C : Set (A × A))
    (toRoot₁ toRoot₂ : A × A → List (PairedStep I))
    (r : Coord A)
    (hpaths : ∀ s ∈ C,
      rootPathExpression I (toRoot₂ s) r -
        rootPathExpression I (toRoot₁ s) r ∈ returnCarrier I) :
    RootEquationsModuloReturn I C toRoot₁ r ↔
      RootEquationsModuloReturn I C toRoot₂ r := by
  constructor
  · intro h e he
    have hd := rootEdgeResidual_changePaths_return I toRoot₁ toRoot₂ r e
      (hpaths _ he.2) (hpaths _ he.1)
    have hs := (returnCarrier I).add_mem (h e he) hd
    have heq : rootEdgeResidual I toRoot₂ r e =
        rootEdgeResidual I toRoot₁ r e +
          (rootEdgeResidual I toRoot₂ r e - rootEdgeResidual I toRoot₁ r e) := by
      abel
    rw [heq]
    exact hs
  · intro h e he
    have hd := rootEdgeResidual_changePaths_return I toRoot₁ toRoot₂ r e
      (hpaths _ he.2) (hpaths _ he.1)
    have hs := (returnCarrier I).sub_mem (h e he) hd
    convert hs using 1 <;> abel

/-- A source-derived equal-depth return comparison at each component vertex
is enough to prove that the chosen spanning forest does not affect the affine
classification. -/
theorem rootEquations_equalDepthPaths_iff (I : Input A)
    (C : Set (A × A))
    (toRoot₁ toRoot₂ : A × A → List (PairedStep I))
    (r : Coord A)
    (hlen : ∀ s ∈ C, (toRoot₁ s).length = (toRoot₂ s).length)
    (hreturn : ∀ s ∈ C,
      pairedValue I (toRoot₂ s) - pairedValue I (toRoot₁ s) ∈ returnCarrier I) :
    RootEquationsModuloReturn I C toRoot₁ r ↔
      RootEquationsModuloReturn I C toRoot₂ r := by
  apply rootEquations_changePaths_return_iff I C toRoot₁ toRoot₂ r
  intro s hs
  exact rootPathExpression_equalDepth_return I (toRoot₂ s) (toRoot₁ s) r
    (hlen s hs).symm (hreturn s hs)

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Source-derived return-word phases

A phase address is a word of a finite candidate return-word collection and an
actual offset in that word.  Neither the phase alphabet nor its incidence action
is an independent computational input.  The only remaining arithmetic state is
`Coord A`.  Factorization is a finite search against the *actual* substituted
word, not a certificate field stating that factorization succeeded.
-/

abbrev ReturnPhase (R : List (List A)) :=
  Σ r : Fin R.length, Fin (R.get r).length

def phaseLetter (R : List (List A)) (p : ReturnPhase R) : A :=
  (R.get p.1).get p.2

/-- All addresses of a finite return-word collection, including their offsets. -/
def phaseAddresses (R : List (List A)) : List (ReturnPhase R) :=
  (List.finRange R.length).flatMap fun r =>
    (List.finRange (R.get r).length).map fun o => ⟨r, o⟩

/-- Expanding a candidate factorization retains its complete word/offset
 genealogy. Its projection is the concatenation of the candidate words. -/
def expandReturnFactors (R : List (List A))
    (fs : List (Fin R.length)) : List (ReturnPhase R) :=
  fs.flatMap fun r =>
    (List.finRange (R.get r).length).map fun o => ⟨r, o⟩

/-- A finite candidate factorization is correct precisely when it reconstructs
 the substitution image, in order, letter for letter. -/
def IsReturnFactorization (I : Input A) (R : List (List A))
    (r : Fin R.length) (fs : List (Fin R.length)) : Prop :=
  fs.flatMap (R.get ·) = Foundations.WordSubstitution.substituteWord I.substitution (R.get r)

/-- Bounded search uses the image length itself as a bound on nonempty factors.
The candidate generator is intentionally a kitchen-sink-style exhaustive
starting point; its result is checked by the defining word equality. -/
def factorCandidates (R : List (List A)) :
    ℕ → List (List (Fin R.length))
  | 0 => [[]]
  | n + 1 => [] :: (List.finRange R.length).flatMap (fun r =>
      (factorCandidates R n).map (List.cons r))

/-! The executable factorizer searches by source-prefix rather than materializing
all candidate lists.  The fuel is the target length; every nonempty matching
block removes a strict prefix, so this has the same exact word-equality
criterion as `findReturnFactors?` while avoiding the exponential candidate tree. -/
def factorSearch (R : List (List A)) (word : List A) : ℕ →
    Option (List (Fin R.length))
  | 0 => if word = [] then some [] else none
  | fuel + 1 =>
      if word = [] then some [] else
        (List.finRange R.length).findSome? (fun r =>
          let block := R.get r
          if block.length ≤ word.length ∧ word.take block.length = block then
            (factorSearch R (word.drop block.length) fuel).map (List.cons r)
          else none)

def findReturnFactors? (I : Input A) (R : List (List A))
    (r : Fin R.length) : Option (List (Fin R.length)) :=
  let word := Foundations.WordSubstitution.substituteWord I.substitution (R.get r)
  factorSearch R word word.length

/-- Prefix lengths in an actual substituted return word determine the cut
positions in the expanded phase word. No independently specified phase image
or offset transport is involved. -/
def phaseCut (I : Input A) (R : List (List A))
    (p : ReturnPhase R) : ℕ :=
  (Foundations.WordSubstitution.substituteWord I.substitution ((R.get p.1).take p.2)).length

/-- The phase image is the exact contiguous block assigned to the given
letter occurrence within the substituted return word. Failure to factor the
return word remains `none`. -/
def phaseImage? (I : Input A) (R : List (List A))
    (p : ReturnPhase R) : Option (List (ReturnPhase R)) :=
  (findReturnFactors? I R p.1).map fun fs =>
    ((expandReturnFactors R fs).drop (phaseCut I R p)).take
      (I.substitution (phaseLetter R p)).length

/-- A phase transition is an occurrence in its *derived* image. The underlying
source substitution determines the projected letter edge and its Q-native
digit; an unrelated transition system is not supplied. -/
structure PhaseEdge (I : Input A) (R : List (List A)) where
  source : ReturnPhase R
  image : List (ReturnPhase R)
  image_eq : phaseImage? I R source = some image
  position : Fin image.length
  position_bound : position.val <
    (I.substitution (phaseLetter R source)).length
  projected_letter : phaseLetter R (image.get position) =
    (I.substitution (phaseLetter R source)).get
      ⟨position.val, position_bound⟩

def PhaseEdge.target (I : Input A) (R : List (List A))
    (e : PhaseEdge I R) : ReturnPhase R := e.image.get e.position

def PhaseEdge.projectedSource (I : Input A) (R : List (List A))
    (e : PhaseEdge I R) : A := phaseLetter R e.source

def PhaseEdge.projectedTarget (I : Input A) (R : List (List A))
    (e : PhaseEdge I R) : A := phaseLetter R (e.target I R)

/-- Construct a phase edge only when the derived image, its actual
occurrence bound, and its projected letter all check. The returned proof is a
record of these concrete checks, not a supplied image or path witness. -/
def phaseEdgeAt? (I : Input A) (R : List (List A))
    (p : ReturnPhase R) (n : ℕ) :
    Option {e : PhaseEdge I R // e.source = p} :=
  match himage : phaseImage? I R p with
  | none => none
  | some es =>
    if hn : n < es.length then
      if hb : n < (I.substitution (phaseLetter R p)).length then
        if hl : phaseLetter R (es.get ⟨n, hn⟩) =
            (I.substitution (phaseLetter R p)).get ⟨n, hb⟩ then
          some ⟨⟨p, es, himage, ⟨n, hn⟩, hb, hl⟩, rfl⟩
        else none
      else none
    else none

/-- A paired phase/contact state retains both return-word offsets and the
exact Q-native contact coordinate. Bare endpoints are only its projection. -/
structure PhaseContact (I : Input A) (R : List (List A)) where
  left : ReturnPhase R
  right : ReturnPhase R
  contact : Coord A

def PhaseContact.endpoints (I : Input A) (R : List (List A))
    (s : PhaseContact I R) : A × A :=
  (phaseLetter R s.left, phaseLetter R s.right)

/-- Every lifted edge retains its actual pair of phase occurrences and the
exact contact recurrence; its label is calculated from their two prefix words. -/
structure PhaseContactStep (I : Input A) (R : List (List A)) where
  source : PhaseContact I R
  left : PhaseEdge I R
  right : PhaseEdge I R
  left_source : left.source = source.left
  right_source : right.source = source.right

/-- Both occurrence positions are selected from the same derived phase
images. A nonexistent or incompatible phase transition returns `none`. -/
def phaseContactStepAt? (I : Input A) (R : List (List A))
    (s : PhaseContact I R) (li ri : ℕ) : Option (PhaseContactStep I R) :=
  match phaseEdgeAt? I R s.left li, phaseEdgeAt? I R s.right ri with
  | some l, some r => some ⟨s, l.1, r.1, l.2, r.2⟩
  | _, _ => none

/-- Finite outgoing lifted transitions are constructed from actual projected
substitution-image positions. Completeness of the phase genealogy is a
separate theorem about the chosen return-word set. -/
def phaseContactOutgoing (I : Input A) (R : List (List A))
    (s : PhaseContact I R) : List (PhaseContactStep I R) :=
  ((List.range (I.substitution (phaseLetter R s.left)).length).flatMap fun li =>
    ((List.range (I.substitution (phaseLetter R s.right)).length).filterMap fun ri =>
      phaseContactStepAt? I R s li ri))

def PhaseContactStep.digit (I : Input A) (R : List (List A))
    (e : PhaseContactStep I R) : Coord A :=
  word ((I.substitution (e.left.projectedSource I R)).take e.left.position.val) -
  word ((I.substitution (e.right.projectedSource I R)).take e.right.position.val)

def PhaseContactStep.target (I : Input A) (R : List (List A))
    (e : PhaseContactStep I R) : PhaseContact I R :=
  ⟨e.left.target I R, e.right.target I R,
    e.digit I R + act I e.source.contact⟩

/-- The phase image selects an actual substitution occurrence; the projection
of a lifted step has precisely the source and target of that occurrence. -/
def PhaseContactStep.projected (I : Input A) (R : List (List A))
    (e : PhaseContactStep I R) : PairedStep I :=
  (⟨e.left.projectedSource I R,
      ⟨e.left.position.val, e.left.position_bound⟩⟩,
   ⟨e.right.projectedSource I R,
      ⟨e.right.position.val, e.right.position_bound⟩⟩)

theorem PhaseContactStep.projected_source (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) :
    pairedSource I (e.projected I R) = e.source.endpoints I R := by
  simp only [PhaseContactStep.projected, pairedSource,
    PhaseContact.endpoints, PhaseEdge.projectedSource]
  rw [e.left_source, e.right_source]

theorem PhaseContactStep.projected_target (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) :
    pairedTarget I (e.projected I R) = (e.target I R).endpoints I R := by
  apply Prod.ext
  · exact e.left.projected_letter.symm
  · exact e.right.projected_letter.symm

theorem PhaseContactStep.projected_digit (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) :
    pairedDigit I (e.projected I R) = e.digit I R := by
  rfl

/-- The complete arithmetic contact travels through a phase edge by the
same source-derived rational incidence action. -/
theorem PhaseContactStep.contact_recurrence (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) :
    (e.target I R).contact =
      pairedDigit I (e.projected I R) + act I e.source.contact := by
  rw [e.projected_digit]
  rfl


/-! ## Exact transport of phase histories

The finite phase genealogy refines, rather than replaces, the original paired
substitution graph.  The following induction is independent of the return-word
family and does not require an assumption about infinite history completion.
-/

inductive PhaseContactLegal (I : Input A) (R : List (List A)) :
    PhaseContact I R → List (PhaseContactStep I R) → PhaseContact I R → Prop
  | nil (s : PhaseContact I R) : PhaseContactLegal I R s [] s
  | cons (e : PhaseContactStep I R) {es : List (PhaseContactStep I R)}
      {t : PhaseContact I R}
      (h : PhaseContactLegal I R (e.target I R) es t) :
      PhaseContactLegal I R e.source (e :: es) t

/-- Every legal phase history projects to an actual legal paired history.
This is a proof of genealogy compatibility, not a claim that every bare path
has a phase lift. -/
theorem PhaseContactLegal.projected (I : Input A) (R : List (List A))
    {s t : PhaseContact I R} {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es t) :
    PairedLegal I (s.endpoints I R) (es.map (PhaseContactStep.projected I R))
      (t.endpoints I R) := by
  induction h with
  | nil s => exact PairedLegal.nil (s.endpoints I R)
  | @cons e es t h ih =>
      have htail :
          PairedLegal I ((e.target I R).endpoints I R)
            (es.map (PhaseContactStep.projected I R)) (t.endpoints I R) := by
        simpa only [PhaseContactStep.projected_target] using ih
      have htail' :
          PairedLegal I (pairedTarget I (e.projected I R))
            (es.map (PhaseContactStep.projected I R)) (t.endpoints I R) := by
        simpa only [PhaseContactStep.projected_target] using htail
      have hcons := PairedLegal.cons (e.projected I R) htail'
      simpa only [List.map_cons, PhaseContactStep.projected_source] using hcons

/-- Projection does not discard the Q-native label of any phase edge. -/
theorem phaseContact_step_label (I : Input A) (R : List (List A))
    (e : PhaseContactStep I R) :
    (e.target I R).contact - act I e.source.contact =
      pairedDigit I (e.projected I R) := by
  rw [e.contact_recurrence]
  abel

/-- In particular a phase edge with contact zero can only reach contact zero
when its actual paired Q-native prefix displacement vanishes. Endpoint
coincidence alone is not enough. -/
theorem phaseContact_zero_to_zero (I : Input A) (R : List (List A))
    (e : PhaseContactStep I R)
    (hs : e.source.contact = 0)
    (ht : (e.target I R).contact = 0) :
    pairedDigit I (e.projected I R) = 0 := by
  have h := phaseContact_step_label I R e
  rw [hs, act_zero, ht, sub_zero] at h
  exact h.symm

/-- Time-ordered affine labels: the first transition acts first, so its
contribution is shifted once for every later transition.  This is intentionally
different from the backwards-address `pairedValue` fold. -/
def phaseHistoryValue (I : Input A) (R : List (List A)) :
    List (PhaseContactStep I R) → Coord A
  | [] => 0
  | e :: es => phaseHistoryValue I R es +
      iterate I es.length (e.digit I R)

/-- The rational incidence action commutes with its own iterates. -/
theorem iterate_act_right (I : Input A) (n : ℕ) (x : Coord A) :
    iterate I n (act I x) = iterate I (n + 1) x := by
  calc
    iterate I n (act I x) = iterate I n (iterate I 1 x) := rfl
    _ = iterate I (n + 1) x := iterate_comp I n 1 x

/-- Exact forward affine transport on *every* legal lifted phase history.
No recurrent classification, stationary measure, or infinite limit is needed. -/
theorem PhaseContactLegal.contact_formula (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es t) :
    t.contact = phaseHistoryValue I R es + iterate I es.length s.contact := by
  induction h with
  | nil s =>
      simp [phaseHistoryValue, iterate]
  | @cons e es t h ih =>
      rw [ih, PhaseContactStep.contact_recurrence]
      simp only [phaseHistoryValue, List.length_cons]
      rw [iterate_add, iterate_act_right]
      rw [PhaseContactStep.projected_digit]
      abel

/-- A closed phase history has a verified affine period in rational
coordinates; no endpoint-only cycle is mistaken for a phase/contact cycle. -/
theorem PhaseContactLegal.closed_period (I : Input A)
    (R : List (List A)) {s : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es s) :
    phaseHistoryValue I R es =
      s.contact - iterate I es.length s.contact := by
  have hc := h.contact_formula I R
  calc
    phaseHistoryValue I R es =
        (phaseHistoryValue I R es + iterate I es.length s.contact) -
          iterate I es.length s.contact := by abel
    _ = s.contact - iterate I es.length s.contact := by rw [← hc]


/-! ## Forward return-phase labels and the original paired-address cocycle

The source-generated return-phase lift evolves contact forward in substitution
 time, whereas `pairedValue` reads a finite address from its head.  Reversing
 the actual occurrence history identifies these conventions exactly.  In
 particular, the phase lift introduces no independent arithmetic cocycle.
-/

/-- The forward chronological reading of actual paired occurrence digits. -/
def pairedForwardValue (I : Input A) : List (PairedStep I) → Coord A
  | [] => 0
  | e :: es => pairedForwardValue I es +
      iterate I es.length (pairedDigit I e)

/-- Forward contact is precisely the existing backward address evaluated on
 the reversed occurrence history.  The reversal is essential: no commutation
 of the digit order is assumed. -/
theorem pairedForwardValue_reverse (I : Input A)
    (es : List (PairedStep I)) :
    pairedForwardValue I es = pairedValue I es.reverse := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      rw [List.reverse_cons, pairedValue_append]
      simp only [List.length_reverse]
      have hsingle : pairedValue I [e] = pairedDigit I e := by
        simp [pairedValue, act_zero]
      rw [hsingle, ← ih]
      rfl

/-- Each phase edge carries the digit of its actual projected pair, so the
 complete forward phase sum is definitionally determined by the original
 source-derived paired transitions. -/
theorem phaseHistoryValue_projected (I : Input A) (R : List (List A))
    (es : List (PhaseContactStep I R)) :
    phaseHistoryValue I R es =
      pairedForwardValue I (es.map (PhaseContactStep.projected I R)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [phaseHistoryValue, pairedForwardValue,
        List.map_cons, List.length_map]
      rw [ih, e.projected_digit]

/-- This is the exact convention bridge used when transporting the Ravel
 forward affine classifier into BK's existing Q-native address theory. -/
theorem phaseHistoryValue_projected_reverse (I : Input A)
    (R : List (List A)) (es : List (PhaseContactStep I R)) :
    phaseHistoryValue I R es =
      pairedValue I (es.map (PhaseContactStep.projected I R)).reverse := by
  calc
    phaseHistoryValue I R es =
        pairedForwardValue I (es.map (PhaseContactStep.projected I R)) :=
      phaseHistoryValue_projected I R es
    _ = pairedValue I (es.map (PhaseContactStep.projected I R)).reverse :=
      pairedForwardValue_reverse I _

/-- Complete phase contact, including nonzero initial contact, is transported
 through the *same* paired-address cocycle rather than a second realization. -/
theorem PhaseContactLegal.source_address_formula (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es t) :
    t.contact =
      pairedValue I (es.map (PhaseContactStep.projected I R)).reverse +
        iterate I es.length s.contact := by
  calc
    t.contact = phaseHistoryValue I R es + iterate I es.length s.contact :=
      h.contact_formula I R
    _ = pairedValue I (es.map (PhaseContactStep.projected I R)).reverse +
          iterate I es.length s.contact := by
      rw [phaseHistoryValue_projected_reverse]

/-- For a closed *phase/contact* history the resulting exact affine period
 belongs to the original source-generated address system. An endpoint-only
 cycle cannot be substituted for this hypothesis. -/
theorem PhaseContactLegal.source_address_closed_period (I : Input A)
    (R : List (List A)) {s : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es s) :
    pairedValue I (es.map (PhaseContactStep.projected I R)).reverse =
      s.contact - iterate I es.length s.contact := by
  calc
    pairedValue I (es.map (PhaseContactStep.projected I R)).reverse =
        phaseHistoryValue I R es :=
      (phaseHistoryValue_projected_reverse I R es).symm
    _ = s.contact - iterate I es.length s.contact :=
      h.closed_period I R


/-- Concatenating chronological histories shifts the *earlier* displacement
 by the length of the later history. This is the forward counterpart of
 `pairedValue_append`, derived from it rather than postulated separately. -/
theorem pairedForwardValue_append (I : Input A)
    (u v : List (PairedStep I)) :
    pairedForwardValue I (u ++ v) =
      pairedForwardValue I v + iterate I v.length (pairedForwardValue I u) := by
  calc
    pairedForwardValue I (u ++ v) = pairedValue I (u ++ v).reverse :=
      pairedForwardValue_reverse I _
    _ = pairedValue I (v.reverse ++ u.reverse) := by
      rw [List.reverse_append]
    _ = pairedValue I v.reverse +
          iterate I v.reverse.length (pairedValue I u.reverse) :=
      pairedValue_append I _ _
    _ = pairedForwardValue I v + iterate I v.length (pairedForwardValue I u) := by
      rw [← pairedForwardValue_reverse I v,
        ← pairedForwardValue_reverse I u, List.length_reverse]

/-- The same chronological concatenation law holds in the phase genealogy:
 the phase layer has neither a new time orientation nor a new cocycle. -/
theorem phaseHistoryValue_append (I : Input A) (R : List (List A))
    (u v : List (PhaseContactStep I R)) :
    phaseHistoryValue I R (u ++ v) =
      phaseHistoryValue I R v +
        iterate I v.length (phaseHistoryValue I R u) := by
  calc
    phaseHistoryValue I R (u ++ v) =
        pairedForwardValue I ((u ++ v).map (PhaseContactStep.projected I R)) :=
      phaseHistoryValue_projected I R _
    _ = pairedForwardValue I
          ((u.map (PhaseContactStep.projected I R)) ++
            (v.map (PhaseContactStep.projected I R))) := by
      rw [List.map_append]
    _ = pairedForwardValue I (v.map (PhaseContactStep.projected I R)) +
          iterate I (v.map (PhaseContactStep.projected I R)).length
            (pairedForwardValue I (u.map (PhaseContactStep.projected I R))) :=
      pairedForwardValue_append I _ _
    _ = phaseHistoryValue I R v +
          iterate I v.length (phaseHistoryValue I R u) := by
      rw [List.length_map, ← phaseHistoryValue_projected I R v,
        ← phaseHistoryValue_projected I R u]


/-- If the actual source-derived phase digits lie in the return carrier, their
 chronological affine sum does too. This statement retains every incidence
 iterate; it is not the rational span of the returns. -/
theorem phaseHistoryValue_return (I : Input A) (R : List (List A))
    (es : List (PhaseContactStep I R))
    (h : ∀ e ∈ es, e.digit I R ∈ returnCarrier I) :
    phaseHistoryValue I R es ∈ returnCarrier I := by
  induction es with
  | nil =>
      simpa [phaseHistoryValue] using (returnCarrier I).zero_mem
  | cons e es ih =>
      have he : e.digit I R ∈ returnCarrier I := h e (by simp)
      have ht : ∀ f ∈ es, f.digit I R ∈ returnCarrier I := by
        intro f hf
        exact h f (by simp [hf])
      change phaseHistoryValue I R es +
        iterate I es.length (e.digit I R) ∈ returnCarrier I
      exact (returnCarrier I).add_mem (ih ht)
        (iterate_return_mem I es.length he)

/-- Return congruence is preserved by any legal return-phase history whose
 actual projected occurrence digits are source-generated returns. No endpoint
 equality, saturation, or geometric coincidence is assumed. -/
theorem PhaseContactLegal.return_transport (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es t)
    (hs : s.contact ∈ returnCarrier I)
    (hd : ∀ e ∈ es, e.digit I R ∈ returnCarrier I) :
    t.contact ∈ returnCarrier I := by
  rw [h.contact_formula I R]
  exact (returnCarrier I).add_mem
    (phaseHistoryValue_return I R es hd)
    (iterate_return_mem I es.length hs)

/-- The same calculation keeps *relative* return classes when comparing two
 legal lifted histories with the same number of steps and return-related
 chronological digits. Their different nonzero initial contacts are retained. -/
theorem PhaseContactLegal.return_difference (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s₁ u t₁)
    (hv : PhaseContactLegal I R s₂ v t₂)
    (hlen : u.length = v.length)
    (hstart : s₁.contact - s₂.contact ∈ returnCarrier I)
    (hdigits : phaseHistoryValue I R u - phaseHistoryValue I R v ∈
      returnCarrier I) :
    t₁.contact - t₂.contact ∈ returnCarrier I := by
  rw [hu.contact_formula I R, hv.contact_formula I R, ← hlen]
  have htail := iterate_return_mem I u.length hstart
  rw [iterate_sub] at htail
  have hdecomp :
      (phaseHistoryValue I R u + iterate I u.length s₁.contact) -
        (phaseHistoryValue I R v + iterate I u.length s₂.contact) =
      (phaseHistoryValue I R u - phaseHistoryValue I R v) +
        (iterate I u.length s₁.contact - iterate I u.length s₂.contact) := by
    abel
  rw [hdecomp]
  exact (returnCarrier I).add_mem hdigits htail

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Canonical full-contact gauge and the projected frontier

The full return-phase lift retains its contact coordinate. Consequently its
*difference* edge cocycle is an exact affine coboundary before taking any
quotient. The nontrivial classification concerns what survives forgetting that
coordinate, and the two one-sided history projections; it cannot be obtained
by classifying the tautological full-state difference gauge as an obstruction.
This is the distinction made in the Ravel return-contact classifier between
component coboundaries and frontier projection ambiguity.
-/

/-- On the full source-generated phase/contact state the potential is the
actual stored rational contact, not an externally supplied root. -/
def phaseContactPotential (I : Input A) (R : List (List A))
    (s : PhaseContact I R) : Coord A := s.contact

/-- Every actual phase transition satisfies its full-contact affine equation
*exactly*. Its image in the return quotient consequently vanishes as well. -/
theorem PhaseContactStep.canonical_gauge (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) :
    e.digit I R + act I (phaseContactPotential I R e.source) -
      phaseContactPotential I R (e.target I R) = 0 := by
  change e.digit I R + act I e.source.contact - (e.target I R).contact = 0
  rw [e.contact_recurrence]
  rw [e.projected_digit]
  abel

/-- The full-state contact potential is an exact solution on *any* selected
component; restricting the graph cannot produce a difference-cocycle
obstruction when contact is retained as part of the vertex. -/
theorem phaseContact_fullGauge (I : Input A) (R : List (List A))
    (C : Set (PhaseContact I R)) :
    ∀ e : PhaseContactStep I R,
      e.source ∈ C → e.target I R ∈ C →
      e.digit I R + act I (phaseContactPotential I R e.source) -
        phaseContactPotential I R (e.target I R) = 0 := by
  intro e _ _
  exact e.canonical_gauge I R

/-- Equal-length histories with identical full phase/contact endpoints have
identical chronological difference labels. In particular there is no hidden
nonzero *difference* period in a full-state equal-time return. -/
theorem PhaseContactLegal.equalTime_forwardValue (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s u t)
    (hv : PhaseContactLegal I R s v t)
    (hlen : u.length = v.length) :
    phaseHistoryValue I R u = phaseHistoryValue I R v := by
  have h₁ := hu.contact_formula I R
  have h₂ := hv.contact_formula I R
  rw [hlen] at h₁
  rw [h₂] at h₁
  exact add_right_cancel h₁.symm

/-- On the original source-derived paired addresses the same equality is
obtained by reversal, rather than silently switching cocycle conventions. -/
theorem PhaseContactLegal.equalTime_projectedValue (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s u t)
    (hv : PhaseContactLegal I R s v t)
    (hlen : u.length = v.length) :
    pairedValue I (u.map (PhaseContactStep.projected I R)).reverse =
      pairedValue I (v.map (PhaseContactStep.projected I R)).reverse := by
  rw [← phaseHistoryValue_projected_reverse I R u,
    ← phaseHistoryValue_projected_reverse I R v]
  exact hu.equalTime_forwardValue I R hv hlen

/-- Retain left and right labels separately, as in the Ravel classifier.
The difference of these exact labels is the unique existing phase cocycle. -/
def phaseLeftForwardValue (I : Input A) (R : List (List A))
    (es : List (PhaseContactStep I R)) : Coord A :=
  pairedLeftValue I (es.map (PhaseContactStep.projected I R)).reverse

def phaseRightForwardValue (I : Input A) (R : List (List A))
    (es : List (PhaseContactStep I R)) : Coord A :=
  pairedRightValue I (es.map (PhaseContactStep.projected I R)).reverse

theorem phaseHistoryValue_left_sub_right (I : Input A)
    (R : List (List A)) (es : List (PhaseContactStep I R)) :
    phaseHistoryValue I R es =
      phaseLeftForwardValue I R es - phaseRightForwardValue I R es := by
  rw [phaseHistoryValue_projected_reverse]
  exact pairedValue_left_sub_right I _

/-- Difference-label uniqueness does not imply one-sided uniqueness: two
histories may have matching *nonzero* left and right ambiguities. -/
theorem PhaseContactLegal.equalTime_frontier_balance (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s u t)
    (hv : PhaseContactLegal I R s v t)
    (hlen : u.length = v.length) :
    phaseLeftForwardValue I R u - phaseLeftForwardValue I R v =
      phaseRightForwardValue I R u - phaseRightForwardValue I R v := by
  have heq := hu.equalTime_forwardValue I R hv hlen
  simp only [phaseHistoryValue_left_sub_right] at heq
  have h : (phaseLeftForwardValue I R u - phaseLeftForwardValue I R v) -
      (phaseRightForwardValue I R u - phaseRightForwardValue I R v) = 0 := by
    calc
      _ = (phaseLeftForwardValue I R u - phaseRightForwardValue I R u) -
          (phaseLeftForwardValue I R v - phaseRightForwardValue I R v) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  exact sub_eq_zero.mp h

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Parent-to-child orientation of return/contact histories

A phase/contact edge represents one occurrence of a child phase inside the substituted
parent phase.  The mathematical chronology therefore runs from parent to child.  The
lemmas in this section fix that orientation explicitly so that recurrence, first-entry,
and affine-cocycle statements are all expressed on the same directed histories; reversing
only the arithmetic fold would not preserve those histories.
-/

/-- An actual BK phase transition has its source phase as the parent and its
target as the child, so its defining source equation is the Ravel parent-image
equation after exchanging the graph-edge endpoints. -/
theorem PhaseContactStep.parent_image_left (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) :
    phaseImage? I R e.source.left = some e.left.image ∧
      e.left.image.get e.left.position = (e.target I R).left := by
  constructor
  · rw [← e.left_source]
    exact e.left.image_eq
  · rfl

theorem PhaseContactStep.parent_image_right (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) :
    phaseImage? I R e.source.right = some e.right.image ∧
      e.right.image.get e.right.position = (e.target I R).right := by
  constructor
  · rw [← e.right_source]
    exact e.right.image_eq
  · rfl

/-- A chronological Ravel parent-history is the reverse of a BK
parent-to-child genealogy, with the same actual occurrence edges. -/
def PhaseContactParentLegal (I : Input A) (R : List (List A))
    (child : PhaseContact I R)
    (es : List (PhaseContactStep I R))
    (parent : PhaseContact I R) : Prop :=
  PhaseContactLegal I R parent es.reverse child

/-- The parent-oriented history retains the complete contact state. -/
theorem PhaseContactParentLegal.contact_formula (I : Input A)
    (R : List (List A)) {child parent : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactParentLegal I R child es parent) :
    child.contact = phaseHistoryValue I R es.reverse +
      iterate I es.length parent.contact := by
  have hf := PhaseContactLegal.contact_formula I R h
  simpa only [List.length_reverse] using hf

/-- Parent-history projection reverses only the transition order; it does not
swap left and right labels or replace the full contact by an endpoint pair. -/
theorem PhaseContactParentLegal.projected (I : Input A)
    (R : List (List A)) {child parent : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactParentLegal I R child es parent) :
    PairedLegal I (parent.endpoints I R)
      (es.reverse.map (PhaseContactStep.projected I R))
      (child.endpoints I R) := by
  exact PhaseContactLegal.projected I R h

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## What the return quotient can and cannot forget

The full-contact gauge is exact, but quotienting histories by the actual
source-generated return subgroup may identify different contacts. The precise
comparison is obtained by subtracting the two proven finite-history formulas.
No saturation or rational-span replacement is involved.
-/

/-- The exact discrepancy of the chronological labels is the target-contact
discrepancy minus the substituted initial-contact discrepancy. -/
theorem PhaseContactLegal.forward_difference_formula (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s₁ u t₁)
    (hv : PhaseContactLegal I R s₂ v t₂)
    (hlen : u.length = v.length) :
    phaseHistoryValue I R u - phaseHistoryValue I R v =
      (t₁.contact - t₂.contact) -
        iterate I u.length (s₁.contact - s₂.contact) := by
  have h₁ := hu.contact_formula I R
  have h₂ := hv.contact_formula I R
  rw [← hlen] at h₂
  rw [iterate_sub]
  rw [h₁, h₂]
  abel

/-- If both ends are related by actual source returns, then the difference of
complete chronological labels is a return. This uses only the subgroup and its
proved incidence stability, not an integral-coordinate approximation. -/
theorem PhaseContactLegal.forward_difference_return (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s₁ u t₁)
    (hv : PhaseContactLegal I R s₂ v t₂)
    (hlen : u.length = v.length)
    (hs : s₁.contact - s₂.contact ∈ returnCarrier I)
    (ht : t₁.contact - t₂.contact ∈ returnCarrier I) :
    phaseHistoryValue I R u - phaseHistoryValue I R v ∈ returnCarrier I := by
  rw [hu.forward_difference_formula I R hv hlen]
  exact (returnCarrier I).sub_mem ht (iterate_return_mem I u.length hs)

/-- Equal-time return to the same full state makes the two individual
frontier ambiguities equal. Consequently either one vanishes exactly iff the
other does; triviality of their *difference* alone does not make them vanish. -/
theorem PhaseContactLegal.equalTime_left_iff_right (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s u t)
    (hv : PhaseContactLegal I R s v t)
    (hlen : u.length = v.length) :
    phaseLeftForwardValue I R u = phaseLeftForwardValue I R v ↔
      phaseRightForwardValue I R u = phaseRightForwardValue I R v := by
  have h := hu.equalTime_frontier_balance I R hv hlen
  constructor
  · intro hl
    apply sub_eq_zero.mp
    rw [sub_eq_zero.mpr hl] at h
    exact h.symm
  · intro hr
    apply sub_eq_zero.mp
    rw [sub_eq_zero.mpr hr] at h
    exact h

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Source-derived rebasing of phase/contact genealogy

The legal phase edges are determined by return-word offsets and actual
substitution occurrences, not by the chosen initial contact coordinate.
The contact coordinate is transported by the same rational incidence action.
This is a finite-history theorem; it asserts neither a new recurrent state nor
any identification of a projected history with geometric coincidence.
-/

/-- Change only the rational contact coordinate of an actual phase/contact
state, retaining both source-generated return-word offsets. -/
def PhaseContact.rebase (I : Input A) (R : List (List A))
    (s : PhaseContact I R) (x : Coord A) : PhaseContact I R :=
  ⟨s.left, s.right, x⟩

/-- Rebase an actual phase transition without selecting new phase occurrences.
The two edge-source certificates remain valid because the phases are fixed. -/
def PhaseContactStep.rebase (I : Input A) (R : List (List A))
    (e : PhaseContactStep I R) (x : Coord A) : PhaseContactStep I R :=
  ⟨e.source.rebase I R x, e.left, e.right, e.left_source, e.right_source⟩

/-- Rebasing leaves the source-generated symbolic transition unchanged. -/
theorem PhaseContactStep.rebase_projected (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) (x : Coord A) :
    (e.rebase I R x).projected I R = e.projected I R := by
  rfl

/-- The rebased successor retains the original two return phases. -/
theorem PhaseContactStep.rebase_target_left (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) (x : Coord A) :
    ((e.rebase I R x).target I R).left = (e.target I R).left := by
  rfl

theorem PhaseContactStep.rebase_target_right (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) (x : Coord A) :
    ((e.rebase I R x).target I R).right = (e.target I R).right := by
  rfl

/-- The exact change in contact after one rebased transition is the incidence
image of the change in its starting contact. -/
theorem PhaseContactStep.rebase_contact (I : Input A)
    (R : List (List A)) (e : PhaseContactStep I R) (x : Coord A) :
    ((e.rebase I R x).target I R).contact - (e.target I R).contact =
      act I (x - e.source.contact) := by
  change e.digit I R + act I x -
      (e.digit I R + act I e.source.contact) =
        act I (x - e.source.contact)
  rw [act_sub]
  abel

/-- Rebase a full legal history at any rational contact, retaining its entire
projected occurrence word and the two terminal phases. The proof is induction
on the existing legal history, not a fresh bounded path search. -/
theorem PhaseContactLegal.rebase (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es t) (x : Coord A) :
    ∃ (es' : List (PhaseContactStep I R)) (t' : PhaseContact I R),
      PhaseContactLegal I R (s.rebase I R x) es' t' ∧
      es'.map (PhaseContactStep.projected I R) =
        es.map (PhaseContactStep.projected I R) ∧
      t'.left = t.left ∧ t'.right = t.right := by
  induction h generalizing x with
  | nil s =>
      exact ⟨[], s.rebase I R x, PhaseContactLegal.nil _, rfl, rfl, rfl⟩
  | @cons e es t h ih =>
      let e' := e.rebase I R x
      obtain ⟨es', t', ht, hp, hl, hr⟩ := ih ((e'.target I R).contact)
      refine ⟨e' :: es', t', ?_, ?_, hl, hr⟩
      · exact PhaseContactLegal.cons e' ht
      · simpa [e', PhaseContactStep.rebase_projected] using
          congrArg (fun z => e.projected I R :: z) hp

/-- No new arithmetic address is introduced by rebasing. The exact terminal
change is the derived iterate of the initial contact change. -/
theorem PhaseContactLegal.rebase_terminal_contact (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {es es' : List (PhaseContactStep I R)} {t' : PhaseContact I R}
    (h : PhaseContactLegal I R s es t) (x : Coord A)
    (h' : PhaseContactLegal I R (s.rebase I R x) es' t')
    (hp : es'.map (PhaseContactStep.projected I R) =
      es.map (PhaseContactStep.projected I R)) :
    t'.contact - t.contact = iterate I es.length (x - s.contact) := by
  have hlen : es'.length = es.length := by
    have := congrArg List.length hp
    simpa only [List.length_map] using this
  have hv : phaseHistoryValue I R es' = phaseHistoryValue I R es := by
    rw [phaseHistoryValue_projected_reverse I R es',
      phaseHistoryValue_projected_reverse I R es, hp]
  have hs := h.contact_formula I R
  have ht := h'.contact_formula I R
  rw [hlen, hv] at ht
  rw [ht, hs, iterate_sub]
  simp only [PhaseContact.rebase]
  abel

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Contact comparison over one source-generated phase genealogy

The phase genealogy and its projected occurrence word carry the digits. The
initial rational contact is a fibre coordinate: changing it changes the
terminal contact by the corresponding derived incidence iterate. This is an
exact statement, before passage to the source-generated return quotient.
-/

/-- Two complete legal phase histories with the same projected occurrence
word have the same chronological Q-native arithmetic label. -/
theorem PhaseContactLegal.same_projection_label (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (_hu : PhaseContactLegal I R s₁ u t₁)
    (_hv : PhaseContactLegal I R s₂ v t₂)
    (hp : u.map (PhaseContactStep.projected I R) =
      v.map (PhaseContactStep.projected I R)) :
    phaseHistoryValue I R u = phaseHistoryValue I R v := by
  rw [phaseHistoryValue_projected_reverse I R u,
    phaseHistoryValue_projected_reverse I R v, hp]

/-- The terminal difference between any two lifts of one projected occurrence
word is exactly the substituted difference of their initial rational contacts.
No backward division or surjectivity of the incidence map is needed. -/
theorem PhaseContactLegal.same_projection_contact (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s₁ u t₁)
    (hv : PhaseContactLegal I R s₂ v t₂)
    (hp : u.map (PhaseContactStep.projected I R) =
      v.map (PhaseContactStep.projected I R)) :
    t₁.contact - t₂.contact =
      iterate I u.length (s₁.contact - s₂.contact) := by
  have hlen : u.length = v.length := by
    have h := congrArg List.length hp
    simpa only [List.length_map] using h
  have hvalue := hu.same_projection_label I R hv hp
  have h₁ := hu.contact_formula I R
  have h₂ := hv.contact_formula I R
  rw [← hlen, ← hvalue] at h₂
  rw [h₁, h₂, iterate_sub]
  abel

/-- Return-equivalent initial contacts remain return-equivalent at the end of
one projected genealogy. The carrier is the actual source-generated subgroup
of the rational coordinates, not its rational span. -/
theorem PhaseContactLegal.same_projection_return (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s₁ u t₁)
    (hv : PhaseContactLegal I R s₂ v t₂)
    (hp : u.map (PhaseContactStep.projected I R) =
      v.map (PhaseContactStep.projected I R))
    (hs : s₁.contact - s₂.contact ∈ returnCarrier I) :
    t₁.contact - t₂.contact ∈ returnCarrier I := by
  rw [hu.same_projection_contact I R hv hp]
  exact iterate_return_mem I u.length hs

/-- Exact uniqueness of the terminal rational contact above a fixed projected
history and a fixed initial contact. This does not assert uniqueness of its
return-word/offset phases. -/
theorem PhaseContactLegal.same_projection_contact_unique (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s₁ u t₁)
    (hv : PhaseContactLegal I R s₂ v t₂)
    (hp : u.map (PhaseContactStep.projected I R) =
      v.map (PhaseContactStep.projected I R))
    (hs : s₁.contact = s₂.contact) :
    t₁.contact = t₂.contact := by
  have h := hu.same_projection_contact I R hv hp
  rw [hs, sub_self, iterate_zero_vector] at h
  exact sub_eq_zero.mp h

/-- A full legal history can be re-based within an actual source-return class:
its projected word and two terminal phases are unchanged, and its new terminal
contact stays in the same source-generated return class. -/
theorem PhaseContactLegal.rebase_within_return (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es t) (x : Coord A)
    (hx : x - s.contact ∈ returnCarrier I) :
    ∃ (es' : List (PhaseContactStep I R)) (t' : PhaseContact I R),
      PhaseContactLegal I R (s.rebase I R x) es' t' ∧
      es'.map (PhaseContactStep.projected I R) =
        es.map (PhaseContactStep.projected I R) ∧
      t'.left = t.left ∧ t'.right = t.right ∧
      t'.contact - t.contact ∈ returnCarrier I := by
  obtain ⟨es', t', h', hp, hl, hr⟩ := h.rebase I R x
  refine ⟨es', t', h', hp, hl, hr, ?_⟩
  have hd := h.rebase_terminal_contact I R x h' hp
  rw [hd]
  exact iterate_return_mem I es.length hx

/-- The return-class statement does not require the paths to have the same
phase representatives, only their exact projected occurrence words. -/
theorem PhaseContactLegal.projection_return_class (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s₁ u t₁)
    (hv : PhaseContactLegal I R s₂ v t₂)
    (hp : u.map (PhaseContactStep.projected I R) =
      v.map (PhaseContactStep.projected I R)) :
    (s₁.contact - s₂.contact ∈ returnCarrier I →
      t₁.contact - t₂.contact ∈ returnCarrier I) := by
  intro hs
  exact hu.same_projection_return I R hv hp hs

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Zero-fibre reconstruction of complete phase histories

A phase genealogy is source-generated, whereas its rational contact is a
freely rebased fibre coordinate. The zero-contact lift is therefore a canonical
arithmetic representative for any already legal genealogy, without asserting
that an arbitrary bare endpoint path has a phase lift.
-/

/-- Every actual phase history admits a zero-contact lift of the same projected
occurrence word and the same two terminal phase addresses. Its terminal
contact is exactly the source-generated chronological digit sum. -/
theorem PhaseContactLegal.zero_fibre (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es t) :
    ∃ (es₀ : List (PhaseContactStep I R)) (t₀ : PhaseContact I R),
      PhaseContactLegal I R (s.rebase I R 0) es₀ t₀ ∧
      es₀.map (PhaseContactStep.projected I R) =
        es.map (PhaseContactStep.projected I R) ∧
      t₀.left = t.left ∧ t₀.right = t.right ∧
      t₀.contact = phaseHistoryValue I R es := by
  obtain ⟨es₀, t₀, h₀, hp, hl, hr⟩ := h.rebase I R 0
  have hv := h.same_projection_label I R h₀ hp.symm
  have hf := h₀.contact_formula I R
  have hzero : (s.rebase I R 0).contact = 0 := rfl
  rw [hzero, iterate_zero_vector, add_zero] at hf
  refine ⟨es₀, t₀, h₀, hp, hl, hr, ?_⟩
  exact hf.trans hv.symm

/-- Any legal lift is reconstructed from its zero-contact lift and its original
initial rational coordinate; no separate affine contact state is needed for
the symbolic component search. -/
theorem PhaseContactLegal.zero_fibre_reconstruction (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {es es₀ : List (PhaseContactStep I R)} {t₀ : PhaseContact I R}
    (h : PhaseContactLegal I R s es t)
    (h₀ : PhaseContactLegal I R (s.rebase I R 0) es₀ t₀)
    (hp : es₀.map (PhaseContactStep.projected I R) =
      es.map (PhaseContactStep.projected I R)) :
    t.contact = t₀.contact + iterate I es.length s.contact := by
  have hd := h.same_projection_contact I R h₀ hp.symm
  change t.contact - t₀.contact =
    iterate I es.length (s.contact - 0) at hd
  rw [sub_zero] at hd
  calc
    t.contact = iterate I es.length s.contact + t₀.contact :=
      (sub_eq_iff_eq_add).mp hd
    _ = t₀.contact + iterate I es.length s.contact := add_comm _ _

/-- The same reconstruction respects the actual return quotient: changing the
initial contact by a source return changes the reconstructed terminal contact
by a source return. In particular the zero-fibre classification does not
replace the return subgroup by its rational span. -/
theorem PhaseContactLegal.zero_fibre_return (I : Input A)
    (R : List (List A)) {s t : PhaseContact I R}
    {es es₀ : List (PhaseContactStep I R)} {t₀ : PhaseContact I R}
    (h : PhaseContactLegal I R s es t)
    (h₀ : PhaseContactLegal I R (s.rebase I R 0) es₀ t₀)
    (hp : es₀.map (PhaseContactStep.projected I R) =
      es.map (PhaseContactStep.projected I R))
    (hs : s.contact ∈ returnCarrier I) :
    t.contact - t₀.contact ∈ returnCarrier I := by
  have hd := h.same_projection_contact I R h₀ hp.symm
  change t.contact - t₀.contact =
    iterate I es.length (s.contact - 0) at hd
  rw [sub_zero] at hd
  rw [hd]
  exact iterate_return_mem I es.length hs

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## The finite phase genealogy is the base of the rational contact fibre

The base remembers both return-word offsets and both actual source occurrences.
It does not store a rational contact, and it is not the coarser paired-letter
endpoint graph.  A full contact history is reconstructed from a base history
and its initial Q-native coordinate.  This is the precise finite-base / affine-
fibre separation used in the return-contact source implementation. -/

abbrev PhasePair (R : List (List A)) := ReturnPhase R × ReturnPhase R

/-- An actual pair of derived phase edges, with their *phase* sources checked.
There is no freely specified displacement or transition matrix. -/
structure PhasePairStep (I : Input A) (R : List (List A)) where
  source : PhasePair R
  left : PhaseEdge I R
  right : PhaseEdge I R
  left_source : left.source = source.1
  right_source : right.source = source.2

def PhasePairStep.target (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) : PhasePair R :=
  (e.left.target I R, e.right.target I R)

/-- The digit and projected occurrence are calculated from the same two phase
edges as the full contact transition. -/
def PhasePairStep.projected (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) : PairedStep I :=
  (⟨e.left.projectedSource I R,
      ⟨e.left.position.val, e.left.position_bound⟩⟩,
   ⟨e.right.projectedSource I R,
      ⟨e.right.position.val, e.right.position_bound⟩⟩)

def PhasePairStep.digit (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) : Coord A :=
  pairedDigit I (e.projected I R)

/-- Forgetting contact retains the complete return-word/offset genealogy. -/
def PhaseContactStep.base (I : Input A) (R : List (List A))
    (e : PhaseContactStep I R) : PhasePairStep I R :=
  ⟨(e.source.left, e.source.right), e.left, e.right,
    e.left_source, e.right_source⟩

/-- Every base edge lifts at *any* rational contact, with no arithmetic choice. -/
def PhasePairStep.lift (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) (x : Coord A) : PhaseContactStep I R :=
  ⟨⟨e.source.1, e.source.2, x⟩, e.left, e.right,
    e.left_source, e.right_source⟩

theorem PhasePairStep.lift_base (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) (x : Coord A) :
    (e.lift I R x).base I R = e := by
  cases e
  rfl

theorem PhasePairStep.lift_target (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) (x : Coord A) :
    ((e.lift I R x).target I R).left = (e.target I R).1 ∧
    ((e.lift I R x).target I R).right = (e.target I R).2 ∧
    ((e.lift I R x).target I R).contact = e.digit I R + act I x := by
  constructor
  · rfl
  constructor
  · rfl
  · rfl

theorem PhasePairStep.lift_projected (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) (x : Coord A) :
    (e.lift I R x).projected I R = e.projected I R := by
  rfl

theorem PhaseContactStep.base_projected (I : Input A) (R : List (List A))
    (e : PhaseContactStep I R) :
    (e.base I R).projected I R = e.projected I R := by
  rfl

/-- The base path is the actual finite phase genealogy, independent of contact. -/
inductive PhasePairLegal (I : Input A) (R : List (List A)) :
    PhasePair R → List (PhasePairStep I R) → PhasePair R → Prop
  | nil (s : PhasePair R) : PhasePairLegal I R s [] s
  | cons (e : PhasePairStep I R) {es : List (PhasePairStep I R)}
      {t : PhasePair R}
      (h : PhasePairLegal I R (e.target I R) es t) :
      PhasePairLegal I R e.source (e :: es) t

/-- Project a complete contact history without retaining redundant contact
rebases.  Both phase addresses survive in the base path. -/
theorem PhaseContactLegal.base (I : Input A) (R : List (List A))
    {s t : PhaseContact I R} {es : List (PhaseContactStep I R)}
    (h : PhaseContactLegal I R s es t) :
    PhasePairLegal I R (s.left, s.right)
      (es.map (PhaseContactStep.base I R)) (t.left, t.right) := by
  induction h with
  | nil s => exact PhasePairLegal.nil _
  | @cons e es t h ih =>
      have htail : PhasePairLegal I R
          ((e.base I R).target I R)
          (es.map (PhaseContactStep.base I R)) (t.left, t.right) := by
        simpa only [PhasePairStep.target, PhaseContactStep.base,
          PhaseContactStep.target] using ih
      have hcons := PhasePairLegal.cons (e.base I R) htail
      simpa only [List.map_cons, PhaseContactStep.base] using hcons

/-- Every legal finite base genealogy lifts from every rational contact.  Its
terminal contact is forced by the full chronological source digit word. -/
theorem PhasePairLegal.lift (I : Input A) (R : List (List A))
    {s t : PhasePair R} {es : List (PhasePairStep I R)}
    (h : PhasePairLegal I R s es t) (x : Coord A) :
    ∃ (us : List (PhaseContactStep I R)) (z : PhaseContact I R),
      PhaseContactLegal I R ⟨s.1, s.2, x⟩ us z ∧
      us.map (PhaseContactStep.base I R) = es ∧
      z.left = t.1 ∧ z.right = t.2 := by
  induction h generalizing x with
  | nil s =>
      exact ⟨[], ⟨s.1, s.2, x⟩, PhaseContactLegal.nil _, rfl, rfl, rfl⟩
  | @cons e es t h ih =>
      let e' := e.lift I R x
      obtain ⟨us, z, hz, hbase, hl, hr⟩ := ih ((e'.target I R).contact)
      have hsource : (e'.target I R).left = (e.target I R).1 ∧
          (e'.target I R).right = (e.target I R).2 :=
        ⟨rfl, rfl⟩
      have htail : PhaseContactLegal I R (e'.target I R) us z := by
        simpa [e', PhasePairStep.lift, PhaseContactStep.target,
          PhasePairStep.target] using hz
      refine ⟨e' :: us, z, PhaseContactLegal.cons e' htail, ?_, hl, hr⟩
      simp only [List.map_cons, e', PhasePairStep.lift_base, hbase]

/-- The base projection is complete for finite genealogies: its legal paths
are exactly the contact-forgetting images of genuine full histories. -/
theorem phasePairLegal_iff_contactLift (I : Input A) (R : List (List A))
    (s t : PhasePair R) (es : List (PhasePairStep I R)) :
    PhasePairLegal I R s es t ↔
      ∃ (us : List (PhaseContactStep I R)) (z : PhaseContact I R),
        PhaseContactLegal I R ⟨s.1, s.2, (0 : Coord A)⟩ us z ∧
        us.map (PhaseContactStep.base I R) = es ∧
        z.left = t.1 ∧ z.right = t.2 := by
  constructor
  · intro h
    exact h.lift I R 0
  · rintro ⟨us, z, hz, he, hl, hr⟩
    have hb := hz.base I R
    rw [he, hl, hr] at hb
    exact hb

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## The exact digit word of the finite phase base -/

/-- No phase-base contact coordinate is needed to evaluate the actual paired
prefix digits of a finite genealogy. -/
def phasePairForwardValue (I : Input A) (R : List (List A))
    (es : List (PhasePairStep I R)) : Coord A :=
  pairedForwardValue I (es.map (PhasePairStep.projected I R))

/-- Forgetting contact preserves every chronological digit, not only the
terminal symbolic phases. -/
theorem phaseHistoryValue_base (I : Input A) (R : List (List A))
    (es : List (PhaseContactStep I R)) :
    phaseHistoryValue I R es =
      phasePairForwardValue I R (es.map (PhaseContactStep.base I R)) := by
  rw [phaseHistoryValue_projected]
  unfold phasePairForwardValue
  rw [List.map_map]
  have hmap :
      (es.map fun e => (e.base I R).projected I R) =
        es.map (PhaseContactStep.projected I R) := by
    apply List.map_congr_left
    intro e he
    exact e.base_projected I R
  exact congrArg (pairedForwardValue I) hmap.symm

/-- The terminal coordinate of every lift is determined by its base history and
its initial Q-native coordinate.  A component algorithm can compute the base
once and reconstruct the full affine state without enumerating contact rebases. -/
theorem PhasePairLegal.lift_affine (I : Input A) (R : List (List A))
    {s t : PhasePair R} {es : List (PhasePairStep I R)}
    (h : PhasePairLegal I R s es t) (x : Coord A) :
    ∃ (us : List (PhaseContactStep I R)) (z : PhaseContact I R),
      PhaseContactLegal I R ⟨s.1, s.2, x⟩ us z ∧
      us.map (PhaseContactStep.base I R) = es ∧
      z.left = t.1 ∧ z.right = t.2 ∧
      z.contact = phasePairForwardValue I R es + iterate I es.length x := by
  obtain ⟨us, z, hz, he, hl, hr⟩ := h.lift I R x
  have hf := hz.contact_formula I R
  rw [phaseHistoryValue_base, he] at hf
  have hlen : us.length = es.length := by
    have := congrArg List.length he
    simpa only [List.length_map] using this
  rw [hlen] at hf
  exact ⟨us, z, hz, he, hl, hr, hf⟩

/-- The full-state affine gauge is forced by the projected genealogy: two lifts
of one base history differ at the terminal fibre by the incidence iterate of
their initial difference. This statement does not identify distinct phase
histories or assume any coincidence. -/
theorem PhaseContactLegal.same_base_contact (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s₁ u t₁)
    (hv : PhaseContactLegal I R s₂ v t₂)
    (hb : u.map (PhaseContactStep.base I R) =
      v.map (PhaseContactStep.base I R)) :
    t₁.contact - t₂.contact =
      iterate I u.length (s₁.contact - s₂.contact) := by
  have hp : u.map (PhaseContactStep.projected I R) =
      v.map (PhaseContactStep.projected I R) := by
    have hm := congrArg
      (List.map (PhasePairStep.projected I R)) hb
    simpa [List.map_map, Function.comp_def,
      PhaseContactStep.base_projected] using hm
  exact hu.same_projection_contact I R hv hp

/-- Likewise, a return-related pair of contact fibres above one genealogy
remains related modulo the *actual* source-generated return subgroup. -/
theorem PhaseContactLegal.same_base_return (I : Input A)
    (R : List (List A)) {s₁ t₁ s₂ t₂ : PhaseContact I R}
    {u v : List (PhaseContactStep I R)}
    (hu : PhaseContactLegal I R s₁ u t₁)
    (hv : PhaseContactLegal I R s₂ v t₂)
    (hb : u.map (PhaseContactStep.base I R) =
      v.map (PhaseContactStep.base I R))
    (hs : s₁.contact - s₂.contact ∈ returnCarrier I) :
    t₁.contact - t₂.contact ∈ returnCarrier I := by
  rw [hu.same_base_contact I R hv hb]
  exact iterate_return_mem I u.length hs

/-! The executable outgoing phase edges are generated directly from the
factorization-checked phase images.  This finite search deliberately does not
include any contact coordinate or enumerate its rational rebases. -/

def phasePairStepAt? (I : Input A) (R : List (List A))
    (s : PhasePair R) (li ri : ℕ) : Option (PhasePairStep I R) :=
  match phaseEdgeAt? I R s.1 li, phaseEdgeAt? I R s.2 ri with
  | some l, some r => some ⟨s, l.1, r.1, l.2, r.2⟩
  | _, _ => none

def phasePairOutgoing (I : Input A) (R : List (List A))
    (s : PhasePair R) : List (PhasePairStep I R) :=
  ((List.range (I.substitution (phaseLetter R s.1)).length).flatMap fun li =>
    ((List.range (I.substitution (phaseLetter R s.2)).length).filterMap fun ri =>
      phasePairStepAt? I R s li ri))

/-- Every accepted projected candidate is exactly the contact-forgetting image
of its source-generated lifted candidate, at *any* initial Q-coordinate. -/
theorem phasePairStepAt?_lift (I : Input A) (R : List (List A))
    (s : PhasePair R) (li ri : ℕ) (x : Coord A) :
    (phaseContactStepAt? I R ⟨s.1, s.2, x⟩ li ri).map
      (PhaseContactStep.base I R) = phasePairStepAt? I R s li ri := by
  unfold phaseContactStepAt? phasePairStepAt?
  cases hl : phaseEdgeAt? I R s.1 li with
  | none => simp [hl]
  | some l =>
      cases hr : phaseEdgeAt? I R s.2 ri with
      | none => simp [hl, hr]
      | some r =>
          simp [hl, hr, PhaseContactStep.base]

/-- The source-generated finite base graph is *exactly* the projection of the
full outgoing contact graph, not a separately guessed transition system. -/
theorem phasePairOutgoing_lift (I : Input A) (R : List (List A))
    (s : PhasePair R) (x : Coord A) :
    (phaseContactOutgoing I R ⟨s.1, s.2, x⟩).map
      (PhaseContactStep.base I R) = phasePairOutgoing I R s := by
  simp only [phaseContactOutgoing, phasePairOutgoing,
    List.map_flatMap, List.map_filterMap]
  simp only [phasePairStepAt?_lift]

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Affine holonomy on the actual finite phase base

The gauge is a rational-coordinate function on *phase pairs*, not on the full
contact fibre and not on the coarser pair of letters.  The following statements
make the edge equations and their pathwise consequences explicit.  Existence of
such a gauge is a mathematical classification question about the derived graph;
it is never stored as an input to the substitution constructor. -/

def PhasePairGaugeOn (I : Input A) (R : List (List A))
    (C : Set (PhasePair R)) (g : PhasePair R → Coord A) : Prop :=
  ∀ e : PhasePairStep I R, e.source ∈ C → e.target I R ∈ C →
    e.digit I R + act I (g e.source) - g (e.target I R) ∈ returnCarrier I

/-- A component gauge controls the complete affine label of every legal
history within the component.  The proof retains the incidence iterate of each
edge residual, rather than incorrectly summing unshifted edge labels. -/
theorem PhasePairLegal.gauge_path (I : Input A) (R : List (List A))
    (C : Set (PhasePair R)) (g : PhasePair R → Coord A)
    (hg : PhasePairGaugeOn I R C g)
    {s t : PhasePair R} {es : List (PhasePairStep I R)}
    (h : PhasePairLegal I R s es t)
    (hall : ∀ e ∈ es, e.source ∈ C ∧ e.target I R ∈ C) :
    phasePairForwardValue I R es + iterate I es.length (g s) - g t ∈
      returnCarrier I := by
  induction h with
  | nil s =>
      simp [phasePairForwardValue, pairedForwardValue, iterate]
  | @cons e es t h ih =>
      have he : e.source ∈ C ∧ e.target I R ∈ C := hall e (by simp)
      have htail : ∀ f ∈ es, f.source ∈ C ∧ f.target I R ∈ C := by
        intro f hf
        exact hall f (by simp [hf])
      have hr := hg e he.1 he.2
      have hshift := iterate_return_mem I es.length hr
      have htailvalue := ih htail
      have hidentity :
          phasePairForwardValue I R (e :: es) +
            iterate I (e :: es).length (g e.source) - g t =
          (phasePairForwardValue I R es +
            iterate I es.length (g (e.target I R)) - g t) +
          iterate I es.length
            (e.digit I R + act I (g e.source) - g (e.target I R)) := by
        simp only [phasePairForwardValue, pairedForwardValue,
          List.map_cons, List.length_cons, List.length_map]
        rw [PhasePairStep.digit, iterate_sub, iterate_add,
          iterate_act_right]
        abel
      rw [hidentity]
      exact (returnCarrier I).add_mem htailvalue hshift

/-- A genuine closed phase-base history has affine period in the actual return
carrier relative to the chosen component potential.  The phase endpoint, not
merely its projected letter, must return. -/
theorem PhasePairLegal.gauge_closed_period (I : Input A)
    (R : List (List A)) (C : Set (PhasePair R))
    (g : PhasePair R → Coord A) (hg : PhasePairGaugeOn I R C g)
    {s : PhasePair R} {es : List (PhasePairStep I R)}
    (h : PhasePairLegal I R s es s)
    (hall : ∀ e ∈ es, e.source ∈ C ∧ e.target I R ∈ C) :
    phasePairForwardValue I R es + iterate I es.length (g s) - g s ∈
      returnCarrier I :=
  h.gauge_path I R C g hg hall

/-- Equal-depth histories in a classified component with identical phase-pair
endpoints have return-equivalent affine labels. This is a necessary consequence
of the gauge; it does not claim that the gauge exists on every component. -/
theorem PhasePairLegal.gauge_equalDepth (I : Input A)
    (R : List (List A)) (C : Set (PhasePair R))
    (g : PhasePair R → Coord A) (hg : PhasePairGaugeOn I R C g)
    {s t : PhasePair R} {u v : List (PhasePairStep I R)}
    (hu : PhasePairLegal I R s u t)
    (hv : PhasePairLegal I R s v t)
    (hlu : u.length = v.length)
    (hcu : ∀ e ∈ u, e.source ∈ C ∧ e.target I R ∈ C)
    (hcv : ∀ e ∈ v, e.source ∈ C ∧ e.target I R ∈ C) :
    phasePairForwardValue I R u - phasePairForwardValue I R v ∈
      returnCarrier I := by
  have h₁ := hu.gauge_path I R C g hg hcu
  have h₂ := hv.gauge_path I R C g hg hcv
  have hs := (returnCarrier I).sub_mem h₁ h₂
  have heq :
      (phasePairForwardValue I R u + iterate I u.length (g s) - g t) -
        (phasePairForwardValue I R v + iterate I v.length (g s) - g t) =
      phasePairForwardValue I R u - phasePairForwardValue I R v := by
    rw [hlu]
    abel
  exact heq ▸ hs


/-- A non-return pair of equal-depth histories is a constructive obstruction to
any affine gauge on a component containing those histories.  This avoids
misclassifying an unanchored spanning-tree residual as holonomy. -/
theorem PhasePairLegal.nonreturn_obstructs_gauge (I : Input A)
    (R : List (List A)) (C : Set (PhasePair R))
    {s t : PhasePair R} {u v : List (PhasePairStep I R)}
    (hu : PhasePairLegal I R s u t)
    (hv : PhasePairLegal I R s v t)
    (hlen : u.length = v.length)
    (hcu : ∀ e ∈ u, e.source ∈ C ∧ e.target I R ∈ C)
    (hcv : ∀ e ∈ v, e.source ∈ C ∧ e.target I R ∈ C)
    (hnot : phasePairForwardValue I R u -
      phasePairForwardValue I R v ∉ returnCarrier I) :
    ¬ ∃ g : PhasePair R → Coord A, PhasePairGaugeOn I R C g := by
  rintro ⟨g, hg⟩
  exact hnot (hu.gauge_equalDepth I R C g hg hv hlen hcu hcv)

end Foundations.Substitutions.Dynamics.ProperReturnProcess


namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Recurrent phase components are formed in the finite phase base

The source of the SCC relation is the actual phase genealogy, not the coarser
paired-letter graph and not the infinite rational contact fibre.  This section
only establishes its graph-theoretic meaning; recurrence and the contact
obstruction are kept separate. -/

/-- The finite address carrier is finite for every finite candidate collection
of return words. No bound on rational contacts is inferred from this. -/
noncomputable instance phasePairFintype (R : List (List A)) :
    Fintype (PhasePair R) := inferInstance

/-- Concatenation is derived from the inductive, source-generated phase path. -/
theorem PhasePairLegal.append (I : Input A) (R : List (List A))
    {s t u : PhasePair R}
    {xs ys : List (PhasePairStep I R)}
    (hxs : PhasePairLegal I R s xs t)
    (hys : PhasePairLegal I R t ys u) :
    PhasePairLegal I R s (xs ++ ys) u := by
  induction hxs with
  | nil s => simpa only [List.nil_append] using hys
  | @cons e es t h ih =>
      simpa only [List.cons_append] using PhasePairLegal.cons e (ih hys)

/-- Reachability retains exact return-word offsets at both endpoints. -/
def PhasePairReach (I : Input A) (R : List (List A))
    (s t : PhasePair R) : Prop :=
  ∃ es : List (PhasePairStep I R), PhasePairLegal I R s es t

theorem phasePairReach_refl (I : Input A) (R : List (List A))
    (s : PhasePair R) : PhasePairReach I R s s :=
  ⟨[], PhasePairLegal.nil s⟩

theorem phasePairReach_trans (I : Input A) (R : List (List A))
    {s t u : PhasePair R}
    (hst : PhasePairReach I R s t)
    (htu : PhasePairReach I R t u) : PhasePairReach I R s u := by
  obtain ⟨xs, hxs⟩ := hst
  obtain ⟨ys, hys⟩ := htu
  exact ⟨xs ++ ys, hxs.append I R hys⟩

/-- The correct symbolic recurrent-component relation for the phase system.
Mutual reachability alone does not assert that a component is cyclic. -/
def PhasePairSameComponent (I : Input A) (R : List (List A))
    (s t : PhasePair R) : Prop :=
  PhasePairReach I R s t ∧ PhasePairReach I R t s

theorem phasePairSameComponent_refl (I : Input A) (R : List (List A))
    (s : PhasePair R) : PhasePairSameComponent I R s s :=
  ⟨phasePairReach_refl I R s, phasePairReach_refl I R s⟩

theorem phasePairSameComponent_symm (I : Input A) (R : List (List A))
    {s t : PhasePair R}
    (h : PhasePairSameComponent I R s t) :
    PhasePairSameComponent I R t s := ⟨h.2, h.1⟩

theorem phasePairSameComponent_trans (I : Input A) (R : List (List A))
    {s t u : PhasePair R}
    (hst : PhasePairSameComponent I R s t)
    (htu : PhasePairSameComponent I R t u) :
    PhasePairSameComponent I R s u :=
  ⟨phasePairReach_trans I R hst.1 htu.1,
   phasePairReach_trans I R htu.2 hst.2⟩

/-- An SCC is now a quotient of the *finite phase-pair type*. There is no
quotient of the rational contact carrier and no example-specific graph. -/
def phasePairComponentSetoid (I : Input A) (R : List (List A)) :
    Setoid (PhasePair R) where
  r := PhasePairSameComponent I R
  iseqv := {
    refl := fun s => phasePairSameComponent_refl I R s
    symm := by
      intro s t h
      exact phasePairSameComponent_symm I R h
    trans := by
      intro s t u hst htu
      exact phasePairSameComponent_trans I R hst htu }

/-- Every reachable phase-pair path has a genuine full contact lift from zero;
its terminal coordinate is the exact chronological Q-native digit sum. This
also holds on every SCC, without a rational-contact state enumeration. -/
theorem phasePairReach_zeroContact (I : Input A) (R : List (List A))
    {s t : PhasePair R} (h : PhasePairReach I R s t) :
    ∃ (es : List (PhasePairStep I R))
      (us : List (PhaseContactStep I R)) (z : PhaseContact I R),
      PhaseContactLegal I R ⟨s.1, s.2, (0 : Coord A)⟩ us z ∧
      us.map (PhaseContactStep.base I R) = es ∧
      z.left = t.1 ∧ z.right = t.2 ∧
      z.contact = phasePairForwardValue I R es := by
  obtain ⟨es, hes⟩ := h
  obtain ⟨us, z, hz, hb, hl, hr, hc⟩ := hes.lift_affine I R 0
  have hzero : iterate I es.length (0 : Coord A) = 0 :=
    iterate_zero_vector I es.length
  rw [hzero, add_zero] at hc
  exact ⟨es, us, z, hz, hb, hl, hr, hc⟩

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Constructive affine-root equations for source-generated phase components

The finite graph is the phase-pair graph above; an actual spanning family is a
family of legal *root-to-vertex* histories in the chosen component.  In the
forward convention the root-to-vertex expression is the affine image of the
root coordinate.  Thus the coefficient of the root is the incidence iterate,
not its inverse. The return subgroup remains the source-generated subgroup of
the rational ambient space. -/

def phasePairRootExpression (I : Input A) (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (r : Coord A) (s : PhasePair R) : Coord A :=
  phasePairForwardValue I R (toVertex s) +
    iterate I (toVertex s).length r

/-- The edge row is the actual affine-gauge residual, with the potential
calculated from the selected root-to-vertex paths. -/
def phasePairRootResidual (I : Input A) (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (r : Coord A) (e : PhasePairStep I R) : Coord A :=
  e.digit I R +
    act I (phasePairRootExpression I R toVertex r e.source) -
    phasePairRootExpression I R toVertex r (e.target I R)

/-- Every genuine component gauge is return-equivalent to the affine
expression of its value at the selected root, along each selected path.
There is no assumption that rational return congruence is exact equality. -/
theorem phasePairRootExpression_of_gauge (I : Input A)
    (R : List (List A)) (C : Set (PhasePair R))
    (root : PhasePair R)
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (hpaths : ∀ s ∈ C,
      PhasePairLegal I R root (toVertex s) s ∧
      ∀ e ∈ toVertex s, e.source ∈ C ∧ e.target I R ∈ C)
    (g : PhasePair R → Coord A) (hg : PhasePairGaugeOn I R C g)
    (s : PhasePair R) (hs : s ∈ C) :
    phasePairRootExpression I R toVertex (g root) s - g s ∈
      returnCarrier I := by
  obtain ⟨hlegal, hall⟩ := hpaths s hs
  exact hlegal.gauge_path I R C g hg hall

/-- The finite affine-root rows are necessary for any gauge.  The formula
keeps both phase offsets, every actual occurrence digit, and the full return
subgroup. -/
theorem phasePairRootResidual_of_gauge (I : Input A)
    (R : List (List A)) (C : Set (PhasePair R))
    (root : PhasePair R)
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (hpaths : ∀ s ∈ C,
      PhasePairLegal I R root (toVertex s) s ∧
      ∀ e ∈ toVertex s, e.source ∈ C ∧ e.target I R ∈ C)
    (g : PhasePair R → Coord A) (hg : PhasePairGaugeOn I R C g)
    (e : PhasePairStep I R) (hs : e.source ∈ C)
    (ht : e.target I R ∈ C) :
    phasePairRootResidual I R toVertex (g root) e ∈ returnCarrier I := by
  have hsource := phasePairRootExpression_of_gauge I R C root toVertex
    hpaths g hg e.source hs
  have htarget := phasePairRootExpression_of_gauge I R C root toVertex
    hpaths g hg (e.target I R) ht
  have hshift := act_return_mem I hsource
  have hedge := hg e hs ht
  have hsum := (returnCarrier I).add_mem hedge hshift
  have hresult := (returnCarrier I).sub_mem hsum htarget
  have heq :
      (e.digit I R + act I (g e.source) - g (e.target I R)) +
        act I (phasePairRootExpression I R toVertex (g root) e.source -
          g e.source) -
        (phasePairRootExpression I R toVertex (g root) (e.target I R) -
          g (e.target I R)) =
      phasePairRootResidual I R toVertex (g root) e := by
    rw [act_sub]
    unfold phasePairRootResidual
    abel
  exact heq ▸ hresult

/-- Conversely, a solution of every source-generated affine-root row
constructs the component gauge *directly*.  No potential is a constructor
field, and the rows are checked modulo actual returns rather than their
rational linear span. -/
theorem phasePairRootResidual_constructs_gauge (I : Input A)
    (R : List (List A)) (C : Set (PhasePair R))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (r : Coord A)
    (hrows : ∀ e : PhasePairStep I R,
      e.source ∈ C → e.target I R ∈ C →
      phasePairRootResidual I R toVertex r e ∈ returnCarrier I) :
    PhasePairGaugeOn I R C (phasePairRootExpression I R toVertex r) := by
  intro e hs ht
  exact hrows e hs ht

/-- Complete root classification relative to an actual root-to-vertex
spanning family.  The forward implication selects the root value from an
existing gauge, and the reverse implication constructs the gauge by the
explicit affine formula. -/
theorem phasePairGauge_iff_rootRows (I : Input A)
    (R : List (List A)) (C : Set (PhasePair R))
    (root : PhasePair R)
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (hpaths : ∀ s ∈ C,
      PhasePairLegal I R root (toVertex s) s ∧
      ∀ e ∈ toVertex s, e.source ∈ C ∧ e.target I R ∈ C) :
    (∃ g : PhasePair R → Coord A, PhasePairGaugeOn I R C g) ↔
      ∃ r : Coord A, ∀ e : PhasePairStep I R,
        e.source ∈ C → e.target I R ∈ C →
        phasePairRootResidual I R toVertex r e ∈ returnCarrier I := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g root, ?_⟩
    intro e hs ht
    exact phasePairRootResidual_of_gauge I R C root toVertex
      hpaths g hg e hs ht
  · rintro ⟨r, hr⟩
    exact ⟨phasePairRootExpression I R toVertex r,
      phasePairRootResidual_constructs_gauge I R C toVertex r hr⟩

/-- A failed return-congruence row refutes *every* component potential whose
root coordinate is the tested rational value.  It is not confused with a
failed exact-zero equation. -/
theorem phasePairRootResidual_excludes_root (I : Input A)
    (R : List (List A)) (C : Set (PhasePair R))
    (root : PhasePair R)
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (hpaths : ∀ s ∈ C,
      PhasePairLegal I R root (toVertex s) s ∧
      ∀ e ∈ toVertex s, e.source ∈ C ∧ e.target I R ∈ C)
    (r : Coord A) (e : PhasePairStep I R)
    (hs : e.source ∈ C) (ht : e.target I R ∈ C)
    (hbad : phasePairRootResidual I R toVertex r e ∉ returnCarrier I) :
    ¬ ∃ g : PhasePair R → Coord A,
      PhasePairGaugeOn I R C g ∧ g root = r := by
  rintro ⟨g, hg, hr⟩
  subst r
  exact hbad (phasePairRootResidual_of_gauge I R C root toVertex
    hpaths g hg e hs ht)

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Root paths are intrinsic to the strongly connected phase component

No separate component-path oracle is required.  Any actual path from the root
to a vertex of its mutual-reachability component remains in that component:
a prefix reaches the edge, and the remaining suffix followed by the return
path reaches the root. -/

theorem phasePairReach_edge (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) :
    PhasePairReach I R e.source (e.target I R) :=
  ⟨[e], PhasePairLegal.cons e (PhasePairLegal.nil _)⟩

/-- An edge occurring in an actual finite genealogy has a legal prefix from
the source to its own source and a legal suffix from its target to the final
vertex. Both statements retain actual phase addresses. -/
theorem PhasePairLegal.edge_reaches (I : Input A) (R : List (List A))
    {s t : PhasePair R} {es : List (PhasePairStep I R)}
    (h : PhasePairLegal I R s es t)
    (e : PhasePairStep I R) (he : e ∈ es) :
    PhasePairReach I R s e.source ∧
      PhasePairReach I R (e.target I R) t := by
  induction h generalizing e with
  | nil s => simp at he
  | @cons f fs t h ih =>
      rcases List.mem_cons.mp he with heq | hmem
      · subst e
        exact ⟨phasePairReach_refl I R f.source, ⟨fs, h⟩⟩
      · obtain ⟨hp, hs⟩ := ih e hmem
        exact ⟨phasePairReach_trans I R (phasePairReach_edge I R f) hp,
          hs⟩

/-- Every edge in a root-to-vertex path belongs to the root's SCC when that
vertex can return to the root.  This eliminates a possible false spanning
path which leaves a recurrent component and later re-enters it. -/
theorem PhasePairLegal.edge_in_root_component (I : Input A)
    (R : List (List A)) (root : PhasePair R)
    {s : PhasePair R} {es : List (PhasePairStep I R)}
    (h : PhasePairLegal I R root es s)
    (hback : PhasePairReach I R s root)
    (e : PhasePairStep I R) (he : e ∈ es) :
    PhasePairSameComponent I R root e.source ∧
      PhasePairSameComponent I R root (e.target I R) := by
  obtain ⟨hp, hs⟩ := h.edge_reaches I R e he
  have hed := phasePairReach_edge I R e
  have hsourceBack := phasePairReach_trans I R hed hs
  have hsourceRoot := phasePairReach_trans I R hsourceBack hback
  have htargetRoot := phasePairReach_trans I R hs hback
  exact ⟨⟨hp, hsourceRoot⟩,
    ⟨phasePairReach_trans I R hp hed, htargetRoot⟩⟩

/-- Choose a source-generated path from the root to each member of its SCC.
Its existence comes from mutual reachability, not an added constructor field.
Outside the component the path is irrelevant to component equations. -/
noncomputable def phasePairComponentRootPath (I : Input A)
    (R : List (List A)) (root s : PhasePair R) :
    List (PhasePairStep I R) :=
  by
    classical
    exact if h : PhasePairSameComponent I R root s then
      Classical.choose h.1
    else []

theorem phasePairComponentRootPath_legal (I : Input A)
    (R : List (List A)) (root s : PhasePair R)
    (hs : PhasePairSameComponent I R root s) :
    PhasePairLegal I R root (phasePairComponentRootPath I R root s) s := by
  classical
  unfold phasePairComponentRootPath
  simp only [dif_pos hs]
  exact Classical.choose_spec hs.1

/-- The chosen paths never leave the actual recurrent component. -/
theorem phasePairComponentRootPath_internal (I : Input A)
    (R : List (List A)) (root s : PhasePair R)
    (hs : PhasePairSameComponent I R root s) :
    ∀ e ∈ phasePairComponentRootPath I R root s,
      PhasePairSameComponent I R root e.source ∧
        PhasePairSameComponent I R root (e.target I R) := by
  intro e he
  exact (phasePairComponentRootPath_legal I R root s hs).edge_in_root_component
    I R root hs.2 e he

/-- The affine-root classification is therefore complete for an intrinsic
strongly connected phase component.  The only remaining arithmetic question
is whether the *derived* rational row system has a solution modulo returns. -/
theorem phasePairComponent_gauge_iff_rootRows (I : Input A)
    (R : List (List A)) (root : PhasePair R) :
    (∃ g : PhasePair R → Coord A,
      PhasePairGaugeOn I R
        {s | PhasePairSameComponent I R root s} g) ↔
      ∃ r : Coord A, ∀ e : PhasePairStep I R,
        PhasePairSameComponent I R root e.source →
        PhasePairSameComponent I R root (e.target I R) →
        phasePairRootResidual I R
          (phasePairComponentRootPath I R root) r e ∈ returnCarrier I := by
  apply phasePairGauge_iff_rootRows I R
    {s | PhasePairSameComponent I R root s} root
    (phasePairComponentRootPath I R root)
  intro s hs
  exact ⟨phasePairComponentRootPath_legal I R root s hs,
    phasePairComponentRootPath_internal I R root s hs⟩

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Exact quotient invariance and root-row obstructions -/

/-- Moving the rational root changes an affine row by a *linear* expression
in the root displacement. This is the finite equation manipulated by the
classifier; no completed field or integer-lattice representation is used. -/
theorem phasePairRootResidual_changeRoot (I : Input A)
    (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (r d : Coord A) (e : PhasePairStep I R) :
    phasePairRootResidual I R toVertex (r + d) e =
      phasePairRootResidual I R toVertex r e +
        (act I (iterate I (toVertex e.source).length d) -
          iterate I (toVertex (e.target I R)).length d) := by
  unfold phasePairRootResidual phasePairRootExpression
  simp only [iterate_add, act_add]
  abel

/-- Root coordinates are classified modulo the actual source-generated
return relation, never modulo the rational linear span of returns. -/
theorem phasePairRootResidual_return_rebase (I : Input A)
    (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (r d : Coord A) (hd : d ∈ returnCarrier I)
    (e : PhasePairStep I R) :
    phasePairRootResidual I R toVertex (r + d) e ∈ returnCarrier I ↔
      phasePairRootResidual I R toVertex r e ∈ returnCarrier I := by
  have hsource := iterate_return_mem I (toVertex e.source).length hd
  have htarget := iterate_return_mem I (toVertex (e.target I R)).length hd
  have hcorrection := (returnCarrier I).sub_mem (act_return_mem I hsource) htarget
  rw [phasePairRootResidual_changeRoot]
  constructor
  · intro h
    have hsub := (returnCarrier I).sub_mem h hcorrection
    have heq :
        phasePairRootResidual I R toVertex r e +
          (act I (iterate I (toVertex e.source).length d) -
            iterate I (toVertex (e.target I R)).length d) -
          (act I (iterate I (toVertex e.source).length d) -
            iterate I (toVertex (e.target I R)).length d) =
        phasePairRootResidual I R toVertex r e := by abel
    exact heq ▸ hsub
  · intro h
    exact (returnCarrier I).add_mem h hcorrection

/-- A root-row solution is a property of the exact return class of its root,
not of an arbitrarily chosen rational representative. -/
theorem phasePairComponent_rootRows_return_rebase (I : Input A)
    (R : List (List A)) (root : PhasePair R)
    (r d : Coord A) (hd : d ∈ returnCarrier I) :
    (∀ e : PhasePairStep I R,
      PhasePairSameComponent I R root e.source →
      PhasePairSameComponent I R root (e.target I R) →
      phasePairRootResidual I R
        (phasePairComponentRootPath I R root) (r + d) e ∈ returnCarrier I) ↔
    (∀ e : PhasePairStep I R,
      PhasePairSameComponent I R root e.source →
      PhasePairSameComponent I R root (e.target I R) →
      phasePairRootResidual I R
        (phasePairComponentRootPath I R root) r e ∈ returnCarrier I) := by
  constructor
  · intro h e hs ht
    exact (phasePairRootResidual_return_rebase I R
      (phasePairComponentRootPath I R root) r d hd e).mp (h e hs ht)
  · intro h e hs ht
    exact (phasePairRootResidual_return_rebase I R
      (phasePairComponentRootPath I R root) r d hd e).mpr (h e hs ht)

/-- If two edge rows have the same affine dependence on every rational root,
their constant discrepancy must itself be a genuine return whenever both
rows are satisfied.  This is the source-level modulo-return obstruction, not
an exact-zero contradiction. -/
theorem phasePairRootRows_sameLinear_obstruction (I : Input A)
    (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (e f : PhasePairStep I R)
    (hsame : ∀ d : Coord A,
      (act I (iterate I (toVertex e.source).length d) -
        iterate I (toVertex (e.target I R)).length d) =
      (act I (iterate I (toVertex f.source).length d) -
        iterate I (toVertex (f.target I R)).length d))
    (r : Coord A)
    (he : phasePairRootResidual I R toVertex r e ∈ returnCarrier I)
    (hf : phasePairRootResidual I R toVertex r f ∈ returnCarrier I) :
    phasePairRootResidual I R toVertex 0 e -
      phasePairRootResidual I R toVertex 0 f ∈ returnCarrier I := by
  have hdiff := (returnCarrier I).sub_mem he hf
  have hre : phasePairRootResidual I R toVertex (0 + r) e =
      phasePairRootResidual I R toVertex 0 e +
        (act I (iterate I (toVertex e.source).length r) -
          iterate I (toVertex (e.target I R)).length r) :=
    phasePairRootResidual_changeRoot I R toVertex 0 r e
  have hrf : phasePairRootResidual I R toVertex (0 + r) f =
      phasePairRootResidual I R toVertex 0 f +
        (act I (iterate I (toVertex f.source).length r) -
          iterate I (toVertex (f.target I R)).length r) :=
    phasePairRootResidual_changeRoot I R toVertex 0 r f
  rw [zero_add] at hre hrf
  rw [hre, hrf, hsame r] at hdiff
  have heq :
      (phasePairRootResidual I R toVertex 0 e +
        (act I (iterate I (toVertex f.source).length r) -
          iterate I (toVertex (f.target I R)).length r)) -
      (phasePairRootResidual I R toVertex 0 f +
        (act I (iterate I (toVertex f.source).length r) -
          iterate I (toVertex (f.target I R)).length r)) =
      phasePairRootResidual I R toVertex 0 e -
        phasePairRootResidual I R toVertex 0 f := by abel
  exact heq ▸ hdiff

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Cyclicity is not automatic from reflexive SCC membership -/

/-- A nontrivial member of a mutually reachable phase component produces a
positive-length closed history at the chosen root. This distinguishes a
cyclic SCC from a singleton with only the empty reflexive history. -/
theorem phasePairComponent_nontrivial_cycle (I : Input A)
    (R : List (List A)) (root s : PhasePair R)
    (hs : PhasePairSameComponent I R root s) (hne : root ≠ s) :
    ∃ es : List (PhasePairStep I R),
      PhasePairLegal I R root es root ∧ 0 < es.length := by
  classical
  obtain ⟨u, hu⟩ := hs.1
  obtain ⟨v, hv⟩ := hs.2
  have hnonempty : u ≠ [] := by
    intro he
    subst u
    cases hu with
    | nil _ => exact hne rfl
  refine ⟨u ++ v, hu.append I R hv, ?_⟩
  simp only [List.length_append]
  have hpos : 0 < u.length := Nat.pos_of_ne_zero (by
    intro hzero
    exact hnonempty (List.length_eq_zero_iff.mp hzero))
  omega

/-- A cyclic phase-root history imposes the precise affine period equation
on every gauge root, modulo actual returns.  Endpoint periodicity alone never
forces its integral or rational contact displacement to vanish. -/
theorem phasePairComponent_cycle_root_equation (I : Input A)
    (R : List (List A)) (root : PhasePair R)
    (g : PhasePair R → Coord A)
    (hg : PhasePairGaugeOn I R
      {s | PhasePairSameComponent I R root s} g)
    {es : List (PhasePairStep I R)}
    (hcycle : PhasePairLegal I R root es root)
    (hall : ∀ e ∈ es,
      PhasePairSameComponent I R root e.source ∧
        PhasePairSameComponent I R root (e.target I R)) :
    phasePairForwardValue I R es +
      iterate I es.length (g root) - g root ∈ returnCarrier I := by
  exact hcycle.gauge_closed_period I R
    {s | PhasePairSameComponent I R root s} g hg hall

/-- This is the genuine closed-cycle obstruction: only a period that fails
its affine return equation for every rational root excludes a component
gauge. A raw nonzero period is not enough. -/
theorem phasePairComponent_cycle_obstructs_gauge (I : Input A)
    (R : List (List A)) (root : PhasePair R)
    {es : List (PhasePairStep I R)}
    (hcycle : PhasePairLegal I R root es root)
    (hall : ∀ e ∈ es,
      PhasePairSameComponent I R root e.source ∧
        PhasePairSameComponent I R root (e.target I R))
    (hperiod : ∀ r : Coord A,
      phasePairForwardValue I R es + iterate I es.length r - r ∉
        returnCarrier I) :
    ¬ ∃ g : PhasePair R → Coord A,
      PhasePairGaugeOn I R
        {s | PhasePairSameComponent I R root s} g := by
  rintro ⟨g, hg⟩
  exact hperiod (g root)
    (phasePairComponent_cycle_root_equation I R root g hg hcycle hall)

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## The three arithmetic channels of one source-generated phase genealogy

The two projected histories and their difference are three algebraic readings of the
same phase genealogy and the same incidence action.  The separate left and right gauge
equations are therefore stronger data whose difference yields the intrinsic contact
gauge; they are not independent dynamical systems. -/

/-- The chronological left address, obtained from actual projected edges. -/
def phasePairLeftForwardValue (I : Input A) (R : List (List A))
    (es : List (PhasePairStep I R)) : Coord A :=
  pairedLeftValue I ((es.map (PhasePairStep.projected I R)).reverse)

/-- The chronological right address, obtained from the same edges. -/
def phasePairRightForwardValue (I : Input A) (R : List (List A))
    (es : List (PhasePairStep I R)) : Coord A :=
  pairedRightValue I ((es.map (PhasePairStep.projected I R)).reverse)

/-- The contact label is the difference of its two source-derived histories.
The order reversal is the already established forward/backward intertwinement. -/
theorem phasePairForwardValue_left_sub_right (I : Input A)
    (R : List (List A)) (es : List (PhasePairStep I R)) :
    phasePairForwardValue I R es =
      phasePairLeftForwardValue I R es - phasePairRightForwardValue I R es := by
  unfold phasePairForwardValue phasePairLeftForwardValue
    phasePairRightForwardValue
  rw [pairedForwardValue_reverse]
  exact pairedValue_left_sub_right I _

/-- Individual phase labels are derived from the two actual occurrences. -/
def PhasePairStep.leftDigit (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) : Coord A :=
  (e.projected I R).1.digit I

def PhasePairStep.rightDigit (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) : Coord A :=
  (e.projected I R).2.digit I

theorem PhasePairStep.digit_left_sub_right (I : Input A)
    (R : List (List A)) (e : PhasePairStep I R) :
    e.digit I R = e.leftDigit I R - e.rightDigit I R := by
  rfl

/-- Left and right gauge equations are independent questions on the *same*
phase component.  Neither is inferred merely from difference-gauge triviality. -/
def PhasePairLeftGaugeOn (I : Input A) (R : List (List A))
    (C : Set (PhasePair R)) (g : PhasePair R → Coord A) : Prop :=
  ∀ e : PhasePairStep I R, e.source ∈ C → e.target I R ∈ C →
    e.leftDigit I R + act I (g e.source) - g (e.target I R) ∈ returnCarrier I

def PhasePairRightGaugeOn (I : Input A) (R : List (List A))
    (C : Set (PhasePair R)) (g : PhasePair R → Coord A) : Prop :=
  ∀ e : PhasePairStep I R, e.source ∈ C → e.target I R ∈ C →
    e.rightDigit I R + act I (g e.source) - g (e.target I R) ∈ returnCarrier I

/-- A pair of independently solved one-sided equations gives the difference
potential by subtraction. The reverse implication is not asserted. -/
theorem phasePair_oneSided_gauges_imply_difference (I : Input A)
    (R : List (List A)) (C : Set (PhasePair R))
    (gl gr : PhasePair R → Coord A)
    (hl : PhasePairLeftGaugeOn I R C gl)
    (hr : PhasePairRightGaugeOn I R C gr) :
    PhasePairGaugeOn I R C (fun s => gl s - gr s) := by
  intro e hs ht
  have hleft := hl e hs ht
  have hright := hr e hs ht
  have hdiff := (returnCarrier I).sub_mem hleft hright
  have heq :
      (e.leftDigit I R + act I (gl e.source) - gl (e.target I R)) -
        (e.rightDigit I R + act I (gr e.source) - gr (e.target I R)) =
      e.digit I R + act I (gl e.source - gr e.source) -
        (gl (e.target I R) - gr (e.target I R)) := by
    rw [e.digit_left_sub_right, act_sub]
    abel
  exact heq ▸ hdiff

/-- Both projected histories use the same spanning path and the same incidence
iterate. Their difference reconstructs the intrinsic contact root expression. -/
def phasePairLeftRootExpression (I : Input A) (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (r : Coord A) (s : PhasePair R) : Coord A :=
  phasePairLeftForwardValue I R (toVertex s) +
    iterate I (toVertex s).length r

def phasePairRightRootExpression (I : Input A) (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (r : Coord A) (s : PhasePair R) : Coord A :=
  phasePairRightForwardValue I R (toVertex s) +
    iterate I (toVertex s).length r

theorem phasePairRootExpression_left_sub_right (I : Input A)
    (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (rl rr : Coord A) (s : PhasePair R) :
    phasePairRootExpression I R toVertex (rl - rr) s =
      phasePairLeftRootExpression I R toVertex rl s -
        phasePairRightRootExpression I R toVertex rr s := by
  unfold phasePairRootExpression phasePairLeftRootExpression
    phasePairRightRootExpression
  rw [phasePairForwardValue_left_sub_right, iterate_sub]
  abel

/-- The one-sided root residuals associated with the left and right projected
histories.  Vanishing modulo the return carrier is tested separately on the two sides
before their difference is used as the contact residual. -/
def phasePairLeftRootResidual (I : Input A) (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (r : Coord A) (e : PhasePairStep I R) : Coord A :=
  e.leftDigit I R +
    act I (phasePairLeftRootExpression I R toVertex r e.source) -
    phasePairLeftRootExpression I R toVertex r (e.target I R)

def phasePairRightRootResidual (I : Input A) (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (r : Coord A) (e : PhasePairStep I R) : Coord A :=
  e.rightDigit I R +
    act I (phasePairRightRootExpression I R toVertex r e.source) -
    phasePairRightRootExpression I R toVertex r (e.target I R)

theorem phasePairRootResidual_left_sub_right (I : Input A)
    (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (rl rr : Coord A) (e : PhasePairStep I R) :
    phasePairRootResidual I R toVertex (rl - rr) e =
      phasePairLeftRootResidual I R toVertex rl e -
        phasePairRightRootResidual I R toVertex rr e := by
  unfold phasePairRootResidual phasePairLeftRootResidual
    phasePairRightRootResidual
  rw [e.digit_left_sub_right,
    phasePairRootExpression_left_sub_right,
    phasePairRootExpression_left_sub_right, act_sub]
  abel

/-- Separate one-sided root solutions imply the return-modulo difference root
solution, without identifying the one-sided and difference classifications. -/
theorem phasePair_oneSided_rootRows_imply_difference (I : Input A)
    (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (C : Set (PhasePair R)) (rl rr : Coord A)
    (hl : ∀ e : PhasePairStep I R, e.source ∈ C → e.target I R ∈ C →
      phasePairLeftRootResidual I R toVertex rl e ∈ returnCarrier I)
    (hr : ∀ e : PhasePairStep I R, e.source ∈ C → e.target I R ∈ C →
      phasePairRightRootResidual I R toVertex rr e ∈ returnCarrier I) :
    ∀ e : PhasePairStep I R, e.source ∈ C → e.target I R ∈ C →
      phasePairRootResidual I R toVertex (rl - rr) e ∈ returnCarrier I := by
  intro e hs ht
  rw [phasePairRootResidual_left_sub_right]
  exact (returnCarrier I).sub_mem (hl e hs ht) (hr e hs ht)

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## The source-derived finite carrier of phase-component classification

The finite list below is obtained from the return words and their offsets. It
contains no rational contact coordinate, and computing it does not enumerate
rational rebases of one symbolic genealogy. -/

def phasePairStates (R : List (List A)) : List (PhasePair R) :=
  (phaseAddresses R).flatMap fun l =>
    (phaseAddresses R).map fun r => (l, r)

/-- Every phase address is present in the actual word/offset enumeration. -/
theorem phaseAddresses_complete (R : List (List A))
    (p : ReturnPhase R) : p ∈ phaseAddresses R := by
  rcases p with ⟨r, o⟩
  unfold phaseAddresses
  apply List.mem_flatMap.mpr
  refine ⟨r, List.mem_finRange r, ?_⟩
  apply List.mem_map.mpr
  exact ⟨o, List.mem_finRange o, rfl⟩

/-- The finite paired carrier is exhaustive for *all* phase pairs, not merely
those reached from one chosen contact seed. -/
theorem phasePairStates_complete (R : List (List A))
    (s : PhasePair R) : s ∈ phasePairStates R := by
  unfold phasePairStates
  apply List.mem_flatMap.mpr
  refine ⟨s.1, phaseAddresses_complete R s.1, ?_⟩
  apply List.mem_map.mpr
  exact ⟨s.2, phaseAddresses_complete R s.2, rfl⟩

/-- Every element of the finite enumeration is an actual pair of return-word
offsets; the carrier is not enlarged with artificial dummy states. -/
theorem phasePairStates_sound (R : List (List A))
    (s : PhasePair R) (hs : s ∈ phasePairStates R) :
    s.1 ∈ phaseAddresses R ∧ s.2 ∈ phaseAddresses R := by
  unfold phasePairStates at hs
  obtain ⟨l, hl, hr⟩ := List.mem_flatMap.mp hs
  obtain ⟨r, hright, heq⟩ := List.mem_map.mp hr
  cases heq
  exact ⟨hl, hright⟩

/-- A finite phase graph consists of exactly the source-generated outgoing
edges from the finite phase carrier, with multiplicity retained. -/
def phasePairEdges (I : Input A) (R : List (List A)) :
    List (PhasePairStep I R) :=
  (phasePairStates R).flatMap (phasePairOutgoing I R)

/-- The finite edge list retains exactly the actual outgoing transitions of
its enumerated sources.  There are no externally supplied transitions. -/
theorem phasePairEdges_sound (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) :
    e ∈ phasePairEdges I R ↔
      ∃ s ∈ phasePairStates R, e ∈ phasePairOutgoing I R s := by
  exact List.mem_flatMap

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Finite-source reduction of the affine edge equations

The graph in this section is finite because its vertices and edges come from the
finite source occurrence data, with multiplicities retained.  The reduction lemma below
replaces a quantifier over all source states by a check on this explicit finite carrier;
no enumeration of rational contact coordinates is required. -/

/-- Every checked outgoing edge of every phase pair is present in the single
source-derived finite edge list. -/
theorem phasePairEdges_complete (I : Input A) (R : List (List A))
    (s : PhasePair R) (e : PhasePairStep I R)
    (he : e ∈ phasePairOutgoing I R s) :
    e ∈ phasePairEdges I R := by
  exact (phasePairEdges_sound I R e).2
    ⟨s, phasePairStates_complete R s, he⟩

/-- Testing a proposition on every listed edge is equivalent to testing it
on every outgoing edge of each genuine phase pair. The arbitrary predicate
may be an affine-root congruence, a left/right row, or a phase constraint. -/
theorem phasePairEdges_forall (I : Input A) (R : List (List A))
    (P : PhasePairStep I R → Prop) :
    (∀ e ∈ phasePairEdges I R, P e) ↔
      ∀ s : PhasePair R, ∀ e ∈ phasePairOutgoing I R s, P e := by
  constructor
  · intro h s e he
    exact h e (phasePairEdges_complete I R s e he)
  · intro h e he
    obtain ⟨s, hs, hed⟩ := (phasePairEdges_sound I R e).1 he
    exact h s e hed

/-- The finite source graph supports *three* distinct congruence tests, not a
single difference test silently reused for the projections. All equations are
on the original rational ambient space and the actual return subgroup. -/
theorem phasePairEdges_threeRootRows (I : Input A) (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (inside : PhasePair R → Prop) (rl rr : Coord A)
    (hl : ∀ e ∈ phasePairEdges I R,
      inside e.source → inside (e.target I R) →
      phasePairLeftRootResidual I R toVertex rl e ∈ returnCarrier I)
    (hr : ∀ e ∈ phasePairEdges I R,
      inside e.source → inside (e.target I R) →
      phasePairRightRootResidual I R toVertex rr e ∈ returnCarrier I) :
    ∀ e ∈ phasePairEdges I R,
      inside e.source → inside (e.target I R) →
      phasePairRootResidual I R toVertex (rl - rr) e ∈ returnCarrier I := by
  intro e he hs ht
  rw [phasePairRootResidual_left_sub_right]
  exact (returnCarrier I).sub_mem (hl e he hs ht) (hr e he hs ht)

/-- On the finite graph, a failed difference equation implies that the left
and right equations cannot both hold. This is a logically valid obstruction;
it does not infer either one-sided failure from a successful difference test. -/
theorem phasePairEdges_difference_failure (I : Input A) (R : List (List A))
    (toVertex : PhasePair R → List (PhasePairStep I R))
    (rl rr : Coord A) (e : PhasePairStep I R)
    (hbad : phasePairRootResidual I R toVertex (rl - rr) e ∉
      returnCarrier I) :
    phasePairLeftRootResidual I R toVertex rl e ∉ returnCarrier I ∨
      phasePairRightRootResidual I R toVertex rr e ∉ returnCarrier I := by
  by_contra h
  push_neg at h
  apply hbad
  rw [phasePairRootResidual_left_sub_right]
  exact (returnCarrier I).sub_mem h.1 h.2

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Compatible phase seeds are derived from the supplied symbolic contact

As in the original return-contact lift, a contact's two projected letters
select the available return-word offsets.  The arithmetic seed is zero in the
Q-native contact fibre; neither phase coordinate is supplied independently of
its actual letter.  This does not assert that every compatible symbolic seed
has a geometric contact realization. -/

def phasePairSeeds (R : List (List A)) (a b : A) : List (PhasePair R) :=
  let left := (phaseAddresses R).filter (fun p => phaseLetter R p = a)
  let right := (phaseAddresses R).filter (fun p => phaseLetter R p = b)
  left.flatMap fun l => right.map fun r => (l, r)

/-- A seed is listed precisely when both of its return-word offsets project
to the requested symbolic endpoints. -/
theorem phasePairSeeds_iff (R : List (List A)) (a b : A)
    (s : PhasePair R) :
    s ∈ phasePairSeeds R a b ↔
      phaseLetter R s.1 = a ∧ phaseLetter R s.2 = b := by
  unfold phasePairSeeds
  constructor
  · intro hs
    obtain ⟨l, hl, hr⟩ := List.mem_flatMap.mp hs
    obtain ⟨r, hright, heq⟩ := List.mem_map.mp hr
    have hla : phaseLetter R l = a :=
      of_decide_eq_true (List.mem_filter.mp hl).2
    have hrb : phaseLetter R r = b :=
      of_decide_eq_true (List.mem_filter.mp hright).2
    cases heq
    exact ⟨hla, hrb⟩
  · rintro ⟨hla, hrb⟩
    apply List.mem_flatMap.mpr
    refine ⟨s.1, List.mem_filter.mpr
      ⟨phaseAddresses_complete R s.1, by simpa using hla⟩, ?_⟩
    apply List.mem_map.mpr
    exact ⟨s.2, List.mem_filter.mpr
      ⟨phaseAddresses_complete R s.2, by simpa using hrb⟩, rfl⟩

/-- The compatible phase seed determines a zero-contact full state, and its
projected letters are the originally requested source letters. -/
def phasePairSeedContact (I : Input A) (R : List (List A))
    (s : PhasePair R) : PhaseContact I R :=
  ⟨s.1, s.2, 0⟩

theorem phasePairSeedContact_endpoints (I : Input A)
    (R : List (List A)) (a b : A) (s : PhasePair R)
    (hs : s ∈ phasePairSeeds R a b) :
    (phasePairSeedContact I R s).endpoints I R = (a, b) ∧
      (phasePairSeedContact I R s).contact = 0 := by
  obtain ⟨hl, hr⟩ := (phasePairSeeds_iff R a b s).mp hs
  exact ⟨by simp [phasePairSeedContact, PhaseContact.endpoints, hl, hr], rfl⟩

/-- Every legal genealogy from a compatible phase seed has a source-generated
full lift with zero initial contact and the exact rational affine terminal
coordinate. This connects the source seed filter to the established lift
rather than asserting contact/coincidence from endpoint compatibility. -/
theorem phasePairSeed_legal_lift (I : Input A) (R : List (List A))
    (a b : A) {s t : PhasePair R}
    {es : List (PhasePairStep I R)}
    (hs : s ∈ phasePairSeeds R a b)
    (hpath : PhasePairLegal I R s es t) :
    ∃ (us : List (PhaseContactStep I R)) (z : PhaseContact I R),
      PhaseContactLegal I R (phasePairSeedContact I R s) us z ∧
      us.map (PhaseContactStep.base I R) = es ∧
      z.left = t.1 ∧ z.right = t.2 ∧
      z.contact = phasePairForwardValue I R es := by
  obtain ⟨us, z, hz, he, hl, hr, hc⟩ := hpath.lift_affine I R 0
  have hzero : iterate I es.length (0 : Coord A) = 0 :=
    iterate_zero_vector I es.length
  rw [hzero, add_zero] at hc
  exact ⟨us, z, hz, he, hl, hr, hc⟩

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Relevance of a classified component to source-generated seeds

A strongly connected component of the finite phase graph need not be reachable from
the symbolic contact under study.  Seed reachability is therefore a separate mathematical
condition from affine holonomy.  The definitions below keep those conditions distinct
without replacing the full contact coordinate by a finite surrogate. -/

def PhasePairSeedReach (I : Input A) (R : List (List A))
    (a b : A) (t : PhasePair R) : Prop :=
  ∃ s ∈ phasePairSeeds R a b, PhasePairReach I R s t

/-- Every compatible phase seed is reachable by the empty history. -/
theorem phasePairSeedReach_seed (I : Input A) (R : List (List A))
    (a b : A) (s : PhasePair R) (hs : s ∈ phasePairSeeds R a b) :
    PhasePairSeedReach I R a b s := by
  exact ⟨s, hs, phasePairReach_refl I R s⟩

/-- Seed relevance is preserved under every genuine phase-base history. -/
theorem phasePairSeedReach_trans (I : Input A) (R : List (List A))
    (a b : A) {s t : PhasePair R}
    (hs : PhasePairSeedReach I R a b s)
    (hst : PhasePairReach I R s t) :
    PhasePairSeedReach I R a b t := by
  obtain ⟨root, hroot, hpath⟩ := hs
  exact ⟨root, hroot, phasePairReach_trans I R hpath hst⟩

/-- A reachable phase component is relevant precisely by possessing a member
reachable from a compatible source seed.  Membership in an abstract SCC
without source reachability is not a coincidence obstruction. -/
def PhasePairComponentSeedReach (I : Input A) (R : List (List A))
    (a b : A) (root : PhasePair R) : Prop :=
  ∃ s : PhasePair R,
    PhasePairSameComponent I R root s ∧ PhasePairSeedReach I R a b s

/-- Seed reachability is constant across one strongly connected component. -/
theorem phasePairSeedReach_component (I : Input A) (R : List (List A))
    (a b : A) {s t : PhasePair R}
    (hcomponent : PhasePairSameComponent I R s t) :
    PhasePairSeedReach I R a b s ↔ PhasePairSeedReach I R a b t := by
  constructor
  · intro hs
    exact phasePairSeedReach_trans I R a b hs hcomponent.1
  · intro ht
    exact phasePairSeedReach_trans I R a b ht hcomponent.2

/-- A classified component is source-relevant exactly when its chosen root is
reachable. No enumeration of rebased rational contacts is required. -/
theorem phasePairComponentSeedReach_iff_root (I : Input A)
    (R : List (List A)) (a b : A) (root : PhasePair R) :
    PhasePairComponentSeedReach I R a b root ↔
      PhasePairSeedReach I R a b root := by
  constructor
  · rintro ⟨s, hs, hseed⟩
    exact (phasePairSeedReach_component I R a b hs).mpr hseed
  · intro h
    exact ⟨root, phasePairSameComponent_refl I R root, h⟩

/-- A seed-reachable classified component contains a genuine finite full
contact history with zero starting contact and a Q-native affine endpoint.
This remains a finite-history theorem, not an inverse-limit assertion. -/
theorem phasePairComponentSeedReach_contact (I : Input A)
    (R : List (List A)) (a b : A) (root : PhasePair R)
    (h : PhasePairComponentSeedReach I R a b root) :
    ∃ (s : PhasePair R) (es : List (PhasePairStep I R))
      (us : List (PhaseContactStep I R)) (z : PhaseContact I R),
      s ∈ phasePairSeeds R a b ∧
      PhaseContactLegal I R (phasePairSeedContact I R s) us z ∧
      us.map (PhaseContactStep.base I R) = es ∧
      z.left = root.1 ∧ z.right = root.2 ∧
      z.contact = phasePairForwardValue I R es := by
  have hroot := (phasePairComponentSeedReach_iff_root I R a b root).mp h
  obtain ⟨s, hs, es, hpath⟩ := hroot
  obtain ⟨us, z, hz, hb, hl, hr, hc⟩ :=
    phasePairSeed_legal_lift I R a b hs hpath
  exact ⟨s, es, us, z, hs, hz, hb, hl, hr, hc⟩

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Return-word discovery is sourced from the substitution

Return words are obtained from consecutive occurrences of the chosen marker in actual
substitution supertiles.  The definitions below retain that source construction explicitly
before any phase dynamics are built.  A finite list of observed return words is not, by
itself, a proof that the collection is closed under all later substitution levels.
-/

/-- Genuine substitution supertiles, without a separate word-generating oracle. -/
def supertile (I : Input A) : ℕ → A → List A
  | 0, a => [a]
  | n + 1, a =>
      Foundations.WordSubstitution.substituteWord I.substitution
        (supertile I n a)

/-- The complete supertile's rational Parikh value is the source incidence
iterate.  This connects marker-return discovery to the same Q-native action
used by the phase/contact classifier. -/
theorem word_supertile (I : Input A) (n : ℕ) (a : A) :
    word (supertile I n a) = iterate I n (basis a) := by
  induction n with
  | zero =>
      funext b
      by_cases h : b = a
      · subst b
        simp [supertile, word, basis, Foundations.WordSubstitution.parikh,
          List.count]
      · have h' : a ≠ b := fun hab => h hab.symm
        simp [supertile, word, basis, Foundations.WordSubstitution.parikh,
          List.count_cons_of_ne h', h]
  | succ n ih =>
      rw [supertile, word_substitute, ih, iterate_succ]

/-- The source positions at which a selected marker actually occurs.  No
artificial return alphabet is supplied to this extraction. -/
def markerPositions (marker : A) (w : List A) : List ℕ :=
  (List.range w.length).filter (fun i => w[i]? = some marker)

/-- Consecutive marker cuts are taken in their original source-word order.
The last incomplete suffix is not presented as a complete return word. -/
def markerReturnBlocks (marker : A) (w : List A) : List (List A) :=
  let starts := markerPositions marker w
  (starts.zip starts.tail).map fun (i, j) =>
    (w.drop i).take (j - i)

/-- Every block generated by this discovery operation comes from two actual
marker positions in one source word.  Nothing is manufactured by the return
alphabet or by the later phase factorizer. -/
theorem markerReturnBlocks_source (marker : A) (w block : List A)
    (h : block ∈ markerReturnBlocks marker w) :
    ∃ i j : ℕ,
      (i, j) ∈ (markerPositions marker w).zip (markerPositions marker w).tail ∧
      block = (w.drop i).take (j - i) := by
  unfold markerReturnBlocks at h
  obtain ⟨p, hp, heq⟩ := List.mem_map.mp h
  rcases p with ⟨i, j⟩
  exact ⟨i, j, hp, heq.symm⟩

/-- All return-word candidates at one substitution depth are extracted from
the actual supertiles of every source letter.  No example is singled out. -/
noncomputable def markerReturnsAtDepth (I : Input A) (marker : A) (depth : ℕ) :
    List (List A) :=
  (Finset.univ.toList : List A).flatMap fun a =>
    markerReturnBlocks marker (supertile I depth a)

/-- A discovered candidate is a consecutive-marker block of a genuine
source-generated supertile.  Stabilization and return-substitution closure
remain separate theorems, rather than being claimed from a bounded scan. -/
theorem markerReturnsAtDepth_source (I : Input A) (marker : A)
    (depth : ℕ) (block : List A)
    (h : block ∈ markerReturnsAtDepth I marker depth) :
    ∃ a : A, ∃ i j : ℕ,
      (i, j) ∈
        (markerPositions marker (supertile I depth a)).zip
          (markerPositions marker (supertile I depth a)).tail ∧
      block = ((supertile I depth a).drop i).take (j - i) := by
  unfold markerReturnsAtDepth at h
  obtain ⟨a, ha, hblock⟩ := List.mem_flatMap.mp h
  obtain ⟨i, j, hij, hword⟩ :=
    markerReturnBlocks_source marker (supertile I depth a) block hblock
  exact ⟨a, i, j, hij, hword⟩

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Source-generated finite phase reachability

The original return-contact classifier performs seed-restricted graph traversal.
The present frontier computes from the finite phase-base graph only, with
source-derived occurrence multiplicity retained in its outgoing enumerator.
Deduplication is restricted to frontier *states*; no edge label is erased from
the affine component equations. -/

/-- A successful candidate has the requested actual phase-pair source. -/
theorem phasePairStepAt?_source (I : Input A) (R : List (List A))
    (s : PhasePair R) (li ri : ℕ) (e : PhasePairStep I R)
    (h : phasePairStepAt? I R s li ri = some e) : e.source = s := by
  unfold phasePairStepAt? at h
  cases hl : phaseEdgeAt? I R s.1 li with
  | none => simp [hl] at h
  | some l =>
      cases hr : phaseEdgeAt? I R s.2 ri with
      | none => simp [hl, hr] at h
      | some r =>
          simp only [hl, hr, Option.some.injEq] at h
          subst e
          rfl

/-- Every enumerated outgoing edge has precisely the source being expanded. -/
theorem phasePairOutgoing_source (I : Input A) (R : List (List A))
    (s : PhasePair R) (e : PhasePairStep I R)
    (he : e ∈ phasePairOutgoing I R s) : e.source = s := by
  unfold phasePairOutgoing at he
  obtain ⟨li, hli, hri⟩ := List.mem_flatMap.mp he
  obtain ⟨ri, hri', hstep⟩ := List.mem_filterMap.mp hri
  exact phasePairStepAt?_source I R s li ri e hstep

/-- Exact one-step successor states of the checked phase-pair graph. -/
def phasePairSuccessors (I : Input A) (R : List (List A))
    (s : PhasePair R) : List (PhasePair R) :=
  (phasePairOutgoing I R s).map (PhasePairStep.target I R)

/-- Every computed successor comes from a genuine one-edge legal phase path. -/
theorem phasePairSuccessors_reach (I : Input A) (R : List (List A))
    (s t : PhasePair R) (h : t ∈ phasePairSuccessors I R s) :
    PhasePairReach I R s t := by
  unfold phasePairSuccessors at h
  obtain ⟨e, he, ht⟩ := List.mem_map.mp h
  have hsource := phasePairOutgoing_source I R s e he
  have hlegal : PhasePairLegal I R e.source [e] (e.target I R) :=
    PhasePairLegal.cons e (PhasePairLegal.nil _)
  refine ⟨[e], ?_⟩
  rw [hsource, ht] at hlegal
  exact hlegal

/-- Advance a finite frontier without constructing any rational contact state. -/
def phasePairNext (I : Input A) (R : List (List A))
    (frontier : List (PhasePair R)) : List (PhasePair R) :=
  frontier.flatMap (phasePairSuccessors I R)

/-- The finite successor operator has no invented transition. -/
theorem phasePairNext_sound (I : Input A) (R : List (List A))
    (frontier : List (PhasePair R)) (t : PhasePair R)
    (h : t ∈ phasePairNext I R frontier) :
    ∃ s ∈ frontier, PhasePairReach I R s t := by
  unfold phasePairNext at h
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp h
  exact ⟨s, hs, phasePairSuccessors_reach I R s t ht⟩

/-- Finite closed-frontier iteration. Each round computes the previous frontier
once; the state set is deduplicated, not the list of arithmetic edge rows. -/
def phasePairFrontier (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R)) : ℕ → List (PhasePair R)
  | 0 => seeds.eraseDups
  | n + 1 =>
      let previous := phasePairFrontier I R seeds n
      (previous ++ phasePairNext I R previous).eraseDups

/-- Every state reported at any finite round is reachable from an original
compatible seed by an actual legal phase history. -/
theorem phasePairFrontier_sound (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R)) (n : ℕ) (t : PhasePair R)
    (h : t ∈ phasePairFrontier I R seeds n) :
    ∃ s ∈ seeds, PhasePairReach I R s t := by
  induction n generalizing t with
  | zero =>
      simp only [phasePairFrontier, List.mem_eraseDups] at h
      exact ⟨t, h, phasePairReach_refl I R t⟩
  | succ n ih =>
      simp only [phasePairFrontier, List.mem_eraseDups,
        List.mem_append] at h
      rcases h with hprev | hnext
      · exact ih t hprev
      · obtain ⟨s, hs, hst⟩ :=
          phasePairNext_sound I R (phasePairFrontier I R seeds n) t hnext
        obtain ⟨seed, hseed, hss⟩ := ih s hs
        exact ⟨seed, hseed, phasePairReach_trans I R hss hst⟩

/-- Every state in a seed frontier is relevant to its declared symbolic
contact endpoints; the finite algorithm cannot silently introduce a component
which is only reachable from an unrelated initial phase. -/
theorem phasePairSeedFrontier_sound (I : Input A) (R : List (List A))
    (a b : A) (n : ℕ) (t : PhasePair R)
    (h : t ∈ phasePairFrontier I R (phasePairSeeds R a b) n) :
    PhasePairSeedReach I R a b t := by
  exact phasePairFrontier_sound I R (phasePairSeeds R a b) n t h

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Exact finite-horizon completeness of the generated phase frontier -/

/-- States already visited remain in the next frontier. -/
theorem phasePairFrontier_mono (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R)) (n : ℕ) (s : PhasePair R)
    (hs : s ∈ phasePairFrontier I R seeds n) :
    s ∈ phasePairFrontier I R seeds (n + 1) := by
  change s ∈
    ((phasePairFrontier I R seeds n ++
      phasePairNext I R (phasePairFrontier I R seeds n)).eraseDups)
  rw [List.mem_eraseDups, List.mem_append]
  exact Or.inl hs

/-- Every actual outgoing edge from an already reached phase pair contributes
its target at the next round. -/
theorem phasePairFrontier_edge (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R)) (n : ℕ)
    (s : PhasePair R) (e : PhasePairStep I R)
    (hs : s ∈ phasePairFrontier I R seeds n)
    (he : e ∈ phasePairOutgoing I R s) :
    e.target I R ∈ phasePairFrontier I R seeds (n + 1) := by
  change e.target I R ∈
    ((phasePairFrontier I R seeds n ++
      phasePairNext I R (phasePairFrontier I R seeds n)).eraseDups)
  rw [List.mem_eraseDups, List.mem_append]
  apply Or.inr
  unfold phasePairNext
  apply List.mem_flatMap.mpr
  refine ⟨s, hs, ?_⟩
  unfold phasePairSuccessors
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- The finite frontier is complete for actual enumerated paths at their
exact length, from *any* prior frontier depth.  No bounded sample is being
used to assert closure of complete infinite histories. -/
theorem phasePairFrontier_generated_path (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R))
    {s t : PhasePair R} {es : List (PhasePairStep I R)}
    (h : PhasePairLegal I R s es t) :
    ∀ n : ℕ, s ∈ phasePairFrontier I R seeds n →
      (∀ e ∈ es, e ∈ phasePairOutgoing I R e.source) →
      t ∈ phasePairFrontier I R seeds (n + es.length) := by
  induction h with
  | nil s =>
      intro n hs hall
      simpa only [List.length_nil, Nat.add_zero] using hs
  | @cons e es t h ih =>
      intro n hs hall
      have he : e ∈ phasePairOutgoing I R e.source :=
        hall e (by simp)
      have htail : ∀ f ∈ es, f ∈ phasePairOutgoing I R f.source := by
        intro f hf
        exact hall f (by simp [hf])
      have hnext := phasePairFrontier_edge I R seeds n e.source e hs he
      have hrest := ih (n + 1) hnext htail
      have hlen : n + 1 + es.length = n + (e :: es).length := by
        simp only [List.length_cons]
        omega
      exact hlen ▸ hrest

/-- Soundness and bounded completeness concern the same actual generated
finite graph.  The quantified outgoing-membership premise is deliberately
visible until every structural phase edge is proved to be enumerated. -/
theorem phasePairFrontier_complete_generated (I : Input A)
    (R : List (List A)) (seeds : List (PhasePair R))
    {s t : PhasePair R} {es : List (PhasePairStep I R)}
    (hs : s ∈ seeds) (h : PhasePairLegal I R s es t)
    (he : ∀ e ∈ es, e ∈ phasePairOutgoing I R e.source) :
    t ∈ phasePairFrontier I R seeds es.length := by
  have hzero : s ∈ phasePairFrontier I R seeds 0 := by
    change s ∈ seeds.eraseDups
    exact List.mem_eraseDups.mpr hs
  have ht := phasePairFrontier_generated_path I R seeds h 0 hzero he
  simpa only [Nat.zero_add] using ht

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## The source enumeration covers every structurally valid phase edge

The preceding frontier theorems deliberately did not claim this without a
proof. A phase edge itself contains the actual factorization-image equality,
occurrence bound and projected-letter equality. Repeating those three checks
at its recorded occurrence position reconstructs the very same edge. -/

/-- The source-generated edge checker accepts every edge already carrying the
three defining equalities, at its own actual occurrence position. -/
theorem phaseEdgeAt?_of_edge (I : Input A) (R : List (List A))
    (e : PhaseEdge I R) :
    phaseEdgeAt? I R e.source e.position.val = some ⟨e, rfl⟩ := by
  cases e with
  | mk source image image_eq position position_bound projected_letter =>
      unfold phaseEdgeAt?
      split
      · simp_all
      · rename_i es heq
        have hes : es = image :=
          Option.some.inj (heq.symm.trans image_eq)
        subst es
        simp_all [position.isLt, position_bound, projected_letter]
        change phaseLetter R (image.get position) =
          (I.substitution (phaseLetter R source)).get
            ⟨position.val, position_bound⟩
        exact projected_letter

/-- The paired checker likewise reconstructs both actual occurrence edges.
Its source equalities are proof fields, not an extra input. -/
theorem phasePairStepAt?_of_edge (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) :
    phasePairStepAt? I R e.source e.left.position.val
      e.right.position.val = some e := by
  cases e with
  | mk source left right left_source right_source =>
      cases source with
      | mk source_left source_right =>
        cases left_source
        cases right_source
        simp [phasePairStepAt?, phaseEdgeAt?_of_edge]

/-- Every structurally valid paired phase step is present in the outgoing
list at its own source, with its actual occurrence positions. -/
theorem phasePairOutgoing_complete (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) :
    e ∈ phasePairOutgoing I R e.source := by
  unfold phasePairOutgoing
  apply List.mem_flatMap.mpr
  refine ⟨e.left.position.val, ?_, ?_⟩
  · apply List.mem_range.mpr
    simpa only [e.left_source] using e.left.position_bound
  apply List.mem_filterMap.mpr
  refine ⟨e.right.position.val, ?_, ?_⟩
  · apply List.mem_range.mpr
    simpa only [e.right_source] using e.right.position_bound
  exact phasePairStepAt?_of_edge I R e

/-- The entire finite edge enumeration is exhaustive for the type of actual
source-generated phase transitions, not just a selected subset. -/
theorem phasePairEdges_all (I : Input A) (R : List (List A))
    (e : PhasePairStep I R) : e ∈ phasePairEdges I R := by
  exact phasePairEdges_complete I R e.source e
    (phasePairOutgoing_complete I R e)

/-- Consequently the three affine channel tests may be performed over the
finite source list with no loss of valid phase edges. -/
theorem phasePairEdges_all_iff (I : Input A) (R : List (List A))
    (P : PhasePairStep I R → Prop) :
    (∀ e ∈ phasePairEdges I R, P e) ↔
      ∀ e : PhasePairStep I R, P e := by
  constructor
  · intro h e
    exact h e (phasePairEdges_all I R e)
  · intro h e he
    exact h e

/-- The generated frontier is now complete for *all* structurally valid
finite phase histories, because the occurrence enumerator is exhaustive. -/
theorem phasePairFrontier_complete_legal (I : Input A)
    (R : List (List A)) (seeds : List (PhasePair R))
    {s t : PhasePair R} {es : List (PhasePairStep I R)}
    (hs : s ∈ seeds) (h : PhasePairLegal I R s es t) :
    t ∈ phasePairFrontier I R seeds es.length := by
  apply phasePairFrontier_complete_generated I R seeds hs h
  intro e he
  exact phasePairOutgoing_complete I R e

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Exact finite-horizon reachability, with a path-length witness

The prior soundness theorem retained only existence of a path. Here its
induction is strengthened to retain the depth, so an exploration budget never
gets silently promoted to an unrestricted history theorem. -/

/-- Every reached state has an actual source-generated path no longer than the
number of performed rounds. -/
theorem phasePairFrontier_sound_length (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R)) (n : ℕ) (t : PhasePair R)
    (h : t ∈ phasePairFrontier I R seeds n) :
    ∃ s ∈ seeds, ∃ (es : List (PhasePairStep I R)),
      es.length ≤ n ∧ PhasePairLegal I R s es t := by
  induction n generalizing t with
  | zero =>
      have ht : t ∈ seeds := by
        simpa [phasePairFrontier] using h
      exact ⟨t, ht, [], by simp, PhasePairLegal.nil _⟩
  | succ n ih =>
      have hsplit : t ∈ phasePairFrontier I R seeds n ∨
          t ∈ phasePairNext I R (phasePairFrontier I R seeds n) := by
        simpa only [phasePairFrontier, List.mem_eraseDups,
          List.mem_append] using h
      rcases hsplit with hprev | hnext
      · obtain ⟨s, hs, es, hlen, hpath⟩ := ih t hprev
        exact ⟨s, hs, es, Nat.le_trans hlen (Nat.le_succ n), hpath⟩
      · unfold phasePairNext at hnext
        obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp hnext
        unfold phasePairSuccessors at ht
        obtain ⟨e, he, htarget⟩ := List.mem_map.mp ht
        obtain ⟨seed, hseed, es, hlen, hpath⟩ := ih s hs
        have hsource := phasePairOutgoing_source I R s e he
        have hedge : PhasePairLegal I R s [e] t := by
          have hsingle : PhasePairLegal I R e.source [e]
              (e.target I R) :=
            PhasePairLegal.cons e (PhasePairLegal.nil _)
          simpa only [hsource, htarget] using hsingle
        have hcombined := hpath.append I R hedge
        refine ⟨seed, hseed, es ++ [e], ?_, hcombined⟩
        simpa only [List.length_append, List.length_singleton] using
          Nat.succ_le_succ hlen

/-- Monotonicity is derived from the explicit frontier union, not from a
probabilistic or graph-theoretic assumption. -/
theorem phasePairFrontier_mono_le (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R)) {n m : ℕ} (hnm : n ≤ m)
    {t : PhasePair R} (ht : t ∈ phasePairFrontier I R seeds n) :
    t ∈ phasePairFrontier I R seeds m := by
  induction hnm with
  | refl => exact ht
  | @step m h ih =>
      exact phasePairFrontier_mono I R seeds m t ih

/-- Exact finite-horizon equivalence: reported states are precisely the
endpoints of generated legal paths within the specified budget. -/
theorem phasePairFrontier_exact (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R)) (n : ℕ) (t : PhasePair R) :
    t ∈ phasePairFrontier I R seeds n ↔
      ∃ s ∈ seeds, ∃ (es : List (PhasePairStep I R)),
        es.length ≤ n ∧ PhasePairLegal I R s es t := by
  constructor
  · exact phasePairFrontier_sound_length I R seeds n t
  · rintro ⟨s, hs, es, hlen, hpath⟩
    have hfound := phasePairFrontier_complete_legal I R seeds hs hpath
    exact phasePairFrontier_mono_le I R seeds hlen hfound

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Genuine finite saturation, not a depth-cap heuristic

The cumulative phase frontier is computed from all actual generated outgoing
edges. Equality of consecutive frontiers therefore has a mathematical
consequence at every further depth. This is the proof-facing stopping
criterion for the finite recurrent-component computation. -/

/-- One round of the source-generated phase graph, deduplicating states only. -/
def phasePairAdvance (I : Input A) (R : List (List A))
    (visited : List (PhasePair R)) : List (PhasePair R) :=
  (visited ++ phasePairNext I R visited).eraseDups

/-- The cumulative frontier executes exactly this source-derived update. -/
theorem phasePairFrontier_succ (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R)) (n : ℕ) :
    phasePairFrontier I R seeds (n + 1) =
      phasePairAdvance I R (phasePairFrontier I R seeds n) := by
  rfl

/-- After two consecutive cumulative frontiers agree, the same deterministic
transition produces the same result forever. No Markov recurrence, Pisot
contraction or guessed numerical stabilization is invoked. -/
theorem phasePairFrontier_stabilizes (I : Input A) (R : List (List A))
    (seeds : List (PhasePair R)) (n : ℕ)
    (hstable : phasePairFrontier I R seeds (n + 1) =
      phasePairFrontier I R seeds n) (k : ℕ) :
    phasePairFrontier I R seeds (n + k) =
      phasePairFrontier I R seeds n := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        phasePairFrontier I R seeds (n + (k + 1)) =
            phasePairAdvance I R (phasePairFrontier I R seeds (n + k)) := by
          rw [Nat.add_succ]
          exact phasePairFrontier_succ I R seeds (n + k)
        _ = phasePairAdvance I R (phasePairFrontier I R seeds n) := by
          rw [ih]
        _ = phasePairFrontier I R seeds (n + 1) :=
          (phasePairFrontier_succ I R seeds n).symm
        _ = phasePairFrontier I R seeds n := hstable

/-- A genuine stabilization certificate covers every finite legal history
starting in the seed set, regardless of its length. This is the exact point
where finite saturation becomes a universal path theorem. -/
theorem phasePairFrontier_stable_covers_all_paths (I : Input A)
    (R : List (List A)) (seeds : List (PhasePair R)) (n : ℕ)
    (hstable : phasePairFrontier I R seeds (n + 1) =
      phasePairFrontier I R seeds n)
    {s t : PhasePair R} {es : List (PhasePairStep I R)}
    (hs : s ∈ seeds) (hpath : PhasePairLegal I R s es t) :
    t ∈ phasePairFrontier I R seeds n := by
  have hfound := phasePairFrontier_complete_legal I R seeds hs hpath
  have hle : es.length ≤ n + es.length := by omega
  have hlate : t ∈ phasePairFrontier I R seeds (n + es.length) :=
    phasePairFrontier_mono_le I R seeds hle hfound
  rw [phasePairFrontier_stabilizes I R seeds n hstable es.length] at hlate
  exact hlate

/-- Conversely, every state in the saturated frontier still has a genuine
finite legal history. Equality of frontiers does not create new contacts. -/
theorem phasePairFrontier_stable_sound (I : Input A)
    (R : List (List A)) (seeds : List (PhasePair R)) (n : ℕ)
    (t : PhasePair R) (ht : t ∈ phasePairFrontier I R seeds n) :
    ∃ s ∈ seeds, ∃ (es : List (PhasePairStep I R)),
      es.length ≤ n ∧ PhasePairLegal I R s es t :=
  phasePairFrontier_sound_length I R seeds n t ht

/-- Saturation therefore identifies precisely the source-reachable phase
base, without asserting that all geometric/adelic histories are represented. -/
theorem phasePairFrontier_stable_iff_reachable (I : Input A)
    (R : List (List A)) (seeds : List (PhasePair R)) (n : ℕ)
    (hstable : phasePairFrontier I R seeds (n + 1) =
      phasePairFrontier I R seeds n) (t : PhasePair R) :
    t ∈ phasePairFrontier I R seeds n ↔
      ∃ s ∈ seeds, PhasePairReach I R s t := by
  constructor
  · intro ht
    obtain ⟨s, hs, es, hlen, hpath⟩ :=
      phasePairFrontier_stable_sound I R seeds n t ht
    exact ⟨s, hs, es, hpath⟩
  · rintro ⟨s, hs, es, hpath⟩
    exact phasePairFrontier_stable_covers_all_paths I R seeds n
      hstable hs hpath

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Finite SCC classification from a checked saturation certificate

The classification is computed from the source-derived finite graph. It is
certified only after the actual frontier equality succeeds, rather than by
assuming a caller-supplied component or a fixed search depth is sufficient.
-/

/-- At one root, the finite Boolean saturation check is the exact equality of
the cumulative frontier with its next expansion. -/
def phasePairRootSaturated (I : Input A) (R : List (List A))
    (n : ℕ) (s : PhasePair R) : Bool :=
  let reached := phasePairFrontier I R [s] n
  decide (phasePairAdvance I R reached = reached)

/-- A successful Boolean check is precisely the proof-facing stabilization
equation. -/
theorem phasePairRootSaturated_iff (I : Input A) (R : List (List A))
    (n : ℕ) (s : PhasePair R) :
    phasePairRootSaturated I R n s = true ↔
      phasePairFrontier I R [s] (n + 1) =
        phasePairFrontier I R [s] n := by
  unfold phasePairRootSaturated
  rw [phasePairFrontier_succ]
  simp only [decide_eq_true_eq]

/-- A finite source-derived reachability test.  It becomes a complete decision
procedure only in combination with the actual stabilization equality. -/
def phasePairReachBool (I : Input A) (R : List (List A))
    (n : ℕ) (s t : PhasePair R) : Bool :=
  decide (t ∈ phasePairFrontier I R [s] n)

theorem phasePairReachBool_iff (I : Input A) (R : List (List A))
    (n : ℕ) (s t : PhasePair R)
    (hsat : phasePairRootSaturated I R n s = true) :
    phasePairReachBool I R n s t = true ↔
      PhasePairReach I R s t := by
  have hstable := (phasePairRootSaturated_iff I R n s).mp hsat
  rw [phasePairReachBool, decide_eq_true_eq,
    phasePairFrontier_stable_iff_reachable I R [s] n hstable]
  constructor
  · rintro ⟨root, hroot, hreach⟩
    have heq : root = s := by simpa only [List.mem_singleton] using hroot
    subst root
    exact hreach
  · intro hreach
    exact ⟨s, by simp, hreach⟩

/-- Mutual reachability is classified from two individually certified finite
frontiers, not by assuming that all SCCs are cyclic or geometrically relevant. -/
def phasePairComponentBool (I : Input A) (R : List (List A))
    (n : ℕ) (s t : PhasePair R) : Bool :=
  phasePairReachBool I R n s t && phasePairReachBool I R n t s

theorem phasePairComponentBool_iff (I : Input A) (R : List (List A))
    (n : ℕ) (s t : PhasePair R)
    (hs : phasePairRootSaturated I R n s = true)
    (ht : phasePairRootSaturated I R n t = true) :
    phasePairComponentBool I R n s t = true ↔
      PhasePairSameComponent I R s t := by
  unfold phasePairComponentBool
  rw [Bool.and_eq_true, phasePairReachBool_iff I R n s t hs,
    phasePairReachBool_iff I R n t s ht]
  rfl

/-- One exact finite check across every actual phase-pair state.  Each root
frontier is computed once in this pass; no rational contact rebases are
explored. -/
def phasePairAllRootsSaturated (I : Input A) (R : List (List A))
    (n : ℕ) : Bool :=
  (phasePairStates R).all (phasePairRootSaturated I R n)

/-- A completed finite check certifies stabilization for every possible
phase-pair root.  The source state's finiteness is established by the actual
return-word/offset enumeration, not an abstract finite-carrier oracle. -/
theorem phasePairAllRootsSaturated_sound (I : Input A)
    (R : List (List A)) (n : ℕ)
    (h : phasePairAllRootsSaturated I R n = true) :
    ∀ s : PhasePair R, phasePairRootSaturated I R n s = true := by
  intro s
  unfold phasePairAllRootsSaturated at h
  have hs : s ∈ phasePairStates R := phasePairStates_complete R s
  exact (List.all_eq_true.mp h) s hs

/-- Once the all-roots check succeeds, the Boolean relation is the genuine
source-generated SCC relation on the entire phase-pair carrier. -/
theorem phasePairAllRoots_component_iff (I : Input A)
    (R : List (List A)) (n : ℕ)
    (h : phasePairAllRootsSaturated I R n = true)
    (s t : PhasePair R) :
    phasePairComponentBool I R n s t = true ↔
      PhasePairSameComponent I R s t := by
  exact phasePairComponentBool_iff I R n s t
    (phasePairAllRootsSaturated_sound I R n h s)
    (phasePairAllRootsSaturated_sound I R n h t)

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Finite component-local classification from the source graph

The intrinsic component theorem above is now connected to *finite lists of
actual source edges*.  The finite lists contain neither rational contact
rebases nor independently supplied adjacency data.  The saturation equation
is the only condition needed to identify their Boolean graph membership with
real mutual reachability. -/

/-- Enumerate precisely the phase addresses classified with a chosen root by
the source-derived finite reachability test. -/
def phasePairFiniteComponent (I : Input A) (R : List (List A))
    (n : ℕ) (root : PhasePair R) : List (PhasePair R) :=
  (phasePairStates R).filter
    (fun s => phasePairComponentBool I R n root s)

/-- The component filter itself cannot manufacture a phase address. -/
theorem phasePairFiniteComponent_mem (I : Input A) (R : List (List A))
    (n : ℕ) (root s : PhasePair R) :
    s ∈ phasePairFiniteComponent I R n root ↔
      phasePairComponentBool I R n root s = true := by
  unfold phasePairFiniteComponent
  rw [List.mem_filter]
  simp only [phasePairStates_complete R s, true_and]

/-- Under the already proved finite saturation condition, the computed
component agrees with the genuine source-generated SCC. -/
theorem phasePairFiniteComponent_exact (I : Input A) (R : List (List A))
    (n : ℕ) (root s : PhasePair R)
    (h : phasePairAllRootsSaturated I R n = true) :
    s ∈ phasePairFiniteComponent I R n root ↔
      PhasePairSameComponent I R root s := by
  rw [phasePairFiniteComponent_mem]
  exact phasePairAllRoots_component_iff I R n h root s

/-- Internal transitions are selected from the already exhaustive edge list.
The filter does not quotient away occurrence multiplicities. -/
def phasePairFiniteInternalEdges (I : Input A) (R : List (List A))
    (n : ℕ) (root : PhasePair R) : List (PhasePairStep I R) :=
  (phasePairEdges I R).filter fun e =>
    phasePairComponentBool I R n root e.source &&
      phasePairComponentBool I R n root (e.target I R)

/-- No internal transition can enter the checked list without both of its
actual phase addresses passing the component test. Conversely every such
source-generated edge is retained. -/
theorem phasePairFiniteInternalEdges_mem (I : Input A)
    (R : List (List A)) (n : ℕ) (root : PhasePair R)
    (e : PhasePairStep I R) :
    e ∈ phasePairFiniteInternalEdges I R n root ↔
      phasePairComponentBool I R n root e.source = true ∧
      phasePairComponentBool I R n root (e.target I R) = true := by
  unfold phasePairFiniteInternalEdges
  rw [List.mem_filter]
  simp only [phasePairEdges_all I R e, true_and, Bool.and_eq_true]

/-- Finite saturation converts the concrete internal-edge test into exact
component membership at both ends of the *same* genuine occurrence edge. -/
theorem phasePairFiniteInternalEdges_exact (I : Input A)
    (R : List (List A)) (n : ℕ) (root : PhasePair R)
    (h : phasePairAllRootsSaturated I R n = true)
    (e : PhasePairStep I R) :
    e ∈ phasePairFiniteInternalEdges I R n root ↔
      PhasePairSameComponent I R root e.source ∧
      PhasePairSameComponent I R root (e.target I R) := by
  rw [phasePairFiniteInternalEdges_mem,
    phasePairAllRoots_component_iff I R n h root e.source,
    phasePairAllRoots_component_iff I R n h root (e.target I R)]

/-- The complete component's difference-channel equations can be verified on
one finite list with no loss of actual edges or arbitrary-contact states. -/
theorem phasePairFiniteDifferenceRows_exact (I : Input A)
    (R : List (List A)) (n : ℕ) (root : PhasePair R)
    (h : phasePairAllRootsSaturated I R n = true)
    (r : Coord A) :
    (∀ e ∈ phasePairFiniteInternalEdges I R n root,
      phasePairRootResidual I R
        (phasePairComponentRootPath I R root) r e ∈ returnCarrier I) ↔
    (∀ e : PhasePairStep I R,
      PhasePairSameComponent I R root e.source →
      PhasePairSameComponent I R root (e.target I R) →
      phasePairRootResidual I R
        (phasePairComponentRootPath I R root) r e ∈ returnCarrier I) := by
  constructor
  · intro hrows e hs ht
    exact hrows e ((phasePairFiniteInternalEdges_exact I R n root h e).2
      ⟨hs, ht⟩)
  · intro hrows e he
    obtain ⟨hs, ht⟩ :=
      (phasePairFiniteInternalEdges_exact I R n root h e).1 he
    exact hrows e hs ht

/-- The finite difference-channel rows classify existence of the genuine
component gauge, not a freely supplied potential. -/
theorem phasePairFiniteDifferenceGauge_iff (I : Input A)
    (R : List (List A)) (n : ℕ) (root : PhasePair R)
    (h : phasePairAllRootsSaturated I R n = true) :
    (∃ g : PhasePair R → Coord A,
      PhasePairGaugeOn I R
        {s | PhasePairSameComponent I R root s} g) ↔
    (∃ r : Coord A, ∀ e ∈ phasePairFiniteInternalEdges I R n root,
      phasePairRootResidual I R
        (phasePairComponentRootPath I R root) r e ∈ returnCarrier I) := by
  rw [phasePairComponent_gauge_iff_rootRows]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, (phasePairFiniteDifferenceRows_exact I R n root h r).2 hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, (phasePairFiniteDifferenceRows_exact I R n root h r).1 hr⟩

/-- The same finite internal edges carry the distinct left-history equations.
Their arithmetic is still the rational-coordinate power-basis arithmetic. -/
theorem phasePairFiniteLeftRows_exact (I : Input A)
    (R : List (List A)) (n : ℕ) (root : PhasePair R)
    (h : phasePairAllRootsSaturated I R n = true) (r : Coord A) :
    (∀ e ∈ phasePairFiniteInternalEdges I R n root,
      phasePairLeftRootResidual I R
        (phasePairComponentRootPath I R root) r e ∈ returnCarrier I) ↔
    (∀ e : PhasePairStep I R,
      PhasePairSameComponent I R root e.source →
      PhasePairSameComponent I R root (e.target I R) →
      phasePairLeftRootResidual I R
        (phasePairComponentRootPath I R root) r e ∈ returnCarrier I) := by
  constructor
  · intro hrows e hs ht
    exact hrows e ((phasePairFiniteInternalEdges_exact I R n root h e).2
      ⟨hs, ht⟩)
  · intro hrows e he
    obtain ⟨hs, ht⟩ :=
      (phasePairFiniteInternalEdges_exact I R n root h e).1 he
    exact hrows e hs ht

/-- Right-history equations are evaluated on the same source-generated list,
not on a separate or guessed transition system. -/
theorem phasePairFiniteRightRows_exact (I : Input A)
    (R : List (List A)) (n : ℕ) (root : PhasePair R)
    (h : phasePairAllRootsSaturated I R n = true) (r : Coord A) :
    (∀ e ∈ phasePairFiniteInternalEdges I R n root,
      phasePairRightRootResidual I R
        (phasePairComponentRootPath I R root) r e ∈ returnCarrier I) ↔
    (∀ e : PhasePairStep I R,
      PhasePairSameComponent I R root e.source →
      PhasePairSameComponent I R root (e.target I R) →
      phasePairRightRootResidual I R
        (phasePairComponentRootPath I R root) r e ∈ returnCarrier I) := by
  constructor
  · intro hrows e hs ht
    exact hrows e ((phasePairFiniteInternalEdges_exact I R n root h e).2
      ⟨hs, ht⟩)
  · intro hrows e he
    obtain ⟨hs, ht⟩ :=
      (phasePairFiniteInternalEdges_exact I R n root h e).1 he
    exact hrows e hs ht

/-- Separate source-derived left and right row solutions imply the difference
row solution on the *same* certified component. The reverse is not claimed. -/
theorem phasePairFiniteOneSided_implyDifference (I : Input A)
    (R : List (List A)) (n : ℕ) (root : PhasePair R)
    (rl rr : Coord A)
    (hl : ∀ e ∈ phasePairFiniteInternalEdges I R n root,
      phasePairLeftRootResidual I R
        (phasePairComponentRootPath I R root) rl e ∈ returnCarrier I)
    (hr : ∀ e ∈ phasePairFiniteInternalEdges I R n root,
      phasePairRightRootResidual I R
        (phasePairComponentRootPath I R root) rr e ∈ returnCarrier I) :
    ∀ e ∈ phasePairFiniteInternalEdges I R n root,
      phasePairRootResidual I R
        (phasePairComponentRootPath I R root) (rl - rr) e ∈ returnCarrier I := by
  intro e he
  rw [phasePairRootResidual_left_sub_right]
  exact (returnCarrier I).sub_mem (hl e he) (hr e he)

/-- Seed relevance can be decided on the already computed finite frontier.
Saturation, not the chosen depth, makes this an all-history statement. -/
def phasePairFiniteSeedRelevant (I : Input A) (R : List (List A))
    (n : ℕ) (a b : A) (root : PhasePair R) : Bool :=
  decide (root ∈ phasePairFrontier I R (phasePairSeeds R a b) n)

theorem phasePairFiniteSeedRelevant_iff (I : Input A)
    (R : List (List A)) (n : ℕ) (a b : A) (root : PhasePair R)
    (h : phasePairFrontier I R (phasePairSeeds R a b) (n + 1) =
      phasePairFrontier I R (phasePairSeeds R a b) n) :
    phasePairFiniteSeedRelevant I R n a b root = true ↔
      PhasePairComponentSeedReach I R a b root := by
  unfold phasePairFiniteSeedRelevant
  rw [decide_eq_true_eq,
    phasePairFrontier_stable_iff_reachable I R (phasePairSeeds R a b) n h]
  exact (phasePairComponentSeedReach_iff_root I R a b root).symm

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Source-word verification at the return-phase boundary

An induced substitution on return words is valid only when the proposed factor sequence
concatenates to the actual substituted return word.  Candidate factorizations are therefore
verified by literal word equality rather than by assuming a greedy-factorization theorem.
The same equality supports both the symbolic and Q-coordinate consequences below. -/

/-- The finite search result is promoted only with an exact reconstruction of
the original source word. Failure remains failure and does not create a phase
edge or an arithmetic witness. -/
def checkedReturnFactors? (I : Input A) (R : List (List A))
    (r : Fin R.length) :
    Option {fs : List (Fin R.length) // IsReturnFactorization I R r fs} :=
  match findReturnFactors? I R r with
  | none => none
  | some fs =>
      if h : fs.flatMap (R.get ·) =
          Foundations.WordSubstitution.substituteWord I.substitution (R.get r) then
        some ⟨fs, h⟩
      else none

/-- Any checked output reconstructs the substituted source return word. -/
theorem checkedReturnFactors_sound (I : Input A) (R : List (List A))
    (r : Fin R.length)
    (fs : {fs : List (Fin R.length) // IsReturnFactorization I R r fs})
    (h : checkedReturnFactors? I R r = some fs) :
    fs.1.flatMap (R.get ·) =
      Foundations.WordSubstitution.substituteWord I.substitution (R.get r) := by
  exact fs.2

/-- The *same* checked factorization intertwines the derived return-word
expansion with the incidence action in the rational-coordinate ambient space.
This identity does not use integral-lattice saturation or an example family. -/
theorem checkedReturnFactors_qnative (I : Input A) (R : List (List A))
    (r : Fin R.length)
    (fs : {fs : List (Fin R.length) // IsReturnFactorization I R r fs})
    (h : checkedReturnFactors? I R r = some fs) :
    word (fs.1.flatMap (R.get ·)) = act I (word (R.get r)) := by
  rw [checkedReturnFactors_sound I R r fs h]
  exact word_substitute I (R.get r)

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## All-depth transport of a checked return substitution

The return alphabet is a finite candidate obtained from the source.  Once each
of its actual substituted words has been checked against the candidate words,
iteration is purely algebraic.  This is **conditional on the finite check**;
it does not assert that bounded marker-orbit discovery has found every return.
-/

/-- The word represented by a sequence of return-word indices. -/
def returnWord (R : List (List A)) (u : List (Fin R.length)) : List A :=
  u.flatMap R.get

/-- A derived return substitution is determined by its actual factor words. -/
def returnStep (R : List (List A)) (F : Fin R.length → List (Fin R.length))
    (u : List (Fin R.length)) : List (Fin R.length) :=
  u.flatMap F

/-- Actual substitution commutes with concatenation of return-word labels
when the one-letter factor equations hold. -/
theorem returnStep_intertwines (I : Input A) (R : List (List A))
    (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    (u : List (Fin R.length)) :
    returnWord R (returnStep R F u) =
      Foundations.WordSubstitution.substituteWord I.substitution (returnWord R u) := by
  induction u with
  | nil =>
      simp [returnWord, returnStep, Foundations.WordSubstitution.substituteWord]
  | cons r u ih =>
      change returnWord R (F r ++ returnStep R F u) =
        Foundations.WordSubstitution.substituteWord I.substitution
          (R.get r ++ returnWord R u)
      have hr : (F r).flatMap R.get =
          Foundations.WordSubstitution.substituteWord I.substitution (R.get r) := hF r
      have hu : (returnStep R F u).flatMap R.get =
          Foundations.WordSubstitution.substituteWord I.substitution (u.flatMap R.get) := by
        exact ih
      simpa [returnWord, List.flatMap_append,
        Foundations.WordSubstitution.substituteWord_append] using
        congrArg₂ List.append hr hu

/-- The actual induced return substitution iterated at any depth. -/
def returnIterate (R : List (List A)) (F : Fin R.length → List (Fin R.length)) :
    ℕ → List (Fin R.length) → List (Fin R.length)
  | 0, u => u
  | n + 1, u => returnStep R F (returnIterate R F n u)

/-- The original substitution iterated on words; no completed semantic
carrier is involved. -/
def sourceWordIterate (I : Input A) : ℕ → List A → List A
  | 0, w => w
  | n + 1, w =>
      Foundations.WordSubstitution.substituteWord I.substitution
        (sourceWordIterate I n w)

/-- Every powered derived word represents exactly its source substitution
power.  The induction uses the same finite checked factor equations at each
stage; no powered factorization is postulated. -/
theorem returnIterate_intertwines (I : Input A) (R : List (List A))
    (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    (n : ℕ) (u : List (Fin R.length)) :
    returnWord R (returnIterate R F n u) =
      sourceWordIterate I n (returnWord R u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change returnWord R (returnStep R F (returnIterate R F n u)) =
        Foundations.WordSubstitution.substituteWord I.substitution
          (sourceWordIterate I n (returnWord R u))
      rw [returnStep_intertwines I R F hF, ih]

/-- The same all-depth equality in the Q-native source-coordinate state. -/
theorem returnIterate_qnative (I : Input A) (R : List (List A))
    (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    (n : ℕ) (u : List (Fin R.length)) :
    word (returnWord R (returnIterate R F n u)) =
      iterate I n (word (returnWord R u)) := by
  rw [returnIterate_intertwines I R F hF]
  induction n with
  | zero => rfl
  | succ n ih =>
      change word (Foundations.WordSubstitution.substituteWord I.substitution
        (sourceWordIterate I n (returnWord R u))) =
        act I (iterate I n (word (returnWord R u)))
      rw [word_substitute, ih]

/-- One checked finite factor collection can be iterated without re-running
factor search or re-elaborating the entire phase observation at each power. -/
structure CheckedReturnAlphabet (I : Input A) (R : List (List A)) where
  factors : Fin R.length → List (Fin R.length)
  verified : ∀ r, IsReturnFactorization I R r (factors r)

theorem CheckedReturnAlphabet.all_depth (I : Input A) (R : List (List A))
    (C : CheckedReturnAlphabet I R) (n : ℕ) (u : List (Fin R.length)) :
    word (returnWord R (returnIterate R C.factors n u)) =
      iterate I n (word (returnWord R u)) :=
  returnIterate_qnative I R C.factors C.verified n u

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## The induced return action as a Q-native intertwining representation

The factor equations are checked on actual source words.  They determine an
incidence action on the *return alphabet*, but that action is not a new input to
the BK machine: it is the incidence of the derived substitution `F`.  The map
from return coordinates to source coordinates is the rational linear extension
of the actual return-word Parikh vectors.  The one-letter factor equations
force its intertwining law on every rational vector, not just on words.
-/

/-- The return incidence is derived from the checked return-word factor map. -/
def returnInput (R : List (List A))
    (F : Fin R.length → List (Fin R.length)) : Input (Fin R.length) :=
  ⟨F⟩

/-- Rationalization of a return-coordinate vector in the original source
coordinates.  No return lattice, integral replacement, or completed carrier
enters the map. -/
def returnCoordinateMap (R : List (List A))
    (x : Coord (Fin R.length)) : Coord A :=
  ∑ r : Fin R.length, x r • word (R.get r)

@[simp] theorem returnCoordinateMap_zero (R : List (List A)) :
    returnCoordinateMap R 0 = 0 := by
  simp [returnCoordinateMap]

theorem returnCoordinateMap_add (R : List (List A))
    (x y : Coord (Fin R.length)) :
    returnCoordinateMap R (x + y) =
      returnCoordinateMap R x + returnCoordinateMap R y := by
  unfold returnCoordinateMap
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem returnCoordinateMap_smul (R : List (List A))
    (c : ℚ) (x : Coord (Fin R.length)) :
    returnCoordinateMap R (c • x) = c • returnCoordinateMap R x := by
  unfold returnCoordinateMap
  simp [Pi.smul_apply, smul_smul, Finset.smul_sum, mul_comm]

@[simp] theorem returnCoordinateMap_basis (R : List (List A))
    (r : Fin R.length) :
    returnCoordinateMap R (basis r) = word (R.get r) := by
  simp [returnCoordinateMap, basis, eq_comm]

/-- A singleton word is the rational coordinate basis vector. -/
theorem word_singleton (r : A) : word [r] = basis r := by
  funext a
  by_cases h : a = r
  · subst a
    simp [word, basis, Foundations.WordSubstitution.parikh, List.count]
  · have h' : r ≠ a := fun hab => h hab.symm
    simp [word, basis, Foundations.WordSubstitution.parikh,
      List.count_cons_of_ne h', h]

/-- Rational realization of an arbitrary derived return word agrees with
expanding its actual source-word labels. -/
theorem returnCoordinateMap_word (R : List (List A))
    (u : List (Fin R.length)) :
    returnCoordinateMap R (word u) = word (returnWord R u) := by
  induction u with
  | nil =>
      simp [returnWord, word_nil]
  | cons r u ih =>
      have hcons : word (r :: u) = basis r + word u := by
        simpa [word_singleton] using word_append [r] u
      change returnCoordinateMap R (word (r :: u)) =
        word (R.get r ++ returnWord R u)
      rw [hcons, returnCoordinateMap_add, returnCoordinateMap_basis, ih,
        word_append]

/-- Every rational vector is a sum of return-coordinate basis vectors, so
one-letter factor identities determine the action on the entire ambient
return-coordinate space. -/
theorem returnCoordinateMap_intertwines (I : Input A)
    (R : List (List A)) (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    (x : Coord (Fin R.length)) :
    returnCoordinateMap R (act (returnInput R F) x) =
      act I (returnCoordinateMap R x) := by
  let J := returnInput R F
  have hone (r : Fin R.length) :
      returnCoordinateMap R (act J (basis r)) =
        act I (returnCoordinateMap R (basis r)) := by
    have hsrc : word (returnWord R (F r)) =
        act I (word (R.get r)) := by
      have hw := returnStep_intertwines I R F hF [r]
      have hw' : returnWord R (F r) =
          Foundations.WordSubstitution.substituteWord I.substitution (R.get r) := by
        simpa [returnStep, returnWord] using hw
      rw [hw']
      exact word_substitute I (R.get r)
    have hletter : word (F r) = act J (basis r) := by
      rw [← word_singleton r]
      simpa [J, returnInput] using word_substitute J [r]
    calc
      returnCoordinateMap R (act J (basis r)) =
          returnCoordinateMap R (word (F r)) := by rw [hletter]
      _ = word (returnWord R (F r)) := returnCoordinateMap_word R (F r)
      _ = act I (word (R.get r)) := hsrc
      _ = act I (returnCoordinateMap R (basis r)) := by
            rw [returnCoordinateMap_basis]
  have hsum (f : Fin R.length → Coord (Fin R.length)) :
      returnCoordinateMap R (∑ r : Fin R.length, f r) =
        ∑ r : Fin R.length, returnCoordinateMap R (f r) := by
    have h (S : Finset (Fin R.length)) :
        returnCoordinateMap R (∑ r ∈ S, f r) =
          ∑ r ∈ S, returnCoordinateMap R (f r) := by
      induction S using Finset.induction_on with
      | empty => simp [returnCoordinateMap_zero]
      | @insert r S hr ih =>
          simp only [Finset.sum_insert hr]
          rw [returnCoordinateMap_add, ih]
    simpa using h Finset.univ
  have hsumAct (f : Fin R.length → Coord (Fin R.length)) :
      act J (∑ r : Fin R.length, f r) =
        ∑ r : Fin R.length, act J (f r) := by
    have h (S : Finset (Fin R.length)) :
        act J (∑ r ∈ S, f r) = ∑ r ∈ S, act J (f r) := by
      induction S using Finset.induction_on with
      | empty => simp [act_zero]
      | @insert r S hr ih =>
          simp only [Finset.sum_insert hr]
          rw [act_add, ih]
    simpa using h Finset.univ
  have hsumSource (f : Fin R.length → Coord A) :
      act I (∑ r : Fin R.length, f r) =
        ∑ r : Fin R.length, act I (f r) := by
    have h (S : Finset (Fin R.length)) :
        act I (∑ r ∈ S, f r) = ∑ r ∈ S, act I (f r) := by
      induction S using Finset.induction_on with
      | empty => simp [act_zero]
      | @insert r S hr ih =>
          simp only [Finset.sum_insert hr]
          rw [act_add, ih]
    simpa using h Finset.univ
  calc
    returnCoordinateMap R (act J x) =
        returnCoordinateMap R (act J
          (∑ r : Fin R.length, x r • basis r)) := by
            rw [← basis_decomposition x]
    _ = returnCoordinateMap R
          (∑ r : Fin R.length, x r • act J (basis r)) := by
            congr 1
            rw [hsumAct]
            apply Finset.sum_congr rfl
            intro r _
            exact act_smul J (x r) (basis r)
    _ = ∑ r : Fin R.length,
          x r • returnCoordinateMap R (act J (basis r)) := by
            rw [hsum]
            apply Finset.sum_congr rfl
            intro r _
            exact returnCoordinateMap_smul R (x r) (act J (basis r))
    _ = ∑ r : Fin R.length,
          x r • act I (returnCoordinateMap R (basis r)) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [hone]
    _ = act I (returnCoordinateMap R x) := by
            have hd : returnCoordinateMap R x =
                ∑ r : Fin R.length,
                  x r • returnCoordinateMap R (basis r) := by
              conv_lhs => rw [basis_decomposition x]
              rw [hsum]
              apply Finset.sum_congr rfl
              intro r _
              exact returnCoordinateMap_smul R (x r) (basis r)
            rw [hd, hsumSource]
            apply Finset.sum_congr rfl
            intro r _
            rw [act_smul]

/-- The induced incidence action and the original source action commute at
*every* substitution depth on every rational return-coordinate vector. -/
theorem returnCoordinateMap_iterate (I : Input A)
    (R : List (List A)) (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    (n : ℕ) (x : Coord (Fin R.length)) :
    returnCoordinateMap R (iterate (returnInput R F) n x) =
      iterate I n (returnCoordinateMap R x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change returnCoordinateMap R
          (act (returnInput R F) (iterate (returnInput R F) n x)) =
        act I (iterate I n (returnCoordinateMap R x))
      rw [returnCoordinateMap_intertwines I R F hF, ih]

/-- The rational return-to-source map preserves subtraction exactly. -/
theorem returnCoordinateMap_sub (R : List (List A))
    (x y : Coord (Fin R.length)) :
    returnCoordinateMap R (x - y) =
      returnCoordinateMap R x - returnCoordinateMap R y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, returnCoordinateMap_add]
  have hneg : returnCoordinateMap R (-y) = -(returnCoordinateMap R y) := by
    have hs := returnCoordinateMap_smul R (-1) y
    simpa using hs
  rw [hneg]

/-- If two return-coordinate histories represent the same Q-native source,
all derived substitution powers continue to represent the same source.  This
uses exact equality, not an unjustified injectivity assumption for the return
coordinate map. -/
theorem returnCoordinateMap_equal_iterate (I : Input A)
    (R : List (List A)) (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    (n : ℕ) (x y : Coord (Fin R.length))
    (hxy : returnCoordinateMap R x = returnCoordinateMap R y) :
    returnCoordinateMap R (iterate (returnInput R F) n x) =
      returnCoordinateMap R (iterate (returnInput R F) n y) := by
  rw [returnCoordinateMap_iterate I R F hF,
    returnCoordinateMap_iterate I R F hF, hxy]

/-- The kernel of the word-realization map is stable under the *derived*
return substitution, even when the return words are linearly dependent. -/
theorem returnCoordinateMap_kernel_iterate (I : Input A)
    (R : List (List A)) (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    (n : ℕ) (x : Coord (Fin R.length))
    (hx : returnCoordinateMap R x = 0) :
    returnCoordinateMap R (iterate (returnInput R F) n x) = 0 := by
  rw [returnCoordinateMap_iterate I R F hF, hx]
  exact iterate_zero_vector I n


/-- The Q-native return-word realization as an additive map. Its target is the
original source-coordinate space, not an auxiliary integral model. -/
def returnCoordinateHom (R : List (List A)) :
    Coord (Fin R.length) →+ Coord A where
  toFun := returnCoordinateMap R
  map_zero' := returnCoordinateMap_zero R
  map_add' := returnCoordinateMap_add R

/-- The exact return relation seen in return coordinates is the inverse image
of the *actual source-generated* return subgroup. This retains the full
additive congruence, including possible nonsaturation and a nontrivial kernel. -/
def returnPulledCarrier (I : Input A) (R : List (List A)) :
    AddSubgroup (Coord (Fin R.length)) :=
  (returnCarrier I).comap (returnCoordinateHom R)

@[simp] theorem returnPulledCarrier_mem (I : Input A)
    (R : List (List A)) (x : Coord (Fin R.length)) :
    x ∈ returnPulledCarrier I R ↔
      returnCoordinateMap R x ∈ returnCarrier I := Iff.rfl

/-- Every source return represented on the return alphabet remains a return
after one derived substitution step. This is a consequence of checked word
factorization, not an independently assumed return-substitution invariant. -/
theorem returnPulledCarrier_act (I : Input A) (R : List (List A))
    (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    {x : Coord (Fin R.length)} (hx : x ∈ returnPulledCarrier I R) :
    act (returnInput R F) x ∈ returnPulledCarrier I R := by
  rw [returnPulledCarrier_mem,
    returnCoordinateMap_intertwines I R F hF]
  exact act_return_mem I hx

/-- Forward closure holds at every induced return depth. -/
theorem returnPulledCarrier_iterate (I : Input A) (R : List (List A))
    (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    (n : ℕ) {x : Coord (Fin R.length)}
    (hx : x ∈ returnPulledCarrier I R) :
    iterate (returnInput R F) n x ∈ returnPulledCarrier I R := by
  induction n with
  | zero => exact hx
  | succ n ih =>
      exact returnPulledCarrier_act I R F hF ih

/-- Return congruence of return-coordinate histories is exactly congruence
of their images in the source-generated Q-native carrier. -/
theorem returnPulledCarrier_difference (I : Input A) (R : List (List A))
    (x y : Coord (Fin R.length)) :
    x - y ∈ returnPulledCarrier I R ↔
      returnCoordinateMap R x - returnCoordinateMap R y ∈ returnCarrier I := by
  rw [returnPulledCarrier_mem, returnCoordinateMap_sub]

/-- Induced substitution preserves this exact congruence at all depths, even
when the word-realization map is noninjective. -/
theorem returnPulledCarrier_difference_iterate (I : Input A)
    (R : List (List A)) (F : Fin R.length → List (Fin R.length))
    (hF : ∀ r, IsReturnFactorization I R r (F r))
    (n : ℕ) {x y : Coord (Fin R.length)}
    (hxy : x - y ∈ returnPulledCarrier I R) :
    iterate (returnInput R F) n x - iterate (returnInput R F) n y ∈
      returnPulledCarrier I R := by
  rw [← iterate_sub]
  exact returnPulledCarrier_iterate I R F hF n hxy

/-- A zero-realization relation is, in particular, an actual return
congruence. The converse is not claimed. -/
theorem returnCoordinateMap_kernel_return (I : Input A)
    (R : List (List A)) {x : Coord (Fin R.length)}
    (hx : returnCoordinateMap R x = 0) :
    x ∈ returnPulledCarrier I R := by
  rw [returnPulledCarrier_mem, hx]
  exact (returnCarrier I).zero_mem

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## All-depth naturality of source-generated return phases

The canonical return-phase system retains *occurrence addresses*, not just
return-word indices.  The one-step projection is a finite letter-for-letter
comparison against the original substitution image.  Once that comparison is
proved from the actual image, every depth follows by induction: no further
phase-power evaluation or independently selected powered phase system is
necessary.  The resulting induction proves return-phase naturality at every depth from
the one-step source-word identity.
-/

/-- Project the complete return-word/offset genealogy into source letters. -/
def phaseProjectedWord (R : List (List A))
    (u : List (ReturnPhase R)) : List A :=
  u.map (phaseLetter R)

/-- Iterate a fixed, actual phase-image function; no powered images are
supplied independently. -/
def phaseWordStep (R : List (List A))
    (G : ReturnPhase R → List (ReturnPhase R))
    (u : List (ReturnPhase R)) : List (ReturnPhase R) :=
  u.flatMap G

def phaseWordIterate (R : List (List A))
    (G : ReturnPhase R → List (ReturnPhase R)) :
    ℕ → List (ReturnPhase R) → List (ReturnPhase R)
  | 0, u => u
  | n + 1, u => phaseWordStep R G (phaseWordIterate R G n u)

/-- One-step phase projection propagates from a single phase address to every
finite phase word by an explicit concatenation induction. -/
theorem phaseWordStep_projects (I : Input A) (R : List (List A))
    (G : ReturnPhase R → List (ReturnPhase R))
    (hG : ∀ p, phaseProjectedWord R (G p) =
      I.substitution (phaseLetter R p))
    (u : List (ReturnPhase R)) :
    phaseProjectedWord R (phaseWordStep R G u) =
      Foundations.WordSubstitution.substituteWord I.substitution
        (phaseProjectedWord R u) := by
  induction u with
  | nil =>
      simp [phaseProjectedWord, phaseWordStep,
        Foundations.WordSubstitution.substituteWord]
  | cons p u ih =>
      change phaseProjectedWord R (G p ++ phaseWordStep R G u) =
        Foundations.WordSubstitution.substituteWord I.substitution
          (phaseLetter R p :: phaseProjectedWord R u)
      calc
        phaseProjectedWord R (G p ++ phaseWordStep R G u) =
            phaseProjectedWord R (G p) ++
              phaseProjectedWord R (phaseWordStep R G u) := by
                simp [phaseProjectedWord]
        _ = I.substitution (phaseLetter R p) ++
            Foundations.WordSubstitution.substituteWord I.substitution
              (phaseProjectedWord R u) := by rw [hG p, ih]
        _ = Foundations.WordSubstitution.substituteWord I.substitution
              (phaseLetter R p :: phaseProjectedWord R u) := rfl


/-- All-depth source-word projection of the *same* finite phase genealogy. -/
theorem phaseWordIterate_projects (I : Input A) (R : List (List A))
    (G : ReturnPhase R → List (ReturnPhase R))
    (hG : ∀ p, phaseProjectedWord R (G p) =
      I.substitution (phaseLetter R p))
    (n : ℕ) (u : List (ReturnPhase R)) :
    phaseProjectedWord R (phaseWordIterate R G n u) =
      sourceWordIterate I n (phaseProjectedWord R u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change phaseProjectedWord R
          (phaseWordStep R G (phaseWordIterate R G n u)) =
        Foundations.WordSubstitution.substituteWord I.substitution
          (sourceWordIterate I n (phaseProjectedWord R u))
      rw [phaseWordStep_projects I R G hG, ih]

/-- The identical phase genealogy also intertwines every depth of the Q-native
source incidence action.  This does not invoke completed geometry. -/
theorem phaseWordIterate_qnative (I : Input A) (R : List (List A))
    (G : ReturnPhase R → List (ReturnPhase R))
    (hG : ∀ p, phaseProjectedWord R (G p) =
      I.substitution (phaseLetter R p))
    (n : ℕ) (u : List (ReturnPhase R)) :
    word (phaseProjectedWord R (phaseWordIterate R G n u)) =
      iterate I n (word (phaseProjectedWord R u)) := by
  rw [phaseWordIterate_projects I R G hG]
  induction n with
  | zero => rfl
  | succ n ih =>
      change word (Foundations.WordSubstitution.substituteWord I.substitution
        (sourceWordIterate I n (phaseProjectedWord R u))) =
        act I (iterate I n (word (phaseProjectedWord R u)))
      rw [word_substitute, ih]

/-- Actual phase images have a deterministic default only for failed searches.
The following finite check does *not* silently accept that default: failure
is excluded by the proof's `some` clause. -/
def phaseImageOrEmpty (I : Input A) (R : List (List A))
    (p : ReturnPhase R) : List (ReturnPhase R) :=
  (phaseImage? I R p).getD []

/-- Checked actual one-step images, with factorization failure explicit, give
all-depth naturality for their actual projected genealogy. -/
theorem phaseImageOrEmpty_all_depth (I : Input A) (R : List (List A))
    (h : ∀ p : ReturnPhase R,
      ∃ image : List (ReturnPhase R),
        phaseImage? I R p = some image ∧
        phaseProjectedWord R image = I.substitution (phaseLetter R p))
    (n : ℕ) (u : List (ReturnPhase R)) :
    word (phaseProjectedWord R
      (phaseWordIterate R (phaseImageOrEmpty I R) n u)) =
      iterate I n (word (phaseProjectedWord R u)) := by
  have hstep (p : ReturnPhase R) :
      phaseProjectedWord R (phaseImageOrEmpty I R p) =
        I.substitution (phaseLetter R p) := by
    obtain ⟨image, hi, hp⟩ := h p
    unfold phaseImageOrEmpty
    rw [hi]
    exact hp
  exact phaseWordIterate_qnative I R (phaseImageOrEmpty I R) hstep n u


/-- One finite, source-derived check replaces repeated phase-power evaluation.
It rejects missing factorization, not just a mismatching projected word. -/
def phaseProjectionCheck (I : Input A) (R : List (List A)) : Bool :=
  (phaseAddresses R).all fun p =>
    match phaseImage? I R p with
    | none => false
    | some image => decide
        (phaseProjectedWord R image = I.substitution (phaseLetter R p))

/-- A successful finite check establishes the exact one-step identity for
*every* phase address; the list of addresses is proved exhaustive. -/
theorem phaseProjectionCheck_sound (I : Input A) (R : List (List A))
    (h : phaseProjectionCheck I R = true) (p : ReturnPhase R) :
    ∃ image : List (ReturnPhase R),
      phaseImage? I R p = some image ∧
      phaseProjectedWord R image = I.substitution (phaseLetter R p) := by
  unfold phaseProjectionCheck at h
  have hp' : (match phaseImage? I R p with
      | none => false
      | some image => decide
          (phaseProjectedWord R image = I.substitution (phaseLetter R p))) = true :=
    (List.all_eq_true.mp h) p (phaseAddresses_complete R p)
  cases hi : phaseImage? I R p with
  | none => simp [hi] at hp'
  | some image =>
      refine ⟨image, rfl, ?_⟩
      simpa [hi] using hp'

/-- The finite phase projection check provides all-depth, exact Q-native
naturality, without reevaluating any powered return tower. -/
theorem phaseProjectionCheck_all_depth (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (n : ℕ) (u : List (ReturnPhase R)) :
    word (phaseProjectedWord R
      (phaseWordIterate R (phaseImageOrEmpty I R) n u)) =
      iterate I n (word (phaseProjectedWord R u)) := by
  exact phaseImageOrEmpty_all_depth I R
    (phaseProjectionCheck_sound I R h) n u


/-- The same one-time phase check transports complete *paired* word
displacements. No phase/contact evaluation is rerun for each power. -/
theorem phaseProjectionCheck_paired_displacement (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (n : ℕ) (left right : List (ReturnPhase R)) :
    word (phaseProjectedWord R
      (phaseWordIterate R (phaseImageOrEmpty I R) n left)) -
    word (phaseProjectedWord R
      (phaseWordIterate R (phaseImageOrEmpty I R) n right)) =
      iterate I n (word (phaseProjectedWord R left) -
        word (phaseProjectedWord R right)) := by
  rw [phaseProjectionCheck_all_depth I R h n left,
    phaseProjectionCheck_all_depth I R h n right,
    iterate_sub]

/-- Source-generated return congruence of projected phase words is preserved
at every induced power, with no appeal to coincidence or finite-place
completion. -/
theorem phaseProjectionCheck_paired_return (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (n : ℕ) (left right : List (ReturnPhase R))
    (hreturn : word (phaseProjectedWord R left) -
      word (phaseProjectedWord R right) ∈ returnCarrier I) :
    word (phaseProjectedWord R
      (phaseWordIterate R (phaseImageOrEmpty I R) n left)) -
    word (phaseProjectedWord R
      (phaseWordIterate R (phaseImageOrEmpty I R) n right)) ∈
        returnCarrier I := by
  rw [phaseProjectionCheck_paired_displacement I R h]
  exact iterate_return_mem I n hreturn

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Q-native linear realization of the complete phase alphabet

The return-word/offset alphabet is derived from the same checked genealogy as
its projected source letters.  The following linear map is the rational
extension of those actual letters; it is not a new arithmetic input.  Its
kernel is retained, and the pulled return carrier remains the source-generated
relation rather than the rational span of observed contacts. -/

/-- The incidence action of the actual one-step phase genealogy. -/
def phaseInput (R : List (List A))
    (G : ReturnPhase R → List (ReturnPhase R)) : Input (ReturnPhase R) :=
  ⟨G⟩

/-- Send each rational phase-coordinate basis vector to its actual source
letter.  Multiple phase addresses of the same letter need not be identified
inside the phase state itself. -/
def phaseCoordinateMap (R : List (List A))
    (x : Coord (ReturnPhase R)) : Coord A :=
  ∑ p : ReturnPhase R, x p • basis (phaseLetter R p)

@[simp] theorem phaseCoordinateMap_zero (R : List (List A)) :
    phaseCoordinateMap R 0 = 0 := by
  simp [phaseCoordinateMap]

theorem phaseCoordinateMap_add (R : List (List A))
    (x y : Coord (ReturnPhase R)) :
    phaseCoordinateMap R (x + y) =
      phaseCoordinateMap R x + phaseCoordinateMap R y := by
  unfold phaseCoordinateMap
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem phaseCoordinateMap_smul (R : List (List A))
    (c : ℚ) (x : Coord (ReturnPhase R)) :
    phaseCoordinateMap R (c • x) = c • phaseCoordinateMap R x := by
  unfold phaseCoordinateMap
  simp [Pi.smul_apply, smul_smul, Finset.smul_sum, mul_comm]

@[simp] theorem phaseCoordinateMap_basis (R : List (List A))
    (p : ReturnPhase R) :
    phaseCoordinateMap R (basis p) = basis (phaseLetter R p) := by
  simp [phaseCoordinateMap, basis, eq_comm]

/-- Actual word projection is the restriction of the rational linear map to
finite phase words. -/
theorem phaseCoordinateMap_word (R : List (List A))
    (u : List (ReturnPhase R)) :
    phaseCoordinateMap R (word u) = word (phaseProjectedWord R u) := by
  induction u with
  | nil => simp [phaseProjectedWord, word_nil]
  | cons p u ih =>
      have hc : word (p :: u) = basis p + word u := by
        simpa [word_singleton] using word_append [p] u
      change phaseCoordinateMap R (word (p :: u)) =
        word (phaseLetter R p :: phaseProjectedWord R u)
      rw [hc, phaseCoordinateMap_add, phaseCoordinateMap_basis, ih]
      simpa [word_singleton] using
        (word_append [phaseLetter R p] (phaseProjectedWord R u)).symm

/-- The source-derived one-letter projection equations determine the phase
incidence action on *every rational coordinate vector*. -/
theorem phaseCoordinateMap_intertwines (I : Input A)
    (R : List (List A))
    (G : ReturnPhase R → List (ReturnPhase R))
    (hG : ∀ p, phaseProjectedWord R (G p) =
      I.substitution (phaseLetter R p))
    (x : Coord (ReturnPhase R)) :
    phaseCoordinateMap R (act (phaseInput R G) x) =
      act I (phaseCoordinateMap R x) := by
  let J := phaseInput R G
  have hone (p : ReturnPhase R) :
      phaseCoordinateMap R (act J (basis p)) =
        act I (phaseCoordinateMap R (basis p)) := by
    have hd : word (G p) = act J (basis p) := by
      rw [← word_singleton p]
      simpa [J, phaseInput] using word_substitute J [p]
    calc
      phaseCoordinateMap R (act J (basis p)) =
          phaseCoordinateMap R (word (G p)) := by rw [hd]
      _ = word (phaseProjectedWord R (G p)) :=
            phaseCoordinateMap_word R (G p)
      _ = word (I.substitution (phaseLetter R p)) := by rw [hG p]
      _ = act I (basis (phaseLetter R p)) := by
            rw [← word_singleton (phaseLetter R p)]
            simpa using word_substitute I [phaseLetter R p]
      _ = act I (phaseCoordinateMap R (basis p)) := by
            rw [phaseCoordinateMap_basis]
  have hmapSum (f : ReturnPhase R → Coord (ReturnPhase R)) :
      phaseCoordinateMap R (∑ p : ReturnPhase R, f p) =
        ∑ p : ReturnPhase R, phaseCoordinateMap R (f p) := by
    have h (S : Finset (ReturnPhase R)) :
        phaseCoordinateMap R (∑ p ∈ S, f p) =
          ∑ p ∈ S, phaseCoordinateMap R (f p) := by
      induction S using Finset.induction_on with
      | empty => simp [phaseCoordinateMap_zero]
      | @insert p S hp ih =>
          simp only [Finset.sum_insert hp]
          rw [phaseCoordinateMap_add, ih]
    simpa using h Finset.univ
  have hactSum (K : Input (ReturnPhase R))
      (f : ReturnPhase R → Coord (ReturnPhase R)) :
      act K (∑ p : ReturnPhase R, f p) =
        ∑ p : ReturnPhase R, act K (f p) := by
    have h (S : Finset (ReturnPhase R)) :
        act K (∑ p ∈ S, f p) = ∑ p ∈ S, act K (f p) := by
      induction S using Finset.induction_on with
      | empty => simp [act_zero]
      | @insert p S hp ih =>
          simp only [Finset.sum_insert hp]
          rw [act_add, ih]
    simpa using h Finset.univ
  have hsourceSum (f : ReturnPhase R → Coord A) :
      act I (∑ p : ReturnPhase R, f p) =
        ∑ p : ReturnPhase R, act I (f p) := by
    have h (S : Finset (ReturnPhase R)) :
        act I (∑ p ∈ S, f p) = ∑ p ∈ S, act I (f p) := by
      induction S using Finset.induction_on with
      | empty => simp [act_zero]
      | @insert p S hp ih =>
          simp only [Finset.sum_insert hp]
          rw [act_add, ih]
    simpa using h Finset.univ
  calc
    phaseCoordinateMap R (act J x) =
        phaseCoordinateMap R (act J
          (∑ p : ReturnPhase R, x p • basis p)) := by
          rw [← basis_decomposition x]
    _ = phaseCoordinateMap R
          (∑ p : ReturnPhase R, x p • act J (basis p)) := by
          congr 1
          rw [hactSum]
          apply Finset.sum_congr rfl
          intro p _
          exact act_smul J (x p) (basis p)
    _ = ∑ p : ReturnPhase R,
          x p • phaseCoordinateMap R (act J (basis p)) := by
          rw [hmapSum]
          apply Finset.sum_congr rfl
          intro p _
          exact phaseCoordinateMap_smul R (x p) (act J (basis p))
    _ = ∑ p : ReturnPhase R,
          x p • act I (phaseCoordinateMap R (basis p)) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [hone]
    _ = act I (phaseCoordinateMap R x) := by
          have hd : phaseCoordinateMap R x =
              ∑ p : ReturnPhase R,
                x p • phaseCoordinateMap R (basis p) := by
            conv_lhs => rw [basis_decomposition x]
            rw [hmapSum]
            apply Finset.sum_congr rfl
            intro p _
            exact phaseCoordinateMap_smul R (x p) (basis p)
          rw [hd, hsourceSum]
          apply Finset.sum_congr rfl
          intro p _
          rw [act_smul]

/-- All powered phase-coordinate actions commute with their source incidence
without reevaluating any powered phase word. -/
theorem phaseCoordinateMap_iterate (I : Input A)
    (R : List (List A))
    (G : ReturnPhase R → List (ReturnPhase R))
    (hG : ∀ p, phaseProjectedWord R (G p) =
      I.substitution (phaseLetter R p))
    (n : ℕ) (x : Coord (ReturnPhase R)) :
    phaseCoordinateMap R (iterate (phaseInput R G) n x) =
      iterate I n (phaseCoordinateMap R x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change phaseCoordinateMap R
          (act (phaseInput R G) (iterate (phaseInput R G) n x)) =
        act I (iterate I n (phaseCoordinateMap R x))
      rw [phaseCoordinateMap_intertwines I R G hG, ih]

/-- The finite checked genealogy supplies the complete rational intertwiner,
not merely the word-level identity. -/
theorem phaseProjectionCheck_coordinate_iterate (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (n : ℕ) (x : Coord (ReturnPhase R)) :
    phaseCoordinateMap R
      (iterate (phaseInput R (phaseImageOrEmpty I R)) n x) =
      iterate I n (phaseCoordinateMap R x) := by
  have hstep (p : ReturnPhase R) :
      phaseProjectedWord R (phaseImageOrEmpty I R p) =
        I.substitution (phaseLetter R p) := by
    obtain ⟨image, hi, hp⟩ := phaseProjectionCheck_sound I R h p
    unfold phaseImageOrEmpty
    rw [hi]
    exact hp
  exact phaseCoordinateMap_iterate I R (phaseImageOrEmpty I R) hstep n x

/-- The actual return relation, pulled back to phase coordinates. -/
def phasePulledCarrier (I : Input A) (R : List (List A)) :
    AddSubgroup (Coord (ReturnPhase R)) :=
  (returnCarrier I).comap
    { toFun := phaseCoordinateMap R
      map_zero' := phaseCoordinateMap_zero R
      map_add' := phaseCoordinateMap_add R }

/-- The finite projection check proves that the phase pullback carrier is
forward invariant; no quotient is replaced by its rational span. -/
theorem phasePulledCarrier_iterate (I : Input A) (R : List (List A))
    (h : phaseProjectionCheck I R = true) (n : ℕ)
    {x : Coord (ReturnPhase R)} (hx : x ∈ phasePulledCarrier I R) :
    iterate (phaseInput R (phaseImageOrEmpty I R)) n x ∈
      phasePulledCarrier I R := by
  change phaseCoordinateMap R
    (iterate (phaseInput R (phaseImageOrEmpty I R)) n x) ∈ returnCarrier I
  rw [phaseProjectionCheck_coordinate_iterate I R h]
  exact iterate_return_mem I n hx

/-- The kernel of phase realization is retained and invariant under every
checked derived substitution power. -/
theorem phaseCoordinateMap_kernel_iterate (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (n : ℕ) {x : Coord (ReturnPhase R)}
    (hx : phaseCoordinateMap R x = 0) :
    phaseCoordinateMap R
      (iterate (phaseInput R (phaseImageOrEmpty I R)) n x) = 0 := by
  rw [phaseProjectionCheck_coordinate_iterate I R h, hx]
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ, ih, act_zero]

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Exact subtraction is preserved by the phase-to-source rational map. -/
theorem phaseCoordinateMap_sub (R : List (List A))
    (x y : Coord (ReturnPhase R)) :
    phaseCoordinateMap R (x - y) =
      phaseCoordinateMap R x - phaseCoordinateMap R y := by
  unfold phaseCoordinateMap
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- A pair of phase-coordinate states represents an actual source return
exactly when its difference lies in the pulled-back return carrier. -/
theorem phasePulledCarrier_difference (I : Input A) (R : List (List A))
    (x y : Coord (ReturnPhase R)) :
    x - y ∈ phasePulledCarrier I R ↔
      phaseCoordinateMap R x - phaseCoordinateMap R y ∈ returnCarrier I := by
  change phaseCoordinateMap R (x - y) ∈ returnCarrier I ↔ _
  rw [phaseCoordinateMap_sub]

/-- Both individual phase histories can be substituted without changing their
actual source return relation. -/
theorem phasePulledCarrier_difference_iterate (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (n : ℕ) {x y : Coord (ReturnPhase R)}
    (hxy : x - y ∈ phasePulledCarrier I R) :
    iterate (phaseInput R (phaseImageOrEmpty I R)) n x -
      iterate (phaseInput R (phaseImageOrEmpty I R)) n y ∈
        phasePulledCarrier I R := by
  rw [← iterate_sub]
  exact phasePulledCarrier_iterate I R h n hxy

/-- Repeated phase occurrences of one source letter are identified by the
source realization, but not equated as symbolic phase addresses. -/
theorem phaseCoordinateMap_same_letter (R : List (List A))
    (p q : ReturnPhase R) (hpq : phaseLetter R p = phaseLetter R q) :
    phaseCoordinateMap R (basis p - basis q) = 0 := by
  rw [phaseCoordinateMap_sub, phaseCoordinateMap_basis,
    phaseCoordinateMap_basis, hpq, sub_self]

/-- The preceding zero-realization relation is also a genuine pulled return
relation; no converse or rational-span collapse is asserted. -/
theorem phasePulledCarrier_same_letter (I : Input A) (R : List (List A))
    (p q : ReturnPhase R) (hpq : phaseLetter R p = phaseLetter R q) :
    basis p - basis q ∈ phasePulledCarrier I R := by
  change phaseCoordinateMap R (basis p - basis q) ∈ returnCarrier I
  rw [phaseCoordinateMap_same_letter R p q hpq]
  exact (returnCarrier I).zero_mem

/-- The phase-word and phase-coordinate realizations agree after every derived
substitution power, by the previously checked finite projection. -/
theorem phaseProjectionCheck_coordinate_word (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (n : ℕ) (u : List (ReturnPhase R)) :
    phaseCoordinateMap R
      (iterate (phaseInput R (phaseImageOrEmpty I R)) n (word u)) =
      word (phaseProjectedWord R
        (phaseWordIterate R (phaseImageOrEmpty I R) n u)) := by
  rw [phaseProjectionCheck_coordinate_iterate I R h,
    phaseCoordinateMap_word,
    phaseProjectionCheck_all_depth I R h]

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Source-letter coverage is the precise finite condition under which the
candidate phase alphabet realizes all rational source coordinates.  It is not
claimed merely from a bounded marker-return search. -/
def PhaseCoversLetters (R : List (List A)) : Prop :=
  ∀ a : A, ∃ p : ReturnPhase R, phaseLetter R p = a

/-- The phase-coordinate map has full range exactly when the finite candidate
alphabet contains an occurrence of every source letter: the forward direction
is constructive in rational basis coordinates. -/
theorem phaseCoordinateMap_surjective_of_covers (R : List (List A))
    (hc : PhaseCoversLetters R) : Function.Surjective (phaseCoordinateMap R) := by
  classical
  intro x
  let p : A → ReturnPhase R := fun a => Classical.choose (hc a)
  have hp (a : A) : phaseLetter R (p a) = a :=
    Classical.choose_spec (hc a)
  refine ⟨∑ a : A, x a • basis (p a), ?_⟩
  have hsum (f : A → Coord (ReturnPhase R)) :
      phaseCoordinateMap R (∑ a : A, f a) =
        ∑ a : A, phaseCoordinateMap R (f a) := by
    have h (S : Finset A) :
        phaseCoordinateMap R (∑ a ∈ S, f a) =
          ∑ a ∈ S, phaseCoordinateMap R (f a) := by
      induction S using Finset.induction_on with
      | empty => simp [phaseCoordinateMap_zero]
      | @insert a S ha ih =>
          simp only [Finset.sum_insert ha]
          rw [phaseCoordinateMap_add, ih]
    simpa using h Finset.univ
  calc
    phaseCoordinateMap R (∑ a : A, x a • basis (p a)) =
        ∑ a : A, phaseCoordinateMap R (x a • basis (p a)) := hsum _
    _ = ∑ a : A, x a • basis a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [phaseCoordinateMap_smul, phaseCoordinateMap_basis, hp]
    _ = x := (basis_decomposition x).symm

/-- If a source letter has no phase address, its rational coordinate is zero
for every phase realization.  This is the exact obstruction to surjectivity,
not a numerical rank guess. -/
theorem phaseCoordinateMap_missing_letter (R : List (List A))
    (a : A) (ha : ∀ p : ReturnPhase R, phaseLetter R p ≠ a)
    (x : Coord (ReturnPhase R)) :
    phaseCoordinateMap R x a = 0 := by
  have hp (p : ReturnPhase R) : a ≠ phaseLetter R p := (ha p).symm
  simp [phaseCoordinateMap, basis, Pi.smul_apply, hp]

/-- The criterion is also necessary: a source basis vector cannot be realized
without an actual phase address for its letter. -/
theorem phaseCoordinateMap_covers_of_surjective (R : List (List A))
    (hs : Function.Surjective (phaseCoordinateMap R)) : PhaseCoversLetters R := by
  intro a
  by_contra hmissing
  have ha : ∀ p : ReturnPhase R, phaseLetter R p ≠ a := by
    intro p hp
    exact hmissing ⟨p, hp⟩
  obtain ⟨x, hx⟩ := hs (basis a)
  have hz := phaseCoordinateMap_missing_letter R a ha x
  rw [hx] at hz
  have hone : basis a a = (1 : ℚ) := by simp [basis]
  rw [hone] at hz
  norm_num at hz

/-- No candidate-return completeness is silently inserted: surjectivity is
logically equivalent to actual letter coverage, independent of coincidence. -/
theorem phaseCoordinateMap_surjective_iff (R : List (List A)) :
    Function.Surjective (phaseCoordinateMap R) ↔ PhaseCoversLetters R :=
  ⟨phaseCoordinateMap_covers_of_surjective R,
   phaseCoordinateMap_surjective_of_covers R⟩

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Explicit rational section and the phase-realization defect

A finite letter-coverage witness selects actual phase addresses.  Its linear
extension is a section of source realization.  Substitution may change the
selected address, but the resulting defect is in the *actual kernel*, and
therefore in the pulled-back source return relation.  No phase alphabet is
identified with its source alphabet, and no integral saturation is assumed. -/

/-- Rational-coordinate lift using one actual phase address for every letter. -/
def phaseSection (R : List (List A))
    (pick : A → ReturnPhase R) (x : Coord A) :
    Coord (ReturnPhase R) :=
  ∑ a : A, x a • basis (pick a)

theorem phaseSection_add (R : List (List A))
    (pick : A → ReturnPhase R) (x y : Coord A) :
    phaseSection R pick (x + y) =
      phaseSection R pick x + phaseSection R pick y := by
  simp only [phaseSection, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem phaseSection_neg (R : List (List A))
    (pick : A → ReturnPhase R) (x : Coord A) :
    phaseSection R pick (-x) = -phaseSection R pick x := by
  simp only [phaseSection, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem phaseSection_sub (R : List (List A))
    (pick : A → ReturnPhase R) (x y : Coord A) :
    phaseSection R pick (x - y) =
      phaseSection R pick x - phaseSection R pick y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, phaseSection_add,
    phaseSection_neg]

theorem phaseSection_smul (R : List (List A))
    (pick : A → ReturnPhase R) (c : ℚ) (x : Coord A) :
    phaseSection R pick (c • x) = c • phaseSection R pick x := by
  simp [phaseSection, Pi.smul_apply, smul_smul, Finset.smul_sum]

/-- Projection of the selected rational lift is the original source vector. -/
theorem phaseCoordinateMap_section (R : List (List A))
    (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (x : Coord A) :
    phaseCoordinateMap R (phaseSection R pick x) = x := by
  have hsum (f : A → Coord (ReturnPhase R)) :
      phaseCoordinateMap R (∑ a : A, f a) =
        ∑ a : A, phaseCoordinateMap R (f a) := by
    have h (S : Finset A) :
        phaseCoordinateMap R (∑ a ∈ S, f a) =
          ∑ a ∈ S, phaseCoordinateMap R (f a) := by
      induction S using Finset.induction_on with
      | empty => simp [phaseCoordinateMap_zero]
      | @insert a S ha ih =>
          simp only [Finset.sum_insert ha]
          rw [phaseCoordinateMap_add, ih]
    simpa using h Finset.univ
  unfold phaseSection
  rw [hsum]
  calc
    (∑ a : A, phaseCoordinateMap R (x a • basis (pick a))) =
        ∑ a : A, x a • basis a := by
          apply Finset.sum_congr rfl
          intro a _
          rw [phaseCoordinateMap_smul, phaseCoordinateMap_basis, hpick]
    _ = x := (basis_decomposition x).symm

/-- Every phase vector splits into its selected source lift and a kernel
coordinate.  In particular, the phase map need not be injective. -/
theorem phaseSection_kernel_remainder (R : List (List A))
    (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (x : Coord (ReturnPhase R)) :
    phaseCoordinateMap R
      (x - phaseSection R pick (phaseCoordinateMap R x)) = 0 := by
  rw [phaseCoordinateMap_sub, phaseCoordinateMap_section R pick hpick,
    sub_self]

/-- Different valid phase selections give representatives of the same source
vector, with their difference in the actual phase-realization kernel. -/
theorem phaseSection_choices_kernel (R : List (List A))
    (pick₁ pick₂ : A → ReturnPhase R)
    (h₁ : ∀ a, phaseLetter R (pick₁ a) = a)
    (h₂ : ∀ a, phaseLetter R (pick₂ a) = a)
    (x : Coord A) :
    phaseCoordinateMap R
      (phaseSection R pick₁ x - phaseSection R pick₂ x) = 0 := by
  rw [phaseCoordinateMap_sub,
    phaseCoordinateMap_section R pick₁ h₁,
    phaseCoordinateMap_section R pick₂ h₂, sub_self]

/-- The selected lift reflects precisely the genuine source-return relation. -/
theorem phaseSection_return_iff (I : Input A) (R : List (List A))
    (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (x y : Coord A) :
    phaseSection R pick x - phaseSection R pick y ∈
      phasePulledCarrier I R ↔ x - y ∈ returnCarrier I := by
  rw [phasePulledCarrier_difference, phaseCoordinateMap_section R pick hpick,
    phaseCoordinateMap_section R pick hpick]

/-- The phase action on the chosen source lift agrees with the selected lift
of source substitution up to the *kernel*, not by an invented equality of
phase addresses. -/
theorem phaseSection_intertwining_defect (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (x : Coord A) :
    phaseCoordinateMap R
      (act (phaseInput R (phaseImageOrEmpty I R)) (phaseSection R pick x) -
        phaseSection R pick (act I x)) = 0 := by
  have hG (p : ReturnPhase R) :
      phaseProjectedWord R (phaseImageOrEmpty I R p) =
        I.substitution (phaseLetter R p) := by
    obtain ⟨image, hi, hp⟩ := phaseProjectionCheck_sound I R h p
    unfold phaseImageOrEmpty
    rw [hi]
    exact hp
  rw [phaseCoordinateMap_sub,
    phaseCoordinateMap_intertwines I R (phaseImageOrEmpty I R) hG,
    phaseCoordinateMap_section R pick hpick,
    phaseCoordinateMap_section R pick hpick, sub_self]

/-- The same section defect remains in the source-realization kernel after
*every* substitution depth.  No powered phase genealogy is recomputed. -/
theorem phaseSection_iterate_defect (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (n : ℕ) (x : Coord A) :
    phaseCoordinateMap R
      (iterate (phaseInput R (phaseImageOrEmpty I R)) n (phaseSection R pick x) -
        phaseSection R pick (iterate I n x)) = 0 := by
  rw [phaseCoordinateMap_sub,
    phaseProjectionCheck_coordinate_iterate I R h,
    phaseCoordinateMap_section R pick hpick,
    phaseCoordinateMap_section R pick hpick, sub_self]

/-- The exact kernel defect is, in particular, a return congruence in the
source-generated pulled carrier, without rationalizing its additive subgroup. -/
theorem phaseSection_iterate_return (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (n : ℕ) (x : Coord A) :
    iterate (phaseInput R (phaseImageOrEmpty I R)) n (phaseSection R pick x) -
      phaseSection R pick (iterate I n x) ∈ phasePulledCarrier I R := by
  change phaseCoordinateMap R _ ∈ returnCarrier I
  rw [phaseSection_iterate_defect I R h pick hpick]
  exact (returnCarrier I).zero_mem

end Foundations.Substitutions.Dynamics.ProperReturnProcess

namespace Foundations.Substitutions.Dynamics.ProperReturnProcess

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Source representatives of complete phase return classes -/

/-- Every phase coordinate differs from its selected source representative by
an actual pulled-back return.  This uses kernel inclusion, not a rational-span
identification or an assumption of injectivity. -/
theorem phaseSection_representative_return (I : Input A)
    (R : List (List A)) (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (x : Coord (ReturnPhase R)) :
    x - phaseSection R pick (phaseCoordinateMap R x) ∈
      phasePulledCarrier I R := by
  change phaseCoordinateMap R _ ∈ returnCarrier I
  rw [phaseSection_kernel_remainder R pick hpick]
  exact (returnCarrier I).zero_mem

/-- The source representative of a phase coordinate has exactly the same
source realization and is idempotent as a representative selection. -/
theorem phaseSection_representative_idempotent (R : List (List A))
    (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (x : Coord (ReturnPhase R)) :
    phaseSection R pick
      (phaseCoordinateMap R (phaseSection R pick (phaseCoordinateMap R x))) =
      phaseSection R pick (phaseCoordinateMap R x) := by
  rw [phaseCoordinateMap_section R pick hpick]

/-- A phase return class is determined by its source return class even if the
phase-coordinate realization has a nontrivial kernel. -/
theorem phaseSection_compare_representatives (I : Input A)
    (R : List (List A)) (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (x y : Coord (ReturnPhase R)) :
    x - y ∈ phasePulledCarrier I R ↔
      phaseSection R pick (phaseCoordinateMap R x) -
        phaseSection R pick (phaseCoordinateMap R y) ∈
          phasePulledCarrier I R := by
  rw [phasePulledCarrier_difference,
    phaseSection_return_iff I R pick hpick]

/-- Substitution of a chosen phase representative and selection after source
substitution represent the same source return class.  This holds at all depths
and does not require equality of the symbolic phase addresses. -/
theorem phaseSection_representative_iterate (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (n : ℕ) (x : Coord (ReturnPhase R)) :
    iterate (phaseInput R (phaseImageOrEmpty I R)) n x -
      phaseSection R pick
        (phaseCoordinateMap R
          (iterate (phaseInput R (phaseImageOrEmpty I R)) n x)) ∈
        phasePulledCarrier I R := by
  exact phaseSection_representative_return I R pick hpick _

/-- The two natural routes from phase coordinates to a selected representative
agree modulo the genuine source return relation.  The direct proof exposes
the source-level equality rather than hiding it in a quotient solver. -/
theorem phaseSection_naturality_mod_returns (I : Input A)
    (R : List (List A)) (h : phaseProjectionCheck I R = true)
    (pick : A → ReturnPhase R)
    (hpick : ∀ a, phaseLetter R (pick a) = a)
    (n : ℕ) (x : Coord (ReturnPhase R)) :
    iterate (phaseInput R (phaseImageOrEmpty I R)) n
        (phaseSection R pick (phaseCoordinateMap R x)) -
      phaseSection R pick
        (phaseCoordinateMap R
          (iterate (phaseInput R (phaseImageOrEmpty I R)) n x)) ∈
        phasePulledCarrier I R := by
  rw [phaseProjectionCheck_coordinate_iterate I R h]
  exact phaseSection_iterate_return I R h pick hpick n
    (phaseCoordinateMap R x)

end Foundations.Substitutions.Dynamics.ProperReturnProcess
