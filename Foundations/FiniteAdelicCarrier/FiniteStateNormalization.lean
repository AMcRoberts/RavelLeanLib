import Mathlib
import Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
import Foundations.FiniteAdelicCarrier.UniversalBridge
import Foundations.FiniteAdelicCarrier.FinitePlaceProfile
import Foundations.Substitutions.Geometry.StableAffineRealization
import Foundations.Substitutions.Geometry.AdelicExtension
import Foundations.NumberTheory.PisotNumberFieldApproximation
import Foundations.WordSubstitution
open Foundations
open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Spectral
open Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
open Foundations.FiniteAdelicCarrier.UniversalBridge
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open Foundations.Substitutions.Geometry.StableAffineRealization
open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData
open Foundations.NumberTheory.PisotNumberFieldApproximation

namespace Foundations.FiniteAdelicCarrier.FiniteStateNormalization

/-!
# Finite digit normalization for Property (F)

This file formalizes the finite rewriting step used in finite-expansion arguments of the
Frougny--Solomyak/Minervino--Thuswaldner type.  Given a relation
`β * (c₀ + c₁ β + ... ) = 1`, `FSReduceLocal` replaces a digit tail dominating the
coefficient word by the algebraically equal word obtained by subtracting that relation
and carrying one unit to the preceding digit.  The accompanying lemmas prove preservation
of word value, length control, and decrease of a natural digit-mass rank.

The construction is entirely exact: the rewrite is defined on finite lists over
semirings/rings, while Archimedean and finite-place interpretations enter only later when
this algebraic normalization is used to prove finite expansion and adelic coverage.
-/

def NatListDominates : List ℕ → List ℕ → Prop
  | _, [] => True
  | [], _ :: _ => False
  | x :: xs, y :: ys => y ≤ x ∧ NatListDominates xs ys

def natListSub : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: natListSub xs ys

theorem natListSub_length
    {digits coeffs : List ℕ} (h : NatListDominates digits coeffs) :
    (natListSub digits coeffs).length = digits.length := by
  induction digits generalizing coeffs with
  | nil => rfl
  | cons x xs ih =>
      cases coeffs with
      | nil => rfl
      | cons y ys =>
          simp only [NatListDominates] at h
          simp [natListSub, ih h.2]

theorem natListDominates_sum_le
    {digits coeffs : List ℕ} (h : NatListDominates digits coeffs) :
    coeffs.sum ≤ digits.sum := by
  induction digits generalizing coeffs with
  | nil =>
      cases coeffs <;> simp_all [NatListDominates]
  | cons x xs ih =>
      cases coeffs with
      | nil => simp
      | cons y ys =>
          simp only [NatListDominates] at h
          simp only [List.sum_cons]
          exact Nat.add_le_add h.1 (ih h.2)

theorem natListSub_sum
    {digits coeffs : List ℕ} (h : NatListDominates digits coeffs) :
    (natListSub digits coeffs).sum = digits.sum - coeffs.sum := by
  induction digits generalizing coeffs with
  | nil =>
      cases coeffs <;> simp_all [NatListDominates, natListSub]
  | cons x xs ih =>
      cases coeffs with
      | nil => simp [natListSub]
      | cons y ys =>
          simp only [NatListDominates] at h
          simp only [natListSub, List.sum_cons]
          rw [ih h.2]
          have hsum : ys.sum ≤ xs.sum :=
            natListDominates_sum_le h.2
          omega

theorem finiteWordEval_natListSub
    {R : Type*} [CommRing R] (beta : R)
    {digits coeffs : List ℕ} (h : NatListDominates digits coeffs) :
    finiteWordEval beta (fun n : ℕ => (n : R))
        (natListSub digits coeffs) =
      finiteWordEval beta (fun n : ℕ => (n : R)) digits -
        finiteWordEval beta (fun n : ℕ => (n : R)) coeffs := by
  induction digits generalizing coeffs with
  | nil =>
      cases coeffs <;> simp_all [NatListDominates, natListSub, finiteWordEval]
  | cons x xs ih =>
      cases coeffs with
      | nil => simp [natListSub]
      | cons y ys =>
          simp only [NatListDominates] at h
          simp only [natListSub, finiteWordEval_cons]
          rw [ih h.2]
          rw [Nat.cast_sub h.1]
          ring

def FSRootRelation
    {R : Type*} [CommRing R] (beta : R) (coeffs : List ℕ) : Prop :=
  beta * finiteWordEval beta (fun n : ℕ => (n : R)) coeffs = 1

inductive FSReduceLocal (coeffs : List ℕ) : List ℕ → List ℕ → Prop
  | basic (headDigit : ℕ) (tailDigits : List ℕ)
      (hdom : NatListDominates tailDigits coeffs) :
      FSReduceLocal coeffs
        (headDigit :: tailDigits)
        ((headDigit + 1) :: natListSub tailDigits coeffs)

theorem fsReduceLocal_sameLength
    (coeffs : List ℕ) {old new : List ℕ}
    (h : FSReduceLocal coeffs old new) : new.length = old.length := by
  cases h with
  | basic headDigit tailDigits hdom =>
      simp only [List.length_cons]
      rw [natListSub_length hdom]

theorem fsReduceLocal_preserves_finiteWordEval
    {R : Type*} [CommRing R] (beta : R) (coeffs : List ℕ)
    (hroot : FSRootRelation beta coeffs)
    {old new : List ℕ} (h : FSReduceLocal coeffs old new) :
    finiteWordEval beta (fun n : ℕ => (n : R)) new =
      finiteWordEval beta (fun n : ℕ => (n : R)) old := by
  cases h with
  | basic headDigit tailDigits hdom =>
      simp only [finiteWordEval_cons]
      rw [finiteWordEval_natListSub beta hdom]
      rw [mul_sub]
      rw [show beta *
          finiteWordEval beta (fun n : ℕ => (n : R)) coeffs = 1 from hroot]
      push_cast
      ring

theorem fsReduceLocal_rank_drop
    (coeffs : List ℕ) (hsum : 1 < coeffs.sum)
    {old new : List ℕ} (h : FSReduceLocal coeffs old new) :
    new.sum < old.sum := by
  cases h with
  | basic headDigit tailDigits hdom =>
      simp only [List.sum_cons]
      rw [natListSub_sum hdom]
      have hcoeff : coeffs.sum ≤ tailDigits.sum :=
        natListDominates_sum_le hdom
      omega

theorem fsReduceLocal_splice_preserves_finiteWordEval
    {R : Type*} [CommRing R] (beta : R) (coeffs pre oldWindow newWindow suffix : List ℕ)
    (hroot : FSRootRelation beta coeffs)
    (hlocal : FSReduceLocal coeffs oldWindow newWindow) :
    finiteWordEval beta (fun n : ℕ => (n : R))
        (pre ++ newWindow ++ suffix) =
      finiteWordEval beta (fun n : ℕ => (n : R))
        (pre ++ oldWindow ++ suffix) := by
  rw [finiteWordEval_append, finiteWordEval_append]
  rw [finiteWordEval_append, finiteWordEval_append]
  rw [fsReduceLocal_preserves_finiteWordEval beta coeffs hroot hlocal]
  simp only [List.length_append]
  rw [fsReduceLocal_sameLength coeffs hlocal]

theorem fsReduceLocal_splice_rank_drop
    (coeffs pre oldWindow newWindow suffix : List ℕ)
    (hsum : 1 < coeffs.sum)
    (hlocal : FSReduceLocal coeffs oldWindow newWindow) :
    (pre ++ newWindow ++ suffix).sum <
      (pre ++ oldWindow ++ suffix).sum := by
  simp only [List.sum_append]
  have hdrop := fsReduceLocal_rank_drop coeffs hsum hlocal
  omega

/-! An executable scheduler supplies only the finite redex selection.  The
local arithmetic above derives the two laws required by the normalizer. -/

structure FSWindowNormalizer
    {R : Type*} [CommRing R] where
  beta : R
  coeffs : List ℕ
  root_relation : FSRootRelation beta coeffs
  nonunit_mass : 1 < coeffs.sum
  step : List ℕ → List ℕ
  terminal : List ℕ → Bool
  legal : List ℕ → Prop
  step_decomposition : ∀ xs, terminal xs = false →
    ∃ pre oldWindow newWindow suffix,
      xs = pre ++ oldWindow ++ suffix ∧
      FSReduceLocal coeffs oldWindow newWindow ∧
      step xs = pre ++ newWindow ++ suffix
  terminal_legal : ∀ xs, terminal xs = true → legal xs

def FSWindowNormalizer.toComputableFiniteNormalizer
    {R : Type*} [CommRing R]
    (S : FSWindowNormalizer (R := R)) :
    ComputableFiniteNormalizer ℕ R where
  beta := S.beta
  digit := fun n : ℕ => (n : R)
  step := S.step
  terminal := S.terminal
  rank := List.sum
  legal := S.legal
  step_decreases := by
    intro xs hterminal
    obtain ⟨pre, oldWindow, newWindow, suffix, hxs, hlocal, hstep⟩ :=
      S.step_decomposition xs hterminal
    rw [hstep, hxs]
    exact fsReduceLocal_splice_rank_drop S.coeffs pre oldWindow
      newWindow suffix S.nonunit_mass hlocal
  step_preserves := by
    intro xs hterminal
    obtain ⟨pre, oldWindow, newWindow, suffix, hxs, hlocal, hstep⟩ :=
      S.step_decomposition xs hterminal
    rw [hstep, hxs]
    exact fsReduceLocal_splice_preserves_finiteWordEval S.beta S.coeffs
      pre oldWindow newWindow suffix S.root_relation hlocal
  terminal_legal := S.terminal_legal

/-! The theorem-facing schema.  The executable selector is allowed to inspect
the whole input word, but the conclusion is uniform in the word and in the
alphabet/profile: termination comes from the natural mass, and the returned
word is legal while representing exactly the same Q-native value. -/

theorem FSWindowNormalizer.exists_normal_form
    {R : Type*} [CommRing R]
    (S : FSWindowNormalizer (R := R)) (xs : List ℕ) :
    ∃ ys,
      S.terminal ys = true ∧
      S.legal ys ∧
      finiteWordEval S.beta (fun n : ℕ => (n : R)) ys =
        finiteWordEval S.beta (fun n : ℕ => (n : R)) xs := by
  let N := S.toComputableFiniteNormalizer
  refine ⟨N.normalize xs, N.normalize_terminal xs,
    N.normalize_legal xs, ?_⟩
  exact N.normalize_preserves xs

/-! Canonical executable redex search: scan from the left and reduce the
first complete tail window that dominates the coefficient profile. -/

def natListDominatesDecidable :
    (digits coeffs : List ℕ) → Decidable (NatListDominates digits coeffs)
  | _, [] => isTrue (by simp [NatListDominates])
  | [], _ :: _ => isFalse (by simp [NatListDominates])
  | x :: xs, y :: ys =>
      match Nat.decLe y x, natListDominatesDecidable xs ys with
      | isFalse hxy, _ => isFalse (by
          intro h
          exact hxy h.1)
      | isTrue hxy, isFalse htail => isFalse (by
          intro h
          exact htail h.2)
      | isTrue hxy, isTrue htail => isTrue ⟨hxy, htail⟩

instance natListDominatesDecidableInstance (digits coeffs : List ℕ) :
    Decidable (NatListDominates digits coeffs) :=
  natListDominatesDecidable digits coeffs

def fsStep (coeffs : List ℕ) : List ℕ → List ℕ
  | [] => []
  | headDigit :: tailDigits =>
      if hdom : NatListDominates tailDigits coeffs then
        (headDigit + 1) :: natListSub tailDigits coeffs
      else
        headDigit :: fsStep coeffs tailDigits

def fsTerminal (coeffs : List ℕ) (xs : List ℕ) : Bool :=
  decide (fsStep coeffs xs = xs)

theorem fsStep_decomposition
    (coeffs xs : List ℕ) (hneq : fsStep coeffs xs ≠ xs) :
    ∃ pre oldWindow newWindow suffix,
      xs = pre ++ oldWindow ++ suffix ∧
      FSReduceLocal coeffs oldWindow newWindow ∧
      fsStep coeffs xs = pre ++ newWindow ++ suffix := by
  induction xs with
  | nil => simp [fsStep] at hneq
  | cons headDigit tailDigits ih =>
      by_cases hdom : NatListDominates tailDigits coeffs
      · refine ⟨[], headDigit :: tailDigits,
          (headDigit + 1) :: natListSub tailDigits coeffs, [], ?_, ?_, ?_⟩
        · simp
        · exact FSReduceLocal.basic headDigit tailDigits hdom
        · simp [fsStep, hdom]
      · by_cases htail : fsStep coeffs tailDigits = tailDigits
        · exfalso
          apply hneq
          simp [fsStep, hdom, htail]
        · obtain ⟨pre, oldWindow, newWindow, suffix, htail_eq,
              hlocal, hstep⟩ := ih htail
          refine ⟨headDigit :: pre, oldWindow, newWindow, suffix, ?_, hlocal, ?_⟩
          · simp [htail_eq, List.cons_append, List.append_assoc]
          · simp [fsStep, hdom, hstep, List.cons_append, List.append_assoc]

def FSWindowNormalizer.ofProfile
    {R : Type*} [CommRing R]
    (beta : R) (coeffs : List ℕ)
    (hroot : FSRootRelation beta coeffs)
    (hmass : 1 < coeffs.sum) :
    FSWindowNormalizer (R := R) where
  beta := beta
  coeffs := coeffs
  root_relation := hroot
  nonunit_mass := hmass
  step := fsStep coeffs
  terminal := fsTerminal coeffs
  legal := fun xs => fsStep coeffs xs = xs
  step_decomposition := by
    intro xs hterminal
    have hneq : fsStep coeffs xs ≠ xs := by
      intro heq
      have : fsTerminal coeffs xs = true := by
        simp [fsTerminal, heq]
      exact Bool.noConfusion (this.symm.trans hterminal)
    exact fsStep_decomposition coeffs xs hneq
  terminal_legal := by
    intro xs hterminal
    exact of_decide_eq_true hterminal

theorem qFiniteAlphabet_normal_form
    (beta : ℚ) (coeffs : List ℕ)
    (hroot : FSRootRelation beta coeffs)
    (hmass : 1 < coeffs.sum) (xs : List ℕ) :
    ∃ ys,
      fsTerminal coeffs ys = true ∧
      fsStep coeffs ys = ys ∧
      finiteWordEval beta (fun n : ℕ => (n : ℚ)) ys =
        finiteWordEval beta (fun n : ℕ => (n : ℚ)) xs := by
  let S := FSWindowNormalizer.ofProfile beta coeffs hroot hmass
  obtain ⟨ys, hterm, hlegal, hvalue⟩ := S.exists_normal_form xs
  refine ⟨ys, hterm, ?_, hvalue⟩
  exact hlegal

/-! A finite compatible edge word can be completed by a default self-loop.
This is the address constructor used by the universal prefix front-end. -/

def finiteWordAddress
    {A F Vertex Edge : Type*}
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (word : List Edge) (defaultEdge : Edge) (start : Vertex)
    (hstart : H.toEdgeSystem.source (word.getD 0 defaultEdge) = start)
    (hpath : ∀ n,
      H.toEdgeSystem.target (word.getD n defaultEdge) =
        H.toEdgeSystem.source (word.getD (n + 1) defaultEdge)) :
    AddressFamily H :=
  ⟨start, {
    edge := fun n => word.getD n defaultEdge
    source_zero := hstart
    compatible := hpath
  }⟩

@[simp] theorem finiteWordAddress_edge
    {A F Vertex Edge : Type*}
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (word : List Edge) (defaultEdge : Edge) (start : Vertex)
    (hstart : H.toEdgeSystem.source (word.getD 0 defaultEdge) = start)
    (hpath : ∀ n,
      H.toEdgeSystem.target (word.getD n defaultEdge) =
        H.toEdgeSystem.source (word.getD (n + 1) defaultEdge))
    (n : ℕ) :
    (finiteWordAddress H word defaultEdge start hstart hpath).2.edge n =
      word.getD n defaultEdge := rfl

theorem finiteWordAddress_tail_zero
    {A F Vertex Edge : Type*}
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (H : AdelicEdgeSystem (A := A) (F := F)
      (Vertex := Vertex) (Edge := Edge))
    (word : List Edge) (defaultEdge : Edge) (start : Vertex)
    (hstart : H.toEdgeSystem.source (word.getD 0 defaultEdge) = start)
    (hpath : ∀ n,
      H.toEdgeSystem.target (word.getD n defaultEdge) =
        H.toEdgeSystem.source (word.getD (n + 1) defaultEdge))
    (hzero : H.toEdgeSystem.translation defaultEdge = 0) (j : ℕ) :
    H.toEdgeSystem.translation
      ((finiteWordAddress H word defaultEdge start hstart hpath).2.edge
        (j + word.length)) = 0 := by
  rw [finiteWordAddress_edge]
  rw [List.getD_eq_default _ _ (by omega)]
  exact hzero

/-! Direct edge-word input for the universal bridge. The address map and the
cut are derived from finite path data; callers do not supply an opaque
infinite history. -/

structure ComputablePrefixAdelicEdgePathData
    {K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (N : ComputableFiniteNormalizer Edge K)
    (D : AdelicExtensionData C G U F)
    (archAction : StableAction U)
    (H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)) where
  sourceDigits : G → List Edge
  sourceValue : G → K
  wordEval : K →+ (U × F)
  source_factorization : ∀ g, D.adelicEval g = wordEval (sourceValue g)
  source_digits_eval : ∀ g,
    finiteWordEval N.beta N.digit (sourceDigits g) = sourceValue g
  startOf : List Edge → Vertex
  start_edge : ∀ (w : List Edge),
    H.toEdgeSystem.source (w.getD 0 default) = startOf w
  path : ∀ (w : List Edge) n,
    H.toEdgeSystem.target (w.getD n default) =
      H.toEdgeSystem.source (w.getD (n + 1) default)
  edge_translation : ∀ e,
    H.toEdgeSystem.translation e = wordEval (N.digit e)
  action_intertwines : ∀ q,
    (D.adelicStableAction archAction).action (wordEval q) =
      wordEval (N.beta * q)
  default_zero : H.toEdgeSystem.translation (default : Edge) = 0
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

def ComputablePrefixAdelicEdgePathData.toBridge
    {K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Edge K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (P : ComputablePrefixAdelicEdgePathData N D archAction H) :
    ComputablePrefixAdelicEdgeBridge N D archAction H where
  sourceDigits := P.sourceDigits
  sourceValue := P.sourceValue
  wordEval := P.wordEval
  source_factorization := P.source_factorization
  source_digits_eval := P.source_digits_eval
  addressOf := fun w =>
    finiteWordAddress H w (default : Edge) (P.startOf w)
      (P.start_edge w) (P.path w)
  cutOf := List.length
  cut_length := by intro w; rfl
  edgeOf := id
  address_edge := by
    intro w k
    exact finiteWordAddress_edge H w (default : Edge) (P.startOf w)
      (P.start_edge w) (P.path w) k
  edge_translation := P.edge_translation
  action_intertwines := P.action_intertwines
  tail_zero := by
    intro g j
    exact finiteWordAddress_tail_zero H
      (N.normalize (P.sourceDigits g)) (default : Edge)
      (P.startOf (N.normalize (P.sourceDigits g)))
      (P.start_edge _) (P.path _) P.default_zero j
  lattice_invariant := P.lattice_invariant

/-! Digit-to-edge transport keeps the arithmetic digit type separate from the
finite edge type. This is the interface needed to connect an executable
coefficient normalizer to an arbitrary-alphabet prefix graph. -/

structure ComputablePrefixAdelicDigitPathData
    {Digit K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    (N : ComputableFiniteNormalizer Digit K)
    (D : AdelicExtensionData C G U F)
    (archAction : StableAction U)
    (H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)) where
  sourceDigits : G → List Digit
  sourceValue : G → K
  wordEval : K →+ (U × F)
  source_factorization : ∀ g, D.adelicEval g = wordEval (sourceValue g)
  source_digits_eval : ∀ g,
    finiteWordEval N.beta N.digit (sourceDigits g) = sourceValue g
  edgeOf : Digit → Edge
  startOf : List Digit → Vertex
  start_edge : ∀ (w : List Digit),
    H.toEdgeSystem.source (edgeOf (w.getD 0 default)) = startOf w
  path : ∀ (w : List Digit) n,
    H.toEdgeSystem.target (edgeOf (w.getD n default)) =
      H.toEdgeSystem.source (edgeOf (w.getD (n + 1) default))
  edge_translation : ∀ d,
    H.toEdgeSystem.translation (edgeOf d) = wordEval (N.digit d)
  action_intertwines : ∀ q,
    (D.adelicStableAction archAction).action (wordEval q) =
      wordEval (N.beta * q)
  default_zero : H.toEdgeSystem.translation (edgeOf (default : Digit)) = 0
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

def ComputablePrefixAdelicDigitPathData.toBridge
    {Digit K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (P : ComputablePrefixAdelicDigitPathData N D archAction H) :
    ComputablePrefixAdelicEdgeBridge N D archAction H where
  sourceDigits := P.sourceDigits
  sourceValue := P.sourceValue
  wordEval := P.wordEval
  source_factorization := P.source_factorization
  source_digits_eval := P.source_digits_eval
  addressOf := fun w =>
    finiteWordAddress H (w.map P.edgeOf) (P.edgeOf (default : Digit))
      (P.startOf w)
      (by simpa using P.start_edge w)
      (by intro n; simpa using P.path w n)
  cutOf := List.length
  cut_length := by intro w; rfl
  edgeOf := P.edgeOf
  address_edge := by
    intro w k
    have h := finiteWordAddress_edge H (w.map P.edgeOf)
      (P.edgeOf (default : Digit)) (P.startOf w)
      (by simpa using P.start_edge w)
      (by intro n; simpa using P.path w n) k
    simpa using h
  edge_translation := P.edge_translation
  action_intertwines := P.action_intertwines
  tail_zero := by
    intro g j
    simpa only [List.length_map] using (finiteWordAddress_tail_zero H
      ((N.normalize (P.sourceDigits g)).map P.edgeOf)
      (P.edgeOf (default : Digit))
      (P.startOf (N.normalize (P.sourceDigits g)))
      (by simpa using P.start_edge _)
      (by intro n; simpa using P.path _ n)
      P.default_zero j)
  lattice_invariant := P.lattice_invariant

def ComputablePrefixAdelicDigitPathData.toFiniteCutCertificate
    {Digit K ι G U F Vertex Edge : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : ComputablePrefixAdelicDigitPathData N D archAction H) :
    UniversalFiniteCutCertificate D archAction H :=
  (E.toBridge.toSemanticBridge.toPrefixBridge).toWitness.toCertificate

def ComputablePrefixAdelicDigitPathData.toMachine
    {Digit K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : ComputablePrefixAdelicDigitPathData N D archAction H)
    (P : D.SourceAdelicApproximation L) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  E.toBridge.toMachine P

/-! The number-field transport currently exposes a continuous diagonal
function.  The word machine needs the stronger, exact additive-map contract;
continuity alone is deliberately not coerced into additivity. -/

structure QPowerBasisAdelicHomFactorization
    {K ι A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F)
    (P : QPowerBasisSourcePresentation (K := K) R)
    (v : ι → NumberField.FinitePlace K) where
  diagonalHom :
    (((i : ι) → (v i).maximalIdeal.adicCompletion K) →+ (A × F))
  wordEval : K →+ (A × F)
  wordEval_diagonal : ∀ x,
    wordEval x = diagonalHom
      (algebraMap K
        ((i : ι) → (v i).maximalIdeal.adicCompletion K) x)
  factorization : ∀ q,
    diagonalHom
        (algebraMap K
          ((i : ι) → (v i).maximalIdeal.adicCompletion K)
          (P.coordinate q)) =
      D.adelicEval q

theorem QPowerBasisAdelicHomFactorization.wordEval_factorization
    {K ι A F : Type*} [Field K] [NumberField K] [Fintype ι]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F}
    {P : QPowerBasisSourcePresentation (K := K) R}
    {v : ι → NumberField.FinitePlace K}
    (T : QPowerBasisAdelicHomFactorization R D P v)
    (q : QCoordinateState R.rank) :
    T.wordEval (P.coordinate q) = D.adelicEval q := by
  rw [T.wordEval_diagonal]
  exact T.factorization q

structure QPowerBasisAdelicDigitPathData
    {Digit K ι A F Vertex Edge : Type*}
    [Field K] [NumberField K] [Fintype ι]
    [Inhabited Digit] [Inhabited Edge]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    (D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F)
    (P : QPowerBasisSourcePresentation (K := K) R)
    {v : ι → NumberField.FinitePlace K}
    (T : QPowerBasisAdelicHomFactorization R D P v)
    (N : ComputableFiniteNormalizer Digit K)
    (archAction : StableAction A)
    (H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)) where
  sourceDigits : QCoordinateState R.rank → List Digit
  source_digits_eval : ∀ q,
    finiteWordEval N.beta N.digit (sourceDigits q) = P.coordinate q
  edgeOf : Digit → Edge
  startOf : List Digit → Vertex
  start_edge : ∀ (w : List Digit),
    H.toEdgeSystem.source (edgeOf (w.getD 0 default)) = startOf w
  path : ∀ (w : List Digit) n,
    H.toEdgeSystem.target (edgeOf (w.getD n default)) =
      H.toEdgeSystem.source (edgeOf (w.getD (n + 1) default))
  edge_translation : ∀ d,
    H.toEdgeSystem.translation (edgeOf d) = T.wordEval (N.digit d)
  action_intertwines : ∀ q,
    (D.adelicStableAction archAction).action (T.wordEval q) =
      T.wordEval (N.beta * q)
  default_zero : H.toEdgeSystem.translation (edgeOf (default : Digit)) = 0
  lattice_invariant : ∀ x, x ∈ D.adelicLattice →
    (D.adelicStableAction archAction).action x ∈ D.adelicLattice

def QPowerBasisAdelicDigitPathData.toDigitPathData
    {Digit K ι A F Vertex Edge : Type*}
    [Field K] [NumberField K] [Fintype ι]
    [Inhabited Digit] [Inhabited Edge]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F}
    {P : QPowerBasisSourcePresentation (K := K) R}
    {v : ι → NumberField.FinitePlace K}
    {T : QPowerBasisAdelicHomFactorization R D P v}
    {N : ComputableFiniteNormalizer Digit K}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : QPowerBasisAdelicDigitPathData R D P T N archAction H) :
    ComputablePrefixAdelicDigitPathData N D archAction H where
  sourceDigits := E.sourceDigits
  sourceValue := P.coordinate
  wordEval := T.wordEval
  source_factorization := by
    intro q
    exact (QPowerBasisAdelicHomFactorization.wordEval_factorization R T q).symm
  source_digits_eval := E.source_digits_eval
  edgeOf := E.edgeOf
  startOf := E.startOf
  start_edge := E.start_edge
  path := E.path
  edge_translation := E.edge_translation
  action_intertwines := E.action_intertwines
  default_zero := E.default_zero
  lattice_invariant := E.lattice_invariant

def QPowerBasisAdelicDigitPathData.toMachine
    {Digit K ι A F Vertex Edge L X : Type*}
    [Field K] [NumberField K] [Fintype ι]
    [Inhabited Digit] [Inhabited Edge]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F}
    {P : QPowerBasisSourcePresentation (K := K) R}
    {v : ι → NumberField.FinitePlace K}
    {T : QPowerBasisAdelicHomFactorization R D P v}
    {N : ComputableFiniteNormalizer Digit K}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : QPowerBasisAdelicDigitPathData R D P T N archAction H)
    (S : D.SourceAdelicApproximation L) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  (E.toDigitPathData R).toMachine S

def QPowerBasisAdelicDigitPathData.toFiniteCutCertificate
    {Digit K ι A F Vertex Edge : Type*}
    [Field K] [NumberField K] [Fintype ι]
    [Inhabited Digit] [Inhabited Edge]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F}
    {P : QPowerBasisSourcePresentation (K := K) R}
    {v : ι → NumberField.FinitePlace K}
    {T : QPowerBasisAdelicHomFactorization R D P v}
    {N : ComputableFiniteNormalizer Digit K}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : QPowerBasisAdelicDigitPathData R D P T N archAction H) :
    UniversalFiniteCutCertificate D archAction H :=
  (E.toDigitPathData R).toFiniteCutCertificate

theorem QPowerBasisAdelicDigitPathData.cover
    {Digit K ι A F Vertex Edge L X : Type*}
    [Field K] [NumberField K] [Fintype ι]
    [Inhabited Digit] [Inhabited Edge]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F}
    {P : QPowerBasisSourcePresentation (K := K) R}
    {v : ι → NumberField.FinitePlace K}
    {T : QPowerBasisAdelicHomFactorization R D P v}
    {N : ComputableFiniteNormalizer Digit K}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : QPowerBasisAdelicDigitPathData R D P T N archAction H)
    (S : D.SourceAdelicApproximation L) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  exact (E.toMachine (X := X) R S).cover

structure SourceAdelicAdditiveApproximation
    {K ι G A F : Type*} (L : Type*) [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L]
    {C : FinitePlaceProfile ι K}
    (D : AdelicExtensionData C G A F) where
  source : G → L
  source_dense : DenseRange source
  evaluator : L →+ (A × F)
  evaluator_continuous : Continuous evaluator
  evaluator_open_hit : OpenSetHit evaluator
  factorization : ∀ g, evaluator (source g) = D.adelicEval g

def SourceAdelicAdditiveApproximation.toOpenApproximation
    {K ι G A F L : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    (P : SourceAdelicAdditiveApproximation L D) :
    SourceAdelicOpenApproximation D L where
  source := P.source
  source_dense := P.source_dense
  evaluator := P.evaluator
  evaluator_continuous := P.evaluator_continuous
  evaluator_open_hit := P.evaluator_open_hit
  factorization := P.factorization

def SourceAdelicAdditiveApproximation.toSourceApproximation
    {K ι G A F L : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    (P : SourceAdelicAdditiveApproximation L D) :
    D.SourceAdelicApproximation L :=
  P.toOpenApproximation.toSourceApproximation

def SourceAdelicAdditiveApproximation.toOpenApproximation_of_surjective
    {K ι G A F L : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    (P : SourceAdelicAdditiveApproximation L D)
    (hsurjective : Function.Surjective P.evaluator) :
    SourceAdelicOpenApproximation D L where
  source := P.source
  source_dense := P.source_dense
  evaluator := P.evaluator
  evaluator_continuous := P.evaluator_continuous
  evaluator_open_hit := openSetHit_of_surjective_continuous
    P.evaluator hsurjective P.evaluator_continuous
  factorization := P.factorization

def SourceAdelicAdditiveApproximation.toSourceApproximation_of_surjective
    {K ι G A F L : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [AddCommGroup L] [TopologicalSpace L]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    (P : SourceAdelicAdditiveApproximation L D)
    (hsurjective : Function.Surjective P.evaluator) :
    D.SourceAdelicApproximation L :=
  P.toOpenApproximation_of_surjective hsurjective |>.toSourceApproximation

def UniversalNonUnitMachine.ofAdditiveApproximation
    {K ι G A F Vertex Edge L X : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (P : SourceAdelicAdditiveApproximation L D)
    (T : UniversalFiniteCutCertificate D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  UniversalNonUnitMachine.ofOpenApproximation D L X archAction H
    P.toOpenApproximation T

def UniversalNonUnitMachine.ofAdditiveApproximationSurjective
    {K ι G A F Vertex Edge L X : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (P : SourceAdelicAdditiveApproximation L D)
    (hsurjective : Function.Surjective P.evaluator)
    (T : UniversalFiniteCutCertificate D archAction H) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  UniversalNonUnitMachine.ofOpenApproximation D L X archAction H
    (P.toOpenApproximation_of_surjective hsurjective) T

theorem UniversalNonUnitMachine.cover_of_additive_approximation
    {K ι G A F Vertex Edge L X : Type*} [CommRing K] [Fintype ι]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {D : AdelicExtensionData C G A F}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (P : SourceAdelicAdditiveApproximation L D)
    (T : UniversalFiniteCutCertificate D archAction H) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  exact (UniversalNonUnitMachine.ofAdditiveApproximation (X := X) P T).cover

def ComputablePrefixAdelicDigitPathData.toMachineWithAdditiveApproximation
    {Digit K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : ComputablePrefixAdelicDigitPathData N D archAction H)
    (S : SourceAdelicAdditiveApproximation L D) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  E.toMachine S.toSourceApproximation

def QPowerBasisAdelicDigitPathData.toMachineWithAdditiveApproximation
    {Digit K ι A F Vertex Edge L X : Type*}
    [Field K] [NumberField K] [Fintype ι]
    [Inhabited Digit] [Inhabited Edge]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F}
    {P : QPowerBasisSourcePresentation (K := K) R}
    {v : ι → NumberField.FinitePlace K}
    {T : QPowerBasisAdelicHomFactorization R D P v}
    {N : ComputableFiniteNormalizer Digit K}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : QPowerBasisAdelicDigitPathData R D P T N archAction H)
    (S : SourceAdelicAdditiveApproximation L D) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  (E.toDigitPathData R).toMachineWithAdditiveApproximation S

theorem QPowerBasisAdelicDigitPathData.coverWithAdditiveApproximation
    {Digit K ι A F Vertex Edge L X : Type*}
    [Field K] [NumberField K] [Fintype ι]
    [Inhabited Digit] [Inhabited Edge]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    (R : ExactPowerBasisRing)
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {D : AdelicExtensionData
      (C := C) (QCoordinateState R.rank) A F}
    {P : QPowerBasisSourcePresentation (K := K) R}
    {v : ι → NumberField.FinitePlace K}
    {T : QPowerBasisAdelicHomFactorization R D P v}
    {N : ComputableFiniteNormalizer Digit K}
    {archAction : StableAction A}
    {H : AdelicEdgeSystem
      (A := A) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : QPowerBasisAdelicDigitPathData R D P T N archAction H)
    (S : SourceAdelicAdditiveApproximation L D) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  exact (E.toMachineWithAdditiveApproximation (X := X) R S).cover

theorem ComputablePrefixAdelicDigitPathData.coverWithAdditiveApproximation
    {Digit K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [AddCommGroup L] [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : ComputablePrefixAdelicDigitPathData N D archAction H)
    (S : SourceAdelicAdditiveApproximation L D) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  exact (E.toMachineWithAdditiveApproximation (X := X) S).cover

theorem ComputablePrefixAdelicDigitPathData.cover
    {Digit K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι] [Inhabited Digit] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Digit K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : ComputablePrefixAdelicDigitPathData N D archAction H)
    (P : D.SourceAdelicApproximation L) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  exact (E.toMachine (X := X) P).cover

def ComputablePrefixAdelicEdgePathData.toMachine
    {K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Edge K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : ComputablePrefixAdelicEdgePathData N D archAction H)
    (P : D.SourceAdelicApproximation L) :
    UniversalNonUnitMachine (Vertex := Vertex) (Edge := Edge) D L X :=
  E.toBridge.toMachine P

theorem ComputablePrefixAdelicEdgePathData.cover
    {K ι G U F Vertex Edge L X : Type*}
    [CommRing K] [Fintype ι] [Inhabited Edge]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    [Fintype Vertex] [Fintype Edge]
    [TopologicalSpace Vertex] [DiscreteTopology Vertex]
    [TopologicalSpace Edge] [DiscreteTopology Edge]
    [TopologicalSpace L] [Nonempty X]
    {C : FinitePlaceProfile ι K}
    {N : ComputableFiniteNormalizer Edge K}
    {D : AdelicExtensionData C G U F}
    {archAction : StableAction U}
    {H : AdelicEdgeSystem
      (A := U) (F := F) (Vertex := Vertex) (Edge := Edge)}
    (E : ComputablePrefixAdelicEdgePathData N D archAction H)
    (P : D.SourceAdelicApproximation L) :
    TranslationCover D.adelicLattice
      (totalTile (D.adelicStableAction archAction) H.toEdgeSystem) := by
  exact (E.toMachine (X := X) P).cover


end Foundations.FiniteAdelicCarrier.FiniteStateNormalization
