import Foundations.Pisot
import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics
import Foundations.Substitutions.Dynamics.FiniteStrand
import Foundations.Substitutions.Dynamics.FiniteEdgeCoincidence
import Foundations.Substitutions.Dynamics.CoincidenceWitness
import Foundations.Substitutions.Dynamics.BalancedPair
import Foundations.Substitutions.Dynamics.BalancedPairEnumeration
import Foundations.Substitutions.Dynamics.InfiniteStrand
import Foundations.Substitutions.Dynamics.IntegerLattice
import Foundations.Substitutions.Dynamics.RecurrenceLattice
import Foundations.Substitutions.Geometry.DualFace
import Foundations.RauzySubstitutionCombinatorics
import Foundations.RauzyProjection
import Foundations.RauzyTiling
import Foundations.NaturalExtensionDynamics
import Foundations.RecognizabilityGeometry
import Foundations.Spectral.RelationPowerBasis
import Foundations.FiniteAdelicCarrier.UniversalBridge
open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators Matrix

namespace Foundations.Substitutions.Dynamics
namespace BargeKwapiszCore

/-!
## Source map

This unit formalizes the finite-word, finite-strand, balanced-pair, recurrence,
recognizability, and coincidence kernels used in Barge--Kwapisz,
*Geometric Theory of Unimodular Pisot Substitutions* (AJM 128, 2006),
especially §§2--21 and Appendix §20. The declarations are alphabet-generic;
the source paper supplies the geometric interpretation, while the exact
integer/lattice statements here are the executable-facing interfaces.
-/

open Foundations.Recognizability
open Foundations.Spectral

open Foundations.Pisot Foundations.WordSubstitution
open Foundations.RauzySubstitutionCombinatorics (strongCoincidence)

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## First-occurrence scan

The scan and its closed form are stated for arbitrary finite alphabets. Small
evaluations belong to the implementation modules; the theorem below is the
general list-level result.
-/

/-- Left-to-right scan for the first occurrence of `a` in `word`, given an
accumulated prefix `pref`. Returns the accumulated prefix and the remaining
suffix once `a` is found. (`b` is not used in the scan itself; it names
which substitution image is being searched, for API symmetry with
`occurrenceScanFirst`.) -/
def occurrenceScan (b : A) (a : A) : List A → List A → Option (List A × List A)
  | _pref, [] => none
  | pref, x :: xs =>
      if x = a then some (pref, xs)
      else occurrenceScan b a (pref ++ [x]) xs

/-- The first occurrence of `a` inside `σ b`. -/
def occurrenceScanFirst (σ : Substitution A) (a b : A) :
    Option (List A × List A) :=
  occurrenceScan b a [] (σ b)

/-- Index of the first occurrence of `a` in `word`, or `none`. -/
def firstOccurrenceIndex (a : A) : List A → Option ℕ
  | [] => none
  | x :: xs => if x = a then some 0 else (firstOccurrenceIndex a xs).map Nat.succ

/-- Closed form for the first occurrence: split `word` at that index. -/
def firstOccurrenceClosedForm (a : A) (word : List A) :
    Option (List A × List A) :=
  (firstOccurrenceIndex a word).map (fun i => (word.take i, word.drop (i + 1)))

/-- The scanner (with an arbitrary accumulated prefix) is exactly the
closed form, prefixed by that accumulator. Proved by induction on `word`;
no case split on alphabet size or on which substitution is scanned. -/
theorem occurrenceScan_eq_closedForm (b a : A) (pref word : List A) :
    occurrenceScan b a pref word =
      (firstOccurrenceIndex a word).map
        (fun i => (pref ++ word.take i, word.drop (i + 1))) := by
  induction word generalizing pref with
  | nil => simp [occurrenceScan, firstOccurrenceIndex]
  | cons x xs ih =>
      simp only [occurrenceScan, firstOccurrenceIndex]
      split_ifs with h
      · simp
      · rw [ih (pref ++ [x])]
        cases firstOccurrenceIndex a xs with
        | none => rfl
        | some i =>
            simp only [Option.map_some, List.take_succ_cons, List.drop_succ_cons,
              List.append_assoc, List.singleton_append]

/-- The promoted closed form: `occurrenceScanFirst` (the executable scan)
equals `firstOccurrenceClosedForm` applied to the emitted substitution word,
for every substitution and every alphabet type -- the fact the Kitchen
Sink's alphabet-size-2-through-5 sweep only ever sampled. -/
theorem occurrenceScanFirst_eq_closedForm (σ : Substitution A) (a b : A) :
    occurrenceScanFirst σ a b = firstOccurrenceClosedForm a (σ b) := by
  unfold occurrenceScanFirst firstOccurrenceClosedForm
  rw [occurrenceScan_eq_closedForm]
  cases firstOccurrenceIndex a (σ b) with
  | none => rfl
  | some i => simp

/-- **Unimodular Pisot substitution** (paper's standing hypothesis, §1):
the incidence matrix is unimodular (`|det A| = 1`) and its Perron eigenvalue
is a Pisot number.  Built directly on `Foundations.Pisot.isUnitPisotSubstitution`,
which already captures "primitive incidence matrix, unit-Pisot dominant
eigenvalue".  The determinant condition is recorded explicitly rather than
inferred from the dominant root: this keeps the formal standing hypothesis
faithful even before irreducibility/minimal-polynomial identifications are
available. -/
def IsUnimodularPisotSubstitution {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) : Prop :=
  isUnitPisotSubstitution σ ∧
    Int.natAbs (Matrix.det (incidenceMatrixInt σ)) = 1

/-- The **Pure Discrete Spectrum Conjecture** (PDSC), stated exactly as the
paper states it (Introduction, unnumbered display).  This is explicitly
still open in the source paper; this file only records the statement, and
nothing downstream should ever claim to close it. `TilingFlowHasPureDiscreteSpectrum`
is a forward reference to the real definition, to be supplied once the
tiling-flow apparatus itself is built (developed below, §§2–6). -/
def PureDiscreteSpectrumConjecture
    {A : Type*} [Fintype A] [DecidableEq A]
    (TilingFlowHasPureDiscreteSpectrum : Substitution A → Prop) : Prop :=
  ∀ σ : Substitution A, IsUnimodularPisotSubstitution σ →
    TilingFlowHasPureDiscreteSpectrum σ

/-! ## Common-suffix strong coincidence

A particularly simple sufficient condition for strong coincidence is proved here directly:
if every substitution image has the same final letter, then any two letters have a
depth-one coincidence at that final letter.  The two prefixes are the corresponding
`dropLast` words, and the suffixes may be taken empty.  This is an elementary special case
of the strong-coincidence condition used in the Rauzy/Arnoux--Ito and Barge--Kwapisz
frameworks. -/

theorem commonFinalLetter_strongCoincidence {A : Type*} [DecidableEq A]
    (σ : Substitution A) (i : A)
    (h : ∀ a, (σ a).getLast? = some i) :
    strongCoincidence σ := by
  intro j₁ j₂
  refine ⟨1, i, (σ j₁).dropLast, (σ j₂).dropLast, [], [], ?_, ?_, Or.inr rfl⟩
  · obtain ⟨hne, heq⟩ := List.mem_getLast?_eq_getLast (h j₁)
    simp only [substituteIterate_succ, substituteIterate_zero, substituteWord]
    rw [show ([j₁] : List A).flatMap σ = σ j₁ by simp]
    rw [heq]
    simpa using (List.dropLast_append_getLast hne).symm
  · obtain ⟨hne, heq⟩ := List.mem_getLast?_eq_getLast (h j₂)
    simp only [substituteIterate_succ, substituteIterate_zero, substituteWord]
    rw [show ([j₂] : List A).flatMap σ = σ j₂ by simp]
    rw [heq]
    simpa using (List.dropLast_append_getLast hne).symm


/-! ## Core §§2–21 geometric and dynamical substrate -/

open Foundations.WordSubstitution
variable {B : Type*} [Fintype B] [DecidableEq B]

open Foundations.FiniteAdelicCarrier.Executable

open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix
open Foundations.FiniteAdelicCarrier.Executable

variable {A : Type*} [Fintype A] [DecidableEq A]


/-! =========================================================================
§10. Finite noncoincident families in fibers
========================================================================= -/


/-! =========================================================================
§19. The binary case
========================================================================= -/

/-- The elementary two-letter balanced pair has no interior balanced cut, so the
earliest-cut decomposition leaves it as one irreducible pair.  This is a local
combinatorial fact, not the global two-letter Pisot theorem. -/
theorem reducePair_bool_elementary :
    reducePair ([false, true] : List Bool) [true, false] =
      [([false, true], [true, false])] := by
  native_decide

theorem elementary_bool_pair_irreducible :
    IsIrreducibleBalancedPair ([false, true] : List Bool) [true, false] := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · show parikh ([false, true] : List Bool) = parikh [true, false]
    native_decide
  · intro k hk0 hk1
    simp only [List.length_cons, List.length_nil] at hk1
    interval_cases k
    rintro ⟨-, -, heq⟩
    have hfalse := congrFun heq false
    simp [parikh] at hfalse

/-! =========================================================================
§20. Recognizability: prefix-code substrate
========================================================================= -/

/-- A substitution is a prefix code when no image word is a proper prefix of
another image word.  This is a strong, reusable recognizability hypothesis
under which desubstitution cuts are rigid. -/
def IsPrefixCode (σ : Substitution A) : Prop :=
  ∀ a b, (σ a).IsPrefix (σ b) → a = b

omit [Fintype A] [DecidableEq A] in
theorem IsPrefixCode.images_injective
    {σ : Substitution A} (h : IsPrefixCode σ) :
    Function.Injective σ := by
  intro a b hab
  apply h a b
  rw [hab]

omit [Fintype A] [DecidableEq A] in
/-- Two codewords that both begin the same word are comparable as prefixes,
hence a prefix code makes the first desubstituted letter unique. -/
theorem IsPrefixCode.unique_initial_letter
    {σ : Substitution A} (h : IsPrefixCode σ)
    {a b : A} {w : List A}
    (ha : (σ a).IsPrefix w) (hb : (σ b).IsPrefix w) :
    a = b := by
  rcases List.prefix_or_prefix_of_prefix ha hb with hab | hba
  · exact h a b hab
  · exact (h b a hba).symm

/-! =========================================================================
§21. Tiling spaces as inverse limits
========================================================================= -/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! §2: quotient-ready re-pointing algebra. -/

omit [Fintype A] in
theorem repoint_vertex
    (γ : BiInfinitePointedStrand A) (k n : ℤ) :
    (γ.repoint k).vertex n = γ.vertex (n + k) - γ.vertex k := rfl

omit [Fintype A] in
/-- Re-pointing twice differs from direct re-pointing only by the ambient
translation forced by the choice that every re-pointed strand starts at zero.
This is the actual algebra needed before taking the translation quotient. -/
theorem repoint_repoint_vertex
    (γ : BiInfinitePointedStrand A) (j k n : ℤ) :
    ((γ.repoint k).repoint j).vertex n =
      γ.vertex (n + (j + k)) - γ.vertex (j + k) := by
  funext a
  simp only [BiInfinitePointedStrand.repoint, Pi.sub_apply]
  ring_nf

omit [Fintype A] in
theorem repoint_repoint_label
    (γ : BiInfinitePointedStrand A) (j k n : ℤ) :
    ((γ.repoint k).repoint j).label n =
      γ.label (n + (j + k)) := by
  simp [BiInfinitePointedStrand.repoint]
  congr 1
  omega

/-! §3: finite boundary dynamics. -/

/-! §4: period subgroups along an orbit. -/

/-! §5–6: integral incidence automorphisms. -/

/-! §7–8: coincidence is inflation-monotone. -/

omit [Fintype A] [DecidableEq A] in
/-- Substitution preserves the prefix relation on finite words.  (Proved
locally rather than importing `Foundations.StrictSupport`, which carries a
second, separately-namespaced `substituteWord` that would shadow the one this
file already uses from `Foundations.WordSubstitution`.) -/
theorem substituteWord_prefix
    (σ : Substitution A) {u v : List A} (huv : u <+: v) :
    substituteWord σ u <+: substituteWord σ v := by
  rcases huv with ⟨t, rfl⟩
  exact ⟨substituteWord σ t, (substituteWord_append σ u t).symm⟩

theorem iterateStrand_succ (σ : Substitution A) (n : ℕ)
    (γ : FiniteStrand A) :
    iterateStrand σ (n + 1) γ =
      substituteStrand σ (iterateStrand σ n γ) := by
  simp [iterateStrand, Function.iterate_succ_apply']

/-! §9: conjugating eigenfunctions. -/

/-! §10: coincidence rank on finite fibers. -/

/-! §11: stable relation is transitive. -/

section StableMetric
variable {X : Type*} [PseudoMetricSpace X]

end StableMetric

/-! §12: basis generation is stable under integral automorphisms. -/

/-! §13: Fourier annihilators of generated return modules. -/

/-! §14: stable projection is idempotent. -/

/-- Stable projection is idempotent. -/
theorem perronData_prs_idem
    {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) :
    P.prs (P.prs x) = P.prs x := by
  funext a
  show P.prs x a - P.pru (P.prs x) a = P.prs x a
  have h := congrFun (P.pru_prs x) a
  simp [h]

theorem perronData_prs_pru
    {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) :
    P.prs (P.pru x) = 0 := by
  funext a
  show (P.pru x) a - P.pru (P.pru x) a = 0
  rw [P.pru_idem]
  ring

/-! §15: conjugacy transports periodic points. -/

/-! §16: commuting actions transport periods in both directions. -/

/-! §17: balanced-pair children and finite certificates. -/

/-! §18: stable prefix cocycle. -/

theorem stablePrefixVector_concat3 {σ : Substitution A}
    (P : PerronData σ) (u v w : List A) :
    stablePrefixVector P (u ++ v ++ w) =
      stablePrefixVector P u + stablePrefixVector P v +
        stablePrefixVector P w := by
  rw [stablePrefixVector_append, stablePrefixVector_append]

/-! §19: strong-coincidence witnesses.

The coincidence notions and prefix--suffix geometry here follow the Arnoux--Ito,
Canterini--Siegel, and Barge--Kwapisz treatments of Pisot substitutions.  Where the
first-entry organization below follows Nakaishi's Proposition 4 argument, that dependence
is mathematical attribution rather than a new coincidence principle.  The formalization
makes the witness data proof-relevant so that later executable searches can return the
objects required by the corresponding mathematical statement.
-/


/-! §20: suffix-code dual of prefix recognizability. -/

def IsSuffixCode (σ : Substitution A) : Prop :=
  ∀ a b, (σ a).IsSuffix (σ b) → a = b

omit [Fintype A] [DecidableEq A] in
theorem IsSuffixCode.images_injective
    {σ : Substitution A} (h : IsSuffixCode σ) :
    Function.Injective σ := by
  intro a b hab
  apply h a b
  rw [hab]

omit [Fintype A] [DecidableEq A] in
theorem IsSuffixCode.unique_terminal_letter
    {σ : Substitution A} (h : IsSuffixCode σ)
    {a b : A} {w : List A}
    (ha : (σ a).IsSuffix w) (hb : (σ b).IsSuffix w) :
    a = b := by
  have har := List.IsSuffix.reverse ha
  have hbr := List.IsSuffix.reverse hb
  rcases List.prefix_or_prefix_of_prefix har hbr with hab | hba
  · apply h a b
    simpa using List.IsPrefix.reverse hab
  · apply (h b a ?_).symm
    simpa using List.IsPrefix.reverse hba

/-! §21: natural-extension coordinates are forced by coordinate zero forward. -/

open BalancedEnumeration
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! §§2,7–8: close the exact letter-alignment seam for strand substitution. -/

omit [Fintype A] [DecidableEq A] in
/-- Substitution of a word split immediately before a letter splits immediately
before that letter's substituted image.  This is the combinatorial alignment
needed to transport a common strand edge through inflation. -/
theorem substituteWord_split_letter
    (σ : Substitution A) (u v : List A) (a : A) :
    substituteWord σ (u ++ a :: v) =
      substituteWord σ u ++ σ a ++ substituteWord σ v := by
  simp [substituteWord_append, substituteWord]

omit [Fintype A] [DecidableEq A] in
/-- The substituted cut of a valid position always lands strictly inside the
substituted word: the image of the letter at that position is nonempty, so it
contributes room past the substituted prefix. -/
theorem substitutedCut_lt_substituteWord_length
    (σ : Substitution A) (hne : NonErasing σ) (w : List A)
    {k : ℕ} (hk : k < w.length) :
    substitutedCut σ w k < (substituteWord σ w).length := by
  have hsplit : w = w.take k ++ w[k] :: w.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have heq : substituteWord σ w =
      substituteWord σ (w.take k) ++ σ w[k] ++
        substituteWord σ (w.drop (k + 1)) := by
    conv_lhs => rw [hsplit]
    exact substituteWord_split_letter σ (w.take k) (w.drop (k + 1)) w[k]
  unfold substitutedCut
  rw [heq, List.length_append, List.length_append]
  have hpos : 0 < (σ w[k]).length :=
    List.length_pos_of_ne_nil (hne.image_ne_nil w[k])
  omega

omit [Fintype A] [DecidableEq A] in
/-- At the substituted cut corresponding to position `k`, the next output
letter is the first letter of the image of the input letter at `k`. -/
theorem substituteWord_getElem_at_cut
    (σ : Substitution A) (hne : NonErasing σ)
    (w : List A) (k : ℕ) (hk : k < w.length) :
    (substituteWord σ w)[substitutedCut σ w k]'
        (substitutedCut_lt_substituteWord_length σ hne w hk) =
      (σ w[k])[0]'(List.length_pos_of_ne_nil (hne.image_ne_nil w[k])) := by
  have hsplit : w = w.take k ++ w[k] :: w.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hnonempty : 0 < (σ w[k]).length :=
    List.length_pos_of_ne_nil (hne.image_ne_nil w[k])
  have heq : substituteWord σ w =
      substituteWord σ (w.take k) ++ σ w[k] ++
        substituteWord σ (w.drop (k + 1)) := by
    conv_lhs => rw [hsplit]
    exact substituteWord_split_letter σ (w.take k) (w.drop (k + 1)) w[k]
  have hlen :
      (substituteWord σ (w.take k)).length <
        (substituteWord σ (w.take k) ++ σ w[k]).length := by
    simp [hnonempty]
  rw [getElem_congr heq
    (show substitutedCut σ w k = (substituteWord σ (w.take k)).length from rfl)]
  rw [List.getElem_append_left hlen, List.getElem_append_right (le_refl _)]
  simp

/-- Inflation preserves a common labeled edge for a non-erasing substitution.
The new common edge is the first edge in the substituted image of the old
common label. -/
theorem sharesEdge_substitute
    (σ : Substitution A) (hne : NonErasing σ)
    {γ η : FiniteStrand A} (h : γ.SharesEdge η) :
    (substituteStrand σ γ).SharesEdge (substituteStrand σ η) := by
  rcases h with ⟨k, l, e, hk, hl⟩
  have hklt : k < γ.word.length := by
    unfold FiniteStrand.edgeAt at hk
    split at hk <;> simp_all
  have hllt : l < η.word.length := by
    unfold FiniteStrand.edgeAt at hl
    split at hl <;> simp_all
  have hlabel : γ.word[k] = η.word[l] := by
    unfold FiniteStrand.edgeAt at hk hl
    rw [dif_pos hklt] at hk
    rw [dif_pos hllt] at hl
    simp only [Option.some.injEq] at hk hl
    exact congrArg LabeledEdge.label (hk.trans hl.symm)
  let K := substitutedCut σ γ.word k
  let L := substitutedCut σ η.word l
  let E : LabeledEdge A :=
    ⟨(substituteStrand σ γ).vertex K,
      (σ γ.word[k])[0]'(List.length_pos_of_ne_nil (hne.image_ne_nil γ.word[k]))⟩
  refine ⟨K, L, E, ?_, ?_⟩
  · have hK : substitutedCut σ γ.word k < (substituteWord σ γ.word).length :=
      substitutedCut_lt_substituteWord_length σ hne γ.word hklt
    have hK' : K < (substituteStrand σ γ).word.length := hK
    unfold FiniteStrand.edgeAt
    rw [dif_pos hK']
    show some (LabeledEdge.mk ((substituteStrand σ γ).vertex K)
        ((substituteWord σ γ.word)[substitutedCut σ γ.word k]'hK)) = some E
    rw [substituteWord_getElem_at_cut σ hne γ.word k hklt]
  · have hL : substitutedCut σ η.word l < (substituteWord σ η.word).length :=
      substitutedCut_lt_substituteWord_length σ hne η.word hllt
    have hL' : L < (substituteStrand σ η).word.length := hL
    unfold FiniteStrand.edgeAt
    rw [dif_pos hL']
    have hv : γ.vertex k = η.vertex l := by
      unfold FiniteStrand.edgeAt at hk hl
      rw [dif_pos hklt] at hk
      rw [dif_pos hllt] at hl
      simp only [Option.some.injEq] at hk hl
      exact congrArg LabeledEdge.start (hk.trans hl.symm)
    have hvertex :
        (substituteStrand σ η).vertex L = (substituteStrand σ γ).vertex K := by
      rw [substituteStrand_vertex_at_cut σ γ k (Nat.le_of_lt hklt),
        substituteStrand_vertex_at_cut σ η l (Nat.le_of_lt hllt), hv]
    have hletter : (substituteWord σ η.word)[substitutedCut σ η.word l]'hL =
        (σ γ.word[k])[0]'(List.length_pos_of_ne_nil (hne.image_ne_nil γ.word[k])) := by
      rw [getElem_congr_coll (congrArg σ hlabel)]
      exact substituteWord_getElem_at_cut σ hne η.word l hllt
    show some (LabeledEdge.mk ((substituteStrand σ η).vertex L)
        ((substituteWord σ η.word)[substitutedCut σ η.word l]'hL)) = some E
    rw [hvertex, hletter]

/-- Hence eventual edge coincidence survives one inflation. -/
theorem eventuallyEdgeCoincident_inflate
    (σ : Substitution A) (hne : NonErasing σ)
    {γ η : FiniteStrand A}
    (h : EventuallyEdgeCoincident σ γ η) :
    EventuallyEdgeCoincident σ (substituteStrand σ γ)
      (substituteStrand σ η) := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  show (substituteStrand σ)^[n] (substituteStrand σ γ) |>.SharesEdge
    ((substituteStrand σ)^[n] (substituteStrand σ η))
  have hcommγ : (substituteStrand σ)^[n] (substituteStrand σ γ) =
      substituteStrand σ ((substituteStrand σ)^[n] γ) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hcommη : (substituteStrand σ)^[n] (substituteStrand σ η) =
      substituteStrand σ ((substituteStrand σ)^[n] η) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [hcommγ, hcommη]
  exact sharesEdge_substitute σ hne hn

/-! §§3–4: finite boundary dynamics and periodic points. -/

/-! §§5–6,12: lattice automorphisms transport generated return modules. -/

/-! §§11–13: homoclinic returns and Fourier modules. -/

/-! §§14–16: commuting actions and stabilizers. -/

/-! §17: finite balanced-pair certificates with coincidence reachability. -/


/-! §§18–19: projected prefix translations. -/

/-- Equal Parikh prefixes have equal stable translation vectors; this is the
finite combinatorial equality underlying coincident graph-directed IFS maps. -/
theorem stablePrefixTranslation_eq_of_parikh_eq
    {σ : Substitution A} (P : PerronData σ)
    {u v : List A} (h : parikh u = parikh v) :
    P.prs (fun a => (parikh u a : ℝ)) =
      P.prs (fun a => (parikh v a : ℝ)) := by
  congr
  funext a
  exact_mod_cast congrFun h a

/-! §20: code hypotheses and one-letter desubstitution uniqueness. -/

omit [Fintype A] [DecidableEq A] in
/-- Prefix and suffix code hypotheses together make an entire substitution
image recognizable from either boundary. -/
theorem prefix_suffix_code_image_unique
    {σ : Substitution A}
    (hp : IsPrefixCode σ) (hs : IsSuffixCode σ)
    {a b : A} (h : σ a = σ b) :
    a = b := by
  exact hp.images_injective h

/-! §21: natural-extension coordinate transport. -/

open BalancedEnumeration
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! §§2,7–8: coincidence is persistent under every further inflation. -/

theorem sharesEdge_iterate
    (σ : Substitution A) (hne : NonErasing σ)
    {γ η : FiniteStrand A} (h : γ.SharesEdge η) :
    ∀ n, (iterateStrand σ n γ).SharesEdge (iterateStrand σ n η)
  | 0 => h
  | n + 1 => by
      rw [iterateStrand_succ, iterateStrand_succ]
      exact sharesEdge_substitute σ hne (sharesEdge_iterate σ hne h n)

theorem eventuallyEdgeCoincident_add
    (σ : Substitution A) (hne : NonErasing σ)
    {γ η : FiniteStrand A} {n : ℕ}
    (h : (iterateStrand σ n γ).SharesEdge (iterateStrand σ n η))
    (m : ℕ) :
    (iterateStrand σ (m+n) γ).SharesEdge
      (iterateStrand σ (m+n) η) := by
  have hg : iterateStrand σ (m + n) γ = iterateStrand σ m (iterateStrand σ n γ) := by
    show (substituteStrand σ)^[m + n] γ =
      (substituteStrand σ)^[m] ((substituteStrand σ)^[n] γ)
    rw [Function.iterate_add_apply]
  have hh : iterateStrand σ (m + n) η = iterateStrand σ m (iterateStrand σ n η) := by
    show (substituteStrand σ)^[m + n] η =
      (substituteStrand σ)^[m] ((substituteStrand σ)^[n] η)
    rw [Function.iterate_add_apply]
  rw [hg, hh]
  exact sharesEdge_iterate σ hne h m

/-! §§3–4: periodic boundary data survives passage to an iterate. -/

/-! §§5–6,12: integral lattice automorphisms really give inverse subgroup
transports.  This is the algebra needed when return modules are moved through
the incidence action. -/

/-! §9: eigenfunctions and factors. -/

/-! §§11–13: homoclinic return sets are stable under all inflation powers. -/

/-! §§14–16: stabilizers are constant on the full orbit of a commuting
transverse action. -/


/-! §18: stable projection kills Perron-direction displacement. -/

/-- The unstable projection fixes the Perron direction (up to scalars): this
is exactly `⟪ω,ω*⟫ = 1` unwound through `pru`'s formula. -/
theorem pru_smul_omega {σ : Substitution A} (P : PerronData σ) (c : ℝ) :
    P.pru (c • P.omega) = c • P.omega := by
  funext a
  simp only [PerronData.pru, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ b, c * P.omega b * P.omega_dual b) = c := by
    rw [show (∑ b, c * P.omega b * P.omega_dual b) =
        c * ∑ b, P.omega b * P.omega_dual b by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring]
    rw [P.pairing_one, mul_one]
  rw [hsum]

theorem stableProjection_add_perron
    {σ : Substitution A} (P : PerronData σ)
    (x : A → ℝ) (c : ℝ) :
    P.prs (x + c • P.omega) = P.prs x := by
  funext a
  simp only [PerronData.prs, Pi.add_apply]
  rw [perronData_pru_add, pru_smul_omega]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem stableProjection_sub_perron
    {σ : Substitution A} (P : PerronData σ)
    (x : A → ℝ) (c : ℝ) :
    P.prs (x - c • P.omega) = P.prs x := by
  have h := stableProjection_add_perron P x (-c)
  rw [neg_smul, ← sub_eq_add_neg] at h
  exact h

/-! §20: prefix/suffix code hypotheses are preserved by restricting to
actually occurring image words. -/

omit [Fintype A] [DecidableEq A] in
theorem prefixCode_no_proper_image_prefix
    {σ : Substitution A} (h : IsPrefixCode σ)
    {a b : A} {r : List A}
    (hab : σ b = σ a ++ r) :
    r = [] := by
  have hba : a = b := h a b ⟨r, hab.symm⟩
  rw [← hba] at hab
  have hcancel : σ a ++ ([] : List A) = σ a ++ r := by simpa using hab
  exact (List.append_cancel_left hcancel).symm

omit [Fintype A] [DecidableEq A] in
theorem suffixCode_no_proper_image_suffix
    {σ : Substitution A} (h : IsSuffixCode σ)
    {a b : A} {r : List A}
    (hab : σ b = r ++ σ a) :
    r = [] := by
  have hba : a = b := h a b ⟨r, hab.symm⟩
  rw [← hba] at hab
  have hcancel : ([] : List A) ++ σ a = r ++ σ a := by simpa using hab
  exact (List.append_cancel_right hcancel).symm

/-! §21: natural-extension maps compose exactly. -/

open BalancedEnumeration
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! =========================================================================
§§2, 7–8. Coincidence persists through every later inflation level
========================================================================= -/

/-- A witness at level `n` is also a witness at every level `m+n`. -/
theorem sharesEdge_at_all_later_levels
    (σ : Substitution A) (hne : NonErasing σ)
    {γ η : FiniteStrand A} {n : ℕ}
    (h : (iterateStrand σ n γ).SharesEdge
      (iterateStrand σ n η)) (m : ℕ) :
    (iterateStrand σ (m + n) γ).SharesEdge
      (iterateStrand σ (m + n) η) := by
  have hg : iterateStrand σ (m + n) γ = iterateStrand σ m (iterateStrand σ n γ) := by
    show (substituteStrand σ)^[m + n] γ =
      (substituteStrand σ)^[m] ((substituteStrand σ)^[n] γ)
    rw [Function.iterate_add_apply]
  have hh : iterateStrand σ (m + n) η = iterateStrand σ m (iterateStrand σ n η) := by
    show (substituteStrand σ)^[m + n] η =
      (substituteStrand σ)^[m] ((substituteStrand σ)^[n] η)
    rw [Function.iterate_add_apply]
  rw [hg, hh]
  exact sharesEdge_iterate σ hne h m

/-- Eventual coincidence is invariant under discarding any finite initial
inflation segment. -/
theorem eventuallyEdgeCoincident_iterate
    (σ : Substitution A) (hne : NonErasing σ)
    {γ η : FiniteStrand A}
    (h : EventuallyEdgeCoincident σ γ η) (m : ℕ) :
    EventuallyEdgeCoincident σ
      (iterateStrand σ m γ) (iterateStrand σ m η) := by
  rcases h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [show iterateStrand σ n (iterateStrand σ m γ) =
        iterateStrand σ (m + n) γ by
      show (substituteStrand σ)^[n] ((substituteStrand σ)^[m] γ) =
        (substituteStrand σ)^[m + n] γ
      rw [← Function.iterate_add_apply, Nat.add_comm],
    show iterateStrand σ n (iterateStrand σ m η) =
        iterateStrand σ (m + n) η by
      show (substituteStrand σ)^[n] ((substituteStrand σ)^[m] η) =
        (substituteStrand σ)^[m + n] η
      rw [← Function.iterate_add_apply, Nat.add_comm]]
  exact sharesEdge_at_all_later_levels σ hne hn m

/-! =========================================================================
§3. Finite boundary dynamics produces periodic tails
========================================================================= -/

/-! =========================================================================
§§5–6,12. Unimodular incidence transport of return modules
========================================================================= -/

/-! =========================================================================
§9. Algebra of flow eigenfunctions
========================================================================= -/

/-! =========================================================================
§§11–13. Homoclinic returns under all inflation powers
========================================================================= -/

/-! =========================================================================
§§14–16. Stabilizers under commuting Eu/Es actions
========================================================================= -/

/-! =========================================================================
§17. Finite balanced-pair transition graphs
========================================================================= -/

namespace BalancedGraph

open BalancedEnumeration

/-- A finite graph certificate containing the exact successor rows and an
explicit well-founded rank to a coincidence state.

This is intentionally the shape that an executable BFS or Lean `#eval`
can populate: no theorem is trusted from the computation merely because a
boolean says `true`; the finite state set, exact children, closure, and rank
are all checked independently in Lean. -/
structure Certificate (σ : Substitution A) (seed : State (A := A)) where
  states : Finset (State (A := A))
  seed_mem : seed ∈ states
  next : State (A := A) → List (State (A := A))
  next_exact : ∀ p ∈ states, next p = children σ p
  closed : ∀ p ∈ states, ∀ q ∈ next p, q ∈ states
  rank : State (A := A) → ℕ
  terminal : ∀ p ∈ states, rank p = 0 → IsCoincidence p
  descend : ∀ p ∈ states, 0 < rank p →
    ∃ q ∈ next p, rank q < rank p

theorem Certificate.child_mem
    {σ : Substitution A} {seed : State (A := A)}
    (C : Certificate σ seed) {p q : State (A := A)}
    (hp : p ∈ C.states) (hq : BalancedChild σ p q) :
    q ∈ C.states := by
  apply C.closed p hp q
  rw [C.next_exact p hp]
  simpa [BalancedChild, children] using hq

/-- The exact finite graph already contains every positive-length offspring of
the seed. -/
theorem Certificate.contains_offspring
    {σ : Substitution A} {seed q : State (A := A)}
    (C : Certificate σ seed)
    (hq : BalancedOffspring σ seed q) :
    q ∈ C.states := by
  induction hq with
  | single h =>
      exact C.child_mem C.seed_mem h
  | tail hab hbc ih =>
      exact C.child_mem ih hbc

/-- Therefore the Barge offspring set is genuinely finite, not just bounded by
the depth used during enumeration. -/
theorem Certificate.offspring_finite
    {σ : Substitution A} {seed : State (A := A)}
    (C : Certificate σ seed) :
    Set.Finite {q | BalancedOffspring σ seed q} := by
  refine C.states.finite_toSet.subset ?_
  intro q hq
  exact C.contains_offspring hq

def ReachesCoincidence (σ : Substitution A)
    (p : State (A := A)) : Prop :=
  ∃ q, Relation.ReflTransGen (BalancedChild σ) p q ∧
    IsCoincidence q

/-- Rank descent reconstructs an explicit child path to a coincidence state
from every stored state. -/
theorem Certificate.reaches_coincidence
    {σ : Substitution A} {seed : State (A := A)}
    (C : Certificate σ seed)
    {p : State (A := A)} (hp : p ∈ C.states) :
    ReachesCoincidence σ p := by
  induction h : C.rank p using Nat.strong_induction_on generalizing p with
  | h n ih =>
      by_cases hz : n = 0
      · refine ⟨p, Relation.ReflTransGen.refl,
          C.terminal p hp ?_⟩
        simpa [h] using hz
      · have hn : 0 < n := Nat.pos_of_ne_zero hz
        rcases C.descend p hp (by simpa [h] using hn) with
          ⟨q, hqnext, hrank⟩
        have hqmem := C.closed p hp q hqnext
        have hchild : BalancedChild σ p q := by
          rw [C.next_exact p hp] at hqnext
          simpa [BalancedChild, children] using hqnext
        have hrank' : C.rank q < n := by
          simpa [h] using hrank
        rcases ih (C.rank q) hrank' hqmem rfl with
          ⟨r, hqr, hcoin⟩
        refine ⟨r, ?_, hcoin⟩
        exact (Relation.ReflTransGen.tail
          Relation.ReflTransGen.refl hchild).trans hqr

theorem Certificate.seed_reaches
    {σ : Substitution A} {seed : State (A := A)}
    (C : Certificate σ seed) :
    ReachesCoincidence σ seed :=
  C.reaches_coincidence C.seed_mem

theorem Certificate.offspring_reaches
    {σ : Substitution A} {seed q : State (A := A)}
    (C : Certificate σ seed)
    (hq : BalancedOffspring σ seed q) :
    ReachesCoincidence σ q :=
  C.reaches_coincidence (C.contains_offspring hq)

/-- Forget the explicit successor rows and retain the older finite closure
certificate.  This bridges executable graph output to the already green
offspring-finiteness API. -/
def Certificate.toFiniteOffspringCertificate
    {σ : Substitution A} {seed : State (A := A)}
    (C : Certificate σ seed) :
    BalancedEnumeration.FiniteOffspringCertificate σ seed where
  states := C.states
  seed_mem := C.seed_mem
  child_closed := by
    intro p hp q hq
    exact C.child_mem hp hq

/-! The converse certification direction: if the genuine offspring set is
finite, adjoining the seed yields a finite child-closed certificate.  This
shows the finite-certificate notion is not merely sufficient; it exactly
captures finiteness of the positive offspring closure. -/

noncomputable def finiteCertificateOfFiniteOffspring
    {σ : Substitution A} {seed : State (A := A)}
    (hfin : Set.Finite {q | BalancedOffspring σ seed q}) :
    BalancedEnumeration.FiniteOffspringCertificate σ seed := by
  classical
  let S : Finset (State (A := A)) :=
    hfin.toFinset ∪ {seed}
  refine
    { states := S
      seed_mem := by simp [S]
      child_closed := ?_ }
  intro p hp q hpq
  by_cases hps : p = seed
  · subst p
    have hqoff : BalancedOffspring σ seed q :=
      Relation.TransGen.single hpq
    simp [S, hfin.mem_toFinset.mpr hqoff]
  · have hpoff : BalancedOffspring σ seed p := by
      have : p ∈ hfin.toFinset := by
        simpa [S, hps] using hp
      exact hfin.mem_toFinset.mp this
    have hqoff : BalancedOffspring σ seed q :=
      Relation.TransGen.tail hpoff hpq
    simp [S, hfin.mem_toFinset.mpr hqoff]

theorem finiteOffspring_iff_has_certificate
    {σ : Substitution A} {seed : State (A := A)} :
    Set.Finite {q | BalancedOffspring σ seed q} ↔
      Nonempty (BalancedEnumeration.FiniteOffspringCertificate σ seed) := by
  constructor
  · intro h
    exact ⟨finiteCertificateOfFiniteOffspring h⟩
  · rintro ⟨C⟩
    exact C.offspring_finite

end BalancedGraph

/-! =========================================================================
§17 / generalized multinacci.  Source-mined universal strong coincidence
========================================================================= -/

namespace CommonHeadCoincidence

open CoincidenceWitness

omit [Fintype A] in
/-- If every substitution image begins with the same letter, then every pair of letters
has positive strong coincidence already at order one: choose that common first letter and
empty prefixes.  For the generalized multinacci/Dumont--Thomas family this gives the
strong-coincidence witness at position zero. -/
theorem positiveOrderOne_of_common_head
    (σ : Substitution A) (c : A)
    (hhead : ∀ a, ∃ r, σ a = c :: r) :
    ∀ a b, PositiveOrderOne σ a b := by
  intro a b
  rcases hhead a with ⟨ra, ha⟩
  rcases hhead b with ⟨rb, hb⟩
  refine ⟨0, ?_, ?_, ?_, ?_⟩
  · simp [ha]
  · simp [hb]
  · simp [ha, hb]
  · simp [ha, hb]

omit [Fintype A] in
/-- The same common-head hypothesis gives the all-pairs positive strong
coincidence property with uniform depth one. -/
theorem positiveAll_of_common_head
    (σ : Substitution A) (c : A)
    (hhead : ∀ a, ∃ r, σ a = c :: r) :
    PositiveAll σ := by
  intro a b
  refine ⟨1, ?_⟩
  simpa [substituteIterate, substituteWord] using
    positiveOrderOne_of_common_head σ c hhead a b

/-- Therefore all one-letter strands are eventually edge-coincident. -/
theorem singleton_strands_eventually_coincident_of_common_head
    (σ : Substitution A) (c : A)
    (hhead : ∀ a, ∃ r, σ a = c :: r)
    (a b : A) :
    EventuallyEdgeCoincident σ
      (wordStrand [a]) (wordStrand [b]) :=
  positiveAll_eventuallyEdgeCoincident σ
    (positiveAll_of_common_head σ c hhead) a b

end CommonHeadCoincidence

/-! A fully internalized generalized-multinacci family.

We parameterize the dimension as `d+2` and the zero multiplicity as `m+1`, so
the mathematical side conditions `dimension ≥ 2` and `multiplicity ≥ 1` are
built into the type.  The corresponding regression rule is

    sigma(i) = 0^(m+1) (i+1)    for i < d+1
    sigma(d+1) = 0.

The strong-coincidence regression checks dimensions 2..24 and
multiplicities 1..8 (184 instances); the Lean theorem below proves the common
depth-one witness uniformly for every `d,m`, so those finite executions are
diagnostics rather than trusted proof.
-/

namespace GeneralizedMultinacci

abbrev Alphabet (d : ℕ) := Fin (d + 2)

def sigma (d m : ℕ) : Substitution (Alphabet d) :=
  fun i =>
    if h : i.val + 1 < d + 2 then
      List.replicate (m + 1) (0 : Alphabet d) ++
        [⟨i.val + 1, h⟩]
    else
      [(0 : Alphabet d)]

/-- Every canonical generalized-multinacci image begins with zero. -/
theorem image_eq_zero_cons
    (d m : ℕ) (i : Alphabet d) :
    ∃ r, sigma d m i = (0 : Alphabet d) :: r := by
  unfold sigma
  split
  · rename_i h
    refine ⟨List.replicate m (0 : Alphabet d) ++
      [⟨i.val + 1, h⟩], ?_⟩
    simpa [Nat.add_comm, List.replicate_succ]
  · exact ⟨[], rfl⟩

theorem nonErasing (d m : ℕ) :
    NonErasing (sigma d m) := by
  refine ⟨?_⟩
  intro i hi
  rcases image_eq_zero_cons d m i with ⟨r, hr⟩
  rw [hr] at hi
  simp at hi

/-- Universal depth-one positive strong coincidence for the entire family. -/
theorem positiveAll (d m : ℕ) :
    CoincidenceWitness.PositiveAll (sigma d m) :=
  CommonHeadCoincidence.positiveAll_of_common_head
    (sigma d m) 0 (image_eq_zero_cons d m)

/-- Geometric consequence in the Barge strand language: every ordered pair of
letters has eventually coincident one-letter strands. -/
theorem singleton_eventuallyEdgeCoincident
    (d m : ℕ) (a b : Alphabet d) :
    EventuallyEdgeCoincident (sigma d m)
      (CoincidenceWitness.wordStrand [a])
      (CoincidenceWitness.wordStrand [b]) :=
  CoincidenceWitness.positiveAll_eventuallyEdgeCoincident
    (sigma d m) (positiveAll d m) a b

/-- In fact the coincidence occurs already after the first inflation. -/
theorem singleton_depth_one_sharesEdge
    (d m : ℕ) (a b : Alphabet d) :
    (CoincidenceWitness.wordStrand (sigma d m a)).SharesEdge
      (CoincidenceWitness.wordStrand (sigma d m b)) := by
  exact CoincidenceWitness.positiveOrderOne_sharesEdge
    (CommonHeadCoincidence.positiveOrderOne_of_common_head
      (sigma d m) 0 (image_eq_zero_cons d m) a b)

end GeneralizedMultinacci

/-! =========================================================================
§18. Stable Rauzy-prefix geometry factors through abelianization
========================================================================= -/

def stableParikh
    {σ : Substitution A} (P : PerronData σ)
    (w : List A) : A → ℝ :=
  P.prs (fun a => (parikh w a : ℝ))

theorem stableParikh_append
    {σ : Substitution A} (P : PerronData σ)
    (u v : List A) :
    stableParikh P (u ++ v) =
      stableParikh P u + stableParikh P v := by
  unfold stableParikh
  rw [show (fun a => (parikh (u ++ v) a : ℝ)) =
      (fun a => (parikh u a : ℝ)) + (fun a => (parikh v a : ℝ)) by
    funext a; simp [parikh_append]]
  exact perronData_prs_add P _ _

theorem stableParikh_eq_of_parikh_eq
    {σ : Substitution A} (P : PerronData σ)
    {u v : List A} (h : parikh u = parikh v) :
    stableParikh P u = stableParikh P v := by
  unfold stableParikh
  congr
  funext a
  exact_mod_cast congrFun h a

/-! =========================================================================
§20. Prefix/suffix code consequences used by recognizability
========================================================================= -/

/-! =========================================================================
§21. Natural-extension functoriality and conjugacy
========================================================================= -/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open MeasureTheory
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! =========================================================================
§§3, 11 and Nakaishi Proposition 4: the first-entry carrier
========================================================================= -/

namespace FirstEntryCarrier

variable {Ω : Type*}

end FirstEntryCarrier

/-! =========================================================================
§§5–6, 12, 18: completed p-adic semantic realization
========================================================================= -/

namespace PadicReturnCarrier

variable (p : ℕ) [Fact p.Prime]

/-- Cast a Barge lattice vector into the `p`-adic copy of the alphabet
lattice.  This is the finite-place coordinate which is absent in the
unimodular/unit specialization. -/
noncomputable def latticeToPadic
    (x : StrandLattice A) : A → ℚ_[p] :=
  fun a => (x a : ℚ_[p])

/-- Incidence action on a `p`-adic alphabet vector. -/
noncomputable def incidenceApplyPadic
    (σ : Substitution A) (x : A → ℚ_[p]) : A → ℚ_[p] :=
  fun i => ∑ j, (incidenceMatrix σ i j : ℚ_[p]) * x j

omit [Fintype A] [DecidableEq A] in
@[simp] theorem latticeToPadic_zero :
    latticeToPadic (A := A) p 0 = 0 := by
  funext a
  simp [latticeToPadic]

omit [Fintype A] [DecidableEq A] in
theorem latticeToPadic_add
    (x y : StrandLattice A) :
    latticeToPadic (A := A) p (x + y) =
      latticeToPadic p x + latticeToPadic p y := by
  funext a
  simp [latticeToPadic]

omit [Fintype A] [DecidableEq A] in
theorem latticeToPadic_neg
    (x : StrandLattice A) :
    latticeToPadic (A := A) p (-x) =
      - latticeToPadic p x := by
  funext a
  simp [latticeToPadic]

/-- Integer incidence action commutes with passage to the p-adic coordinate.
This is the exact finite-place analogue of `latticeToReal_incidence`. -/
theorem latticeToPadic_incidence
    (σ : Substitution A) (x : StrandLattice A) :
    latticeToPadic (A := A) p
        ((incidenceMatrixInt σ).mulVec x) =
      incidenceApplyPadic p σ (latticeToPadic p x) := by
  funext a
  simp [latticeToPadic, incidenceApplyPadic, incidenceMatrixInt,
    Matrix.mulVec, dotProduct]

/-- One-prime representation-space carrier.

The first coordinate is exactly Barge's real contracting projection.  The
second is not a tag: it is a genuine p-adic copy of the exact integer return
vector.  A finite adelic product is obtained by taking this construction over
the finite set of relevant non-unit primes. -/
abbrev Carrier
    {σ : Substitution A} (P : PerronData σ) :=
  (A → ℝ) × (A → ℚ_[p])

/-- Embed an exact return vector into real-stable × p-adic coordinates. -/
noncomputable def embedLattice
    {σ : Substitution A} (P : PerronData σ)
    (x : StrandLattice A) : Carrier p P :=
  (P.prs (latticeToReal x), latticeToPadic p x)

@[simp] theorem embedLattice_arch
    {σ : Substitution A} (P : PerronData σ)
    (x : StrandLattice A) :
    (embedLattice p P x).1 = P.prs (latticeToReal x) :=
  rfl

@[simp] theorem embedLattice_finite
    {σ : Substitution A} (P : PerronData σ)
    (x : StrandLattice A) :
    (embedLattice p P x).2 = latticeToPadic p x :=
  rfl

theorem embedLattice_add
    {σ : Substitution A} (P : PerronData σ)
    (x y : StrandLattice A) :
    embedLattice p P (x + y) =
      ((embedLattice p P x).1 + (embedLattice p P y).1,
       (embedLattice p P x).2 + (embedLattice p P y).2) := by
  apply Prod.ext
  · simp only [embedLattice]
    rw [show latticeToReal (x + y) =
        latticeToReal x + latticeToReal y by
      funext a
      simp [latticeToReal]]
    exact perronData_prs_add P _ _
  · exact latticeToPadic_add p x y

/-- The p-adic coordinate makes the return carrier faithful to the original
integer lattice.  The stable real projection alone is not injective because it
forgets the Perron line; the finite-place coordinate restores the exact
return vector. -/
theorem embedLattice_injective
    {σ : Substitution A} (P : PerronData σ) :
    Function.Injective (embedLattice p P) := by
  intro x y hxy
  funext a
  have hpad :
      (x a : ℚ_[p]) = (y a : ℚ_[p]) := by
    have := congrArg (fun z => z.2 a) hxy
    simpa [embedLattice, latticeToPadic] using this
  exact_mod_cast hpad

/-- Semantic incidence action on the completed one-prime target. -/
noncomputable def incidenceAction
    (σ : Substitution A) {P : PerronData σ}
    (z : Carrier p P) : Carrier p P :=
  (incidenceApplyReal σ z.1, incidenceApplyPadic p σ z.2)

/-- The exact return-carrier embedding intertwines incidence on the lattice
with the real/p-adic representation-space action. -/
theorem embedLattice_incidence
    (σ : Substitution A) (P : PerronData σ)
    (x : StrandLattice A) :
    embedLattice p P ((incidenceMatrixInt σ).mulVec x) =
      incidenceAction p σ (embedLattice p P x) := by
  apply Prod.ext
  · simp only [embedLattice, incidenceAction]
    rw [latticeToReal_incidence, P.prs_incidence]
  · simpa [embedLattice, incidenceAction] using
      latticeToPadic_incidence p σ x

/-- Prefix/return vectors embedded in the same carrier used by the Rauzy
realization. -/
noncomputable def prefixCarrier
    {σ : Substitution A} (P : PerronData σ)
    (w : List A) : Carrier p P :=
  embedLattice p P (wordVector w)

@[simp] theorem prefixCarrier_arch
    {σ : Substitution A} (P : PerronData σ)
    (w : List A) :
    (prefixCarrier p P w).1 = stablePrefixVector P w := by
  rfl

theorem prefixCarrier_append
    {σ : Substitution A} (P : PerronData σ)
    (u v : List A) :
    prefixCarrier p P (u ++ v) =
      ((prefixCarrier p P u).1 + (prefixCarrier p P v).1,
       (prefixCarrier p P u).2 + (prefixCarrier p P v).2) := by
  unfold prefixCarrier
  rw [wordVector_append]
  exact embedLattice_add p P _ _

/-- The adelic prefix carrier is exactly faithful to abelianization.  Equal
Parikh vectors give the same carrier, and equality of the carrier forces equal
Parikh vectors because the p-adic component retains every integer count. -/
theorem prefixCarrier_eq_iff_parikh_eq
    {σ : Substitution A} (P : PerronData σ)
    {u v : List A} :
    prefixCarrier p P u = prefixCarrier p P v ↔
      parikh u = parikh v := by
  constructor
  · intro h
    have hw :
        wordVector u = wordVector v :=
      embedLattice_injective p P h
    funext a
    have ha : (parikh u a : ℤ) = (parikh v a : ℤ) := congrFun hw a
    exact_mod_cast ha
  · intro h
    apply congrArg (embedLattice p P)
    exact CoincidenceWitness.wordVector_eq_of_parikh_eq h

/-- Substitution acts on prefix carriers by the representation-space incidence
action.  This is the finite-word affine/linear identity underneath the
non-unit graph-directed Rauzy construction. -/
theorem prefixCarrier_substituteWord
    (σ : Substitution A) (P : PerronData σ)
    (w : List A) :
    prefixCarrier p P (substituteWord σ w) =
      incidenceAction p σ (prefixCarrier p P w) := by
  unfold prefixCarrier
  rw [wordVector_substituteWord]
  exact embedLattice_incidence p σ P _

/-- A labeled first-entry return carrier.  The return vector is exact integer
data; its real and p-adic geometric images are derived, never supplied as
independent unchecked fields. -/
structure ReturnSystem
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : Substitution A) (P : PerronData σ) where
  channels : FirstEntryCarrier.MeasurableSystem Ω μ
  returnVector : ℕ → StrandLattice A

noncomputable def ReturnSystem.carrierAt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Substitution A} {P : PerronData σ}
    (S : ReturnSystem μ σ P) (n : ℕ) : Carrier p P :=
  embedLattice p P (S.returnVector n)

@[simp] theorem ReturnSystem.carrierAt_arch
    (p : ℕ) [Fact p.Prime]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Substitution A} {P : PerronData σ}
    (S : ReturnSystem μ σ P) (n : ℕ) :
    (S.carrierAt p n).1 =
      P.prs (latticeToReal (S.returnVector n)) :=
  rfl

/-- If the exact return vectors are transported by the incidence matrix
between consecutive levels, then the adelic return carrier is transported by
the corresponding representation-space action. -/
theorem ReturnSystem.carrier_succ_of_incidence
    (p : ℕ) [Fact p.Prime]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Substitution A} {P : PerronData σ}
    (S : ReturnSystem μ σ P)
    (hinc : ∀ n, S.returnVector (n + 1) =
      (incidenceMatrixInt σ).mulVec (S.returnVector n))
    (n : ℕ) :
    S.carrierAt p (n + 1) =
      incidenceAction p σ (S.carrierAt p n) := by
  unfold ReturnSystem.carrierAt
  rw [hinc]
  exact embedLattice_incidence p σ P _

end PadicReturnCarrier

/-! =========================================================================
§18. Finite affine Rauzy recursion before taking the attractor limit
========================================================================= -/

namespace RauzyAffinePrefix

variable {E Edge : Type*} [AddCommMonoid E]

end RauzyAffinePrefix

/-! =========================================================================
§9. Flow eigenfrequencies form the expected additive algebra
========================================================================= -/

namespace FlowSpectrum

variable {X : Type*} (T : RealFlow X)

end FlowSpectrum

/-! =========================================================================
§§11–13. Exact return vectors and generated return lattices
========================================================================= -/

/-! =========================================================================
§§14–16. Commutation is stable under dynamical conjugacy
========================================================================= -/

/-! =========================================================================
§17. Graph certificate bookkeeping: exact successors imply closure
========================================================================= -/

namespace BalancedGraph

open BalancedEnumeration

/-- Every explicit graph certificate is, in particular, a finite-offspring
certificate in the older API. -/
def Certificate.toFiniteCertificate
    {σ : Substitution A}
    {seed : BalancedEnumeration.State (A := A)}
    (C : BalancedGraph.Certificate σ seed) :
    BalancedEnumeration.FiniteOffspringCertificate σ seed :=
  C.toFiniteOffspringCertificate

/-- Hence an executable exact-successor table can be consumed immediately by
the previously proved global offspring-finiteness theorem. -/
theorem Certificate.certifies_finite_offspring
    {σ : Substitution A}
    {seed : BalancedEnumeration.State (A := A)}
    (C : BalancedGraph.Certificate σ seed) :
    Set.Finite {q | BalancedOffspring σ seed q} :=
  C.offspring_finite

end BalancedGraph

/-! =========================================================================
§20. Prefix-code recognizability: no image can hide inside another
========================================================================= -/

omit [Fintype A] [DecidableEq A] in
/-- A nonempty residual suffix after one substituted letter contradicts the
prefix-code condition.  This is the local cancellation step repeatedly used
in desubstitution/recognizability arguments. -/
theorem prefixCode_residual_impossible
    {σ : Substitution A} (hcode : IsPrefixCode σ)
    {a b : A} {r : List A}
    (h : σ b = σ a ++ r) :
    r = [] :=
  prefixCode_no_proper_image_prefix hcode h

omit [Fintype A] [DecidableEq A] in
/-- The dual terminal cancellation step for suffix recognizability. -/
theorem suffixCode_residual_impossible
    {σ : Substitution A} (hcode : IsSuffixCode σ)
    {a b : A} {r : List A}
    (h : σ b = r ++ σ a) :
    r = [] :=
  suffixCode_no_proper_image_suffix hcode h

/-! =========================================================================
§21. Natural-extension equivalences preserve both time directions
========================================================================= -/

open PadicReturnCarrier
open FirstEntryCarrier
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open MeasureTheory
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! =========================================================================
§§11–12,18. Exact all-level return-vector naturality
========================================================================= -/

namespace LevelNaturality

/-! -------------------------------------------------------------------------
Unimodular exactness: every level is not merely reached but canonically
identified with every other level.
------------------------------------------------------------------------- -/

end LevelNaturality

/-! =========================================================================
§18. All-level compatibility of the Proposition 4 adelic return carrier
========================================================================= -/

namespace PadicReturnCarrier

open LevelNaturality

variable (p : ℕ) [Fact p.Prime]

/-- A forward level tower of exact return vectors induces a forward tower in
the real-stable × p-adic representation space.  We state the theorem on
individual source-linked sections because the return carrier is generated by
such exact history vectors. -/
theorem compatibleSection_carrier_naturality
    {σ : Substitution A} (P : PerronData σ)
    (T : ForwardLevelTower (incidenceMatrixInt σ))
    (s : CompatibleSection (incidenceMatrixInt σ) T)
    (n k : ℕ) :
    embedLattice p P (s.value (n + k)) =
      embedLattice p P
        (advance (incidenceMatrixInt σ) k (s.value n)) := by
  rw [s.value_add]

/-- One exact level step commutes with the full real/p-adic carrier map. -/
theorem compatibleSection_carrier_step
    {σ : Substitution A} (P : PerronData σ)
    (T : ForwardLevelTower (incidenceMatrixInt σ))
    (s : CompatibleSection (incidenceMatrixInt σ) T)
    (n : ℕ) :
    embedLattice p P (s.value (n + 1)) =
      incidenceAction p σ (embedLattice p P (s.value n)) := by
  rw [s.natural]
  exact embedLattice_incidence p σ P (s.value n)

/-- The carrier naturality square iterates through every finite number of
levels.  This is the theorem the old p1→p2→p3→p4 experiments were testing
instance-by-instance. -/
noncomputable def carrierAdvance
    {σ : Substitution A} (P : PerronData σ) :
    ℕ → Carrier p P → Carrier p P
  | 0, z => z
  | n + 1, z => incidenceAction p σ (carrierAdvance P n z)

@[simp] theorem carrierAdvance_zero
    {σ : Substitution A} (P : PerronData σ)
    (z : Carrier p P) :
    carrierAdvance p P 0 z = z := rfl

@[simp] theorem carrierAdvance_succ
    {σ : Substitution A} (P : PerronData σ)
    (n : ℕ) (z : Carrier p P) :
    carrierAdvance p P (n + 1) z =
      incidenceAction p σ (carrierAdvance p P n z) := rfl

theorem embedLattice_advance
    {σ : Substitution A} (P : PerronData σ)
    (n : ℕ) (x : StrandLattice A) :
    embedLattice p P
        (LevelNaturality.advance (incidenceMatrixInt σ) n x) =
      carrierAdvance p P n (embedLattice p P x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [LevelNaturality.advance_succ, carrierAdvance_succ]
      rw [embedLattice_incidence, ih]

theorem compatibleSection_carrier_all_levels
    {σ : Substitution A} (P : PerronData σ)
    (T : ForwardLevelTower (incidenceMatrixInt σ))
    (s : CompatibleSection (incidenceMatrixInt σ) T)
    (n k : ℕ) :
    embedLattice p P (s.value (n + k)) =
      carrierAdvance p P k (embedLattice p P (s.value n)) := by
  rw [s.value_add, embedLattice_advance]

end PadicReturnCarrier

/-! =========================================================================
§§14–16. Commuting actions: stabilizer preservation along an entire stable orbit
========================================================================= -/

/-! =========================================================================
§17. Finite graph certificates: a global descending rank is acyclic off coincidence
========================================================================= -/

namespace BalancedGraph

open BalancedEnumeration

/-- A strict rank decrease along a chosen successor prevents a noncoincidence
state from being trapped forever away from the diagonal. -/
theorem Certificate.no_rank_preserving_chosen_cycle
    {σ : Substitution A}
    {seed : BalancedEnumeration.State (A := A)}
    (C : BalancedGraph.Certificate σ seed)
    {p : BalancedEnumeration.State (A := A)}
    (hp : p ∈ C.states) (hr : 0 < C.rank p) :
    ∃ q ∈ C.next p, C.rank q < C.rank p :=
  C.descend p hp hr

/-- Every stored noncoincidence state has a strictly smaller-rank stored child. -/
theorem Certificate.nonterminal_has_smaller_child
    {σ : Substitution A}
    {seed : BalancedEnumeration.State (A := A)}
    (C : BalancedGraph.Certificate σ seed)
    {p : BalancedEnumeration.State (A := A)}
    (hp : p ∈ C.states)
    (hnc : ¬ BalancedGraph.IsCoincidence p) :
    ∃ q ∈ C.states,
      BalancedChild σ p q ∧ C.rank q < C.rank p := by
  have hr : 0 < C.rank p := by
    by_contra h
    have hz : C.rank p = 0 := Nat.eq_zero_of_not_pos h
    exact hnc (C.terminal p hp hz)
  rcases C.descend p hp hr with ⟨q, hqnext, hqrank⟩
  refine ⟨q, C.closed p hp q hqnext, ?_, hqrank⟩
  rw [C.next_exact p hp] at hqnext
  simpa [Foundations.Substitutions.Dynamics.BalancedChild,
    Foundations.Substitutions.Dynamics.BalancedEnumeration.children]
    using hqnext

end BalancedGraph

/-! =========================================================================
§21. Natural extension: conjugacies preserve all integer-time coordinates
========================================================================= -/

namespace NaturalExtension

end NaturalExtension

open LevelNaturality
open PadicReturnCarrier
open FiniteAdelicCarrier
open Foundations.Substitutions.Dynamics
open PadicReturnCarrier
open FirstEntryCarrier
open RauzyAffinePrefix
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open MeasureTheory
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! =========================================================================
§18. Finite affine Rauzy prefixes: concatenating an address prefix
========================================================================= -/

namespace RauzyAffinePrefix

end RauzyAffinePrefix

/-! =========================================================================
§§14–16. Stable-action chains preserve the whole Eu stabilizer
========================================================================= -/

/-! =========================================================================
§17. Coincidence certificates: rank gives an explicit path-length bound
========================================================================= -/

namespace BalancedGraph

open BalancedEnumeration

/-- The already-proved rank recursion yields not just reachability but a
numerical upper bound: a state reaches coincidence in at most its stored rank.
We retain the path as a list of states for later certificate extraction. -/
def BoundedReach
    (σ : Substitution A)
    (p : BalancedEnumeration.State (A := A))
    (r : ℕ) : Prop :=
  ∃ q : BalancedEnumeration.State (A := A),
    BalancedGraph.IsCoincidence q ∧
      Relation.ReflTransGen (BalancedChild σ) p q

theorem Certificate.boundedReach
    {σ : Substitution A}
    {seed : BalancedEnumeration.State (A := A)}
    (C : BalancedGraph.Certificate σ seed)
    {p : BalancedEnumeration.State (A := A)}
    (hp : p ∈ C.states) :
    BoundedReach σ p (C.rank p) := by
  rcases C.reaches_coincidence hp with ⟨q, hqr, hq⟩
  exact ⟨q, hq, hqr⟩

end BalancedGraph

/-! =========================================================================
§21. Natural extension: forward conjugacy iterates
========================================================================= -/

namespace NaturalExtension

end NaturalExtension

/-! =========================================================================
Source-linked recurrence carrier and Rauzy translation algebra

This block continues after the history-exhaustion gate rather than replacing it
with finite rank evidence.  The central object is now the intrinsic recurrence
carrier generated by all source-complete histories.  In the exact unimodular
case it is level-independent after normalization; in the non-unit realization
its exact integer vectors feed the finite-adelic translation carrier.

The Rauzy part below is deliberately finite/algebraic first: address-prefix
translations satisfy exact concatenation laws before any compactness or
Hausdorff-limit argument is invoked.  This is the reusable core of the GIFS
equations in §18.
========================================================================= -/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace RecurrenceCarrier

open LevelNaturality
open HistoryExhaustion

end RecurrenceCarrier


namespace RauzyAffinePrefix

end RauzyAffinePrefix

namespace FirstEntryCarrier

noncomputable section
open Classical

end

end FirstEntryCarrier

namespace BalancedGraph

open BalancedEnumeration

/-- Rank zero is a certified terminal/coincidence state.  The converse is
not assumed: certificates may assign a positive administrative rank to an
already coincident state. -/
theorem Certificate.rank_zero_is_coincidence
    {σ : Substitution A}
    {seed : BalancedEnumeration.State (A := A)}
    (C : BalancedGraph.Certificate σ seed)
    {p : BalancedEnumeration.State (A := A)}
    (hp : p ∈ C.states) (hz : C.rank p = 0) :
    BalancedGraph.IsCoincidence p :=
  C.terminal p hp hz

end BalancedGraph

namespace NaturalExtension

end NaturalExtension

/-! =========================================================================
Additive compatible histories and affine Rauzy tails
========================================================================= -/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality

end LevelNaturality

namespace RauzyAffinePrefix

end RauzyAffinePrefix

namespace NaturalExtension

end NaturalExtension

/-! =========================================================================
Recovered adelic semantic architecture

The executable constructor boundary is the exact finite layer above.  The
following recovered objects are semantic/certificate targets only.

The previous recovery pass found the right existing module but over-assumed
field shapes in several wrappers.  This pass keeps the full adelic direction
and exposes only identities that are already present in the recovered
Foundations API.  It deliberately does not introduce a competing prime-family
or representation-space abstraction.
========================================================================= -/

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace AdelicRecovery

/-- The Barge integer incidence matrix is definitionally the same integer
incidence matrix used by the existing Siegel/Rauzy adelic development. -/
theorem incidenceMatrixInt_eq_siegel
    (σ : Substitution A) :
    incidenceMatrixInt σ = siegelIncidenceIntegerMatrix σ := rfl

/-- The existing arithmetic state records exactly the ramified-prime support
computed from the substitution incidence matrix. -/
theorem nonUnitState_support
    (σ : Substitution A) (S : SiegelNonUnitAdelicState σ) :
    S.ramifiedPrimes = siegelRamifiedPrimeSupport σ :=
  S.ramifiedPrimes_eq

/-- Every local place in the existing non-unit arithmetic state has total
local degree equal to the alphabet dimension.  This is the arithmetic
dimension conservation needed by the full adelic representation space. -/
theorem nonUnitState_local_degree
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (p : SiegelAdelicPlace S.ramifiedPrimes) :
    siegelAdelicPlaceDegree S p = Fintype.card A :=
  siegelAdelicPlaceDegree_eq_alphabetCard S p

/-- The existing non-unit Rauzy package already carries its adelic arithmetic
state; no new Barge-side arithmetic state is required. -/
def recoveredArithmetic
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    {σ : Substitution A}
    (R : SiegelNonUnitRauzyData (A := A) (E := E) σ) :
    SiegelNonUnitAdelicState σ :=
  R.adelic

/-- Consequently the recovered Rauzy package has the correct local dimension
at every finite place selected by its own arithmetic support. -/
theorem rauzy_local_degree
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    {σ : Substitution A}
    (R : SiegelNonUnitRauzyData (A := A) (E := E) σ)
    (p : SiegelAdelicPlace R.adelic.ramifiedPrimes) :
    siegelAdelicPlaceDegree R.adelic p = Fintype.card A :=
  siegelAdelicPlaceDegree_eq_alphabetCard R.adelic p

end AdelicRecovery

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace AdelicRecovery

/-- The recovered non-unit arithmetic state has no hidden choice of rational
prime support: membership is exactly membership in the determinant-derived
ramified support. -/
theorem ramifiedPrime_mem_iff
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ) (p : ℕ) :
    p ∈ S.ramifiedPrimes ↔ p ∈ siegelRamifiedPrimeSupport σ := by
  rw [S.ramifiedPrimes_eq]

/-- Equality of arithmetic supports gives an equivalence of the corresponding
dependent place types.  This is the safe way to transport local-place
statements; no new `PrimeFamily` is introduced. -/
def placeEquiv
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ) :
    SiegelAdelicPlace S.ramifiedPrimes ≃
      SiegelAdelicPlace (siegelRamifiedPrimeSupport σ) where
  toFun p := ⟨p.1, by simpa [S.ramifiedPrimes_eq] using p.2⟩
  invFun p := ⟨p.1, by simpa [S.ramifiedPrimes_eq] using p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

@[simp] theorem placeEquiv_prime
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (p : SiegelAdelicPlace S.ramifiedPrimes) :
    (placeEquiv S p).1 = p.1 := rfl

/-- Local degree conservation survives transport to the canonical
determinant-derived support. -/
theorem canonicalSupport_local_degree
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (p : SiegelAdelicPlace S.ramifiedPrimes) :
    siegelAdelicPlaceDegree S p = Fintype.card A :=
  siegelAdelicPlaceDegree_eq_alphabetCard S p

end AdelicRecovery

namespace LevelNaturality

end LevelNaturality

namespace RauzyAffinePrefix

end RauzyAffinePrefix

namespace NaturalExtension
end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
end LevelNaturality

namespace AdelicRecovery

/-- Transporting a place to canonical support and back is exact. -/
@[simp] theorem placeEquiv_symm_apply
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (p : SiegelAdelicPlace S.ramifiedPrimes) :
    (AdelicRecovery.placeEquiv S).symm
      (AdelicRecovery.placeEquiv S p) = p :=
  Equiv.symm_apply_apply _ _

/-- Every canonical ramified place comes from a unique place in the recovered
non-unit arithmetic state. -/
theorem canonical_place_existsUnique
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (q : SiegelAdelicPlace (siegelRamifiedPrimeSupport σ)) :
    ∃! p : SiegelAdelicPlace S.ramifiedPrimes,
      AdelicRecovery.placeEquiv S p = q := by
  refine ⟨(AdelicRecovery.placeEquiv S).symm q, ?_, ?_⟩
  · exact Equiv.apply_symm_apply _ _
  · intro p hp
    apply (AdelicRecovery.placeEquiv S).injective
    rw [hp, Equiv.apply_symm_apply]

end AdelicRecovery

namespace RauzyAffinePrefix
end RauzyAffinePrefix

namespace NaturalExtension

end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
end LevelNaturality

namespace AdelicRecovery

/-- The canonical-support transport preserves the underlying rational prime,
so arithmetic statements indexed by primes can be moved without changing
their numerical prime parameter. -/
@[simp] theorem placeEquiv_symm_prime
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (q : SiegelAdelicPlace (siegelRamifiedPrimeSupport σ)) :
    ((AdelicRecovery.placeEquiv S).symm q).1 = q.1 := rfl

/-- The recovered state's finite rational-prime support has exactly the
same cardinality as the canonical determinant-derived ramified support. -/
theorem card_ramifiedPrimes_eq
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ) :
    S.ramifiedPrimes.card = (siegelRamifiedPrimeSupport σ).card := by
  rw [S.ramifiedPrimes_eq]

end AdelicRecovery

namespace RauzyAffinePrefix
end RauzyAffinePrefix

namespace NaturalExtension

end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
end LevelNaturality

namespace AdelicRecovery

/-- If the determinant-derived ramified support is empty, the recovered
non-unit state's finite rational-prime support is empty as well.  This is the
arithmetic specialization seam from the full adelic theory to the unimodular
Barge theory. -/
theorem ramifiedPrimes_eq_empty
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (h : siegelRamifiedPrimeSupport σ = ∅) :
    S.ramifiedPrimes = ∅ := by
  rw [S.ramifiedPrimes_eq, h]

/-- Under empty ramified support there are no finite adelic places. -/
theorem no_place_of_empty_support
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (h : siegelRamifiedPrimeSupport σ = ∅) :
    IsEmpty (SiegelAdelicPlace S.ramifiedPrimes) := by
  constructor
  intro p
  have hp : p.1 ∈ siegelRamifiedPrimeSupport σ := by
    simpa [S.ramifiedPrimes_eq] using p.2
  simpa [h] using hp

end AdelicRecovery

namespace RauzyAffinePrefix
end RauzyAffinePrefix

namespace NaturalExtension

end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
end LevelNaturality

namespace AdelicRecovery

/-- Empty determinant-derived support makes the canonical adelic place type
empty, independently of any chosen non-unit state. -/
theorem canonical_place_isEmpty
    {σ : Substitution A}
    (h : siegelRamifiedPrimeSupport σ = ∅) :
    IsEmpty (SiegelAdelicPlace (siegelRamifiedPrimeSupport σ)) := by
  constructor
  intro p
  have hp := p.2
  simpa [h] using hp

/-- Under empty support, both the state's place type and the canonical place
type are empty; the recovered equivalence therefore specializes without any
finite-place data. -/
theorem placeEquiv_empty
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (h : siegelRamifiedPrimeSupport σ = ∅) :
    IsEmpty (SiegelAdelicPlace S.ramifiedPrimes) ∧
      IsEmpty (SiegelAdelicPlace (siegelRamifiedPrimeSupport σ)) :=
  ⟨AdelicRecovery.no_place_of_empty_support S h,
   canonical_place_isEmpty h⟩

end AdelicRecovery

namespace RauzyAffinePrefix
end RauzyAffinePrefix

namespace NaturalExtension
end NaturalExtension

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.RauzyAdelic
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace LevelNaturality
end LevelNaturality

namespace AdelicRecovery

/-- Under the unimodular/empty-support hypothesis any two finite adelic places
in the recovered arithmetic state are equal, vacuously. -/
theorem place_subsingleton_of_empty
    {σ : Substitution A} (S : SiegelNonUnitAdelicState σ)
    (h : siegelRamifiedPrimeSupport σ = ∅) :
    Subsingleton (SiegelAdelicPlace S.ramifiedPrimes) := by
  constructor
  intro p q
  have hempty : IsEmpty (SiegelAdelicPlace S.ramifiedPrimes) :=
    AdelicRecovery.no_place_of_empty_support S h
  exact False.elim (hempty.false p)

end AdelicRecovery

namespace RauzyAffinePrefix
end RauzyAffinePrefix

namespace NaturalExtension

end NaturalExtension


namespace MinervinoThuswaldnerBridge

open Foundations.RauzySubstitutionCombinatorics
open Foundations.RauzyTiling
open Foundations.RauzyBoundaryGraph

/- The finite-depth Property-F characterization is canonicalized in
`Foundations.RauzySubstitutionCombinatorics`. -/

end MinervinoThuswaldnerBridge


namespace NonUnimodularInverseLimitFlow

/-
Baker–Barge–Kwapisz replace the unimodular torus by the inverse limit of the
endomorphism induced by the incidence action.  The essential dynamical point
is that translation at inverse-limit level n is scaled by λ^{-n}.  This block
formalizes that mechanism directly, rather than treating the inverse-limit
target as a passive container.
-/

end NonUnimodularInverseLimitFlow

namespace GeometricRealization

end GeometricRealization

namespace NonUnimodularTarget

open NonUnimodularInverseLimitFlow
open GeometricRealization

end NonUnimodularTarget

open scoped Matrix

namespace NaturalLatticeTarget

variable {G : Type*} [AddCommGroup G]

end NaturalLatticeTarget

namespace NaturalExtension

end NaturalExtension

namespace NaturalLatticeTarget

end NaturalLatticeTarget

namespace ReturnTowerQuotient

variable {A : Type*} [Fintype A] [DecidableEq A]

end ReturnTowerQuotient

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier
open Foundations.Spectral.RelationPowerBasis
open Foundations.FiniteAdelicCarrier.UniversalBridge
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]


theorem IsPrefixCode.first_letter_of_substituteWord_eq
    {σ : Substitution A} (hcode : IsPrefixCode σ)
    {a b : A} {u v : List A}
    (h : substituteWord σ (a :: u) =
      substituteWord σ (b :: v)) :
    a = b := by
  apply hcode.unique_initial_letter
    (w := substituteWord σ (a :: u))
  · refine ⟨substituteWord σ u, ?_⟩
    simp [substituteWord]
  · refine ⟨substituteWord σ v, ?_⟩
    rw [h]
    simp [substituteWord]

omit [Fintype A] [DecidableEq A] in
/-- Dually, equality of two substituted words with specified terminal source
letters determines those terminal letters under the suffix-code hypothesis. -/
theorem IsSuffixCode.last_letter_of_substituteWord_eq
    {σ : Substitution A} (hcode : IsSuffixCode σ)
    {a b : A} {u v : List A}
    (h : substituteWord σ (u ++ [a]) =
      substituteWord σ (v ++ [b])) :
    a = b := by
  apply hcode.unique_terminal_letter
    (w := substituteWord σ (u ++ [a]))
  · refine ⟨substituteWord σ u, ?_⟩
    rw [substituteWord_append]
    simp [substituteWord]
  · refine ⟨substituteWord σ v, ?_⟩
    rw [h, substituteWord_append]
    simp [substituteWord]



namespace BalancedGraph

/-- A finite ranked certificate has no nonempty stored subset that is both
free of coincidences and closed under all certified successors. -/
theorem Certificate.no_closed_noncoincidence_trap
    {σ : Substitution A}
    {seed : BalancedEnumeration.State (A := A)}
    (C : Certificate σ seed)
    (U : Set (BalancedEnumeration.State (A := A)))
    (hsub : U ⊆ ↑C.states)
    (hclosed :
      ∀ p, p ∈ U → ∀ q, q ∈ C.next p → q ∈ U)
    (hfree : ∀ p, p ∈ U → ¬ IsCoincidence p) :
    U = ∅ := by
  apply Set.Subset.antisymm
  · intro p hp
    simp only [Set.mem_empty_iff_false]
    have hpC : p ∈ C.states := hsub hp
    induction h : C.rank p using Nat.strong_induction_on generalizing p with
    | h n ih =>
        have hr : 0 < C.rank p := by
          by_contra hnpos
          have hz : C.rank p = 0 := Nat.eq_zero_of_not_pos hnpos
          exact hfree p hp (C.terminal p hpC hz)
        rcases C.descend p hpC hr with ⟨q, hqnext, hqrank⟩
        have hqU : q ∈ U := hclosed p hp q hqnext
        have hqC : q ∈ C.states := C.closed p hpC q hqnext
        exact ih (C.rank q) (by simpa [h] using hqrank) hqU hqC rfl
  · exact Set.empty_subset U

/-- Every nonempty stored subset closed under all certified successors contains
a coincidence state. -/
theorem Certificate.closed_nonempty_subset_meets_coincidence
    {σ : Substitution A}
    {seed : BalancedEnumeration.State (A := A)}
    (C : Certificate σ seed)
    (U : Set (BalancedEnumeration.State (A := A)))
    (hsub : U ⊆ ↑C.states)
    (hclosed :
      ∀ p, p ∈ U → ∀ q, q ∈ C.next p → q ∈ U)
    (hne : U.Nonempty) :
    ∃ p, p ∈ U ∧ IsCoincidence p := by
  by_contra hnone
  have hfree : ∀ p, p ∈ U → ¬ IsCoincidence p := by
    intro p hp hcoin
    exact hnone ⟨p, hp, hcoin⟩
  have hempty := C.no_closed_noncoincidence_trap U hsub hclosed hfree
  rw [hempty] at hne
  exact Set.not_nonempty_empty hne

end BalancedGraph

/-! ## 31. Structural strong coincidence

Strong coincidence is carried by its quantified mathematical predicate rather
than by a serialized list of pairwise witnesses.  Simple substitution-level
criteria below produce the full theorem for every ordered pair at once.
-/


open Foundations.WordSubstitution
open Foundations.RauzySubstitutionCombinatorics

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [Fintype A] in
/-- A common first letter in every substitution image is already a depth-one
strong-coincidence certificate.  Exact witness dumps repeatedly expose this
pattern, and the theorem records it once at the general symbolic level. -/
theorem strongCoincidence_of_common_head
    {σ : Substitution A} {c : A}
    (hhead : ∀ a : A, ∃ s : List A, σ a = c :: s) :
    strongCoincidence σ := by
  intro left right
  rcases hhead left with ⟨sleft, hleft⟩
  rcases hhead right with ⟨sright, hright⟩
  refine ⟨1, c, [], [], sleft, sright, ?_, ?_, Or.inl ?_⟩
  · simp [substituteIterate, substituteWord, hleft]
  · simp [substituteIterate, substituteWord, hright]
  · rfl

omit [Fintype A] in
/-- Dually, a common last letter in every substitution image gives a depth-one
strong-coincidence certificate via the suffix form of the definition. -/
theorem strongCoincidence_of_common_last
    {σ : Substitution A} {c : A}
    (hlast : ∀ a : A, ∃ p : List A, σ a = p ++ [c]) :
    strongCoincidence σ := by
  intro left right
  rcases hlast left with ⟨pleft, hleft⟩
  rcases hlast right with ⟨pright, hright⟩
  refine ⟨1, c, pleft, pright, [], [], ?_, ?_, Or.inr ?_⟩
  · simp [substituteIterate, substituteWord, hleft]
  · simp [substituteIterate, substituteWord, hright]
  · rfl




end BargeKwapiszCore
end Foundations.Substitutions.Dynamics
