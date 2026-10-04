import Mathlib
import Foundations.AdelicPowerBasis
import Foundations.InfiniteRealizationData
import Foundations.WordSubstitution
import Foundations.RauzySubstitutionCombinatorics
import Foundations.FiniteDescent
import Foundations.Spectral.PFExistence
import Foundations.Spectral.CompanionRootGap
import Foundations.RootIsolation
import Foundations.FaddeevLeVerrierQ
import Foundations.CompanionCharpoly
import Foundations.NumberTheory.PerronQBeta
import Foundations.Spectral.ExactQCharpoly
import Foundations.FiniteAdelicCarrier.ExecutableRuntime
import Foundations.FiniteAdelicCarrier.ExecutableCompletionTowers
import Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
import Foundations.FiniteAdelicCarrier.FinitePlaceProfile
import Foundations.FiniteAdelicCarrier.UniversalBridge
import Foundations.FiniteAdelicCarrier.FiniteStateNormalization
import Foundations.Substitutions.Dynamics.BargeKwapiszCore
import Foundations.Substitutions.Dynamics.BalancedPairEnumeration
import Foundations.Substitutions.Dynamics.UniversalPathLanguage
import Foundations.Substitutions.Geometry.AdelicExtension
import Foundations.Substitutions.Geometry.StableAffineRealization
import Foundations.NumberTheory.PisotNumberFieldApproximation

/-
# Universal parameter-space substitution constructor

This is the generic executable constructor beneath the worked examples.  The substitution
is not constructor input: a parameter-space law supplies the exact scalar fibre, finite
block length, and one-step output/fibre transport; the substitution word and its
prefix--suffix/occurrence data are emitted from that skew product.  Later semantic modules
prove what those generated objects mean over the integral substitution lattice.

The architecture packages classical Dumont--Thomas / Rauzy prefix--suffix machinery and
the Barge--Kwapisz geometric-recursion viewpoint into exact `ℚ`-native data structures.
Those mathematical ingredients are prior art; the constructor-specific contribution here
is the uniform executable presentation and the theorem interfaces connecting its output
to the downstream certificates.

The moment index is substitution depth, not alphabet-dimension growth.
-/

namespace Foundations.Substitutions

open Foundations.WordSubstitution
open Foundations.Spectral
open Foundations.FiniteAdelicCarrier
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
open Foundations.FiniteAdelicCarrier.UniversalBridge
open Foundations.FiniteAdelicCarrier.FiniteStateNormalization
open Foundations.FiniteAdelicCarrier.FinitePlaceProfile
open Foundations.Substitutions.Dynamics.BargeKwapiszCore
open Foundations.Substitutions.Dynamics.BalancedEnumeration
open Foundations.Substitutions.Dynamics.UniversalPathLanguage
open Foundations.Substitutions.Geometry.AdelicExtension
open Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData
open Foundations.Substitutions.Geometry.StableAffineRealization
open Foundations.NumberTheory.PisotNumberFieldApproximation
open Foundations.FiniteAdelicCarrier.Executable

/-! The raw path emission closes to a pure constructor invariant.  At a fixed
depth, the number of cylinders is the incidence-tree recurrence; the emitted
path-end stream is the cumulative sum of these level counts. -/
def constructorGraphLevelCount
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : AlphabetTable A) (σ : Substitution A) : ℕ → A → ℕ
  | 0, _ => 1
  | n + 1, a =>
      ((T.stepsFrom σ a).map
        (fun e => constructorGraphLevelCount T σ n e.letter)).sum

def constructorGraphCumulativeCount
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : AlphabetTable A) (σ : Substitution A) (depth : ℕ) (root : A) : ℕ :=
  ((List.range (depth + 1)).map
    (fun n => constructorGraphLevelCount T σ n root)).sum

@[simp] theorem constructorGraphLevelCount_zero
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : AlphabetTable A) (σ : Substitution A) (a : A) :
    constructorGraphLevelCount T σ 0 a = 1 := rfl

theorem constructorGraphLevelCount_succ
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : AlphabetTable A) (σ : Substitution A) (n : ℕ) (a : A) :
    constructorGraphLevelCount T σ (n + 1) a =
      ((T.stepsFrom σ a).map
        (fun e => constructorGraphLevelCount T σ n e.letter)).sum := rfl

theorem constructorGraphLevelCount_eq_graphPathsFrom_length
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : AlphabetTable A) (σ : Substitution A) :
    ∀ n a, constructorGraphLevelCount T σ n a =
      (graphPathsFrom T σ n a).length := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
      intro a
      rw [constructorGraphLevelCount_succ, graphPathsFrom_succ]
      simp only [List.length_flatMap, List.length_map]
      induction T.stepsFrom σ a with
      | nil => simp
      | cons e es ihs =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih e.letter]
          simpa using ihs

theorem graphPathsFrom_mem_of_valid_start_length
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : AlphabetTable A) (σ : Substitution A) (n : ℕ) (root : A)
    {path : List (PrefixSuffixStep A)}
    (hvalid : PrefixSuffixPathValid σ path)
    (hstart : PrefixSuffixPathStartsAt root path)
    (hlen : path.length = n) :
    path ∈ graphPathsFrom T σ n root := by
  induction path generalizing n root with
  | nil =>
      simp at hlen
      subst n
      simp [graphPathsFrom]
  | cons e tail ih =>
      cases tail with
      | nil =>
          have hn : n = 1 := by simp at hlen; omega
          subst n
          have heSteps : e ∈ T.stepsFrom σ root := by
            unfold AlphabetTable.stepsFrom
            apply List.mem_filter.mpr
            refine ⟨T.valid_mem_steps σ e hvalid.1, ?_⟩
            simp only [decide_eq_true_eq]
            exact hstart
          change [e] ∈ graphPathsFrom T σ 1 root
          rw [show 1 = 0 + 1 by rfl, graphPathsFrom_succ]
          simp only [List.mem_flatMap]
          refine ⟨e, heSteps, ?_⟩
          simp
      | cons e' rest =>
          have hn : n = rest.length + 2 := by simp at hlen; omega
          subst n
          have heSteps : e ∈ T.stepsFrom σ root := by
            unfold AlphabetTable.stepsFrom
            apply List.mem_filter.mpr
            refine ⟨T.valid_mem_steps σ e hvalid.1, ?_⟩
            simp only [decide_eq_true_eq]
            exact hstart
          have htailValid : PrefixSuffixPathValid σ (e' :: rest) := hvalid.2.2
          have htailStart : PrefixSuffixPathStartsAt e.letter (e' :: rest) := by
            exact hvalid.2.1.symm
          have htail := ih (n := rest.length + 1)
            (root := e.letter) htailValid htailStart rfl
          change e :: e' :: rest ∈ graphPathsFrom T σ (rest.length + 2) root
          rw [show rest.length + 2 = (rest.length + 1) + 1 by omega,
            graphPathsFrom_succ]
          simp only [List.mem_flatMap]
          refine ⟨e, heSteps, ?_⟩
          exact List.mem_map.mpr ⟨e' :: rest, htail, rfl⟩

theorem stepsFrom_letter_mem_iff
    {A : Type*} [Fintype A] [DecidableEq A]
    (T : AlphabetTable A) (σ : Substitution A) (root b : A) :
    (∃ e ∈ T.stepsFrom σ root, e.letter = b) ↔ b ∈ σ root := by
  constructor
  · rintro ⟨e, he, hletter⟩
    have hparent := T.mem_stepsFrom_parent σ root he
    have hvalid := T.mem_stepsFrom_valid σ root he
    unfold PrefixSuffixStep.Valid at hvalid
    rw [hparent, hletter] at hvalid
    rw [hvalid]
    simp
  · intro hb
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hb
    let pre := (σ root).take i
    let suf := (σ root).drop (i + 1)
    have hdecomp : σ root = pre ++ [b] ++ suf := by
      calc
        σ root = (σ root).take (i + 1) ++ (σ root).drop (i + 1) :=
          (List.take_append_drop (i + 1) (σ root)).symm
        _ = ((σ root).take i ++ [(σ root)[i]]) ++
            (σ root).drop (i + 1) := by
          rw [List.take_succ]
          simp [List.getElem?_eq_getElem hi]
        _ = pre ++ [b] ++ suf := by
          simp [pre, suf, hget, List.append_assoc]
    let e : PrefixSuffixStep A :=
      { parent := root, letter := b, pre := pre, suffix := suf }
    have hevalid : e.Valid σ := by
      simpa [e, PrefixSuffixStep.Valid] using hdecomp
    have he : e ∈ T.steps σ := T.valid_mem_steps σ e hevalid
    have heroot : e ∈ T.stepsFrom σ root := by
      unfold AlphabetTable.stepsFrom
      exact List.mem_filter.mpr ⟨he, by simp [e]⟩
    exact ⟨e, heroot, rfl⟩

abbrev ExactScalarState (R : ExactPowerBasisRing) := QCoordinateState R.rank

def exactWordEval {R : ExactPowerBasisRing} {E : Type*}
    (digit : E → ExactScalarState R) : List E → ExactScalarState R
  | [] => 0
  | a :: rest => digit a + rationalBetaMul R (exactWordEval digit rest)

theorem exactWordEval_append {R : ExactPowerBasisRing} {E : Type*}
    (digit : E → ExactScalarState R) (u v : List E) :
    exactWordEval digit (u ++ v) =
      exactWordEval digit u + rationalBetaPowMul R u.length
        (exactWordEval digit v) := by
  induction u with
  | nil => simp [exactWordEval]
  | cons a u ih =>
      simp only [List.cons_append, exactWordEval, List.length_cons]
      rw [ih, rationalBetaPowMul_succ, rationalBetaMul_add]
      simp [add_assoc]

structure ExactNormalizer (R : ExactPowerBasisRing) (E : Type*) where
  digit : E → ExactScalarState R
  step : List E → List E
  terminal : List E → Bool
  rank : List E → ℕ
  legal : List E → Prop
  step_decreases : ∀ xs, terminal xs = false → rank (step xs) < rank xs
  step_preserves : ∀ xs, terminal xs = false →
    exactWordEval digit (step xs) = exactWordEval digit xs
  terminal_legal : ∀ xs, terminal xs = true → legal xs

namespace ExactNormalizer

structure NormalizeResult {R : ExactPowerBasisRing} {E : Type*}
    (N : ExactNormalizer R E) (xs : List E) where
  word : List E
  terminal : N.terminal word = true
  legal : N.legal word
  preserves : exactWordEval N.digit word = exactWordEval N.digit xs

def normalizeResult {R : ExactPowerBasisRing} {E : Type*}
    (N : ExactNormalizer R E) (xs : List E) : NormalizeResult N xs :=
  if h : N.terminal xs = true then
    { word := xs
      terminal := h
      legal := N.terminal_legal xs h
      preserves := rfl }
  else
    let r := normalizeResult N (N.step xs)
    { word := r.word
      terminal := r.terminal
      legal := r.legal
      preserves := r.preserves.trans
        (N.step_preserves xs (Bool.eq_false_of_not_eq_true h)) }
termination_by N.rank xs
decreasing_by
  exact N.step_decreases xs (Bool.eq_false_of_not_eq_true h)

def normalize {R : ExactPowerBasisRing} {E : Type*}
    (N : ExactNormalizer R E) (xs : List E) : List E :=
  (normalizeResult N xs).word

theorem normalize_eq_of_terminal {R : ExactPowerBasisRing} {E : Type*}
    (N : ExactNormalizer R E) (xs : List E)
    (h : N.terminal xs = true) : N.normalize xs = xs := by
  unfold normalize normalizeResult
  simp [h]

theorem normalize_terminal {R : ExactPowerBasisRing} {E : Type*}
    (N : ExactNormalizer R E) (xs : List E) :
    N.terminal (N.normalize xs) = true :=
  (normalizeResult N xs).terminal

theorem normalize_legal {R : ExactPowerBasisRing} {E : Type*}
    (N : ExactNormalizer R E) (xs : List E) :
    N.legal (N.normalize xs) :=
  (normalizeResult N xs).legal

theorem normalize_preserves {R : ExactPowerBasisRing} {E : Type*}
    (N : ExactNormalizer R E) (xs : List E) :
    exactWordEval N.digit (N.normalize xs) = exactWordEval N.digit xs :=
  (normalizeResult N xs).preserves

end ExactNormalizer

/-! The universal constructor does not contain a named coefficient profile.
Its exact beta transducer is manufactured below from the nested scalar law
fields and the exact `ExactPowerBasisRing` carrier. -/

/-- One fixed parameter-space source law. Its `emit` and `advance` fields are
the derivation rule; no substitution, graph, or return carrier is supplied. -/
structure SkewProductLaw where
  Param : Type*
  basis : ∀ p : Param, ExactPowerBasisRing
  alphabetLength : Param → ℕ
  blockLength : ∀ p, Fin (alphabetLength p) → ℕ
  initial : ∀ p, Fin (alphabetLength p) → ExactScalarState (basis p)
  emit : ∀ p, Fin (alphabetLength p) → ℕ → ExactScalarState (basis p) →
    Fin (alphabetLength p)
  advance : ∀ p, Fin (alphabetLength p) → ℕ → ExactScalarState (basis p) →
    ExactScalarState (basis p)
  normalizer : ∀ p, ExactNormalizer (basis p) (Fin (alphabetLength p))

/-- The larger parameter space in which laws are points, rather than inputs.
The three dependent parameter layers are intentional: a law-family choice,
its source parameter, and the scalar skew-product state selected by that
source. -/
structure ParametricSubstitutionSchema where
  Outer : Type*
  LawParam : Outer → Type*
  SourceParam : ∀ o, LawParam o → Type*
  basis : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), ExactPowerBasisRing
  alphabetLength : ∀ (o : Outer) (l : LawParam o),
    SourceParam o l → ℕ
  blockLength : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), Fin (alphabetLength o l p) → ℕ
  initial : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), Fin (alphabetLength o l p) →
      ExactScalarState (basis o l p)
  emit : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), Fin (alphabetLength o l p) → ℕ →
      ExactScalarState (basis o l p) →
      Fin (alphabetLength o l p)
  advance : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), Fin (alphabetLength o l p) → ℕ →
      ExactScalarState (basis o l p) → ExactScalarState (basis o l p)
  /-- Scalar normalization data.  The beta transducer is manufactured from
  these fields; no packaged normalizer is accepted at the constructor
  boundary. -/
  normalizerDigit : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), Fin (alphabetLength o l p) →
      ExactScalarState (basis o l p)
  normalizerStep : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), List (Fin (alphabetLength o l p)) →
      List (Fin (alphabetLength o l p))
  normalizerTerminal : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), List (Fin (alphabetLength o l p)) → Bool
  normalizerRank : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), List (Fin (alphabetLength o l p)) → ℕ
  normalizerLegal : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l), List (Fin (alphabetLength o l p)) → Prop
  normalizer_step_decreases : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l) (xs : List (Fin (alphabetLength o l p))),
    normalizerTerminal o l p xs = false →
      normalizerRank o l p (normalizerStep o l p xs) <
        normalizerRank o l p xs
  normalizer_step_preserves : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l) (xs : List (Fin (alphabetLength o l p))),
    normalizerTerminal o l p xs = false →
      exactWordEval (normalizerDigit o l p)
        (normalizerStep o l p xs) =
      exactWordEval (normalizerDigit o l p) xs
  normalizer_terminal_legal : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l) (xs : List (Fin (alphabetLength o l p))),
    normalizerTerminal o l p xs = true → normalizerLegal o l p xs
  /-- The emitted digit and advanced state are coupled by the displayed
  beta arithmetic at every transducer step.  This is a constructor law, not a
  downstream certificate premise. -/
  step_decomposition : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l) (a : Fin (alphabetLength o l p))
    (offset : ℕ) (state : ExactScalarState (basis o l p)),
    state =
      normalizerDigit o l p (emit o l p a offset state) +
        rationalBetaMul (basis o l p) (advance o l p a offset state)
  /-- The source word and its exact residual are scalar-law outputs. The
  decomposition law below is stated in the finite rational-coordinate power
  basis, so no field inverse, real embedding, or finite-expansion claim is
  hidden in the constructor. -/
  sourceDigits : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l),
    ExactScalarState (basis o l p) →
      List (Fin (alphabetLength o l p))
  sourceResidual : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l) (q : ExactScalarState (basis o l p))
    (word : List (Fin (alphabetLength o l p))),
    ExactScalarState (basis o l p)
  source_decomposition : ∀ (o : Outer) (l : LawParam o)
    (p : SourceParam o l) (q : ExactScalarState (basis o l p))
    (word : List (Fin (alphabetLength o l p))),
    q = exactWordEval (normalizerDigit o l p) word +
      rationalBetaPowMul (basis o l p) word.length
        (sourceResidual o l p q word)

def ParametricSubstitutionSchema.normalizer
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
  ExactNormalizer (S.basis o l p) (Fin (S.alphabetLength o l p)) :=
  { digit := S.normalizerDigit o l p
    step := S.normalizerStep o l p
    terminal := S.normalizerTerminal o l p
    rank := S.normalizerRank o l p
    legal := S.normalizerLegal o l p
    step_decreases := S.normalizer_step_decreases o l p
    step_preserves := S.normalizer_step_preserves o l p
    terminal_legal := S.normalizer_terminal_legal o l p }

@[simp] theorem ParametricSubstitutionSchema.normalizer_closed
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    S.normalizer o l p =
      { digit := S.normalizerDigit o l p
        step := S.normalizerStep o l p
        terminal := S.normalizerTerminal o l p
        rank := S.normalizerRank o l p
        legal := S.normalizerLegal o l p
        step_decreases := S.normalizer_step_decreases o l p
        step_preserves := S.normalizer_step_preserves o l p
        terminal_legal := S.normalizer_terminal_legal o l p } := rfl

/-- Internal derived view of one law point. It is never constructor input. -/
def ParametricSubstitutionSchema.at (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) : SkewProductLaw where
  basis := fun p => S.basis o l p
  Param := S.SourceParam o l
  alphabetLength := S.alphabetLength o l
  blockLength := S.blockLength o l
  initial := S.initial o l
  emit := S.emit o l
  advance := S.advance o l
  normalizer := fun p => S.normalizer o l p

@[simp] theorem ParametricSubstitutionSchema.at_normalizer_closed
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    (S.at o l).normalizer p = S.normalizer o l p := rfl

@[simp] theorem ParametricSubstitutionSchema.at_basis_closed
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    (S.at o l).basis p = S.basis o l p := rfl

def universalSourceDigits (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o)
    (p : S.SourceParam o l) (q : ExactScalarState (S.basis o l p)) :
    List (Fin (S.alphabetLength o l p)) :=
  S.sourceDigits o l p q

def universalNormalizedSourceWord (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o)
    (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    List (Fin (S.alphabetLength o l p)) :=
  ExactNormalizer.normalize (S.normalizer o l p)
    (universalSourceDigits S o l p q)

theorem universalNormalizedSourceWord_terminal
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    (S.normalizer o l p).terminal
      (universalNormalizedSourceWord S o l p q) = true := by
  exact ExactNormalizer.normalize_terminal (S.normalizer o l p)
    (universalSourceDigits S o l p q)

theorem universalNormalizedSourceWord_legal
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    (S.normalizer o l p).legal
      (universalNormalizedSourceWord S o l p q) := by
  exact ExactNormalizer.normalize_legal (S.normalizer o l p)
    (universalSourceDigits S o l p q)

/-- The prefix word's own exact Q-value (`qPrefixValue`), *not* `q` itself:
the universal law relating this word to `q` is the residual decomposition
below, valid for every choice of `word`, not a claim that this particular
finite word already realizes `q` exactly. -/
structure UniversalNormalizedSourcePath (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) where
  word : List (Fin (S.alphabetLength o l p))
  word_eq : word = universalNormalizedSourceWord S o l p q
  terminal : (S.normalizer o l p).terminal word = true
  legal : (S.normalizer o l p).legal word

def universalNormalizedSourcePath.of
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    UniversalNormalizedSourcePath S o l p q where
  word := universalNormalizedSourceWord S o l p q
  word_eq := rfl
  terminal := universalNormalizedSourceWord_terminal S o l p q
  legal := universalNormalizedSourceWord_legal S o l p q

def qPrefixValue {R : ExactPowerBasisRing} {E : Type*} (N : ExactNormalizer R E)
    (word : List E) : ExactScalarState R :=
  exactWordEval N.digit word

/-! The exact prefix cocycle is the finite-place/archimedean coupling law. -/
theorem exactPrefix_cocycle {R : ExactPowerBasisRing} {E : Type*} (N : ExactNormalizer R E)
    (word : List E) (k : ℕ) (hk : k < word.length) :
    qPrefixValue N (word.take (k + 1)) =
      qPrefixValue N (word.take k) +
        rationalBetaPowMul R k
          (N.digit (word.get ⟨k, hk⟩)) := by
  have hstep : word.take (k + 1) =
      word.take k ++ [word.get ⟨k, hk⟩] := by
    rw [List.take_succ]
    simp [List.getElem?_eq_getElem hk]
  unfold qPrefixValue
  rw [hstep, exactWordEval_append]
  have hlen : (word.take k).length = k :=
    List.length_take_of_le (le_of_lt hk)
  rw [hlen]
  simp [qPrefixValue, exactWordEval]

/-- The complete finite Q prefix ladder of a normalized word, including the
zero-length prefix. This is the common exact trace consumed by later local and
archimedean realization views. -/
def qPrefixTrace {R : ExactPowerBasisRing} {E : Type*} (N : ExactNormalizer R E)
    (word : List E) : List (ExactScalarState R) :=
  (List.range (word.length + 1)).map fun k =>
    exactWordEval N.digit (word.take k)

def universalNormalizedSourcePrefixTrace
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    List (ExactScalarState (S.basis o l p)) :=
  qPrefixTrace (S.normalizer o l p)
    (universalNormalizedSourceWord S o l p q)

theorem universalNormalizedSourcePath.residual_identity
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    q = qPrefixValue (S.normalizer o l p)
        (universalNormalizedSourceWord S o l p q) +
        rationalBetaPowMul (S.basis o l p)
          (universalNormalizedSourceWord S o l p q).length
          (S.sourceResidual o l p q
            (universalNormalizedSourceWord S o l p q)) := by
  exact S.source_decomposition o l p q
    (universalNormalizedSourceWord S o l p q)

structure QApproximationTower (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) where
  path : UniversalNormalizedSourcePath S o l p q
  cut : ℕ
  cut_eq : cut = path.word.length
  prefixTrace : List (ExactScalarState (S.basis o l p))
  prefixTrace_eq : prefixTrace =
    qPrefixTrace (S.normalizer o l p) path.word
  prefixValue : ExactScalarState (S.basis o l p)
  prefixValue_eq : prefixValue =
    qPrefixValue (S.normalizer o l p) path.word
  residual : ExactScalarState (S.basis o l p)
  residual_eq : residual =
    S.sourceResidual o l p q path.word
  q_decomposition : q = prefixValue +
    rationalBetaPowMul (S.basis o l p) cut residual

def QApproximationTower.of
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    QApproximationTower S o l p q :=
  let path := universalNormalizedSourcePath.of S o l p q
  { path := path
    cut := path.word.length
    cut_eq := rfl
    prefixTrace := qPrefixTrace (S.normalizer o l p) path.word
    prefixTrace_eq := rfl
    prefixValue := qPrefixValue (S.normalizer o l p) path.word
    prefixValue_eq := rfl
    residual := S.sourceResidual o l p q path.word
    residual_eq := rfl
    q_decomposition := by
      change q = qPrefixValue (S.normalizer o l p)
          (universalNormalizedSourceWord S o l p q) +
        rationalBetaPowMul (S.basis o l p)
          (universalNormalizedSourceWord S o l p q).length
          (S.sourceResidual o l p q
            (universalNormalizedSourceWord S o l p q))
      exact universalNormalizedSourcePath.residual_identity S o l p q }

structure QFiniteCutApproximation (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) where
  path : UniversalNormalizedSourcePath S o l p q
  cut : ℕ
  cut_eq : cut = path.word.length
  prefixValue : ExactScalarState (S.basis o l p)
  prefix_eq : prefixValue =
    qPrefixValue (S.normalizer o l p) path.word
  residual : ExactScalarState (S.basis o l p)
  residual_eq : residual =
    S.sourceResidual o l p q path.word
  decomposition : q = prefixValue +
    rationalBetaPowMul (S.basis o l p) cut residual

def QFiniteCutApproximation.of
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    QFiniteCutApproximation S o l p q :=
  let path := universalNormalizedSourcePath.of S o l p q

  { path := path
    cut := path.word.length
    cut_eq := rfl
    prefixValue := qPrefixValue (S.normalizer o l p) path.word
    prefix_eq := rfl
    residual := S.sourceResidual o l p q path.word
    residual_eq := rfl
    decomposition := by
      change q = qPrefixValue (S.normalizer o l p)
          (universalNormalizedSourceWord S o l p q) +
        rationalBetaPowMul (S.basis o l p)
          (universalNormalizedSourceWord S o l p q).length
          (S.sourceResidual o l p q
            (universalNormalizedSourceWord S o l p q))
      exact universalNormalizedSourcePath.residual_identity S o l p q }

/-- The complete Q-native approximation family at one nested parameter point.
The source domain is not sampled: every rational input receives its own
derived normalized finite-cut tower. -/
def universalQApproximationFamily
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    :
    ∀ q : ExactScalarState (S.basis o l p), QApproximationTower S o l p q :=
  fun q => QApproximationTower.of S o l p q

structure QSourceCoverageCertificate
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) where
  approximation : ∀ q : ExactScalarState (S.basis o l p), QApproximationTower S o l p q

def QSourceCoverageCertificate.of
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    QSourceCoverageCertificate S o l p where
  approximation := universalQApproximationFamily S o l p

theorem QSourceCoverageCertificate.total
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (C : QSourceCoverageCertificate S o l p)
    (q : ExactScalarState (S.basis o l p)) :
    ∃ T : QApproximationTower S o l p q, C.approximation q = T := by
  exact ⟨C.approximation q, rfl⟩

def emittedBlockAux (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    ℕ → ℕ → ExactScalarState (F.basis p) →
      List (Fin (F.alphabetLength p)) × ExactScalarState (F.basis p)
  | 0, _, state => ([], state)
  | n + 1, offset, state =>
      let letter := F.emit p a offset state
      let state' := F.advance p a offset state
      let result := emittedBlockAux F p a n (offset + 1) state'
      (letter :: result.1, result.2)

def emittedBlock (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    List (Fin (F.alphabetLength p)) × ExactScalarState (F.basis p) :=
  emittedBlockAux F p a (F.blockLength p a) 0 (F.initial p a)

def scalarStateTraceAux (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    ℕ → ℕ → ExactScalarState (F.basis p) →
      List (ExactScalarState (F.basis p))
  | 0, _, state => [state]
  | n + 1, offset, state =>
      state :: scalarStateTraceAux F p a n (offset + 1)
        (F.advance p a offset state)

def scalarStateTrace (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    List (ExactScalarState (F.basis p)) :=
  scalarStateTraceAux F p a (F.blockLength p a) 0 (F.initial p a)

def exactStateCoordinates {R : ExactPowerBasisRing}
    (x : ExactScalarState R) : List ℚ :=
  (List.finRange R.rank).map x

@[simp] theorem scalarStateTraceAux_length (F : SkewProductLaw)
    (p : F.Param) (a : Fin (F.alphabetLength p)) :
    ∀ n offset (state : ExactScalarState (F.basis p)),
      (scalarStateTraceAux F p a n offset state).length = n + 1 := by
  intro n
  induction n with
  | zero => intro offset state; rfl
  | succ n ih =>
      intro offset state
      simp only [scalarStateTraceAux, List.length_cons]
      rw [ih]

theorem scalarStateTrace_length (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    (scalarStateTrace F p a).length = F.blockLength p a + 1 := by
  exact scalarStateTraceAux_length F p a _ _ _

/-- If `emit` at a given source letter depends on the offset alone (not on
the evolving scalar state), the emitted block is exactly the pointwise image
of the offset range under that offset-function — for *any* such `f`, not a
named shape. This is the uniform offset-law closure of the scalar
skew-product mechanism. -/
theorem emittedBlockAux_eq_of_state_independent (F : SkewProductLaw)
    (p : F.Param) (a : Fin (F.alphabetLength p))
    (f : ℕ → Fin (F.alphabetLength p))
    (hf : ∀ offset state, F.emit p a offset state = f offset) :
    ∀ n start (state : ExactScalarState (F.basis p)),
      (emittedBlockAux F p a n start state).1 =
        (List.range n).map (fun i => f (start + i)) := by
  intro n
  induction n with
  | zero => intro start state; rfl
  | succ n ih =>
      intro start state
      simp only [emittedBlockAux, hf]
      rw [ih (start + 1) (F.advance p a start state)]
      rw [List.range_succ_eq_map, List.map_cons]
      have hhead : f start = f (start + 0) := by rw [Nat.add_zero]
      rw [hhead]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      have : start + 1 + i = start + (i + 1) := by omega
      rw [this]
      rfl

/-! The promoted closure is a pointwise offset law, not a finite table. -/
theorem emittedBlock_eq_of_offsetLaw (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p))
    (f : ℕ → Fin (F.alphabetLength p))
    (hf : ∀ offset state, F.emit p a offset state = f offset) :
    (emittedBlock F p a).1 =
      (List.range (F.blockLength p a)).map f := by
  unfold emittedBlock
  rw [emittedBlockAux_eq_of_state_independent F p a
    f hf]
  simp

theorem emittedBlockAux_length (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    ∀ n offset (state : ExactScalarState (F.basis p)),
      (emittedBlockAux F p a n offset state).1.length = n := by
  intro n
  induction n with
  | zero => intro offset state; rfl
  | succ n ih =>
      intro offset state
      simp only [emittedBlockAux, List.length_cons]
      exact congrArg (fun z => z + 1) (ih (offset + 1)
        (F.advance p a offset state))

theorem emittedBlock_length (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    (emittedBlock F p a).1.length = F.blockLength p a := by
  exact emittedBlockAux_length F p a _ _ _

/-- The substitution generated by the scalar skew product. -/
def derivedSubstitution (F : SkewProductLaw) (p : F.Param) :
    Substitution (Fin (F.alphabetLength p)) :=
  fun a => (emittedBlock F p a).1

theorem derivedSubstitution_eq_emittedBlock (F : SkewProductLaw)
    (p : F.Param) (a : Fin (F.alphabetLength p)) :
    derivedSubstitution F p a = (emittedBlock F p a).1 := rfl

theorem derivedSubstitution_length (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    (derivedSubstitution F p a).length = F.blockLength p a := by
  exact emittedBlock_length F p a

/-! The constructor-to-ring seam is now explicit.  The displayed power-basis
relation is the low-degree part of the incidence characteristic polynomial
emitted by the same substitution; the leading monic coefficient is stored
separately by the companion convention. `basisCoupling` itself is defined
further below, once the Q-native `incidenceCharpoly` is in scope: see the
note there for why it is stated against that (proven-correct, see
`qCharpoly_getD_eq_charpoly_coeff`) rather than the integer FLV data. -/

@[simp] theorem ParametricSubstitutionSchema.at_emission_closed
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (a : Fin (S.alphabetLength o l p)) :
    derivedSubstitution (S.at o l) p a =
      (emittedBlock (S.at o l) p a).1 := rfl

@[simp] theorem ParametricSubstitutionSchema.at_block_length_closed
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (a : Fin (S.alphabetLength o l p)) :
    (S.at o l).blockLength p a = S.blockLength o l p a := rfl

@[simp] theorem ParametricSubstitutionSchema.at_emit_closed
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (a : Fin (S.alphabetLength o l p)) (offset : ℕ)
    (state : ExactScalarState (S.basis o l p)) :
    (S.at o l).emit p a offset state = S.emit o l p a offset state := rfl

@[simp] theorem ParametricSubstitutionSchema.at_advance_closed
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (a : Fin (S.alphabetLength o l p)) (offset : ℕ)
    (state : ExactScalarState (S.basis o l p)) :
    (S.at o l).advance p a offset state = S.advance o l p a offset state := rfl

abbrev QCoord (F : SkewProductLaw) (p : F.Param) :=
  Fin (F.alphabetLength p) → ℚ

def qWord {F : SkewProductLaw} {p : F.Param}
    (w : List (Fin (F.alphabetLength p))) : QCoord F p :=
  fun a => (parikh w a : ℚ)

@[simp] theorem qWord_nil {F : SkewProductLaw} {p : F.Param} :
    qWord ([] : List (Fin (F.alphabetLength p))) = 0 := by
  funext a
  simp [qWord]

theorem qWord_append {F : SkewProductLaw} {p : F.Param}
    (u v : List (Fin (F.alphabetLength p))) :
    qWord (u ++ v) = qWord u + qWord v := by
  funext a
  simp [qWord, parikh_append, Nat.cast_add, Pi.add_apply]

def qBasis {F : SkewProductLaw} {p : F.Param}
    (a : Fin (F.alphabetLength p)) : QCoord F p :=
  fun b => if b = a then 1 else 0

theorem qWord_singleton {F : SkewProductLaw} {p : F.Param}
    (a : Fin (F.alphabetLength p)) :
    qWord [a] = qBasis a := by
  funext b
  by_cases h : b = a
  · subst b
    simp [qWord, qBasis, parikh]
  · have h' : a ≠ b := fun hab => h hab.symm
    simp [qWord, qBasis, parikh, h, h']

/-! Q-native prefix addresses; finite-place reduction is a downstream
semantic operation, not an executable residue representation. -/
def qPrefixAddresses {F : SkewProductLaw} {p : F.Param}
    (w : List (Fin (F.alphabetLength p))) : List (QCoord F p) :=
  (List.range (w.length + 1)).map fun k => qWord (w.take k)

def qPrefixResidues {F : SkewProductLaw} {p : F.Param}
    (precision : ℕ) (w : List (Fin (F.alphabetLength p))) :
    List (Fin (F.alphabetLength p) → Fin (precision + 1)) :=
  (List.range (w.length + 1)).map fun k a =>
    ⟨parikh (w.take k) a % (precision + 1),
      Nat.mod_lt _ (Nat.succ_pos precision)⟩

def qResidueProjection {m n : ℕ} (h : m + 1 ∣ n + 1) :
    Fin (n + 1) → Fin (m + 1) :=
  fun x => ⟨x.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

theorem qPrefixResidues_coherent {F : SkewProductLaw} {p : F.Param}
    (w : List (Fin (F.alphabetLength p))) {m n : ℕ}
    (h : m + 1 ∣ n + 1) :
    (qPrefixResidues n w).map
        (fun v => fun a => qResidueProjection h (v a)) =
      qPrefixResidues m w := by
  unfold qPrefixResidues qResidueProjection
  simp only [List.map_map]
  apply List.map_congr_left
  intro k hk
  funext a
  apply Fin.ext
  exact Nat.mod_mod_of_dvd _ h

structure QFinitePlacePrefixTower {F : SkewProductLaw} {p : F.Param}
    (w : List (Fin (F.alphabetLength p))) where
  addresses : List (QCoord F p)
  addresses_eq : addresses = qPrefixAddresses w
  residues : ∀ precision : ℕ,
    List (Fin (F.alphabetLength p) → Fin (precision + 1))
  residues_eq : ∀ precision, residues precision = qPrefixResidues precision w
  coherent : ∀ (m n : ℕ) (h : m + 1 ∣ n + 1),
    (residues n).map (fun v => fun a => qResidueProjection h (v a)) =
      residues m

def qFinitePlacePrefixTower {F : SkewProductLaw} {p : F.Param}
    (w : List (Fin (F.alphabetLength p))) :
    QFinitePlacePrefixTower w where
  addresses := qPrefixAddresses w
  addresses_eq := rfl
  residues := fun precision => qPrefixResidues precision w
  residues_eq := fun _ => rfl
  coherent := by
    intro m n h
    exact qPrefixResidues_coherent w h

def universalFinitePlacePrefixTower
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    QFinitePlacePrefixTower (F := S.at o l) (p := p)
      (universalNormalizedSourceWord S o l p q) :=
  @qFinitePlacePrefixTower (S.at o l) p
    (universalNormalizedSourceWord S o l p q)

def universalFinitePlacePrefixView
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p))
    (modulus : ℕ) :
    List (Fin (S.alphabetLength o l p) → Fin (modulus + 1)) :=
  @qPrefixResidues (S.at o l) p modulus
    (universalNormalizedSourceWord S o l p q)

def universalArchimedeanPrefixView
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    List (ExactScalarState (S.basis o l p)) :=
  universalNormalizedSourcePrefixTrace S o l p q

structure QMixedApproximationView
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p))
    (modulus : ℕ) where
  archimedean : List (ExactScalarState (S.basis o l p))
  finite : List (Fin (S.alphabetLength o l p) → Fin (modulus + 1))
  archimedean_eq : archimedean = universalArchimedeanPrefixView S o l p q
  finite_eq : finite = universalFinitePlacePrefixView S o l p q modulus

def QMixedApproximationView.of
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p))
    (modulus : ℕ) : QMixedApproximationView S o l p q modulus :=
  { archimedean := universalArchimedeanPrefixView S o l p q
    finite := universalFinitePlacePrefixView S o l p q modulus
    archimedean_eq := rfl
    finite_eq := rfl }

def universalQMixedApproximationTower
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    ∀ modulus : ℕ, QMixedApproximationView S o l p q modulus :=
  fun modulus => QMixedApproximationView.of S o l p q modulus

theorem universalQMixedApproximationTower_finite_coherent
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p))
    (m n : ℕ) (h : m + 1 ∣ n + 1) :
    ((universalQMixedApproximationTower S o l p q n).finite).map
        (fun v => fun a => qResidueProjection h (v a)) =
      (universalQMixedApproximationTower S o l p q m).finite := by
  change (@qPrefixResidues (S.at o l) p n
      (universalNormalizedSourceWord S o l p q)).map
        (fun v => fun a => qResidueProjection h (v a)) =
    @qPrefixResidues (S.at o l) p m
      (universalNormalizedSourceWord S o l p q)
  exact qPrefixResidues_coherent _ h

structure QAdelicApproximationOutput
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) where
  qTower : QApproximationTower S o l p q
  placeTower : QFinitePlacePrefixTower (F := S.at o l) (p := p)
    (universalNormalizedSourceWord S o l p q)
  mixedTower : ∀ modulus : ℕ,
    QMixedApproximationView S o l p q modulus

def QAdelicApproximationOutput.of
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    QAdelicApproximationOutput S o l p q where
  qTower := QApproximationTower.of S o l p q
  placeTower := universalFinitePlacePrefixTower S o l p q
  mixedTower := universalQMixedApproximationTower S o l p q

/-- The Q-native incidence action emitted by the skew-product substitution. -/
def qIncidence (F : SkewProductLaw) (p : F.Param)
    (a b : Fin (F.alphabetLength p)) : ℚ :=
  ((derivedSubstitution F p b).count a : ℚ)

def qAct (F : SkewProductLaw) (p : F.Param)
    (v : QCoord F p) : QCoord F p :=
  fun a => ∑ b : Fin (F.alphabetLength p),
    qIncidence F p a b * v b

/-! ### Exact spectral observables

The spectrum is first exposed in the representation in which the constructor
actually computes it: the integer incidence operator and its characteristic
coefficient array.  This is not a numerical eigenvalue oracle and it is not a
new hypothesis.  It is the closed algebraic trace already determined by the
emitted substitution.  The later archimedean/Pisot interpretation consumes
this exact object.
-/

def incidenceMatrixQ (F : SkewProductLaw) (p : F.Param) :
    Matrix (Fin (F.alphabetLength p)) (Fin (F.alphabetLength p)) ℚ :=
  Matrix.of fun a b => qIncidence F p a b

def incidenceCharpoly (F : SkewProductLaw) (p : F.Param) : Array ℚ :=
  qCharpoly (F.alphabetLength p) (incidenceMatrixQ F p)

theorem incidenceCharpoly_getD_eq_charpoly_coeff (F : SkewProductLaw) (p : F.Param)
    (hn : 0 < F.alphabetLength p) (i : ℕ) (hi : i ≤ F.alphabetLength p) :
    (incidenceCharpoly F p).getD i 0 =
      (Matrix.charpoly (incidenceMatrixQ F p)).coeff i :=
  qCharpoly_getD_eq_charpoly_coeff (F.alphabetLength p) (incidenceMatrixQ F p) hn i hi

/-- The coupling law, stated Q-natively against `incidenceCharpoly` — which
`qCharpoly_getD_eq_charpoly_coeff`/`incidenceCharpoly_getD_eq_charpoly_coeff`
above now PROVE equals `Matrix.charpoly (incidenceMatrixQ (S.at o l) p)`
exactly, rather than the unverified integer Faddeev–LeVerrier data. The
displayed ring's relation is compared to `incidenceCharpoly`'s low-degree
part via a cast (the relation is an integer list; the emitted characteristic
polynomial is exact-ℚ), with the top, monic coefficient handled separately. -/
def ParametricSubstitutionSchema.basisCoupling
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) : Prop :=
  (S.basis o l p).rank = S.alphabetLength o l p ∧
    ∀ i : ℕ, i < S.alphabetLength o l p →
      (((S.basis o l p).relation.getD i 0 : ℤ) : ℚ) =
        (incidenceCharpoly (S.at o l) p).getD i 0

theorem ParametricSubstitutionSchema.basisCoupling_rank
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (h : S.basisCoupling o l p) :
    (S.basis o l p).rank = S.alphabetLength o l p := h.1

theorem ParametricSubstitutionSchema.basisCoupling_relation
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (h : S.basisCoupling o l p) :
    ∀ i : ℕ, i < S.alphabetLength o l p →
      (((S.basis o l p).relation.getD i 0 : ℤ) : ℚ) =
        (incidenceCharpoly (S.at o l) p).getD i 0 := h.2

/-- Given `basisCoupling`, the displayed relation's coefficients are exactly
the (proven-correct) `Matrix.charpoly` coefficients of the schema's own
incidence matrix — not merely equal to an unverified executable algorithm. -/
theorem ParametricSubstitutionSchema.basisCoupling_charpoly
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (h : S.basisCoupling o l p) (hn : 0 < S.alphabetLength o l p)
    (i : ℕ) (hi : i < S.alphabetLength o l p) :
    (((S.basis o l p).relation.getD i 0 : ℤ) : ℚ) =
      (Matrix.charpoly (incidenceMatrixQ (S.at o l) p)).coeff i := by
  rw [h.2 i hi]
  exact incidenceCharpoly_getD_eq_charpoly_coeff (S.at o l) p hn i hi.le

def qAct_matrix (F : SkewProductLaw) (p : F.Param)
    (v : QCoord F p) : QCoord F p :=
  fun a => ∑ b : Fin (F.alphabetLength p),
    incidenceMatrixQ F p a b * v b

theorem qAct_eq_qAct_matrix (F : SkewProductLaw) (p : F.Param)
    (v : QCoord F p) : qAct F p v = qAct_matrix F p v := by
  funext a
  simp [qAct, qAct_matrix, incidenceMatrixQ, qIncidence]

def incidencePower (F : SkewProductLaw) (p : F.Param) : ℕ →
    Matrix (Fin (F.alphabetLength p)) (Fin (F.alphabetLength p)) ℚ
  | 0 => Matrix.of fun i j => if i = j then 1 else 0
  | n + 1 => qMatrixMul (F.alphabetLength p)
      (incidenceMatrixQ F p) (incidencePower F p n)

def incidenceTraceMoment (F : SkewProductLaw) (p : F.Param) (n : ℕ) : ℚ :=
  qMatrixTrace (F.alphabetLength p) (incidencePower F p n)

def incidenceTraceTable (F : SkewProductLaw) (p : F.Param) (N : ℕ) :
    List (ℕ × ℚ) :=
  (List.range N).map fun n => (n, incidenceTraceMoment F p n)

structure ExactSpectralObservation (F : SkewProductLaw) (p : F.Param) where
  incidence : Matrix (Fin (F.alphabetLength p))
    (Fin (F.alphabetLength p)) ℚ
  charpoly : Array ℚ
  traceMoments : ℕ → List (ℕ × ℚ)
  incidence_eq : incidence = incidenceMatrixQ F p
  charpoly_eq : charpoly = incidenceCharpoly F p
  traceMoments_eq : ∀ N, traceMoments N = incidenceTraceTable F p N

def exactSpectralObservation (F : SkewProductLaw) (p : F.Param) :
    ExactSpectralObservation F p where
  incidence := incidenceMatrixQ F p
  charpoly := incidenceCharpoly F p
  traceMoments := incidenceTraceTable F p
  incidence_eq := rfl
  charpoly_eq := rfl
  traceMoments_eq := fun _ => rfl

@[simp] theorem qAct_zero (F : SkewProductLaw) (p : F.Param) :
    qAct F p 0 = 0 := by
  funext a
  simp [qAct]

theorem qAct_add (F : SkewProductLaw) (p : F.Param)
    (x y : QCoord F p) :
    qAct F p (x + y) = qAct F p x + qAct F p y := by
  funext a
  simp only [qAct, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem qAct_smul (F : SkewProductLaw) (p : F.Param)
    (c : ℚ) (x : QCoord F p) :
    qAct F p (c • x) = c • qAct F p x := by
  funext a
  change (∑ b : Fin (F.alphabetLength p),
      qIncidence F p a b * (c * x b)) =
    c * ∑ b : Fin (F.alphabetLength p), qIncidence F p a b * x b
  calc
    _ = ∑ b : Fin (F.alphabetLength p),
        c * (qIncidence F p a b * x b) := by
          apply Finset.sum_congr rfl
          intro b hb
          ring
    _ = _ := by rw [Finset.mul_sum]

theorem qAct_neg (F : SkewProductLaw) (p : F.Param)
    (x : QCoord F p) : qAct F p (-x) = -(qAct F p x) := by
  funext a
  simp [qAct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem qAct_sub (F : SkewProductLaw) (p : F.Param)
    (x y : QCoord F p) :
    qAct F p (x - y) = qAct F p x - qAct F p y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, qAct_add, qAct_neg]

theorem qWord_substitute (F : SkewProductLaw) (p : F.Param)
    (w : List (Fin (F.alphabetLength p))) :
    qWord (substituteWord (derivedSubstitution F p) w) =
      qAct F p (qWord w) := by
  funext a
  have h := parikh_substituteWord_fintypeSum
    (derivedSubstitution F p) w a
  simp only [qWord, qAct, qIncidence]
  rw [h]
  norm_cast

def qIterate (F : SkewProductLaw) (p : F.Param) :
    ℕ → QCoord F p → QCoord F p
  | 0, v => v
  | n + 1, v => qAct F p (qIterate F p n v)

theorem qIterate_add (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (x y : QCoord F p) :
    qIterate F p n (x + y) =
      qIterate F p n x + qIterate F p n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change qAct F p (qIterate F p n (x + y)) =
        qAct F p (qIterate F p n x) +
          qAct F p (qIterate F p n y)
      rw [ih, qAct_add]

theorem qIterate_sub (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (x y : QCoord F p) :
    qIterate F p n (x - y) =
      qIterate F p n x - qIterate F p n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change qAct F p (qIterate F p n (x - y)) =
        qAct F p (qIterate F p n x) -
          qAct F p (qIterate F p n y)
      rw [ih, qAct_sub]

/-- The depth-n block generated by the derived substitution. -/
def blockWord (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (a : Fin (F.alphabetLength p)) : List (Fin (F.alphabetLength p)) :=
  substituteIterate (derivedSubstitution F p) n a

@[simp] theorem blockWord_zero (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) : blockWord F p 0 a = [a] := by
  rfl

theorem blockWord_succ (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (a : Fin (F.alphabetLength p)) :
    blockWord F p (n + 1) a =
      substituteWord (derivedSubstitution F p) (blockWord F p n a) := by
  rfl

theorem blockWord_one_length (F : SkewProductLaw) (p : F.Param)
    (a : Fin (F.alphabetLength p)) :
    (blockWord F p 1 a).length = F.blockLength p a := by
  simpa [blockWord] using derivedSubstitution_length F p a

/-- Normalized source block produced by the parameter-selected Q transducer. -/
def normalizedBlockWord (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (a : Fin (F.alphabetLength p)) : List (Fin (F.alphabetLength p)) :=
  ExactNormalizer.normalize (F.normalizer p) (blockWord F p n a)

theorem normalizedBlockWord_eq_of_terminal (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) (a : Fin (F.alphabetLength p))
    (h : (F.normalizer p).terminal (blockWord F p n a) = true) :
    normalizedBlockWord F p n a = blockWord F p n a := by
  unfold normalizedBlockWord
  exact ExactNormalizer.normalize_eq_of_terminal (F.normalizer p)
    (blockWord F p n a) h

theorem normalizedBlockWord_length_eq_of_terminal (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) (a : Fin (F.alphabetLength p))
    (h : (F.normalizer p).terminal (blockWord F p n a) = true) :
    (normalizedBlockWord F p n a).length = (blockWord F p n a).length := by
  exact congrArg List.length (normalizedBlockWord_eq_of_terminal F p n a h)

theorem normalizedBlockWord_preserves_qValue (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) (a : Fin (F.alphabetLength p)) :
    exactWordEval (F.normalizer p).digit
        (normalizedBlockWord F p n a) =
      exactWordEval (F.normalizer p).digit
        (blockWord F p n a) := by
  exact ExactNormalizer.normalize_preserves (F.normalizer p)
    (blockWord F p n a)

theorem normalizedBlockWord_terminal (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) (a : Fin (F.alphabetLength p)) :
    (F.normalizer p).terminal (normalizedBlockWord F p n a) = true := by
  exact ExactNormalizer.normalize_terminal (F.normalizer p)
    (blockWord F p n a)

theorem normalizedBlockWord_legal (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) (a : Fin (F.alphabetLength p)) :
    (F.normalizer p).legal (normalizedBlockWord F p n a) := by
  exact ExactNormalizer.normalize_legal (F.normalizer p)
    (blockWord F p n a)

theorem qWord_blockWord (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (a : Fin (F.alphabetLength p)) :
    qWord (blockWord F p n a) = qIterate F p n (qBasis a) := by
  induction n with
  | zero =>
      simpa [blockWord, qIterate] using
        qWord_singleton (F := F) (p := p) a
  | succ n ih =>
      rw [blockWord_succ, qWord_substitute, ih]
      rfl

/-- One actual occurrence in the parameter-selected depth-n block. -/
structure MomentEdge (F : SkewProductLaw) (p : F.Param) (n : ℕ) where
  source : Fin (F.alphabetLength p)
  position : Fin (blockWord F p n source).length

def MomentEdge.target {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : MomentEdge F p n) : Fin (F.alphabetLength p) :=
  (blockWord F p n e.source).get e.position

def MomentEdge.prefix {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : MomentEdge F p n) : List (Fin (F.alphabetLength p)) :=
  (blockWord F p n e.source).take e.position

def MomentEdge.suffix {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : MomentEdge F p n) : List (Fin (F.alphabetLength p)) :=
  (blockWord F p n e.source).drop (e.position + 1)

def MomentEdge.qDigit {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : MomentEdge F p n) : QCoord F p := qWord e.prefix

theorem qAct_momentEdge_return_relation
    (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (e f : MomentEdge F p n) :
    qAct F p (e.qDigit - f.qDigit) =
      qWord (substituteWord (derivedSubstitution F p) e.prefix) -
        qWord (substituteWord (derivedSubstitution F p) f.prefix) := by
  change qAct F p (qWord e.prefix - qWord f.prefix) = _
  rw [qAct_sub]
  rw [← qWord_substitute F p e.prefix, ← qWord_substitute F p f.prefix]

/-! ### The finite return-difference set is forward-closed under `qAct`,
for *every* schema and *every* parameter

The executable predicate `pairedMomentReturnTransitionCheck` samples this statement at
finite depth, but the theorem is uniform in the schema and parameter.  A paired occurrence
`(e, f)` at depth `n` with a
common source and target substitutes to a paired occurrence at depth `n + 1`
with the *same* common target (the first letter of the shared substituted
block), by nothing more than `qAct_momentEdge_return_relation` and splitting
`substituteWord` at the shared prefix/suffix boundary. The only hypothesis
needed is that every letter's image is nonempty -- the same hypothesis
`UniversalConstructorExpansion.block_expanding` already supplies. -/

/-- The depth-`(n+1)` position where a depth-`n` occurrence's substituted
prefix ends: the length of the substituted prefix itself. -/
def succEdgePosition (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length) : ℕ :=
  (substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k)).length

theorem substituteWord_append {α : Type*} (σ : Substitution α) (u v : List α) :
    substituteWord σ (u ++ v) = substituteWord σ u ++ substituteWord σ v :=
  List.flatMap_append

theorem substituteWord_cons {α : Type*} (σ : Substitution α) (x : α) (xs : List α) :
    substituteWord σ (x :: xs) = σ x ++ substituteWord σ xs :=
  List.flatMap_cons

theorem blockWord_succ_split (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length) :
    blockWord F p (n + 1) a =
      substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k) ++
        substituteWord (derivedSubstitution F p) ((blockWord F p n a).drop k) := by
  rw [blockWord_succ]
  conv_lhs => rw [← List.take_append_drop k.val (blockWord F p n a)]
  exact substituteWord_append _ _ _

theorem succEdgePosition_lt (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (hnonempty : ∀ b, 0 < (derivedSubstitution F p b).length)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length) :
    succEdgePosition F p n k < (blockWord F p (n + 1) a).length := by
  unfold succEdgePosition
  rw [blockWord_succ_split F p n k, List.length_append]
  have hdrop : (blockWord F p n a).drop k.val =
      (blockWord F p n a)[k.val]'k.isLt :: (blockWord F p n a).drop (k.val + 1) :=
    List.drop_eq_getElem_cons k.isLt
  rw [hdrop]
  unfold substituteWord
  rw [List.flatMap_cons, List.length_append]
  have := hnonempty ((blockWord F p n a)[k.val]'k.isLt)
  omega

theorem blockWord_take_succEdgePosition (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length) :
    (blockWord F p (n + 1) a).take (succEdgePosition F p n k) =
      substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k) := by
  unfold succEdgePosition
  rw [blockWord_succ_split F p n k, List.take_left]

theorem blockWord_getElem_succEdgePosition (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (hnonempty : ∀ b, 0 < (derivedSubstitution F p b).length)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length) :
    (blockWord F p (n + 1) a)[succEdgePosition F p n k]'
        (succEdgePosition_lt F p n hnonempty k) =
      (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt))[0]'
        (hnonempty _) := by
  have hdropk : (blockWord F p n a).drop k.val =
      (blockWord F p n a)[k.val]'k.isLt :: (blockWord F p n a).drop (k.val + 1) :=
    List.drop_eq_getElem_cons k.isLt
  have hsplit : blockWord F p (n + 1) a =
      substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k) ++
        (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt) ++
          substituteWord (derivedSubstitution F p) ((blockWord F p n a).drop (k.val + 1))) := by
    rw [blockWord_succ_split F p n k, hdropk, substituteWord_cons]
  set pre := substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k) with hpre
  set mid := derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt) with hmid
  set rest := substituteWord (derivedSubstitution F p) ((blockWord F p n a).drop (k.val + 1))
    with hrest
  have hmidpos : 0 < mid.length := hnonempty _
  have hw : pre.length < (blockWord F p (n + 1) a).length := succEdgePosition_lt F p n hnonempty k
  show (blockWord F p (n + 1) a)[pre.length]'hw = mid[0]'hmidpos
  rw [List.getElem_of_eq hsplit hw, List.getElem_append_right (le_refl pre.length)]
  simp only [Nat.sub_self]
  rw [List.getElem_append_left hmidpos]

/-- The successor occurrence of a depth-`n` occurrence: same source, position
right after its substituted prefix. -/
def MomentEdge.succ {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (hnonempty : ∀ b, 0 < (derivedSubstitution F p b).length)
    (e : MomentEdge F p n) : MomentEdge F p (n + 1) where
  source := e.source
  position := ⟨succEdgePosition F p n e.position,
    succEdgePosition_lt F p n hnonempty e.position⟩

theorem MomentEdge.succ_prefix {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (hnonempty : ∀ b, 0 < (derivedSubstitution F p b).length)
    (e : MomentEdge F p n) :
    (e.succ hnonempty).prefix = substituteWord (derivedSubstitution F p) e.prefix := by
  show (blockWord F p (n + 1) e.source).take (succEdgePosition F p n e.position) = _
  exact blockWord_take_succEdgePosition F p n e.position

theorem MomentEdge.succ_target {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (hnonempty : ∀ b, 0 < (derivedSubstitution F p b).length)
    (e : MomentEdge F p n) :
    (e.succ hnonempty).target =
      (derivedSubstitution F p e.target)[0]'(hnonempty e.target) := by
  show (blockWord F p (n + 1) e.source)[succEdgePosition F p n e.position]'
      (succEdgePosition_lt F p n hnonempty e.position) = _
  exact blockWord_getElem_succEdgePosition F p n hnonempty e.position

/-! ### `succAt`: landing at an arbitrary position within the substituted
target block, not just position `0`

`.succ` only ever lands at position `0` of `σ(target)` -- a single, narrow
sub-case. The genuine Dumont-Thomas child selector needs to land at *any*
position `j < (σ target).length`; this quartet is exactly `succEdgePosition`/
`succEdgePosition_lt`/`blockWord_take_succEdgePosition`/
`blockWord_getElem_succEdgePosition`, generalized from a fixed offset `0` to
a free offset `j`. -/

/-- The depth-`(n+1)` position landing `j` steps into the substituted target
block, generalizing `succEdgePosition` (which is the `j = 0` case). -/
def succAtPosition (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length)
    (j : Fin (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).length) : ℕ :=
  succEdgePosition F p n k + j.val

theorem succAtPosition_lt (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length)
    (j : Fin (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).length) :
    succAtPosition F p n k j < (blockWord F p (n + 1) a).length := by
  unfold succAtPosition succEdgePosition
  rw [blockWord_succ_split F p n k, List.length_append]
  have hdrop : (blockWord F p n a).drop k.val =
      (blockWord F p n a)[k.val]'k.isLt :: (blockWord F p n a).drop (k.val + 1) :=
    List.drop_eq_getElem_cons k.isLt
  rw [hdrop]
  unfold substituteWord
  rw [List.flatMap_cons, List.length_append]
  have := j.isLt
  omega

theorem blockWord_getElem_succAtPosition (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length)
    (j : Fin (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).length) :
    (blockWord F p (n + 1) a)[succAtPosition F p n k j]'
        (succAtPosition_lt F p n k j) =
      (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt))[j.val]'j.isLt := by
  have hdrop : (blockWord F p n a).drop k.val =
      (blockWord F p n a)[k.val]'k.isLt :: (blockWord F p n a).drop (k.val + 1) :=
    List.drop_eq_getElem_cons k.isLt
  have hsplit : blockWord F p (n + 1) a =
      substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k) ++
        (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt) ++
          substituteWord (derivedSubstitution F p) ((blockWord F p n a).drop (k.val + 1))) := by
    rw [blockWord_succ_split F p n k, hdrop, substituteWord_cons]
  have hle : (substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k)).length ≤
      succAtPosition F p n k j := by
    unfold succAtPosition succEdgePosition; omega
  have hsub : succAtPosition F p n k j -
      (substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k)).length =
      j.val := by
    unfold succAtPosition succEdgePosition; omega
  rw [List.getElem_of_eq hsplit (succAtPosition_lt F p n k j),
    List.getElem_append_right hle]
  simp only [hsub]
  rw [List.getElem_append_left j.isLt]

theorem blockWord_take_succAtPosition_aux (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length) :
    ∀ m : ℕ,
      (hm : m ≤ (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).length) →
      (blockWord F p (n + 1) a).take (succEdgePosition F p n k + m) =
        substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k) ++
          (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).take m
  | 0, _ => by
      simp only [Nat.add_zero, List.take_zero, List.append_nil]
      exact blockWord_take_succEdgePosition F p n k
  | m + 1, hm => by
      have hmlt : m < (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).length := by
        omega
      have hstep := blockWord_take_succAtPosition_aux F p n k m (by omega)
      have hget := blockWord_getElem_succAtPosition F p n k
        (⟨m, hmlt⟩ :
          Fin (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).length)
      have hpos_eq : succAtPosition F p n k
          (⟨m, hmlt⟩ :
            Fin (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).length) =
          succEdgePosition F p n k + m := rfl
      simp only [hpos_eq] at hget
      have hlt : succEdgePosition F p n k + m < (blockWord F p (n + 1) a).length := by
        have hh := succAtPosition_lt F p n k
          (⟨m, hmlt⟩ :
            Fin (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).length)
        simpa only [hpos_eq] using hh
      rw [show succEdgePosition F p n k + (m + 1) = (succEdgePosition F p n k + m) + 1 by omega,
        List.take_succ_eq_append_getElem hlt, hstep, hget,
        List.take_succ_eq_append_getElem hmlt, List.append_assoc]

theorem blockWord_take_succAtPosition (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    {a : Fin (F.alphabetLength p)} (k : Fin (blockWord F p n a).length)
    (j : Fin (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).length) :
    (blockWord F p (n + 1) a).take (succAtPosition F p n k j) =
      substituteWord (derivedSubstitution F p) ((blockWord F p n a).take k) ++
        (derivedSubstitution F p ((blockWord F p n a)[k.val]'k.isLt)).take j :=
  blockWord_take_succAtPosition_aux F p n k j.val (le_of_lt j.isLt)

/-- The child occurrence landing `j` positions into the substituted target
block: generalizes `.succ` (which is `succAt` at `j = 0`). -/
def MomentEdge.succAt {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : MomentEdge F p n)
    (j : Fin (derivedSubstitution F p e.target).length) : MomentEdge F p (n + 1) where
  source := e.source
  position := ⟨succAtPosition F p n e.position j, succAtPosition_lt F p n e.position j⟩

theorem MomentEdge.succAt_prefix {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : MomentEdge F p n) (j : Fin (derivedSubstitution F p e.target).length) :
    (e.succAt j).prefix =
      substituteWord (derivedSubstitution F p) e.prefix ++
        (derivedSubstitution F p e.target).take j := by
  show (blockWord F p (n + 1) e.source).take (succAtPosition F p n e.position j) = _
  exact blockWord_take_succAtPosition F p n e.position j

theorem MomentEdge.succAt_target {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : MomentEdge F p n) (j : Fin (derivedSubstitution F p e.target).length) :
    (e.succAt j).target = (derivedSubstitution F p e.target)[j.val]'j.isLt := by
  show (blockWord F p (n + 1) e.source)[succAtPosition F p n e.position j]'
      (succAtPosition_lt F p n e.position j) = _
  exact blockWord_getElem_succAtPosition F p n e.position j

structure NormalizedMomentEdge (F : SkewProductLaw) (p : F.Param) (n : ℕ) where
  source : Fin (F.alphabetLength p)
  position : Fin (normalizedBlockWord F p n source).length

def NormalizedMomentEdge.target {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : NormalizedMomentEdge F p n) : Fin (F.alphabetLength p) :=
  (normalizedBlockWord F p n e.source).get e.position

def NormalizedMomentEdge.prefix {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : NormalizedMomentEdge F p n) : List (Fin (F.alphabetLength p)) :=
  (normalizedBlockWord F p n e.source).take e.position

def NormalizedMomentEdge.qDigit {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : NormalizedMomentEdge F p n) : QCoord F p := qWord e.prefix

def normalizedMomentEdges (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    List (NormalizedMomentEdge F p n) :=
  (List.finRange (F.alphabetLength p)).flatMap fun a =>
    (List.finRange (normalizedBlockWord F p n a).length).map fun k =>
      ⟨a, k⟩

theorem normalizedMomentEdges_source_complete (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) (a : Fin (F.alphabetLength p))
    (k : Fin (normalizedBlockWord F p n a).length) :
    NormalizedMomentEdge.mk a k ∈ normalizedMomentEdges F p n := by
  unfold normalizedMomentEdges
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_finRange a, ?_⟩
  apply List.mem_map.mpr
  exact ⟨k, List.mem_finRange k, rfl⟩

def normalizedPairedMomentEdges (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    List (NormalizedMomentEdge F p n × NormalizedMomentEdge F p n) :=
  (normalizedMomentEdges F p n).flatMap fun e =>
    (normalizedMomentEdges F p n).filterMap fun f =>
      if e.source = f.source ∧ e.target = f.target then
        some (e, f)
      else none

def normalizedMomentReturnDifferences (F : SkewProductLaw) (p : F.Param)
    (n : ℕ) : List (QCoord F p) :=
  (normalizedPairedMomentEdges F p n).map
    fun ef => ef.1.qDigit - ef.2.qDigit

structure NormalizedMomentRepresentation (F : SkewProductLaw) (p : F.Param)
    (n : ℕ) where
  edges : List (NormalizedMomentEdge F p n)
  qPoints : List (QCoord F p)
  pairedEdges : List (NormalizedMomentEdge F p n × NormalizedMomentEdge F p n)
  returnDifferences : List (QCoord F p)
  edges_eq : edges = normalizedMomentEdges F p n
  qPoints_eq : qPoints = edges.map NormalizedMomentEdge.qDigit
  pairedEdges_eq : pairedEdges = normalizedPairedMomentEdges F p n
  returns_eq : returnDifferences = normalizedMomentReturnDifferences F p n

def normalizedMomentRepresentation (F : SkewProductLaw) (p : F.Param)
    (n : ℕ) : NormalizedMomentRepresentation F p n :=
  let es := normalizedMomentEdges F p n
  { edges := es
    qPoints := es.map NormalizedMomentEdge.qDigit
    pairedEdges := normalizedPairedMomentEdges F p n
    returnDifferences := normalizedMomentReturnDifferences F p n
    edges_eq := rfl
    qPoints_eq := rfl
    pairedEdges_eq := rfl
    returns_eq := rfl }

inductive MomentLegal (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    Fin (F.alphabetLength p) → List (MomentEdge F p n) →
      Fin (F.alphabetLength p) → Prop
  | nil (a : Fin (F.alphabetLength p)) : MomentLegal F p n a [] a
  | cons (e : MomentEdge F p n) {es : List (MomentEdge F p n)}
      {b : Fin (F.alphabetLength p)}
      (h : MomentLegal F p n (e.target) es b) :
      MomentLegal F p n e.source (e :: es) b

def momentValue (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    List (MomentEdge F p n) → QCoord F p
  | [] => 0
  | e :: es => e.qDigit + qAct F p (momentValue F p n es)

@[simp] theorem momentValue_nil (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    momentValue F p n [] = 0 := rfl

@[simp] theorem momentValue_cons (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (e : MomentEdge F p n) (es : List (MomentEdge F p n)) :
    momentValue F p n (e :: es) =
      e.qDigit + qAct F p (momentValue F p n es) := rfl

theorem momentValue_append (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (u v : List (MomentEdge F p n)) :
    momentValue F p n (u ++ v) =
      momentValue F p n u + qIterate F p u.length
        (momentValue F p n v) := by
  induction u with
  | nil => simp [momentValue, qIterate]
  | cons e u ih =>
      simp only [List.cons_append, momentValue_cons, List.length_cons]
      rw [ih, qIterate, qAct_add]
      abel

def momentDifference (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (u v : List (MomentEdge F p n)) : QCoord F p :=
  momentValue F p n u - momentValue F p n v

theorem momentDifference_append (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (u v s t : List (MomentEdge F p n)) (hlen : u.length = v.length) :
    momentDifference F p n (u ++ s) (v ++ t) =
      momentDifference F p n u v +
        qIterate F p u.length (momentDifference F p n s t) := by
  unfold momentDifference
  rw [momentValue_append, momentValue_append, ← hlen, qIterate_sub]
  abel

/-- The complete finite occurrence representation at one parameter and moment.
This is the first finite representation space: all source letters and all
actual positions in their generated blocks. -/
def momentEdges (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    List (MomentEdge F p n) :=
  (List.finRange (F.alphabetLength p)).flatMap fun a =>
    (List.finRange (blockWord F p n a).length).map fun k => ⟨a, k⟩

/-! Exact occurrence-phase automaton.  States are paired actual occurrences;
the transition is literal substitution expansion of both parent occurrences. -/
def occurrencePhaseStep {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (e : MomentEdge F p n) (f : MomentEdge F p (n + 1)) : Prop :=
  e.source = f.source ∧
    ∃ pre suf,
      derivedSubstitution F p e.target = pre ++ [f.target] ++ suf ∧
      f.prefix = substituteWord (derivedSubstitution F p) e.prefix ++ pre

structure PairPhaseState (F : SkewProductLaw) (p : F.Param) (n : ℕ) where
  left : MomentEdge F p n
  right : MomentEdge F p n
  target_eq : left.target = right.target

def pairPhaseAccepts {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (s : PairPhaseState F p n) : Bool :=
  decide (parikh s.left.prefix = parikh s.right.prefix ∨
    parikh s.left.suffix = parikh s.right.suffix)

theorem pairPhaseAccepts_sound {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (s : PairPhaseState F p n)
    (h : pairPhaseAccepts s = true) :
    ∃ i p₁ p₂ s₁ s₂,
      blockWord F p n s.left.source = p₁ ++ [i] ++ s₁ ∧
      blockWord F p n s.right.source = p₂ ++ [i] ++ s₂ ∧
      (parikh p₁ = parikh p₂ ∨ parikh s₁ = parikh s₂) := by
  have hleft : s.left.position <
      (blockWord F p n s.left.source).length := s.left.position.isLt
  have hright : s.right.position <
      (blockWord F p n s.right.source).length := s.right.position.isLt
  have hdecomp {α} (w : List α) (k : ℕ) (hk : k < w.length) :
      w = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
    calc
      w = w.take (k + 1) ++ w.drop (k + 1) :=
        (List.take_append_drop (k + 1) w).symm
      _ = (w.take k ++ [w[k]]) ++ w.drop (k + 1) := by
        rw [List.take_succ]
        simp [List.getElem?_eq_getElem hk]
      _ = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
        simp [List.append_assoc]
  have hbal :
      parikh s.left.prefix = parikh s.right.prefix ∨
        parikh s.left.suffix = parikh s.right.suffix := by
    exact of_decide_eq_true h
  refine ⟨s.left.target, s.left.prefix, s.right.prefix,
    s.left.suffix, s.right.suffix, ?_, ?_, hbal⟩
  · simpa [MomentEdge.prefix, MomentEdge.suffix, MomentEdge.target] using
      hdecomp (blockWord F p n s.left.source) s.left.position hleft
  · have htarget :
        (blockWord F p n s.right.source).get s.right.position =
          s.left.target := s.target_eq.symm
    have hd := hdecomp (blockWord F p n s.right.source)
      s.right.position hright
    change blockWord F p n s.right.source =
      s.right.prefix ++ [s.right.target] ++ s.right.suffix at hd
    rw [s.target_eq.symm] at hd
    exact hd

def pairPhaseStep {F : SkewProductLaw} {p : F.Param} {n : ℕ}
    (s : PairPhaseState F p n) (t : PairPhaseState F p (n + 1)) : Prop :=
  occurrencePhaseStep s.left t.left ∧ occurrencePhaseStep s.right t.right

def pairPhaseLayer {F : SkewProductLaw} (p : F.Param) (n : ℕ) :
    List (PairPhaseState F p n) :=
  (momentEdges F p n).flatMap fun e =>
    (momentEdges F p n).filterMap fun f =>
      if h : e.target = f.target then some ⟨e, f, h⟩ else none

def pairPhaseAcceptingLayer {F : SkewProductLaw} (p : F.Param) (n : ℕ) :
    List (PairPhaseState F p n) :=
  (pairPhaseLayer (F := F) p n).filter pairPhaseAccepts

def pairPhaseHasCoincidence {F : SkewProductLaw} (p : F.Param) (n : ℕ) : Bool :=
  !(pairPhaseAcceptingLayer (F := F) p n).isEmpty

def pairPhaseLayerFor {F : SkewProductLaw} (p : F.Param) (n : ℕ)
    (a b : Fin (F.alphabetLength p)) :
    List (PairPhaseState F p n) :=
  (pairPhaseAcceptingLayer (F := F) p n).filter fun s =>
    s.left.source == a && s.right.source == b

def pairPhaseHasCoincidenceFor {F : SkewProductLaw} (p : F.Param) (n : ℕ)
    (a b : Fin (F.alphabetLength p)) : Bool :=
  !(pairPhaseLayerFor (F := F) p n a b).isEmpty

def pairPhaseBoundedCoincidence (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (N : ℕ) : Bool :=
  let F := S.at o l
  let alphabet := List.finRange (F.alphabetLength p)
  alphabet.all fun a =>
      alphabet.all fun b =>
      (List.range (N + 1)).any
        (fun n => pairPhaseHasCoincidenceFor (F := F) p n a b)

def pairPhaseFirstHitWithin (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (cap : ℕ) : Option ℕ :=
  (List.range (cap + 1)).find?
    (fun n => pairPhaseBoundedCoincidence S o l p n)

theorem pairPhaseBoundedCoincidence_sound
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) (N : ℕ)
    (h : pairPhaseBoundedCoincidence S o l p N = true) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence
      (derivedSubstitution (S.at o l) p) := by
  intro a b
  let F := S.at o l
  let alphabet := List.finRange (F.alphabetLength p)
  have ha : a ∈ alphabet := List.mem_finRange a
  have hb : b ∈ alphabet := List.mem_finRange b
  have hall : alphabet.all (fun x =>
        alphabet.all (fun y =>
        (List.range (N + 1)).any
          (fun n => pairPhaseHasCoincidenceFor (F := F) p n x y))) = true := by
    simpa [pairPhaseBoundedCoincidence, F, alphabet] using h
  have hrow := (List.all_eq_true.mp hall) a ha
  have hcell := (List.all_eq_true.mp hrow) b hb
  rw [List.any_eq_true] at hcell
  obtain ⟨n, hn, hhit⟩ := hcell
  have hstates : ∃ s, s ∈ pairPhaseLayerFor (F := F) p n a b := by
    let L := pairPhaseLayerFor (F := F) p n a b
    have hne : L ≠ [] := by
      simpa [L, pairPhaseHasCoincidenceFor] using hhit
    cases hL : L with
    | nil => exact (hne hL).elim
    | cons s ss => exact ⟨s, by simp [L, hL]⟩
  obtain ⟨s, hs⟩ := hstates
  have hsacc : pairPhaseAccepts s = true := by
    exact (List.mem_filter.mp (List.mem_filter.mp hs).1).2
  have hsources : (s.left.source == a && s.right.source == b) = true :=
    (List.mem_filter.mp hs).2
  have hsources' : s.left.source = a ∧ s.right.source = b := by
    simpa using hsources
  have hleftsrc : s.left.source = a := by
    exact hsources'.1
  have hrightsrc : s.right.source = b := by
    exact hsources'.2
  obtain ⟨i, p₁, p₂, s₁, s₂, h₁, h₂, hbal⟩ :=
    pairPhaseAccepts_sound s hsacc
  exact ⟨n, i, p₁, p₂, s₁, s₂,
    by simpa [F, blockWord, hleftsrc] using h₁,
    by simpa [F, blockWord, hrightsrc] using h₂, hbal⟩

theorem momentEdges_source_complete (F : SkewProductLaw) (p : F.Param)
    (n : ℕ) (a : Fin (F.alphabetLength p))
    (k : Fin (blockWord F p n a).length) :
    MomentEdge.mk a k ∈ momentEdges F p n := by
  unfold momentEdges
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_finRange a, ?_⟩
  apply List.mem_map.mpr
  exact ⟨k, List.mem_finRange k, rfl⟩

/-- Finite source-derived paired occurrences with identical endpoints. -/
def pairedMomentEdges (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    List (MomentEdge F p n × MomentEdge F p n) :=
  (momentEdges F p n).flatMap fun e =>
    (momentEdges F p n).filterMap fun f =>
      if e.source = f.source ∧ e.target = f.target then
        some (e, f)
      else none

/-- The exact Q-native one-block return differences exposed by the finite
paired occurrence space. -/
def pairedMomentReturnDifferences (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    List (QCoord F p) :=
  (pairedMomentEdges F p n).map fun ef => ef.1.qDigit - ef.2.qDigit

def finiteReturnGeneratorSet (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    Set (QCoord F p) :=
  {v | v ∈ pairedMomentReturnDifferences F p n}

def finiteReturnCarrier (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    Submodule ℚ (QCoord F p) :=
  Submodule.span ℚ (finiteReturnGeneratorSet F p n)

theorem pairedMomentReturnDifference_mem_carrier
    (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (v : QCoord F p)
    (hv : v ∈ pairedMomentReturnDifferences F p n) :
    v ∈ finiteReturnCarrier F p n := by
  exact Submodule.subset_span hv

theorem pairedMomentReturnDifferences_mem_carrier
    (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    ∀ v ∈ pairedMomentReturnDifferences F p n,
      v ∈ finiteReturnCarrier F p n := by
  intro v hv
  exact pairedMomentReturnDifference_mem_carrier F p n v hv

def qReturnCombination {F : SkewProductLaw} {p : F.Param}
    (terms : List (QCoord F p × ℚ)) : QCoord F p :=
  terms.foldr (fun t acc => t.2 • t.1 + acc) 0

theorem qReturnCombination_mem_closure
    {F : SkewProductLaw} {p : F.Param}
    (G : Set (QCoord F p))
    (terms : List (QCoord F p × ℚ))
    (hterms : ∀ t ∈ terms, t.1 ∈ Submodule.span ℚ G) :
    qReturnCombination terms ∈ Submodule.span ℚ G := by
  induction terms with
  | nil => simp [qReturnCombination]
  | cons t rest ih =>
      rcases t with ⟨v, k⟩
      have hv : v ∈ Submodule.span ℚ G :=
        hterms (v, k) (by simp)
      have hrest : ∀ u ∈ rest, u.1 ∈ Submodule.span ℚ G := by
        intro u hu
        exact hterms u (by simp [hu])
      simpa [qReturnCombination] using
        (Submodule.span ℚ G).add_mem
          ((Submodule.span ℚ G).smul_mem k hv) (ih hrest)

theorem qAct_returnClosure_stable
    (F : SkewProductLaw) (p : F.Param)
    (G : Set (QCoord F p))
    (hstep : ∀ v ∈ G, ∃ terms : List (QCoord F p × ℚ),
      (∀ t ∈ terms, t.1 ∈ G) ∧ qReturnCombination terms = qAct F p v)
    {v : QCoord F p} (hv : v ∈ Submodule.span ℚ G) :
    qAct F p v ∈ Submodule.span ℚ G := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨terms, hterms, heq⟩ := hstep v hv
      rw [← heq]
      apply qReturnCombination_mem_closure G terms
      intro t ht
      exact Submodule.subset_span (hterms t ht)
  | zero =>
      rw [qAct_zero]
      exact (Submodule.span ℚ G).zero_mem
  | add v w hv hw ihv ihw =>
      rw [qAct_add]
      exact (Submodule.span ℚ G).add_mem ihv ihw
  | smul c v hv ih =>
      rw [qAct_smul]

      exact (Submodule.span ℚ G).smul_mem c ih

/-! Finite transition predicate for paired return differences.  It states directly that
every return difference observed before the given depth is carried by the rational action
into the next level's return-difference set. -/
def pairedMomentReturnTransitionCheck
    (F : SkewProductLaw) (p : F.Param) (depth : ℕ) : Bool :=
  (List.range depth).all fun n =>
    (pairedMomentReturnDifferences F p n).all fun v =>
      decide (qAct F p v ∈ pairedMomentReturnDifferences F p (n + 1))

theorem pairedMomentReturnTransitionCheck_true
    {F : SkewProductLaw} {p : F.Param} {depth : ℕ}
    (h : pairedMomentReturnTransitionCheck F p depth = true) :
    ∀ n < depth, ∀ v ∈ pairedMomentReturnDifferences F p n,
      qAct F p v ∈ pairedMomentReturnDifferences F p (n + 1) := by
  unfold pairedMomentReturnTransitionCheck at h
  rw [List.all_eq_true] at h
  intro n hn v hv
  have hnmem : n ∈ List.range depth := List.mem_range.mpr hn
  have hrow := (List.all_eq_true.mp (h n hnmem)) v hv
  exact of_decide_eq_true hrow

theorem pairedMomentReturnDifferences_source (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) (e f : MomentEdge F p n)
    (hsource : e.source = f.source) (htarget : e.target = f.target) :
    e.qDigit - f.qDigit ∈ pairedMomentReturnDifferences F p n := by
  unfold pairedMomentReturnDifferences pairedMomentEdges
  apply List.mem_map.mpr
  refine ⟨(e, f), ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨e, momentEdges_source_complete F p n e.source e.position, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨f, momentEdges_source_complete F p n f.source f.position, ?_⟩
  simp [hsource, htarget]

/-- **Generic (schema-free) forward closure of paired return differences.**
For *every* `SkewProductLaw`, *every* parameter, and *every* depth: a paired
occurrence's return difference substitutes to another paired occurrence's
return difference one depth deeper. This is exactly (and unconditionally)
`pairedMomentReturnTransitionCheck`'s content -- no relation-specific
verification, no bound on the relation's length. -/
theorem qAct_pairedMomentReturnDifference_mem
    (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (hnonempty : ∀ b, 0 < (derivedSubstitution F p b).length)
    (e f : MomentEdge F p n)
    (hsource : e.source = f.source) (htarget : e.target = f.target) :
    qAct F p (e.qDigit - f.qDigit) ∈ pairedMomentReturnDifferences F p (n + 1) := by
  rw [qAct_momentEdge_return_relation,
    ← MomentEdge.succ_prefix hnonempty e, ← MomentEdge.succ_prefix hnonempty f]
  apply pairedMomentReturnDifferences_source
  · show (e.succ hnonempty).source = (f.succ hnonempty).source
    exact hsource
  · show (e.succ hnonempty).target = (f.succ hnonempty).target
    rw [MomentEdge.succ_target, MomentEdge.succ_target, htarget]

/-- **Fully general closed form**, matching `pairedMomentReturnTransitionCheck`
exactly: for every `SkewProductLaw` and parameter whose letters all have
nonempty images, the return-difference set is forward-closed under `qAct` at
*every* depth simultaneously. Nothing here is checked for a bounded window or
a specific relation. -/
theorem pairedMomentReturnTransitionCheck_holds
    (F : SkewProductLaw) (p : F.Param)
    (hnonempty : ∀ b, 0 < (derivedSubstitution F p b).length) :
    ∀ n : ℕ, ∀ v ∈ pairedMomentReturnDifferences F p n,
      qAct F p v ∈ pairedMomentReturnDifferences F p (n + 1) := by
  intro n v hv
  unfold pairedMomentReturnDifferences pairedMomentEdges at hv
  rw [List.mem_map] at hv
  obtain ⟨ef, hef, heq⟩ := hv
  rw [List.mem_flatMap] at hef
  obtain ⟨e, _, hf⟩ := hef
  rw [List.mem_filterMap] at hf
  obtain ⟨f, _, hsome⟩ := hf
  by_cases hcond : e.source = f.source ∧ e.target = f.target
  · rw [if_pos hcond] at hsome
    have hef_eq : (e, f) = ef := Option.some.inj hsome
    rw [← hef_eq] at heq
    simp only at heq
    rw [← heq]
    exact qAct_pairedMomentReturnDifference_mem F p n hnonempty e f hcond.1 hcond.2
  · simp [hcond] at hsome

/-- The normalized-forest return carrier: the additive subgroup generated by
the return differences of the *normalized* occurrence forest
(`normalizedBlockWord`, not the raw `blockWord`). This mirrors
`finiteReturnCarrier` exactly, closing the same cocycle/return-relation seam
for the emitted-and-normalized path forest that the constructor actually
promotes downstream. -/
def normalizedFiniteReturnGeneratorSet (F : SkewProductLaw) (p : F.Param)
    (n : ℕ) : Set (QCoord F p) :=
  {v | v ∈ normalizedMomentReturnDifferences F p n}

def normalizedFiniteReturnCarrier (F : SkewProductLaw) (p : F.Param)
    (n : ℕ) : Submodule ℚ (QCoord F p) :=
  Submodule.span ℚ (normalizedFiniteReturnGeneratorSet F p n)

theorem normalizedMomentReturnDifference_mem_carrier
    (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (v : QCoord F p)
    (hv : v ∈ normalizedMomentReturnDifferences F p n) :
    v ∈ normalizedFiniteReturnCarrier F p n := by
  exact Submodule.subset_span hv

theorem normalizedMomentReturnDifferences_mem_carrier
    (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    ∀ v ∈ normalizedMomentReturnDifferences F p n,
      v ∈ normalizedFiniteReturnCarrier F p n := by
  intro v hv
  exact normalizedMomentReturnDifference_mem_carrier F p n v hv

theorem normalizedMomentReturnDifferences_source (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) (e f : NormalizedMomentEdge F p n)
    (hsource : e.source = f.source) (htarget : e.target = f.target) :
    e.qDigit - f.qDigit ∈ normalizedMomentReturnDifferences F p n := by
  unfold normalizedMomentReturnDifferences normalizedPairedMomentEdges
  apply List.mem_map.mpr
  refine ⟨(e, f), ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨e, normalizedMomentEdges_source_complete F p n e.source e.position, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨f, normalizedMomentEdges_source_complete F p n f.source f.position, ?_⟩
  simp [hsource, htarget]

/-- One complete finite representation at a parameter and substitution depth.
Every field is derived from the skew-product source law; the equality fields
make the construction boundary explicit without accepting a prebuilt graph or
return system. -/
structure FiniteMomentRepresentation (F : SkewProductLaw) (p : F.Param)
    (n : ℕ) where
  edges : List (MomentEdge F p n)
  qPoints : List (QCoord F p)
  pairedEdges : List (MomentEdge F p n × MomentEdge F p n)
  returnDifferences : List (QCoord F p)
  edges_eq : edges = momentEdges F p n
  qPoints_eq : qPoints = (momentEdges F p n).map MomentEdge.qDigit
  pairedEdges_eq : pairedEdges = pairedMomentEdges F p n
  returnDifferences_eq :
    returnDifferences = pairedMomentReturnDifferences F p n

def finiteMomentRepresentation (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    FiniteMomentRepresentation F p n :=
  { edges := momentEdges F p n
    qPoints := (momentEdges F p n).map MomentEdge.qDigit
    pairedEdges := pairedMomentEdges F p n
    returnDifferences := pairedMomentReturnDifferences F p n
    edges_eq := rfl
    qPoints_eq := rfl
    pairedEdges_eq := rfl
    returnDifferences_eq := rfl }

/-- The public nested-parameter constructor. The law at the point is derived
inside this definition; callers provide only parameter values and the moment. -/
def universalConstruct (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o)
    (p : S.SourceParam o l) (n : ℕ) :
    FiniteMomentRepresentation (S.at o l) p n :=
  finiteMomentRepresentation (S.at o l) p n

def universalConstructTower (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o)
    (p : S.SourceParam o l) (N : ℕ) :
    List (Σ n, FiniteMomentRepresentation (S.at o l) p n) :=
  (List.range N).map fun n => ⟨n, universalConstruct S o l p n⟩

/-- Public constructor API: once the universal skew-product machine is fixed,
the caller supplies only the parameter and requested moment. -/
def construct (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    FiniteMomentRepresentation F p n :=
  finiteMomentRepresentation F p n

def qRauzyApproximant (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    List (QCoord F p) :=
  (construct F p n).qPoints

def constructTower (F : SkewProductLaw) (p : F.Param) (N : ℕ) :
    List (Σ n, FiniteMomentRepresentation F p n) :=
  (List.range N).map fun n => ⟨n, construct F p n⟩

theorem finiteMomentRepresentation_edges (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) :
    (finiteMomentRepresentation F p n).edges = momentEdges F p n := rfl

theorem qRauzyApproximant_complete (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) :
    qRauzyApproximant F p n =
      (momentEdges F p n).map MomentEdge.qDigit := rfl

theorem finiteMomentRepresentation_returns (F : SkewProductLaw)
    (p : F.Param) (n : ℕ) :
    (finiteMomentRepresentation F p n).returnDifferences =
      pairedMomentReturnDifferences F p n := rfl

theorem universalConstruct_edges (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o)
    (p : S.SourceParam o l) (n : ℕ) :
    (universalConstruct S o l p n).edges =
      momentEdges (S.at o l) p n := rfl

theorem universalConstruct_returns (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o)
    (p : S.SourceParam o l) (n : ℕ) :
    (universalConstruct S o l p n).returnDifferences =
      pairedMomentReturnDifferences (S.at o l) p n := rfl

/-- Exact finite coincidence test for one ordered pair at one substitution
moment. A hit requires the same emitted letter and either equal prefix Parikh
vectors or equal suffix Parikh vectors. -/
def pairCoincidenceAt (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (a b : Fin ((S.at o l).alphabetLength p)) (n : ℕ) : Bool :=
  let σ := derivedSubstitution (S.at o l) p
  let u := substituteIterate σ n a
  let v := substituteIterate σ n b
  (List.range u.length).any fun i =>
    (List.range v.length).any fun j =>
      match u[i]?, v[j]? with
      | some x, some y =>
          x == y &&
            (decide (parikh (u.take i) = parikh (v.take j)) ||
              decide (parikh (u.drop (i + 1)) = parikh (v.drop (j + 1))))
      | _, _ => false

/-- The bounded all-pairs coincidence output of the constructor. This is a
finite exact result over the nested parameter point, not a supplied witness. -/
def boundedCoincidence (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (N : ℕ) : Bool :=
  let alphabet := List.finRange ((S.at o l).alphabetLength p)
  alphabet.all fun a =>
    alphabet.all fun b =>
      (List.range (N + 1)).any (fun n => pairCoincidenceAt S o l p a b n)

/-! The parameter-indexed first-hit function.  This is deliberately a
bounded, executable search: `some k` means the first all-pairs coincidence
bound visible in the finite depth window `[0, cap]` is `k`; `none` means that
the window did not yet contain a uniform coincidence bound.  No premise is
smuggled into the constructor, and no noncomputable minimum over `ℕ` is used.
The unbounded mathematical index, when it exists, is the maximum of the
pairwise first-hit indices; this finite function is its exact computable
prefix. -/
def coincidenceFirstHitWithin (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (cap : ℕ) : Option ℕ :=
  (List.range (cap + 1)).find?
    (fun n => pairPhaseBoundedCoincidence S o l p n)

theorem coincidenceFirstHitWithin_some_spec
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) (cap k : ℕ)
    (h : coincidenceFirstHitWithin S o l p cap = some k) :
    pairPhaseBoundedCoincidence S o l p k = true ∧
      ∀ j < k, pairPhaseBoundedCoincidence S o l p j = false := by
  unfold coincidenceFirstHitWithin at h
  obtain ⟨hk, i, hi, hget, hprev⟩ :=
    (List.find?_eq_some_iff_getElem.mp h)
  have hik : i = k := by
    simpa using hget
  subst i
  constructor
  · exact hk
  · intro j hj
    have hjprev := hprev j hj
    simpa using hjprev

theorem coincidenceFirstHitWithin_none_spec
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) (cap : ℕ)
    (h : coincidenceFirstHitWithin S o l p cap = none) :
    ∀ j ≤ cap, pairPhaseBoundedCoincidence S o l p j = false := by
  unfold coincidenceFirstHitWithin at h
  intro j hj
  have hjmem : j ∈ List.range (cap + 1) := by
    exact List.mem_range.mpr (by omega)
  have hjnot := (List.find?_eq_none.mp h) j hjmem
  exact Bool.eq_false_of_not_eq_true hjnot

def universalConstructorReport (S : ParametricSubstitutionSchema)
    (o : S.Outer) (l : S.LawParam o) (p : S.SourceParam o l)
    (N : ℕ) : Bool :=
  boundedCoincidence S o l p N

theorem pairCoincidenceAt_sound
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (a b : Fin ((S.at o l).alphabetLength p)) (n : ℕ)
    (h : pairCoincidenceAt S o l p a b n = true) :
    ∃ i p₁ p₂ s₁ s₂,
      substituteIterate (derivedSubstitution (S.at o l) p) n a =
          p₁ ++ [i] ++ s₁ ∧
      substituteIterate (derivedSubstitution (S.at o l) p) n b =
          p₂ ++ [i] ++ s₂ ∧
      (parikh p₁ = parikh p₂ ∨ parikh s₁ = parikh s₂) := by
  dsimp [pairCoincidenceAt] at h
  rw [List.any_eq_true] at h
  obtain ⟨i, hiMem, houter⟩ := h
  rw [List.any_eq_true] at houter
  obtain ⟨j, hjMem, hcell⟩ := houter
  let u := substituteIterate (derivedSubstitution (S.at o l) p) n a
  let v := substituteIterate (derivedSubstitution (S.at o l) p) n b
  have hi : i < u.length := List.mem_range.mp hiMem
  have hj : j < v.length := List.mem_range.mp hjMem
  simp [u, v, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hcell
  obtain ⟨hletter, hbalance⟩ := hcell
  have hdecomp {α} (w : List α)
      (k : ℕ) (hk : k < w.length) :
      w = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
    calc
      w = w.take (k + 1) ++ w.drop (k + 1) :=
        (List.take_append_drop (k + 1) w).symm
      _ = (w.take k ++ [w[k]]) ++ w.drop (k + 1) := by
        rw [List.take_succ]
        simp [List.getElem?_eq_getElem hk]
      _ = w.take k ++ [w[k]] ++ w.drop (k + 1) := by
        simp [List.append_assoc]
  refine ⟨u[i], u.take i, v.take j, u.drop (i + 1), v.drop (j + 1),
    ?_, ?_, ?_⟩
  · simpa [u] using hdecomp u i hi
  · calc
      substituteIterate (derivedSubstitution (S.at o l) p) n b =
          v.take j ++ [v[j]] ++ v.drop (j + 1) := hdecomp v j hj
      _ = v.take j ++ [u[i]] ++ v.drop (j + 1) := by
        rw [show v[j] = u[i] by simpa [u, v] using hletter.symm]
  · simpa [hletter] using hbalance

theorem boundedCoincidence_sound
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) (N : ℕ)
    (h : boundedCoincidence S o l p N = true) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence
      (derivedSubstitution (S.at o l) p) := by
  intro a b
  let alphabet := List.finRange ((S.at o l).alphabetLength p)
  have ha : a ∈ alphabet := List.mem_finRange a
  have hb : b ∈ alphabet := List.mem_finRange b
  have hall : alphabet.all (fun x =>
      alphabet.all (fun y =>
        (List.range (N + 1)).any (fun n => pairCoincidenceAt S o l p x y n))) = true := by
    simpa [boundedCoincidence, alphabet] using h
  have hrow := (List.all_eq_true.mp hall) a ha
  have hcell := (List.all_eq_true.mp hrow) b hb
  rw [List.any_eq_true] at hcell
  obtain ⟨n, hn, hhit⟩ := hcell
  obtain ⟨i, p₁, p₂, s₁, s₂, h₁, h₂, hbalance⟩ :=
    pairCoincidenceAt_sound S o l p a b n hhit
  exact ⟨n, i, p₁, p₂, s₁, s₂, h₁, h₂, hbalance⟩

/-! Search-free coincidence closures.  These consume structural facts about
the emitted substitution itself; the finite coincidence scan remains only a
Kitchen Sink diagnostic. -/
theorem universalConstructor_strongCoincidence_of_commonHead
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    {c : Fin ((S.at o l).alphabetLength p)}
    (hhead : ∀ a, ∃ s : List (Fin ((S.at o l).alphabetLength p)),
      derivedSubstitution (S.at o l) p a = c :: s) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence
      (derivedSubstitution (S.at o l) p) :=
  Foundations.Substitutions.Dynamics.BargeKwapiszCore.strongCoincidence_of_common_head hhead

theorem universalConstructor_strongCoincidence_of_commonLast
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    {c : Fin ((S.at o l).alphabetLength p)}
    (hlast : ∀ a, ∃ s : List (Fin ((S.at o l).alphabetLength p)),
      derivedSubstitution (S.at o l) p a = s ++ [c]) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence
      (derivedSubstitution (S.at o l) p) :=
  Foundations.Substitutions.Dynamics.BargeKwapiszCore.strongCoincidence_of_common_last hlast

theorem coincidenceFirstHitWithin_some_strongCoincidence
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) (cap k : ℕ)
    (h : coincidenceFirstHitWithin S o l p cap = some k) :
    Foundations.RauzySubstitutionCombinatorics.strongCoincidence
      (derivedSubstitution (S.at o l) p) := by
  exact pairPhaseBoundedCoincidence_sound S o l p k
    (coincidenceFirstHitWithin_some_spec S o l p cap k h).1

theorem pairCoincidenceAt_true_of_positiveOrderOne
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (a b : Fin ((S.at o l).alphabetLength p)) (n : ℕ)
    (h : Foundations.Substitutions.Dynamics.CoincidenceWitness.PositiveOrderOne
      (substituteIterate (derivedSubstitution (S.at o l) p) n) a b) :
    pairCoincidenceAt S o l p a b n = true := by
  rcases h with ⟨k, ha, hb, hletter, hparikh⟩
  unfold pairCoincidenceAt
  rw [List.any_eq_true]
  refine ⟨k, List.mem_range.mpr ha, ?_⟩
  rw [List.any_eq_true]
  refine ⟨k, List.mem_range.mpr hb, ?_⟩
  simp [ha, hb, hletter, hparikh]

structure PositiveDepthWitness
    {A : Type*} [DecidableEq A] (σ : Substitution A) (a b : A) where
  depth : ℕ
  witness : Foundations.Substitutions.Dynamics.CoincidenceWitness.PositiveOrderOne
    (substituteIterate σ depth) a b

theorem boundedCoincidence_true_of_positiveDepthWitness
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (W : ∀ a b : Fin ((S.at o l).alphabetLength p),
      PositiveDepthWitness (derivedSubstitution (S.at o l) p) a b) :
    boundedCoincidence S o l p
        ((Finset.univ.product Finset.univ).sup
          (fun ab => (W ab.1 ab.2).depth)) = true := by
  let K := (Finset.univ.product Finset.univ).sup
    (fun ab => (W ab.1 ab.2).depth)
  unfold boundedCoincidence
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  rw [List.any_eq_true]
  have hw : (W a b).depth ≤ K := by
    change (W a b).depth ≤
      (Finset.univ.product Finset.univ).sup
        (fun ab => (W ab.1 ab.2).depth)
    exact Finset.le_sup (s := Finset.univ.product Finset.univ)
      (f := fun ab => (W ab.1 ab.2).depth) (b := (a, b)) (by simp)
  let wb := W a b
  have hw' : wb.depth ≤ K := by simpa [wb] using hw
  refine ⟨wb.depth, List.mem_range.mpr (by omega), ?_⟩
  exact pairCoincidenceAt_true_of_positiveOrderOne S o l p a b wb.depth wb.witness

/-! The balanced-pair rank certificate carries an actual finite depth.  The
older `BalancedGraph.BoundedReach` wrapper recorded a numeric parameter but did
not index the reachability relation by path length.  This relation is the
depth-sensitive bridge used by the parameterized first-coincidence function. -/

namespace UniversalCoincidenceDepth

open Foundations.Substitutions.Dynamics.BargeKwapiszCore.BalancedGraph
open Foundations.Substitutions.Dynamics.BalancedEnumeration

inductive ReachWithin
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) :
    ℕ → Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A) → Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A) → Prop
  | refl (p : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)) : ReachWithin σ 0 p p
  | step {n : ℕ} {p q r : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)} :
      Foundations.Substitutions.Dynamics.BalancedChild σ p q → ReachWithin σ n q r →
      ReachWithin σ (n + 1) p r

theorem ReachWithin.to_reflTransGen
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} {n : ℕ}
    {p q : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (h : ReachWithin σ n p q) :
    Relation.ReflTransGen (Foundations.Substitutions.Dynamics.BalancedChild σ) p q := by
  induction h with
  | refl p => exact Relation.ReflTransGen.refl
  | step hpq hqr ih =>
      exact (Relation.ReflTransGen.tail
        Relation.ReflTransGen.refl hpq).trans ih

theorem certificate_reachWithin
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A}
    {seed : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (C : Foundations.Substitutions.Dynamics.BargeKwapiszCore.BalancedGraph.Certificate σ seed)
    {p : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)} (hp : p ∈ C.states) :
    ∃ n ≤ C.rank p, ∃ q,
      ReachWithin σ n p q ∧ Foundations.Substitutions.Dynamics.BalancedEnumeration.IsCoincidence q := by
  induction h : C.rank p using Nat.strong_induction_on generalizing p with
  | h n ih =>
      by_cases hz : n = 0
      · refine ⟨0, ?_, p, ReachWithin.refl p, ?_⟩
        · simpa [h] using hz
        · exact C.terminal p hp (by simpa [h] using hz)
      · have hn : 0 < n := Nat.pos_of_ne_zero hz
        rcases C.descend p hp (by simpa [h] using hn) with
          ⟨q, hqnext, hqrank⟩
        have hqmem : q ∈ C.states := C.closed p hp q hqnext
        have hchild : Foundations.Substitutions.Dynamics.BalancedChild σ p q := by
          rw [C.next_exact p hp] at hqnext
          simpa [Foundations.Substitutions.Dynamics.BalancedChild, Foundations.Substitutions.Dynamics.BalancedEnumeration.children]
            using hqnext
        rcases ih (C.rank q) (by simpa [h] using hqrank) hqmem rfl with
          ⟨m, hm, r, hreach, hcoin⟩
        refine ⟨m + 1, ?_, r, ReachWithin.step hchild hreach, hcoin⟩
        omega

theorem certificate_reachWithin_seed
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A}
    {seed : Foundations.Substitutions.Dynamics.BalancedEnumeration.State (A := A)}
    (C : Foundations.Substitutions.Dynamics.BargeKwapiszCore.BalancedGraph.Certificate σ seed) :
    ∃ n ≤ C.rank seed, ∃ q,
      ReachWithin σ n seed q ∧ Foundations.Substitutions.Dynamics.BalancedEnumeration.IsCoincidence q :=
  certificate_reachWithin C C.seed_mem

end UniversalCoincidenceDepth

/-! ## One derived Q-side constructor output

This record is the complete source-side machine output before semantic
promotion: none of its fields are supplied graph, return, local, or coverage
certificates. -/
structure UniversalQConstructorOutput
    (S : ParametricSubstitutionSchema) (o : S.Outer)
  (l : S.LawParam o) (p : S.SourceParam o l) where
  /-- The exact integral power-basis ring is produced by the schema. -/
  ring : ExactPowerBasisRing
  ring_eq : ring = S.basis o l p
  sourceCoverage : QSourceCoverageCertificate S o l p
  sourceCoverage_eq :
    sourceCoverage = QSourceCoverageCertificate.of S o l p
  normalizedMoments : ∀ n,
    NormalizedMomentRepresentation (S.at o l) p n
  normalizedMoments_eq : ∀ n,
    normalizedMoments n = normalizedMomentRepresentation (S.at o l) p n
  returnCarrierGenerators : ∀ n : ℕ,
    List (QCoord (S.at o l) p)
  returnCarrierGenerators_eq : ∀ n,
    returnCarrierGenerators n =
      pairedMomentReturnDifferences (S.at o l) p n
  normalizedReturnCarrierGenerators : ∀ n : ℕ,
    List (QCoord (S.at o l) p)
  normalizedReturnCarrierGenerators_eq : ∀ n,
    normalizedReturnCarrierGenerators n =
      normalizedMomentReturnDifferences (S.at o l) p n
  /-- Raw paired occurrence channels are constructor output.  These are the
  exact finite candidates from which the Γ control presentation is assembled. -/
  gammaPairs : ∀ n,
    List (MomentEdge (S.at o l) p n × MomentEdge (S.at o l) p n)
  gammaPairs_eq : ∀ n,
    gammaPairs n = pairedMomentEdges (S.at o l) p n
  approximation : ∀ q : ExactScalarState (S.basis o l p),
    QApproximationTower S o l p q
  approximation_eq : ∀ q,
    approximation q = universalQApproximationFamily S o l p q
  adelicApproximation : ∀ q : ExactScalarState (S.basis o l p),
    QAdelicApproximationOutput S o l p q
  adelicApproximation_eq : ∀ q,
    adelicApproximation q = QAdelicApproximationOutput.of S o l p q
  spectral : ExactSpectralObservation (S.at o l) p
  coincidenceScan : ℕ → Bool
  coincidenceScan_eq : ∀ N,
    coincidenceScan N = boundedCoincidence S o l p N

@[inline] def universalQConstructorOutput.of
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
  UniversalQConstructorOutput S o l p where
  ring := S.basis o l p
  ring_eq := rfl
  sourceCoverage := QSourceCoverageCertificate.of S o l p
  sourceCoverage_eq := rfl
  normalizedMoments := fun n => normalizedMomentRepresentation (S.at o l) p n
  normalizedMoments_eq := fun _ => rfl
  returnCarrierGenerators := fun n =>
    pairedMomentReturnDifferences (S.at o l) p n
  returnCarrierGenerators_eq := fun _ => rfl
  normalizedReturnCarrierGenerators := fun n =>
    normalizedMomentReturnDifferences (S.at o l) p n
  normalizedReturnCarrierGenerators_eq := fun _ => rfl
  gammaPairs := fun n => pairedMomentEdges (S.at o l) p n
  gammaPairs_eq := fun _ => rfl
  approximation := universalQApproximationFamily S o l p
  approximation_eq := fun _ => rfl
  adelicApproximation := fun q => QAdelicApproximationOutput.of S o l p q
  adelicApproximation_eq := fun _ => rfl
  spectral := exactSpectralObservation (S.at o l) p
  coincidenceScan := boundedCoincidence S o l p
  coincidenceScan_eq := fun _ => rfl

/-! The constructor already carries the coverage control record needed by the
semantic layer.  This projection is tied to the actual universal constructor,
so it cannot silently consume a separately supplied approximation family. -/
def universalConstructorCoverageControl
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    QApproximationTower S o l p q :=
  (universalQConstructorOutput.of S o l p).approximation q

@[simp] theorem universalConstructorCoverageControl_word
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    (q : ExactScalarState (S.basis o l p)) :
    (universalConstructorCoverageControl S o l p q).path.word =
      universalNormalizedSourceWord S o l p q := by
  rfl

@[simp] theorem universalConstructorCoverageControl_cut
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    (q : ExactScalarState (S.basis o l p)) :
    (universalConstructorCoverageControl S o l p q).cut =
      (universalNormalizedSourceWord S o l p q).length := by
  rfl

/-! **Unconditional constructor boundary.**

`universalSourceConstructor` consumes only the nested parameterized skew
product. It emits exact Q data, occurrence/return data, prefix and finite
place towers, and the proof objects consumed by the semantic conclusion. -/
@[inline] def universalSourceConstructor
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    UniversalQConstructorOutput S o l p :=
  universalQConstructorOutput.of S o l p

theorem universalSourceConstructor_total
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    Nonempty (UniversalQConstructorOutput S o l p) :=
  ⟨universalSourceConstructor S o l p⟩

theorem universalSourceConstructor_covers_every_q
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    ∃ T : QApproximationTower S o l p q,
      T = (universalSourceConstructor S o l p).approximation q := by
  exact ⟨(universalSourceConstructor S o l p).approximation q, rfl⟩

@[simp] theorem universalSourceConstructor_adelicApproximation
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    (universalSourceConstructor S o l p).adelicApproximation q =
      QAdelicApproximationOutput.of S o l p q :=
  (universalSourceConstructor S o l p).adelicApproximation_eq q

theorem universalSourceConstructor_adelicFinite_coherent
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p))
    (m n : ℕ) (h : m + 1 ∣ n + 1) :
    ((((universalSourceConstructor S o l p).adelicApproximation q).mixedTower n).finite).map
        (fun v => fun a => qResidueProjection h (v a)) =
      (((universalSourceConstructor S o l p).adelicApproximation q).mixedTower m).finite := by
  rw [universalSourceConstructor_adelicApproximation]
  exact universalQMixedApproximationTower_finite_coherent S o l p q m n h

/-! The constructor-side family-ring transport.  A semantic family does not
rebuild the adelic approximation: once its ring is identified with the
constructor basis, the existing Q-native constructor output is transported
directly across that equality. -/

def UniversalQConstructorOutput.adelicApproximationOnRing
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    (C : UniversalQConstructorOutput S o l p)
    {F : DisplayedFiniteAdelicCompletionFamily}
    (hF : F.ring = S.basis o l p)
    (q : ExactScalarState F.ring) :
    QAdelicApproximationOutput S o l p (hF ▸ q) :=
  C.adelicApproximation (hF ▸ q)

def universalSourceConstructor_adelicApproximationOnRing
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    {F : DisplayedFiniteAdelicCompletionFamily}
    (hF : F.ring = S.basis o l p)
    (q : ExactScalarState F.ring) :
    QAdelicApproximationOutput S o l p (hF ▸ q) :=
  (universalSourceConstructor S o l p).adelicApproximationOnRing hF q

@[simp] theorem universalSourceConstructor_adelicApproximationOnRing_eq
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    {F : DisplayedFiniteAdelicCompletionFamily}
    (hF : F.ring = S.basis o l p)
    (q : ExactScalarState F.ring) :
    universalSourceConstructor_adelicApproximationOnRing S o l p hF q =
      QAdelicApproximationOutput.of S o l p (hF ▸ q) := rfl

theorem UniversalQConstructorOutput.normalizedReturns_mem_span
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    (C : UniversalQConstructorOutput S o l p) (n : ℕ)
    (v : QCoord (S.at o l) p)
    (hv : v ∈ (C.normalizedMoments n).returnDifferences) :
    v ∈ Submodule.span ℚ {x |
      x ∈ C.normalizedReturnCarrierGenerators n} := by
  rw [C.normalizedMoments_eq n] at hv
  rw [C.normalizedReturnCarrierGenerators_eq n]
  exact Submodule.subset_span (by
    simpa [normalizedMomentRepresentation] using hv)

theorem UniversalQConstructorOutput.return_mem_span
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    (C : UniversalQConstructorOutput S o l p) (n : ℕ)
    (v : QCoord (S.at o l) p)
    (hv : v ∈ pairedMomentReturnDifferences (S.at o l) p n) :
    v ∈ Submodule.span ℚ {x |
      x ∈ C.returnCarrierGenerators n} := by
  rw [C.returnCarrierGenerators_eq n]
  exact Submodule.subset_span hv

structure UniversalAdelicGeometricRealization
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) where
  data : Foundations.AdelicInfiniteRealization.Data
    (QCoord (S.at o l) p × Option (Fin ((S.at o l).alphabetLength p)))
      (List (ExactScalarState (S.basis o l p)))
      (∀ modulus : ℕ,
        List (Fin ((S.at o l).alphabetLength p) → Fin (modulus + 1)))
  history : ExactScalarState (S.basis o l p) →
    ℕ → (QCoord (S.at o l) p × Option (Fin ((S.at o l).alphabetLength p)))
  factorization : ∀ q,
    data.product.point (history q) =
      (universalNormalizedSourcePrefixTrace S o l p q,
        fun modulus => universalFinitePlacePrefixView S o l p q modulus)

/-! The split transport boundary.  The archimedean and finite-place actions
are supplied separately, but the history and factorization are shared.  The
product realization is then constructed, rather than supplied as an opaque
combined object. -/

structure UniversalAdelicTransport
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) where
  archData : Foundations.InfiniteAffineRealization.Data
    (QCoord (S.at o l) p × Option (Fin ((S.at o l).alphabetLength p)))
    (List (ExactScalarState (S.basis o l p)))
  finiteData : Foundations.InfiniteAffineRealization.Data
    (QCoord (S.at o l) p × Option (Fin ((S.at o l).alphabetLength p)))
    (∀ modulus : ℕ,
      List (Fin ((S.at o l).alphabetLength p) → Fin (modulus + 1)))
  history : ExactScalarState (S.basis o l p) → ℕ →
    (QCoord (S.at o l) p × Option (Fin ((S.at o l).alphabetLength p)))
  factorization : ∀ q,
    (archData.point (history q), finiteData.point (history q)) =
      (universalNormalizedSourcePrefixTrace S o l p q,
        fun modulus => universalFinitePlacePrefixView S o l p q modulus)

def UniversalAdelicTransport.toRealization
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    (T : UniversalAdelicTransport S o l p) :
    UniversalAdelicGeometricRealization S o l p where
  data := { arch := T.archData, finite := T.finiteData }
  history := T.history
  factorization := by
    intro q
    exact T.factorization q

theorem qPrefixSemanticLabel_transport
    {K ι B A F : Type*} [Field K] [Fintype ι] [Fintype B]
    [DecidableEq B] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [NormedAddCommGroup A] [CompleteSpace A]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι K}
    {σ : Foundations.WordSubstitution.Substitution B}
    {D : Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData C K A F}
    (T : Foundations.NumberTheory.PisotNumberFieldApproximation.QPrefixSemanticTransport σ D)
    (e : Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData.UniversalPrefixEdge σ) :
    Foundations.NumberTheory.PisotNumberFieldApproximation.universalKPrefixLabel T.semanticWeight e =
      T.qToK (Foundations.NumberTheory.PisotNumberFieldApproximation.universalQPrefixLabel T.qWeight e) := by
  exact T.semanticLabel_eq_map e

theorem qNativePrefixPath_factorization
    {ι B U F : Type*} [Fintype ι] [Fintype B]
    [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι ℚ}
    {σ : Foundations.WordSubstitution.Substitution B}
    {N : Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
      (Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData.UniversalPrefixEdge σ) ℚ}
    (P : Foundations.Substitutions.Dynamics.UniversalPathLanguage.UniversalPrefixPathNormalizer N)
    (weight : B → ℚ)
    (D : Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData C ℚ U F)
    (archAction : Foundations.Substitutions.Geometry.StableAffineRealization.StableAction U)
    (I : Foundations.Substitutions.Dynamics.UniversalPathLanguage.UniversalPrefixNormalizedSourceInput
      P weight D archAction) (q : ℚ) :
        Foundations.FiniteAdelicCarrier.UniversalBridge.finiteAddressSum
        (D.adelicStableAction archAction)
        (Foundations.NumberTheory.PisotNumberFieldApproximation.universalKPrefixAdelicEdgeSystem σ weight D).toEdgeSystem
        (I.pathOf P weight D archAction q).word.length
        (fun k =>
          ((I.pathOf P weight D archAction q).toAddress σ weight D).2.edge k) =
      D.adelicEval q := by
  exact I.path_prefix_factorization P weight D archAction q

structure QNativePrefixAdelicTransport
    {ι B U F : Type*} [Fintype ι] [Fintype B]
    [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι ℚ}
    {σ : Foundations.WordSubstitution.Substitution B}
    {N : Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
      (Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData.UniversalPrefixEdge σ) ℚ} where
  pathNormalizer : Foundations.Substitutions.Dynamics.UniversalPathLanguage.UniversalPrefixPathNormalizer N
  weight : B → ℚ
  localData : Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData C ℚ U F
  archAction : Foundations.Substitutions.Geometry.StableAffineRealization.StableAction U
  sourceInput : Foundations.Substitutions.Dynamics.UniversalPathLanguage.UniversalPrefixNormalizedSourceInput
    pathNormalizer weight localData archAction

theorem QNativePrefixAdelicTransport.factorization
    {ι B U F : Type*} [Fintype ι] [Fintype B]
    [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B]
    [NormedAddCommGroup U] [CompleteSpace U]
    [NormedAddCommGroup F] [CompleteSpace F]
    {C : Foundations.FiniteAdelicCarrier.FinitePlaceProfile.FinitePlaceProfile ι ℚ}
    {σ : Foundations.WordSubstitution.Substitution B}
    {N : Foundations.FiniteAdelicCarrier.ComputableFiniteNormalizer
      (Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData.UniversalPrefixEdge σ) ℚ}
    (T : QNativePrefixAdelicTransport (ι := ι) (B := B) (U := U) (F := F)
      (C := C) (σ := σ) (N := N)) (q : ℚ) :
    Foundations.FiniteAdelicCarrier.UniversalBridge.finiteAddressSum
        (T.localData.adelicStableAction T.archAction)
        (Foundations.NumberTheory.PisotNumberFieldApproximation.universalKPrefixAdelicEdgeSystem σ
          T.weight T.localData).toEdgeSystem
        (T.sourceInput.pathOf T.pathNormalizer T.weight T.localData
          T.archAction q).word.length
        (fun k =>
          ((T.sourceInput.pathOf T.pathNormalizer T.weight T.localData
            T.archAction q).toAddress σ T.weight T.localData).2.edge k) =
      T.localData.adelicEval q := by
  exact T.sourceInput.path_prefix_factorization T.pathNormalizer T.weight
    T.localData T.archAction q

def canonicalAdelicHistory
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) :
    ℕ → (QCoord (S.at o l) p × Option (Fin ((S.at o l).alphabetLength p))) :=
  let w := universalNormalizedSourceWord S o l p q
  fun n =>
    if h : n < w.length then
      (qWord (w.take n), some (w.get ⟨n, h⟩))
    else
      (qWord (w.take n), none)

def canonicalAdelicCut
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) : ℕ :=
  (universalNormalizedSourceWord S o l p q).length

theorem canonicalAdelicHistory_after_cut
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) {n : ℕ}
    (hn : canonicalAdelicCut S o l p q ≤ n) :
    (canonicalAdelicHistory S o l p q n).2 = none := by
  have hnot : ¬ n < (universalNormalizedSourceWord S o l p q).length := by
    simp [canonicalAdelicCut] at hn
    omega
  simp [canonicalAdelicHistory, hnot]

theorem canonicalAdelicHistory_prefix
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (q : ExactScalarState (S.basis o l p)) (n : ℕ)
    (hn : n ≤ canonicalAdelicCut S o l p q) :
    (canonicalAdelicHistory S o l p q n).1 =
      qWord ((universalNormalizedSourceWord S o l p q).take n) := by
  by_cases h : n < (universalNormalizedSourceWord S o l p q).length
  · simp [canonicalAdelicHistory, h]
  · simp [canonicalAdelicHistory, h]

theorem UniversalAdelicGeometricRealization.finite_coherent
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    (R : UniversalAdelicGeometricRealization S o l p)
    (q : ExactScalarState (S.basis o l p))
    (m n : ℕ) (h : m + 1 ∣ n + 1) :
    ((R.data.product.point (R.history q)).2 n).map
        (fun v => fun a => qResidueProjection h (v a)) =
      (R.data.product.point (R.history q)).2 m := by
  rw [R.factorization q]
  exact universalQMixedApproximationTower_finite_coherent S o l p q m n h

theorem construct_edges (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    (construct F p n).edges = momentEdges F p n := rfl

theorem construct_returns (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    (construct F p n).returnDifferences =
      pairedMomentReturnDifferences F p n := rfl

/-- The entire finite constructor tower.  The tower varies substitution depth;
it does not change the alphabet dimension or inject a separately built family. -/
def momentTower (F : SkewProductLaw) (p : F.Param) :
    ℕ → Σ n, FiniteMomentRepresentation F p n :=
  fun n => ⟨n, finiteMomentRepresentation F p n⟩

theorem momentTower_at (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    (momentTower F p n).2.edges = momentEdges F p n := rfl

theorem momentTower_qBlock (F : SkewProductLaw) (p : F.Param) (n : ℕ)
    (a : Fin (F.alphabetLength p)) :
    qWord (blockWord F p n a) = qIterate F p n (qBasis a) :=
  qWord_blockWord F p n a

/-- The first moment is the one-step block universe emitted by the skew product.
The word itself is `derivedSubstitution F p a`; it was not supplied separately. -/
def firstMoment (F : SkewProductLaw) (p : F.Param) :
    List (MomentEdge F p 1) := momentEdges F p 1

theorem firstMoment_is_complete (F : SkewProductLaw) (p : F.Param) :
    firstMoment F p = momentEdges F p 1 := rfl

/-- If an occurrence of `c` inside `w.flatMap f` sits at prefix `P`, that
occurrence comes from a genuine occurrence of some `a` inside `w` (at prefix
`pre1`) composed with a genuine occurrence of `c` inside `f a` (at prefix
`pre2`), with `P` the exact concatenation `pre1.flatMap f ++ pre2`. This is
the general "occurrence in a substituted word decomposes" fact underlying
every depth of the occurrence forest. -/
theorem exists_decomp_of_flatMap_decomp {α β : Type*} (w : List α)
    (f : α → List β) :
    ∀ (P S : List β) (c : β), w.flatMap f = P ++ [c] ++ S →
      ∃ a pre1 suf1, w = pre1 ++ [a] ++ suf1 ∧
        ∃ pre2 suf2, f a = pre2 ++ [c] ++ suf2 ∧
          P = pre1.flatMap f ++ pre2 ∧ S = suf2 ++ suf1.flatMap f := by
  induction w with
  | nil => intro P S c h; simp at h
  | cons x xs ih =>
      intro P S c h
      simp only [List.flatMap_cons] at h
      by_cases hPlen : P.length < (f x).length
      · have hPtake : (f x ++ xs.flatMap f).take P.length = P := by
          rw [h]; simp
        rw [List.take_append_of_le_length hPlen.le] at hPtake
        have hfx : f x = P ++ (f x).drop P.length := by
          have := (List.take_append_drop P.length (f x)).symm
          rwa [hPtake] at this
        have hne : (f x).drop P.length ≠ [] := by
          intro hz
          have hlen := congrArg List.length hfx
          simp [hz] at hlen
          omega
        obtain ⟨t, tail, ht⟩ := List.exists_cons_of_ne_nil hne
        have hkey : (f x).drop P.length ++ xs.flatMap f = [c] ++ S := by
          have h2 : P ++ ((f x).drop P.length ++ xs.flatMap f) = P ++ ([c] ++ S) := by
            have := h
            rw [hfx] at this
            simpa [List.append_assoc] using this
          exact List.append_cancel_left h2
        rw [ht] at hkey
        simp only [List.cons_append] at hkey
        obtain ⟨htc, htS⟩ := List.cons.inj hkey
        exact ⟨x, [], xs, by simp, P, tail, by rw [hfx, ht, htc]; simp, by simp,
          htS.symm⟩
      · push_neg at hPlen
        have hPtake : (f x ++ xs.flatMap f).take (f x).length = f x := by simp
        have hPtake2 : (P ++ [c] ++ S).take (f x).length = f x := by
          rw [← h]; exact hPtake
        have hPfx : P.take (f x).length = f x := by
          rw [List.append_assoc] at hPtake2
          rwa [List.take_append_of_le_length hPlen] at hPtake2
        have hPeq : P = f x ++ P.drop (f x).length := by
          have := (List.take_append_drop (f x).length P).symm
          rwa [hPfx] at this
        have hxs : xs.flatMap f = P.drop (f x).length ++ [c] ++ S := by
          have h2 : f x ++ (P.drop (f x).length ++ [c] ++ S) = f x ++ xs.flatMap f := by
            conv_rhs => rw [h, hPeq]
            simp [List.append_assoc]
          exact List.append_cancel_left h2.symm
        obtain ⟨a, pre1, suf1, hw, pre2, suf2, hfa, hP', hS'⟩ :=
          ih (P.drop (f x).length) S c hxs
        refine ⟨a, x :: pre1, suf1, by rw [hw]; simp, pre2, suf2, hfa, ?_, hS'⟩
        rw [hPeq, hP']
        simp [List.flatMap_cons]

/-! ## Stage 8, built honestly: an independently specified target, proved
(not defined) to match the genuine occurrence-expansion dual.

`wordAddresses F p n` is specified directly from the actual occurrence
structure (`blockWord`, the emitted substitution) — completely independent
of any `dual` map. `vDualSubstitution` is the genuine one-step occurrence
expansion: a child address is the parent's `qAct`-image plus the Q-value of
the occurrence's own prefix, for an *actual* occurrence of the child's
letter inside the emitted substitution of the parent's letter (not `id`, not
an arbitrary choice of substitution image). The theorem connecting them
(`wordAddresses_eq_dual_iterate`) is proved by induction using the real
combinatorial fact `exists_decomp_of_flatMap_decomp` together with the
already-proven cocycle laws `qWord_append`/`qWord_substitute` — it is not a
tautology from how `translationSet` happens to be defined. -/

/-- One genuine occurrence-expansion step: a child address is the parent's
`qAct`-image plus the Q-value of the occurrence's own prefix, for an actual
occurrence of the child's letter inside the emitted substitution of the
parent's own letter. -/
def vDualSubstitution (F : SkewProductLaw) (p : F.Param)
    (X : Set (QCoord F p × Fin (F.alphabetLength p))) :
    Set (QCoord F p × Fin (F.alphabetLength p)) :=
  {q | ∃ x ∈ X, ∃ pre suf : List (Fin (F.alphabetLength p)),
    derivedSubstitution F p x.2 = pre ++ [q.2] ++ suf ∧
    q.1 = qAct F p x.1 + qWord pre}

theorem vDualSubstitution_singleton_predecessor
    (F : SkewProductLaw) (p : F.Param)
    (X : Set (QCoord F p × Fin (F.alphabetLength p)))
    {q : QCoord F p × Fin (F.alphabetLength p)}
    (hq : q ∈ vDualSubstitution F p X) :
    ∃ x ∈ X, q ∈ vDualSubstitution F p ({x} : Set _) := by
  rcases hq with ⟨x, hx, pre, suf, hword, hqcoord⟩
  refine ⟨x, hx, ?_⟩
  exact ⟨x, by simp, pre, suf, hword, hqcoord⟩

namespace DerivedAnchoredDescent

noncomputable def rank
    {V : Type*} (dual : Set V → Set V) (lower target : Set V)
    (hdepth : ∀ q, q ∈ target → ∃ n, q ∈ dual^[n] lower)
    (q : V) : ℕ :=
  by
    classical
    exact if hq : q ∈ target then Nat.find (hdepth q hq) else 0

noncomputable def certificate
    {V : Type*} (dual : Set V → Set V) (lower target : Set V)
    (hmono : Monotone dual)
    (hlower : lower ⊆ target)
    (hclosed : dual target ⊆ target)
    (hdepth : ∀ q, q ∈ target → ∃ n, q ∈ dual^[n] lower)
    (hiter : ∀ n, dual^[n] lower ⊆ target)
    (hsingleton : ∀ X q, q ∈ dual X →
      ∃ p, p ∈ X ∧ q ∈ dual ({p} : Set V)) :
    Foundations.ConditionFDescent.AnchoredCertificate V dual lower target where
  rank := rank dual lower target hdepth
  dual_mono := hmono
  lower_subset_target := hlower
  dual_target_subset := hclosed
  rank_zero_address := by
    classical
    intro q hq hz
    refine ⟨rank dual lower target hdepth q, ?_⟩
    simpa [rank, hq] using Nat.find_spec (hdepth q hq)
  predecessor := by
    classical
    intro q hq hpos
    have hqdepth := Nat.find_spec (hdepth q hq)
    have hrankdef : rank dual lower target hdepth q =
        Nat.find (hdepth q hq) := by
      unfold DerivedAnchoredDescent.rank
      rw [dif_pos hq]
    cases hN : rank dual lower target hdepth q with
    | zero => simp [hN] at hpos
    | succ m =>
        have hqdepth' := hqdepth
        rw [← hrankdef, hN] at hqdepth'
        have hqstep : q ∈ dual (dual^[m] lower) := by
          simpa [Function.iterate_succ_apply'] using hqdepth'
        obtain ⟨p, hp, hqp⟩ := hsingleton (dual^[m] lower) q hqstep
        have hprank : rank dual lower target hdepth p ≤ m := by
          have hptarget := hiter m hp
          simpa [rank, hptarget] using
            (Nat.find_min' (hdepth p hptarget) hp)
        refine ⟨p, hiter m hp, ?_, hqp⟩
        exact Nat.lt_succ_of_le hprank

end DerivedAnchoredDescent

/-- The base tile: every letter, at the zero address. -/
def vLowerFaces (F : SkewProductLaw) (p : F.Param) :
    Set (QCoord F p × Fin (F.alphabetLength p)) :=
  {q | q.1 = 0}

/-- The target, specified directly from the actual occurrence structure at
depth `n` — independent of `vDualSubstitution`. -/
def wordAddresses (F : SkewProductLaw) (p : F.Param) (n : ℕ) :
    Set (QCoord F p × Fin (F.alphabetLength p)) :=
  {q | ∃ a : Fin (F.alphabetLength p), ∃ pre suf,
    blockWord F p n a = pre ++ [q.2] ++ suf ∧ q.1 = qWord pre}

theorem wordAddresses_eq_dual_iterate (F : SkewProductLaw) (p : F.Param) :
    ∀ n, wordAddresses F p n = (vDualSubstitution F p)^[n] (vLowerFaces F p) := by
  intro n
  induction n with
  | zero =>
      ext q
      simp only [Function.iterate_zero, id_eq, vLowerFaces, wordAddresses,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, pre, suf, hdecomp, hq1⟩
        rw [blockWord_zero] at hdecomp
        rcases pre with _ | ⟨y, ys⟩
        · simp only [List.nil_append, List.cons_append, List.nil_append] at hdecomp
          have hq2 : q.2 = a := (List.cons.inj hdecomp).1.symm
          rw [hq1]; simp
        · exfalso
          have hlen := congrArg List.length hdecomp
          simp at hlen
      · intro hq1
        exact ⟨q.2, [], [], by rw [blockWord_zero]; simp, hq1⟩
  | succ n ih =>
      ext q
      rw [Function.iterate_succ_apply', ← ih]
      constructor
      · rintro ⟨a, Pre, Suf, hdecomp, hq1⟩
        rw [blockWord_succ] at hdecomp
        obtain ⟨b, pre1, suf1, hw, pre2, suf2, hfa, hP, hS⟩ :=
          exists_decomp_of_flatMap_decomp (blockWord F p n a)
            (derivedSubstitution F p) Pre Suf q.2 hdecomp
        refine ⟨(qWord pre1, b), ⟨a, pre1, suf1, hw, rfl⟩, pre2, suf2, hfa, ?_⟩
        rw [hq1, hP, qWord_append,
          show pre1.flatMap (derivedSubstitution F p) =
            substituteWord (derivedSubstitution F p) pre1 from rfl,
          qWord_substitute]
      · rintro ⟨x, ⟨a, pre1, suf1, hw, hx1⟩, pre2, suf2, hfa, hq1⟩
        refine ⟨a, pre1.flatMap (derivedSubstitution F p) ++ pre2,
          suf2 ++ suf1.flatMap (derivedSubstitution F p), ?_, ?_⟩
        · rw [blockWord_succ, hw]
          show (pre1 ++ [x.2] ++ suf1).flatMap (derivedSubstitution F p) =
            pre1.flatMap (derivedSubstitution F p) ++ pre2 ++ [q.2] ++
              (suf2 ++ suf1.flatMap (derivedSubstitution F p))
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          rw [hfa]
          simp [List.append_assoc]
        · rw [hq1, hx1, qWord_append,
            show pre1.flatMap (derivedSubstitution F p) =
              substituteWord (derivedSubstitution F p) pre1 from rfl,
            qWord_substitute]

theorem vDualSubstitution_monotone (F : SkewProductLaw) (p : F.Param) :
    Monotone (vDualSubstitution F p) := by
  intro X Y h q hq
  rcases hq with ⟨x, hx, pre, suf, hword, hqcoord⟩
  exact ⟨x, h hx, pre, suf, hword, hqcoord⟩

theorem vDualSubstitution_iUnion
    (F : SkewProductLaw) (p : F.Param)
    (X : ℕ → Set (QCoord F p × Fin (F.alphabetLength p))) :
    vDualSubstitution F p (⋃ n, X n) =
      ⋃ n, vDualSubstitution F p (X n) := by
  ext q
  constructor
  · rintro ⟨x, hx, pre, suf, hword, hqcoord⟩
    rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
    exact Set.mem_iUnion.mpr ⟨n, ⟨x, hxn, pre, suf, hword, hqcoord⟩⟩
  · intro hq
    rcases Set.mem_iUnion.mp hq with ⟨n, ⟨x, hxn, pre, suf, hword, hqcoord⟩⟩
    exact ⟨x, Set.mem_iUnion.mpr ⟨n, hxn⟩, pre, suf, hword, hqcoord⟩

theorem qFiniteAddressCoverage (F : SkewProductLaw) (p : F.Param) :
    Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      (vDualSubstitution F p) (vLowerFaces F p)
      (⋃ n, wordAddresses F p n) := by
  unfold Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
  exact Set.iUnion_congr (wordAddresses_eq_dual_iterate F p)

noncomputable def qOccurrenceAnchoredCertificate (F : SkewProductLaw)
    (p : F.Param) :
    Foundations.ConditionFDescent.AnchoredCertificate
      (QCoord F p × Fin (F.alphabetLength p))
      (vDualSubstitution F p) (vLowerFaces F p)
      (⋃ n, wordAddresses F p n) := by
  let dual := vDualSubstitution F p
  let lower := vLowerFaces F p
  let target := ⋃ n, wordAddresses F p n
  have hEq : target = ⋃ n, dual^[n] lower := by
    apply Set.iUnion_congr
    intro n
    exact wordAddresses_eq_dual_iterate F p n
  have hF := qFiniteAddressCoverage F p
  have hdepth : ∀ q, q ∈ target → ∃ n, q ∈ dual^[n] lower := by
    intro q hq
    rw [hEq] at hq
    exact Set.mem_iUnion.mp hq
  have hlower : lower ⊆ target := by
    rw [hEq]
    intro q hq
    exact Set.mem_iUnion.mpr ⟨0, by simpa using hq⟩
  have hiter : ∀ n, dual^[n] lower ⊆ target := by
    intro n q hq
    rw [hEq]
    exact Set.mem_iUnion.mpr ⟨n, hq⟩
  have hclosed : dual target ⊆ target := by
    intro q hq
    rw [hEq] at hq ⊢
    rw [show dual (⋃ n, dual^[n] lower) =
      ⋃ n, dual (dual^[n] lower) by
        exact vDualSubstitution_iUnion F p (fun n => dual^[n] lower)] at hq
    rcases Set.mem_iUnion.mp hq with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n + 1, by
      simpa [Function.iterate_succ_apply'] using hn⟩
  exact DerivedAnchoredDescent.certificate
    (dual := dual) (lower := lower) (target := target)
    (vDualSubstitution_monotone F p) hlower hclosed hdepth hiter
    (fun X q hq => vDualSubstitution_singleton_predecessor F p X hq)

/-! ## Unconditional computed Rauzy object

This is the concrete “here it is” output.  It uses only the emitted
occurrence forest and Q cocycle; it does not consume coincidence or geometric
realization premises.  Those premises are needed only for the separate
certificate-promotion interface below. -/

structure UniversalComputedRauzyTile
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) where
  dual : Set (QCoord (S.at o l) p × Fin ((S.at o l).alphabetLength p)) →
    Set (QCoord (S.at o l) p × Fin ((S.at o l).alphabetLength p))
  lowerFaces : Set (QCoord (S.at o l) p × Fin ((S.at o l).alphabetLength p))
  translationSet : Set (QCoord (S.at o l) p × Fin ((S.at o l).alphabetLength p))
  coverage : Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
    dual lowerFaces translationSet

def universalComputedRauzyTile.of
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    UniversalComputedRauzyTile S o l p where
  dual := vDualSubstitution (S.at o l) p
  lowerFaces := vLowerFaces (S.at o l) p
  translationSet := ⋃ n, wordAddresses (S.at o l) p n
  coverage := qFiniteAddressCoverage (S.at o l) p

structure UniversalComputedParameterOutput
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) where
  source : UniversalQConstructorOutput S o l p
  tile : UniversalComputedRauzyTile S o l p

def universalComputedParameterOutput
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    UniversalComputedParameterOutput S o l p where
  source := universalSourceConstructor S o l p
  tile := universalComputedRauzyTile.of S o l p

def universalRauzyWindow
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) (depth : ℕ) :
    List (QCoord (S.at o l) p × Fin ((S.at o l).alphabetLength p)) :=
  (List.range depth).flatMap fun n =>
    (momentEdges (S.at o l) p n).map fun e => (e.qDigit, e.target)

def universalNormalizedRauzyWindow
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) (depth : ℕ) :
    List (QCoord (S.at o l) p × Fin ((S.at o l).alphabetLength p)) :=
  (List.range depth).flatMap fun n =>
    (normalizedMomentEdges (S.at o l) p n).map fun e =>
      (e.qDigit, e.target)

theorem universalComputedParameterOutput_target
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    (universalComputedParameterOutput S o l p).tile.translationSet =
      ⋃ n, wordAddresses (S.at o l) p n := rfl

theorem universalComputedParameterOutput_reachable
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    (universalComputedParameterOutput S o l p).tile.translationSet =
      ⋃ n, (vDualSubstitution (S.at o l) p)^[n]
        (vLowerFaces (S.at o l) p) := by
  exact qFiniteAddressCoverage (S.at o l) p

/-! ## Semantic certificate of the executable constructor

This second artifact is produced from the executable constructor.  It proves
that the emitted source and tile objects are the intended machine objects; it
is not an input to `universalSourceConstructor`. -/
structure UniversalConstructorSemanticCertificate
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) where
  source : UniversalQConstructorOutput S o l p
  computed : UniversalComputedParameterOutput S o l p
  source_eq : source = universalSourceConstructor S o l p
  computed_eq : computed = universalComputedParameterOutput S o l p
  source_coverage : ∀ q : ExactScalarState (S.basis o l p),
    Nonempty (QApproximationTower S o l p q)
  prefix_cocycle : ∀ (q : ExactScalarState (S.basis o l p))
    (k : ℕ) (hk : k <
      (universalNormalizedSourceWord S o l p q).length),
    qPrefixValue (S.normalizer o l p)
        ((universalNormalizedSourceWord S o l p q).take (k + 1)) =
      qPrefixValue (S.normalizer o l p)
        ((universalNormalizedSourceWord S o l p q).take k) +
      rationalBetaPowMul (S.basis o l p) k
        ((S.normalizer o l p).digit
          ((universalNormalizedSourceWord S o l p q).get ⟨k, hk⟩))
  finite_coherence : ∀ (q : ExactScalarState (S.basis o l p))
    (m n : ℕ) (h : m + 1 ∣ n + 1),
    ((universalQMixedApproximationTower S o l p q n).finite).map
        (fun v => fun a => qResidueProjection h (v a)) =
      (universalQMixedApproximationTower S o l p q m).finite
  tile_target : computed.tile.translationSet =
    ⋃ n, wordAddresses (S.at o l) p n
  tile_reachable : computed.tile.translationSet =
    ⋃ n, (vDualSubstitution (S.at o l) p)^[n]
      (vLowerFaces (S.at o l) p)

def universalConstructorSemanticCertificate
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) :
    UniversalConstructorSemanticCertificate S o l p where
  source := universalSourceConstructor S o l p
  computed := universalComputedParameterOutput S o l p
  source_eq := rfl
  computed_eq := rfl
  source_coverage := fun q =>
    ⟨(universalSourceConstructor S o l p).approximation q⟩
  prefix_cocycle := fun q k hk =>
    exactPrefix_cocycle (S.normalizer o l p)
      (universalNormalizedSourceWord S o l p q) k hk
  finite_coherence := fun q m n h =>
    universalQMixedApproximationTower_finite_coherent S o l p q m n h
  tile_target := rfl
  tile_reachable := universalComputedParameterOutput_reachable S o l p

open Foundations.WordSubstitution
open Foundations.RootIsolation
open Foundations.NumberTheory.PerronQBeta
open Foundations.Spectral

theorem lambda_gt_one_of_column_expansion
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {σ : Substitution A} {v : A → ℝ} {lam : ℝ}
    (hcol : ∀ j, 1 < ∑ i, ((incidenceMatrix σ i j : ℝ)))
    (hv : ∀ i, 0 < v i)
    (heig : ∀ j, ∑ i, ((incidenceMatrix σ i j : ℝ)) * v i = lam * v j) :
    1 < lam := by
  classical
  obtain ⟨j₀, hj₀, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset A) v Finset.univ_nonempty
  have hv₀ : 0 < v j₀ := hv j₀
  have hle : ∀ i, v j₀ ≤ v i := by
    intro i
    exact hmin i (Finset.mem_univ i)
  have hterm : ∀ i, ((incidenceMatrix σ i j₀ : ℝ)) * v j₀ ≤
      ((incidenceMatrix σ i j₀ : ℝ)) * v i := by
    intro i
    exact mul_le_mul_of_nonneg_left (hle i) (by positivity)
  have hsum_le :
      (∑ i, ((incidenceMatrix σ i j₀ : ℝ)) * v j₀) ≤
        ∑ i, ((incidenceMatrix σ i j₀ : ℝ)) * v i :=
    Finset.sum_le_sum fun i _ => hterm i
  have hsum_factor :
      ∑ i, ((incidenceMatrix σ i j₀ : ℝ)) * v j₀ =
        v j₀ * ∑ i, ((incidenceMatrix σ i j₀ : ℝ)) := by
    calc
      ∑ i, ((incidenceMatrix σ i j₀ : ℝ)) * v j₀ =
          ∑ i, v j₀ * ((incidenceMatrix σ i j₀ : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = v j₀ * ∑ i, ((incidenceMatrix σ i j₀ : ℝ)) := by
            rw [Finset.mul_sum]
  have hstrict : v j₀ < ∑ i, ((incidenceMatrix σ i j₀ : ℝ)) * v i := by
    have hc := hcol j₀
    have hbase : v j₀ < v j₀ * ∑ i, ((incidenceMatrix σ i j₀ : ℝ)) := by
      nlinarith
    have htrans : v j₀ * ∑ i, ((incidenceMatrix σ i j₀ : ℝ)) ≤
        ∑ i, ((incidenceMatrix σ i j₀ : ℝ)) * v i := by
      rw [← hsum_factor]
      exact hsum_le
    exact lt_of_lt_of_le hbase htrans
  rw [heig j₀] at hstrict
  nlinarith

theorem incidence_column_sum_real
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (b : A) :
    ∑ a, ((incidenceMatrix σ a b : ℕ) : ℝ) = (σ b).length := by
  classical
  let w := σ b
  have hsumNat :
      ∑ a : A, incidenceMatrix σ a b = w.length := by
    have hsubset : w.toFinset ⊆ (Finset.univ : Finset A) :=
      Finset.subset_univ _
    have hsum := Finset.sum_subset hsubset (fun a _ ha =>
      List.count_eq_zero_of_not_mem (by
        intro hamem
        exact ha (List.mem_toFinset.mpr hamem)))
    have hsum :
        (∑ a : A, w.count a) = w.toFinset.sum (fun a => w.count a) := by
      symm
      apply Finset.sum_subset hsubset
      intro a _ ha
      exact List.count_eq_zero_of_not_mem (by
        intro hamem
        exact ha (List.mem_toFinset.mpr hamem))
    calc
      ∑ a : A, incidenceMatrix σ a b = ∑ a : A, w.count a := by rfl
      _ = w.toFinset.sum (fun a => w.count a) := hsum
      _ = w.length := by simpa using List.sum_toFinset_count_eq_length w
  exact_mod_cast hsumNat

theorem incidence_power_cast
    {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℕ) (k : ℕ) (i j : A) :
    ((M.map (fun n : ℕ => (n : ℝ))) ^ k) i j =
      ((M ^ k) i j : ℝ) := by
  induction k generalizing i j with
  | zero =>
      simp [pow_zero, Matrix.one_apply]
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
      calc
        _ = ∑ x, ((M ^ k) i x : ℝ) * (M x j : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [ih i x]
          simp
        _ = ((∑ x, (M ^ k) i x * M x j : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [Nat.cast_mul]

theorem incidence_power_castQ
    {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℕ) (k : ℕ) (i j : A) :
    ((M.map (fun n : ℕ => (n : ℚ))) ^ k) i j =
      ((M ^ k) i j : ℚ) := by
  induction k generalizing i j with
  | zero =>
      simp [pow_zero, Matrix.one_apply]
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply]
      calc
        _ = ∑ x, ((M ^ k) i x : ℚ) * (M x j : ℚ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [ih i x]
          simp
        _ = ((∑ x, (M ^ k) i x * M x j : ℕ) : ℚ) := by
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [Nat.cast_mul]

noncomputable def polynomialOfLowCoeffs : List ℚ → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polynomialOfLowCoeffs cs

noncomputable def qBetaRelationPolynomial {n : ℕ} (R : Foundations.NumberTheory.PerronQBeta.Ring n) :
    Polynomial ℚ :=
  polynomialOfLowCoeffs
    ((List.finRange (n + 1)).map fun i => (R.charpoly i : ℚ))

noncomputable def qbetaElemPolynomial {n : ℕ}
    (x : Foundations.NumberTheory.PerronQBeta.Elem n) : Polynomial ℚ :=
  polynomialOfLowCoeffs ((List.finRange n).map x)

noncomputable def qbetaVectorPolynomial {n : ℕ}
    (v : Fin n → Foundations.NumberTheory.PerronQBeta.Elem n) (a : Fin n) : Polynomial ℚ :=
  qbetaElemPolynomial (v a)

noncomputable def incidenceCharpolyPolynomial {n : ℕ}
    (σ : Substitution (Fin n)) : Polynomial ℚ :=
  Matrix.charpoly ((incidenceMatrix σ).map (fun z : ℕ => (z : ℚ)))

structure IncidenceQBetaCompatibility {n : ℕ}
    (σ : Substitution (Fin n)) where
  ring : Foundations.NumberTheory.PerronQBeta.Ring n
  charpoly_eq : qBetaRelationPolynomial ring =
    incidenceCharpolyPolynomial σ

def IncidenceQBetaCompatibility.rightCramer {n : ℕ}
    {σ : Substitution (Fin n)}
    (C : IncidenceQBetaCompatibility σ)
    (hn : 2 ≤ n) : Option (Fin n → Foundations.NumberTheory.PerronQBeta.Elem n) :=
  Foundations.NumberTheory.PerronQBeta.substitutionRightCramer C.ring σ hn

def IncidenceQBetaCompatibility.leftCramer {n : ℕ}
    {σ : Substitution (Fin n)}
    (C : IncidenceQBetaCompatibility σ)
    (hn : 2 ≤ n) : Option (Fin n → Foundations.NumberTheory.PerronQBeta.Elem n) :=
  Foundations.NumberTheory.PerronQBeta.substitutionLeftCramer C.ring σ hn

/-! The canonical spectral selector.  The root is not an arbitrary positive
eigenvalue: it is the largest real root above one of the incidence determinant.
The eigenvectors are then fixed columns of the adjugate, with no minor search
or witness choice. -/

def incidenceRealMatrix
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) : Matrix A A ℝ :=
  (incidenceMatrix σ).map (fun n : ℕ => (n : ℝ))

def perronShiftMatrix
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (lam : ℝ) : Matrix A A ℝ :=
  lam • (1 : Matrix A A ℝ) - incidenceRealMatrix σ

noncomputable def canonicalPerronRoot
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) : ℝ :=
  sSup {x : ℝ |
    1 < x ∧ (incidenceRealMatrix σ).charpoly.eval x = 0}

structure CanonicalPerronRootCertificate
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) where
  lam_gt_one : 1 < canonicalPerronRoot σ
  determinant_zero :
    (perronShiftMatrix σ (canonicalPerronRoot σ)).det = 0

noncomputable def CanonicalPerronRootCertificate.lam
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} (_C : CanonicalPerronRootCertificate σ) : ℝ :=
  canonicalPerronRoot σ

theorem incidence_roots_bddAbove
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) :
    BddAbove {x : ℝ |
      1 < x ∧ (incidenceRealMatrix σ).charpoly.eval x = 0} := by
  obtain ⟨bound, hbound⟩ := Polynomial.exists_max_root
    (incidenceRealMatrix σ).charpoly
    (Matrix.charpoly_monic (incidenceRealMatrix σ)).ne_zero
  refine ⟨bound, ?_⟩
  intro x hx
  apply hbound x
  exact hx.2

theorem CanonicalPerronRootCertificate.lam_eq_canonical
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} (C : CanonicalPerronRootCertificate σ) :
    canonicalPerronRoot σ = C.lam := rfl

theorem CanonicalPerronRootCertificate.largest_root
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} (C : CanonicalPerronRootCertificate σ)
    {μ : ℝ} (hμ : 1 < μ)
    (hroot : (perronShiftMatrix σ μ).det = 0) :
    μ ≤ C.lam := by
  have hscalar : ∀ x : ℝ,
      Matrix.scalar A x = x • (1 : Matrix A A ℝ) := by
    intro x
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar, h]
  apply le_csSup (incidence_roots_bddAbove σ)
  refine ⟨hμ, ?_⟩
  have hdet : (Matrix.scalar A μ - incidenceRealMatrix σ).det = 0 := by
    rw [hscalar μ]
    exact hroot
  exact (Matrix.eval_charpoly (incidenceRealMatrix σ) μ).symm ▸ hdet

theorem CanonicalPerronRootCertificate.of_root
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A}
    (hroot : ∃ lam : ℝ, 1 < lam ∧
      (perronShiftMatrix σ lam).det = 0) :
    CanonicalPerronRootCertificate σ := by
  let S : Set ℝ := {x : ℝ |
    1 < x ∧ (incidenceRealMatrix σ).charpoly.eval x = 0}
  have hfinite : S.Finite := by
    apply Polynomial.finite_setOfPred_isRoot
      (Matrix.charpoly_monic (incidenceRealMatrix σ)).ne_zero |>.subset
    intro x hx
    exact hx.2
  obtain ⟨lam, hlam, hdet⟩ := hroot
  have hscalar : ∀ x : ℝ,
      Matrix.scalar A x = x • (1 : Matrix A A ℝ) := by
    intro x
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar, h]
  have hmem : lam ∈ S := by
    refine ⟨hlam, ?_⟩
    have hdet' : (Matrix.scalar A lam - incidenceRealMatrix σ).det = 0 := by
      rw [hscalar lam]
      exact hdet
    exact (Matrix.eval_charpoly (incidenceRealMatrix σ) lam).symm ▸ hdet'
  have hne : S.Nonempty := ⟨lam, hmem⟩
  have hgreat : IsGreatest S (sSup S) :=
    hfinite.isCompact.isGreatest_sSup hne
  refine { lam_gt_one := hgreat.1.1, determinant_zero := ?_ }
  have hroot_eval :
      (incidenceRealMatrix σ).charpoly.eval (sSup S) = 0 :=
    hgreat.1.2
  have hdet' :
      (Matrix.scalar A (sSup S) - incidenceRealMatrix σ).det = 0 := by
    exact Matrix.eval_charpoly (incidenceRealMatrix σ) (sSup S) ▸ hroot_eval
  rw [hscalar (sSup S)] at hdet'
  exact hdet'

/-- Any genuine Perron datum supplies a root above one of the incidence
determinant, hence a canonical-root certificate. -/
theorem CanonicalPerronRootCertificate.ofPerronData
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} (P : PerronData σ) :
    CanonicalPerronRootCertificate σ := by
  apply CanonicalPerronRootCertificate.of_root
  refine ⟨P.lam, P.lam_gt_one, ?_⟩
  have hmul : (incidenceRealMatrix σ).mulVec P.omega = P.lam • P.omega := by
    funext i
    simpa [incidenceRealMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] using P.eigen_omega i
  have hne : P.omega ≠ 0 := by
    have hneuniv : (Finset.univ : Finset A).Nonempty := by
      by_contra h
      have hu := P.omega_unit
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hu
      simp at hu
    letI : Nonempty A := ⟨Classical.choose hneuniv⟩
    intro h
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    have ha := P.omega_pos a
    rw [h] at ha
    simp at ha
  apply (Matrix.exists_mulVec_eq_zero_iff).mp
  refine ⟨P.omega, hne, ?_⟩
  rw [perronShiftMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hmul, sub_self]

def canonicalRightRawMatrix
    {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (lam : ℝ) (j : A) : A → ℝ :=
  Matrix.mulVec (Matrix.adjugate (lam • (1 : Matrix A A ℝ) - M))
    (Pi.single j 1)

def canonicalRightRaw
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (lam : ℝ) (j : A) : A → ℝ :=
  canonicalRightRawMatrix (incidenceRealMatrix σ) lam j

def canonicalLeftRawMatrix
    {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (lam : ℝ) (j : A) : A → ℝ :=
  canonicalRightRawMatrix M.transpose lam j

def canonicalLeftRaw
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (lam : ℝ) (j : A) : A → ℝ :=
  canonicalLeftRawMatrix (incidenceRealMatrix σ) lam j

theorem canonicalRightRawMatrix_eigen
    {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (lam : ℝ) (j : A)
    (hroot : (lam • (1 : Matrix A A ℝ) - M).det = 0) :
    ∀ i, ∑ k, M i k * canonicalRightRawMatrix M lam j k =
      lam * canonicalRightRawMatrix M lam j i := by
  intro i
  let H : Matrix A A ℝ := lam • (1 : Matrix A A ℝ) - M
  have hrootH : H.det = 0 := by simpa [H] using hroot
  have hmul := Matrix.mul_adjugate H
  have hshift : H.mulVec (canonicalRightRawMatrix M lam j) = 0 := by
    rw [show canonicalRightRawMatrix M lam j =
      (Matrix.adjugate H).mulVec (Pi.single j 1) by rfl]
    rw [Matrix.mulVec_mulVec, hmul, hrootH]
    rw [zero_smul]
    funext k
    simp [Matrix.mulVec, dotProduct]
  have hi := congrFun hshift i
  simp only [Matrix.mulVec, dotProduct, H, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply] at hi
  simp only [Finset.sum_sub_distrib, sub_mul, Finset.sum_mul,
    Finset.mul_sum] at hi
  simp_all
  linarith

theorem canonicalRightRaw_eigen
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (lam : ℝ) (j : A)
    (hroot : (perronShiftMatrix σ lam).det = 0) :
    ∀ i, ∑ k, (incidenceMatrix σ i k : ℝ) * canonicalRightRaw σ lam j k =
      lam * canonicalRightRaw σ lam j i := by
  have h := canonicalRightRawMatrix_eigen (incidenceRealMatrix σ) lam j
    (by simpa [perronShiftMatrix] using hroot)
  simpa [canonicalRightRaw, incidenceRealMatrix] using h

theorem canonicalLeftRaw_eigen
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (lam : ℝ) (j : A)
    (hroot : (perronShiftMatrix σ lam).det = 0) :
    ∀ i, ∑ k, (incidenceMatrix σ k i : ℝ) * canonicalLeftRaw σ lam j k =
      lam * canonicalLeftRaw σ lam j i := by
  have h := canonicalRightRawMatrix_eigen (incidenceRealMatrix σ).transpose lam j
    (by
      calc
        (lam • (1 : Matrix A A ℝ) - (incidenceRealMatrix σ).transpose).det =
            ((lam • (1 : Matrix A A ℝ) - (incidenceRealMatrix σ).transpose).transpose).det := by
              rw [Matrix.det_transpose]
        _ = (perronShiftMatrix σ lam).det := by
              simp [perronShiftMatrix, Matrix.transpose_sub,
                Matrix.transpose_smul, Matrix.transpose_one]
        _ = 0 := hroot)
  simpa [canonicalLeftRaw, canonicalLeftRawMatrix, incidenceRealMatrix,
    Matrix.transpose_apply] using h

/-! The same selector before any real embedding.  These are polynomial vectors
over `ℚ[X]`; the real vectors above are their evaluation at the canonical
Perron root. -/

noncomputable def incidencePolynomialMatrix
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) : Matrix A A (Polynomial ℚ) :=
  (Polynomial.X : Polynomial ℚ) • (1 : Matrix A A (Polynomial ℚ)) -
    (incidenceMatrix σ).map (fun n : ℕ => Polynomial.C (n : ℚ))

noncomputable def canonicalPolynomialRightRaw
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (j : A) : A → Polynomial ℚ :=
  Matrix.mulVec (Matrix.adjugate (incidencePolynomialMatrix σ))
    (Pi.single j 1)

noncomputable def canonicalPolynomialLeftRaw
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (j : A) : A → Polynomial ℚ :=
  Matrix.mulVec (Matrix.adjugate (incidencePolynomialMatrix σ).transpose)
    (Pi.single j 1)

/-! Executable Q-polynomial version of the same adjugate selector.  This is
the transported Cramer/adjugate arithmetic: no real embedding and no matrix
eigenvector search occur in these definitions. -/

def polyQZero : PolyQ := ⟨[]⟩
def polyQOne : PolyQ := ⟨[1]⟩

def polyQMatrixMinor (M : List (List PolyQ))
    (row col : ℕ) : List (List PolyQ) :=
  (M.eraseIdx row).map (fun r => r.eraseIdx col)

def polyQDetFuel : ℕ → List (List PolyQ) → PolyQ
  | 0, _ => polyQZero
  | fuel + 1, [] => polyQOne
  | fuel + 1, row :: rows =>
      if row.isEmpty then polyQZero
      else
        (List.range row.length).foldl (fun acc col =>
          let sign : ℚ := if (col + 0) % 2 = 0 then 1 else -1
          let entry := row.getD col polyQZero
          let term := PolyQ.scale
            (PolyQ.mul entry (polyQDetFuel fuel
              (polyQMatrixMinor (row :: rows) 0 col))) sign
          PolyQ.add acc term) polyQZero

def polyQDet (M : List (List PolyQ)) : PolyQ :=
  polyQDetFuel (M.length + 1) M

def polyQAdjugateColumn (M : List (List PolyQ)) (j : ℕ) : List PolyQ :=
  (List.range M.length).map (fun i =>
    let sign : ℚ := if (i + j) % 2 = 0 then 1 else -1
    PolyQ.scale (polyQDet (polyQMatrixMinor M j i)) sign)

def polyQShiftEntry (n : ℕ)
    (σ : Substitution (Fin n)) (i j : Fin n) : PolyQ :=
  if i = j then
    ⟨[-(incidenceMatrix σ i j : ℚ), 1]⟩
  else
    ⟨[-(incidenceMatrix σ i j : ℚ)]⟩

def polyQShiftMatrix (n : ℕ)
    (σ : Substitution (Fin n)) : List (List PolyQ) :=
  (List.finRange n).map (fun i =>
    (List.finRange n).map fun j => polyQShiftEntry n σ i j)

theorem polyQShiftEntry_toPolynomial
    {n : ℕ} (σ : Substitution (Fin n)) (i j : Fin n) :
    (polyQShiftEntry n σ i j).toPolynomial =
      (incidencePolynomialMatrix σ) i j := by
  by_cases hij : i = j
  · subst j
    simp [polyQShiftEntry, incidencePolynomialMatrix,
      Foundations.RootIsolation.PolyQ.toPolynomial,
      Foundations.RootIsolation.PolyQ.normalize]
    ring
  · simp [polyQShiftEntry, incidencePolynomialMatrix, hij,
      Foundations.RootIsolation.PolyQ.toPolynomial,
      Foundations.RootIsolation.PolyQ.normalize]
    by_cases hcount : List.count i (σ j) = 0
    · simp [hcount, Foundations.RootIsolation.PolyQ.toPolynomial,
        Foundations.RootIsolation.PolyQ.normalize]
    · simp [hcount, Foundations.RootIsolation.PolyQ.toPolynomial,
        Foundations.RootIsolation.PolyQ.normalize]

theorem polyQScale_toPolynomial
    (p : PolyQ) (c : ℚ) :
    (p.scale c).toPolynomial = Polynomial.C c * p.toPolynomial := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  rw [← PolyQ.eval_eq_toPolynomial_eval (p.scale c) x,
    ← PolyQ.eval_eq_toPolynomial_eval p x]
  exact PolyQ.eval_scale p c x

def canonicalPolynomialRightRawQ
    {n : ℕ} (σ : Substitution (Fin n)) (j : Fin n) : List PolyQ :=
  polyQAdjugateColumn (polyQShiftMatrix n σ) j.val

/-- Transpose of a square list-of-lists matrix. `.map List.reverse |>.reverse`
(the previous implementation of the transpose step below) is a 180° rotation
of the matrix, `M'[i][j] = M[n-1-i][n-1-j]`, not the transpose
`M'[i][j] = M[j][i]` -- for any non-persymmetric matrix (in particular, for
every companion matrix with `n ≥ 2`) these are different matrices, and the
adjugate columns computed from the wrong one are not eigenvectors of
anything. This is the actual transpose. -/
def squareTranspose {α : Type*} (default : α) (M : List (List α)) :
    List (List α) :=
  (List.range M.length).map (fun j =>
    (List.range M.length).map (fun i => (M.getD i []).getD j default))

def canonicalPolynomialLeftRawQ
    {n : ℕ} (σ : Substitution (Fin n)) (j : Fin n) : List PolyQ :=
  polyQAdjugateColumn (squareTranspose PolyQ.zero (polyQShiftMatrix n σ)) j.val

/-! Closed companion-law Perron columns.  These are the Q-native forms exposed
by the constructor rows. The right column is the constant-coefficient ladder
followed by the residual relation polynomial. The left column is **not** the
monomial ladder `X^i` (that claim was simply wrong -- it satisfies no
eigenvector identity of the incidence matrix for any `n ≥ 2`, confirmed by
direct numeric counterexample against `sigma_letters_omega_dual_sum`). The
correct closed form is the synthetic-division ladder for the companion
matrix's left eigenvector: `L(0) = 1`, `L(j+1) = X·L(j) - rel(n-1-j)`. -/
def companionPerronRightRawQ (rel : List ℤ) : List PolyQ :=
  let n := rel.length
  (List.range n).map fun i =>
    if i + 1 < n then
      PolyQ.scale (PolyQ.shift polyQOne (n - 2 - i))
        (rel.getD 0 0 : ℚ)
    else
      (List.range (n - 1)).foldl
        (fun acc j =>
          PolyQ.sub acc
            (PolyQ.scale (PolyQ.shift polyQOne j)
              (rel.getD (j + 1) 0 : ℚ)))
        (PolyQ.shift polyQOne (n - 1))

def companionPerronLeftLadder (rel : List ℤ) : ℕ → PolyQ
  | 0 => polyQOne
  | j + 1 =>
    PolyQ.sub (PolyQ.shift (companionPerronLeftLadder rel j) 1)
      (PolyQ.scale polyQOne (rel.getD (rel.length - 1 - j) 0 : ℚ))

def companionPerronLeftRawQ (rel : List ℤ) : List PolyQ :=
  (List.range rel.length).map (companionPerronLeftLadder rel)

noncomputable def evalPolynomialVector
    {A : Type*} [Fintype A] [DecidableEq A]
    (v : A → Polynomial ℚ) (x : ℝ) : A → ℝ :=
  fun a => Polynomial.eval₂ (algebraMap ℚ ℝ) x (v a)

structure CanonicalPerronQSignCertificate
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} (C : CanonicalPerronRootCertificate σ)
    (j : A) where
  right_positive : ∀ a,
    Foundations.RootIsolation.PolynomialSturmZeroFreeIntervalCertificate
      (canonicalPolynomialRightRaw σ j a)
  right_beta_mem : ∀ a,
    (right_positive a).lower ≤ C.lam ∧ C.lam ≤ (right_positive a).upper
  right_lower_positive : ∀ a,
    0 < ((canonicalPolynomialRightRaw σ j a).map
      (algebraMap ℚ ℝ)).eval (right_positive a).lower
  left_positive : ∀ a,
    Foundations.RootIsolation.PolynomialSturmZeroFreeIntervalCertificate
      (canonicalPolynomialLeftRaw σ j a)
  left_beta_mem : ∀ a,
    (left_positive a).lower ≤ C.lam ∧ C.lam ≤ (left_positive a).upper
  left_lower_positive : ∀ a,
    0 < ((canonicalPolynomialLeftRaw σ j a).map
      (algebraMap ℚ ℝ)).eval (left_positive a).lower

theorem canonicalPolynomialRightRaw_eval
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (lam : ℝ) (j : A) :
    evalPolynomialVector (canonicalPolynomialRightRaw σ j) lam =
      canonicalRightRaw σ lam j := by
  funext i
  let φ : Polynomial ℚ →+* ℝ := Polynomial.eval₂RingHom
    (algebraMap ℚ ℝ) lam
  have hmat : φ.mapMatrix (incidencePolynomialMatrix σ) =
      perronShiftMatrix σ lam := by
    ext a b
    by_cases h : a = b
    · subst h
      simp [φ, incidencePolynomialMatrix, perronShiftMatrix,
        incidenceRealMatrix, Matrix.map_apply]
    · simp [φ, incidencePolynomialMatrix, perronShiftMatrix,
        incidenceRealMatrix, Matrix.map_apply, h]
  have hadj : φ.mapMatrix (Matrix.adjugate (incidencePolynomialMatrix σ)) =
      Matrix.adjugate (perronShiftMatrix σ lam) := by
    rw [RingHom.map_adjugate, hmat]
  change φ ((Matrix.adjugate (incidencePolynomialMatrix σ)).mulVec
    (Pi.single j 1) i) = _
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hadj_apply : ∀ a b,
      φ ((Matrix.adjugate (incidencePolynomialMatrix σ)) a b) =
        (Matrix.adjugate (perronShiftMatrix σ lam)) a b := by
    intro a b
    exact congrArg (fun N => N a b) hadj
  simp_rw [hadj_apply]
  simp [canonicalRightRaw, canonicalRightRawMatrix, Matrix.mulVec,
    Pi.single_apply, perronShiftMatrix]

theorem canonicalPolynomialLeftRaw_eval
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (lam : ℝ) (j : A) :
    evalPolynomialVector (canonicalPolynomialLeftRaw σ j) lam =
      canonicalLeftRaw σ lam j := by
  funext i
  let φ : Polynomial ℚ →+* ℝ := Polynomial.eval₂RingHom
    (algebraMap ℚ ℝ) lam
  have hmat : φ.mapMatrix (incidencePolynomialMatrix σ) =
      perronShiftMatrix σ lam := by
    ext a b
    by_cases h : a = b
    · subst h
      simp [φ, incidencePolynomialMatrix, perronShiftMatrix,
        incidenceRealMatrix, Matrix.map_apply]
    · simp [φ, incidencePolynomialMatrix, perronShiftMatrix,
        incidenceRealMatrix, Matrix.map_apply, h]
  have hadj : φ.mapMatrix (Matrix.adjugate (incidencePolynomialMatrix σ).transpose) =
      Matrix.adjugate (perronShiftMatrix σ lam).transpose := by
    have htranspose :
        φ.mapMatrix (incidencePolynomialMatrix σ).transpose =
          (perronShiftMatrix σ lam).transpose := by
      ext a b
      simpa [Matrix.transpose_apply, RingHom.mapMatrix_apply] using
        congrArg (fun N => N b a) hmat
    rw [RingHom.map_adjugate, htranspose]
  change φ ((Matrix.adjugate (incidencePolynomialMatrix σ).transpose).mulVec
    (Pi.single j 1) i) = _
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hadj_apply : ∀ a b,
      φ ((Matrix.adjugate (incidencePolynomialMatrix σ).transpose) a b) =
        (Matrix.adjugate (perronShiftMatrix σ lam).transpose) a b := by
    intro a b
    exact congrArg (fun N => N a b) hadj
  simp_rw [hadj_apply]
  have hshift : (perronShiftMatrix σ lam).transpose =
      lam • (1 : Matrix A A ℝ) - (incidenceRealMatrix σ).transpose := by
    simp [perronShiftMatrix, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one]
  rw [hshift]
  simp [canonicalLeftRaw, canonicalLeftRawMatrix, canonicalRightRawMatrix,
    Matrix.mulVec, Pi.single_apply]

/-! A Perron input is not an opaque `∃ k` search.  The executable layer can
record one finite reachability window, together with the exact positive matrix
powers that witness every ordered pair.  The semantic layer only forgets the
upper bound; it does not invent a path. -/

structure BoundedReachabilityCertificate
    {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) where
  bound : ℕ
  witness : A → A → Fin (bound + 1)
  positive : ∀ i j,
    0 < ((incidenceMatrix σ) ^ (witness i j).val) i j

theorem BoundedReachabilityCertificate.connectivity
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} (C : BoundedReachabilityCertificate σ) :
    ∀ i j, ∃ k, 0 <
      (((incidenceMatrix σ).map (fun n : ℕ => (n : ℝ))) ^ k) i j := by
  intro i j
  refine ⟨(C.witness i j).val, ?_⟩
  rw [incidence_power_cast]
  exact_mod_cast C.positive i j

/-! A constructor may provide canonical graph paths directly.  This is the
search-free route: the witness bound is the maximum path length, and matrix
positivity is obtained from the path theorem rather than from `Classical.choose`
or a finite scan. -/
def BoundedReachabilityCertificate.ofPath
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A}
    (path : ∀ i j,
      @Quiver.Path A
        (Matrix.toQuiver ((incidenceMatrix σ).map (fun n : ℕ => (n : ℚ)))) i j)
    (bound : ℕ)
    (hbound : ∀ i j,
      @Quiver.Path.length A
        (Matrix.toQuiver ((incidenceMatrix σ).map (fun n : ℕ => (n : ℚ)))) i j
        (path i j) ≤ bound) :
    BoundedReachabilityCertificate σ := by
  let M : Matrix A A ℚ :=
    (incidenceMatrix σ).map (fun n : ℕ => (n : ℚ))
  have hnonneg : ∀ i j, 0 ≤ M i j := by
    intro i j
    change 0 ≤ ((incidenceMatrix σ i j : ℕ) : ℚ)
    exact_mod_cast (Nat.zero_le (incidenceMatrix σ i j))
  letI : Quiver A := Matrix.toQuiver M
  refine
    { bound := bound
      witness := fun i j =>
        ⟨@Quiver.Path.length A (Matrix.toQuiver M) i j (path i j), by
          simpa [M] using hbound i j⟩
      positive := ?_ }
  intro i j
  let k := @Quiver.Path.length A (Matrix.toQuiver M) i j (path i j)
  have hpath : 0 < (M ^ k) i j := by
    have hp :=
      (Matrix.pow_apply_pos_iff_nonempty_path (A := M) hnonneg
        k i j).2
        ⟨path i j, rfl⟩
    exact hp
  change 0 < ((((incidenceMatrix σ).map (fun n : ℕ => (n : ℚ))) ^ k) i j) at hpath
  rw [incidence_power_castQ] at hpath
  exact_mod_cast hpath

/-! Closed reachability index for the companion path convention used by the
constructor: matrix rows are path sources and columns are path targets. -/
def companionReachabilityIndex (n : ℕ)
    (i j : Fin n) : ℕ :=
  if i = j then 0 else if j < i then i.val - j.val else n - j.val + i.val

theorem companionReachabilityIndex_lt
    {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    companionReachabilityIndex n i j < n := by
  unfold companionReachabilityIndex
  by_cases hij : i = j
  · simp [hij, hn]
  · by_cases hji : j < i
    · simp [hij, hji]
      omega
    · have hij' : i < j := by
        exact lt_of_le_of_ne (not_lt.mp hji) hij
      simp [hij, hji]
      omega

/-! Constructor-side reachability law.  A schema supplies paths as part of its
structural emission law; the semantic certificate is then a projection of
those paths, never an independently selected witness. -/
structure UniversalConstructorReachability
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) where
  path : ∀ i j,
    @Quiver.Path (Fin ((S.at o l).alphabetLength p))
      (Matrix.toQuiver
        ((incidenceMatrix (derivedSubstitution (S.at o l) p)).map
          (fun n : ℕ => (n : ℚ)))) i j
  bound : ℕ
  path_length_le : ∀ i j,
    @Quiver.Path.length (Fin ((S.at o l).alphabetLength p))
      (Matrix.toQuiver
        ((incidenceMatrix (derivedSubstitution (S.at o l) p)).map
          (fun n : ℕ => (n : ℚ)))) i j (path i j) ≤ bound

def UniversalConstructorReachability.certificate
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {p : S.SourceParam o l}
    (R : UniversalConstructorReachability S o l p) :
    BoundedReachabilityCertificate (derivedSubstitution (S.at o l) p) := by
  exact BoundedReachabilityCertificate.ofPath
    (path := R.path) R.bound R.path_length_le

structure UniversalConstructorExpansion
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) where
  /-- The actual spectral expansion datum.  This replaces the stronger and
  unnecessary proxy that every emitted block have length greater than one. -/
  perronData : PerronData (derivedSubstitution (S.at o l) p)
  /-- The canonical root selected from the incidence characteristic
  polynomial. -/
  rootCertificate : CanonicalPerronRootCertificate
    (derivedSubstitution (S.at o l) p)
  /-- The expanding eigenvalue used by `perronData` is the canonical incidence
  root, rather than an independently chosen root. -/
  perron_lam_eq_root : perronData.lam = rootCertificate.lam

/-! A law-level witness producer.  Reachability and expansion are not
pointwise free premises of the universal theorem: an admissible law supplies
them for every source parameter it admits.  The pointwise records above remain
the exact witness objects consumed at each parameter. -/
structure UniversalConstructorWitnessProducer
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o)
    (law : S.SourceParam o l → Prop) where
  reachability : ∀ p, law p → UniversalConstructorReachability S o l p
  expansion : ∀ p, law p → UniversalConstructorExpansion S o l p

def UniversalConstructorWitnessProducer.reachabilityAt
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {law : S.SourceParam o l → Prop}
    (W : UniversalConstructorWitnessProducer S o l law)
    (p : S.SourceParam o l) (hp : law p) :
    UniversalConstructorReachability S o l p :=
  W.reachability p hp

def UniversalConstructorWitnessProducer.expansionAt
    {S : ParametricSubstitutionSchema} {o : S.Outer}
    {l : S.LawParam o} {law : S.SourceParam o l → Prop}
    (W : UniversalConstructorWitnessProducer S o l law)
    (p : S.SourceParam o l) (hp : law p) :
    UniversalConstructorExpansion S o l p :=
  W.expansion p hp

structure UniversalConstructorWeight
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l) where
  weight : Fin ((S.at o l).alphabetLength p) → ZVector
  valid : ExactWeightTransportValid (S.basis o l p)
    (derivedSubstitution (S.at o l) p) weight

def BoundedReachabilityCertificate.ofBoundedWitness
    {A : Type*} [Fintype A] [DecidableEq A]
    {σ : Substitution A} (bound : ℕ)
    (witness : A → A → Fin (bound + 1))
    (positive : ∀ i j,
      0 < ((incidenceMatrix σ) ^ (witness i j).val) i j) :
    BoundedReachabilityCertificate σ :=
  { bound := bound, witness := witness, positive := positive }

theorem perronEigenpairs_of_irreducible
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Nontrivial A]
    (σ : Substitution A)
    (hconn : ∀ i j, ∃ k, 0 <
      (((incidenceMatrix σ).map (fun n : ℕ => (n : ℝ))) ^ k) i j) :
    ∃ (right left : A → ℝ) (lam : ℝ),
      (∀ i, 0 < right i) ∧
      (∀ i, 0 < left i) ∧
      (∀ i, ∑ j, ((incidenceMatrix σ i j : ℝ)) * right j = lam * right i) ∧
      (∀ j, ∑ i, ((incidenceMatrix σ i j : ℝ)) * left i = lam * left j) := by
  let M : Matrix A A ℝ :=
    (incidenceMatrix σ).map (fun n : ℕ => (n : ℝ))
  have hnonneg : ∀ i j, 0 ≤ M i j := by
    intro i j
    change 0 ≤ (incidenceMatrix σ i j : ℝ)
    exact_mod_cast (Nat.zero_le (incidenceMatrix σ i j))
  obtain ⟨right, lam, _, hright, hright_eigen⟩ :=
    Foundations.Spectral.perron_exists_of_irreducible M hnonneg hconn
  have hconn_transpose : ∀ i j, ∃ k, 0 < (M.transpose ^ k) i j := by
    intro i j
    obtain ⟨k, hk⟩ := hconn j i
    refine ⟨k, ?_⟩
    simpa [M, Matrix.transpose_apply, ← Matrix.transpose_pow] using hk
  have hnonneg_transpose : ∀ i j, 0 ≤ M.transpose i j := by
    intro i j
    exact hnonneg j i
  obtain ⟨left, mu, _, hleft, hleft_eigen⟩ :=
    Foundations.Spectral.perron_exists_of_irreducible M.transpose
      hnonneg_transpose hconn_transpose
  have hsame : lam = mu := by
    apply Foundations.Spectral.perron_right_left_eigenvalue_eq
      (A := M) (v := right) (w := left) (lam := lam) (mu := mu)
    · intro i
      simpa [M] using hright_eigen i
    · intro j
      simpa [M, Matrix.transpose_apply, mul_comm] using hleft_eigen j
    · exact hright
    · exact hleft
  subst mu
  refine ⟨right, left, lam, hright, hleft, ?_, ?_⟩
  · intro i
    simpa [M] using hright_eigen i
  · intro j
    simpa [M, Matrix.transpose_apply] using hleft_eigen j

theorem CanonicalPerronRootCertificate.ofIrreducibleLongSubstitution
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Nontrivial A]
    {σ : Substitution A}
    (hconn : ∀ i j, ∃ k, 0 <
      (((incidenceMatrix σ).map (fun n : ℕ => (n : ℝ))) ^ k) i j)
    (hlength : ∀ b, 1 < (σ b).length) :
    CanonicalPerronRootCertificate σ := by
  obtain ⟨right, left, lam, hright, hleft, hright_eigen, hleft_eigen⟩ :=
    perronEigenpairs_of_irreducible σ hconn
  have hlam : 1 < lam :=
    lambda_gt_one_of_column_expansion
      (fun j => by
        rw [incidence_column_sum_real σ j]
        exact_mod_cast hlength j)
      hleft hleft_eigen
  have hright_nonzero : right ≠ 0 := by
    intro hz
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    have ha := hright a
    rw [show right a = 0 by simpa [hz]] at ha
    linarith
  have hshift :
      (perronShiftMatrix σ lam).mulVec right = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, perronShiftMatrix,
      incidenceRealMatrix, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply]
    have hi := hright_eigen i
    simp only [Pi.zero_apply, Matrix.map_apply] at ⊢
    simp only [Finset.sum_sub_distrib, sub_mul, Finset.sum_mul,
      Finset.mul_sum] at ⊢
    simp [smul_eq_mul, Finset.sum_ite_eq'] at ⊢
    have hinc :
        (∑ x, (incidenceMatrix σ i x : ℝ) * right x) =
          ∑ x, (List.count i (σ x) : ℝ) * right x := by rfl
    rw [← hinc, hi]
    linarith
  have hdet : (perronShiftMatrix σ lam).det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff).mp ⟨right, hright_nonzero, hshift⟩
  exact CanonicalPerronRootCertificate.of_root ⟨lam, hlam, hdet⟩

theorem ParametricSubstitutionSchema.canonicalRootCertificate
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (hconn : ∀ i j, ∃ k, 0 <
      (((incidenceMatrix (derivedSubstitution (S.at o l) p)).map
        (fun n : ℕ => (n : ℝ))) ^ k) i j)
    (hlength : ∀ a,
      1 < (derivedSubstitution (S.at o l) p a).length)
    (halphabet : 2 ≤ (S.at o l).alphabetLength p) :
    CanonicalPerronRootCertificate
      (derivedSubstitution (S.at o l) p) := by
  letI : Nonempty (Fin ((S.at o l).alphabetLength p)) :=
    ⟨⟨0, by omega⟩⟩
  letI : Nontrivial (Fin ((S.at o l).alphabetLength p)) :=
    Fin.nontrivial_iff_two_le.mpr halphabet
  exact CanonicalPerronRootCertificate.ofIrreducibleLongSubstitution
    hconn hlength

noncomputable def PerronData.ofEigenpairs
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {σ : Substitution A}
    (lam : ℝ) (right left : A → ℝ)
    (hlam : 1 < lam)
    (hrpos : ∀ a, 0 < right a) (hlpos : ∀ a, 0 < left a)
    (hre : ∀ i, ∑ j, ((incidenceMatrix σ i j : ℝ)) * right j = lam * right i)
    (hle : ∀ j, ∑ i, ((incidenceMatrix σ i j : ℝ)) * left i = lam * left j) :
    PerronData σ := by
  let c : ℝ := Real.sqrt (∑ a, (right a) ^ 2)
  have hsum : 0 < ∑ a, (right a) ^ 2 := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact Finset.sum_pos' (fun i _ => sq_nonneg (right i))
      ⟨a, Finset.mem_univ _, sq_pos_of_pos (hrpos a)⟩
  have hcpos : 0 < c := by
    dsimp [c]
    exact Real.sqrt_pos.2 hsum
  have hcsq : c ^ 2 = ∑ a, (right a) ^ 2 := by
    dsimp [c]
    exact Real.sq_sqrt (le_of_lt hsum)
  let normalizedRight : A → ℝ := fun a => right a / c
  let pairing : ℝ := ∑ a, normalizedRight a * left a
  have hpairpos : 0 < pairing := by
    dsimp [pairing, normalizedRight]
    exact Finset.sum_pos' (fun i _ =>
      mul_nonneg (le_of_lt (div_pos (hrpos i) hcpos)) (le_of_lt (hlpos i)))
      ⟨Classical.arbitrary A, Finset.mem_univ _,
        mul_pos (div_pos (hrpos _) hcpos) (hlpos _)⟩
  let normalizedLeft : A → ℝ := fun a => left a / pairing
  refine ⟨lam, hlam, normalizedRight, ?_, normalizedLeft, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro a; exact div_pos (hrpos a) hcpos
  · intro a; exact div_pos (hlpos a) hpairpos
  · intro i
    dsimp [normalizedRight]
    calc
      ∑ j, (incidenceMatrix σ i j : ℝ) * (right j / c) =
          ∑ j, ((incidenceMatrix σ i j : ℝ) * right j) / c := by
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = (∑ j, ((incidenceMatrix σ i j : ℝ)) * right j) / c := by
            rw [Finset.sum_div]
      _ = lam * (right i / c) := by rw [hre i]; ring
  · intro j
    dsimp [normalizedLeft]
    calc
      ∑ i, (incidenceMatrix σ i j : ℝ) * (left i / pairing) =
          ∑ i, ((incidenceMatrix σ i j : ℝ) * left i) / pairing := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = (∑ i, ((incidenceMatrix σ i j : ℝ)) * left i) / pairing := by
            rw [Finset.sum_div]
      _ = lam * (left j / pairing) := by rw [hle j]; ring
  · dsimp [normalizedRight]
    calc
      ∑ a, (right a / c) ^ 2 = ∑ a, (right a) ^ 2 / c ^ 2 := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = (∑ a, (right a) ^ 2) / c ^ 2 := by rw [Finset.sum_div]
      _ = 1 := by rw [hcsq]; exact div_self (ne_of_gt hsum)
  · dsimp [pairing, normalizedLeft]
    calc
      ∑ a, normalizedRight a * (left a / pairing) =
          ∑ a, (normalizedRight a * left a) / pairing := by
            apply Finset.sum_congr rfl
            intro a _
            ring
      _ = (∑ a, normalizedRight a * left a) / pairing := by rw [Finset.sum_div]
      _ = 1 := by exact div_self (ne_of_gt hpairpos)

noncomputable def PerronData.ofCanonicalRoot
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {σ : Substitution A}
    (C : CanonicalPerronRootCertificate σ) (j : A)
    (hrpos : ∀ a, 0 < canonicalRightRaw σ C.lam j a)
    (hlpos : ∀ a, 0 < canonicalLeftRaw σ C.lam j a) :
    PerronData σ :=
  PerronData.ofEigenpairs C.lam
    (canonicalRightRaw σ C.lam j) (canonicalLeftRaw σ C.lam j)
    C.lam_gt_one hrpos hlpos
    (canonicalRightRaw_eigen σ C.lam j C.determinant_zero)
    (canonicalLeftRaw_eigen σ C.lam j C.determinant_zero)

noncomputable def PerronData.ofCanonicalQFormula
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {σ : Substitution A}
    (C : CanonicalPerronRootCertificate σ) (j : A)
    (Q : CanonicalPerronQSignCertificate C j) :
    PerronData σ :=
  PerronData.ofCanonicalRoot C j
    (by
      intro a
      rw [← canonicalPolynomialRightRaw_eval σ C.lam j]
      simpa [evalPolynomialVector, Polynomial.eval₂_eq_eval_map] using
        ((Q.right_positive a).toPositive C.lam
          (Q.right_beta_mem a) (Q.right_lower_positive a)).beta_positive)
    (by
      intro a
      rw [← canonicalPolynomialLeftRaw_eval σ C.lam j]
      simpa [evalPolynomialVector, Polynomial.eval₂_eq_eval_map] using
        ((Q.left_positive a).toPositive C.lam
          (Q.left_beta_mem a) (Q.left_lower_positive a)).beta_positive)

noncomputable def PerronData.ofIrreducible
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Nontrivial A]
    {σ : Substitution A}
    (hconn : ∀ i j, ∃ k, 0 <
      (((incidenceMatrix σ).map (fun n : ℕ => (n : ℝ))) ^ k) i j)
    (hcol : ∀ j, 1 < ∑ i, ((incidenceMatrix σ i j : ℝ))) :
    PerronData σ := by
  classical
  let h := perronEigenpairs_of_irreducible σ hconn
  let right := Classical.choose h
  have hrightRest := Classical.choose_spec h
  let left := Classical.choose hrightRest
  have hleftRest := Classical.choose_spec hrightRest
  let lam := Classical.choose hleftRest
  have hprops := Classical.choose_spec hleftRest
  rcases hprops with ⟨hright, hleft, hright_eigen, hleft_eigen⟩
  exact PerronData.ofEigenpairs lam right left
    (lambda_gt_one_of_column_expansion hcol hleft hleft_eigen) hright hleft
    hright_eigen hleft_eigen

noncomputable def PerronData.ofIrreducibleLongSubstitution
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Nontrivial A]
    {σ : Substitution A}
    (hconn : ∀ i j, ∃ k, 0 <
      (((incidenceMatrix σ).map (fun n : ℕ => (n : ℝ))) ^ k) i j)
    (hlength : ∀ b, 1 < (σ b).length) :
    PerronData σ :=
  PerronData.ofIrreducible hconn (fun j => by
    rw [incidence_column_sum_real σ j]
    exact_mod_cast hlength j)

noncomputable def PerronData.ofBoundedReachability
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Nontrivial A]
    {σ : Substitution A}
    (C : BoundedReachabilityCertificate σ)
    (hlength : ∀ b, 1 < (σ b).length) :
    PerronData σ :=
  PerronData.ofIrreducibleLongSubstitution C.connectivity hlength

noncomputable def ParametricSubstitutionSchema.perronData
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (hconn : ∀ i j, ∃ k, 0 <
      (((incidenceMatrix (derivedSubstitution (S.at o l) p)).map
        (fun n : ℕ => (n : ℝ))) ^ k) i j)
    (hlength : ∀ a, 1 <
      (derivedSubstitution (S.at o l) p a).length)
    (halphabet : 2 ≤ S.alphabetLength o l p) :
    PerronData (derivedSubstitution (S.at o l) p) :=
  letI : Nonempty (Fin (S.alphabetLength o l p)) :=
    ⟨⟨0, by omega⟩⟩
  letI : Nontrivial (Fin (S.alphabetLength o l p)) :=
    Fin.nontrivial_iff_two_le.mpr halphabet
  PerronData.ofIrreducibleLongSubstitution
    (A := Fin (S.alphabetLength o l p))
    (σ := derivedSubstitution (S.at o l) p) hconn hlength

noncomputable def ParametricSubstitutionSchema.perronDataOfReachability
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (C : BoundedReachabilityCertificate
      (derivedSubstitution (S.at o l) p))
    (hlength : ∀ a, 1 <
      (derivedSubstitution (S.at o l) p a).length)
    (halphabet : 2 ≤ S.alphabetLength o l p) :
    PerronData (derivedSubstitution (S.at o l) p) :=
  S.perronData o l p C.connectivity hlength halphabet

noncomputable def ParametricSubstitutionSchema.perronDataOfCanonicalRoot
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (C : CanonicalPerronRootCertificate
      (derivedSubstitution (S.at o l) p))
    (halphabet : 2 ≤ (S.at o l).alphabetLength p)
    (hrpos : ∀ a,
      0 < canonicalRightRaw (derivedSubstitution (S.at o l) p)
        C.lam ⟨(S.at o l).alphabetLength p - 1, by omega⟩ a)
    (hlpos : ∀ a,
      0 < canonicalLeftRaw (derivedSubstitution (S.at o l) p)
        C.lam ⟨(S.at o l).alphabetLength p - 1, by omega⟩ a) :
    PerronData (derivedSubstitution (S.at o l) p) := by
  letI : Nonempty (Fin ((S.at o l).alphabetLength p)) :=
    ⟨⟨0, by omega⟩⟩
  letI : Nontrivial (Fin ((S.at o l).alphabetLength p)) :=
    Fin.nontrivial_iff_two_le.mpr halphabet
  exact PerronData.ofCanonicalRoot C
    ⟨(S.at o l).alphabetLength p - 1, by omega⟩ hrpos hlpos

noncomputable def ParametricSubstitutionSchema.perronDataOfCanonicalQFormula
    (S : ParametricSubstitutionSchema) (o : S.Outer)
    (l : S.LawParam o) (p : S.SourceParam o l)
    (C : CanonicalPerronRootCertificate
      (derivedSubstitution (S.at o l) p))
    (halphabet : 2 ≤ (S.at o l).alphabetLength p)
    (Q : CanonicalPerronQSignCertificate C
      ⟨(S.at o l).alphabetLength p - 1, by omega⟩) :
    PerronData (derivedSubstitution (S.at o l) p) := by
  letI : Nonempty (Fin ((S.at o l).alphabetLength p)) :=
    ⟨⟨0, by omega⟩⟩
  letI : Nontrivial (Fin ((S.at o l).alphabetLength p)) :=
    Fin.nontrivial_iff_two_le.mpr halphabet
  exact PerronData.ofCanonicalQFormula C
    ⟨(S.at o l).alphabetLength p - 1, by omega⟩ Q
open Polynomial Matrix BigOperators

/-- Companion matrix of `X^n - Σ rel(j) X^j`: row 0 holds the coefficients
(`M 0 j = rel(n-1-j)`), and the subdiagonal is all 1's (`M (j+1) j = 1`). -/
def companion {n : ℕ} (rel : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i.val = 0 then rel ⟨n - 1 - j.1, by omega⟩
    else if i.val = j.val + 1 then 1 else 0

/-- `xI - companion rel`, as an integer-coefficient polynomial matrix. -/
noncomputable def companionCharMatrix {n : ℕ} (rel : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  Matrix.of fun i j => (if i = j then X else 0) - C (companion rel i j)

theorem companion_last_col {n : ℕ} (rel : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    companion rel i (Fin.last n) = if i.val = 0 then rel 0 else 0 := by
  unfold companion
  simp only [Matrix.of_apply, Fin.val_last]
  by_cases h : i.val = 0
  · simp only [h, if_true]
    have hz : n + 1 - 1 - n = 0 := by omega
    simp [hz]
  · simp only [h, if_false]
    have hne : i.val ≠ n + 1 := by omega
    simp [hne]

theorem companionCharMatrix_last_col {n : ℕ} (rel : Fin (n + 1) → ℤ) (i : Fin (n + 1))
    (hn : 0 < n) :
    companionCharMatrix rel i (Fin.last n) =
      if i.val = 0 then -C (rel 0) else if i = Fin.last n then X else 0 := by
  simp only [companionCharMatrix, Matrix.of_apply, companion_last_col]
  by_cases h0 : i.val = 0
  · have hne : i ≠ Fin.last n := by
      intro hc
      rw [hc] at h0
      simp only [Fin.val_last] at h0
      omega
    simp [h0, hne]
  · by_cases hl : i = Fin.last n
    · subst hl
      have : n ≠ 0 := hn.ne'
      simp [h0, this]
    · simp [h0, hl]

theorem companionCharMatrix_det {n : ℕ} (rel : Fin n → ℤ) :
    (companionCharMatrix rel).det = X ^ n - ∑ j : Fin n, C (rel j) * X ^ (j : ℕ) := by
  induction n with
  | zero => simp [companionCharMatrix, Matrix.det_fin_zero]
  | succ n ih =>
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0
        rw [Matrix.det_fin_one]
        simp only [companionCharMatrix, companion, Matrix.of_apply]
        simp [Fin.sum_univ_one]
      · rw [Matrix.det_succ_column _ (Fin.last n)]
        set A := companionCharMatrix rel with hA
        have hne01 : (0 : Fin (n + 1)) ≠ Fin.last n := by
          intro h
          have := Fin.ext_iff.mp h
          simp only [Fin.val_zero, Fin.val_last] at this
          omega
        have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
            i ∉ ({0, Fin.last n} : Finset (Fin (n + 1))) →
            (-1 : Polynomial ℤ) ^ ((i : ℕ) + (Fin.last n : ℕ)) * A i (Fin.last n) *
              (A.submatrix i.succAbove (Fin.last n).succAbove).det = 0 := by
          intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          push_neg at hi
          rw [hA, companionCharMatrix_last_col rel i hnpos]
          have h0 : i.val ≠ 0 := fun h => hi.1 (Fin.ext h)
          simp [h0, hi.2]
        rw [← Finset.sum_subset (Finset.subset_univ ({0, Fin.last n} :
          Finset (Fin (n + 1)))) hzero, Finset.sum_pair hne01]
        have hrow0 : A 0 (Fin.last n) = -C (rel 0) := by
          rw [hA, companionCharMatrix_last_col rel 0 hnpos]
          simp
        have hrowlast : A (Fin.last n) (Fin.last n) = X := by
          rw [hA, companionCharMatrix_last_col rel (Fin.last n) hnpos]
          simp [Fin.val_last, hnpos.ne']
        have hminorLast : A.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
            companionCharMatrix (rel ∘ Fin.succ) := by
          funext i j
          have hcomp : companion rel i.castSucc j.castSucc =
              companion (rel ∘ Fin.succ) i j := by
            simp only [companion, Matrix.of_apply, Fin.coe_castSucc]
            split_ifs with h0 h1 h2
            · have hkey : (⟨n + 1 - 1 - j.val, by omega⟩ : Fin (n + 1)) =
                  Fin.succ (⟨n - 1 - j.val, by omega⟩ : Fin n) := by
                have hj : j.val < n := j.isLt
                apply Fin.ext
                simp only [Fin.val_succ]
                omega
              rw [hkey]
              rfl
            · rfl
            · omega
          have heqiff : (i.castSucc = j.castSucc) ↔ (i = j) :=
            ⟨fun h => Fin.castSucc_injective n h, fun h => by rw [h]⟩
          simp only [Matrix.submatrix_apply, Fin.succAbove_last_apply, hA,
            companionCharMatrix, Matrix.of_apply, heqiff, hcomp]
        have hminorZero : A.submatrix (0 : Fin (n + 1)).succAbove
            (Fin.last n).succAbove =
            Matrix.of (fun i j : Fin n =>
              (if i = j then (-1 : Polynomial ℤ) else 0) +
                (if (j : ℕ) = i.val + 1 then X else 0)) := by
          funext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero_apply,
            Fin.succAbove_last_apply, hA, companionCharMatrix, Matrix.of_apply,
            companion, Fin.val_succ, Fin.coe_castSucc]
          by_cases hij : i.succ = j.castSucc
          · have hval : j.val = i.val + 1 := by
              have := Fin.ext_iff.mp hij
              simp only [Fin.val_succ, Fin.coe_castSucc] at this
              omega
            have hne : i ≠ j := by
              intro h; rw [h] at hval; omega
            simp [hij, hval, hne]
          · by_cases heq : i = j
            · subst heq
              have hnesucc : i.succ ≠ i.castSucc := by
                intro h
                have := Fin.ext_iff.mp h
                simp only [Fin.val_succ, Fin.coe_castSucc] at this
                omega
              simp [hnesucc]
            · have hval : (j : ℕ) ≠ i.val + 1 := by
                intro h
                apply hij
                exact Fin.ext (by simp [Fin.val_succ, Fin.coe_castSucc, h])
              have hvalne : (i : ℕ) ≠ j := fun h => heq (Fin.ext h)
              simp [hij, hval, hvalne, heq]
        have hdetZero :
            (A.submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove).det =
              (-1 : Polynomial ℤ) ^ n := by
          rw [hminorZero]
          rw [Matrix.det_of_upperTriangular]
          · simp
          · intro i j hlt
            simp only [id] at hlt
            simp only [Matrix.of_apply]
            have h1 : i ≠ j := by intro h; rw [h] at hlt; omega
            have h2 : (j : ℕ) ≠ i.val + 1 := by omega
            simp [h1, h2]
        rw [hminorLast, hrow0, hrowlast, hdetZero, ih (rel ∘ Fin.succ)]
        have hval0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
        have hvallast : ((Fin.last n : Fin (n + 1)) : ℕ) = n := Fin.val_last n
        rw [hval0, hvallast, zero_add]
        have hsq : (-1 : Polynomial ℤ) ^ n * (-1 : Polynomial ℤ) ^ n = 1 := by
          rw [← mul_pow]; norm_num
        have hterm1 : (-1 : Polynomial ℤ) ^ n * -C (rel 0) * (-1 : Polynomial ℤ) ^ n =
            -C (rel 0) := by
          calc (-1 : Polynomial ℤ) ^ n * -C (rel 0) * (-1 : Polynomial ℤ) ^ n
              = ((-1 : Polynomial ℤ) ^ n * (-1 : Polynomial ℤ) ^ n) * -C (rel 0) := by ring
            _ = -C (rel 0) := by rw [hsq]; ring
        have hterm2 : (-1 : Polynomial ℤ) ^ (n + n) * X *
            (X ^ n - ∑ j : Fin n, C ((rel ∘ Fin.succ) j) * X ^ (j : ℕ)) =
            X * (X ^ n - ∑ j : Fin n, C ((rel ∘ Fin.succ) j) * X ^ (j : ℕ)) := by
          have : (-1 : Polynomial ℤ) ^ (n + n) = 1 := by rw [pow_add, hsq]
          rw [this]; ring
        rw [hterm1, hterm2]
        have hsplit : ∑ j : Fin (n + 1), C (rel j) * X ^ (j : ℕ) =
            C (rel 0) + ∑ j : Fin n, C (rel j.succ) * X ^ (j.succ : ℕ) := by
          rw [Fin.sum_univ_succ]
          simp
        rw [hsplit]
        have hshift : (∑ j : Fin n, C ((rel ∘ Fin.succ) j) * X ^ (j : ℕ)) =
            ∑ j : Fin n, C (rel j.succ) * X ^ (j : ℕ) := by
          apply Finset.sum_congr rfl
          intro j _
          simp [Function.comp_apply]
        rw [hshift]
        have hpow : (∑ j : Fin n, C (rel j.succ) * X ^ (j.succ : ℕ)) =
            X * ∑ j : Fin n, C (rel j.succ) * X ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Fin.val_succ]
          ring
        rw [hpow]
        ring

end Foundations.Substitutions
