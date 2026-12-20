import Mathlib
import Foundations.Substitutions.ParameterizedSubstitutionConstructor
import Foundations.Substitutions.Semantics
import Implementation.Substitutions.UniversalMomentKitchenSink
import Foundations.FiniteAdelicCarrier.FiniteStateNormalization

/-!
# Kitchen Sink: exhaustive observation ledger

The old exploratory worked-example/2-adic source is preserved in
`BargeKwapiszKitchenSink.legacy.lean` and is deliberately not compiled here.
This live file emits broad diagnostic evidence only; no emitted observation is
used as a theorem premise or promoted into the universal theorem.
-/

namespace Foundations
namespace Implementation
namespace Substitutions
namespace KitchenSinkObservation

open FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicExtension.AdelicExtensionData
open Foundations.WordSubstitution
open Foundations.Substitutions
open Foundations.Substitutions.Semantics
open Implementation.Substitutions
open Foundations.FiniteAdelicCarrier.FiniteStateNormalization

/-! Exploratory occurrence scan.  This is deliberately kept in the Kitchen
Sink: it reports executable source-occurrence choices but is not promoted
into the universal theory until its output has been algebraically closed. -/

def occurrenceScan
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B} (a b : B) :
    List B → List B → Option (List B × List B)
  | pref, [] => none
  | pref, x :: xs =>
      if h : x = a then
        some (pref, xs)
      else
        occurrenceScan (σ := σ) a b (pref ++ [x]) xs

def occurrenceScanFirst
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B} (a b : B) :
    Option (List B × List B) :=
  occurrenceScan (σ := σ) a b [] (σ b)

def occurrenceScanPrefixLength
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B} (a b : B) : Option ℕ :=
  match occurrenceScanFirst (σ := σ) a b with
  | none => none
  | some o => some o.1.length

def scanSubstitution : Substitution Bool
  | false => [true, false]
  | true => [false, true, false]

def scanSubstitutionPrefixLength (a b : Bool) : Option ℕ :=
  occurrenceScanPrefixLength (σ := scanSubstitution) a b

def occurrenceScanReport :
    List (String × String × Option (List Bool × List Bool)) :=
  [ ("false<-false", "[true,false]",
      occurrenceScanFirst (σ := scanSubstitution) false false)
  , ("true<-false", "[true,false]",
      occurrenceScanFirst (σ := scanSubstitution) true false)
  , ("false<-true", "[false,true,false]",
      occurrenceScanFirst (σ := scanSubstitution) false true)
  , ("true<-true", "[false,true,false]",
      occurrenceScanFirst (σ := scanSubstitution) true true)
  ]

def occurrenceScanClosedForm (a b : Bool) : List Bool × List Bool :=
  match b, a with
  | false, false => ([true], [])
  | false, true => ([], [false])
  | true, false => ([], [true, false])
  | true, true => ([false], [false])

def occurrenceScanClosedFormMatches : List Bool :=
  [ occurrenceScanFirst (σ := scanSubstitution) false false =
      some (occurrenceScanClosedForm false false)
  , occurrenceScanFirst (σ := scanSubstitution) true false =
      some (occurrenceScanClosedForm true false)
  , occurrenceScanFirst (σ := scanSubstitution) false true =
      some (occurrenceScanClosedForm false true)
  , occurrenceScanFirst (σ := scanSubstitution) true true =
      some (occurrenceScanClosedForm true true)
  ]

-- #eval IO.println (reprStr occurrenceScanReport)
-- #eval IO.println (reprStr occurrenceScanClosedFormMatches)
-- 
/-! Generic candidate closed form: the first scanner hit is the least index;
the returned contexts are `take i` and `drop (i+1)`. -/

def firstOccurrenceIndex
    {B : Type*} [DecidableEq B] (a : B) : List B → Option ℕ
  | [] => none
  | x :: xs =>
      if x = a then some 0
      else (firstOccurrenceIndex a xs).map Nat.succ

def firstOccurrenceClosedForm
    {B : Type*} [DecidableEq B]
    (a : B) (word : List B) : Option (List B × List B) :=
  match firstOccurrenceIndex a word with
  | none => none
  | some i => some (word.take i, word.drop (i + 1))

def scanClosedFormMatches
    {B : Type*} [Fintype B] [DecidableEq B]
    {σ : Substitution B} (pairs : List (B × B)) : List Bool :=
  pairs.map (fun ab =>
    occurrenceScanFirst (σ := σ) ab.1 ab.2 ==
      firstOccurrenceClosedForm ab.1 (σ ab.2))

def finElements (m : ℕ) : List (Fin m) :=
  match m with
  | 0 => []
  | n + 1 =>
      ⟨0, by omega⟩ ::
        (finElements n).map (fun i => ⟨i.1 + 1, by omega⟩)

def nextFin {m : ℕ} (hm : 0 < m) (b : Fin m) : Fin m :=
  ⟨(b.1 + 1) % m, Nat.mod_lt _ hm⟩

def scanSigmaFin (n : ℕ) : Substitution (Fin (n + 2)) := fun b =>
  [b, nextFin (by omega) b, b]

def finPairs (m : ℕ) : List (Fin m × Fin m) :=
  (finElements m).flatMap (fun a => (finElements m).map (fun b => (a, b)))

def scanSweepReport : List (ℕ × List Bool) :=
  (List.range 4).map (fun n =>
    (n + 2,
      scanClosedFormMatches (σ := scanSigmaFin n) (finPairs (n + 2))))

-- #eval IO.println (reprStr scanSweepReport)
/-! Bounded observation window for the executable finite-window reducer.
This is the requested data exposure: every small nonnegative word in the
chosen digit box is normalized and printed, so the symbolic transition pattern
can be read before stating its all-input theorem. -/

theorem fsStep_sum_lt_of_not_fixed
    (coeffs xs : List ℕ) (hsum : 1 < coeffs.sum)
    (hneq : fsStep coeffs xs ≠ xs) :
    (fsStep coeffs xs).sum < xs.sum := by
  obtain ⟨pre, oldWindow, newWindow, suffix, hxs, hlocal, hstep⟩ :=
    fsStep_decomposition coeffs xs hneq
  rw [hstep, hxs]
  exact fsReduceLocal_splice_rank_drop coeffs pre oldWindow newWindow suffix
    hsum hlocal

def rawFsNormalize (coeffs : List ℕ) (hsum : 1 < coeffs.sum) :
    List ℕ → List ℕ
  | xs =>
      if h : fsStep coeffs xs = xs then xs
      else rawFsNormalize coeffs hsum (fsStep coeffs xs)
termination_by xs => xs.sum
decreasing_by
  exact fsStep_sum_lt_of_not_fixed coeffs xs hsum h

def boundedNatWords : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, cap =>
      [] :: (boundedNatWords n cap).flatMap (fun w =>
        (List.range (cap + 1)).map (fun d => d :: w))

def rawFsObservation (coeffs : List ℕ) (hsum : 1 < coeffs.sum)
    (depth cap : ℕ) : List (List ℕ × List ℕ) :=
  (boundedNatWords depth cap).map (fun w =>
    (w, rawFsNormalize coeffs hsum w))

def rawFsChanges (coeffs : List ℕ) (hsum : 1 < coeffs.sum)
    (depth cap : ℕ) : List (List ℕ × List ℕ) :=
  (rawFsObservation coeffs hsum depth cap).filter (fun row => row.1 != row.2)

-- #eval IO.println ("coeffs=[1,1] " ++ reprStr
--   (rawFsObservation [1, 1] (by decide) 4 2))
-- #eval IO.println ("coeffs=[1,1,1] " ++ reprStr
--   (rawFsObservation [1, 1, 1] (by decide) 4 2))
-- #eval IO.println ("coeffs=[1,1,1,1] " ++ reprStr
--   (rawFsObservation [1, 1, 1, 1] (by decide) 4 2))
-- #eval IO.println ("coeffs=[1,1,1,1,1] " ++ reprStr
--   (rawFsObservation [1, 1, 1, 1, 1] (by decide) 4 2))
-- 
/-! Change-only views of the same finite windows.  These are read manually to
identify the schema; no finite output is used as a premise below. -/

-- #eval IO.println ("changes n=2 " ++ reprStr
--   (rawFsChanges [1, 1] (by decide) 4 2))
-- #eval IO.println ("changes n=3 " ++ reprStr
--   (rawFsChanges [1, 1, 1] (by decide) 4 2))
-- #eval IO.println ("changes n=4 " ++ reprStr
--   (rawFsChanges [1, 1, 1, 1] (by decide) 5 2))
-- #eval IO.println ("changes n=5 " ++ reprStr
--   (rawFsChanges [1, 1, 1, 1, 1] (by decide) 6 2))
-- 
-- 
def closedFormFactInventory : List String :=
  [ "betaMul pair formula: (x0,x1) -> (2*x1,x0+2*x1)"
  , "even depth 2*k: both coordinates divisible by 2^k"
  , "odd depth 2*k+1: coordinates divisible by 2^(k+1), 2^k"
  , "betaMul advances the divisibility filtration"
  , "betaMul iff gives exact desuspension"
  , "betaPowMul gives every-depth divisibility"
  , "betaPowMul shift iff cancels arbitrary common powers"
  , "closed-form HNF index equals 2^e"
  , "closed-form HNF has valid triangular shape"
  , "product generators have explicit even/odd formulas"
  , "containment certificates scale uniformly"
  , "carry/shear transition is an exact beta preimage"
  , "path beta quotient is the carry/shear strand normal form"
  , "path congruence reduces to strand congruence"
  , "appending a finite tail stabilizes the current quotient"
  , "functional approximants assemble a completion point"
  , "opaque arithmetic audit: load-bearing nonlinear closures replaced by explicit identities"
  , "universal seam: parameter-uniform prefix cut and tail-source selector"
  , "universal seam: finite-place collar proof for the selected tail"
  , "universal seam: converse coverage of all adelic quotient classes"
  ]

-- #eval IO.println ("fact_inventory=" ++ reprStr closedFormFactInventory)
-- 
end KitchenSinkObservation
end Substitutions
end Implementation
end Foundations
