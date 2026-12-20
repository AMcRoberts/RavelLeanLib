import Foundations.Substitutions.RelationConstructorFamily
import Foundations.Substitutions.ComponentActions.HistorySummary

/-! Deeper execution checks of actual ordered histories. Exhaustive checks
compare with one independently expanded word and its prefix table. Long-path
checks compare chronological replay with the proved backward address formula.
These are diagnostics, not universal spectral-coverage certificates. -/
set_option maxRecDepth 20000
namespace Implementation.Substitutions.DeepHistoryExamples
open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.ProperReturnProcess
open Foundations.Substitutions.ComponentActions.PointedHistory
open scoped Matrix

structure TestCase where
  label : String
  rel : List ℤ
  matrix : Matrix (Fin rel.length) (Fin rel.length) ℕ
  images : Substitution (Fin rel.length)

def testCases : List TestCase :=
  [⟨"golden",[1,1],![![1,1],![1,0]],![[0,1],[0]]⟩,
   ⟨"golden reversed",[1,1],![![1,1],![1,0]],![[1,0],[0]]⟩,
   ⟨"golden-square separate heads",[-1,3],![![1,1],![1,2]],![[0,1],[1,0,1]]⟩,
   ⟨"tribonacci",[1,1,1],![![1,1,1],![1,0,0],![0,1,0]],![[0,1],[0,2],[0]]⟩,
   ⟨"tribonacci reversed",[1,1,1],![![1,1,1],![1,0,0],![0,1,0]],![[1,0],[2,0],[0]]⟩,
   ⟨"reducible opposite orders",[0,2],![![1,1],![1,1]],![[0,1],[1,0]]⟩,
   ⟨"reducible equal orders",[0,2],![![1,1],![1,1]],![[0,1],[0,1]]⟩,
   ⟨"two expanding roots",[-5,5],![![2,1],![1,3]],![[0,0,1],[0,1,1,1]]⟩]

def prefixTable {n : ℕ} (w : List (Fin n)) : Array (Vector ℚ n) :=
  w.foldl (fun table a =>
    table.push (Vector.ofFn (fun b => table.back!.get b + basis a b)))
    #[Vector.replicate n 0]

def exhaustiveCheck {n : ℕ} (I : Input (Fin n)) (depth : ℕ) (root : Fin n) :
    Nat × Nat × Nat := Id.run do
  let expanded := substituteIterate I.substitution depth root
  let prefixes := prefixTable expanded
  let paths := histories I depth root
  let mut failures := 0
  let mut seen := Array.replicate expanded.length false
  for es in paths do
    match runStoredSummary I ⟨Vector.replicate n 0,root⟩ es with
    | none => failures := failures+1
    | some state =>
      let pos := (List.finRange n).foldl (fun k a => k+(state.counts.get a).num.toNat) 0
      if h : pos < expanded.length then
        let agrees := (List.finRange n).all fun a =>
          decide ((state.counts.get a).den = 1 ∧ 0 ≤ (state.counts.get a).num) &&
            decide (state.counts.get a = prefixes[pos]!.get a)
        if agrees && decide (state.label = expanded[pos]'h) then
          seen := seen.set! pos true
        else failures := failures+1
      else failures := failures+1
  if paths.length != expanded.length then failures := failures+1
  for present in seen do
    if !present then failures := failures+1
  return (paths.length,expanded.length,failures)

def sampleHistory {n : ℕ} (I : Input (Fin n)) :
    Nat → Fin n → Nat → List (Edge I)
  | 0, _, _ => []
  | depth+1, a, seed =>
    if positive : 0 < (I.substitution a).length then
      let i : Fin (I.substitution a).length :=
        ⟨seed % (I.substitution a).length, Nat.mod_lt seed positive⟩
      let e : Edge I := ⟨a,i⟩
      e :: sampleHistory I depth (e.target I) ((1664525*seed+1013904223)%4294967296)
    else []

def longCheck {n : ℕ} (I : Input (Fin n)) (depth seed : Nat) (root : Fin n) : Nat × Nat :=
  let es := sampleHistory I depth root seed
  match runStoredSummary I ⟨Vector.replicate n 0,root⟩ es with
  | none => (1,0)
  | some state =>
    let expected := storedValue I es.reverse
    let equal := (List.finRange n).all fun a => decide (state.counts.get a = expected.get a)
    let bits := (List.finRange n).foldl
      (fun bound a => max bound ((state.counts.get a).num.natAbs.log2+1)) 0
    (if es.length == depth && equal then 0 else 1,bits)

def emitLine (line : String) : IO Unit := do
  let output ← IO.getStdout
  output.putStrLn line
  output.flush

def runChecks (limit : Nat := 8) : IO Unit := do
  let mut failures := 0
  for test in testCases.take limit do
    match tryConstructRelationSource test.rel test.matrix test.images with
    | none =>
      emitLine (test.label ++ ": unexpected inadmissible source")
      failures := failures+1
    | some source =>
      for depth in [4,6,8] do
        let mut paths := 0
        let mut expanded := 0
        let mut failed := 0
        for root in List.finRange test.rel.length do
          let (p,w,f) := exhaustiveCheck source.input depth root
          paths := paths+p
          expanded := expanded+w
          failed := failed+f
        failures := failures+failed
        emitLine (test.label ++ ": exhaustive depth " ++ reprStr depth ++
          "; paths=" ++ reprStr paths ++ "; expanded positions=" ++ reprStr expanded ++
          "; failures=" ++ reprStr failed)
      for depth in [16,64,256,1024] do
        let mut paths := 0
        let mut failed := 0
        let mut bits := 0
        for root in List.finRange test.rel.length do
          for seed in List.range 8 do
            let (f,b) := longCheck source.input depth (seed+1) root
            paths := paths+1
            failed := failed+f
            bits := max bits b
        failures := failures+failed
        emitLine (test.label ++ ": long depth " ++ reprStr depth ++
          "; paths=" ++ reprStr paths ++ "; maximum coefficient bits=" ++ reprStr bits ++
          "; failures=" ++ reprStr failed)
  emitLine ("TOTAL FAILURES=" ++ reprStr failures)
  if failures != 0 then throw (IO.userError "history regression failed")
end Implementation.Substitutions.DeepHistoryExamples

def main (args : List String) : IO Unit :=
  Implementation.Substitutions.DeepHistoryExamples.runChecks
    ((args.head?.bind String.toNat?).getD 8)
