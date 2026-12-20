import Implementation.Substitutions.WorkedExamples_LawAcceptance
import Implementation.Substitutions.SourceNeighborStored
import Foundations.Substitutions.GreedyCertificateSearch
import Implementation.Substitutions.ParryFinalConclusion
import Implementation.Substitutions.SourceSpectralData
import Implementation.Substitutions.SourceSpectralReport
import Implementation.Substitutions.ParryBoundaryAudit
import Implementation.Substitutions.SourceLawPureDiscreteSpectrum
import Implementation.Substitutions.SourceLawPhysicalSpectrum
import Implementation.Substitutions.SourceBroadCompactModel

/-! Cached worked examples with exact spectral emits and explicit search artifacts.
Run with `lake env lean --run Implementation/Substitutions/WorkedExamples_CachedSearch.lean`;
integer arguments select one relation. Finite diagnostic settings do not assert a coverage limit.
-/

namespace Implementation
namespace Substitutions
namespace CachedSearchExamples

open Foundations.Substitutions
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
open Foundations.Substitutions.Semantics
open Foundations.FiniteAdelicCarrier.Executable

/-- Candidate indices tried (generator levels and enumeration interleaved). -/
def budget : ℕ := 24

def substitutionWords (s : ScanResult) : List (List ℕ) :=
  if hn : 0 < s.N then
    (List.finRange s.N).map fun a =>
      (ParryEndpoint.parrySubstitution s.digits s.N s.wrap hn a).map Fin.val
  else []

/-- Geometric diagnostic allowance; graph-search fuel remains a separate setting. -/
def boxAllowance (settings : ℕ) : ℕ := 32768 * settings

def vertexAllowance (settings : ℕ) : ℕ := 2048 * settings

def certificateWork (p : ParrySourceParam) (D : NeighborData p) : ℕ :=
  (2 * D.B + 1) ^ p.rel.length

def withinDiagnosticBudget (p : ParrySourceParam) (settings : ℕ) (D : NeighborData p) : Bool :=
  certificateWork p D ≤ boxAllowance settings && D.Z.length ≤ vertexAllowance settings

def diagnosticBase (p : ParrySourceParam) (settings : ℕ) : Option (NeighborData p) :=
  ((storedArtifactFor p.rel).bind (·.decode p)).orElse fun _ =>
    -- Bound matrix work before constructing uncached high-dimensional geometry.
    if p.rel.length > settings / 2 + 1 then none else neighborBounds p true

def acceptedAt (p : ParrySourceParam) (settings : ℕ) : Option (NeighborData p × Bool) := do
  let base ← diagnosticBase p settings
  if certificateWork p base > boxAllowance settings then none else
    match (storedArtifactFor p.rel).bind (·.decode p) with
    | some D =>
      if !withinDiagnosticBudget p settings D then none else
        match neighborRecurrenceCandidate p D with
        | some first =>
          if neighborCheck p first then some (first, false)
          else if neighborCheck p D then some (D, true) else searchedAccepted p settings 2
        | none => if neighborCheck p D then some (D, true) else searchedAccepted p settings 2
    | none => searchedAccepted p settings 2

def multiplicityAt (settings : ℕ) (p : ParrySourceParam) : String :=
  match acceptedAt p settings with
  | some (D, cached) => s!"    multiplicity-one: ACCEPTED; stored={cached}; vertices={D.Z.length}"
  | none => "    multiplicity-one: use more compute; no accepted certificate at these settings"

/-- One row: source-stage execution and produced artifacts. No supplied-law verdict. -/
def rowReport (label : String) (rel : List ℤ) (settings : ℕ := 4) : String :=
  label ++ " " ++ reprStr rel ++ "\n" ++
    match hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
    | .error _ =>
      "  source stage: METHOD LIMIT (PROVED: beta inversion impossible at any budget; spectrum undetermined)\n" ++
      "  chain: stopped at stage 0 (beta-inverse); every later stage fails outright"
    | .ok inv =>
      match _hc : classifyRelationFromInverse rel inv budget with
      | .lawFails _ => "  source stage: METHOD LIMIT (certified source obstruction; spectrum undetermined)\n  chain: stopped at stage 0"
      | .budgetExhausted n =>
        "  source stage: INCONCLUSIVE, COVERAGE NOT ESTABLISHED FOR THIS ROW (no certificate within " ++ reprStr n ++ " candidates; too far in to calculate here)\n" ++
        "  chain: beta-inverse ok; stopped at stage 1 (certificate: budget exhausted)"
      | .certified C hcheck =>
        let p : ParrySourceParam := ParrySourceParam.ofCertified rel inv hinv C hcheck
        "  source stage: CHECKED (accepted source artifact)\n" ++
        "  chain: beta-inverse ok; certificate ok; Parry data ok: digits " ++ reprStr p.scan.digits ++
          ", N = " ++ reprStr p.scan.N ++ ", wrap " ++ reprStr p.scan.wrap ++ "\n" ++
        "         sigma = " ++ reprStr (substitutionWords p.scan) ++ "\n" ++
        "         weight module: HNF basis " ++ reprStr (weightModuleBasis p) ++
          ", index in the ring " ++ reprStr (weightModuleIndex p) ++ "\n" ++
        (match weightTraceDual p with
          | none => "         trace dual: none (the weights do not span a full-rank module)\n"
          | some C =>
            "         trace-dual basis (power-basis coords): " ++ reprStr (C.toList.map (·.toList)) ++ "\n" ++
            "         dual basis interpreted exactly at the certified root; power basis [1,beta,...], polynomial " ++ reprStr (Foundations.RootIsolation.quotientRelationPolynomial rel).coeffs ++ "\n") ++
        "         beta-primary local factors at the primes of |rel0|: " ++
          (match betaPrimes ⟨rel.length, rel.map Neg.neg⟩ with
            | [] => "none (beta is a unit)"
            | ps => reprStr ps) ++ "\n" ++
        "         row geometric conclusion: strong coincidence, gap-rank descent, compact MT subtiles, completed GIFS" ++ "\n" ++
        "         broad target: PT x R modulo the exact diagonal return lattice (non-unit capable)" ++ "\n" ++
        boundaryAuditReport p {} (multiplicityAt settings) spectralReportLines


/-- Flush each stage so a redirected transcript identifies the active computation. -/
def emitLine (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- Emit proposals as well as the checked cached route, including full exact artifacts. -/
def emitSearch (label : String) (rel : List ℤ) (settings : ℕ := 4) : IO Unit := do
  emitLine s!"BEGIN {label} {rel}: row report; graphFuel={settings}; precisionLevels=2; boxAllowance={boxAllowance settings}; vertexAllowance={vertexAllowance settings}"
  emitLine (rowReport label rel settings)
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => emitLine "SEARCH no inverse"
  | .ok inv =>
    match classifyRelationFromInverse rel inv budget with
    | .certified C hC =>
      let p := ParrySourceParam.ofCertified rel inv hi C hC
      match diagnosticBase p settings with
      | none =>
        if p.rel.length > settings / 2 + 1 then
          emitLine s!"SEARCH all routes: SETTINGS LIMIT; uncached geometry dimension {p.rel.length} > {settings / 2 + 1}"
        else emitLine "SEARCH bounds: no proposal from contraction/box-bound stage"
      | some base =>
        let work := certificateWork p base
        emitLine s!"SEARCH PREFLIGHT boxVectors={work}; stored/proposedVertices={base.Z.length}; sourceAlphabet={p.scan.N}"
        emitLine "BEGIN SEARCH conjectured recurrent-tail closed form"
        match neighborRecurrenceCandidate p base with
        | none => emitLine "SEARCH recurrent-tail closed form: MISS; guessed recurrence or positivity/residual check failed; using fallback"
        | some D =>
          let rows := neighborAdjacency (edgesOf p) D.Z
          emitLine s!"SEARCH recurrent-tail closed form: guess={reprStr (neighborRecurrenceGuess p.rel)}; positive={D.u.all (fun w => decide (0 < w))}; unitResidual={(recurrenceDriftResidual rows D.s D.u.toArray).all (· == 1)}"
          emitLine s!"SEARCH_ARTIFACT recurrent-tail closed form {(NeighborArtifact.encode D).toTokens}"
          if !withinDiagnosticBudget p settings D then
            emitLine "SEARCH recurrent-tail closed form: weights produced; full certificate recheck exceeds diagnostic settings"
          else emitLine s!"SEARCH recurrent-tail closed form: checked={neighborCheck p D}"
        for (route, candidate) in [
            ("strip resolvent closed form", fun (_ : Unit) => neighborCandidateClosedForm p 2 64),
            ("graph search", fun (_ : Unit) => neighborCandidateFast p settings 2),
            ("relation-field search", fun (_ : Unit) => neighborCandidateRingFast p settings 2 64)] do
          emitLine s!"BEGIN SEARCH {route}"
          if work > boxAllowance settings then
            emitLine s!"SEARCH {route}: SETTINGS LIMIT; seed/check box {work} > {boxAllowance settings}; no strip generation, BFS, or matrix solve attempted"
          else
            match candidate () with
            | none => emitLine s!"SEARCH {route}: no proposal; graphFuel={settings}; precisionLevels=2; maxBlockDimension=64"
            | some D =>
              if !withinDiagnosticBudget p settings D then
                emitLine s!"SEARCH {route}: SETTINGS LIMIT; proposed vertices {D.Z.length} > {vertexAllowance settings} or box allowance exceeded"
              else
                emitLine s!"SEARCH {route}: checked={neighborCheck p D}; vertices={D.Z.length}; rate={D.s}"
                emitLine s!"SEARCH_ARTIFACT {route} {(NeighborArtifact.encode D).toTokens}"
        if !withinDiagnosticBudget p settings base then
          emitLine s!"CACHED SETTINGS LIMIT; boxVectors={work}; vertices={base.Z.length}; expensive recheck deferred; use more compute"
        else
          match acceptedAt p settings with
          | none => emitLine "CACHED no accepted certificate at these settings; use more compute"
          | some (D, cached) =>
            emitLine s!"CACHED accepted stored={cached}; vertices={D.Z.length}; rate={D.s}"
            emitLine s!"CACHED_ARTIFACT {(NeighborArtifact.encode D).toTokens}"
    | _ => emitLine "SEARCH source not produced at these settings"

end CachedSearchExamples
end Substitutions
end Implementation

/-- Without arguments run the worked-example rows; integer arguments select one relation. -/
def main (args : List String) : IO Unit := do
  IO.println Implementation.Substitutions.projectLawReport
  (← IO.getStdout).flush
  if args.isEmpty then
    for (label, rel) in [
        ("golden", [1,1]), ("tribonacci", [1,1,1]),
        ("tetranacci", [1,1,1,1]), ("pentanacci", [1,1,1,1,1]),
        ("plastic", [1,1,0]), ("x^3=x^2+1", [1,0,1]),
        ("nonunit2", [2,2]), ("nonunit3", [3,3]), ("nonunit4", [4,4]),
        ("integer3", [3]), ("reciprocal3", [-1,3]),
        ("reciprocal4", [-1,4]), ("reciprocal10", [-1,10]),
        ("zero constant cubic", [0,0,1]), ("zero constant quadratic", [0,1]),
        ("reducible cubic", [2,1,1]), ("reducible quartic", [1,1,0,1]),
        ("outside modulus", [2,0,1]), ("negative conjugate", [3,-1]),
        ("cube root2", [2,0,0])] do
      Implementation.Substitutions.CachedSearchExamples.emitSearch label rel
  else
    Implementation.Substitutions.CachedSearchExamples.emitSearch "selected" (args.filterMap String.toInt?)
