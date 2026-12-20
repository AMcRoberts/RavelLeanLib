import Implementation.Substitutions.RelationRootDiagnostics
import Foundations.Substitutions.Laws.RelationControls

/-! One retained corpus: original sweep, all WorkedExamples and local-place
challenge observations, and the existing degree-2 through degree-6 candidate
recipes. The diagnostic filter is not a proof of Law; row admission uses the
accepted certificate stages. Production never imports the Kitchen Sink. -/
namespace Implementation.Substitutions

def dtSweepRels : List (List ℤ) :=
  [ [1], [2], [3], [4], [5], [6], [7], [8],
    [1, 1], [1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 0],
    [-1, 8], [5, -2],
    [2, 1], [2, 2], [2, 3], [2, 4], [2, 5], [2, 6],
    [3, 1], [3, 2], [3, 3], [3, 4], [3, 5],
    [4, 1], [4, 2], [4, 3], [5, 1], [5, 2], [6, 1], [7, 1],
    [2, 1, 1], [2, 1, 2], [2, 2, 1], [2, 2, 2], [2, 3, 1], [2, 1, 3],
    [2, 3, 3], [2, 3, 4],
    [3, 1, 1], [3, 2, 1], [3, 1, 2], [3, 3, 3], [3, 2, 2],
    [4, 1, 1], [4, 2, 2], [5, 1, 1],
    [2, 1, 1, 1], [2, 2, 1, 1], [2, 1, 2, 1], [2, 1, 1, 2], [2, 2, 2, 2],
    [2, 3, 4, 5], [2, 2, 3, 4],
    [3, 1, 1, 1], [3, 3, 3, 3], [4, 1, 1, 1],
    [2, 1, 1, 1, 1], [2, 2, 1, 1, 1], [2, 1, 2, 1, 1], [2, 2, 2, 2, 2],
    [3, 1, 1, 1, 1], [3, 3, 3, 3, 3], [2, 3, 4, 5, 6],
    [1, 2, 1], [1, 3, 1], [1, 4, 1], [1, 1, 2], [1, 2, 2], [1, 3, 2], [1, 4, 2],
    [2, 4, 1], [3, 4, 1], [3, 5, 1], [1, 5, 2], [2, 5, 2],
    [1, 1, 1, 0], [1, 2, 1, 1], [1, 2, 2, 1], [1, 3, 2, 1], [2, 3, 2, 1],
    [1, 3, 3, 1], [2, 4, 3, 1], [1, 2, 3, 1] ,
    [1,0,1], [4,4], [-1,3], [-1,4], [-1,10],
    [0,0,1], [0,1], [1,1,0,1], [2,0,1], [3,-1],
    [4,2,6], [3,5,7], [1,0,0,1], [1,2,3,4,5] ]

def dtIdentityCandidates : List (List ℤ) :=
  ((List.range 3).flatMap fun a => (List.range 7).map fun b =>
    [-((a : ℤ) + 1), (b : ℤ) + 3]) ++
  ((List.range 3).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 3).map fun c => [(a : ℤ) + 1, (b : ℤ), (c : ℤ) + 1]) ++
  ((List.range 3).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 4).flatMap fun c => (List.range 3).map fun d =>
      [(a : ℤ) + 1, (b : ℤ), (c : ℤ), (d : ℤ) + 1]) ++
  ((List.range 2).flatMap fun a => (List.range 3).flatMap fun b =>
    (List.range 3).flatMap fun c => (List.range 3).flatMap fun d =>
      (List.range 2).map fun e =>
        [(a : ℤ) + 1, (b : ℤ), (c : ℤ), (d : ℤ), (e : ℤ) + 1]) ++
  -- signed relations (negative constant term) of length 3 and 4
  ((List.range 3).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 3).map fun c => [-((a : ℤ) + 1), (b : ℤ), (c : ℤ) + 1]) ++
  ((List.range 2).flatMap fun a => (List.range 4).flatMap fun b =>
    (List.range 4).flatMap fun c => (List.range 3).map fun d =>
      [-((a : ℤ) + 1), (b : ℤ), (c : ℤ), (d : ℤ) + 1])

def dtSiblingCandidates : List (List ℤ) :=
  ((List.range 2).flatMap fun a => (List.range 3).flatMap fun b =>
    (List.range 3).flatMap fun c => (List.range 3).flatMap fun d =>
      (List.range 3).map fun e =>
        [-((a : ℤ) + 1), (b : ℤ), (c : ℤ), (d : ℤ), (e : ℤ) + 1]) ++
  ((List.range 3).flatMap fun b => (List.range 3).flatMap fun c =>
    (List.range 3).flatMap fun d => (List.range 3).flatMap fun e =>
      (List.range 2).map fun f =>
        [-1, (b : ℤ), (c : ℤ), (d : ℤ), (e : ℤ), (f : ℤ) + 1])


def dtParryCensusRels : List (List ℤ) :=
  ((dtSweepRels ++ dtIdentityCandidates).filter dtGreedyInDomain).eraseDups

def dtDeepRels : List (List ℤ) :=
  (dtParryCensusRels ++ dtSiblingCandidates.filter dtGreedyInDomain).eraseDups

def neighborRingSweepRels : List (List ℤ) := (dtDeepRels ++ dtSweepRels).eraseDups

/-- Literature annotations concern the geometric beta-substitution flow,
not the symbolic shift and not a kernel spectral certificate. -/
inductive ShowcaseSpectrum where
  | pisotBetaFlow
  | pisotBetaFlowReduciblePresentation
  | unresolved
  deriving Repr, DecidableEq

structure ParryShowcaseRow where
  rel : List ℤ
  spectrum : ShowcaseSpectrum
  annotation : String
  source : String
  deriving Repr

/-- One execution selection; the full research corpus above is retained.
No admission failure is labelled non-PDS or mixed spectrum. The retained
sources do not bind those requested control categories to exact relations. -/
def parryShowcase : List ParryShowcaseRow :=
  [⟨[-1,8], .pisotBetaFlow, "Spectre signed Pisot beta; geometric-flow literature annotation",
      "dt-pools-raw.txt; Barge 1505.04408 Theorem 15"⟩,
   ⟨[2,3], .pisotBetaFlow, "mixed local branches, not mixed spectrum",
      "primary-root-isolation-sweep.txt; Barge Theorem 15"⟩,
   ⟨[1,1,1], .pisotBetaFlow, "tribonacci", "WorkedExamples.lean; Barge Theorem 15"⟩,
   ⟨[3,3], .pisotBetaFlow, "costly nonunit challenge", "WorkedExamples.lean; Barge Theorem 15"⟩,
   ⟨[4,4], .pisotBetaFlow, "costly nonunit challenge", "WorkedExamples.lean; Barge Theorem 15"⟩,
   ⟨[-2,0,1,3], .pisotBetaFlow, "signed zero-in-second-slot periodic challenge; accepted law in showcase execution",
      "dt-pools-raw.txt; parry-showcase-hierarchy-assembly.txt; Barge Theorem 15"⟩,
   ⟨[-2,1,0,3], .pisotBetaFlow, "distinct signed internal-zero periodic challenge; accepted law in showcase execution",
      "dt-pools-raw.txt; parry-showcase-hierarchy-assembly.txt; Barge Theorem 15"⟩,
   ⟨[-1,3], .pisotBetaFlow, "in-law non-(F) regression",
      "CLAUDE_DIARY.md two-letter spectrum entry; Barge Theorem 15"⟩,
   ⟨[1,1], .pisotBetaFlow, "Fibonacci regression", "WorkedExamples.lean; Barge Theorem 15"⟩,
   ⟨[1,1,0], .pisotBetaFlow, "plastic, extra Parry cyclotomic factor",
      "WorkedExamples.lean; Barge Theorem 15"⟩,
   ⟨[1,1,0,1], .pisotBetaFlowReduciblePresentation, "outside irreducibility: (X^2+1)(X^2-X-1), golden beta-flow",
      "WorkedExamples.lean reducible fixture; Barge Theorem 15"⟩,
   ⟨[2,1,1], .pisotBetaFlowReduciblePresentation, "outside irreducibility: (X-2)(X^2+X+1), integer beta-flow",
      "WorkedExamples.lean reducible fixture; Barge Theorem 15"⟩,
   ⟨[3,-1], .unresolved, "non-Pisot control; spectral status not inferred",
      "WorkedExamples.lean conjugate -2.30 annotation"⟩,
   ⟨[5,-2], .unresolved, "negative-top control; spectral status not inferred",
      "dtSweepRels; exact greedy diagnostics"⟩,
   ⟨[0,1], .unresolved, "zero-constant inverse-stage control, not a spectral verdict",
      "WorkedExamples.lean"⟩]

def parryShowcaseRels : List (List ℤ) := (parryShowcase.map (·.rel)).eraseDups

def parryShowcaseUnresolvedRequests : List String :=
  ["Exact relation/substitution bindings for negative mixed-spectrum controls",
   "Exact relation/substitution bindings for several known non-PDS controls; Thue-Morse is named in the docs but not bound to a relation's Parry rule"]

theorem parryShowcase_no_duplicate_rows : (parryShowcase.map (·.rel)).Nodup := by decide

theorem parryShowcase_size : parryShowcaseRels.length = 15 := by decide

end Implementation.Substitutions
