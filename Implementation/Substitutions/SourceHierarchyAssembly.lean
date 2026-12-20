import Implementation.Substitutions.SourceHierarchyDiscrepancy
import Implementation.Substitutions.ParryResearchCorpus
import Implementation.Substitutions.SourceCoordinateArtifacts
import Implementation.Substitutions.ParryBoundaryAudit

/-! Shared row assembly for general hierarchy development. Every stage uses
the same generated ParrySourceParam. No target list is copied, no law-admitted
shape is omitted, and no missing inverse is reported as settings exhaustion. -/
namespace Implementation.Substitutions
open Foundations Foundations.Substitutions Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open SourceCoordinates

structure HierarchyEdgeObservation where
  parent : ℕ
  child : ℕ
  prefixLabels : List ℕ
  suffixLabels : List ℕ
  prefixCoordinates : List ℤ
  deriving Repr

def hierarchyEdgeObservations (p : ParrySourceParam) : List HierarchyEdgeObservation :=
  ((finAlphabetTable p.scan.N).steps (hierarchySigma p)).map fun e =>
    ⟨e.parent.val,e.letter.val,e.pre.map Fin.val,e.suffix.map Fin.val,
      e.powerBasisDigit p.rel.length p.weight⟩

/-- Real word vertices in the integer power basis, retained in a single
left-to-right pass. Evaluating them at beta gives the actual tile endpoints. -/
def hierarchyWordVertices (p : ParrySourceParam) (w : List (Fin p.scan.N)) :
    List (ℕ × List ℤ) :=
  ((w.foldl (fun (st : List ℤ × List (ℕ × List ℤ)) b =>
      (zadd p.rel.length st.1 (p.weight b),(b.val,st.1) :: st.2))
    (zzero p.rel.length,[])).2).reverse

def hierarchyAssemblyReport (p : ParrySourceParam) (depth : ℕ := 2) : String :=
  let word := substituteIterate (hierarchySigma p) depth ⟨0,p.scan_pos⟩
  "rel=" ++ reprStr p.rel ++ " law=certificate-checked\n" ++
  "  data=" ++ reprStr p.scan ++ "\n" ++
  "  allParentOccurrences=" ++ reprStr (hierarchyEdgeObservations p) ++ "\n" ++
  "  actualInflationWord(depth,labels)=" ++ reprStr (depth,word.map Fin.val) ++ "\n" ++
  "  actualWordVertices(label,integerPowerBasisCoordinates)=" ++ reprStr (hierarchyWordVertices p word) ++ "\n" ++
  "  spectralCoordinateAtlas=" ++ reprStr (coordinateAtlas p) ++ "\n" ++
  "  derivedForEveryValidHierarchy=stable-series-summability,integral-solenoid-bonding,translation-equivariance,index-relabeling-invariance,same-supertile-mark-independence,uniform-legal-segment-contraction,integer-word-displacement-evaluation\n" ++
  "  broadCompactTarget=PTxR/diagonal-return-lattice;packing+cocompactness law-total\n" ++
  "  pending=unmarked-configuration-quotient,address-inverse,a.e.-measure-transfer;source-PDS-not-emitted\n" ++
  boundaryAuditReport p

def hierarchyRelationReport (rel : List ℤ) (depth : ℕ := 2)
    (certificateBudget : ℕ := 24) : String :=
  match hi : constructBetaInverse ⟨rel.length,rel.map Neg.neg⟩ with
  | .error _ => "rel=" ++ reprStr rel ++ " status=beta-inverse-obstruction"
  | .ok inv => match classifyRelationFromInverse rel inv certificateBudget with
    | .lawFails _ => "rel=" ++ reprStr rel ++ " status=law-fails"
    | .budgetExhausted n => "rel=" ++ reprStr rel ++ " status=certificate-budget-inconclusive candidates=" ++ reprStr n
    | .certified C hc => hierarchyAssemblyReport (ParrySourceParam.ofCertified rel inv hi C hc) depth

/-- Staged explicit invocation over the ONE shared corpus. The retained file
contains every selected row and its stage status; range limits are resources,
not mathematical exclusions or a replacement target list. -/
def hierarchyCorpusRun (start count depth : ℕ) (path : String)
    (certificateBudget : ℕ := 24) : IO Unit := do
  let targets := parryShowcaseRels
  let rows := (targets.drop start).take count
  let lines := ["retainedFullCorpusCount=" ++ reprStr neighborRingSweepRels.length ++
    "\nannotatedShowcase=" ++ reprStr parryShowcase ++
    "\nunresolvedRequestedAnnotations=" ++ reprStr parryShowcaseUnresolvedRequests ++
    "\ncertificateCandidatesPerRow=" ++ reprStr certificateBudget ++
    "\nrange=" ++ reprStr (start,rows.length,targets.length)]
  IO.FS.writeFile path (String.intercalate "\n" lines ++ "\n")
  for rel in rows do
    IO.FS.withFile path IO.FS.Mode.append fun h => h.putStrLn (hierarchyRelationReport rel depth certificateBudget)
    IO.println ("recorded rel=" ++ reprStr rel)

end Implementation.Substitutions
