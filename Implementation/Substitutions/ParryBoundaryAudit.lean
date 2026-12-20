import Implementation.Substitutions.ParryFinalConclusion
import Implementation.Substitutions.SourceTilingBlock
import Implementation.Substitutions.SourceNeighborExamples

/-!
Per-row audit of the existing Boundary. Coverage proofs and execution results
are separate: a settings limit never erases an established component theorem.
Only claims actually present in the live Boundary/tiling chain are certified.
-/
namespace Implementation.Substitutions
open Foundations.Substitutions Foundations.Substitutions.Semantics
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

inductive BoundaryComponent where
  | inverse | rootCertificate | greedyChoice | coincidence
  | reachability | expansion | weightTransport | returnLattice
  | gammaDescent | compactSubtiles | completedGIFS | multipleTiling
  deriving Repr, DecidableEq

/-- These are the actual propositions carried by the existing component proofs. -/
def BoundaryComponent.Certified (p : ParrySourceParam) : BoundaryComponent → Prop
  | .inverse => constructBetaInverse ⟨p.rel.length,p.rel.map Neg.neg⟩ = .ok p.inverse
  | .rootCertificate => p.certificate.check = true
  | .greedyChoice => p.parryData.isSome = true
  | .coincidence => boundedCoincidence parrySchema () () p p.coincidenceBound = true
  | .reachability => Nonempty (UniversalConstructorReachability parrySchema () () p)
  | .expansion => Nonempty (UniversalConstructorExpansion parrySchema () () p)
  | .weightTransport => ExactWeightTransportValid (parryBoundary p).ring
      (parryBoundary p).substitution (parryBoundary p).weight
  | .returnLattice => Foundations.Substitutions.Dynamics.SubstitutionRecurrence.returnLattice
      (derivedSubstitution (parrySchema.at () ()) p) = ⊤
  | .gammaDescent => Foundations.RauzySubstitutionCombinatorics.anchoredDescentCoverage
      (parryConclusionWitness p).certificate.dual (parryConclusionWitness p).certificate.lowerFaces
      (Foundations.Substitutions.Geometry.ExactGamma.exactGammaStates
        (parryConclusionWitness p).family.ring (parryConclusionWitness p).certificate.substitution
        (parryConclusionWitness p).certificate.alphabetTable (parryConclusionWitness p).certificate.weight
        (parryConclusionWitness p).certificate.perron (parryConclusionWitness p).certificate.expanding)
  | .compactSubtiles => ∀ b, IsCompact ((parryConclusionWitness p).certificate.mtSubtile b)
  | .completedGIFS => ∀ b, (parryConclusionWitness p).certificate.mtSubtile b =
      (parryConclusionWitness p).certificate.mtRepresentation.completedRHS b
  | .multipleTiling => Nonempty (Foundations.RauzyTiling.MultipleTilingBlock.{0,0} (PT p))

theorem boundaryComponent_certified (p : ParrySourceParam) (c : BoundaryComponent) :
    c.Certified p := by
  cases c with
  | inverse => exact p.inverse_ok
  | rootCertificate => exact p.checked
  | greedyChoice => exact p.parryData_isSome
  | coincidence => exact parrySchema_boundedCoincidence () () p
  | reachability => exact ⟨(parryBoundary p).reachabilityLaw⟩
  | expansion => exact ⟨(parryBoundary p).expansionLaw⟩
  | weightTransport => exact (parryBoundary p).weight_valid
  | returnLattice => exact ParrySourceParam.derived_returnLattice () () p
  | gammaDescent => exact (parryConclusionWitness p).final.2.1
  | compactSubtiles => exact (parryConclusionWitness p).final.2.2.1
  | completedGIFS => exact (parryConclusionWitness p).final.2.2.2
  | multipleTiling => exact ⟨sourceMultipleTilingBlock p⟩

/-- Reuse the existing Boundary sufficiency at the actual relation. This
statement remains available even if a bounded execution cannot construct its
stage source within the requested settings. -/
theorem boundary_component_coverage_under_sourceLaw (rel : List ℤ)
    (hsource : ParrySourceParam.SourceLaw rel) :
    ∃ p : ParrySourceParam, p.rel = rel ∧ ∀ c : BoundaryComponent, c.Certified p := by
  obtain ⟨p,hp⟩ := (ParrySourceParam.stage_exists_iff_sourceLaw rel).2 hsource
  exact ⟨p,hp,boundaryComponent_certified p⟩

inductive ComponentExecution where
  | checked | recipeAvailable | notRequested
  | settingsLimit (work limit : ℕ)
  | checkerDisagreement
  deriving Repr

def BoundaryComponent.label : BoundaryComponent → String
  | .inverse => "beta inverse"
  | .rootCertificate => "root / orbit-bound certificate"
  | .greedyChoice => "exact greedy choice"
  | .coincidence => "first coincidence"
  | .reachability => "reachability"
  | .expansion => "Perron / canonical root"
  | .weightTransport => "ring weight transport"
  | .returnLattice => "return lattice"
  | .gammaDescent => "Gamma descent"
  | .compactSubtiles => "compact subtiles"
  | .completedGIFS => "completed tile equations"
  | .multipleTiling => "multiple tiling"

def ComponentExecution.describe : ComponentExecution → String
  | .checked => "verified"
  | .recipeAvailable => "recipe available"
  | .notRequested => "not requested"
  | .settingsLimit work limit =>
      "too expensive under settings (work=" ++ reprStr work ++ ", limit=" ++ reprStr limit ++ "); coverage retained"
  | .checkerDisagreement => "checker disagreement; coverage retained; implementation requires audit"

/-- The proposition is indexed by the actual source of this row, not a text tag. -/
structure BoundaryComponentDiagnostic (p : ParrySourceParam) where
  component : BoundaryComponent
  coverage : component.Certified p
  declaration : String
  execution : ComponentExecution
  data : String

structure BoundaryAuditSettings where
  coincidenceWork : ℕ := 100000
  deriving Repr

/-- Count the expanded words by substitution lengths, without expanding them. -/
def coincidenceWorkEstimate (p : ParrySourceParam) : ℕ :=
  let N := p.scan.N
  let words := (List.finRange N).map p.sigma
  let lengths := (List.range p.coincidenceBound).foldl (fun sizes _ =>
    words.map fun word => (word.map fun b => sizes.getD b.val 0).sum)
    (List.replicate N 1)
  lengths.sum ^ 2

def boundaryComponentDiagnostics (p : ParrySourceParam) (settings : BoundaryAuditSettings) :
    List (BoundaryComponentDiagnostic p) :=
  let mk := fun c declaration execution data =>
    (⟨c,boundaryComponent_certified p c,declaration,execution,data⟩ : BoundaryComponentDiagnostic p)
  let scan := p.scan
  let work := coincidenceWorkEstimate p
  let coincidenceExecution := if settings.coincidenceWork < work then
      ComponentExecution.settingsLimit work settings.coincidenceWork
    else if boundedCoincidence parrySchema () () p p.coincidenceBound then .checked
    else .checkerDisagreement
  [mk .inverse "ParrySourceParam.inverse_ok" .checked
      ("inverse-beta power-basis coordinates=" ++ reprStr ((List.finRange p.rel.length).map
        (invβ p.rel (qone p.rel)))),
   mk .rootCertificate "GreedyBoundCertificate.check / law_of_check" .checked
      ("relation=" ++ reprStr p.rel ++ "; root bracket=" ++
        reprStr (p.certificate.slab.lower,p.certificate.slab.upper) ++
        "; Stein margin=" ++ reprStr p.certificate.stein.margin),
   mk .greedyChoice "parryChoice_eq_classical / ParrySourceParam.parryData_eq" .checked
      ("digits=" ++ reprStr scan.digits ++ "; N=" ++ reprStr scan.N ++ "; wrap=" ++ reprStr scan.wrap),
   mk .reachability "ConstructorSemanticCertificate.reachabilityLaw" .recipeAvailable
      "bounded paths for this row's substitution",
   mk .expansion "ConstructorSemanticCertificate.expansionLaw" .recipeAvailable
      "Perron data, canonical root certificate, and equality of the expanding roots",
   mk .weightTransport "ConstructorSemanticCertificate.weight_valid" .recipeAvailable
      "exact transport in this row's relation ring and power basis",
   mk .returnLattice "ParrySourceParam.derived_returnLattice" .recipeAvailable
      "return lattice equals the full alphabet lattice",
   mk .coincidence "parrySchema_boundedCoincidence" coincidenceExecution
      ("exact index=" ++ reprStr p.coincidenceBound ++ "; work estimate=" ++ reprStr work),
   mk .gammaDescent "LawConclusionWitness.final / gammaDescent" .notRequested
      "every exact Gamma state has a finite descent address; no state query requested",
   mk .compactSubtiles "LawConclusionWitness.final" .recipeAvailable
      "compact subtile recipe: this row's ring, substitution, integer weights and exact images",
   mk .completedGIFS "LawConclusionWitness.final" .recipeAvailable
      "completed graph-directed equations for this row",
   mk .multipleTiling "source_multiple_tiling / sourceMultipleTilingBlock" .recipeAvailable
      "relative carrier is covered; constant positive degree off frontiers"]

def multiplicityPending (_ : ParrySourceParam) : String :=
  "    multiplicity-one: per-row neighbor certificate required"

def spectralPending (_ : ParrySourceParam) : String :=
  "    eigenfunctions: downstream row/adelic/window spectral arguments are total once this source exists " ++
  "(ParryLawCapabilityAudit)\n" ++
  "    spectral boundary: source coverage supplies LawSpectralBoundaryData; the canonical companion " ++
  "solenoid has Haar translation pure discrete spectrum (physical configuration conjugacy is separate)"

/-- The multiplicity and spectral lines are supplied by the caller: the default prints that they
are not computed here; `WorkedExamples_Cached` supplies the stored-witness verdict and the
general spectral report. -/
def boundaryAuditReport (p : ParrySourceParam) (settings : BoundaryAuditSettings := {})
    (multiplicity : ParrySourceParam → String := multiplicityPending)
    (spectral : ParrySourceParam → String := spectralPending) : String :=
  "  Boundary coverage for rel=" ++ reprStr p.rel ++ "\n" ++
  String.intercalate "\n" ((boundaryComponentDiagnostics p settings).map fun entry =>
    "    " ++ entry.component.label ++ ": coverage=certified; execution=" ++
      entry.execution.describe ++ "; certificate=" ++ entry.declaration ++ "\n      " ++ entry.data) ++
"\n" ++ multiplicity p ++ "\n" ++ spectral p

/-- Execution settings affect diagnostics, not mathematical component coverage. -/
theorem boundaryAudit_coverage_preserved (p : ParrySourceParam)
    (settings : BoundaryAuditSettings) (entry : BoundaryComponentDiagnostic p)
    (_h : entry ∈ boundaryComponentDiagnostics p settings) : entry.component.Certified p :=
  entry.coverage

end Implementation.Substitutions
