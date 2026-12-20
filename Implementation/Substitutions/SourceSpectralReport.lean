import Implementation.Substitutions.SourceLawPhysicalSpectrum
import Implementation.Substitutions.SourceConfigurationSpectrum
import Implementation.Substitutions.ParrySingletonSpectrum
import Implementation.Substitutions.SourceAdelicEigenfunction

/-! Per-row spectral report lines, produced from the general declarations only.

* Eigenfunctions: for every row, the companion-solenoid characters and their exact translation
  frequencies (`coordinateAtlas`), certified by `character_eigenfunction` and
  `frequency_recipe_correct`; complete on the solenoid by `row_target_characters_complete`.
* Spectral completeness for every materialized row is the canonical Haar/Fourier theorem on the
  row spectral target, exposed by `SourceCoordinates.source_pureDiscrete`.  No external configuration
  provider is required at the row/law conclusion boundary. -/
namespace Implementation.Substitutions
open Foundations.Substitutions SourceCoordinates

/-- The general theorem at the integer-base instance. -/
theorem integerBase_pureDiscreteSpectra (p : ParrySourceParam) (hN : p.scan.N = 1) :
    Foundations.Substitutions.Geometry.PureDiscreteSpectra (singletonConjugacy p hN).koopman :=
  (singletonConjugacy p hN).pureDiscreteSpectra

def eigenfunctionLine (p : ParrySourceParam) : String :=
  let A := coordinateAtlas p
  "    eigenfunctions: companion-solenoid characters chi_(k,m): translation frequency " ++
    "(m . numerator_k)/(denominator) evaluated at beta, level k; certificate=character_eigenfunction / frequency_recipe_correct\n" ++
  "      numerator rows (power basis)=" ++ reprStr A.frequencyNumerators ++
    "; denominator=" ++ reprStr A.frequencyDenominator ++ "\n" ++
  "      inverse-beta matrix=" ++ reprStr A.inverseBetaMatrix ++
    "; tile labels and integer lengths=" ++ reprStr A.tileLabelsAndLengths ++ "\n" ++
  "      target completeness: row_target_characters_complete (characters dense in the solenoid L2)"

def spectralCompletenessLine (p : ParrySourceParam) : String :=
  "    spectral completeness: PURE DISCRETE SPECTRUM of the canonical row Haar/Fourier profile; " ++
    "certificate=source_pureDiscrete / CompanionSolenoid.pureDiscrete; characters complete " ++
    "(row_target_characters_complete)"

/-- A computable exact evaluation with its semantic character-value certificate. -/
structure ExactEigenfunctionEvaluation (p : ParrySourceParam)
    (seed : PhaseSeedCode) (request : FrequencyRequest) where
  frequency : ExactFrequency
  angle : ℚ
  frequency_eq : frequency = exactFrequency p request
  angle_eq : angle = seedCharacterAngle p seed request
  character_value : character p request (seedPhase p seed) =
    Complex.exp (2 * Real.pi * Complex.I * (angle : ℝ))

/-- Proof fields erase at runtime; the frequency and angle are rational computations. -/
def evaluateEigenfunction (p : ParrySourceParam) (seed : PhaseSeedCode)
    (request : FrequencyRequest) : ExactEigenfunctionEvaluation p seed request :=
  ⟨exactFrequency p request, seedCharacterAngle p seed request, rfl, rfl,
    seed_character_value p seed request⟩

/-- A stated rational seed, with one carry in each basis direction at the first two levels. -/
def reportSeed (p : ParrySourceParam) : PhaseSeedCode :=
  ⟨(List.range p.rel.length).map (fun i => ((i + 1 : ℕ) : ℚ) / 7),
    (List.range 2).map (fun k => (List.range p.rel.length).map
      (fun i => if i = k % p.rel.length then 1 else 0))⟩

/-- Basis characters at levels 0, 1 and 2 exhibit both refinement and non-unit denominators. -/
def reportRequests (p : ParrySourceParam) : List FrequencyRequest :=
  (List.range 3).flatMap fun k => (List.range p.rel.length).map fun j =>
    ⟨k, (List.range p.rel.length).map (fun i => if i = j then 1 else 0)⟩

def evaluatedEigenfunctionLines (p : ParrySourceParam) : String :=
  let seed := reportSeed p
  "    exact eigenfunction evaluations: chi_(k,m)(z) = exp(2*pi*i*(m . z_k))\n" ++
  "      phase seed=" ++ reprStr seed ++ "\n" ++
  String.intercalate "\n" ((reportRequests p).map fun request =>
    let E := evaluateEigenfunction p seed request
    "      chi_(" ++ reprStr request.level ++ "," ++ reprStr request.integerCoefficients ++
      "): frequency=(" ++ reprStr E.frequency.numerator ++ ")(beta)/(" ++
      reprStr E.frequency.denominator ++ ")(beta); value=exp(2*pi*i*" ++
      reprStr E.angle ++ "); finite-place support=" ++ reprStr (E.angle.den.primeFactors.sort (· ≤ ·))) ++
  "\n      certificates: frequency_recipe_correct; character_eigenfunction; seed_character_value; seed_character_eq_finiteChar"

/-- Exact evaluations of literal physical-tiling characters for an existing
realization instance. The physical spectrum proof is retained alongside the data. -/
structure PhysicalCharacterEvaluation (p : ParrySourceParam) (hN : p.scan.N = 1)
    (seed : PhaseSeedCode) (m : ℤ) where
  angle : ℚ
  value_correct : singletonPhysicalCharacter p hN m
      ((singletonPhysicalRealization p hN).realize (seedPhase p seed)) =
    Complex.exp (2*Real.pi*Complex.I*(angle : ℝ))
  eigenfunction : Foundations.FiniteAdelicCarrier.Executable.IsFlowEigenfunction (physicalTilingFlow p) (m : ℝ)
    (singletonPhysicalCharacter p hN m)
  physicalSpectrum : Foundations.Substitutions.Geometry.PureDiscreteSpectra
    (singletonPhysicalRealization p hN).spectrumComponent.profile

def evaluatePhysicalCharacter (p : ParrySourceParam) (hN : p.scan.N = 1)
    (seed : PhaseSeedCode) (m : ℤ) : PhysicalCharacterEvaluation p hN seed m where
  angle := (m : ℚ)*seedState p seed 0 (singletonBasisIndex p)
  value_correct := by
    simpa only [Rat.cast_mul, Complex.ofReal_mul] using
      singletonPhysicalCharacter_seed_value p hN m seed
  eigenfunction := singletonPhysicalCharacter_translation p hN m
  physicalSpectrum := (singletonPhysicalRealization p hN).pureDiscrete

def physicalSpectralReportLines (p : ParrySourceParam) : String :=
  if hN : p.scan.N = 1 then
    "\n    physical translation spectrum: PURE DISCRETE; legal unmarked endpoint tilings; certificate=singletonPhysicalRealization.pureDiscrete\n" ++
    String.intercalate "\n" (([-2,-1,0,1,2] : List ℤ).map fun m =>
      let E := evaluatePhysicalCharacter p hN (reportSeed p) m
      "      physical eigenfunction: frequency=" ++ reprStr m ++
        "; value=exp(2*pi*i*" ++ reprStr E.angle ++ "); coordinate=physical tile origin modulo 1") ++
    "\n      physical certificates: singletonPhysicalCharacter_translation; singletonPhysicalCharacter_seed_value; singletonPhysicalLawConclusion"
  else ""

def spectralReportLines (p : ParrySourceParam) : String :=
  eigenfunctionLine p ++ "\n" ++ evaluatedEigenfunctionLines p ++ "\n" ++ spectralCompletenessLine p ++ physicalSpectralReportLines p

end Implementation.Substitutions
