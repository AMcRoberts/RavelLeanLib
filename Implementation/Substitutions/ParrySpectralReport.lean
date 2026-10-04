import Implementation.Substitutions.ParryConfigurationSpectrum
import Implementation.Substitutions.ParrySingletonSpectrum

/-! Per-row spectral report lines, produced from the general declarations only.

* Eigenfunctions: for every row, the companion-solenoid characters and their exact translation
  frequencies (`coordinateAtlas`), certified by `character_eigenfunction` and
  `frequency_recipe_correct`; complete on the solenoid by `row_target_characters_complete`.
* Spectral completeness for the *tiling flow*: stated through `ParryConfigurationConjugacy`.  The
  conjugacy is an input, so a row's pure discrete spectrum is reported exactly when a conjugacy has
  been constructed for it.  Today that is the integer-base instance; for every other row the report
  says that no conjugacy has been constructed and claims nothing. -/
namespace Implementation.Substitutions
open Foundations.Substitutions ParryCoordinates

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
  if p.scan.N = 1 then
    "    spectral completeness: PURE DISCRETE SPECTRUM of the configuration flow proved: " ++
      "ParryConfigurationConjugacy.pureDiscreteSpectra at singletonConjugacy (exact hierarchy " ++
      "homeomorphism), integerBase_pureDiscreteSpectra; characters complete (characters_complete)"
  else
    "    spectral completeness: no ParryConfigurationConjugacy constructed for this row (needs the " ++
      "degree-one configuration factor onto the solenoid); pure discrete spectrum of the tiling " ++
      "flow is NOT claimed"

def spectralReportLines (p : ParrySourceParam) : String :=
  eigenfunctionLine p ++ "\n" ++ spectralCompletenessLine p

end Implementation.Substitutions
