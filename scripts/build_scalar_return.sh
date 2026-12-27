#!/usr/bin/env bash
# Ravel Project, various models
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ${1:-} != --in-lake ]]; then
  for m in ExecutableCompletionTowers JetCarry; do
    if [[ ! -f .lake/build/lib/lean/Foundations/FiniteAdelicCarrier/$m.olean ]]; then
      lake build "Foundations.FiniteAdelicCarrier.$m"
    fi
  done
  if [[ ! -f .lake/build/lib/lean/Foundations/Spectral/CompanionAdelicFamily.olean ]]; then
    lake build Foundations.Spectral.CompanionAdelicFamily
  fi
  if [[ ! -f .lake/build/lib/lean/Foundations/Spectral/UnifiedCarrierGap.olean ]]; then
    lake build Foundations.Spectral.UnifiedCarrierGap
  fi
  if [[ ! -f .lake/build/lib/lean/Foundations/Substitutions/Dynamics/NoRealTrap.olean ]]; then
    lake build Foundations.Substitutions.Dynamics.NoRealTrap
  fi
  if [[ ! -f .lake/build/lib/lean/Foundations/Substitutions/Dynamics/PisotPrimitive.olean ]]; then
    lake build Foundations.Substitutions.Dynamics.PisotPrimitive
  fi
  if [[ ! -f .lake/build/lib/lean/Foundations/Substitutions/Dynamics/LinearCarrier.olean ]]; then
    lake build Foundations.Substitutions.Dynamics.LinearCarrier
  fi
  if [[ ! -f .lake/build/lib/lean/Foundations/Substitutions/AdelicSadic/Uniform.olean || ! -f .lake/build/lib/lean/Foundations/Substitutions/AdelicSadic/InternalAction.olean ]]; then
    lake build Foundations.Substitutions.AdelicSadic.Uniform Foundations.Substitutions.AdelicSadic.InternalAction
  fi
  for module in NativeMass NeutralZeroGap SpectralQuadratic; do
    if [[ ! -f .lake/build/lib/lean/Foundations/Substitutions/Model/$module.olean ]]; then
      lake build "Foundations.Substitutions.Model.$module"
    fi
  done
  exec lake env bash scripts/build_scalar_return.sh --in-lake
fi
base=Foundations/NumberTheory/AbelianSurfaces/Scalar
dest=.lake/build/lib/lean
mkdir -p "$dest/$base"
compile() {
  local m=$1
  shift
  local output="$dest/$m.olean"
  mkdir -p "$(dirname "$output")"
  local dep
  if [[ ${REBUILD:-0} != 1 && $output -nt $m.lean && $output -nt lean-toolchain && $output -nt lake-manifest.json ]]; then
    local clean=1
    for dep in "$@"; do
      [[ $output -nt $dest/$base/$dep.olean ]] || clean=0
    done
    if [[ $clean == 1 ]]; then return; fi
  fi
  lean -j 4 -DautoImplicit=false -o "$output" "$m.lean"
}
compile "Foundations/CompanionCharpoly"
compile "Foundations/NumberTheory/AbelianSurfaces/Local"
compile "$base/Primary"
compile "$base/Elimination"
compile "$base/FiveDirections"
compile "$base/ManyDirections"
compile "$base/Alternating" FiveDirections
compile "$base/RankLift"
compile "$base/RankDetermination" RankLift
compile "$base/Open" FiveDirections
compile "$base/Taylor" Primary Elimination
compile "$base/Arithmetic" FiveDirections Taylor
compile "$base/Descent" Primary
compile "$base/Return" Arithmetic Descent
compile "$base/Resolution"
compile "$base/ExactLift" Resolution
compile "$base/Coefficients"
compile "$base/Assembly" Return Resolution
compile "$base/Support" Coefficients Assembly
compile "$base/Toric" Open
compile "$base/Determining" Toric Return
compile "$base/FieldReturn" Support Determining
compile "$base/TraceComparison"
compile "$base/GramSelection" TraceComparison
compile "$base/Pairing" TraceComparison
compile "$base/AdelicWords" Pairing RankDetermination ../../../FiniteAdelicCarrier/ExecutableCompletionTowers ../../../FiniteAdelicCarrier/JetCarry
compile "$base/Transport" AdelicWords Alternating
compile "$base/LocalComparison" Transport GramSelection
compile "$base/CoefficientTower" LocalComparison ../../../Spectral/CompanionAdelicFamily
compile "$base/PowerTrace"
compile "$base/SphericalWords" GramSelection Pairing
compile "$base/PowerSamples" PowerTrace SphericalWords
compile "$base/JointTests" PowerSamples RankDetermination
compile "$base/MiddleQuotient" LocalComparison JointTests
compile "$base/FrameSolver" MiddleQuotient
compile "$base/PrimitiveTransport" FrameSolver
compile "$base/SphericalIdentification" PrimitiveTransport
compile "$base/OldCharacters"
compile "$base/Inertia" OldCharacters
compile "$base/CharacterTower" OldCharacters
compile "$base/DeckSelection" CharacterTower
compile "$base/DeckSpecialization" DeckSelection
compile "$base/TaylorCells" DeckSpecialization
compile "$base/TaylorChambers"
compile "$base/TaylorProjection" TaylorChambers
compile "$base/TaylorTrace" TaylorProjection
compile "$base/TaylorCone" ExactLift
compile "$base/TaylorAugmentation" TaylorCone TaylorTrace TaylorCells
compile "$base/TaylorPrimary" TaylorAugmentation
compile "$base/TaylorFrame"
compile "$base/TaylorSimilitude" TaylorFrame JointTests
compile "$base/TaylorCosets"
compile "$base/BettiDomain"
compile "$base/BettiCochains" BettiDomain
compile "$base/BettiHecke" BettiCochains TaylorCosets
compile "$base/BettiSmooth" BettiHecke
compile "$base/BettiGlobal" BettiSmooth
compile "$base/BettiTower" BettiGlobal
compile "$base/BettiConstituent" BettiTower
compile "$base/BettiAdelization" BettiConstituent
compile "$base/BettiQuotient" BettiAdelization
compile "$base/BettiWeight" BettiDomain
compile "$base/BettiSections" BettiWeight BettiAdelization
compile "$base/BettiSource" BettiSections
compile "$base/BettiReturn" BettiSource Assembly
compile "$base/BettiSpin" ../Local
compile "$base/BoundaryPrime"
compile "$base/BoundaryCommutator" BoundaryPrime BettiDomain
compile "$base/BoundaryExclusion" BoundaryCommutator PowerSamples
compile "$base/BettiSpherical" BettiReturn
compile "$base/BettiComparison" BettiSpherical
compile "$base/BettiAnalytic" BettiSource
compile "$base/BettiPrimary" BettiAnalytic BettiReturn
compile "Foundations/FaddeevLeVerrierQ"
compile "Foundations/Spectral/ExactQCharpoly" ../../../FaddeevLeVerrierQ
compile "$base/SurfacePoints"
compile "$base/TateTower"
compile "$base/TateDual" TateTower
compile "$base/SurfaceRealization" SurfacePoints TateDual
compile "$base/TateBasis" TateDual
compile "$base/SurfaceMatrix" SurfaceRealization TateBasis
compile "$base/ArithmeticDiagram" Assembly
compile "$base/JetKernel" ArithmeticDiagram ExactLift
compile "$base/ArithmeticSeparator" JetKernel RankLift
compile "$base/ArithmeticFibre" ArithmeticSeparator
compile "$base/ExecutableSeparator" ArithmeticFibre ../../../Spectral/ExactQCharpoly
compile "$base/DiagramReturn" ArithmeticFibre
compile "$base/GeometricRows" DiagramReturn BettiPrimary Support
compile "$base/DiagramGlobal" GeometricRows
compile "$base/DiscreteOccurrence"
compile "$base/SphericalOccurrence" DiscreteOccurrence
compile "$base/AutomorphicHilbert" SphericalOccurrence
compile "$base/AdelicSpectrum" AutomorphicHilbert BettiSource
compile "$base/SpinDescent" Pairing
compile "$base/SpinTransfer" SpinDescent SphericalWords
compile "$base/AdelicContinuity" AdelicSpectrum BettiAnalytic
compile "$base/CuspOrbits" AdelicContinuity
compile "$base/CuspOccurrence" CuspOrbits
compile "$base/ConstantTerms" CuspOccurrence
compile "$base/DiagramOccurrence" ConstantTerms DiagramGlobal
compile "$base/SpinReciprocity" BettiSpin BettiDomain
compile "$base/SurfaceSpin" SpinReciprocity SurfaceMatrix
compile "$base/DivisionPrinciple"
compile "$base/GeometricBase" SurfacePoints
compile "$base/GeometricDivision" GeometricBase DivisionPrinciple
compile "$base/SurfaceInput" SurfaceSpin DiagramOccurrence GeometricDivision
compile "$base/AbsoluteFrobenius"
compile "$base/SurfaceFrobenius" AbsoluteFrobenius SurfacePoints
compile "$base/FrobeniusIndependence" AbsoluteFrobenius
compile "$base/PlaceIndependence" SurfaceFrobenius FrobeniusIndependence
compile "$base/CoefficientEmbedding"
compile "$base/PlaceSystem" SurfaceFrobenius CoefficientEmbedding SurfaceSpin
compile "$base/PeriodEnergy" ConstantTerms
compile "$base/PeriodSpan" PeriodEnergy Support
compile "$base/SurfaceOccurrence" SurfaceInput PlaceIndependence PlaceSystem
compile "$base/SurfaceIntegral" SurfaceMatrix PowerSamples
compile "$base/SurfaceDescent" SurfaceIntegral SpinTransfer
compile "$base/ExteriorDescent" Alternating
compile "$base/GeometricStabilizer" SurfacePoints
compile "$base/TateContinuity" GeometricStabilizer SurfaceIntegral
compile "$base/PeriodGeometry" PeriodSpan DiagramOccurrence
compile "$base/DirectSpectrum" PeriodGeometry SurfaceOccurrence
compile "$base/DirectSurface" DirectSpectrum
compile "$base/FiniteDescent" SurfaceDescent PlaceSystem
compile "$base/CriticalPeriod" PeriodEnergy
compile "$base/PeriodPacking" BettiWeight
compile "$base/PeriodTangent" BettiWeight
compile "$base/PeriodScale" PeriodPacking PeriodTangent CriticalPeriod
compile "$base/RadicalMotion" SurfaceInput PeriodScale
compile "$base/QuotientDifferential" RadicalMotion
compile "$base/RealMotion" QuotientDifferential
compile "$base/MotionCharacter" RealMotion
compile "$base/MovingChart" MotionCharacter
compile "$base/VerticalMotion" MovingChart
compile "$base/PeriodWindow" RealMotion
compile "$base/JointWords" Support ArithmeticFibre
compile "$base/WordDescent" JointWords FiniteDescent
compile "$base/OrbitTower" TateContinuity PlaceSystem
compile "$base/OrbitMatrices" OrbitTower JointWords
compile "$base/OrbitSpin" OrbitMatrices SurfaceInput
compile "$base/FiniteLocal"
compile "$base/AdeleTopology" FiniteLocal BettiDomain
compile "$base/GroupTopology" AdeleTopology BettiSections
compile "$base/SectionDifferential" VerticalMotion
compile "$base/FramePaths" SectionDifferential
compile "$base/UnitaryLift" FramePaths
compile "$base/CompactWeight" UnitaryLift
compile "$base/SectionJet" CompactWeight
compile "$base/PathRegularity" SectionJet
compile "$base/OrbitRegularity" PathRegularity
compile "$base/ShearGroup" SectionJet
compile "$base/AnalyticOrbit" OrbitRegularity ShearGroup
compile "$base/AnalyticScale" AnalyticOrbit PeriodWindow
compile "$base/DiagramScale" AnalyticScale PeriodGeometry
compile "$base/QuotientVolume" PeriodWindow
compile "$base/UniformVolume" QuotientVolume
compile "$base/TranslatedVolume" UniformVolume
compile "$base/PackedVolume" TranslatedVolume
compile "$base/ExpandingRadical" ShearGroup
compile "$base/RadicalChart" PackedVolume ExpandingRadical
compile "$base/HaarShift" RadicalChart
compile "$base/AdelicVolume" HaarShift
compile "$base/ChartSupport" AdelicVolume
compile "$base/ChartVanishing" ChartSupport DiagramScale
compile "$base/RootElimination" ChartVanishing
compile "$base/RealCoordinates" RootElimination
compile "$base/ChartInterior" RealCoordinates
compile "$base/AnalyticCuspidality" ChartInterior GroupTopology
compile "$base/KernelAverage" DiagramReturn
compile "$base/KernelDiagram" KernelAverage
compile "$base/OrbitTaylor" OrbitSpin KernelDiagram
compile "$base/OrbitGrowth" OrbitTaylor
compile "$base/RationalFrobenius" OrbitGrowth PlaceIndependence
compile "$base/CommonRationalPlace" RationalFrobenius
compile "$base/SpinRestriction" CommonRationalPlace
compile "$base/CuspidalSurface" AnalyticCuspidality DirectSurface SpinRestriction
compile "$base/OrbitFrame" OrbitGrowth
compile "$base/IntegralInsertion" AdeleTopology OrbitFrame
compile "$base/TateTranslations" IntegralInsertion BettiTower
compile "$base/OrbitIntertwining" TateTranslations
compile "$base/OrbitProjector" OrbitIntertwining
compile "$base/GeneralLinearBetti" OrbitProjector
compile "$base/PolarizedTranslation" GeneralLinearBetti
compile "$base/SymplecticRestriction" PolarizedTranslation
compile "$base/IdeleSeparation" IntegralInsertion
compile "$base/DiscreteCharacters"
compile "$base/BettiCharacter" BettiTower
compile "$base/DeterminantCharacter" DiscreteCharacters IdeleSeparation PolarizedTranslation
compile "$base/ComponentClasses" BettiCharacter
compile "$base/ZeroNaturality" ComponentClasses SymplecticRestriction
compile "$base/StageDetector" DeterminantCharacter
compile "$base/MarkedReturn" StageDetector BettiCharacter
compile "$base/OrbitCohomology" ZeroNaturality MarkedReturn
compile "$base/SymplecticLevels" OrbitCohomology
compile "$base/SymplecticMarks" SymplecticLevels
compile "$base/SymplecticReturn" SymplecticMarks
compile "$base/RadialSpin" BettiSpin ../../../CompanionCharpoly
compile "$base/RadialProduct" RadialSpin
compile "$base/SpectrumChange" RadialProduct BettiDomain
compile "$base/OrbitSpectrum" SpectrumChange SpinRestriction
compile "$base/SpectralReadback" OrbitSpectrum
compile "$base/ChamberRecursion" RadialProduct
compile "$base/GlobalDetermination" ChamberRecursion OrbitSpectrum
compile "$base/CuspidalSpectrum" CuspidalSurface GlobalDetermination SpectralReadback
compile "$base/PacketDensity" GramSelection SpinTransfer
compile "$base/PacketTests" PacketDensity SpinRestriction
compile "$base/AbsolutePacketTests" PacketTests TateContinuity FiniteDescent
compile "$base/SurfacePackets" AbsolutePacketTests
compile "$base/PacketPowers" SurfacePackets PowerSamples
compile "$base/CyclicDetector"
compile "$base/DetectorPole" CyclicDetector
compile "$base/DetectorDegrees" DetectorPole
compile "$base/IdealSeries"
compile "$base/IdealEuler" IdealSeries
compile "$base/PrimeFibres" IdealEuler
compile "$base/WeightedEuler" PrimeFibres DetectorDegrees
compile "$base/ResidueFibres" WeightedEuler
compile "$base/ResidueCycles" ResidueFibres
compile "$base/DistinctReductions" PrimeFibres
compile "$base/DetectorFields" DistinctReductions ResidueCycles SurfaceFrobenius
compile "$base/FrobeniusCycles" DetectorFields
compile "$base/CyclicCoverage" FrobeniusCycles PacketPowers
compile "$base/GoodPrimeComparison" CyclicCoverage
compile "$base/GoodPrimeDescent" GoodPrimeComparison
compile "$base/GoodSelfTwist" GoodPrimeDescent ExteriorDescent
compile "$base/GoodBoundary" GoodPrimeComparison BoundaryExclusion
compile "$base/ThreeMatrices" PacketTests
compile "$base/ResidualPacket" GoodBoundary GoodSelfTwist ThreeMatrices
compile "$base/ResidualTwist" ResidualPacket
compile "$base/DeepPowers" ResidualPacket
compile "$base/DeepImage" DeepPowers
compile "$base/DeepGenerators" DeepImage ResidualTwist
compile "$base/DeepDescent" DeepGenerators
compile "$base/CarrierSpan" DeepDescent
compile "$base/DeepDensity" CarrierSpan
compile "$base/ToricChain" CarrierSpan
compile "$base/AbsoluteSplit" DeepDensity
compile "$base/FrameIndex" DeepDescent
compile "$base/FrameFields" FrameIndex
compile "$base/GeometricFrame" FrameFields OrbitFrame
compile "$base/FrameReturns" GeometricFrame
compile "$base/FrameComparison" FrameReturns
compile "$base/TorsionOrbit" FrameComparison
compile "$base/ScalarCorners" TorsionOrbit
compile "$base/QuotientReturn" ScalarCorners
compile "$base/ReturnSpan" QuotientReturn
compile "$base/IsogenyTargets" ReturnSpan
compile "$base/OrbitIsogeny" IsogenyTargets
compile "$base/QuotientSections" OrbitIsogeny
compile "$base/GeometricEnd" QuotientSections
compile "$base/IsogenySequence" GeometricEnd
compile "$base/AbsoluteOrbit" IsogenySequence
compile "$base/FiniteMultiplication" AbsoluteOrbit
compile "$base/TranslationCharts" FiniteMultiplication
compile "$base/TranslationCommutator" TranslationCharts
compile "$base/PolarizedTateMatrix" PolarizedTranslation SurfaceInput
compile "$base/TranslationFrameRefinement" TranslationCommutator
compile "$base/TranslationTateForm" TranslationCommutator PolarizedTateMatrix
compile "$base/PolarizationDeckCharacter" TranslationFrameRefinement TranslationTateForm
compile "$base/FourfoldChart" TranslationCharts
compile "$base/AffineOrbit" FourfoldChart
compile "$base/AffineDescent" AffineOrbit
compile "$base/LocalReverse" AffineDescent
compile "$base/ChartRefinement" LocalReverse
compile "$base/ReverseSquares" ChartRefinement
compile "$base/InvariantLocalization" ReverseSquares
compile "$base/PrincipalImmersion" InvariantLocalization
compile "$base/InvariantOpen" PrincipalImmersion
compile "$base/ChartOpen" InvariantOpen
compile "$base/ChartIntersection" ChartOpen
compile "$base/OrbitGluing" ChartIntersection
compile "$base/GlobalReverse" OrbitGluing
compile "$base/SourceAtlas" GlobalReverse
compile "$base/GlobalProjection" SourceAtlas
compile "$base/OrbitFibres" GlobalProjection
compile "$base/OrbitBase" OrbitFibres
compile "$base/FourfoldPoints" OrbitBase
compile "$base/QuotientPoints" FourfoldPoints
compile "$base/RealizedOrbit" QuotientPoints
compile "$base/FiniteProjection" RealizedOrbit
compile "$base/FreeTranslation" FiniteProjection
compile "$base/OrbitFlat" FreeTranslation
compile "$base/DeckPartition" OrbitFlat
compile "$base/TestTranslations" DeckPartition
compile "$base/SourceCoordinates" TestTranslations
compile "$base/OrbitCongruence" SourceCoordinates
compile "$base/DescendedOperations" OrbitCongruence
compile "$base/OrbitGroup" DescendedOperations
compile "$base/GroupSeparated" TestTranslations
compile "$base/ProperOrbit" OrbitGroup GroupSeparated
compile "$base/IntegralOrbit" ProperOrbit
compile "$base/OrbitIsogenyScheme" IntegralOrbit
compile "$base/FieldMotion" OrbitIsogenyScheme
compile "$base/OrbitMotion" FieldMotion
compile "$base/RationalPower" OrbitMotion
compile "$base/FixedBaseChange" OrbitMotion
compile "$base/FixedChart" RationalPower FixedBaseChange
pc=Foundations/Substitutions
compile "$pc/ComponentActions/IrreducibleOperator"
compile "$pc/Dynamics/PisotIrreducible"
compile "$pc/Dynamics/PisotTrapSpec" "../../../Substitutions/Dynamics/PisotIrreducible"
compile "$base/PisotAction" OrbitIsogenyScheme "../../../Substitutions/Dynamics/PisotIrreducible" "../../../Substitutions/ComponentActions/IrreducibleOperator"
compile "$base/PrincipalRecovery" PisotAction
compile "$base/PrincipalSpan" PrincipalRecovery
compile "$base/PisotTate" PrincipalSpan "../../../Substitutions/Dynamics/PisotTrapSpec"
compile "$base/SingleReturn" PisotTate
compile "$base/PisotWords" SingleReturn
compile "$base/TorsionSaturation" PisotWords
compile "$base/FibreImage" TorsionSaturation SingleReturn
compile "$base/PisotTorsion" TorsionSaturation OrbitMotion
compile "$base/PersistentTorsion" PisotTorsion
compile "$base/TateDichotomy" PersistentTorsion
compile "$base/UniversalIncidence" TateDichotomy
compile "$base/RationalGenerators" FixedChart
compile "$base/InvariantDescent" RationalGenerators
compile "$base/ArithmeticChart" InvariantDescent
compile "$base/ArithmeticOverlap" ArithmeticChart
compile "$base/ArithmeticAtlas" ArithmeticOverlap
compile "$base/ArithmeticGluing" ArithmeticAtlas
compile "$base/EffectiveField" ArithmeticGluing
compile "$base/LocalConjugacy" EffectiveField
compile "$base/FieldDescent" LocalConjugacy
compile "$base/SemilinearGroup" FieldDescent
compile "$base/ArithmeticTests" SemilinearGroup
compile "$base/ArithmeticGroup" ArithmeticTests
compile "$base/ArithmeticComparison" ArithmeticGroup
compile "$base/FieldProper" ArithmeticComparison
compile "$base/GeometricTower" FieldProper PersistentTorsion
compile "$base/ArithmeticIsogeny" GeometricTower
compile "$base/ArithmeticReturn" ArithmeticIsogeny UniversalIncidence
compile "$base/SmoothOrbit" ArithmeticReturn
compile "$base/PrincipalDescent" SmoothOrbit
compile "$base/ReturnCost" PrincipalDescent
compile "$base/DepthReturn" PrincipalDescent
compile "$base/CommonReturn" DepthReturn ReturnCost
compile "$base/BoundedKernels" IsogenySequence DescendedOperations ArithmeticComparison CommonReturn
compile "$base/MaximalReturn" CommonReturn
compile "$base/ArithmeticBack" MaximalReturn
compile "$base/IsogenyDifferential" ArithmeticIsogeny ArithmeticBack
compile "$base/IsogenyTangentIso" IsogenyDifferential
compile "$base/ArithmeticGrowth" ArithmeticBack
compile "$base/StableWindow" ArithmeticGrowth
compile "$base/PisotWindow" StableWindow
compile "$base/PrimeGrowth" PisotWindow
compile "$base/ColumnSeparation" PrimeGrowth
compile "$base/ThreeDirections" ColumnSeparation
compile "$base/StableBalance" ThreeDirections
compile "$base/ArithmeticExponent" StableBalance
compile "$base/PrimeBalance" ArithmeticExponent
compile "$base/ArithmeticCuts" PrimeBalance
compile "$base/MatchedCuts" ArithmeticCuts
compile "$base/CutRigidity" MatchedCuts
compile "$base/WindowComparison" CutRigidity
compile "$base/CutTransport" WindowComparison
compile "$base/CutMoment" CutTransport
compile "$base/AxialCollar" CutMoment ../../../Spectral/UnifiedCarrierGap
compile "$base/ArithmeticLoop" AxialCollar ../../../Substitutions/Dynamics/NoRealTrap
compile "$base/InflationTransport" ArithmeticLoop
compile "$base/SlowCut" InflationTransport
compile "$base/MovingThread" SlowCut
compile "$base/MatchLeftover" CutTransport MovingThread
compile "$base/InflationDrift" SlowCut
compile "$base/WidthDrift" InflationDrift
compile "$base/MovingInflation" WidthDrift MovingThread
compile "$base/MovingStrip" MovingInflation
compile "$base/WidthComparison" MovingStrip
compile "$base/ErrorAnnihilator" WidthComparison
compile "$base/StripAnnihilator" ErrorAnnihilator
compile "$base/PisotCancellation" StripAnnihilator
compile "$base/CyclicError" PisotCancellation
compile "$base/InflatedCollar" CyclicError
compile "$base/StripCount" InflatedCollar
compile "$base/FixedReturnPair" StripCount ../../../Substitutions/Dynamics/PisotPrimitive
compile "$base/ReturnPhase" FixedReturnPair
compile "$base/ReturnExpansion" ReturnPhase
compile "$base/ReturnCollision" ReturnExpansion
compile "$base/FixedChainTower" ReturnCollision
compile "$base/ReturnPrefixes" FixedChainTower
compile "$base/PlacedCoefficient" ReturnPrefixes
compile "$base/FramePhase" PlacedCoefficient
compile "$base/CarrierProjection" FramePhase ../../../Substitutions/Dynamics/LinearCarrier
compile "$base/PhaseTransport" CarrierProjection
compile "$base/CarrierCollision" PhaseTransport
compile "$base/IntegralCoercion" CarrierCollision
compile "$base/AdelicReadback" IntegralCoercion ../../../Substitutions/AdelicSadic/InternalAction
compile "$base/ResiduePlacement" AdelicReadback ../../../Substitutions/AdelicSadic/Uniform
compile "$base/PrefixGrowth" ResiduePlacement ReturnCost
compile "$base/FixedPrefix" PrefixGrowth
compile "$base/StationaryPrefix" FixedPrefix ArithmeticExponent
compile "$base/PrefixPrecision" StationaryPrefix
compile "$base/LatticeMass" PrefixPrecision ../../../Substitutions/Model/NativeMass ../../../Substitutions/Model/NeutralZeroGap
compile "$base/PrefixMass" LatticeMass ../../../Substitutions/Model/SpectralQuadratic
compile "$base/PrefixDistribution" PrefixMass
compile "$base/LossOrders" StationaryPrefix
compile "$base/PrefixEnergySum" LossOrders PrefixDistribution
compile "$base/PrefixSurvival" PrefixEnergySum
compile "$base/JointPrefixGap" PrefixSurvival
compile "$base/PrefixLift" JointPrefixGap
compile "$base/ExitCarrier" PrefixLift
compile "$base/LiftedCarrier" ExitCarrier
compile "$base/CoherentCarrier" LiftedCarrier
compile "$base/StableCarrier" CoherentCarrier
compile "$base/CarrierRank" StableCarrier
compile "$base/TowerVolume" CarrierRank
compile "$base/TowerHeight" IsogenyTangentIso TowerVolume
compile "$base/ChartLattice" TowerHeight
compile "$base/CanonicalTowerLattice" ChartLattice
compile "$base/InvariantIntegralModel" CanonicalTowerLattice
compile "$base/StepExponentStabilization" InvariantIntegralModel
compile "$base/KernelSaturation" StepExponentStabilization
compile "$base/TowerPullbackSquare" KernelSaturation
compile "$base/DivisibleSplitting" TowerPullbackSquare
compile "$base/TateModuleSplitting" DivisibleSplitting
compile "$base/TangentFiniteDim" TateModuleSplitting
compile "$base/TowerFiniteDim" TangentFiniteDim
compile "$base/TowerStepExponent" TowerFiniteDim
compile "$base/StalkTowerLattice" TowerStepExponent
compile "$base/InvariantStalkRing" StalkTowerLattice
compile "$base/FullRankTowerLattice" InvariantStalkRing
compile "$base/LatticeCovolumeHeight" FullRankTowerLattice
compile "$base/CanonicalTowerExponent" LatticeCovolumeHeight
compile "$base/CanonicalChartTrace" ArithmeticChart KernelSaturation
compile "$base/CanonicalChartStalk" CanonicalChartTrace
compile "$base/CanonicalChartStep" CanonicalChartStalk CanonicalTowerExponent DepthReturn
compile "$base/CanonicalTraceLattice" CanonicalChartStep
compile "$base/CanonicalLatticeTower" CanonicalTraceLattice
compile "$base/DescendedStepTrace" CanonicalLatticeTower
compile "$base/KernelRingStabilization" DescendedStepTrace
compile "$base/StepCotangentStabilization" KernelRingStabilization
compile "$base/TowerHeightStabilization" StepCotangentStabilization ArithmeticReturn
compile "$base/FinitePolarizationAssembly" PolarizationDeckCharacter TowerHeightStabilization
compile "$base/PolarizationLocalFrames" FinitePolarizationAssembly
compile "$base/PolarizationCubeCompletion" PolarizationLocalFrames
compile "$base/DualTowerLattice" TowerHeightStabilization
compile "$base/CanonicalDeterminantHeight" DualTowerLattice
compile "$base/TowerDimensionAndPresentation" CanonicalDeterminantHeight
compile "$base/CanonicalHeightBalance" TowerDimensionAndPresentation
compile "$base/CanonicalCotangentBridge" CanonicalHeightBalance
compile "$base/KernelCotangentIso" CanonicalCotangentBridge
compile "$base/IntegralRepCotangent" KernelCotangentIso
compile "$base/CodifferentDualIndex" IntegralRepCotangent
compile "$base/StepOriginSections" CodifferentDualIndex
compile "$base/DiffSpanDescent" StepOriginSections
compile "$base/IntegralCanonicalRing" DiffSpanDescent
compile "$base/IntegralCanonicalTower" IntegralCanonicalRing
compile "$base/IntegralCanonicalFull" IntegralCanonicalTower
compile "$base/IntegralCanonicalSeparation" IntegralCanonicalFull
compile "$base/IntegralCanonicalDual" IntegralCanonicalSeparation
compile "$base/IntegralCanonicalJoin" IntegralCanonicalDual
compile "$base/IntegralCanonicalConormal" IntegralCanonicalJoin
compile "$base/IntegralCanonicalStalk" IntegralCanonicalConormal
compile "$base/IntegralCanonicalPowerSeries" IntegralCanonicalStalk
compile "$base/IntegralCanonicalGeometric" IntegralCanonicalPowerSeries
compile "$base/IntegralCanonicalTaylor" IntegralCanonicalGeometric
compile "$base/IntegralCanonicalSpan" IntegralCanonicalTaylor SmoothOrbit
compile "$base/IntegralGermHeight" IntegralCanonicalSpan CanonicalHeightBalance
compile "$base/IntegralGermDiffSpan" IntegralCanonicalSpan
compile "$base/IntegralGermDivision"
compile "$base/IntegralGermFlat" IntegralGermDivision
compile "$base/IntegralGermRegular" IntegralGermFlat
compile "$base/IntegralGermDepth" IntegralGermRegular
compile "$base/IntegralGermFlatness" IntegralGermDepth
compile "$base/IntegralFormalGroupLaw" IntegralCanonicalTaylor
compile "$base/IntegralStalkTaylor" IntegralCanonicalSpan
compile "$base/IntegralComultiplication" IntegralFormalGroupLaw IntegralStalkTaylor
compile "$base/IntegralFormalGroupAxioms" IntegralComultiplication
compile "$base/IntegralTranslation" IntegralFormalGroupAxioms
compile "$base/IntegralQuotientNorm" IntegralTranslation
compile "$base/IntegralQuotientDerivation" IntegralQuotientNorm
compile "$base/IntegralQuotientPClosed" IntegralQuotientDerivation
compile "$base/IntegralQuotientTrace" IntegralQuotientPClosed
compile "$base/IntegralQuotientInvariants" IntegralQuotientTrace
compile "$base/IntegralQuotientLift" IntegralQuotientInvariants
compile "$base/IntegralQuotientModel" IntegralQuotientLift
compile "$base/IntegralQuotientCyclic" IntegralQuotientModel
compile "$base/IntegralQuotientAbstract" IntegralQuotientCyclic
compile "$base/IntegralQuotientBlock" IntegralQuotientAbstract
compile "$base/IntegralQuotientFGL" IntegralQuotientBlock
compile "$base/IntegralQuotientConstruct" IntegralQuotientFGL
compile "$base/IntegralQuotientKernel" IntegralQuotientConstruct
compile "$base/IntegralQuotientPoints" IntegralQuotientKernel
compile "$base/IntegralQuotientGroup" IntegralQuotientPoints
compile "$base/IntegralQuotientJacobian" IntegralQuotientGroup
compile "$base/IntegralQuotientSubgroup" IntegralQuotientJacobian
compile "$base/IntegralQuotientStep" IntegralQuotientSubgroup
compile "$base/IntegralFGLBaseChange" IntegralQuotientStep
compile "$base/IntegralQuotientDVR" IntegralFGLBaseChange IntegralCanonicalPowerSeries
compile "$base/IntegralFormalEndo" IntegralQuotientDVR
compile "$base/IntegralFormalTowerAbstract" IntegralFormalEndo
compile "$base/IntegralFormalTowerStab" IntegralFormalTowerAbstract
compile "$base/IntegralFormalGlobalHeight" IntegralFormalTowerStab StepExponentStabilization
compile "$base/IntegralOrbitFormalTower" IntegralFormalGlobalHeight TowerVolume TowerHeightStabilization
compile "$base/IntegralSmoothTaylor" IntegralCanonicalTaylor
compile "$base/IntegralSmoothFGL" IntegralSmoothTaylor IntegralQuotientDVR
compile "$base/IntegralFormalBaseChange" IntegralFormalGlobalHeight
compile "$base/IntegralRaynaudTate" TateModuleSplitting IntegralFormalBaseChange TowerHeightStabilization
compile "$base/IntegralWeilReciprocityBalance" IntegralRaynaudTate TowerHeightStabilization
compile "$base/IntegralRaynaudFrobeniusBridge" IntegralWeilReciprocityBalance
compile "$base/IntegralDirectFactorFiniteness" TowerHeightStabilization
compile "$base/PrincipalProductRetracts" IntegralDirectFactorFiniteness
compile "$base/PolarizationGraphQuotient" PrincipalProductRetracts
compile "$base/AutomorphicAbelianSurface" CuspidalSpectrum IntegralDirectFactorFiniteness
compile "$base/HistoryRepresentation" CarrierRank
compile "$base/FirstEntryContraction" HistoryRepresentation PrefixLift TowerHeightStabilization ToricChain
compile "$base/PrimitiveTraceReturn" FirstEntryContraction CommonReturn FibreImage
compile "$base/PrimitiveTraceEnergy" PrimitiveTraceReturn TranslationTateForm
compile "$base/MatchedTraceReturn" PrimitiveTraceEnergy MatchLeftover
compile "$base/MatchedTraceCyclic" MatchedTraceReturn
compile "$base/MatchedTraceComparison" MatchedTraceCyclic
compile "$base/MatchedForwardCover" MatchLeftover DivisibleSplitting
compile "$base/MatchedCharacterTransfer" MatchedTraceComparison MatchedForwardCover
compile "$base/MatchedCharacterFibre" MatchedCharacterTransfer
compile "$base/MatchedCharacterReturn" MatchedCharacterTransfer
compile "$base/MatchedCharacterCorrection" MatchedCharacterFibre MatchedCharacterReturn
compile "$base/PrimitiveTraceHistoryGap" MatchedCharacterCorrection
compile "$base/MatchedTraceStrip" PrimitiveTraceHistoryGap MatchedCharacterTransfer
compile "$base/PrimitiveTraceMultiplication" PrimitiveTraceHistoryGap
compile "$base/PrimitiveTraceTowerLaw" PrimitiveTraceReturn MatchedCharacterReturn
compile "$base/PrimitiveTraceGrades" PrimitiveTraceMultiplication PrimitiveTraceTowerLaw
compile "$base/StableTateInverse" TateModuleSplitting
compile "$base/FixedTraceCosets" MatchedCharacterCorrection
compile "$base/OrbitKernelClosure" MatchedForwardCover GeometricEnd StableCarrier
compile "$base/OrbitClosureScheme" OrbitKernelClosure
compile "$base/GeometricKernelClearing" MatchedForwardCover
compile "$base/FixedOrbitLinearSystem" OrbitKernelClosure PrimitiveTraceSections
compile "$base/OrbitCosetCharts" FixedTraceCosets OrbitKernelClosure TowerVolume
compile "$base/FiniteTateGraphs" PrimitiveTraceSections
compile "$base/FiniteTateGraphSchemes" FiniteTateGraphs OrbitClosureScheme
compile "$base/TraceAnnihilatorGraphs" FiniteTateGraphs FirstEntryContraction
compile "$base/PrimitiveTraceSupport" PrimitiveTraceGrades TraceAnnihilatorGraphs
compile "$base/PrimitiveTraceCarries" PrimitiveTraceSupport
compile "$base/PrimitiveTraceShifts" PrimitiveTraceCarries
compile "$base/PrimitiveTraceSlowColumns" PrimitiveTraceShifts
compile "$base/PrimitiveTraceTransverse" PrimitiveTraceSlowColumns
compile "$base/PrimitiveRectangleFrame" PrimitiveTraceTransverse
compile "$base/PairedTateGraphShift" PrincipalProductRetracts
compile "$base/InvariantFactorReturn" GeometricKernelClearing FiniteTateGraphs
compile "$base/PrimitiveTraceSections" PrimitiveTraceReturn PolarizationLocalFrames TowerVolume
compile "$base/FourInertia"
compile "$base/Curve249Word"
compile "$base/Curve249Evaluator"
compile "$base/Curve249Points" Curve249Evaluator
compile "$base/Curve249Count23" Curve249Points
compile "$base/Curve249Frobenius23" Curve249Count23 Curve249Word
compile "$base/Curve249Local11" Curve249Points
compile "$base" CarrierSpan DeepDensity ToricChain BoundedKernels AbsoluteSplit IsogenyDifferential IsogenyTangentIso TowerVolume TowerHeight ChartLattice CanonicalTowerLattice InvariantIntegralModel StepExponentStabilization KernelSaturation TowerPullbackSquare DivisibleSplitting TateModuleSplitting TangentFiniteDim TowerFiniteDim TowerStepExponent StalkTowerLattice InvariantStalkRing FullRankTowerLattice LatticeCovolumeHeight CanonicalTowerExponent CanonicalChartTrace CanonicalChartStalk CanonicalChartStep CanonicalTraceLattice CanonicalLatticeTower DescendedStepTrace KernelRingStabilization StepCotangentStabilization TowerHeightStabilization DualTowerLattice CanonicalDeterminantHeight TowerDimensionAndPresentation CanonicalHeightBalance CanonicalCotangentBridge KernelCotangentIso IntegralRepCotangent CodifferentDualIndex StepOriginSections DiffSpanDescent IntegralCanonicalRing IntegralCanonicalTower IntegralCanonicalFull IntegralCanonicalSeparation IntegralCanonicalDual IntegralCanonicalJoin IntegralCanonicalConormal IntegralCanonicalStalk IntegralCanonicalPowerSeries IntegralCanonicalGeometric IntegralCanonicalTaylor IntegralCanonicalSpan IntegralGermHeight IntegralGermDiffSpan IntegralGermDivision IntegralGermFlat IntegralGermRegular IntegralGermDepth IntegralGermFlatness IntegralFormalGroupLaw IntegralStalkTaylor IntegralComultiplication IntegralFormalGroupAxioms IntegralTranslation IntegralQuotientNorm IntegralQuotientDerivation IntegralQuotientPClosed IntegralQuotientTrace IntegralQuotientInvariants IntegralQuotientLift IntegralQuotientModel IntegralQuotientCyclic IntegralQuotientAbstract IntegralQuotientBlock IntegralQuotientFGL IntegralQuotientConstruct IntegralQuotientKernel IntegralQuotientPoints IntegralQuotientGroup IntegralQuotientJacobian IntegralQuotientSubgroup IntegralQuotientStep IntegralFGLBaseChange IntegralQuotientDVR IntegralFormalEndo IntegralFormalTowerAbstract IntegralFormalTowerStab IntegralFormalGlobalHeight IntegralOrbitFormalTower IntegralSmoothTaylor IntegralSmoothFGL IntegralFormalBaseChange IntegralRaynaudTate IntegralWeilReciprocityBalance IntegralRaynaudFrobeniusBridge IntegralDirectFactorFiniteness AutomorphicAbelianSurface MatchLeftover FourInertia Curve249Frobenius23 Curve249Local11 HistoryRepresentation ReturnPrefixes StripCount WidthComparison SlowCut AxialCollar WindowComparison PrimeBalance PrimeGrowth PrincipalDescent ArithmeticReturn UniversalIncidence FixedChart TateDichotomy OrbitIsogenyScheme OrbitGroup QuotientPoints InvariantLocalization AbsoluteOrbit IsogenyTargets FrameComparison ResidualTwist ResidualPacket GoodSelfTwist SurfacePackets CuspidalSpectrum SymplecticReturn SpectralReadback CuspidalSurface OrbitGrowth VerticalMotion PeriodWindow WordDescent OrbitSpin PeriodScale DirectSurface FiniteDescent TateContinuity PlaceIndependence PeriodSpan ExteriorDescent SurfaceOccurrence SurfaceDescent SurfaceMatrix ExecutableSeparator DiagramGlobal AdelicSpectrum SpinTransfer BettiPrimary BettiComparison BettiQuotient BettiReturn BettiSpin BoundaryExclusion TaylorCosets TaylorSimilitude TaylorPrimary Inertia DeckSpecialization SphericalIdentification CoefficientTower Alternating FieldReturn ManyDirections RankDetermination ExactLift TranslationCommutator PolarizedTateMatrix TranslationFrameRefinement TranslationTateForm FirstEntryContraction PrimitiveTraceReturn PolarizationDeckCharacter FinitePolarizationAssembly PrincipalProductRetracts PolarizationGraphQuotient PolarizationLocalFrames PolarizationCubeCompletion PrimitiveTraceEnergy PrimitiveTraceSections MatchedTraceReturn MatchedTraceCyclic MatchedTraceComparison MatchedForwardCover MatchedCharacterTransfer MatchedCharacterFibre MatchedCharacterReturn MatchedCharacterCorrection PrimitiveTraceHistoryGap MatchedTraceStrip PrimitiveTraceMultiplication PrimitiveTraceTowerLaw PrimitiveTraceGrades StableTateInverse FixedTraceCosets OrbitKernelClosure OrbitClosureScheme GeometricKernelClearing FixedOrbitLinearSystem OrbitCosetCharts FiniteTateGraphs FiniteTateGraphSchemes TraceAnnihilatorGraphs PrimitiveTraceSupport PrimitiveTraceCarries PrimitiveTraceShifts PrimitiveTraceSlowColumns PrimitiveTraceTransverse PrimitiveRectangleFrame PairedTateGraphShift InvariantFactorReturn
lean -j 4 -DautoImplicit=false scripts/ScalarAxioms.lean
