import PhysicsLogic.Papers.KohnSham1965.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kohn-Sham 1965

All 69 source claims and eight dependent routes retain the imported
Hohenberg-Kohn foundation, exact density-functional decomposition, local
exchange-correlation approximation, disjunct accuracy regimes, surface and
gap limitations, nonlocal and finite-temperature alternatives, spin
response, rapid-oscillation corrections, and the unknown exact potential.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KohnSham1965

open PhysicsLogic.Logic

namespace Fidelity

open Countermodels
open Countermodels.OrbitalDiagnostics
open Countermodels.ThermalDiagnostics
open MeasureTheory
open scoped Topology
open scoped BigOperators

universe
  uPotential uGroundState uDensity uPosition uOrbital uRegime
  uTemperature uField uMagnetization

def sharedVariationalDependencySteps : List StepId :=
  [.realizeSharedVariational, .stateExactSetup, .stateHkFoundation]

def localEffectivePotentialDependencySteps : List StepId :=
  [.deriveLocalEffectivePotential, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation]

def localOrbitalEquationsDependencySteps : List StepId :=
  [.deriveLocalOrbitalEquations, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation]

def localDensityReconstructionDependencySteps : List StepId :=
  [.deriveLocalDensityReconstruction, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation]

def localOrbitalAdmissibilityDependencySteps : List StepId :=
  [.deriveLocalOrbitalAdmissibility, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation]

def localGaugeDependencySteps : List StepId :=
  [.deriveLocalGauge, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation]

def localSolutionDependencySteps : List StepId :=
  [.deriveLocalSolution, .deriveLocalEffectivePotential, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation, .deriveLocalOrbitalEquations,
    .deriveLocalDensityReconstruction, .deriveLocalOrbitalAdmissibility,
    .deriveLocalGauge]

def localNormalizationDependencySteps : List StepId :=
  [.deriveLocalNormalization, .deriveLocalSolution,
    .deriveLocalEffectivePotential, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation, .deriveLocalOrbitalEquations,
    .deriveLocalDensityReconstruction, .deriveLocalOrbitalAdmissibility,
    .deriveLocalGauge]

def localEnergyFormulaDependencySteps : List StepId :=
  [.deriveLocalEnergyFormula, .deriveLocalSolution,
    .deriveLocalEffectivePotential, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation, .deriveLocalOrbitalEquations,
    .deriveLocalDensityReconstruction, .deriveLocalOrbitalAdmissibility,
    .deriveLocalGauge, .stateLocalEnergyCalculation]

def slaterComparisonDependencySteps : List StepId :=
  [.deriveSlaterComparison, .stateSlaterCalculation]

def secondGradientAccuracyDependencySteps : List StepId :=
  [.deriveSecondGradientAccuracy, .deriveLocalSolution,
    .deriveLocalEffectivePotential, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation, .deriveLocalOrbitalEquations,
    .deriveLocalDensityReconstruction, .deriveLocalOrbitalAdmissibility,
    .deriveLocalGauge, .stateSlowlyVarying,
    .stateSlowAccuracyCalculation]

def highDensityReliabilityDependencySteps : List StepId :=
  [.deriveHighDensityReliability, .deriveLocalSolution,
    .deriveLocalEffectivePotential, .stateHkFoundation,
    .stateUniversalDecomposition, .stateLocalXCFormula, .stateLocalStationary,
    .stateOccupiedCount, .stateLocalCalculation, .deriveLocalOrbitalEquations,
    .deriveLocalDensityReconstruction, .deriveLocalOrbitalAdmissibility,
    .deriveLocalGauge, .stateHighDensity,
    .stateHighAccuracyCalculation]

def surfaceFailureDependencySteps : List StepId :=
  [.deriveSurfaceFailure, .stateSurfaceSetup, .stateSurfaceAssessment]

def largeGapFailureDependencySteps : List StepId :=
  [.deriveLargeGapFailure, .stateLargeGap, .stateLargeGapAssessment]

def nonlocalSolutionDependencySteps : List StepId :=
  [.deriveNonlocalSolution, .stateHkFoundation, .stateNonlocalDecomposition,
    .stateNonlocalStationary, .stateNonlocalOccupiedCount,
    .stateNonlocalCalculation]

def nonlocalEnergyFormulaDependencySteps : List StepId :=
  [.deriveNonlocalEnergyFormula, .deriveNonlocalSolution, .stateHkFoundation,
    .stateNonlocalDecomposition, .stateNonlocalStationary,
    .stateNonlocalOccupiedCount, .stateNonlocalCalculation,
    .stateNonlocalEnergyCalculation]

def nonlocalSurfaceImprovedDependencySteps : List StepId :=
  [.deriveNonlocalSurfaceImproved, .deriveNonlocalSolution, .stateHkFoundation,
    .stateNonlocalDecomposition, .stateNonlocalStationary,
    .stateNonlocalOccupiedCount, .stateNonlocalCalculation,
    .stateNonlocalAssessment]

def correlationSurfaceCaveatDependencySteps : List StepId :=
  [.deriveCorrelationSurfaceCaveat, .deriveNonlocalSolution,
    .stateHkFoundation, .stateNonlocalDecomposition, .stateNonlocalStationary,
    .stateNonlocalOccupiedCount, .stateNonlocalCalculation,
    .stateNonlocalAssessment]

def thermalSolutionDependencySteps : List StepId :=
  [.deriveThermalSolution, .stateThermalStationary, .stateThermalCalculation]

def specificHeatFormulaDependencySteps : List StepId :=
  [.deriveSpecificHeatFormula, .stateLowTemperature,
    .stateSpecificHeatCalculation]

def spinResponseEquationDependencySteps : List StepId :=
  [.deriveSpinResponseEquation, .stateSpinSetup, .stateSpinCalculation]

def susceptibilityDependencySteps : List StepId :=
  [.deriveSusceptibility, .stateSpinSetup, .stateSpinCalculation]

def localSpinKernelDependencySteps : List StepId :=
  [.deriveLocalSpinKernel, .stateSpinSetup, .stateSpinCalculation]

def correctedXCDependencySteps : List StepId :=
  [.deriveCorrectedXC, .stateRapidSetup, .stateRapidCalculation]

def correctedPotentialDependencySteps : List StepId :=
  [.deriveCorrectedPotential, .stateRapidSetup, .stateRapidCalculation]

def firstOrderEnergyDependencySteps : List StepId :=
  [.deriveFirstOrderEnergy, .deriveCorrectedXC, .stateRapidSetup,
    .stateRapidCalculation, .stateSmallModification,
    .stateCorrectionEnergyCalculation]

def exactFormulationDependencySteps : List StepId :=
  [.deriveExactFormulation, .stateHkFoundation, .stateUniversalDecomposition,
    .stateExactSetup, .stateExactFunctional, .stateExactCalculation]

def exactEnergyFormulaDependencySteps : List StepId :=
  [.deriveExactEnergyFormula, .deriveExactFormulation, .stateHkFoundation,
    .stateUniversalDecomposition, .stateExactSetup, .stateExactFunctional,
    .stateExactCalculation]

def explicitPotentialObligationDependencySteps : List StepId :=
  [.deriveExplicitPotentialObligation, .deriveExactFormulation,
    .stateHkFoundation, .stateUniversalDecomposition, .stateExactSetup,
    .stateExactFunctional, .stateExactCalculation,
    .stateExplicitPotentialUnknown]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .exactSetup, expectedSteps := [.stateExactSetup] },
   { claim := .hkFoundation, expectedSteps := [.stateHkFoundation] },
   { claim := .sharedVariational, expectedSteps := sharedVariationalDependencySteps },
   { claim := .universalDecomposition, expectedSteps := [.stateUniversalDecomposition] },
   { claim := .localXCFormula, expectedSteps := [.stateLocalXCFormula] },
   { claim := .localStationary, expectedSteps := [.stateLocalStationary] },
   { claim := .occupiedCount, expectedSteps := [.stateOccupiedCount] },
   { claim := .localCalculation, expectedSteps := [.stateLocalCalculation] },
   { claim := .localEffectivePotential, expectedSteps := localEffectivePotentialDependencySteps },
   { claim := .localOrbitalEquations, expectedSteps := localOrbitalEquationsDependencySteps },
   { claim := .localDensityReconstruction, expectedSteps := localDensityReconstructionDependencySteps },
   { claim := .localOrbitalAdmissibility, expectedSteps := localOrbitalAdmissibilityDependencySteps },
   { claim := .localGauge, expectedSteps := localGaugeDependencySteps },
   { claim := .localSolution, expectedSteps := localSolutionDependencySteps },
   { claim := .localNormalization, expectedSteps := localNormalizationDependencySteps },
   { claim := .localEnergyCalculation, expectedSteps := [.stateLocalEnergyCalculation] },
   { claim := .localEnergyFormula, expectedSteps := localEnergyFormulaDependencySteps },
   { claim := .slaterCalculation, expectedSteps := [.stateSlaterCalculation] },
   { claim := .slaterComparison, expectedSteps := slaterComparisonDependencySteps },
   { claim := .slowlyVarying, expectedSteps := [.stateSlowlyVarying] },
   { claim := .highDensity, expectedSteps := [.stateHighDensity] },
   { claim := .slowAccuracyCalculation, expectedSteps := [.stateSlowAccuracyCalculation] },
   { claim := .highAccuracyCalculation, expectedSteps := [.stateHighAccuracyCalculation] },
   { claim := .secondGradientAccuracy, expectedSteps := secondGradientAccuracyDependencySteps },
   { claim := .highDensityReliability, expectedSteps := highDensityReliabilityDependencySteps },
   { claim := .surfaceSetup, expectedSteps := [.stateSurfaceSetup] },
   { claim := .surfaceAssessment, expectedSteps := [.stateSurfaceAssessment] },
   { claim := .surfaceFailure, expectedSteps := surfaceFailureDependencySteps },
   { claim := .largeGap, expectedSteps := [.stateLargeGap] },
   { claim := .largeGapAssessment, expectedSteps := [.stateLargeGapAssessment] },
   { claim := .largeGapFailure, expectedSteps := largeGapFailureDependencySteps },
   { claim := .nonlocalDecomposition, expectedSteps := [.stateNonlocalDecomposition] },
   { claim := .nonlocalOccupiedCount, expectedSteps := [.stateNonlocalOccupiedCount] },
   { claim := .nonlocalStationary, expectedSteps := [.stateNonlocalStationary] },
   { claim := .nonlocalCalculation, expectedSteps := [.stateNonlocalCalculation] },
   { claim := .nonlocalSolution, expectedSteps := nonlocalSolutionDependencySteps },
   { claim := .nonlocalEnergyCalculation, expectedSteps := [.stateNonlocalEnergyCalculation] },
   { claim := .nonlocalEnergyFormula, expectedSteps := nonlocalEnergyFormulaDependencySteps },
   { claim := .nonlocalAssessment, expectedSteps := [.stateNonlocalAssessment] },
   { claim := .nonlocalSurfaceImproved, expectedSteps := nonlocalSurfaceImprovedDependencySteps },
   { claim := .correlationSurfaceCaveat, expectedSteps := correlationSurfaceCaveatDependencySteps },
   { claim := .thermalFoundation, expectedSteps := [.stateThermalFoundation] },
   { claim := .thermalDecomposition, expectedSteps := [.stateThermalDecomposition] },
   { claim := .thermalLocalFormula, expectedSteps := [.stateThermalLocalFormula] },
   { claim := .thermalStationary, expectedSteps := [.stateThermalStationary] },
   { claim := .thermalCalculation, expectedSteps := [.stateThermalCalculation] },
   { claim := .thermalSolution, expectedSteps := thermalSolutionDependencySteps },
   { claim := .lowTemperature, expectedSteps := [.stateLowTemperature] },
   { claim := .specificHeatCalculation, expectedSteps := [.stateSpecificHeatCalculation] },
   { claim := .specificHeatFormula, expectedSteps := specificHeatFormulaDependencySteps },
   { claim := .spinSetup, expectedSteps := [.stateSpinSetup] },
   { claim := .spinCalculation, expectedSteps := [.stateSpinCalculation] },
   { claim := .spinResponseEquation, expectedSteps := spinResponseEquationDependencySteps },
   { claim := .susceptibility, expectedSteps := susceptibilityDependencySteps },
   { claim := .localSpinKernel, expectedSteps := localSpinKernelDependencySteps },
   { claim := .rapidSetup, expectedSteps := [.stateRapidSetup] },
   { claim := .smallModification, expectedSteps := [.stateSmallModification] },
   { claim := .kernelUnavailable, expectedSteps := [.stateKernelUnavailable] },
   { claim := .rapidCalculation, expectedSteps := [.stateRapidCalculation] },
   { claim := .correctionEnergyCalculation, expectedSteps := [.stateCorrectionEnergyCalculation] },
   { claim := .correctedXC, expectedSteps := correctedXCDependencySteps },
   { claim := .correctedPotential, expectedSteps := correctedPotentialDependencySteps },
   { claim := .firstOrderEnergy, expectedSteps := firstOrderEnergyDependencySteps },
   { claim := .exactFunctional, expectedSteps := [.stateExactFunctional] },
   { claim := .exactCalculation, expectedSteps := [.stateExactCalculation] },
   { claim := .exactFormulation, expectedSteps := exactFormulationDependencySteps },
   { claim := .exactEnergyFormula, expectedSteps := exactEnergyFormulaDependencySteps },
   { claim := .explicitPotentialUnknown, expectedSteps := [.stateExplicitPotentialUnknown] },
   { claim := .explicitPotentialObligation, expectedSteps := explicitPotentialObligationDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .exactSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .hkFoundation,
     expectedStatuses := [.importedResult] },
   { claim := .sharedVariational,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .importedResult] },
   { claim := .universalDecomposition,
     expectedStatuses := [.definition] },
   { claim := .localXCFormula,
     expectedStatuses := [.controlledApproximation] },
   { claim := .localStationary,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .occupiedCount,
     expectedStatuses := [.definition] },
   { claim := .localCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .localEffectivePotential,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .controlledApproximation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .localOrbitalEquations,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .controlledApproximation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .localDensityReconstruction,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .controlledApproximation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .localSolution,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .controlledApproximation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .localOrbitalAdmissibility,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .controlledApproximation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .localGauge,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .controlledApproximation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .localNormalization,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .controlledApproximation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .localEnergyCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .localEnergyFormula,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .controlledApproximation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .slaterCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .slaterComparison,
     expectedStatuses := [.paperDerivation, .deferredCalculation] },
   { claim := .slowlyVarying,
     expectedStatuses := [.controlledApproximation] },
   { claim := .highDensity,
     expectedStatuses := [.controlledApproximation] },
   { claim := .slowAccuracyCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .highAccuracyCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .secondGradientAccuracy,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .importedResult, .definition, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .highDensityReliability,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .importedResult, .definition, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .surfaceSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .surfaceAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .surfaceFailure,
     expectedStatuses := [.authorExpectation, .physicalPrinciple] },
   { claim := .largeGap,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .largeGapAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .largeGapFailure,
     expectedStatuses := [.authorExpectation, .physicalPrinciple] },
   { claim := .nonlocalDecomposition,
     expectedStatuses := [.controlledApproximation] },
   { claim := .nonlocalOccupiedCount,
     expectedStatuses := [.definition] },
   { claim := .nonlocalStationary,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .nonlocalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .nonlocalSolution,
     expectedStatuses := [.paperDerivation, .importedResult,
                           .controlledApproximation, .physicalPrinciple,
                           .definition, .deferredCalculation] },
   { claim := .nonlocalEnergyCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .nonlocalEnergyFormula,
     expectedStatuses := [.paperDerivation, .importedResult,
                           .controlledApproximation, .physicalPrinciple,
                           .definition, .deferredCalculation] },
   { claim := .nonlocalAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .nonlocalSurfaceImproved,
     expectedStatuses := [.authorExpectation, .paperDerivation,
                           .importedResult, .controlledApproximation,
                           .physicalPrinciple, .definition,
                           .deferredCalculation] },
   { claim := .correlationSurfaceCaveat,
     expectedStatuses := [.authorExpectation, .paperDerivation,
                           .importedResult, .controlledApproximation,
                           .physicalPrinciple, .definition,
                           .deferredCalculation] },
   { claim := .thermalFoundation,
     expectedStatuses := [.importedResult] },
   { claim := .thermalDecomposition,
     expectedStatuses := [.definition] },
   { claim := .thermalLocalFormula,
     expectedStatuses := [.controlledApproximation] },
   { claim := .thermalStationary,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .thermalCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .thermalSolution,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .lowTemperature,
     expectedStatuses := [.controlledApproximation] },
   { claim := .specificHeatCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .specificHeatFormula,
     expectedStatuses := [.controlledApproximation, .deferredCalculation] },
   { claim := .spinSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .spinCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .spinResponseEquation,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .deferredCalculation] },
   { claim := .susceptibility,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .deferredCalculation] },
   { claim := .localSpinKernel,
     expectedStatuses := [.controlledApproximation, .deferredCalculation] },
   { claim := .rapidSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .smallModification,
     expectedStatuses := [.controlledApproximation] },
   { claim := .kernelUnavailable,
     expectedStatuses := [.openObligation] },
   { claim := .rapidCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .correctionEnergyCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .correctedXC,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .correctedPotential,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .deferredCalculation] },
   { claim := .firstOrderEnergy,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .physicalPrinciple, .deferredCalculation] },
   { claim := .exactFunctional,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .exactCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .exactFormulation,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .physicalPrinciple, .deferredCalculation] },
   { claim := .exactEnergyFormula,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .physicalPrinciple, .deferredCalculation] },
   { claim := .explicitPotentialUnknown,
     expectedStatuses := [.openObligation] },
   { claim := .explicitPotentialObligation,
     expectedStatuses := [.paperDerivation, .importedResult, .definition,
                           .physicalPrinciple, .deferredCalculation,
                           .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .exactVariationalFoundation,
     expectedRoutes := [] },
   { route := .localSelfConsistentEquations,
     expectedRoutes := [.exactVariationalFoundation] },
   { route := .accuracyAndScope,
     expectedRoutes := [.localSelfConsistentEquations] },
   { route := .nonlocalExchangeAlternative,
     expectedRoutes := [.exactVariationalFoundation] },
   { route := .finiteTemperatureExtension,
     expectedRoutes := [] },
   { route := .spinResponseExtension,
     expectedRoutes := [] },
   { route := .rapidOscillationCorrection,
     expectedRoutes := [] },
   { route := .exactOneParticleFormulation,
     expectedRoutes := [.exactVariationalFoundation] }]

inductive BoundaryId where
  | localMinimumNotExactDensityMinimum
  | slowlyVaryingNotHighDensity
  | highDensityNotSlowlyVarying
  | twoAccurateLimitsNotGlobalAccuracy
  | reconstructedDensityNotOrbitalEquation
  | energyReadoutNotFunctionalDerivative
  | complexPhaseDensityNotLiteralSquare
  | normalizedSlotsNotOrthogonality
  | sameDensityNotArbitraryKineticEnergy
  | stationarityNotGroundMinimum
  | groundUpdateNotSelfConsistency
  | groundUpdatesNotConvergence
  | nonselfconsistentEigenvalueNotTotalEnergy
  | selfconsistentEigenvalueNotTotalEnergy
  | energyPerParticleNotPotential
  | fixedNumberVariationNotAbsolutePotential
  | finiteThermalModesNotParticleCount
  | meanNumberNotSharpParticleSector
  | sameThermalDensityNotSameEnsembleEntropy
  | zeroTemperatureSubstitutionNotPhysicalLimit
  | grandStationarityNotFixedNumberEntropy
  | printedEntropySignNotThermodynamicIdentity
  | uniformEntropyDifferenceNotFreeEnergyDerivativeSign
  | entropyAsymptoticNotHeatAsymptotic
  | namedKernelCorrectionNotPrintedFormula
  | availableKernelNotSmallDensityModification
  | availableKernelNotReliableCorrectedEnergy
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .localMinimumNotExactDensityMinimum =>
      PaperFidelity.Separates
        (MinimizesAt approximateHamiltonian siteOne)
        (MinimizesAt exactHamiltonian siteOne)
  | .slowlyVaryingNotHighDensity =>
      PaperFidelity.Separates
        (slowlyVaryingTestRegime slowlyVaryingAccuracyRegime)
        (highDensityTestRegime slowlyVaryingAccuracyRegime)
  | .highDensityNotSlowlyVarying =>
      PaperFidelity.Separates
        (highDensityTestRegime highDensityAccuracyRegime)
        (slowlyVaryingTestRegime highDensityAccuracyRegime)
  | .twoAccurateLimitsNotGlobalAccuracy =>
      PaperFidelity.Separates
        (localSchemeAccurate slowlyVaryingAccuracyRegime ∧
          localSchemeAccurate highDensityAccuracyRegime)
        (∀ regime, localSchemeAccurate regime)
  | .reconstructedDensityNotOrbitalEquation =>
      PaperFidelity.Separates
        (NormalizedAt siteZero ∧ density siteZero = ![1, 0])
        (EigenvectorAt graphKinetic siteZero 0)
  | .energyReadoutNotFunctionalDerivative =>
      PaperFidelity.Separates
        (NormalizedAt equalPhase ∧
          diagonalDensityEnergy exactHamiltonian (density equalPhase) =
            diagonalDensityEnergy approximateHamiltonian (density equalPhase))
        (relativePotential exactHamiltonian = relativePotential approximateHamiltonian)
  | .complexPhaseDensityNotLiteralSquare =>
      PaperFidelity.Separates
        (NormalizedAt siteZero ∧ NormalizedAt phaseSiteZero ∧ density phaseSiteZero = density siteZero)
        ((phaseSiteZero 0) ^ 2 = (siteZero 0) ^ 2)
  | .normalizedSlotsNotOrthogonality =>
      PaperFidelity.Separates
        ((∀ orbital, NormalizedAt (repeatedOrbitals orbital)) ∧
          (∑ site, ∑ orbital, density (repeatedOrbitals orbital) site) = 2)
        (OrthonormalPairAt repeatedOrbitals)
  | .sameDensityNotArbitraryKineticEnergy =>
      PaperFidelity.Separates
        (NormalizedAt equalPhase ∧ NormalizedAt oppositePhase ∧ density oppositePhase = density equalPhase)
        (energy graphKinetic oppositePhase = energy graphKinetic equalPhase)
  | .stationarityNotGroundMinimum =>
      PaperFidelity.Separates
        (NormalizedAt siteOne ∧ RayleighStationaryAt exactHamiltonian siteOne)
        (MinimizesAt exactHamiltonian siteOne)
  | .groundUpdateNotSelfConsistency =>
      PaperFidelity.Separates
        (MinimizesAt (hartreeHamiltonian (density leftHeavy)) rightHeavy)
        (SelfConsistentAt rightHeavy)
  | .groundUpdatesNotConvergence =>
      PaperFidelity.Separates
        (SelfConsistentAt equalPhase ∧
          ∀ step, MinimizesAt (hartreeHamiltonian (density (iteration step))) (iteration (step + 1)))
        (∃ limit : Real, Filter.Tendsto (fun step => density (iteration step) 0) Filter.atTop (nhds limit))
  | .nonselfconsistentEigenvalueNotTotalEnergy =>
      PaperFidelity.Separates
        (EigenvectorAt (hartreeHamiltonian (density leftHeavy)) rightHeavy (5 / 2) ∧
          totalEnergy rightHeavy = 63 / 20)
        ((5 / 2 : Real) - hartreeEnergy (density leftHeavy) = totalEnergy rightHeavy)
  | .selfconsistentEigenvalueNotTotalEnergy =>
      PaperFidelity.Separates
        (SelfConsistentAt equalPhase ∧
          totalEnergy equalPhase = (7 / 2 : Real) - hartreeEnergy (density equalPhase))
        (totalEnergy equalPhase = (7 / 2 : Real))
  | .energyPerParticleNotPotential =>
      PaperFidelity.Separates
        ((fun number : Real => number ^ 2) 2 = 4)
        (OrbitalPhysics.localChemicalPotential (fun number => number ^ 2) 2 = 4)
  | .fixedNumberVariationNotAbsolutePotential =>
      PaperFidelity.Separates
        ((∀ direction : Fin 2 -> Real, (∑ site, direction site) = 0 ->
            (∑ site, direction site * (2 : Real)) = 0) ∧
          EigenvectorAt exactHamiltonian siteZero 0 ∧ EigenvectorAt shiftedHamiltonian siteZero 2)
        (energy shiftedHamiltonian siteZero = energy exactHamiltonian siteZero)
  | .finiteThermalModesNotParticleCount =>
      PaperFidelity.Separates
        degenerateMode.NonvacuousThermalFermionAt
        ((∫ configuration, grandNumber configuration ∂grandEnsemble.law) = 2)
  | .meanNumberNotSharpParticleSector =>
      PaperFidelity.Separates
        ((∫ configuration, grandNumber configuration ∂grandEnsemble.law) = 1)
        ((∫ configuration, (grandNumber configuration - 1) ^ 2 ∂grandEnsemble.law) = 0)
  | .sameThermalDensityNotSameEnsembleEntropy =>
      PaperFidelity.Separates
        ((∀ site, (∫ configuration, grandSiteOccupation site configuration ∂grandEnsemble.law) =
          ∫ configuration, canonicalSiteOccupation site configuration ∂canonicalSector.law) ∧
          (∫ configuration, grandNumber configuration ∂grandEnsemble.law) =
            ∫ configuration, canonicalNumber configuration ∂canonicalSector.law)
        (entropy grandEnsemble = entropy canonicalSector)
  | .zeroTemperatureSubstitutionNotPhysicalLimit =>
      PaperFidelity.Separates
        (aboveChemicalPotentialMode.NonvacuousThermalFermionAt ∧
          (aboveChemicalPotentialMode.atTemperature 0).occupation = 1 / 2 ∧
          Filter.Tendsto (fun temperature => (aboveChemicalPotentialMode.atTemperature temperature).occupation) (𝓝[>] 0) (𝓝 0))
        (ContinuousWithinAt (fun temperature => (aboveChemicalPotentialMode.atTemperature temperature).occupation) (Set.Ioi 0) 0)
  | .grandStationarityNotFixedNumberEntropy =>
      PaperFidelity.Separates
        ((fixedChemicalPotentialMode 1).NonvacuousThermalFermionAt ∧
          HasDerivAt (fixedChemicalPotentialMode 1).trialGrandFreeEnergy 0 (fixedChemicalPotentialMode 1).occupation ∧
          HasDerivAt (fun temperature => (fixedChemicalPotentialMode temperature).occupation)
            (Real.exp (-1) / (1 + Real.exp (-1)) ^ 2) 1 ∧
          0 < Real.exp (-1) / (1 + Real.exp (-1)) ^ 2)
        (-deriv finiteHelmholtzFreeEnergy 1 = (fixedChemicalPotentialMode 1).entropy)
  | .printedEntropySignNotThermodynamicIdentity =>
      PaperFidelity.Separates
        (OrbitalPhysics.NumberDensityAt gaussianDensity 1 ∧
          quadraticFreeEnergyPath.entropy 1 = 4 ∧ quadraticFreeEnergyPath.heatCapacity 1 = 4 ∧
          0 < quadraticFreeEnergyPath.entropy 1 ∧ 0 < quadraticFreeEnergyPath.heatCapacity 1)
        (quadraticFreeEnergyPath.PrintedEquationThirteenAt 1)
  | .uniformEntropyDifferenceNotFreeEnergyDerivativeSign =>
      PaperFidelity.Separates
        ((-deriv (fun value => quadraticFreeEnergyPath.uniformInteractingFreeEnergy value 1) 1) -
          (-deriv (fun value => quadraticFreeEnergyPath.uniformNoninteractingFreeEnergy value 1) 1) = 2 ∧
          quadraticFreeEnergyPath.exchangeCorrelationTemperatureDerivative 1 1 = -2)
        (quadraticFreeEnergyPath.exchangeCorrelationTemperatureDerivative 1 1 = 2)
  | .entropyAsymptoticNotHeatAsymptotic =>
      PaperFidelity.Separates
        (Filter.Tendsto (fun temperature => oscillatingEntropy temperature / temperature) (𝓝[>] 0) (𝓝 3) ∧
          (∀ temperature, 0 < temperature → temperature < 1 / 4 →
            0 < oscillatingEntropy temperature ∧ 0 < oscillatingHeat temperature) ∧
          ∀ temperature, HasDerivAt oscillatingFreeEnergy (-oscillatingEntropy temperature) temperature)
        (Filter.Tendsto (fun temperature => oscillatingHeat temperature / temperature) (𝓝[>] 0) (𝓝 3))
  | .namedKernelCorrectionNotPrintedFormula =>
      PaperFidelity.Separates
        (hasNamedRapidKernelCorrection inconsistentRapidKernelFormula)
        (retainsEquationA2TwoKernelTerm inconsistentRapidKernelFormula)
  | .availableKernelNotSmallDensityModification =>
      PaperFidelity.Separates
        (formalKernelCorrectionAvailable correctionWithLargeDensityChange)
        (densityModificationSmall correctionWithLargeDensityChange)
  | .availableKernelNotReliableCorrectedEnergy =>
      PaperFidelity.Separates
        (formalKernelCorrectionAvailable correctionWithLargeDensityChange ∧
          ¬densityModificationSmall correctionWithLargeDensityChange)
        (correctionWithLargeDensityChange.correctedEnergyValue =
          correctionWithLargeDensityChange.firstOrderEstimateValue)

set_option maxRecDepth 750000 in
set_option maxHeartbeats 450000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | finiteThermalModesNotParticleCount =>
      exact two_available_fermionic_modes_do_not_supply_two_thermal_particles
  | meanNumberNotSharpParticleSector =>
      exact calibrating_one_mean_particle_does_not_remove_particle_number_fluctuations
  | sameThermalDensityNotSameEnsembleEntropy =>
      exact equal_density_and_mean_number_do_not_identify_canonical_and_grand_canonical_entropy
  | zeroTemperatureSubstitutionNotPhysicalLimit =>
      have witness := an_actual_thermal_mode_separates_zero_substitution_from_the_one_sided_limit
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | grandStationarityNotFixedNumberEntropy =>
      exact actual_grand_canonical_stationarity_does_not_identify_entropy_with_the_helmholtz_path_slope
  | printedEntropySignNotThermodynamicIdentity =>
      simpa only [mul_one] using positive_entropy_and_heat_do_not_validate_the_printed_entropy_plus_sign 1 (by norm_num)
  | uniformEntropyDifferenceNotFreeEnergyDerivativeSign =>
      simpa only [mul_one] using the_actual_uniform_entropy_difference_has_the_opposite_free_energy_derivative_sign 1 1 (by norm_num)
  | entropyAsymptoticNotHeatAsymptotic =>
      exact the_entropy_asymptotic_does_not_supply_the_same_specific_heat_asymptotic
  | localMinimumNotExactDensityMinimum =>
      exact local_functional_minimizer_need_not_minimize_exact_functional
  | slowlyVaryingNotHighDensity =>
      exact limiting_accuracy_regimes_are_not_joint_requirements.1
  | highDensityNotSlowlyVarying =>
      exact limiting_accuracy_regimes_are_not_joint_requirements.2
  | twoAccurateLimitsNotGlobalAccuracy =>
      have witness := accuracy_in_two_limits_does_not_imply_global_accuracy
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | reconstructedDensityNotOrbitalEquation =>
      have witness := density_reconstruction_does_not_supply_orbital_equation
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | energyReadoutNotFunctionalDerivative =>
      have witness := one_energy_readout_does_not_supply_a_functional_derivative
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | complexPhaseDensityNotLiteralSquare =>
      have witness := a_global_complex_phase_preserves_density_but_not_the_literal_square
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | normalizedSlotsNotOrthogonality =>
      have witness := two_normalized_occupied_slots_do_not_supply_orthogonality
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | sameDensityNotArbitraryKineticEnergy =>
      have witness := the_same_density_does_not_fix_the_kinetic_energy_of_arbitrary_states
      refine ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, ?_⟩
      rw [witness.2.2.2.1, witness.2.2.2.2]
      norm_num
  | stationarityNotGroundMinimum =>
      have witness := a_stationary_normalized_state_need_not_minimize_the_energy
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | groundUpdateNotSelfConsistency =>
      have witness := a_ground_eigenproblem_update_need_not_be_self_consistent
      exact ⟨witness.1, witness.2.2⟩
  | groundUpdatesNotConvergence =>
      have witness := the_exact_ground_update_cycle_has_no_density_limit
      refine ⟨⟨the_balanced_fixed_point_minimizes_the_actual_total_energy.1, witness.1⟩, ?_⟩
      rintro ⟨limit, converges⟩
      exact witness.2 limit converges
  | nonselfconsistentEigenvalueNotTotalEnergy =>
      have witness := the_nonselfconsistent_eigenvalue_cannot_be_used_in_the_total_energy_formula
      exact ⟨⟨witness.1, witness.2.2.1⟩, witness.2.2.2⟩
  | selfconsistentEigenvalueNotTotalEnergy =>
      have witness := the_selfconsistent_total_energy_removes_the_actual_hartree_double_count
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | energyPerParticleNotPotential =>
      have witness := the_local_energy_per_particle_does_not_equal_its_potential
      refine ⟨witness.1, ?_⟩
      rw [witness.2]
      norm_num
  | fixedNumberVariationNotAbsolutePotential =>
      have witness := fixed_number_variations_do_not_fix_the_absolute_potential
      refine ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, ?_⟩
      rw [witness.2.2.2.1, witness.2.2.2.2]
      norm_num
  | namedKernelCorrectionNotPrintedFormula =>
      exact named_rapid_kernel_correction_does_not_supply_equation_a2_two
  | availableKernelNotSmallDensityModification =>
      have witness :=
        formal_kernel_correction_without_small_density_change_does_not_fix_energy
      exact ⟨witness.1, witness.2.1⟩
  | availableKernelNotReliableCorrectedEnergy =>
      have witness :=
        formal_kernel_correction_without_small_density_change_does_not_fix_energy
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩

theorem fidelity_certificate
    {Potential : Type uPotential}
    {GroundState : Type uGroundState}
    {Density : Type uDensity}
    {Position : Type uPosition}
    {Orbital : Type uOrbital}
    {Regime : Type uRegime}
    {Temperature : Type uTemperature}
    {Field : Type uField}
    {Magnetization : Type uMagnetization}
    (context :
      SemanticContext
        Potential GroundState Density Position Orbital Regime
          Temperature Field Magnetization)
    (exactFoundation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactVariationalFoundation)
    (localRoute : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localSelfConsistentEquations)
    (accuracy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .accuracyAndScope)
    (nonlocalExchange : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonlocalExchangeAlternative)
    (thermal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTemperatureExtension)
    (spin : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinResponseExtension)
    (rapidOscillation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rapidOscillationCorrection)
    (exactOneParticle : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactOneParticleFormulation) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | exactVariationalFoundation => exact exactFoundation
  | localSelfConsistentEquations => exact localRoute
  | accuracyAndScope => exact accuracy
  | nonlocalExchangeAlternative => exact nonlocalExchange
  | finiteTemperatureExtension => exact thermal
  | spinResponseExtension => exact spin
  | rapidOscillationCorrection => exact rapidOscillation
  | exactOneParticleFormulation => exact exactOneParticle

end Fidelity

end PhysicsLogic.Papers.KohnSham1965
