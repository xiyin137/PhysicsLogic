import PhysicsLogic.Papers.Haldane1988.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Haldane 1988

The complete ledgers preserve the honeycomb flux pattern, all four printed
Bloch coefficients, valley-resolved Dirac/Landau spectrum, field-odd zero
mode, opposite corner masses, distinct number/charge densities, direct
charge-density Streda response, trivial and anomalous gapped phases, lattice
completion of the continuum parity anomaly, continuously gapped deformation,
and spin/Zeeman scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Haldane1988

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels

def blochOutputDependencySteps : List StepId :=
  [.deriveBlochHamiltonian, .stateHoneycombModel, .stateZeroNetFluxChirality,
    .supplyBlochCalculation]

def massOutputDependencySteps : List StepId :=
  [.deriveBandMasses, .deriveBlochHamiltonian, .stateHoneycombModel,
    .stateZeroNetFluxChirality, .supplyBlochCalculation,
    .supplyBandMassCalculation]

def modelResultDependencySteps : List StepId :=
  [.assembleModelResult, .stateHoneycombModel, .stateZeroNetFluxChirality,
    .deriveBlochHamiltonian, .supplyBlochCalculation, .deriveBandMasses,
    .supplyBandMassCalculation]

def sameSignDependencySteps : List StepId :=
  [.deriveSameSignMasses, .deriveBandMasses, .deriveBlochHamiltonian,
    .stateHoneycombModel, .stateZeroNetFluxChirality, .supplyBlochCalculation,
    .supplyBandMassCalculation, .supplySameSignSelection]

def deformationDependencySteps : List StepId :=
  [.deriveGappedDeformation, .deriveSameSignMasses, .deriveBandMasses,
    .deriveBlochHamiltonian, .stateHoneycombModel, .stateZeroNetFluxChirality,
    .supplyBlochCalculation, .supplyBandMassCalculation,
    .supplySameSignSelection, .supplySameSignDeformationCalculation]

def referenceZeroIndexDependencySteps : List StepId :=
  [.deriveReferenceZeroIndex, .stateTimeReversalReference,
    .supplyReferenceIndexCalculation]

def transportOutputDependencySteps : List StepId :=
  [.deriveTrivialIndexTransport, .deriveSameSignMasses, .deriveBandMasses,
    .deriveBlochHamiltonian, .stateHoneycombModel, .stateZeroNetFluxChirality,
    .supplyBlochCalculation, .supplyBandMassCalculation,
    .supplySameSignSelection, .deriveGappedDeformation,
    .supplySameSignDeformationCalculation, .deriveReferenceZeroIndex,
    .stateTimeReversalReference, .supplyReferenceIndexCalculation,
    .supplyTrivialIndexTransportCalculation]

def trivialPhaseDependencySteps : List StepId :=
  [.deriveTrivialPhase, .stateTimeReversalReference, .deriveSameSignMasses,
    .deriveBandMasses, .deriveBlochHamiltonian, .stateHoneycombModel,
    .stateZeroNetFluxChirality, .supplyBlochCalculation,
    .supplyBandMassCalculation, .supplySameSignSelection,
    .deriveGappedDeformation, .supplySameSignDeformationCalculation,
    .deriveReferenceZeroIndex, .supplyReferenceIndexCalculation,
    .deriveTrivialIndexTransport, .supplyTrivialIndexTransportCalculation]

def oppositeMassProbeDependencySteps : List StepId :=
  [.deriveOppositeMassProbe, .deriveBandMasses, .deriveBlochHamiltonian,
    .stateHoneycombModel, .stateZeroNetFluxChirality, .supplyBlochCalculation,
    .supplyBandMassCalculation, .supplyOppositeMassSelection]

def oppositeMassSetupDependencySteps : List StepId :=
  [.assembleOppositeMassWeakFieldSetup, .assembleModelResult,
    .stateHoneycombModel, .stateZeroNetFluxChirality, .deriveBlochHamiltonian,
    .supplyBlochCalculation, .deriveBandMasses, .supplyBandMassCalculation,
    .stateAnomalousResponseSetup, .deriveOppositeMassProbe,
    .supplyOppositeMassSelection]

def landauOutputDependencySteps : List StepId :=
  [.deriveDiracLandauLevels, .assembleOppositeMassWeakFieldSetup,
    .assembleModelResult, .stateHoneycombModel, .stateZeroNetFluxChirality,
    .deriveBlochHamiltonian, .supplyBlochCalculation, .deriveBandMasses,
    .supplyBandMassCalculation, .stateAnomalousResponseSetup,
    .deriveOppositeMassProbe, .supplyOppositeMassSelection,
    .supplyDiracLandauCalculation]

def spectralFlowDependencySteps : List StepId :=
  [.extractZeroModeSpectralFlow, .deriveDiracLandauLevels,
    .assembleOppositeMassWeakFieldSetup, .assembleModelResult,
    .stateHoneycombModel, .stateZeroNetFluxChirality, .deriveBlochHamiltonian,
    .supplyBlochCalculation, .deriveBandMasses, .supplyBandMassCalculation,
    .stateAnomalousResponseSetup, .deriveOppositeMassProbe,
    .supplyOppositeMassSelection, .supplyDiracLandauCalculation]

def densityShiftDependencySteps : List StepId :=
  [.deriveOneLevelDensityShift, .assembleOppositeMassWeakFieldSetup,
    .assembleModelResult, .stateHoneycombModel, .stateZeroNetFluxChirality,
    .deriveBlochHamiltonian, .supplyBlochCalculation, .deriveBandMasses,
    .supplyBandMassCalculation, .stateAnomalousResponseSetup,
    .deriveOppositeMassProbe, .supplyOppositeMassSelection,
    .extractZeroModeSpectralFlow, .deriveDiracLandauLevels,
    .supplyDiracLandauCalculation, .supplySpectralFlowCountingCalculation]

def stredaOutputDependencySteps : List StepId :=
  [.deriveStredaHallOutput, .deriveOneLevelDensityShift,
    .assembleOppositeMassWeakFieldSetup, .assembleModelResult,
    .stateHoneycombModel, .stateZeroNetFluxChirality, .deriveBlochHamiltonian,
    .supplyBlochCalculation, .deriveBandMasses, .supplyBandMassCalculation,
    .stateAnomalousResponseSetup, .deriveOppositeMassProbe,
    .supplyOppositeMassSelection, .extractZeroModeSpectralFlow,
    .deriveDiracLandauLevels, .supplyDiracLandauCalculation,
    .supplySpectralFlowCountingCalculation, .stateStredaRelation,
    .supplyStredaHallCalculation]

def stredaFormulaDependencySteps : List StepId :=
  [.retainPrintedOppositeMassStredaFormula, .deriveOneLevelDensityShift,
    .assembleOppositeMassWeakFieldSetup, .assembleModelResult,
    .stateHoneycombModel, .stateZeroNetFluxChirality, .deriveBlochHamiltonian,
    .supplyBlochCalculation, .deriveBandMasses, .supplyBandMassCalculation,
    .stateAnomalousResponseSetup, .deriveOppositeMassProbe,
    .supplyOppositeMassSelection, .extractZeroModeSpectralFlow,
    .deriveDiracLandauLevels, .supplyDiracLandauCalculation,
    .supplySpectralFlowCountingCalculation, .stateStredaRelation,
    .supplyStredaHallCalculation]

def anomalousPhaseDependencySteps : List StepId :=
  [.deriveAnomalousPhase, .assembleOppositeMassWeakFieldSetup,
    .assembleModelResult, .stateHoneycombModel, .stateZeroNetFluxChirality,
    .deriveBlochHamiltonian, .supplyBlochCalculation, .deriveBandMasses,
    .supplyBandMassCalculation, .stateAnomalousResponseSetup,
    .deriveOppositeMassProbe, .supplyOppositeMassSelection,
    .deriveDiracLandauLevels, .supplyDiracLandauCalculation,
    .deriveOneLevelDensityShift, .extractZeroModeSpectralFlow,
    .supplySpectralFlowCountingCalculation, .stateStredaRelation,
    .deriveStredaHallOutput, .supplyStredaHallCalculation]

def phaseDiagramDependencySteps : List StepId :=
  [.derivePhaseDiagram, .deriveBandMasses, .deriveBlochHamiltonian,
    .stateHoneycombModel, .stateZeroNetFluxChirality, .supplyBlochCalculation,
    .supplyBandMassCalculation, .supplyPhaseDiagramCalculation]

def criticalFermionDependencySteps : List StepId :=
  [.deriveCriticalUndoubledFermion, .derivePhaseDiagram, .deriveBandMasses,
    .deriveBlochHamiltonian, .stateHoneycombModel, .stateZeroNetFluxChirality,
    .supplyBlochCalculation, .supplyBandMassCalculation,
    .supplyPhaseDiagramCalculation, .supplyCriticalFermionCalculation]

def continuumAmbiguityDependencySteps : List StepId :=
  [.deriveContinuumAmbiguity, .deriveCriticalUndoubledFermion,
    .derivePhaseDiagram, .deriveBandMasses, .deriveBlochHamiltonian,
    .stateHoneycombModel, .stateZeroNetFluxChirality, .supplyBlochCalculation,
    .supplyBandMassCalculation, .supplyPhaseDiagramCalculation,
    .supplyCriticalFermionCalculation, .supplyContinuumAmbiguityCalculation]

def latticeRestorationDependencySteps : List StepId :=
  [.deriveLatticeRestoration, .deriveContinuumAmbiguity,
    .deriveCriticalUndoubledFermion, .derivePhaseDiagram, .deriveBandMasses,
    .deriveBlochHamiltonian, .stateHoneycombModel, .stateZeroNetFluxChirality,
    .supplyBlochCalculation, .supplyBandMassCalculation,
    .supplyPhaseDiagramCalculation, .supplyCriticalFermionCalculation,
    .supplyContinuumAmbiguityCalculation, .deriveAnomalousPhase,
    .assembleOppositeMassWeakFieldSetup, .assembleModelResult,
    .stateAnomalousResponseSetup, .deriveOppositeMassProbe,
    .supplyOppositeMassSelection, .deriveDiracLandauLevels,
    .supplyDiracLandauCalculation, .deriveOneLevelDensityShift,
    .extractZeroModeSpectralFlow, .supplySpectralFlowCountingCalculation,
    .stateStredaRelation, .deriveStredaHallOutput,
    .supplyStredaHallCalculation, .supplyLatticeRestorationCalculation]

def parityInterpretationDependencySteps : List StepId :=
  [.assembleParityInterpretation, .deriveCriticalUndoubledFermion,
    .derivePhaseDiagram, .deriveBandMasses, .deriveBlochHamiltonian,
    .stateHoneycombModel, .stateZeroNetFluxChirality, .supplyBlochCalculation,
    .supplyBandMassCalculation, .supplyPhaseDiagramCalculation,
    .supplyCriticalFermionCalculation, .deriveContinuumAmbiguity,
    .supplyContinuumAmbiguityCalculation, .deriveLatticeRestoration,
    .deriveAnomalousPhase, .assembleOppositeMassWeakFieldSetup,
    .assembleModelResult, .stateAnomalousResponseSetup,
    .deriveOppositeMassProbe, .supplyOppositeMassSelection,
    .deriveDiracLandauLevels, .supplyDiracLandauCalculation,
    .deriveOneLevelDensityShift, .extractZeroModeSpectralFlow,
    .supplySpectralFlowCountingCalculation, .stateStredaRelation,
    .deriveStredaHallOutput, .supplyStredaHallCalculation,
    .supplyLatticeRestorationCalculation]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .assembleModelResult, .stateHoneycombModel,
    .stateZeroNetFluxChirality, .deriveBlochHamiltonian,
    .supplyBlochCalculation, .deriveBandMasses, .supplyBandMassCalculation,
    .deriveTrivialPhase, .stateTimeReversalReference, .deriveSameSignMasses,
    .supplySameSignSelection, .deriveGappedDeformation,
    .supplySameSignDeformationCalculation, .deriveReferenceZeroIndex,
    .supplyReferenceIndexCalculation, .deriveTrivialIndexTransport,
    .supplyTrivialIndexTransportCalculation, .deriveAnomalousPhase,
    .assembleOppositeMassWeakFieldSetup, .stateAnomalousResponseSetup,
    .deriveOppositeMassProbe, .supplyOppositeMassSelection,
    .deriveDiracLandauLevels, .supplyDiracLandauCalculation,
    .deriveOneLevelDensityShift, .extractZeroModeSpectralFlow,
    .supplySpectralFlowCountingCalculation, .stateStredaRelation,
    .deriveStredaHallOutput, .supplyStredaHallCalculation, .derivePhaseDiagram,
    .supplyPhaseDiagramCalculation, .assembleParityInterpretation,
    .deriveCriticalUndoubledFermion, .supplyCriticalFermionCalculation,
    .deriveContinuumAmbiguity, .supplyContinuumAmbiguityCalculation,
    .deriveLatticeRestoration, .supplyLatticeRestorationCalculation,
    .stateSpinAndRealizabilityScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .modelSetup, expectedSteps := [.stateHoneycombModel] },
   { claim := .zeroFluxChirality, expectedSteps := [.stateZeroNetFluxChirality] },
   { claim := .blochCalculation, expectedSteps := [.supplyBlochCalculation] },
   { claim := .blochOutput, expectedSteps := blochOutputDependencySteps },
   { claim := .massCalculation, expectedSteps := [.supplyBandMassCalculation] },
   { claim := .massOutput, expectedSteps := massOutputDependencySteps },
   { claim := .modelResult, expectedSteps := modelResultDependencySteps },
   { claim := .referencePhase, expectedSteps := [.stateTimeReversalReference] },
   { claim := .sameSignSelection, expectedSteps := [.supplySameSignSelection] },
   { claim := .sameSign, expectedSteps := sameSignDependencySteps },
   { claim := .deformationCalculation, expectedSteps := [.supplySameSignDeformationCalculation] },
   { claim := .deformation, expectedSteps := deformationDependencySteps },
   { claim := .referenceIndexCalculation, expectedSteps := [.supplyReferenceIndexCalculation] },
   { claim := .referenceZeroIndex, expectedSteps := referenceZeroIndexDependencySteps },
   { claim := .transportCalculation, expectedSteps := [.supplyTrivialIndexTransportCalculation] },
   { claim := .transportOutput, expectedSteps := transportOutputDependencySteps },
   { claim := .trivialPhase, expectedSteps := trivialPhaseDependencySteps },
   { claim := .responseSetup, expectedSteps := [.stateAnomalousResponseSetup] },
   { claim := .oppositeMassSelection, expectedSteps := [.supplyOppositeMassSelection] },
   { claim := .oppositeMassProbe, expectedSteps := oppositeMassProbeDependencySteps },
   { claim := .oppositeMassSetup, expectedSteps := oppositeMassSetupDependencySteps },
   { claim := .landauCalculation, expectedSteps := [.supplyDiracLandauCalculation] },
   { claim := .landauOutput, expectedSteps := landauOutputDependencySteps },
   { claim := .spectralFlow, expectedSteps := spectralFlowDependencySteps },
   { claim := .countingCalculation, expectedSteps := [.supplySpectralFlowCountingCalculation] },
   { claim := .densityShift, expectedSteps := densityShiftDependencySteps },
   { claim := .stredaRelation, expectedSteps := [.stateStredaRelation] },
   { claim := .stredaCalculation, expectedSteps := [.supplyStredaHallCalculation] },
   { claim := .stredaOutput, expectedSteps := stredaOutputDependencySteps },
   { claim := .stredaFormula, expectedSteps := stredaFormulaDependencySteps },
   { claim := .anomalousPhase, expectedSteps := anomalousPhaseDependencySteps },
   { claim := .phaseDiagramCalculation, expectedSteps := [.supplyPhaseDiagramCalculation] },
   { claim := .phaseDiagram, expectedSteps := phaseDiagramDependencySteps },
   { claim := .criticalCalculation, expectedSteps := [.supplyCriticalFermionCalculation] },
   { claim := .criticalFermion, expectedSteps := criticalFermionDependencySteps },
   { claim := .continuumCalculation, expectedSteps := [.supplyContinuumAmbiguityCalculation] },
   { claim := .continuumAmbiguity, expectedSteps := continuumAmbiguityDependencySteps },
   { claim := .latticeCalculation, expectedSteps := [.supplyLatticeRestorationCalculation] },
   { claim := .latticeRestoration, expectedSteps := latticeRestorationDependencySteps },
   { claim := .parityInterpretation, expectedSteps := parityInterpretationDependencySteps },
   { claim := .physicalScope, expectedSteps := [.stateSpinAndRealizabilityScope] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .modelSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .zeroFluxChirality,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .blochCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .blochOutput,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .massCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .massOutput,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .modelResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .referencePhase,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .sameSignSelection,
     expectedStatuses := [.controlledApproximation] },
   { claim := .sameSign,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .physicalPrinciple] },
   { claim := .deformationCalculation,
     expectedStatuses := [.deformationArgument] },
   { claim := .deformation,
     expectedStatuses := [.deformationArgument, .controlledApproximation,
                           .paperDerivation, .physicalPrinciple] },
   { claim := .referenceIndexCalculation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .referenceZeroIndex,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .transportCalculation,
     expectedStatuses := [.deformationArgument] },
   { claim := .transportOutput,
     expectedStatuses := [.deformationArgument, .controlledApproximation,
                           .paperDerivation, .physicalPrinciple] },
   { claim := .trivialPhase,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .controlledApproximation, .deformationArgument] },
   { claim := .responseSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .oppositeMassSelection,
     expectedStatuses := [.controlledApproximation] },
   { claim := .oppositeMassProbe,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .physicalPrinciple] },
   { claim := .oppositeMassSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation,
                           .physicalPrinciple] },
   { claim := .landauCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .landauOutput,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .spectralFlow,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .countingCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .densityShift,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .stredaRelation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .stredaCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .stredaOutput,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .stredaFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .anomalousPhase,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .phaseDiagramCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .phaseDiagram,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
                           .physicalPrinciple] },
   { claim := .criticalCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .criticalFermion,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .controlledApproximation, .physicalPrinciple] },
   { claim := .continuumCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .continuumAmbiguity,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .controlledApproximation, .physicalPrinciple] },
   { claim := .latticeCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .latticeRestoration,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .controlledApproximation, .physicalPrinciple] },
   { claim := .parityInterpretation,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .controlledApproximation, .physicalPrinciple] },
   { claim := .physicalScope,
     expectedStatuses := [.openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
                           .controlledApproximation, .physicalPrinciple,
                           .deformationArgument, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .honeycombBandModel,
     expectedRoutes := [] },
   { route := .sameSignTrivialPhase,
     expectedRoutes := [.honeycombBandModel] },
   { route := .oppositeSignAnomalousPhase,
     expectedRoutes := [.honeycombBandModel] },
   { route := .parityAnomalyInterpretation,
     expectedRoutes := [.oppositeSignAnomalousPhase] },
   { route := .scopeAndConclusion,
     expectedRoutes := [.honeycombBandModel, .sameSignTrivialPhase,
                         .oppositeSignAnomalousPhase,
                         .parityAnomalyInterpretation] }]

inductive BoundaryId where
  | namedBlochHamiltonianNotPrintedPauliCoefficients
  | namedBlochHamiltonianNotScalarHoppingTerm
  | namedBlochHamiltonianNotNearestNeighborPauliTerm
  | namedBlochHamiltonianNotNeighborGeometry
  | namedLandauSpectrumNotValleySignedZeroMode
  | namedLandauSpectrumNotValleyCommutator
  | namedLandauSpectrumNotPrintedNonzeroLadder
  | namedLandauSpectrumNotNonzeroLevelPairing
  | namedLandauSpectrumNotFieldOddZeroMode
  | legacyNumberDensityConventionNotOriginalChargeStreda
  | namedStredaCalculationNotPrintedMassAndResponse
  | negativeChiralityNotPositiveOnlyDensity
  | finiteFieldDensityNotStredaDerivative
  | signedDifferentialResponseNotFiniteFieldDensity
  | zeroNetFluxNotTimeReversalInvariantHopping
  | gappedBandNotAnomalousHallPhase
  | singleContinuumConeNotAbsoluteLatticeHallResponse
  | oppositeMassesNotStredaTransport
  | continuousDeformationNotGapPreservation
  | preservedGapNotContinuousDeformation
  | spinDegeneracyAndBandGapNotZeemanProtection
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .negativeChiralityNotPositiveOnlyDensity =>
      PaperFidelity.Separates
        (retainsPrintedMassAndResponseFormula negativePrintedOppositeMassStredaModel)
        (negativePrintedOppositeMassStredaModel.chargeDensityDifference =
          negativePrintedOppositeMassStredaModel.charge ^ 2 *
            negativePrintedOppositeMassStredaModel.field /
              negativePrintedOppositeMassStredaModel.planck)
  | .finiteFieldDensityNotStredaDerivative =>
      PaperFidelity.Separates
        (negativeCubicDensityReadout.numberDensity 1 =
            negativeCubicDensityReadout.leadingNumberDifference ∧
          negativeCubicDensityReadout.chargeDensity 1 =
            negativeCubicDensityReadout.leadingChargeDifference)
        negativeCubicDensityReadout.StredaAt
  | .signedDifferentialResponseNotFiniteFieldDensity =>
      PaperFidelity.Separates negativeNonlinearDensityReadout.PrintedDensityResponseAt
        (negativeNonlinearDensityReadout.chargeDensity 1 =
          negativeNonlinearDensityReadout.leadingChargeDifference)
  | .namedBlochHamiltonianNotPrintedPauliCoefficients =>
      PaperFidelity.Separates
        (hasNamedBlochHamiltonian wrongBlochChiralMassTermReadout)
        wrongBlochChiralMassTermReadout.PrintedEquationOneAt
  | .namedBlochHamiltonianNotScalarHoppingTerm =>
      PaperFidelity.Separates
        (hasNamedBlochHamiltonian wrongBlochScalarTermReadout)
        wrongBlochScalarTermReadout.PrintedEquationOneAt
  | .namedBlochHamiltonianNotNearestNeighborPauliTerm =>
      PaperFidelity.Separates
        (hasNamedBlochHamiltonian wrongBlochNearestNeighborTermReadout)
        wrongBlochNearestNeighborTermReadout.PrintedEquationOneAt
  | .namedBlochHamiltonianNotNeighborGeometry =>
      PaperFidelity.Separates
        (hasNamedBlochHamiltonian wrongBlochNeighborGeometryReadout)
        wrongBlochNeighborGeometryReadout.PrintedEquationOneAt
  | .namedLandauSpectrumNotValleySignedZeroMode =>
      PaperFidelity.Separates
        (hasNamedRelativisticLandauSpectrum omittedZeroModeValleySignReadout)
        omittedZeroModeValleySignReadout.PrintedEquationsTwoThroughFourAt
  | .namedLandauSpectrumNotValleyCommutator =>
      PaperFidelity.Separates
        (hasNamedRelativisticLandauSpectrum wrongValleyCommutatorReadout)
        wrongValleyCommutatorReadout.PrintedEquationsTwoThroughFourAt
  | .namedLandauSpectrumNotPrintedNonzeroLadder =>
      PaperFidelity.Separates
        (hasNamedRelativisticLandauSpectrum wrongNonzeroLandauLadderReadout)
        wrongNonzeroLandauLadderReadout.PrintedEquationsTwoThroughFourAt
  | .namedLandauSpectrumNotNonzeroLevelPairing =>
      PaperFidelity.Separates
        (hasNamedRelativisticLandauSpectrum unpairedNonzeroLandauLevelReadout)
        unpairedNonzeroLandauLevelReadout.PrintedEquationsTwoThroughFourAt
  | .namedLandauSpectrumNotFieldOddZeroMode =>
      PaperFidelity.Separates
        (hasNamedRelativisticLandauSpectrum fieldEvenZeroModeReadout)
        fieldEvenZeroModeReadout.PrintedEquationsTwoThroughFourAt
  | .legacyNumberDensityConventionNotOriginalChargeStreda =>
      PaperFidelity.Separates
        (retainsLegacyNumberDensityAsChargeConvention
          numberDensityMislabeledAsChargeModel)
        (retainsPrintedMassAndResponseFormula
          numberDensityMislabeledAsChargeModel)
  | .namedStredaCalculationNotPrintedMassAndResponse =>
      PaperFidelity.Separates
        (hasNamedStredaCalculation wrongPrintedOppositeMassStredaModel)
        (retainsPrintedMassAndResponseFormula
          wrongPrintedOppositeMassStredaModel)
  | .zeroNetFluxNotTimeReversalInvariantHopping =>
      PaperFidelity.Separates
        (ReducedHaldaneScopeReadout.HasZeroNetFluxAt
          completeReducedHaldaneScopeReadout)
        (ReducedHaldaneScopeReadout.HasTimeReversalInvariantHoppingAt
          completeReducedHaldaneScopeReadout)
  | .gappedBandNotAnomalousHallPhase =>
      PaperFidelity.Separates
        (ReducedHaldaneScopeReadout.HasBandGapAt
          gappedTrivialHaldaneReadout)
        (ReducedHaldaneScopeReadout.HasAnomalousHallPhaseAt
          gappedTrivialHaldaneReadout)
  | .singleContinuumConeNotAbsoluteLatticeHallResponse =>
      PaperFidelity.Separates
        (ReducedHaldaneScopeReadout.HasSingleContinuumDiracConeAt
          singleConeWithoutLatticeCompletion)
        (ReducedHaldaneScopeReadout.HasAbsoluteLatticeHallResponseAt
          singleConeWithoutLatticeCompletion)
  | .oppositeMassesNotStredaTransport =>
      PaperFidelity.Separates
        (ReducedHaldaneScopeReadout.HasOppositeCornerMassesAt
          oppositeMassesWithoutStredaTransport)
        (ReducedHaldaneScopeReadout.HasStredaTransportAt
          oppositeMassesWithoutStredaTransport)
  | .continuousDeformationNotGapPreservation =>
      PaperFidelity.Separates
        (ReducedHaldaneScopeReadout.HasContinuousDeformationAt
          continuousDeformationWithClosedGap)
        (ReducedHaldaneScopeReadout.HasGapPreservedAlongDeformationAt
          continuousDeformationWithClosedGap)
  | .preservedGapNotContinuousDeformation =>
      PaperFidelity.Separates
        (ReducedHaldaneScopeReadout.HasGapPreservedAlongDeformationAt
          gappedDiscontinuousDeformation)
        (ReducedHaldaneScopeReadout.HasContinuousDeformationAt
          gappedDiscontinuousDeformation)
  | .spinDegeneracyAndBandGapNotZeemanProtection =>
      PaperFidelity.Separates
        (ReducedHaldaneScopeReadout.HasSpinDegeneracyAt
          spinDegenerateZeemanOverlappedReadout ∧
          ReducedHaldaneScopeReadout.HasBandGapAt
            spinDegenerateZeemanOverlappedReadout)
        (ReducedHaldaneScopeReadout.HasGapProtectedAgainstZeemanOverlapAt
          spinDegenerateZeemanOverlappedReadout)

set_option maxRecDepth 550000 in
set_option maxHeartbeats 350000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | negativeChiralityNotPositiveOnlyDensity =>
      exact negative_chirality_retains_source_formula_not_positive_only_density
  | finiteFieldDensityNotStredaDerivative =>
      exact matching_finite_field_density_values_do_not_supply_streda_derivative
  | signedDifferentialResponseNotFiniteFieldDensity =>
      exact signed_differential_response_does_not_fix_finite_field_density
  | namedBlochHamiltonianNotPrintedPauliCoefficients =>
      exact named_bloch_hamiltonian_does_not_supply_printed_pauli_coefficients
  | namedBlochHamiltonianNotScalarHoppingTerm =>
      exact ⟨by norm_num [hasNamedBlochHamiltonian,
        wrongBlochScalarTermReadout, sourceBlochEquationReadout],
        bloch_scalar_nearest_neighbor_chiral_and_geometry_terms_are_independent.2.1⟩
  | namedBlochHamiltonianNotNearestNeighborPauliTerm =>
      have independent :=
        bloch_scalar_nearest_neighbor_chiral_and_geometry_terms_are_independent
      exact ⟨by norm_num [hasNamedBlochHamiltonian,
        wrongBlochNearestNeighborTermReadout, sourceBlochEquationReadout],
        independent.2.2.1⟩
  | namedBlochHamiltonianNotNeighborGeometry =>
      have independent :=
        bloch_scalar_nearest_neighbor_chiral_and_geometry_terms_are_independent
      exact ⟨by norm_num [hasNamedBlochHamiltonian,
        wrongBlochNeighborGeometryReadout, sourceBlochEquationReadout],
        independent.2.2.2.2⟩
  | namedLandauSpectrumNotValleySignedZeroMode =>
      exact named_landau_spectrum_does_not_supply_valley_signed_zero_mode
  | namedLandauSpectrumNotValleyCommutator =>
      have independent :=
        valley_commutator_ladder_pairing_zero_mode_and_field_reversal_are_independent
      exact ⟨by norm_num [hasNamedRelativisticLandauSpectrum,
        wrongValleyCommutatorReadout, sourceDiracLandauEquationReadout],
        independent.2.1⟩
  | namedLandauSpectrumNotPrintedNonzeroLadder =>
      have independent :=
        valley_commutator_ladder_pairing_zero_mode_and_field_reversal_are_independent
      exact ⟨by norm_num [hasNamedRelativisticLandauSpectrum,
        wrongNonzeroLandauLadderReadout, sourceDiracLandauEquationReadout],
        independent.2.2.1⟩
  | namedLandauSpectrumNotNonzeroLevelPairing =>
      have independent :=
        valley_commutator_ladder_pairing_zero_mode_and_field_reversal_are_independent
      exact ⟨by norm_num [hasNamedRelativisticLandauSpectrum,
        unpairedNonzeroLandauLevelReadout, sourceDiracLandauEquationReadout],
        independent.2.2.2.1⟩
  | namedLandauSpectrumNotFieldOddZeroMode =>
      have independent :=
        valley_commutator_ladder_pairing_zero_mode_and_field_reversal_are_independent
      exact ⟨by norm_num [hasNamedRelativisticLandauSpectrum,
        fieldEvenZeroModeReadout, sourceDiracLandauEquationReadout],
        independent.2.2.2.2.2⟩
  | legacyNumberDensityConventionNotOriginalChargeStreda =>
      exact legacy_number_density_mislabeled_as_charge_contradicts_original_streda
  | namedStredaCalculationNotPrintedMassAndResponse =>
      exact named_streda_calculation_does_not_supply_printed_mass_and_response_formula
  | zeroNetFluxNotTimeReversalInvariantHopping =>
      exact zero_net_flux_does_not_imply_time_reversal_symmetry
  | gappedBandNotAnomalousHallPhase =>
      have witness := a_band_gap_alone_does_not_distinguish_trivial_and_anomalous_phases
      exact ⟨witness.1, witness.2.1⟩
  | singleContinuumConeNotAbsoluteLatticeHallResponse =>
      exact a_single_continuum_dirac_cone_does_not_fix_absolute_hall_response
  | oppositeMassesNotStredaTransport =>
      exact opposite_mass_signs_without_streda_do_not_supply_transport
  | continuousDeformationNotGapPreservation =>
      exact continuity_and_gap_preservation_are_independent.1
  | preservedGapNotContinuousDeformation =>
      exact continuity_and_gap_preservation_are_independent.2
  | spinDegeneracyAndBandGapNotZeemanProtection =>
      have witness := spin_degeneracy_does_not_protect_the_gap_against_zeeman_overlap
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩

theorem fidelity_certificate
    {T : HaldaneTypes}
    (context : SemanticContext T)
    (model : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .honeycombBandModel)
    (trivial : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sameSignTrivialPhase)
    (anomalous : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oppositeSignAnomalousPhase)
    (parity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityAnomalyInterpretation)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAndConclusion) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | honeycombBandModel => exact model
  | sameSignTrivialPhase => exact trivial
  | oppositeSignAnomalousPhase => exact anomalous
  | parityAnomalyInterpretation => exact parity
  | scopeAndConclusion => exact complete

end Fidelity

namespace SemanticContext

theorem certified_streda_route_retains_actual_signed_differential_response
    {T : HaldaneTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oppositeSignAnomalousPhase) :
    PhysicsLogic.Framework.DifferentialHallResponse.IntegerNormalizedAt
      (context.framework.chargeDensityDifferenceAt context.framework.weakFieldSpectralData)
      context.framework.anomalousHallIndex
      (context.framework.conductanceQuantumValueAt context.framework.conductanceQuantum) ∧
      (context.framework.anomalousHallIndex = 1 ∨ context.framework.anomalousHallIndex = -1) := by
  have formula : context.interpretAtom .printedOppositeMassStredaFormula :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .oppositeSignAnomalousPhase .stredaFormula (.atom .printedOppositeMassStredaFormula)
      certificate (by change ClaimId.stredaFormula ∈ anomalousRoute.outputs; decide) (by rfl)
  exact ⟨context.framework.streda_formula_has_actual_signed_differential_response formula,
    context.framework.opposite_mass_signs_force_a_signed_unit_index formula.1⟩

end SemanticContext

end PhysicsLogic.Papers.Haldane1988
