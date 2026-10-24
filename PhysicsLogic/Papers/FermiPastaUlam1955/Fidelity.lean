import PhysicsLogic.Papers.FermiPastaUlam1955.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Fermi-Pasta-Ulam 1955

The reviewed argument distinguishes validated finite numerical evidence and
first-mode near return from exact phase-space recurrence, eventual
equipartition, universally absent thermalization, and the paper's explicitly
conjectural quasi-state interpretation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FermiPastaUlam1955

open PhysicsLogic.Logic

namespace Fidelity

def validatedFamilyDependencySteps : List StepId :=
  [.establishValidatedFamily, .stateFamilySetup, .stateValidationPremises]

def quadraticNearReturnDependencySteps : List StepId :=
  [.deriveQuadraticResult, .establishValidatedFamily, .stateFamilySetup,
    .stateValidationPremises, .stateQuadraticSetup,
    .supplyQuadraticCalculation, .supplyEquipartitionBridge]

def figureOneQuadraticParametersDependencySteps : List StepId :=
  [.stateFigureOneParameters]

def printedFourierModalEnergyDependencySteps : List StepId :=
  [.deriveModalEnergyFormula, .stateQuadraticSetup,
    .supplyModalFormulaCalculation]

def numericFirstModeReturnDependencySteps : List StepId :=
  [.deriveNumericFirstModeReturn, .establishValidatedFamily,
    .stateFamilySetup, .stateValidationPremises, .stateQuadraticSetup,
    .supplyQuadraticCalculation, .supplyModalFormulaCalculation]

def calibratedFirstModeReturnDependencySteps : List StepId :=
  [.deriveCalibratedFirstModeReturn, .deriveModalEnergyFormula, .deriveNumericFirstModeReturn,
    .establishValidatedFamily, .stateFamilySetup, .stateValidationPremises, .stateQuadraticSetup,
    .supplyQuadraticCalculation, .supplyModalFormulaCalculation]

def quadraticChainEquationDependencySteps : List StepId :=
  [.deriveQuadraticEquation, .deriveQuadraticResult,
    .establishValidatedFamily, .stateFamilySetup, .stateValidationPremises,
    .stateQuadraticSetup, .supplyQuadraticCalculation,
    .supplyEquipartitionBridge]

def finiteRunFamilyEvidenceDependencySteps : List StepId :=
  [.deriveFamilyEvidence, .stateFamilySetup, .establishValidatedFamily,
    .stateValidationPremises, .supplyFamilyCalculation,
    .supplyFiniteMixingInterpretation]

def figureNineKineticAverageDependencySteps : List StepId :=
  [.deriveFigureNineKineticAverages, .establishValidatedFamily,
    .stateFamilySetup, .stateValidationPremises, .supplyFamilyCalculation]

def rejectedSelectedRapidEquipartitionDependencySteps : List StepId :=
  [.rejectUniversalRapidEquipartition, .deriveFamilyEvidence,
    .stateFamilySetup, .establishValidatedFamily, .stateValidationPremises,
    .supplyFamilyCalculation, .supplyFiniteMixingInterpretation]

def qualifiedFiniteTimeConclusionDependencySteps : List StepId :=
  [.retainQualifiedConclusion, .deriveFamilyEvidence, .stateFamilySetup,
    .establishValidatedFamily, .stateValidationPremises,
    .supplyFamilyCalculation, .rejectUniversalRapidEquipartition,
    .stateScopeAssessment, .supplyFiniteMixingInterpretation]

def conjecturalQuasiStateInterpretationDependencySteps : List StepId :=
  [.formulateQuasiStateConjecture, .retainQualifiedConclusion,
    .deriveFamilyEvidence, .stateFamilySetup, .establishValidatedFamily,
    .stateValidationPremises, .supplyFamilyCalculation,
    .rejectUniversalRapidEquipartition, .stateScopeAssessment,
    .supplyQuasiStateInterpretation, .supplyFiniteMixingInterpretation,
    .deriveLinearDirectionConclusion, .statePositiveMatrixSetup, .supplyPerronDirectionInput]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .validatedFamily,
     expectedSteps := validatedFamilyDependencySteps },
   { claim := .hamiltonianValidation,
     expectedSteps := [.deriveHamiltonianValidation, .establishValidatedFamily,
       .stateFamilySetup, .stateValidationPremises] },
   { claim := .figureOneParameters,
     expectedSteps := figureOneQuadraticParametersDependencySteps },
   { claim := .modalEnergyFormula,
     expectedSteps := printedFourierModalEnergyDependencySteps },
   { claim := .numericFirstModeReturn,
     expectedSteps := numericFirstModeReturnDependencySteps },
   { claim := .calibratedFirstModeReturn,
     expectedSteps := calibratedFirstModeReturnDependencySteps },
   { claim := .quadraticResult,
     expectedSteps := quadraticNearReturnDependencySteps },
   { claim := .quadraticEquation,
     expectedSteps := quadraticChainEquationDependencySteps },
   { claim := .familyEvidence,
     expectedSteps := finiteRunFamilyEvidenceDependencySteps },
   { claim := .figureNineKineticAverages,
     expectedSteps := figureNineKineticAverageDependencySteps },
   { claim := .rapidEquipartitionRejected,
     expectedSteps := rejectedSelectedRapidEquipartitionDependencySteps },
   { claim := .qualifiedConclusion,
     expectedSteps := qualifiedFiniteTimeConclusionDependencySteps },
   { claim := .quasiStateConjecture,
     expectedSteps := conjecturalQuasiStateInterpretationDependencySteps },
   { claim := .linearDirectionConclusion,
     expectedSteps := [.deriveLinearDirectionConclusion, .statePositiveMatrixSetup, .supplyPerronDirectionInput] },
   { claim := .conewiseQuasiStateConjecture,
     expectedSteps := .deriveConewiseQuasiStateProposal :: conjecturalQuasiStateInterpretationDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .validatedFamily,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple] },
   { claim := .hamiltonianValidation,
     expectedStatuses := [.logicalRule, .controlledApproximation, .physicalPrinciple] },
   { claim := .figureOneParameters,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .modalEnergyFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .numericFirstModeReturn,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple] },
   { claim := .calibratedFirstModeReturn,
     expectedStatuses := [.logicalRule, .paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .quadraticResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .logicalRule] },
   { claim := .quadraticEquation,
     expectedStatuses := [.paperDerivation, .controlledApproximation,
       .physicalPrinciple, .logicalRule] },
   { claim := .familyEvidence,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .interpretiveInference] },
   { claim := .figureNineKineticAverages,
     expectedStatuses := [.logicalRule, .controlledApproximation, .physicalPrinciple] },
   { claim := .rapidEquipartitionRejected,
     expectedStatuses := [.logicalRule, .controlledApproximation,
       .physicalPrinciple, .interpretiveInference] },
   { claim := .qualifiedConclusion,
     expectedStatuses := [.openObligation, .controlledApproximation,
       .physicalPrinciple, .logicalRule, .interpretiveInference] },
   { claim := .quasiStateConjecture,
     expectedStatuses := [.interpretiveInference, .openObligation,
       .controlledApproximation, .physicalPrinciple, .logicalRule,
       .conjecture, .definition, .importedResult] },
   { claim := .linearDirectionConclusion,
     expectedStatuses := [.logicalRule, .definition, .importedResult] },
   { claim := .conewiseQuasiStateConjecture,
     expectedStatuses := [.interpretiveInference, .openObligation,
       .controlledApproximation, .physicalPrinciple, .logicalRule,
       .conjecture, .definition, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .finiteChainAndValidation, expectedRoutes := [] },
   { route := .quadraticNearReturn,
     expectedRoutes := [.finiteChainAndValidation] },
   { route := .finiteFamilyNonmixing,
     expectedRoutes := [.finiteChainAndValidation] },
   { route := .scope, expectedRoutes := [.finiteFamilyNonmixing] },
   { route := .positiveLinearComparison, expectedRoutes := [] },
   { route := .quasiStateProposal, expectedRoutes := [.scope, .positiveLinearComparison] }]

inductive BoundaryId where
  | namedQuadraticRunNotPrintedChainEquation
  | finiteChainNotPrintedFourierProjection
  | printedFourierProjectionNotPrintedModalEnergy
  | approximateModalSumNotConservedTotalEnergy
  | linearControlNotTotalEnergyControl
  | totalEnergyControlNotLinearControl
  | finiteChainNotFigureOneParticleCount
  | quadraticCoefficientNotFigureOneTimeStep
  | roundedCycleCountNotExactExecutedCycles
  | squaredCaptionNotUnsquaredStep
  | squaredStepNotForwardClock
  | roundedCyclesNotExactElapsedTime
  | finiteNonequipartitionNotExcludedLaterEquipartition
  | modalNearReturnNotExactFullStateRecurrence
  | selectedRunFailureNotUniversalNonthermalization
  | finiteKineticAveragesNotAsymptoticDisagreement
  | highModeBoundsNotLowModeConcentration
  | equalTotalEnergiesNotEqualKineticAverages
  | someLinearControlsNotEveryRun
  | weakNonlinearityNotExactOneTenth
  | activeSectorNotAllListedModes
  | literalSineSumNotFullCoordinateInverse
  | denominatorNotInteriorCountEndpoint
  | rawModalSumNotPhysicalHamiltonian
  | printedParticleSumNotPhysicalHamiltonian
  | commonCalibrationNotUnconvertedAbsoluteBound
  | manyCyclesNotManyLinearPeriods
  | normalizedEigenrayNotUniqueUnnormalizedVector
  | directionConvergenceNotRawVectorConvergence
  | linearAnalogyAndConewiseLimitsNotUniformFinitePartition
  | constantApproximateReadoutNotConstantHamiltonian
  | linearModalEnergiesNotFullNonlinearEnergy
  | constantHamiltonianNotEquationsOfMotion
  | interiorNewtonNotClosedBoundaryEnergy
  | smallNetNonlinearEnergyNotWeakBondForces
  | checkedEnergySamplesNotUnrecordedTimes
  | initialWeakForcesNotLaterWeakForces
  | positiveReadoutNotPositivePhysicalReference
deriving DecidableEq, Repr

open NonlinearChainFramework.Countermodels
open NonlinearChainFramework.Countermodels.ReducedFPUFourierModalReadout
open NonlinearChainFramework.Countermodels.ReducedFigureOneRunReadout
open SineCoordinateConvention
open HamiltonianEnergy.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedQuadraticRunNotPrintedChainEquation =>
      PaperFidelity.Separates
        (hasNamedQuadraticRun wrongEquationOneQuadraticChainModel)
        (retainsEquationOneQuadraticChain
          wrongEquationOneQuadraticChainModel)
  | .finiteChainNotPrintedFourierProjection =>
      PaperFidelity.Separates
        (finiteChainWithoutPrintedSineProjection.HasFiniteSourceChain)
        (finiteChainWithoutPrintedSineProjection.HasPrintedSineProjection)
  | .printedFourierProjectionNotPrintedModalEnergy =>
      PaperFidelity.Separates
        (sineProjectionWithoutPrintedModalEnergy.HasPrintedSineProjection)
        (sineProjectionWithoutPrintedModalEnergy.HasPrintedModalEnergy)
  | .approximateModalSumNotConservedTotalEnergy =>
      PaperFidelity.Separates
        (sourceFourierModalEnergyReadout.HasApproximateModalAccounting ∧
          sourceFourierModalEnergyReadout.HasIndependentTotalEnergyControl)
        (sourceFourierModalEnergyReadout.HasExactModalTotalEnergyIdentity)
  | .linearControlNotTotalEnergyControl =>
      PaperFidelity.Separates
        (accurateLinearControlWithoutConservedTotalEnergy
          |>.HasIndependentLinearControl)
        (accurateLinearControlWithoutConservedTotalEnergy
          |>.HasIndependentTotalEnergyControl)
  | .totalEnergyControlNotLinearControl =>
      PaperFidelity.Separates
        (conservedTotalEnergyWithoutAccurateLinearControl
          |>.HasIndependentTotalEnergyControl)
        (conservedTotalEnergyWithoutAccurateLinearControl
          |>.HasIndependentLinearControl)
  | .finiteChainNotFigureOneParticleCount =>
      PaperFidelity.Separates
        (sixtyFourParticleChainWithFigureOneOtherParameters
          |>.HasFiniteSourceChain)
        (sixtyFourParticleChainWithFigureOneOtherParameters
          |>.HasFigureOneParticleCount)
  | .quadraticCoefficientNotFigureOneTimeStep =>
      PaperFidelity.Separates
        (figureOneQuadraticCoefficientWithWrongTimeStep
          |>.HasFigureOneQuadraticCoefficient)
        (figureOneQuadraticCoefficientWithWrongTimeStep.HasFigureOneTimeStep)
  | .roundedCycleCountNotExactExecutedCycles =>
      PaperFidelity.Separates
        (sourceFigureOneQuadraticRunReadout.HasFigureOneRoundedCycleCount)
        (sourceFigureOneQuadraticRunReadout
          |>.HasExactlyThirtyThousandExecutedCycles)
  | .squaredCaptionNotUnsquaredStep =>
      PaperFidelity.Separates
        (IntegrationClock.FigureOneStepAt (Real.sqrt (1 / 8)))
        (Real.sqrt (1 / 8 : Real) = (1 / 8 : Real))
  | .squaredStepNotForwardClock =>
      PaperFidelity.Separates
        ((-Real.sqrt (1 / 8 : Real)) ^ 2 = (1 / 8 : Real))
        (0 < IntegrationClock.elapsedTime (-Real.sqrt (1 / 8)) 1)
  | .roundedCyclesNotExactElapsedTime =>
      PaperFidelity.Separates
        (sourceFigureOneQuadraticRunReadout.HasFigureOneRoundedCycleCount ∧
          sourceFigureOneQuadraticRunReadout.HasFigureOneTimeStep)
        (sourceFigureOneQuadraticRunReadout.HasExactlyReportedElapsedTime)
  | .finiteNonequipartitionNotExcludedLaterEquipartition =>
      PaperFidelity.Separates
        (concentratedHistory.SameFiniteRecordAt (continuedHistory 30000) 30000 ∧
          (∀ cycle, concentratedHistory.totalModalEnergy cycle = 8 ∧
            (continuedHistory 30000).totalModalEnergy cycle = 8) ∧
          ¬concentratedHistory.KineticAverageAgreementAt {1, 2} 0 30000)
        (Not ((continuedHistory 30000).ModalEquipartitionAt 0 30001))
  | .modalNearReturnNotExactFullStateRecurrence =>
      PaperFidelity.Separates
        (oscillatorModalHistory.ModeEnergyReturnAt 1 1 (1 / 100) ∧
          oscillatorReturnContext.NearRecursAt oscillatorEnergyNear Real.pi oscillatorInitial)
        (oscillatorReturnContext.RecursAt Real.pi oscillatorInitial)
  | .selectedRunFailureNotUniversalNonthermalization =>
      PaperFidelity.Separates
        (∀ run : Fin 4, run.val < 3 → ¬(comparisonHistory run).ModalEquipartitionAt 0 30000)
        (∀ run : Fin 4, ¬(comparisonHistory run).ModalEquipartitionAt 0 30000)
  | .finiteKineticAveragesNotAsymptoticDisagreement =>
      PaperFidelity.Separates
        (concentratedHistory.SameFiniteRecordAt (continuedHistory 30000) 30000 ∧
          ¬concentratedHistory.KineticAverageAgreementAt {1, 2} 0 30000)
        (Not (∀ mode, Filter.Tendsto (fun cycles => (continuedHistory 30000).kineticAverage cycles mode)
          Filter.atTop (nhds 2)))
  | .highModeBoundsNotLowModeConcentration =>
      PaperFidelity.Separates
        ((∀ mode, 1 < mode → mode ≤ 4 → balancedHistory.modeEnergy 30000 mode ≤ 20) ∧
          balancedHistory.ModalEquipartitionAt 0 30000)
        (balancedHistory.LowModeConcentrationAt 1 0 30000)
  | .equalTotalEnergiesNotEqualKineticAverages =>
      PaperFidelity.Separates
        (∀ cycle, equalTotalUnequalKineticHistory.modeEnergy cycle 1 =
          equalTotalUnequalKineticHistory.modeEnergy cycle 2)
        (equalTotalUnequalKineticHistory.KineticAverageAgreementAt {1, 2} 0 30000)
  | .someLinearControlsNotEveryRun =>
      PaperFidelity.Separates
        ((∃ run : Fin 3, partialControlFamily run = some exactLinearControl) ∧
          (∀ run control, partialControlFamily run = some control → control.CheckedAt))
        (∀ run : Fin 3, ∃ control, partialControlFamily run = some control)
  | .weakNonlinearityNotExactOneTenth =>
      PaperFidelity.Separates
        ((∀ stretch : Real, |stretch| ≤ 1 / 2 →
          |quadraticControlBondForce stretch - stretch| ≤ (1 / 8) * |stretch|) ∧
          |quadraticControlBondForce (1 / 2) - 1 / 2| / (1 / 2) = 1 / 8)
        (|quadraticControlBondForce (1 / 2) - 1 / 2| / (1 / 2) = 1 / 10)
  | .activeSectorNotAllListedModes =>
      PaperFidelity.Separates
        (oddSectorHistory.ModeDomainAt ∧ oddSectorHistory.ModalEquipartitionAt 0 30000 ∧
          oddSectorHistory.phase = enlargedSectorHistory.phase)
        (enlargedSectorHistory.ModalEquipartitionAt 0 30000)
  | .literalSineSumNotFullCoordinateInverse =>
      PaperFidelity.Separates
        ((∀ mode, rawSineProjection 64 (terminalProfile 64) mode = 0) ∧ terminalProfile 64 64 = 1)
        (InvertsAllListedCoordinatesAt 64)
  | .denominatorNotInteriorCountEndpoint =>
      PaperFidelity.Separates
        (sineProfile 64 1 0 = 0 ∧ sineProfile 64 1 64 = 0)
        (sineProfile 64 1 65 = 0)
  | .rawModalSumNotPhysicalHamiltonian =>
      PaperFidelity.Separates
        (velocityImpulse.FixedEndpointsAt ∧ velocityImpulse.rawModalTotal = 1 ∧
          velocityImpulse.linearHamiltonian = 1 / 2)
        (velocityImpulse.rawModalTotal = velocityImpulse.linearHamiltonian)
  | .printedParticleSumNotPhysicalHamiltonian =>
      PaperFidelity.Separates
        (displacementImpulse.FixedEndpointsAt ∧ displacementImpulse.printedParticleTotal = 2 ∧
          displacementImpulse.linearHamiltonian = 1)
        (displacementImpulse.printedParticleTotal = displacementImpulse.linearHamiltonian)
  | .commonCalibrationNotUnconvertedAbsoluteBound =>
      PaperFidelity.Separates
        (velocityImpulse.FixedEndpointsAt ∧ velocityImpulse.linearHamiltonian ≤ (3 / 4 : Real))
        (velocityImpulse.rawModalTotal ≤ (3 / 4 : Real))
  | .manyCyclesNotManyLinearPeriods =>
      PaperFidelity.Separates
        (10000 ≤ LinearPeriodObservation.shortObservation.cycles ∧
          0 < LinearPeriodObservation.shortObservation.step ∧
          LinearPeriodObservation.shortObservation.elapsedTime = 3 / 100)
        LinearPeriodObservation.shortObservation.ManyPeriodsAt
  | .normalizedEigenrayNotUniqueUnnormalizedVector =>
      PaperFidelity.Separates
        (PerronCountermodels.allOnes.PositiveAt ∧
          PerronCountermodels.allOnes.action (fun _ => 1) = (2 : Real) • (fun _ : Fin 2 => (1 : Real)) ∧
          PerronCountermodels.allOnes.action (fun _ => 2) = (2 : Real) • (fun _ : Fin 2 => (2 : Real)) ∧
          PerronCountermodels.allOnes.direction (fun _ => 1) = PerronCountermodels.allOnes.direction (fun _ => 2))
        ((fun _ : Fin 2 => (1 : Real)) = (fun _ => 2))
  | .directionConvergenceNotRawVectorConvergence =>
      PaperFidelity.Separates
        (PerronCountermodels.allOnes.PositiveAt ∧ PerronCountermodels.allOnes.DirectionConclusionAt ∧
          ∀ coordinate : Fin 2,
            Filter.Tendsto
              (fun cycles => PerronCountermodels.allOnes.direction
                (PerronCountermodels.allOnes.action^[cycles] ![1, 2]) coordinate)
              Filter.atTop (nhds (1 / 2)))
        (∃ value : Real, Filter.Tendsto
          (fun cycles => PerronCountermodels.allOnes.action^[cycles + 1] ![1, 2] 0) Filter.atTop (nhds value))
  | .linearAnalogyAndConewiseLimitsNotUniformFinitePartition =>
      let model := QuasiState.Countermodels.radialQuadratic
      PaperFidelity.Separates
        (PerronCountermodels.allOnes.PositiveAt ∧ PerronCountermodels.allOnes.DirectionConclusionAt ∧
          model.SetupAt ∧ (∀ cycles initial, model.dynamics.UniqueForwardEvolutionAt cycles initial) ∧
          model.FiniteValuesForEachConeOn model.nonvanishingOrbitDomain)
        (model.UniformFiniteDirectionClassesOn model.nonvanishingOrbitDomain)
  | .constantApproximateReadoutNotConstantHamiltonian =>
      PaperFidelity.Separates
        (signReversedRecord.CoordinateDomainAt ∧ signReversedRecord.ReportedConstancyAt ∧
          signReversedRecord.EvaluationAccurateAt ∧ signReversedRecord.ActualDriftBoundAt)
        (signReversedRecord.actualEnergy 1 = signReversedRecord.actualEnergy 0)
  | .linearModalEnergiesNotFullNonlinearEnergy =>
      PaperFidelity.Separates
        ((oppositePhase 1).FixedEndpointsAt ∧ (oppositePhase (-1)).FixedEndpointsAt ∧
          ∀ mode, (oppositePhase 1).rawModalEnergy mode = (oppositePhase (-1)).rawModalEnergy mode)
        (quadratic.hamiltonian (oppositePhase 1) = quadratic.hamiltonian (oppositePhase (-1)))
  | .constantHamiltonianNotEquationsOfMotion =>
      PaperFidelity.Separates
        ((oneSitePhase 1).FixedEndpointsAt ∧
          (∀ site time, HasDerivAt (fun _ : Real => (oneSitePhase 1).displacement site) 0 time ∧
            HasDerivAt (fun _ : Real => (oneSitePhase 1).velocity site) 0 time) ∧
          ∀ _time : Real, quadratic.hamiltonian (oneSitePhase 1) = 1)
        (0 = quadratic.particleForce (oneSitePhase 1) 1)
  | .interiorNewtonNotClosedBoundaryEnergy =>
      PaperFidelity.Separates
        ((∀ time, HamiltonianEnergy.ContinuousChain.Countermodels.drivenCubic.NewtonAt time) ∧
          HamiltonianEnergy.ContinuousChain.Countermodels.drivenCubic.boundaryPower 1 = 9 / 4)
        (HamiltonianEnergy.ContinuousChain.Countermodels.drivenCubic.energy 1 =
          HamiltonianEnergy.ContinuousChain.Countermodels.drivenCubic.energy 0)
  | .smallNetNonlinearEnergyNotWeakBondForces =>
      PaperFidelity.Separates
        ((oneSitePhase 40).FixedEndpointsAt ∧ quadratic.nonlinearEnergy (oneSitePhase 40) = 0 ∧
          quadratic.hamiltonian (oneSitePhase 40) = 1600)
        (quadratic.WeakForceOnPhaseAt (oneSitePhase 40) (1 / 10))
  | .checkedEnergySamplesNotUnrecordedTimes =>
      PaperFidelity.Separates
        (checkedPrefix.CoordinateDomainAt ∧ checkedPrefix.EvaluationAccurateAt ∧
          checkedPrefix.ReportedConstancyAt ∧ checkedPrefix.ActualDriftBoundAt)
        (|checkedPrefix.actualEnergy 2 - checkedPrefix.actualEnergy 0| ≤
          checkedPrefix.driftTolerance * checkedPrefix.reportedEnergy 0 +
            checkedPrefix.evaluationError 2 + checkedPrefix.evaluationError 0)
  | .initialWeakForcesNotLaterWeakForces =>
      PaperFidelity.Separates
        (quadratic.WeakForceOnPhaseAt (laterLargePhase 0) (1 / 10) ∧ checkedPrefix.ActualDriftBoundAt)
        (quadratic.WeakForceOnPhaseAt (laterLargePhase 2) (1 / 10))
  | .positiveReadoutNotPositivePhysicalReference =>
      PaperFidelity.Separates
        (unresolvedReference.CoordinateDomainAt ∧ unresolvedReference.ReportedConstancyAt ∧
          unresolvedReference.EvaluationAccurateAt ∧ unresolvedReference.ActualDriftBoundAt ∧
          |unresolvedReference.actualEnergy 1 - unresolvedReference.actualEnergy 0| /
            unresolvedReference.actualEnergy 0 = 0)
        (0 < unresolvedReference.actualEnergy 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedQuadraticRunNotPrintedChainEquation =>
      exact named_quadratic_run_does_not_supply_equation_one_formula
  | finiteChainNotPrintedFourierProjection =>
      exact finite_chain_setup_does_not_supply_printed_fourier_projection
  | printedFourierProjectionNotPrintedModalEnergy =>
      exact printed_sine_projection_does_not_supply_printed_modal_energy
  | approximateModalSumNotConservedTotalEnergy =>
      obtain ⟨accounting, control, notExact⟩ :=
        omitted_nonlinear_potential_separates_modal_sum_from_exact_total_energy
      exact ⟨⟨accounting, control⟩, notExact⟩
  | linearControlNotTotalEnergyControl =>
      exact accurate_linear_control_does_not_imply_total_energy_conservation
  | totalEnergyControlNotLinearControl =>
      exact total_energy_conservation_does_not_imply_accurate_linear_control
  | finiteChainNotFigureOneParticleCount =>
      exact finite_source_chain_does_not_fix_figure_one_particle_count
  | quadraticCoefficientNotFigureOneTimeStep =>
      exact figure_one_quadratic_coefficient_does_not_fix_integration_timestep
  | roundedCycleCountNotExactExecutedCycles =>
      exact approximately_thirty_thousand_reported_cycles_need_not_be_exact
  | squaredCaptionNotUnsquaredStep =>
      exact ⟨IntegrationClock.the_printed_positive_step_is_realized,
        IntegrationClock.the_caption_does_not_give_the_unsquared_time_step _
          IntegrationClock.the_printed_positive_step_is_realized⟩
  | squaredStepNotForwardClock =>
      have clock := IntegrationClock.the_squared_caption_alone_also_allows_a_backward_clock
      exact ⟨clock.1, not_lt_of_ge clock.2.2.le⟩
  | roundedCyclesNotExactElapsedTime =>
      obtain ⟨reported, step, notExact⟩ :=
        the_reported_cycle_count_and_actual_step_do_not_fix_exact_elapsed_time
      exact ⟨⟨reported, step⟩, notExact⟩
  | finiteNonequipartitionNotExcludedLaterEquipartition =>
      obtain ⟨same, energy, reported, later, _limit⟩ :=
        finite_non_equipartition_is_compatible_with_later_equipartition 30000 (by norm_num)
      exact ⟨⟨same, energy, reported⟩, fun excluded => excluded later⟩
  | modalNearReturnNotExactFullStateRecurrence =>
      obtain ⟨returned, near, notExact⟩ := modal_near_return_does_not_establish_exact_full_state_recurrence
      exact ⟨⟨returned, near⟩, notExact⟩
  | selectedRunFailureNotUniversalNonthermalization =>
      exact selected_run_evidence_does_not_establish_universal_nonthermalization 30000
  | finiteKineticAveragesNotAsymptoticDisagreement =>
      obtain ⟨same, _energy, reported, _later, limit⟩ :=
        finite_non_equipartition_is_compatible_with_later_equipartition 30000 (by norm_num)
      exact ⟨⟨same, reported⟩, fun excluded => excluded limit⟩
  | highModeBoundsNotLowModeConcentration =>
      obtain ⟨bound, equal, notConcentrated⟩ := individual_high_mode_bounds_do_not_supply_low_mode_concentration 30000
      exact ⟨⟨bound, equal⟩, notConcentrated⟩
  | equalTotalEnergiesNotEqualKineticAverages =>
      exact equal_instantaneous_modal_energies_do_not_supply_equal_kinetic_averages 30000 (by norm_num)
  | someLinearControlsNotEveryRun =>
      obtain ⟨available, checked, notEveryRun⟩ := some_actual_linear_controls_do_not_supply_a_control_for_every_run
      exact ⟨⟨available, checked⟩, notEveryRun⟩
  | weakNonlinearityNotExactOneTenth =>
      obtain ⟨weak, ratio, notExact⟩ := a_genuinely_weak_quadratic_force_does_not_have_an_exact_one_tenth_ratio
      exact ⟨⟨weak, ratio⟩, notExact⟩
  | activeSectorNotAllListedModes =>
      obtain ⟨domain, equal, samePhases, notEnlarged⟩ :=
        including_an_inactive_mode_changes_the_actual_equipartition_test 30000
      exact ⟨⟨domain, equal, samePhases⟩, notEnlarged⟩
  | literalSineSumNotFullCoordinateInverse =>
      exact ⟨⟨fun mode => the_terminal_site_is_invisible_to_every_printed_mode 64 mode (by norm_num), rfl⟩,
        the_literal_transform_does_not_invert_all_listed_coordinates 64 (by norm_num)⟩
  | denominatorNotInteriorCountEndpoint =>
      obtain ⟨left, right, shifted⟩ := the_fundamental_profile_distinguishes_two_endpoint_conventions 64 (by norm_num)
      exact ⟨⟨left, right⟩, ne_of_lt shifted⟩
  | rawModalSumNotPhysicalHamiltonian =>
      obtain ⟨raw, physical, unequal⟩ := the_raw_modal_sum_needs_its_four_span_normalization
      exact ⟨⟨the_two_impulses_have_fixed_endpoints_and_actual_hamiltonians.1, raw, physical⟩, unequal⟩
  | printedParticleSumNotPhysicalHamiltonian =>
      obtain ⟨printed, physical, unequal⟩ := the_printed_particle_sum_is_not_the_fixed_end_hamiltonian
      exact ⟨⟨the_two_impulses_have_fixed_endpoints_and_actual_hamiltonians.2.1, printed, physical⟩, unequal⟩
  | commonCalibrationNotUnconvertedAbsoluteBound =>
      obtain ⟨converted, unconverted⟩ := a_common_energy_calibration_does_not_preserve_an_unconverted_absolute_bound
      exact ⟨⟨the_two_impulses_have_fixed_endpoints_and_actual_hamiltonians.1, converted⟩, unconverted⟩
  | manyCyclesNotManyLinearPeriods =>
      obtain ⟨cycles, step, elapsed, notMany⟩ :=
        LinearPeriodObservation.many_computational_cycles_do_not_supply_many_linear_periods
      exact ⟨⟨cycles, step, elapsed⟩, notMany⟩
  | normalizedEigenrayNotUniqueUnnormalizedVector =>
      obtain ⟨positive, first, second, direction, different⟩ :=
        PerronCountermodels.positive_eigenvectors_are_unique_only_after_normalization
      exact ⟨⟨positive, first, second, direction⟩, different⟩
  | directionConvergenceNotRawVectorConvergence =>
      obtain ⟨positive, comparison, direction, notRaw⟩ :=
        PerronCountermodels.normalized_direction_convergence_does_not_supply_a_finite_vector_limit
      exact ⟨⟨positive, comparison, direction⟩, notRaw⟩
  | linearAnalogyAndConewiseLimitsNotUniformFinitePartition =>
      obtain ⟨setup, conewise, notUniform⟩ :=
        QuasiState.Countermodels.the_all_initial_direction_quantifiers_are_not_equivalent_even_for_weak_quadratic_dynamics
      exact ⟨⟨PerronCountermodels.the_matrix_has_strictly_positive_entries,
        PerronCountermodels.the_positive_matrix_comparison_is_fully_inhabited, setup,
        QuasiState.Countermodels.radialQuadratic.the_public_dynamics_interface_gives_unique_quadratic_evolution,
        conewise⟩, notUniform⟩
  | constantApproximateReadoutNotConstantHamiltonian =>
      obtain ⟨domain, reported, accurate, bound, different⟩ := constant_approximate_energy_has_a_nonzero_actual_drift
      exact ⟨⟨domain, reported, accurate, bound⟩, different⟩
  | linearModalEnergiesNotFullNonlinearEnergy =>
      obtain ⟨first, last, modes, different⟩ := identical_linear_modal_energies_need_not_determine_the_nonlinear_hamiltonian
      exact ⟨⟨first, last, modes⟩, different⟩
  | constantHamiltonianNotEquationsOfMotion =>
      obtain ⟨domain, derivatives, conserved, notNewton⟩ := a_static_fixed_end_curve_conserves_energy_but_fails_newtons_equation
      exact ⟨⟨domain, derivatives, conserved⟩, notNewton⟩
  | interiorNewtonNotClosedBoundaryEnergy =>
      obtain ⟨newton, power, different⟩ :=
        HamiltonianEnergy.ContinuousChain.Countermodels.interior_newton_equations_do_not_remove_boundary_work
      exact ⟨⟨newton, power⟩, different⟩
  | smallNetNonlinearEnergyNotWeakBondForces =>
      obtain ⟨domain, cancellation, energy, notWeak⟩ := zero_net_nonlinear_energy_does_not_bound_the_actual_bond_forces
      exact ⟨⟨domain, cancellation, energy⟩, notWeak⟩
  | checkedEnergySamplesNotUnrecordedTimes =>
      obtain ⟨domain, accurate, reported, checked, notEverywhere⟩ := a_finite_energy_check_does_not_control_an_unrecorded_cycle
      exact ⟨⟨domain, accurate, reported, checked⟩, notEverywhere⟩
  | initialWeakForcesNotLaterWeakForces =>
      obtain ⟨initial, checked, notLater⟩ := initial_weak_forces_and_checked_energy_do_not_control_later_forces
      exact ⟨⟨initial, checked⟩, notLater⟩
  | positiveReadoutNotPositivePhysicalReference =>
      obtain ⟨domain, reported, accurate, checked, totalized, notPositive⟩ :=
        positive_reported_energy_does_not_supply_a_physical_relative_normalization
      exact ⟨⟨domain, reported, accurate, checked, totalized⟩, notPositive⟩

theorem fidelity_certificate
    {T : FPUTypes}
    (context : SemanticContext T)
    (validation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteChainAndValidation)
    (quadratic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quadraticNearReturn)
    (family : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteFamilyNonmixing)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    (linear : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .positiveLinearComparison)
    (quasiState : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiStateProposal) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | finiteChainAndValidation => exact validation
  | quadraticNearReturn => exact quadratic
  | finiteFamilyNonmixing => exact family
  | scope => exact scope
  | positiveLinearComparison => exact linear
  | quasiStateProposal => exact quasiState

end Fidelity

namespace SemanticContext

/-- The certified equation-(1) output supplies an actual continuous model.
Its conserved energy is not identified with the numerical readout. -/
theorem certified_quadratic_route_conserves_the_exact_hamiltonian
    {T : FPUTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quadraticNearReturn) (start finish : Real) :
    (context.framework.continuousChain context.framework.quadraticPureModeRun).energy finish =
      (context.framework.continuousChain context.framework.quadraticPureModeRun).energy start := by
  have equation : context.interpretAtom .equationOneQuadraticChainFormula :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .quadraticNearReturn .quadraticEquation (.atom .equationOneQuadraticChainFormula) certificate
      (by change ClaimId.quadraticEquation ∈ quadraticRoute.outputs; decide) (by rfl)
  exact context.framework.equation_one_conserves_the_actual_nonlinear_hamiltonian
    context.framework.quadraticPureModeRun equation start finish

end SemanticContext

end PhysicsLogic.Papers.FermiPastaUlam1955
