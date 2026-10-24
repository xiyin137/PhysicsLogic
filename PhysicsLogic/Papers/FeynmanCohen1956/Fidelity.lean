import PhysicsLogic.Papers.FeynmanCohen1956.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for FeynmanCohen1956

Landau's phonon benchmark, current-conserving backflow, Kirkwood three-body approximation, momentum-resolved variational bounds, finite roton-gap intervals, vortex interpretation, and high-momentum scope remain separate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FeynmanCohen1956

open PhysicsLogic.Logic

namespace Fidelity

open VariationalEnergyFormulaReadout.Countermodels
open CorrelatedExcitationFramework.Countermodels

def simpleBenchmarkDependencySteps : List StepId :=
  [.deriveSimpleBenchmark, .stateLandauBenchmark, .stateSimpleSetup,
   .importSimpleCalculation]

def simpleFormulaDependencySteps : List StepId :=
  [.retainEquationNineFormulaPackage, .deriveSimpleBenchmark, .stateLandauBenchmark,
   .stateSimpleSetup, .importSimpleCalculation]

def packetDiagnosisDependencySteps : List StepId :=
  [.derivePacketDiagnosis, .deriveSimpleBenchmark, .stateLandauBenchmark,
   .stateSimpleSetup, .importSimpleCalculation, .importPacketCalculation]

def returnFlowMechanismDependencySteps : List StepId :=
  [.deriveReturnFlowMechanism, .derivePacketDiagnosis, .deriveSimpleBenchmark,
   .stateLandauBenchmark, .stateSimpleSetup, .importSimpleCalculation,
   .importPacketCalculation, .importMechanismCalculation]

def backflowTrialDependencySteps : List StepId :=
  [.deriveBackflowTrial, .deriveReturnFlowMechanism, .derivePacketDiagnosis,
   .deriveSimpleBenchmark, .stateLandauBenchmark, .stateSimpleSetup,
   .importSimpleCalculation, .importPacketCalculation, .importMechanismCalculation,
   .importTrialCalculation]

def vortexInterpretationDependencySteps : List StepId :=
  [.deriveVortexInterpretation, .deriveBackflowTrial, .deriveReturnFlowMechanism,
   .derivePacketDiagnosis, .deriveSimpleBenchmark, .stateLandauBenchmark,
   .stateSimpleSetup, .importSimpleCalculation, .importPacketCalculation,
   .importMechanismCalculation, .importTrialCalculation, .importVortexAssessment]

def kirkwoodCorrectionDependencySteps : List StepId :=
  [.deriveKirkwoodCorrection, .stateDiffractionData, .stateCorrelationIdentities,
   .importKirkwoodCalculation]

def controlledCorrelationsDependencySteps : List StepId :=
  [.deriveControlledCorrelations, .deriveKirkwoodCorrection, .stateDiffractionData,
   .stateCorrelationIdentities, .importKirkwoodCalculation, .importRemainderCalculation]

def improvedNormDependencySteps : List StepId :=
  [.deriveImprovedNorm, .deriveBackflowTrial, .deriveReturnFlowMechanism,
   .derivePacketDiagnosis, .deriveSimpleBenchmark, .stateLandauBenchmark,
   .stateSimpleSetup, .importSimpleCalculation, .importPacketCalculation,
   .importMechanismCalculation, .importTrialCalculation, .deriveControlledCorrelations,
   .deriveKirkwoodCorrection, .stateDiffractionData, .stateCorrelationIdentities,
   .importKirkwoodCalculation, .importRemainderCalculation, .importNormCalculation]

def improvedNumeratorDependencySteps : List StepId :=
  [.deriveImprovedNumerator, .deriveBackflowTrial, .deriveReturnFlowMechanism,
   .derivePacketDiagnosis, .deriveSimpleBenchmark, .stateLandauBenchmark,
   .stateSimpleSetup, .importSimpleCalculation, .importPacketCalculation,
   .importMechanismCalculation, .importTrialCalculation, .deriveControlledCorrelations,
   .deriveKirkwoodCorrection, .stateDiffractionData, .stateCorrelationIdentities,
   .importKirkwoodCalculation, .importRemainderCalculation, .importNumeratorCalculation]

def improvedSpectrumDependencySteps : List StepId :=
  [.deriveImprovedSpectrum, .deriveImprovedNorm, .deriveBackflowTrial,
   .deriveReturnFlowMechanism, .derivePacketDiagnosis, .deriveSimpleBenchmark,
   .stateLandauBenchmark, .stateSimpleSetup, .importSimpleCalculation,
   .importPacketCalculation, .importMechanismCalculation, .importTrialCalculation,
   .deriveControlledCorrelations, .deriveKirkwoodCorrection, .stateDiffractionData,
   .stateCorrelationIdentities, .importKirkwoodCalculation, .importRemainderCalculation,
   .importNormCalculation, .deriveImprovedNumerator, .importNumeratorCalculation,
   .importVariationalCalculation]

def spectrumFormulaDependencySteps : List StepId :=
  [.retainEquationSixtyOneFormulaPackage, .deriveImprovedSpectrum, .deriveImprovedNorm,
   .deriveBackflowTrial, .deriveReturnFlowMechanism, .derivePacketDiagnosis,
   .deriveSimpleBenchmark, .stateLandauBenchmark, .stateSimpleSetup,
   .importSimpleCalculation, .importPacketCalculation, .importMechanismCalculation,
   .importTrialCalculation, .deriveControlledCorrelations, .deriveKirkwoodCorrection,
   .stateDiffractionData, .stateCorrelationIdentities, .importKirkwoodCalculation,
   .importRemainderCalculation, .importNormCalculation, .deriveImprovedNumerator,
   .importNumeratorCalculation, .importVariationalCalculation]

def optimizedGapDependencySteps : List StepId :=
  [.deriveOptimizedGap, .deriveImprovedSpectrum, .deriveImprovedNorm,
   .deriveBackflowTrial, .deriveReturnFlowMechanism, .derivePacketDiagnosis,
   .deriveSimpleBenchmark, .stateLandauBenchmark, .stateSimpleSetup,
   .importSimpleCalculation, .importPacketCalculation, .importMechanismCalculation,
   .importTrialCalculation, .deriveControlledCorrelations, .deriveKirkwoodCorrection,
   .stateDiffractionData, .stateCorrelationIdentities, .importKirkwoodCalculation,
   .importRemainderCalculation, .importNormCalculation, .deriveImprovedNumerator,
   .importNumeratorCalculation, .importVariationalCalculation,
   .importOptimizationCalculation]

def gapFormulaDependencySteps : List StepId :=
  [.retainEquationSixtyThreeFormulaPackage, .deriveOptimizedGap,
   .deriveImprovedSpectrum, .deriveImprovedNorm, .deriveBackflowTrial,
   .deriveReturnFlowMechanism, .derivePacketDiagnosis, .deriveSimpleBenchmark,
   .stateLandauBenchmark, .stateSimpleSetup, .importSimpleCalculation,
   .importPacketCalculation, .importMechanismCalculation, .importTrialCalculation,
   .deriveControlledCorrelations, .deriveKirkwoodCorrection, .stateDiffractionData,
   .stateCorrelationIdentities, .importKirkwoodCalculation, .importRemainderCalculation,
   .importNormCalculation, .deriveImprovedNumerator, .importNumeratorCalculation,
   .importVariationalCalculation, .importOptimizationCalculation]

def momentumScopeDependencySteps : List StepId :=
  [.deriveMomentumScope, .deriveOptimizedGap, .deriveImprovedSpectrum,
   .deriveImprovedNorm, .deriveBackflowTrial, .deriveReturnFlowMechanism,
   .derivePacketDiagnosis, .deriveSimpleBenchmark, .stateLandauBenchmark,
   .stateSimpleSetup, .importSimpleCalculation, .importPacketCalculation,
   .importMechanismCalculation, .importTrialCalculation, .deriveControlledCorrelations,
   .deriveKirkwoodCorrection, .stateDiffractionData, .stateCorrelationIdentities,
   .importKirkwoodCalculation, .importRemainderCalculation, .importNormCalculation,
   .deriveImprovedNumerator, .importNumeratorCalculation, .importVariationalCalculation,
   .importOptimizationCalculation, .importRegimeAssessment]

def accuracyAssessmentDependencySteps : List StepId :=
  [.deriveAccuracyAssessment, .deriveControlledCorrelations, .deriveKirkwoodCorrection,
   .stateDiffractionData, .stateCorrelationIdentities, .importKirkwoodCalculation,
   .importRemainderCalculation, .deriveOptimizedGap, .deriveImprovedSpectrum,
   .deriveImprovedNorm, .deriveBackflowTrial, .deriveReturnFlowMechanism,
   .derivePacketDiagnosis, .deriveSimpleBenchmark, .stateLandauBenchmark,
   .stateSimpleSetup, .importSimpleCalculation, .importPacketCalculation,
   .importMechanismCalculation, .importTrialCalculation, .importNormCalculation,
   .deriveImprovedNumerator, .importNumeratorCalculation, .importVariationalCalculation,
   .importOptimizationCalculation, .importAccuracyCalculation]

def thermodynamicScopeDependencySteps : List StepId :=
  [.deriveThermodynamicScope, .deriveOptimizedGap, .deriveImprovedSpectrum,
   .deriveImprovedNorm, .deriveBackflowTrial, .deriveReturnFlowMechanism,
   .derivePacketDiagnosis, .deriveSimpleBenchmark, .stateLandauBenchmark,
   .stateSimpleSetup, .importSimpleCalculation, .importPacketCalculation,
   .importMechanismCalculation, .importTrialCalculation, .deriveControlledCorrelations,
   .deriveKirkwoodCorrection, .stateDiffractionData, .stateCorrelationIdentities,
   .importKirkwoodCalculation, .importRemainderCalculation, .importNormCalculation,
   .deriveImprovedNumerator, .importNumeratorCalculation, .importVariationalCalculation,
   .importOptimizationCalculation, .deriveMomentumScope, .importRegimeAssessment,
   .importThermodynamicAssessment]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveSimpleBenchmark, .stateLandauBenchmark,
   .stateSimpleSetup, .importSimpleCalculation, .derivePacketDiagnosis,
   .importPacketCalculation, .deriveReturnFlowMechanism, .importMechanismCalculation,
   .deriveBackflowTrial, .importTrialCalculation, .deriveVortexInterpretation,
   .importVortexAssessment, .stateDiffractionData, .stateCorrelationIdentities,
   .deriveControlledCorrelations, .deriveKirkwoodCorrection, .importKirkwoodCalculation,
   .importRemainderCalculation, .deriveImprovedSpectrum, .deriveImprovedNorm,
   .importNormCalculation, .deriveImprovedNumerator, .importNumeratorCalculation,
   .importVariationalCalculation, .deriveOptimizedGap, .importOptimizationCalculation,
   .deriveMomentumScope, .importRegimeAssessment, .deriveAccuracyAssessment,
   .importAccuracyCalculation, .deriveThermodynamicScope, .importThermodynamicAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .landauBenchmark, expectedSteps := [.stateLandauBenchmark] },
   { claim := .simpleSetup, expectedSteps := [.stateSimpleSetup] },
   { claim := .simpleCalculation, expectedSteps := [.importSimpleCalculation] },
   { claim := .simpleBenchmark, expectedSteps := simpleBenchmarkDependencySteps },
   { claim := .simpleFormula, expectedSteps := simpleFormulaDependencySteps },
   { claim := .packetCalculation, expectedSteps := [.importPacketCalculation] },
   { claim := .packetDiagnosis, expectedSteps := packetDiagnosisDependencySteps },
   { claim := .mechanismCalculation, expectedSteps := [.importMechanismCalculation] },
   { claim := .returnFlowMechanism, expectedSteps := returnFlowMechanismDependencySteps },
   { claim := .trialCalculation, expectedSteps := [.importTrialCalculation] },
   { claim := .backflowTrial, expectedSteps := backflowTrialDependencySteps },
   { claim := .vortexAssessment, expectedSteps := [.importVortexAssessment] },
   { claim := .vortexInterpretation, expectedSteps := vortexInterpretationDependencySteps },
   { claim := .diffractionData, expectedSteps := [.stateDiffractionData] },
   { claim := .correlationIdentities, expectedSteps := [.stateCorrelationIdentities] },
   { claim := .kirkwoodCalculation, expectedSteps := [.importKirkwoodCalculation] },
   { claim := .kirkwoodCorrection, expectedSteps := kirkwoodCorrectionDependencySteps },
   { claim := .remainderCalculation, expectedSteps := [.importRemainderCalculation] },
   { claim := .controlledCorrelations, expectedSteps := controlledCorrelationsDependencySteps },
   { claim := .normCalculation, expectedSteps := [.importNormCalculation] },
   { claim := .improvedNorm, expectedSteps := improvedNormDependencySteps },
   { claim := .numeratorCalculation, expectedSteps := [.importNumeratorCalculation] },
   { claim := .improvedNumerator, expectedSteps := improvedNumeratorDependencySteps },
   { claim := .variationalCalculation, expectedSteps := [.importVariationalCalculation] },
   { claim := .improvedSpectrum, expectedSteps := improvedSpectrumDependencySteps },
   { claim := .spectrumFormula, expectedSteps := spectrumFormulaDependencySteps },
   { claim := .optimizationCalculation, expectedSteps := [.importOptimizationCalculation] },
   { claim := .optimizedGap, expectedSteps := optimizedGapDependencySteps },
   { claim := .gapFormula, expectedSteps := gapFormulaDependencySteps },
   { claim := .regimeAssessment, expectedSteps := [.importRegimeAssessment] },
   { claim := .momentumScope, expectedSteps := momentumScopeDependencySteps },
   { claim := .accuracyCalculation, expectedSteps := [.importAccuracyCalculation] },
   { claim := .accuracyAssessment, expectedSteps := accuracyAssessmentDependencySteps },
   { claim := .thermodynamicAssessment, expectedSteps := [.importThermodynamicAssessment] },
   { claim := .thermodynamicScope, expectedSteps := thermodynamicScopeDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .landauBenchmark,
     expectedStatuses := [.paperDerivation] },
   { claim := .simpleSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .simpleCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .simpleBenchmark,
     expectedStatuses := [.paperDerivation] },
   { claim := .simpleFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .packetCalculation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .packetDiagnosis,
     expectedStatuses := [.physicalPrinciple, .paperDerivation] },
   { claim := .mechanismCalculation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .returnFlowMechanism,
     expectedStatuses := [.physicalPrinciple, .paperDerivation] },
   { claim := .trialCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .backflowTrial,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .paperDerivation] },
   { claim := .vortexAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .vortexInterpretation,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .physicalPrinciple, .paperDerivation] },
   { claim := .diffractionData,
     expectedStatuses := [.importedResult] },
   { claim := .correlationIdentities,
     expectedStatuses := [.controlledApproximation] },
   { claim := .kirkwoodCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .kirkwoodCorrection,
     expectedStatuses := [.controlledApproximation, .importedResult] },
   { claim := .remainderCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .controlledCorrelations,
     expectedStatuses := [.controlledApproximation, .importedResult] },
   { claim := .normCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .improvedNorm,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .paperDerivation, .importedResult] },
   { claim := .numeratorCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .improvedNumerator,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .paperDerivation, .importedResult] },
   { claim := .variationalCalculation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .improvedSpectrum,
     expectedStatuses := [.physicalPrinciple, .controlledApproximation, .paperDerivation, .importedResult] },
   { claim := .spectrumFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .importedResult] },
   { claim := .optimizationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .optimizedGap,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .paperDerivation, .importedResult] },
   { claim := .gapFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple, .importedResult] },
   { claim := .regimeAssessment,
     expectedStatuses := [.controlledApproximation] },
   { claim := .momentumScope,
     expectedStatuses := [.controlledApproximation, .physicalPrinciple, .paperDerivation, .importedResult] },
   { claim := .accuracyCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .accuracyAssessment,
     expectedStatuses := [.controlledApproximation, .importedResult, .physicalPrinciple, .paperDerivation] },
   { claim := .thermodynamicAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .thermodynamicScope,
     expectedStatuses := [.interpretiveInference, .controlledApproximation, .physicalPrinciple, .paperDerivation, .importedResult] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .interpretiveInference, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .landauBenchmark, expectedRoutes := [] },
   { route := .simpleTrial, expectedRoutes := [.landauBenchmark] },
   { route := .localizedPacket, expectedRoutes := [.simpleTrial] },
   { route := .returnFlowMechanism, expectedRoutes := [.localizedPacket] },
   { route := .backflowTrial, expectedRoutes := [.returnFlowMechanism] },
   { route := .vortexInterpretation, expectedRoutes := [.backflowTrial] },
   { route := .diffractionData, expectedRoutes := [] },
   { route := .correlationIdentities, expectedRoutes := [] },
   { route := .kirkwoodCorrection, expectedRoutes := [.diffractionData, .correlationIdentities] },
   { route := .correlationRemainders, expectedRoutes := [.kirkwoodCorrection] },
   { route := .improvedNorm, expectedRoutes := [.backflowTrial, .correlationRemainders] },
   { route := .improvedNumerator, expectedRoutes := [.backflowTrial, .correlationRemainders] },
   { route := .variationalSpectrum, expectedRoutes := [.improvedNorm, .improvedNumerator] },
   { route := .optimizedGap, expectedRoutes := [.variationalSpectrum] },
   { route := .momentumRegimes, expectedRoutes := [.optimizedGap] },
   { route := .accuracyAssessment, expectedRoutes := [.correlationRemainders, .optimizedGap] },
   { route := .thermodynamicScope, expectedRoutes := [.optimizedGap, .momentumRegimes] },
   { route := .completeScopedResult, expectedRoutes := [.simpleTrial, .localizedPacket, .returnFlowMechanism, .backflowTrial, .vortexInterpretation, .diffractionData, .correlationIdentities, .correlationRemainders, .variationalSpectrum, .optimizedGap, .momentumRegimes, .accuracyAssessment, .thermodynamicScope] }]

inductive BoundaryId where
  | namedVariationalOutputNotPrintedFormula
  | phononExactnessNotRotonExactness
  | variationalBoundNotExactEnergy
  | correctKirkwoodLimitsNotFullIdentity
  | pairDiffractionNotExactThreeBodyData
  | currentConservationNotVortexOntology
  | vortexInterpretationNotExactOntology
  | linearizedLimitNotNonlinearCalculation
  | calculatedHighBranchNotLowest
  | goodGapNotAllObservables
  | plausibleTrialNotExactEnergy
  | gapErrorIntervalNotSingleModeSaturation
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedVariationalOutputNotPrintedFormula =>
      PaperFidelity.Separates
        (NamedVariationalEnergyOutputsAt wrongNamedVariationalEnergyReadout)
        (wrongNamedVariationalEnergyReadout.SourceFormulaAt)
  | .phononExactnessNotRotonExactness =>
      PaperFidelity.Separates
        (controlledRotonEstimateWithoutExactSpectrum.HasExactPhononLimit)
        (controlledRotonEstimateWithoutExactSpectrum.HasExactRotonEnergy)
  | .variationalBoundNotExactEnergy =>
      PaperFidelity.Separates
        (controlledRotonEstimateWithoutExactSpectrum.HasVariationalRotonUpperBound)
        (controlledRotonEstimateWithoutExactSpectrum.HasExactRotonEnergy)
  | .correctKirkwoodLimitsNotFullIdentity =>
      PaperFidelity.Separates
        (controlledPairDataWithoutExactThreeBodyIdentity.HasCorrectKirkwoodLimits)
        (controlledPairDataWithoutExactThreeBodyIdentity.HasRigorousThreeBodyIdentity)
  | .pairDiffractionNotExactThreeBodyData =>
      PaperFidelity.Separates
        (controlledPairDataWithoutExactThreeBodyIdentity.HasMeasuredPairDiffractionData)
        (controlledPairDataWithoutExactThreeBodyIdentity.HasExactThreeBodyCorrelationData)
  | .currentConservationNotVortexOntology =>
      PaperFidelity.Separates
        (conservedBackflowWithOpenVortexAndNonlinearClaims.HasCurrentConservingBackflow)
        (conservedBackflowWithOpenVortexAndNonlinearClaims.HasExactVortexOntology)
  | .vortexInterpretationNotExactOntology =>
      PaperFidelity.Separates
        (conservedBackflowWithOpenVortexAndNonlinearClaims.HasVortexInterpretation)
        (conservedBackflowWithOpenVortexAndNonlinearClaims.HasExactVortexOntology)
  | .linearizedLimitNotNonlinearCalculation =>
      PaperFidelity.Separates
        (conservedBackflowWithOpenVortexAndNonlinearClaims.HasLinearizedHighMomentumCalculation)
        (conservedBackflowWithOpenVortexAndNonlinearClaims.HasNonlinearHighMomentumCalculation)
  | .calculatedHighBranchNotLowest =>
      PaperFidelity.Separates
        (controlledRotonEstimateWithoutExactSpectrum.HasCalculatedHighMomentumBranch)
        (controlledRotonEstimateWithoutExactSpectrum.HasLowestHighMomentumBranch)
  | .goodGapNotAllObservables =>
      PaperFidelity.Separates
        (controlledRotonEstimateWithoutExactSpectrum.HasReportedRotonGapInterval)
        (controlledRotonEstimateWithoutExactSpectrum.HasAccurateAllObservables)
  | .plausibleTrialNotExactEnergy =>
      PaperFidelity.Separates
        (controlledRotonEstimateWithoutExactSpectrum.HasPhysicallyReasonableTrialState)
        (controlledRotonEstimateWithoutExactSpectrum.HasExactRotonEnergy)
  | .gapErrorIntervalNotSingleModeSaturation =>
      PaperFidelity.Separates
        (controlledRotonEstimateWithoutExactSpectrum.HasReportedRotonGapInterval)
        (controlledRotonEstimateWithoutExactSpectrum.HasSingleModeSaturation)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedVariationalOutputNotPrintedFormula =>
      exact named_variational_outputs_do_not_supply_printed_energy_formulas
  | phononExactnessNotRotonExactness =>
      exact simple_phonon_exactness_does_not_supply_roton_exactness
  | variationalBoundNotExactEnergy =>
      exact variational_upper_bound_does_not_supply_exact_sector_energy
  | correctKirkwoodLimitsNotFullIdentity =>
      exact kirkwood_limits_do_not_supply_rigorous_identity_proof
  | pairDiffractionNotExactThreeBodyData =>
      exact pair_diffraction_data_do_not_supply_exact_three_body_data
  | currentConservationNotVortexOntology =>
      exact current_conserving_backflow_does_not_supply_vortex_ontology
  | vortexInterpretationNotExactOntology =>
      exact vortex_interpretation_does_not_supply_exact_ontology
  | linearizedLimitNotNonlinearCalculation =>
      exact linearized_high_momentum_limit_does_not_supply_nonlinear_calculation
  | calculatedHighBranchNotLowest =>
      exact calculated_high_branch_does_not_make_it_lowest
  | goodGapNotAllObservables =>
      exact good_gap_energy_does_not_guarantee_all_observables
  | plausibleTrialNotExactEnergy =>
      exact reasonable_wave_function_judgment_does_not_supply_exact_energy
  | gapErrorIntervalNotSingleModeSaturation =>
      exact finite_error_interval_does_not_supply_single_mode_saturation

theorem fidelity_certificate
    {T : FeynmanCohenTypes}
    (context : SemanticContext T)
    (landauBenchmark : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .landauBenchmark)
    (simpleTrial : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .simpleTrial)
    (localizedPacket : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localizedPacket)
    (returnFlowMechanism : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .returnFlowMechanism)
    (backflowTrial : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .backflowTrial)
    (vortexInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vortexInterpretation)
    (diffractionData : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .diffractionData)
    (correlationIdentities : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationIdentities)
    (kirkwoodCorrection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kirkwoodCorrection)
    (correlationRemainders : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationRemainders)
    (improvedNorm : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .improvedNorm)
    (improvedNumerator : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .improvedNumerator)
    (variationalSpectrum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variationalSpectrum)
    (optimizedGap : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .optimizedGap)
    (momentumRegimes : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .momentumRegimes)
    (accuracyAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .accuracyAssessment)
    (thermodynamicScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicScope)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | landauBenchmark => exact landauBenchmark
  | simpleTrial => exact simpleTrial
  | localizedPacket => exact localizedPacket
  | returnFlowMechanism => exact returnFlowMechanism
  | backflowTrial => exact backflowTrial
  | vortexInterpretation => exact vortexInterpretation
  | diffractionData => exact diffractionData
  | correlationIdentities => exact correlationIdentities
  | kirkwoodCorrection => exact kirkwoodCorrection
  | correlationRemainders => exact correlationRemainders
  | improvedNorm => exact improvedNorm
  | improvedNumerator => exact improvedNumerator
  | variationalSpectrum => exact variationalSpectrum
  | optimizedGap => exact optimizedGap
  | momentumRegimes => exact momentumRegimes
  | accuracyAssessment => exact accuracyAssessment
  | thermodynamicScope => exact thermodynamicScope
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.FeynmanCohen1956
