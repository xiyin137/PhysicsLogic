import PhysicsLogic.Papers.KaplanSavageWise1998.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for KaplanSavageWise1998

PDS bubble summation, printed equation-(4)-(5) formulas, equation-(13) single
insertions, exact and perturbative unitarity, effective-range matching, beta
functions, large-scattering-length power counting, explicit pions, scale
cancellation, fitted singlet data, and mixed-order coupled channels remain
source-distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Logic

namespace Fidelity

open PionlessPDSFormulaReadout.Countermodels
open PionlessContactExpansionReadout.Countermodels
open NuclearScatteringFramework.Countermodels

universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit

def loopIntegralDependencySteps : List StepId :=
  [.deriveLoopIntegral, .statePDSSetup, .stateLoopCalculation]

def loopFormulaDependencySteps : List StepId :=
  [.retainPDSLoopFormula, .statePDSSetup, .stateLoopCalculation]

def amplitudeDependencySteps : List StepId :=
  [.derivePDSAmplitude, .statePDSSetup, .deriveLoopIntegral, .stateLoopCalculation,
   .stateResummationCalculation]

def amplitudeFormulaDependencySteps : List StepId :=
  [.retainPDSAmplitudeFormula, .statePDSSetup, .deriveLoopIntegral, .stateLoopCalculation,
   .stateResummationCalculation]

def unitarityDependencySteps : List StepId :=
  [.deriveUnitarity, .derivePDSAmplitude, .statePDSSetup, .deriveLoopIntegral,
   .stateLoopCalculation, .stateResummationCalculation, .retainPDSAmplitudeFormula,
   .stateUnitarityCalculation]

def betaFunctionsDependencySteps : List StepId :=
  [.deriveBetaFunctions, .derivePDSAmplitude, .statePDSSetup, .deriveLoopIntegral,
   .stateLoopCalculation, .stateResummationCalculation, .stateEffectiveRangeMatching,
   .imposePhysicalScaleIndependence, .stateRGCalculation]

def c0C2RGControlDependencySteps : List StepId :=
  [.deriveC0C2RGControl, .derivePDSAmplitude, .statePDSSetup, .deriveLoopIntegral,
   .stateLoopCalculation, .stateResummationCalculation, .stateEffectiveRangeMatching,
   .imposePhysicalScaleIndependence, .stateRGCalculation]

def fullScaleIndependenceDependencySteps : List StepId :=
  [.deriveFullScaleIndependence, .derivePDSAmplitude, .statePDSSetup, .deriveLoopIntegral,
   .stateLoopCalculation, .stateResummationCalculation, .stateEffectiveRangeMatching,
   .imposePhysicalScaleIndependence, .stateRGCalculation]

def naturalMSValidityDependencySteps : List StepId :=
  [.deriveNaturalMSValidity, .stateNaturalMSRegime, .stateNaturalMSCalculation]

def largeLengthMSWindowDependencySteps : List StepId :=
  [.deriveLargeLengthMSWindow, .stateLargeLengthMSRegime, .stateLargeLengthMSCalculation]

def largeLengthMSRestrictionDependencySteps : List StepId :=
  [.deriveLargeLengthMSRestriction, .stateLargeLengthMSRegime, .stateLargeLengthMSCalculation]

def mixedExpansionDependencySteps : List StepId :=
  [.deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation]

def amplitudeExpansionDependencySteps : List StepId :=
  [.deriveAmplitudeExpansion, .stateScalingSetup, .stateScalingCalculation]

def sharedPowerCountingDependencySteps : List StepId :=
  [.realizeSharedPowerCounting, .deriveMixedExpansion, .stateScalingSetup,
   .stateScalingCalculation]

def pionSetupDependencySteps : List StepId :=
  [.statePionSetup, .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation]

def potentialPionDependencySteps : List StepId :=
  [.derivePotentialPionOrder, .statePionSetup, .deriveMixedExpansion, .stateScalingSetup,
   .stateScalingCalculation, .statePionCalculation]

def radiationPionAbsenceDependencySteps : List StepId :=
  [.deriveRadiationPionAbsence, .statePionSetup, .deriveMixedExpansion, .stateScalingSetup,
   .stateScalingCalculation, .statePionCalculation]

def logarithmicScaleDependenceDependencySteps : List StepId :=
  [.deriveLogarithmicDependence, .statePionSetup, .deriveMixedExpansion, .stateScalingSetup,
   .stateScalingCalculation, .statePionCalculation]

def d2RequiredDependencySteps : List StepId :=
  [.requireD2Counterterm, .statePionSetup, .deriveMixedExpansion, .stateScalingSetup,
   .stateScalingCalculation, .statePionCalculation]

def d2UnsuppressedDependencySteps : List StepId :=
  [.deriveD2Unsuppressed, .statePionSetup, .deriveMixedExpansion, .stateScalingSetup,
   .stateScalingCalculation, .statePionCalculation]

def pionInclusiveRGControlDependencySteps : List StepId :=
  [.derivePionInclusiveRGControl, .statePionSetup, .deriveMixedExpansion, .stateScalingSetup,
   .stateScalingCalculation, .statePionCalculation]

def subleadingCompleteDependencySteps : List StepId :=
  [.deriveSubleadingCompleteness, .statePionSetup, .deriveMixedExpansion, .stateScalingSetup,
   .stateScalingCalculation, .statePionCalculation]

def weinbergFailureDependencySteps : List StepId :=
  [.excludeWeinbergCounting, .statePionSetup, .deriveMixedExpansion, .stateScalingSetup,
   .stateScalingCalculation, .requireD2Counterterm, .statePionCalculation,
   .deriveD2Unsuppressed]

def fullPionScaleIndependenceDependencySteps : List StepId :=
  [.deriveFullPionScaleIndependence, .derivePionInclusiveRGControl, .statePionSetup,
   .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation, .statePionCalculation,
   .deriveSubleadingCompleteness, .stateScaleCancellation]

def truncatedScaleIndependenceDependencySteps : List StepId :=
  [.deriveTruncatedScaleIndependence, .derivePionInclusiveRGControl, .statePionSetup,
   .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation, .statePionCalculation,
   .deriveSubleadingCompleteness, .stateScaleCancellation]

def higherOrderResidualDependencySteps : List StepId :=
  [.deriveHigherOrderResidual, .derivePionInclusiveRGControl, .statePionSetup,
   .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation, .statePionCalculation,
   .deriveSubleadingCompleteness, .stateScaleCancellation]

def expectedCouplingsDependencySteps : List StepId :=
  [.deriveExpectedCouplings, .deriveSubleadingCompleteness, .statePionSetup,
   .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation, .statePionCalculation,
   .stateFitSetup, .stateFitCalculation]

def c0D2CombinationDependencySteps : List StepId :=
  [.deriveC0D2Combination, .deriveSubleadingCompleteness, .statePionSetup,
   .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation, .statePionCalculation,
   .stateFitSetup, .stateFitCalculation]

def c0D2IndividualMeaningDependencySteps : List StepId :=
  [.interpretC0D2IndividualValues, .deriveC0D2Combination, .deriveSubleadingCompleteness,
   .statePionSetup, .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation,
   .statePionCalculation, .stateFitSetup, .stateFitCalculation,
   .stateC0D2CombinationInterpretation]

def phaseAgreementDependencySteps : List StepId :=
  [.derivePhaseAgreement, .deriveSubleadingCompleteness, .statePionSetup,
   .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation, .statePionCalculation,
   .stateFitSetup, .stateFitCalculation]

def validitySuggestionDependencySteps : List StepId :=
  [.inferValiditySuggestion, .deriveExpectedCouplings, .deriveSubleadingCompleteness,
   .statePionSetup, .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation,
   .statePionCalculation, .stateFitSetup, .stateFitCalculation, .stateValidityExpectation]

def largeRatioDependencySteps : List StepId :=
  [.deriveLargeRatio, .deriveSubleadingCompleteness, .statePionSetup, .deriveMixedExpansion,
   .stateScalingSetup, .stateScalingCalculation, .statePionCalculation, .stateFitSetup,
   .stateFitCalculation]

def uncontrolledNeglectedTermsDependencySteps : List StepId :=
  [.excludeControlledNeglectedTerms, .deriveLargeRatio, .deriveSubleadingCompleteness,
   .statePionSetup, .deriveMixedExpansion, .stateScalingSetup, .stateScalingCalculation,
   .statePionCalculation, .stateFitSetup, .stateFitCalculation, .stateTruncationAssessment]

def coupledSMatrixFormulaDependencySteps : List StepId :=
  [.retainCoupledSMatrixFormula, .stateCoupledSetup, .stateCoupledCalculation]

def leadingSOnlyDependencySteps : List StepId :=
  [.deriveLeadingSOnly, .stateCoupledSetup, .stateCoupledCalculation]

def zeroMixingAndDWaveDependencySteps : List StepId :=
  [.deriveZeroMixingAndDWave, .stateCoupledSetup, .stateCoupledCalculation,
   .retainCoupledSMatrixFormula, .deriveLeadingSOnly]

def subleadingSPhaseDependencySteps : List StepId :=
  [.deriveSubleadingSPhase, .stateCoupledSetup, .stateCoupledCalculation]

def mixedObservableOrdersDependencySteps : List StepId :=
  [.recordMixedObservableOrders, .stateCoupledSetup, .stateCoupledCalculation]

def deferredCoupledFormulaDependencySteps : List StepId :=
  [.recordDeferredCoupledFormula, .stateCoupledSetup, .stateCoupledCalculation]

def fittedSPhaseDependencySteps : List StepId :=
  [.recordCoupledSFit, .stateCoupledSetup, .stateCoupledCalculation]

def parameterFreePredictionsDependencySteps : List StepId :=
  [.deriveParameterFreePredictions, .stateCoupledSetup, .stateCoupledCalculation,
   .recordCoupledSFit]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .pdsSetup, expectedSteps := [.statePDSSetup] },
   { claim := .loopCalculation, expectedSteps := [.stateLoopCalculation] },
   { claim := .resummationCalculation, expectedSteps := [.stateResummationCalculation] },
   { claim := .unitarityCalculation, expectedSteps := [.stateUnitarityCalculation] },
   { claim := .loopIntegral, expectedSteps := loopIntegralDependencySteps },
   { claim := .loopFormula, expectedSteps := loopFormulaDependencySteps },
   { claim := .amplitude, expectedSteps := amplitudeDependencySteps },
   { claim := .amplitudeFormula, expectedSteps := amplitudeFormulaDependencySteps },
   { claim := .unitarity, expectedSteps := unitarityDependencySteps },
   { claim := .rangeMatching, expectedSteps := [.stateEffectiveRangeMatching] },
   { claim := .scaleRequirement, expectedSteps := [.imposePhysicalScaleIndependence] },
   { claim := .rgCalculation, expectedSteps := [.stateRGCalculation] },
   { claim := .betaFunctions, expectedSteps := betaFunctionsDependencySteps },
   { claim := .c0C2RGControl, expectedSteps := c0C2RGControlDependencySteps },
   { claim := .fullScaleIndependence, expectedSteps := fullScaleIndependenceDependencySteps },
   { claim := .naturalMSRegime, expectedSteps := [.stateNaturalMSRegime] },
   { claim := .largeLengthMSRegime, expectedSteps := [.stateLargeLengthMSRegime] },
   { claim := .naturalMSCalculation, expectedSteps := [.stateNaturalMSCalculation] },
   { claim := .largeLengthMSCalculation, expectedSteps := [.stateLargeLengthMSCalculation] },
   { claim := .naturalMSValidity, expectedSteps := naturalMSValidityDependencySteps },
   { claim := .largeLengthMSWindow, expectedSteps := largeLengthMSWindowDependencySteps },
   { claim := .largeLengthMSRestriction, expectedSteps := largeLengthMSRestrictionDependencySteps },
   { claim := .scalingSetup, expectedSteps := [.stateScalingSetup] },
   { claim := .scalingCalculation, expectedSteps := [.stateScalingCalculation] },
   { claim := .mixedExpansion, expectedSteps := mixedExpansionDependencySteps },
   { claim := .amplitudeExpansion, expectedSteps := amplitudeExpansionDependencySteps },
   { claim := .sharedPowerCounting, expectedSteps := sharedPowerCountingDependencySteps },
   { claim := .pionSetup, expectedSteps := pionSetupDependencySteps },
   { claim := .pionCalculation, expectedSteps := [.statePionCalculation] },
   { claim := .potentialPion, expectedSteps := potentialPionDependencySteps },
   { claim := .radiationPionAbsence, expectedSteps := radiationPionAbsenceDependencySteps },
   { claim := .logarithmicScaleDependence, expectedSteps := logarithmicScaleDependenceDependencySteps },
   { claim := .d2Required, expectedSteps := d2RequiredDependencySteps },
   { claim := .d2Unsuppressed, expectedSteps := d2UnsuppressedDependencySteps },
   { claim := .pionInclusiveRGControl, expectedSteps := pionInclusiveRGControlDependencySteps },
   { claim := .subleadingComplete, expectedSteps := subleadingCompleteDependencySteps },
   { claim := .weinbergFailure, expectedSteps := weinbergFailureDependencySteps },
   { claim := .scaleCalculation, expectedSteps := [.stateScaleCancellation] },
   { claim := .fullPionScaleIndependence, expectedSteps := fullPionScaleIndependenceDependencySteps },
   { claim := .truncatedScaleIndependence, expectedSteps := truncatedScaleIndependenceDependencySteps },
   { claim := .higherOrderResidual, expectedSteps := higherOrderResidualDependencySteps },
   { claim := .fitSetup, expectedSteps := [.stateFitSetup] },
   { claim := .fitCalculation, expectedSteps := [.stateFitCalculation] },
   { claim := .expectedCouplings, expectedSteps := expectedCouplingsDependencySteps },
   { claim := .c0D2Combination, expectedSteps := c0D2CombinationDependencySteps },
   { claim := .c0D2Interpretation, expectedSteps := [.stateC0D2CombinationInterpretation] },
   { claim := .c0D2IndividualMeaning, expectedSteps := c0D2IndividualMeaningDependencySteps },
   { claim := .phaseAgreement, expectedSteps := phaseAgreementDependencySteps },
   { claim := .validityExpectation, expectedSteps := [.stateValidityExpectation] },
   { claim := .validitySuggestion, expectedSteps := validitySuggestionDependencySteps },
   { claim := .largeRatio, expectedSteps := largeRatioDependencySteps },
   { claim := .truncationAssessment, expectedSteps := [.stateTruncationAssessment] },
   { claim := .uncontrolledNeglectedTerms, expectedSteps := uncontrolledNeglectedTermsDependencySteps },
   { claim := .coupledSetup, expectedSteps := [.stateCoupledSetup] },
   { claim := .coupledCalculation, expectedSteps := [.stateCoupledCalculation] },
   { claim := .coupledSMatrixFormula, expectedSteps := coupledSMatrixFormulaDependencySteps },
   { claim := .leadingSOnly, expectedSteps := leadingSOnlyDependencySteps },
   { claim := .zeroMixingAndDWave, expectedSteps := zeroMixingAndDWaveDependencySteps },
   { claim := .subleadingSPhase, expectedSteps := subleadingSPhaseDependencySteps },
   { claim := .mixedObservableOrders, expectedSteps := mixedObservableOrdersDependencySteps },
   { claim := .deferredCoupledFormula, expectedSteps := deferredCoupledFormulaDependencySteps },
   { claim := .fittedSPhase, expectedSteps := fittedSPhaseDependencySteps },
   { claim := .parameterFreePredictions, expectedSteps := parameterFreePredictionsDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .pdsSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .loopCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .resummationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .unitarityCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .loopIntegral,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .loopFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .amplitude,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .amplitudeFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .unitarity,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .rangeMatching,
     expectedStatuses := [.importedResult] },
   { claim := .scaleRequirement,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .rgCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .betaFunctions,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .importedResult] },
   { claim := .c0C2RGControl,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .importedResult] },
   { claim := .fullScaleIndependence,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .importedResult] },
   { claim := .naturalMSRegime,
     expectedStatuses := [.controlledApproximation] },
   { claim := .largeLengthMSRegime,
     expectedStatuses := [.controlledApproximation] },
   { claim := .naturalMSCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .largeLengthMSCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .naturalMSValidity,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .largeLengthMSWindow,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .largeLengthMSRestriction,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .scalingSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .scalingCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .mixedExpansion,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .amplitudeExpansion,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .sharedPowerCounting,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .pionSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .deferredCalculation] },
   { claim := .pionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .potentialPion,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .radiationPionAbsence,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .logarithmicScaleDependence,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .d2Required,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .d2Unsuppressed,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .pionInclusiveRGControl,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .subleadingComplete,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .weinbergFailure,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .scaleCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .fullPionScaleIndependence,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .truncatedScaleIndependence,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .higherOrderResidual,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .fitSetup,
     expectedStatuses := [.importedResult] },
   { claim := .fitCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .expectedCouplings,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation, .importedResult] },
   { claim := .c0D2Combination,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation, .importedResult] },
   { claim := .c0D2Interpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .c0D2IndividualMeaning,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .controlledApproximation, .deferredCalculation, .importedResult] },
   { claim := .phaseAgreement,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation, .importedResult] },
   { claim := .validityExpectation,
     expectedStatuses := [.authorExpectation] },
   { claim := .validitySuggestion,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .controlledApproximation, .deferredCalculation, .importedResult, .authorExpectation] },
   { claim := .largeRatio,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation, .importedResult] },
   { claim := .truncationAssessment,
     expectedStatuses := [.controlledApproximation] },
   { claim := .uncontrolledNeglectedTerms,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation, .importedResult] },
   { claim := .coupledSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .coupledCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .coupledSMatrixFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .leadingSOnly,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .zeroMixingAndDWave,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .subleadingSPhase,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .mixedObservableOrders,
     expectedStatuses := [.controlledApproximation, .deferredCalculation] },
   { claim := .deferredCoupledFormula,
     expectedStatuses := [.openObligation, .controlledApproximation, .deferredCalculation] },
   { claim := .fittedSPhase,
     expectedStatuses := [.importedResult, .controlledApproximation, .deferredCalculation] },
   { claim := .parameterFreePredictions,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation, .importedResult] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .pionlessPDS, expectedRoutes := [] },
   { route := .minimalSubtractionScope, expectedRoutes := [] },
   { route := .largeLengthPowerCounting, expectedRoutes := [] },
   { route := .explicitPions, expectedRoutes := [.largeLengthPowerCounting] },
   { route := .scaleCancellation, expectedRoutes := [.explicitPions] },
   { route := .singletFit, expectedRoutes := [.explicitPions] },
   { route := .coupledChannel, expectedRoutes := [] }]

inductive BoundaryId where
  | actualPionBetaNotPionlessBeta
  | zeroD2ValueNotStationaryD2
  | positiveScaleJetNotZeroScaleD2Equation
  | computedOrderNotExactRetainedInvariance
  | fullCompletionNotOmittedOrderControl
  | oneScaleSampleNotActualBetaDerivatives
  | zeroScaleWeightNotActualBetaDerivatives
  | contactPoleNotAdmissibleBoundaryPoint
  | leadingSourceTermNotDerivativeInsertion
  | sourceInsertionNotExactUnitaryTruncation
  | exactTwoContactUnitarityNotScaleIndependence
  | namedPDSOutputsNotEquationsFiveAndSix
  | complexContactNotElasticUnitarity
  | loopIntegralNotResummedAmplitude
  | scaleRequirementNotLeadingPowerCounting
  | zeroBetaEquationNotNontrivialRunning
  | nonconstantRunningNotBetaEquation
  | nonconstantRunningNotSelectedSolution
  | namedRunningSolutionNotEquationEleven
  | goodFitNotControlledTruncation
  | expectedSizesNotControlledCorrections
  | combinationFitNotIndividualCouplingMeaning
  | runningParametersNotRunningPredictions
  | parameterFreePredictionNotUniformCompletion
  | pionlessDomainNotUnrestrictedMinimalSubtraction
  | postCalibrationPredictionNotEmpiricalAgreement
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .actualPionBetaNotPionlessBeta =>
      PaperFidelity.Separates
        (PionInclusiveRGFlow.Countermodels.nonzeroPionJet.RetainedBetaEquationsAt 1)
        (1 * deriv PionInclusiveRGFlow.Countermodels.nonzeroPionJet.c0 1 =
          PionInclusiveRGFlow.Countermodels.nonzeroPionJet.mass / (4 * Real.pi) *
            PionInclusiveRGFlow.Countermodels.nonzeroPionJet.c0 1 ^ 2 * 1)
  | .zeroD2ValueNotStationaryD2 =>
      PaperFidelity.Separates
        (PionInclusiveRGFlow.Countermodels.nonzeroPionJet.PhysicalAt ∧
          PionInclusiveRGFlow.Countermodels.nonzeroPionJet.RetainedBetaEquationsAt 1 ∧
          PionInclusiveRGFlow.Countermodels.nonzeroPionJet.d2 1 = 0)
        (deriv PionInclusiveRGFlow.Countermodels.nonzeroPionJet.d2 1 = 0)
  | .positiveScaleJetNotZeroScaleD2Equation =>
      PaperFidelity.Separates
        (PionInclusiveRGFlow.Countermodels.nonzeroPionJet.PhysicalAt ∧
          PionInclusiveRGFlow.Countermodels.nonzeroPionJet.RetainedBetaEquationsAt 1)
        (0 * deriv PionInclusiveRGFlow.Countermodels.nonzeroPionJet.d2 0 =
          PionInclusiveRGFlow.Countermodels.nonzeroPionJet.beta .d2 0)
  | .computedOrderNotExactRetainedInvariance =>
      PaperFidelity.Separates
        (PionAmplitudeScaleExpansion.Countermodels.higherResidual.CompletesAt ∧
          PionAmplitudeScaleExpansion.Countermodels.higherResidual.OmittedBeyondSubleadingAt ∧
          PionAmplitudeScaleExpansion.Countermodels.higherResidual.FullScaleIndependentAt ∧
          PionAmplitudeScaleExpansion.Countermodels.higherResidual.ThroughSubleadingAt)
        PionAmplitudeScaleExpansion.Countermodels.higherResidual.ExactRetainedScaleIndependentAt
  | .fullCompletionNotOmittedOrderControl =>
      PaperFidelity.Separates
        (PionAmplitudeScaleExpansion.Countermodels.leadingOmission.CompletesAt ∧
          PionAmplitudeScaleExpansion.Countermodels.leadingOmission.FullScaleIndependentAt)
        PionAmplitudeScaleExpansion.Countermodels.leadingOmission.ThroughSubleadingAt
  | .oneScaleSampleNotActualBetaDerivatives =>
      PaperFidelity.Separates
        (PionlessRGFlow.Countermodels.constantSample.PhysicalAt ∧
          PionlessRGFlow.Countermodels.constantSample.NonpoleAt 0 ∧
          (PionlessRGFlow.Countermodels.constantSample.c0 0 =
            PionlessRGFlow.Countermodels.constantSample.c0Solution 0 ∧
            PionlessRGFlow.Countermodels.constantSample.c2 0 =
              PionlessRGFlow.Countermodels.constantSample.c2Solution 0))
        (PionlessRGFlow.Countermodels.constantSample.ExactBetaDerivativesAt 0)
  | .zeroScaleWeightNotActualBetaDerivatives =>
      PaperFidelity.Separates
        (0 * (37 : Real) = PionlessRGFlow.Countermodels.constantSample.beta0 0 ∧
          0 * (41 : Real) = PionlessRGFlow.Countermodels.constantSample.beta2 0)
        (PionlessRGFlow.Countermodels.constantSample.ExactBetaDerivativesAt 0)
  | .contactPoleNotAdmissibleBoundaryPoint =>
      PaperFidelity.Separates
        (PionlessRGFlow.Countermodels.constantSample.PhysicalAt ∧
          PionlessRGFlow.Countermodels.constantSample.NonpoleAt 0)
        (PionlessRGFlow.Countermodels.constantSample.NonpoleAt 1)
  | .leadingSourceTermNotDerivativeInsertion =>
      PaperFidelity.Separates (LeadingSourceTermAt missingInsertionControl)
        missingInsertionControl.EquationThirteenAt
  | .sourceInsertionNotExactUnitaryTruncation =>
      PaperFidelity.Separates singleInsertionControl.EquationThirteenAt
        (PhysicsLogic.Framework.ElasticSWave.ElasticUnitaryAt singleInsertionControl.momentum
          (singleInsertionControl.leadingReducedAmplitude + singleInsertionControl.correctionReducedAmplitude))
  | .exactTwoContactUnitarityNotScaleIndependence =>
      PaperFidelity.Separates
        (TwoTermScaleIndependentWithUnitaryResummationsAt singleInsertionControl otherSubtractionScaleControl)
        (resummedTwoContactAmplitude singleInsertionControl = resummedTwoContactAmplitude otherSubtractionScaleControl)
  | .namedPDSOutputsNotEquationsFiveAndSix =>
      PaperFidelity.Separates
        (NamedPDSOutputsAt wrongNamedPDSOutputs)
        (wrongNamedPDSOutputs.EquationsFiveAndSixAt)
  | .complexContactNotElasticUnitarity =>
      PaperFidelity.Separates
        (elasticPDSControl (Complex.I / 2)).EquationsFiveAndSixAt
        (Complex.normSq
          ((elasticPDSControl (Complex.I / 2)).elasticSMatrixValueAt () () ()) = 1)
  | .loopIntegralNotResummedAmplitude =>
      PaperFidelity.Separates
        (PionlessPDSFormulaReadout.EquationFivePDSLoopAt wrongNamedPDSOutputs)
        (PionlessPDSFormulaReadout.EquationSixPDSAmplitudeAt wrongNamedPDSOutputs)
  | .scaleRequirementNotLeadingPowerCounting =>
      let j := PionAmplitudeJet.Diagnostics.unitaryJet
      PaperFidelity.Separates
        (j.AdmissibleOn 1 1 (Set.Ioi 0) ∧
          (∀ mu > 0, j.RunsAt mu) ∧
          (∀ left > 0, ∀ right > 0,
            j.leadingCoefficient 1 left = j.leadingCoefficient 1 right ∧
            j.firstCoefficient 1 1 left = j.firstCoefficient 1 1 right) ∧
          (∃ other > 0, j.withoutMassInsertion.firstCoefficient 1 1 other ≠
            j.withoutMassInsertion.firstCoefficient 1 1 1) ∧
          j.leadingCoefficient 1 2 ≠ 0 ∧
          j.firstCoefficient 1 1 2 ≠ j.withoutMassInsertion.firstCoefficient 1 1 2)
        (¬Filter.Tendsto
          (fun Q : Real => ‖(j.firstCoefficient 1 1 2 - j.withoutMassInsertion.firstCoefficient 1 1 2) /
            (j.leadingCoefficient 1 2 / (Q : Complex))‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
  | .zeroBetaEquationNotNontrivialRunning =>
      PaperFidelity.Separates
        ((PionlessScaleDomain ∧ ExactBetaEquation))
        (NontriviallyRuns)
  | .nonconstantRunningNotBetaEquation =>
      PaperFidelity.Separates
        ((PionlessScaleDomain ∧ NonconstantRunning))
        (IncompatibleExactBetaEquation)
  | .nonconstantRunningNotSelectedSolution =>
      PaperFidelity.Separates
        ((PionlessScaleDomain ∧ NonconstantRunning))
        (MatchesCandidateRunningSolution)
  | .namedRunningSolutionNotEquationEleven =>
      PaperFidelity.Separates
        (hasNamedPionlessRunningSolution wrongEquationElevenRunningModel)
        (retainsEquationElevenRunningValues wrongEquationElevenRunningModel)
  | .goodFitNotControlledTruncation =>
      PaperFidelity.Separates
        (goodButUncontrolled.GoodAgreement)
        (goodButUncontrolled.ControlledTruncation)
  | .expectedSizesNotControlledCorrections =>
      PaperFidelity.Separates
        (expectedSizesWithLargeCorrection.HasExpectedCouplingSizes)
        (expectedSizesWithLargeCorrection.HasControlledCorrectionHierarchy)
  | .combinationFitNotIndividualCouplingMeaning =>
      let reported := PionAmplitudeJet.Diagnostics.unitaryJet.withSubleadingContacts (-1 / 2) 1
      let alternative := PionAmplitudeJet.Diagnostics.unitaryJet.withSubleadingContacts (-3 / 2) 2
      PaperFidelity.Separates
        (reported.couplings.PhysicalAt ∧ alternative.couplings.PhysicalAt ∧
          reported.couplings.axialCoupling ≠ 0 ∧
          reported.couplings.c0 1 + reported.firstC0 1 ≠ 0 ∧ reported.couplings.d2 1 ≠ 0 ∧
          ∀ p > 0, reported.leadingCoefficient p 1 = alternative.leadingCoefficient p 1 ∧
            reported.firstCoefficient 1 p 1 = alternative.firstCoefficient 1 p 1)
        (reported.couplings.c0 1 + reported.firstC0 1 =
            alternative.couplings.c0 1 + alternative.firstC0 1 ∧
          reported.couplings.d2 1 = alternative.couplings.d2 1)
  | .runningParametersNotRunningPredictions =>
      PaperFidelity.Separates
        (PhysicsLogic.Paradigm.RenormalizationGroup.ScaleMatchingContext.ParametersRun PhysicsLogic.Paradigm.RenormalizationGroup.Countermodels.runningButInvariant)
        (¬PhysicsLogic.Paradigm.RenormalizationGroup.ScaleMatchingContext.NonvacuousScaleIndependentPredictionsAt PhysicsLogic.Paradigm.RenormalizationGroup.Countermodels.runningButInvariant () (fun _ => True))
  | .parameterFreePredictionNotUniformCompletion =>
      PaperFidelity.Separates
        (parameterFreeButMixedOrder.ParameterFreeOnSelectedObservables)
        (parameterFreeButMixedOrder.UniformlySubleadingCompleteOnSelectedObservables)
  | .pionlessDomainNotUnrestrictedMinimalSubtraction =>
      PaperFidelity.Separates
        (PionlessMomentumAt .outsideInverseLengthWindow)
        (ordinaryMSValidInLargeLengthRegime .outsideInverseLengthWindow)
  | .postCalibrationPredictionNotEmpiricalAgreement =>
      PaperFidelity.Separates
        ((kswPostCalibrationPredictionModel.MatchesEmpiricalBoundaryAt kswPostCalibrationEmpiricalReadout ∧ kswPostCalibrationEmpiricalReadout.HasEmpiricalDisagreementAt))
        (kswPostCalibrationEmpiricalReadout.HasEmpiricalAgreementAt)

set_option maxRecDepth 2200000 in
set_option maxHeartbeats 2000000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | actualPionBetaNotPionlessBeta =>
      exact PionInclusiveRGFlow.Countermodels.actual_pion_derivatives_do_not_satisfy_the_pionless_c0_equation
  | zeroD2ValueNotStationaryD2 =>
      exact PionInclusiveRGFlow.Countermodels.zero_d2_does_not_mean_zero_d2_running
  | positiveScaleJetNotZeroScaleD2Equation =>
      have retained := PionInclusiveRGFlow.Countermodels.the_retained_jet_has_actual_nonzero_pion_beta_equations
      exact ⟨retained,
        PionInclusiveRGFlow.Countermodels.nonzeroPionJet.the_zero_scale_endpoint_cannot_satisfy_the_weighted_d2_equation
          retained.1 (by norm_num [PionInclusiveRGFlow.Countermodels.nonzeroPionJet])
          (by norm_num [PionInclusiveRGFlow.Countermodels.nonzeroPionJet])⟩
  | computedOrderNotExactRetainedInvariance =>
      exact PionAmplitudeScaleExpansion.Countermodels.computed_order_cancellation_does_not_give_exact_retained_invariance
  | fullCompletionNotOmittedOrderControl =>
      exact PionAmplitudeScaleExpansion.Countermodels.full_invariance_without_the_omitted_order_condition_is_insufficient
  | oneScaleSampleNotActualBetaDerivatives =>
      have witness := PionlessRGFlow.Countermodels.a_correct_zero_scale_sample_does_not_determine_the_beta_equations
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | zeroScaleWeightNotActualBetaDerivatives =>
      exact PionlessRGFlow.Countermodels.the_zero_scale_weight_does_not_test_a_candidate_derivative
  | contactPoleNotAdmissibleBoundaryPoint =>
      have witness := PionlessRGFlow.Countermodels.the_contact_pole_is_not_a_zero_scale_boundary_point
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | leadingSourceTermNotDerivativeInsertion =>
      exact leading_source_term_does_not_supply_derivative_insertion
  | sourceInsertionNotExactUnitaryTruncation =>
      exact source_single_insertion_is_not_an_exactly_unitary_truncation
  | exactTwoContactUnitarityNotScaleIndependence =>
      exact exact_unitarity_does_not_make_two_contact_resummation_scale_independent
  | namedPDSOutputsNotEquationsFiveAndSix =>
      exact named_pds_outputs_do_not_supply_equations_five_and_six
  | complexContactNotElasticUnitarity =>
      have witness := complex_contact_bubble_formula_does_not_supply_elastic_unitarity
      exact ⟨witness.1, witness.2.2⟩
  | loopIntegralNotResummedAmplitude =>
      exact loop_integral_does_not_by_itself_supply_resummed_amplitude
  | scaleRequirementNotLeadingPowerCounting =>
      have witness := scale_independence_requirement_alone_does_not_fix_relative_power_counting
      exact ⟨witness.1, not_not_intro witness.2⟩
  | zeroBetaEquationNotNontrivialRunning =>
      have witness := exact_zero_beta_equation_does_not_imply_nontrivial_running
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | nonconstantRunningNotBetaEquation =>
      have witness := nonconstant_running_does_not_supply_rg_equation_or_solution
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.1⟩
  | nonconstantRunningNotSelectedSolution =>
      have witness := nonconstant_running_does_not_supply_rg_equation_or_solution
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2⟩
  | namedRunningSolutionNotEquationEleven =>
      exact named_running_solution_does_not_supply_equation_eleven_values
  | goodFitNotControlledTruncation =>
      exact good_fit_does_not_imply_controlled_truncation
  | expectedSizesNotControlledCorrections =>
      exact expected_coupling_sizes_do_not_establish_controlled_corrections
  | combinationFitNotIndividualCouplingMeaning =>
      exact reported_c0_and_d2_values_with_combination_only_amplitude_do_not_supply_separate_meaning
  | runningParametersNotRunningPredictions =>
      have witness := running_couplings_do_not_imply_running_physical_amplitude
      exact ⟨witness.1, fun impossible => impossible witness.2⟩
  | parameterFreePredictionNotUniformCompletion =>
      exact parameter_free_prediction_does_not_imply_uniform_subleading_completion
  | pionlessDomainNotUnrestrictedMinimalSubtraction =>
      have witness := pionless_scope_does_not_remove_large_length_ms_restriction
      exact ⟨witness.2.2.1, witness.2.2.2⟩
  | postCalibrationPredictionNotEmpiricalAgreement =>
      have witness := ksw_realizes_shared_post_calibration_empirical_boundary
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.1⟩

theorem fidelity_certificate
    {Channel : Type uChannel} {Scale : Type uScale}
    {Momentum : Type uMomentum} {Coupling : Type uCoupling}
    {Term : Type uTerm} {Order : Type uOrder}
    {Regime : Type uRegime} {Fit : Type uFit}
    (context : SemanticContext Channel Scale Momentum Coupling Term Order
      Regime Fit)
    (pionlessPDS : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pionlessPDS)
    (minimalSubtractionScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .minimalSubtractionScope)
    (largeLengthPowerCounting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeLengthPowerCounting)
    (explicitPions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .explicitPions)
    (scaleCancellation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scaleCancellation)
    (singletFit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singletFit)
    (coupledChannel : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coupledChannel)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | pionlessPDS => exact pionlessPDS
  | minimalSubtractionScope => exact minimalSubtractionScope
  | largeLengthPowerCounting => exact largeLengthPowerCounting
  | explicitPions => exact explicitPions
  | scaleCancellation => exact scaleCancellation
  | singletFit => exact singletFit
  | coupledChannel => exact coupledChannel

end Fidelity

namespace SemanticContext

universe uChannel uScale uMomentum uCoupling uTerm uOrder uRegime uFit

theorem certified_pionless_route_retains_actual_elastic_unitarity
    {Channel : Type uChannel} {Scale : Type uScale}
    {Momentum : Type uMomentum} {Coupling : Type uCoupling}
    {Term : Type uTerm} {Order : Type uOrder}
    {Regime : Type uRegime} {Fit : Type uFit}
    (context : SemanticContext Channel Scale Momentum Coupling Term Order Regime Fit)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pionlessPDS) :
    Complex.normSq (context.framework.pionlessPDSFormulaReadout.elasticSMatrixValueAt
      context.lowChannel context.lowScale context.lowMomentum) = 1 := by
  have result : context.interpretAtom .unitaryAmplitude :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .pionlessPDS .unitarity (.atom .unitaryAmplitude) certificate
      (by change ClaimId.unitarity ∈ pionlessPDSRoute.outputs; decide) (by rfl)
  exact context.unitary_atom_retains_actual_scalar_s_matrix result

theorem certified_mixed_expansion_retains_actual_terms_and_perturbative_unitarity
    {Channel : Type uChannel} {Scale : Type uScale}
    {Momentum : Type uMomentum} {Coupling : Type uCoupling}
    {Term : Type uTerm} {Order : Type uOrder}
    {Regime : Type uRegime} {Fit : Type uFit}
    (context : SemanticContext Channel Scale Momentum Coupling Term Order Regime Fit)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeLengthPowerCounting)
    (positive : 0 < context.framework.momentumValue context.expansionMomentum) :
    let readout := context.framework.pionlessContactExpansionReadoutAt
      context.expansionChannel context.expansionScale context.expansionMomentum
    readout.EquationThirteenAt ∧
      PhysicsLogic.Framework.ElasticSWave.ElasticUnitaryAt readout.momentum readout.leadingReducedAmplitude ∧
        PhysicsLogic.Framework.ElasticSWave.LinearizedOpticalTheoremAt readout.momentum
          readout.leadingReducedAmplitude readout.correctionReducedAmplitude ∧
        (forall parameter : Real,
          (readout.leadingReducedAmplitude + (parameter : Complex) * readout.correctionReducedAmplitude) +
            ((readout.scaledLeadingCoupling + parameter * readout.scaledInsertion : Real) : Complex) *
              ((readout.subtractionScale : Complex) + Complex.I * (readout.momentum : Complex)) *
                (readout.leadingReducedAmplitude + (parameter : Complex) * readout.correctionReducedAmplitude) +
            ((readout.scaledLeadingCoupling + parameter * readout.scaledInsertion : Real) : Complex) =
          (parameter : Complex) ^ 2 * (readout.scaledInsertion : Complex) *
            ((readout.subtractionScale : Complex) + Complex.I * (readout.momentum : Complex)) *
              readout.correctionReducedAmplitude) := by
  have expansion : context.interpretAtom .kswAmplitudeExpansion :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .largeLengthPowerCounting .amplitudeExpansion (.atom .kswAmplitudeExpansion) certificate
      (by change ClaimId.amplitudeExpansion ∈ largeLengthPowerCountingRoute.outputs; decide) (by rfl)
  have unitary := context.framework.source_mixed_expansion_has_perturbative_elastic_unitarity
    context.expansionChannel context.expansionScale context.expansionMomentum expansion positive
  exact ⟨expansion, unitary.1, unitary.2,
    ((PionlessContactExpansionReadout.equation_thirteen_iff_first_order_scattering_equation _).mp
      expansion).2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compose the actual outputs of the observable/RG and mixed-interaction
routes for the same channel. The first fixes C0 and C2; the second fixes the
two actual source amplitudes. No independent amplitude, matching equation or
contact-order assignment is supplied to this deduction. The inherited route
inputs remain part of its review scope. Positive mu is not restricted to p.

The quantitative window and range-size bound are explicit additional physical
inputs. Two-sided leading-contact bounds, the derivative correction and the
finite loop error have different meanings: none bounds the omitted physical
amplitude, and raw loop failure is asserted only under its stated ratio test.
Source: author TeX labels 8, 9, 11 and 14. -/
theorem certified_routes_control_the_same_pionless_amplitudes
    {Channel : Type uChannel} {Scale : Type uScale}
    {Momentum : Type uMomentum} {Coupling : Type uCoupling}
    {Term : Type uTerm} {Order : Type uOrder}
    {Regime : Type uRegime} {Fit : Type uFit}
    (context : SemanticContext Channel Scale Momentum Coupling Term Order Regime Fit)
    (running : routedArgument.RouteSemanticallyCertified context.interpretAtom .pionlessPDS)
    (interactions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeLengthPowerCounting)
    (sameChannel : context.lowChannel = context.expansionChannel)
    (cutoff bound rho : Real)
    (positive : 0 < context.framework.momentumValue context.expansionMomentum)
    (positiveScale : 0 < context.framework.subtractionScaleValueAt context.expansionScale)
    (cutoffPositive : 0 < cutoff) (ratioBelowOne : rho < 1)
    (window : |(context.framework.scatteringLength context.expansionChannel)⁻¹| <=
      rho * context.framework.subtractionScaleValueAt context.expansionScale)
    (naturalRange : |cutoff * (context.framework.effectiveRange context.expansionChannel / 2)| <= bound) :
    let r := context.framework.pionlessContactExpansionReadoutAt
      context.expansionChannel context.expansionScale context.expansionMomentum
    r.EquationThirteenAt ∧
      (1 / (1 + rho) <= |r.subtractionScale * r.scaledLeadingCoupling| ∧
        |r.subtractionScale * r.scaledLeadingCoupling| <= 1 / (1 - rho)) ∧
      r.leadingReducedAmplitude =
        (-(((context.framework.scatteringLength context.expansionChannel)⁻¹ : Real) : Complex) -
          Complex.I * (r.momentum : Complex))⁻¹ ∧
      r.correctionReducedAmplitude =
        -((context.framework.effectiveRange context.expansionChannel / 2 * r.momentum ^ 2 : Real) : Complex) *
          r.leadingReducedAmplitude ^ 2 ∧
      ‖r.correctionReducedAmplitude‖ <= (bound * r.momentum / cutoff) * ‖r.leadingReducedAmplitude‖ ∧
      (bound * r.momentum < cutoff -> ‖r.correctionReducedAmplitude‖ < ‖r.leadingReducedAmplitude‖) ∧
      (forall n : Nat,
        let loopSum := (Finset.range (n + 1)).sum (fun j =>
          -(r.scaledLeadingCoupling : Complex) * (-(r.scaledLeadingCoupling : Complex) *
            ((r.subtractionScale : Complex) + Complex.I * (r.momentum : Complex))) ^ j)
        ‖loopSum - r.leadingReducedAmplitude‖ =
          (|r.scaledLeadingCoupling| * ‖(r.subtractionScale : Complex) + Complex.I * (r.momentum : Complex)‖) ^
            (n + 1) * ‖r.leadingReducedAmplitude‖ ∧
        (1 <= |r.scaledLeadingCoupling| * ‖(r.subtractionScale : Complex) + Complex.I * (r.momentum : Complex)‖ ->
          ‖r.leadingReducedAmplitude‖ <= ‖loopSum - r.leadingReducedAmplitude‖)) := by
  have runningResult : context.interpretAtom .c0C2PionlessRGControl :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .pionlessPDS .c0C2RGControl (.atom .c0C2PionlessRGControl) running
      (by change ClaimId.c0C2RGControl ∈ pionlessPDSRoute.outputs; decide) (by rfl)
  have values : (context.framework.pionlessRGFlow context.expansionChannel).EquationElevenAt := by
    have source : context.framework.equationElevenPionlessRunningValuesAt context.lowChannel :=
      runningResult.2
    rw [sameChannel] at source
    exact source.2
  have formula : context.interpretAtom .kswAmplitudeExpansion :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .largeLengthPowerCounting .amplitudeExpansion (.atom .kswAmplitudeExpansion) interactions
      (by change ClaimId.amplitudeExpansion ∈ largeLengthPowerCountingRoute.outputs; decide) (by rfl)
  let r := context.framework.pionlessContactExpansionReadoutAt
    context.expansionChannel context.expansionScale context.expansionMomentum
  let flow := context.framework.pionlessRGFlow context.expansionChannel
  have core := flow.matched_running_values_control_resummation_and_first_correction
    values r.subtractionScale r.momentum cutoff bound rho
    r.leadingReducedAmplitude r.correctionReducedAmplitude
    positive positiveScale cutoffPositive ratioBelowOne window naturalRange
    ((PionlessContactExpansionReadout.equation_thirteen_iff_local_interaction_equations _).mp formula).2.2
  exact ⟨formula, core.2⟩

end SemanticContext

end PhysicsLogic.Papers.KaplanSavageWise1998
