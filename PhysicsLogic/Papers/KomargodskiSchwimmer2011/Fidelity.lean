import PhysicsLogic.Papers.KomargodskiSchwimmer2011.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for KomargodskiSchwimmer2011

Broken-conformal dilaton amplitudes, optical and dispersive positivity, the moduli and general-flow a-theorem routes, the independent free-scalar check, running anomaly monotonicity, and genuinely open Cardy questions remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KomargodskiSchwimmer2011

open PhysicsLogic.Logic

universe u v

namespace Fidelity

open ATheoremCountermodels
open CardyIntermediateScaleData

def lowEnergyTheoremDependencySteps : List StepId :=
  [.deriveLowEnergyTheorem, .introduceBrokenConformalSetup, .eliminateInvariantTerms,
   .identifyEulerContribution, .eliminateWeylContribution, .eliminateSchemeTerm,
   .decomposeForwardCoefficient, .normalizeForwardAmplitude]

def opticalTheoremDependencySteps : List StepId :=
  [.applyOpticalTheorem, .stateModuliUnitarity, .stateModuliCrossSectionInputs]

def crossSectionPositivityDependencySteps : List StepId :=
  [.establishNontrivialCrossSection, .stateModuliUnitarity, .stateModuliNontriviality,
   .stateModuliCrossSectionInputs]

def moduliDispersionSumRuleDependencySteps : List StepId :=
  [.deriveModuliSumRule, .deriveLowEnergyTheorem, .introduceBrokenConformalSetup,
   .eliminateInvariantTerms, .identifyEulerContribution, .eliminateWeylContribution,
   .eliminateSchemeTerm, .decomposeForwardCoefficient, .normalizeForwardAmplitude,
   .stateModuliDispersiveAssumptions, .applyOpticalTheorem, .stateModuliUnitarity,
   .stateModuliCrossSectionInputs, .stateModuliDispersiveInputs]

def moduliPositivityDependencySteps : List StepId :=
  [.applyModuliPositivity, .establishNontrivialCrossSection, .stateModuliUnitarity,
   .stateModuliNontriviality, .stateModuliCrossSectionInputs,
   .stateModuliIntegralCalculation]

def runningTailEndpointsDependencySteps : List StepId :=
  [.establishTailIntegralEndpoints, .deriveModuliSumRule, .deriveLowEnergyTheorem,
   .introduceBrokenConformalSetup, .eliminateInvariantTerms, .identifyEulerContribution,
   .eliminateWeylContribution, .eliminateSchemeTerm, .decomposeForwardCoefficient,
   .normalizeForwardAmplitude, .stateModuliDispersiveAssumptions, .applyOpticalTheorem,
   .stateModuliUnitarity, .stateModuliCrossSectionInputs, .stateModuliDispersiveInputs,
   .defineRunningFunctionByTailIntegral, .stateModuliTailCalculations]

def runningTailNestingDependencySteps : List StepId :=
  [.establishTailIntegralNesting, .establishNontrivialCrossSection,
   .stateModuliUnitarity, .stateModuliNontriviality, .stateModuliCrossSectionInputs,
   .defineRunningFunctionByTailIntegral, .stateModuliTailCalculations]

def moduliATheoremDependencySteps : List StepId :=
  [.proveModuliATheorem, .matchModuliAnomaly, .identifyPositiveDecayConstant,
   .deriveModuliSumRule, .deriveLowEnergyTheorem, .introduceBrokenConformalSetup,
   .eliminateInvariantTerms, .identifyEulerContribution, .eliminateWeylContribution,
   .eliminateSchemeTerm, .decomposeForwardCoefficient, .normalizeForwardAmplitude,
   .stateModuliDispersiveAssumptions, .applyOpticalTheorem, .stateModuliUnitarity,
   .stateModuliCrossSectionInputs, .stateModuliDispersiveInputs, .applyModuliPositivity,
   .establishNontrivialCrossSection, .stateModuliNontriviality,
   .stateModuliIntegralCalculation]

def moduliMonotoneFunctionDependencySteps : List StepId :=
  [.constructModuliMonotoneFunction, .matchModuliAnomaly,
   .identifyPositiveDecayConstant, .deriveModuliSumRule, .deriveLowEnergyTheorem,
   .introduceBrokenConformalSetup, .eliminateInvariantTerms, .identifyEulerContribution,
   .eliminateWeylContribution, .eliminateSchemeTerm, .decomposeForwardCoefficient,
   .normalizeForwardAmplitude, .stateModuliDispersiveAssumptions, .applyOpticalTheorem,
   .stateModuliUnitarity, .stateModuliCrossSectionInputs, .stateModuliDispersiveInputs,
   .defineRunningFunctionByTailIntegral, .establishTailIntegralEndpoints,
   .stateModuliTailCalculations, .establishTailIntegralNesting,
   .establishNontrivialCrossSection, .stateModuliNontriviality]

def massValueRecoveryDependencySteps : List StepId :=
  [.recoverOriginalMassValues, .promoteMasses, .fixUnitCompensatorVEV]

def generalLowEnergyTheoremDependencySteps : List StepId :=
  [.deriveGeneralLowEnergyTheorem, .identifyGeneralRelevantDeformation, .promoteMasses,
   .fixUnitCompensatorVEV, .removeOperatorialAnomaly, .takeWeakSpectatorLimit,
   .recoverOriginalFlow, .identifyEndpointDescriptions, .tuneGeneralVacuumEnergy,
   .matchGeneralFlowAnomaly, .stateGeneralMatchingPrinciple]

def generalOpticalTheoremDependencySteps : List StepId :=
  [.deriveGeneralOpticalTheorem, .stateGeneralUnitarity, .stateGeneralCrossSectionInputs]

def generalCrossSectionPositivityDependencySteps : List StepId :=
  [.deriveGeneralCrossSectionPositivity, .stateGeneralUnitarity,
   .stateGeneralNontriviality, .stateGeneralCrossSectionInputs]

def generalDispersionSumRuleDependencySteps : List StepId :=
  [.deriveGeneralSumRule, .deriveGeneralLowEnergyTheorem,
   .identifyGeneralRelevantDeformation, .promoteMasses, .fixUnitCompensatorVEV,
   .removeOperatorialAnomaly, .takeWeakSpectatorLimit, .recoverOriginalFlow,
   .identifyEndpointDescriptions, .tuneGeneralVacuumEnergy, .matchGeneralFlowAnomaly,
   .stateGeneralMatchingPrinciple, .stateGeneralDispersiveAssumptions,
   .deriveGeneralOpticalTheorem, .stateGeneralUnitarity,
   .stateGeneralCrossSectionInputs, .stateGeneralDispersiveInputs]

def generalPositivityDependencySteps : List StepId :=
  [.deriveGeneralPositiveIntegral, .deriveGeneralCrossSectionPositivity,
   .stateGeneralUnitarity, .stateGeneralNontriviality, .stateGeneralCrossSectionInputs,
   .stateGeneralIntegralCalculation]

def generalRunningTailEndpointsDependencySteps : List StepId :=
  [.establishGeneralTailIntegralEndpoints, .deriveGeneralSumRule,
   .deriveGeneralLowEnergyTheorem, .identifyGeneralRelevantDeformation, .promoteMasses,
   .fixUnitCompensatorVEV, .removeOperatorialAnomaly, .takeWeakSpectatorLimit,
   .recoverOriginalFlow, .identifyEndpointDescriptions, .tuneGeneralVacuumEnergy,
   .matchGeneralFlowAnomaly, .stateGeneralMatchingPrinciple,
   .stateGeneralDispersiveAssumptions, .deriveGeneralOpticalTheorem,
   .stateGeneralUnitarity, .stateGeneralCrossSectionInputs,
   .stateGeneralDispersiveInputs, .defineGeneralRunningFunctionByTailIntegral,
   .stateGeneralTailCalculations]

def generalRunningTailNestingDependencySteps : List StepId :=
  [.establishGeneralTailIntegralNesting, .deriveGeneralCrossSectionPositivity,
   .stateGeneralUnitarity, .stateGeneralNontriviality, .stateGeneralCrossSectionInputs,
   .defineGeneralRunningFunctionByTailIntegral, .stateGeneralTailCalculations]

def generalStrictATheoremDependencySteps : List StepId :=
  [.proveGeneralStrictATheorem, .identifyGeneralPositiveDecayConstant,
   .deriveGeneralSumRule, .deriveGeneralLowEnergyTheorem,
   .identifyGeneralRelevantDeformation, .promoteMasses, .fixUnitCompensatorVEV,
   .removeOperatorialAnomaly, .takeWeakSpectatorLimit, .recoverOriginalFlow,
   .identifyEndpointDescriptions, .tuneGeneralVacuumEnergy, .matchGeneralFlowAnomaly,
   .stateGeneralMatchingPrinciple, .stateGeneralDispersiveAssumptions,
   .deriveGeneralOpticalTheorem, .stateGeneralUnitarity,
   .stateGeneralCrossSectionInputs, .stateGeneralDispersiveInputs,
   .deriveGeneralPositiveIntegral, .deriveGeneralCrossSectionPositivity,
   .stateGeneralNontriviality, .stateGeneralIntegralCalculation]

def generalMonotoneFunctionDependencySteps : List StepId :=
  [.constructGeneralMonotoneFunction, .identifyGeneralPositiveDecayConstant,
   .deriveGeneralSumRule, .deriveGeneralLowEnergyTheorem,
   .identifyGeneralRelevantDeformation, .promoteMasses, .fixUnitCompensatorVEV,
   .removeOperatorialAnomaly, .takeWeakSpectatorLimit, .recoverOriginalFlow,
   .identifyEndpointDescriptions, .tuneGeneralVacuumEnergy, .matchGeneralFlowAnomaly,
   .stateGeneralMatchingPrinciple, .stateGeneralDispersiveAssumptions,
   .deriveGeneralOpticalTheorem, .stateGeneralUnitarity,
   .stateGeneralCrossSectionInputs, .stateGeneralDispersiveInputs,
   .defineGeneralRunningFunctionByTailIntegral, .establishGeneralTailIntegralEndpoints,
   .stateGeneralTailCalculations, .establishGeneralTailIntegralNesting,
   .deriveGeneralCrossSectionPositivity, .stateGeneralNontriviality]

def generalATheoremDependencySteps : List StepId :=
  [.proveGeneralATheorem, .proveGeneralStrictATheorem,
   .identifyGeneralPositiveDecayConstant, .deriveGeneralSumRule,
   .deriveGeneralLowEnergyTheorem, .identifyGeneralRelevantDeformation, .promoteMasses,
   .fixUnitCompensatorVEV, .removeOperatorialAnomaly, .takeWeakSpectatorLimit,
   .recoverOriginalFlow, .identifyEndpointDescriptions, .tuneGeneralVacuumEnergy,
   .matchGeneralFlowAnomaly, .stateGeneralMatchingPrinciple,
   .stateGeneralDispersiveAssumptions, .deriveGeneralOpticalTheorem,
   .stateGeneralUnitarity, .stateGeneralCrossSectionInputs,
   .stateGeneralDispersiveInputs, .deriveGeneralPositiveIntegral,
   .deriveGeneralCrossSectionPositivity, .stateGeneralNontriviality,
   .stateGeneralIntegralCalculation, .constructGeneralMonotoneFunction,
   .defineGeneralRunningFunctionByTailIntegral, .establishGeneralTailIntegralEndpoints,
   .stateGeneralTailCalculations, .establishGeneralTailIntegralNesting]

def freeScalarCalculationDependencySteps : List StepId :=
  [.readOffFreeScalarAnomaly, .calculateFreeScalar, .identifyFreeScalarEndpoints]

def freeScalarATheoremDependencySteps : List StepId :=
  [.checkFreeScalarATheorem, .setUpFreeScalar, .calculateFreeScalar,
   .readOffFreeScalarAnomaly, .identifyFreeScalarEndpoints]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .brokenConformalSetup, expectedSteps := [.introduceBrokenConformalSetup] },
   { claim := .invariantTermsTrivial, expectedSteps := [.eliminateInvariantTerms] },
   { claim := .eulerContribution, expectedSteps := [.identifyEulerContribution] },
   { claim := .weylContributionAbsent, expectedSteps := [.eliminateWeylContribution] },
   { claim := .schemeTermAbsent, expectedSteps := [.eliminateSchemeTerm] },
   { claim := .coefficientDecomposition, expectedSteps := [.decomposeForwardCoefficient] },
   { claim := .amplitudeNormalization, expectedSteps := [.normalizeForwardAmplitude] },
   { claim := .lowEnergyTheorem, expectedSteps := lowEnergyTheoremDependencySteps },
   { claim := .moduliAnomalyMatching, expectedSteps := [.matchModuliAnomaly] },
   { claim := .positiveDecayConstant, expectedSteps := [.identifyPositiveDecayConstant] },
   { claim := .moduliUnitarity, expectedSteps := [.stateModuliUnitarity] },
   { claim := .moduliNontriviality, expectedSteps := [.stateModuliNontriviality] },
   { claim := .moduliDispersiveAssumptions, expectedSteps := [.stateModuliDispersiveAssumptions] },
   { claim := .moduliCrossSectionInputs, expectedSteps := [.stateModuliCrossSectionInputs] },
   { claim := .moduliDispersiveInputs, expectedSteps := [.stateModuliDispersiveInputs] },
   { claim := .moduliIntegralCalculation, expectedSteps := [.stateModuliIntegralCalculation] },
   { claim := .moduliTailCalculations, expectedSteps := [.stateModuliTailCalculations] },
   { claim := .opticalTheorem, expectedSteps := opticalTheoremDependencySteps },
   { claim := .crossSectionPositivity, expectedSteps := crossSectionPositivityDependencySteps },
   { claim := .moduliDispersionSumRule, expectedSteps := moduliDispersionSumRuleDependencySteps },
   { claim := .moduliPositivity, expectedSteps := moduliPositivityDependencySteps },
   { claim := .runningTailFormula, expectedSteps := [.defineRunningFunctionByTailIntegral] },
   { claim := .runningTailEndpoints, expectedSteps := runningTailEndpointsDependencySteps },
   { claim := .runningTailNesting, expectedSteps := runningTailNestingDependencySteps },
   { claim := .moduliATheorem, expectedSteps := moduliATheoremDependencySteps },
   { claim := .moduliMonotoneFunction, expectedSteps := moduliMonotoneFunctionDependencySteps },
   { claim := .generalRelevantDeformation, expectedSteps := [.identifyGeneralRelevantDeformation] },
   { claim := .compensatorReplacement, expectedSteps := [.promoteMasses] },
   { claim := .unitCompensatorVEV, expectedSteps := [.fixUnitCompensatorVEV] },
   { claim := .massValueRecovery, expectedSteps := massValueRecoveryDependencySteps },
   { claim := .operatorialAnomalyRemoval, expectedSteps := [.removeOperatorialAnomaly] },
   { claim := .weakSpectatorLimit, expectedSteps := [.takeWeakSpectatorLimit] },
   { claim := .originalFlowRecovery, expectedSteps := [.recoverOriginalFlow] },
   { claim := .endpointDescriptions, expectedSteps := [.identifyEndpointDescriptions] },
   { claim := .generalVacuumEnergyTuning, expectedSteps := [.tuneGeneralVacuumEnergy] },
   { claim := .generalAnomalyMatching, expectedSteps := [.matchGeneralFlowAnomaly] },
   { claim := .generalMatchingPrinciple, expectedSteps := [.stateGeneralMatchingPrinciple] },
   { claim := .generalLowEnergyTheorem, expectedSteps := generalLowEnergyTheoremDependencySteps },
   { claim := .generalDispersiveAssumptions, expectedSteps := [.stateGeneralDispersiveAssumptions] },
   { claim := .generalPositiveDecayConstant, expectedSteps := [.identifyGeneralPositiveDecayConstant] },
   { claim := .generalUnitarity, expectedSteps := [.stateGeneralUnitarity] },
   { claim := .generalNontriviality, expectedSteps := [.stateGeneralNontriviality] },
   { claim := .generalCrossSectionInputs, expectedSteps := [.stateGeneralCrossSectionInputs] },
   { claim := .generalDispersiveInputs, expectedSteps := [.stateGeneralDispersiveInputs] },
   { claim := .generalIntegralCalculation, expectedSteps := [.stateGeneralIntegralCalculation] },
   { claim := .generalTailCalculations, expectedSteps := [.stateGeneralTailCalculations] },
   { claim := .generalOpticalTheorem, expectedSteps := generalOpticalTheoremDependencySteps },
   { claim := .generalCrossSectionPositivity, expectedSteps := generalCrossSectionPositivityDependencySteps },
   { claim := .generalDispersionSumRule, expectedSteps := generalDispersionSumRuleDependencySteps },
   { claim := .generalPositivity, expectedSteps := generalPositivityDependencySteps },
   { claim := .generalRunningTailFormula, expectedSteps := [.defineGeneralRunningFunctionByTailIntegral] },
   { claim := .generalRunningTailEndpoints, expectedSteps := generalRunningTailEndpointsDependencySteps },
   { claim := .generalRunningTailNesting, expectedSteps := generalRunningTailNestingDependencySteps },
   { claim := .generalStrictATheorem, expectedSteps := generalStrictATheoremDependencySteps },
   { claim := .generalMonotoneFunction, expectedSteps := generalMonotoneFunctionDependencySteps },
   { claim := .generalATheorem, expectedSteps := generalATheoremDependencySteps },
   { claim := .freeScalarSetup, expectedSteps := [.setUpFreeScalar] },
   { claim := .freeScalarLoopCoefficients, expectedSteps := [.calculateFreeScalar] },
   { claim := .freeScalarEndpoints, expectedSteps := [.identifyFreeScalarEndpoints] },
   { claim := .freeScalarCalculation, expectedSteps := freeScalarCalculationDependencySteps },
   { claim := .freeScalarThreshold, expectedSteps := [.identifyFreeScalarThreshold] },
   { claim := .freeScalarATheorem, expectedSteps := freeScalarATheoremDependencySteps },
   { claim := .gradientFlowOpen, expectedSteps := [.leaveGradientFlowOpen] },
   { claim := .cardyRelationOpen, expectedSteps := [.leaveCardyRelationOpen] },
   { claim := .correlatorProofOpen, expectedSteps := [.leaveCorrelatorProofOpen] },
   { claim := .oddDimensionalOpen, expectedSteps := [.leaveOddDimensionsOpen] }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .brokenConformalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .invariantTermsTrivial,
     expectedStatuses := [.deferredCalculation] },
   { claim := .eulerContribution,
     expectedStatuses := [.deferredCalculation] },
   { claim := .weylContributionAbsent,
     expectedStatuses := [.paperDerivation] },
   { claim := .schemeTermAbsent,
     expectedStatuses := [.paperDerivation] },
   { claim := .coefficientDecomposition,
     expectedStatuses := [.definition] },
   { claim := .amplitudeNormalization,
     expectedStatuses := [.definition] },
   { claim := .lowEnergyTheorem,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .moduliAnomalyMatching,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .positiveDecayConstant,
     expectedStatuses := [.definition] },
   { claim := .moduliUnitarity,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .moduliNontriviality,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .moduliDispersiveAssumptions,
     expectedStatuses := [.importedResult] },
   { claim := .moduliCrossSectionInputs,
     expectedStatuses := [.importedResult] },
   { claim := .moduliDispersiveInputs,
     expectedStatuses := [.importedResult] },
   { claim := .moduliIntegralCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .moduliTailCalculations,
     expectedStatuses := [.deferredCalculation] },
   { claim := .opticalTheorem,
     expectedStatuses := [.importedResult, .physicalPrinciple] },
   { claim := .crossSectionPositivity,
     expectedStatuses := [.importedResult, .physicalPrinciple] },
   { claim := .moduliDispersionSumRule,
     expectedStatuses := [.importedResult, .paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .moduliPositivity,
     expectedStatuses := [.importedResult, .physicalPrinciple] },
   { claim := .runningTailFormula,
     expectedStatuses := [.definition] },
   { claim := .runningTailEndpoints,
     expectedStatuses := [.deferredCalculation, .importedResult, .paperDerivation, .physicalPrinciple, .definition] },
   { claim := .runningTailNesting,
     expectedStatuses := [.deferredCalculation, .importedResult, .physicalPrinciple, .definition] },
   { claim := .moduliATheorem,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .importedResult, .deferredCalculation] },
   { claim := .moduliMonotoneFunction,
     expectedStatuses := [.importedResult, .physicalPrinciple, .definition, .paperDerivation, .deferredCalculation] },
   { claim := .generalRelevantDeformation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .compensatorReplacement,
     expectedStatuses := [.paperDerivation] },
   { claim := .unitCompensatorVEV,
     expectedStatuses := [.definition] },
   { claim := .massValueRecovery,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .operatorialAnomalyRemoval,
     expectedStatuses := [.paperDerivation] },
   { claim := .weakSpectatorLimit,
     expectedStatuses := [.controlledApproximation] },
   { claim := .originalFlowRecovery,
     expectedStatuses := [.controlledApproximation] },
   { claim := .endpointDescriptions,
     expectedStatuses := [.controlledApproximation] },
   { claim := .generalVacuumEnergyTuning,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .generalAnomalyMatching,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .generalMatchingPrinciple,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .generalLowEnergyTheorem,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .controlledApproximation] },
   { claim := .generalDispersiveAssumptions,
     expectedStatuses := [.importedResult] },
   { claim := .generalPositiveDecayConstant,
     expectedStatuses := [.definition] },
   { claim := .generalUnitarity,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .generalNontriviality,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .generalCrossSectionInputs,
     expectedStatuses := [.importedResult] },
   { claim := .generalDispersiveInputs,
     expectedStatuses := [.importedResult] },
   { claim := .generalIntegralCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .generalTailCalculations,
     expectedStatuses := [.deferredCalculation] },
   { claim := .generalOpticalTheorem,
     expectedStatuses := [.importedResult, .physicalPrinciple] },
   { claim := .generalCrossSectionPositivity,
     expectedStatuses := [.importedResult, .physicalPrinciple] },
   { claim := .generalDispersionSumRule,
     expectedStatuses := [.importedResult, .paperDerivation, .physicalPrinciple, .definition, .controlledApproximation] },
   { claim := .generalPositivity,
     expectedStatuses := [.importedResult, .physicalPrinciple] },
   { claim := .generalRunningTailFormula,
     expectedStatuses := [.definition] },
   { claim := .generalRunningTailEndpoints,
     expectedStatuses := [.deferredCalculation, .importedResult, .paperDerivation, .physicalPrinciple, .definition, .controlledApproximation] },
   { claim := .generalRunningTailNesting,
     expectedStatuses := [.deferredCalculation, .importedResult, .physicalPrinciple, .definition] },
   { claim := .generalStrictATheorem,
     expectedStatuses := [.paperDerivation, .definition, .importedResult, .physicalPrinciple, .controlledApproximation] },
   { claim := .generalMonotoneFunction,
     expectedStatuses := [.paperDerivation, .definition, .importedResult, .physicalPrinciple, .controlledApproximation, .deferredCalculation] },
   { claim := .generalATheorem,
     expectedStatuses := [.paperDerivation, .definition, .importedResult, .physicalPrinciple, .controlledApproximation, .deferredCalculation] },
   { claim := .freeScalarSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .freeScalarLoopCoefficients,
     expectedStatuses := [.deferredCalculation] },
   { claim := .freeScalarEndpoints,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .freeScalarCalculation,
     expectedStatuses := [.paperDerivation, .deferredCalculation, .physicalPrinciple] },
   { claim := .freeScalarThreshold,
     expectedStatuses := [.paperDerivation] },
   { claim := .freeScalarATheorem,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .deferredCalculation, .physicalPrinciple] },
   { claim := .gradientFlowOpen,
     expectedStatuses := [.openObligation] },
   { claim := .cardyRelationOpen,
     expectedStatuses := [.openObligation] },
   { claim := .correlatorProofOpen,
     expectedStatuses := [.openObligation] },
   { claim := .oddDimensionalOpen,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .dilatonLowEnergyTheorem, expectedRoutes := [] },
   { route := .moduliSpaceProof, expectedRoutes := [.dilatonLowEnergyTheorem] },
   { route := .generalFlowProof, expectedRoutes := [] },
   { route := .freeScalarCheck, expectedRoutes := [] },
   { route := .openQuestions, expectedRoutes := [] }]

inductive BoundaryId where
  | positiveCrossSectionNotAnomalySumRule
  | positiveCrossSectionNotOpticalIdentity
  | endpointOrderingNotRunningMonotonicity
  | endpointAgreementNotCardyIdentification
  | weylMetricRescalingNotCompensatedMetricInvariance
  | eulerMatchingNotOnShellInvariantElimination
  | changingWeylAnomalyNotFlatAmplitudeContribution
  | eulerMatchingNotSchemeContactElimination
  | eulerMatchingNotForwardAmplitudeNormalization
  | unitCompensatorVevNotWeakSpectatorHierarchy
  | weakSpectatorNotVacuumEnergyTuning
  | unitCompensatorVevNotOperatorialAnomalyRemoval
  | weakSpectatorHierarchyNotMomentumWindow
  | nonnegativeCrossSectionNotStrictPositiveChannel
  | equalWeightedIntegrandsNotStrictPositiveChannel
  | crossingSymmetryNotPhysicalSheetAnalyticity
  | analyticityNotHighEnergyContourClosure
  | contourClosureNotDispersionIntegralConvergence
  | pointwiseOpticalIdentityNotIntegratedAnomalySumRule
  | runningTailEndpointsNotSpectralNesting
  | nestedSpectralTailsNotPrintedRunningFunction
  | monotoneRunningAnomalyNotIntermediateCardyIdentification
  | monotoneRunningAnomalyNotGradientFlowProof
  | unitVacuumMassRecoveryNotCompensatorCoupling
  | compensatedMassNotQuadraticFluctuationSource
  | fluctuationSourceNotFirstLoopIntegral
  | firstLoopIntegralNotSourceLaplacianNormalization
  | exactLoopCoefficientsNotPairProductionThreshold
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .positiveCrossSectionNotAnomalySumRule =>
      PaperFidelity.Separates
        (positiveCrossSectionWithoutAnomalySumRule.HasPositiveCrossSectionIntegral)
        (positiveCrossSectionWithoutAnomalySumRule.HasAnomalyDispersionSumRule)
  | .positiveCrossSectionNotOpticalIdentity =>
      PaperFidelity.Separates
        (positiveCrossSectionWithoutAnomalySumRule.HasPositiveCrossSectionIntegral)
        (positiveCrossSectionWithoutAnomalySumRule.HasOpticalTheoremIdentification)
  | .endpointOrderingNotRunningMonotonicity =>
      PaperFidelity.Separates
        (orderedEndpointsWithNonmonotoneIntermediateScale.HasStrictEndpointDecrease)
        (orderedEndpointsWithNonmonotoneIntermediateScale.HasMonotoneRunningFunction)
  | .endpointAgreementNotCardyIdentification =>
      PaperFidelity.Separates
        (globalSphereTraceQuantity .ultraviolet = localRunningA .ultraviolet ∧ globalSphereTraceQuantity .infrared = localRunningA .infrared)
        (localRunningA .intermediate = globalSphereTraceQuantity .intermediate)
  | .weylMetricRescalingNotCompensatedMetricInvariance =>
      PaperFidelity.Separates
        (HasNontrivialWeylMetricRescaling
          metricRescalingWithIncorrectCompensator)
        (HasWeylInvariantCompensatedMetric
          metricRescalingWithIncorrectCompensator)
  | .eulerMatchingNotOnShellInvariantElimination =>
      PaperFidelity.Separates
        (HasMatchedEulerAnomalyContribution
          eulerMatchingWithNontrivialInvariantTerm)
        (HasOnShellTrivialInvariantContribution
          eulerMatchingWithNontrivialInvariantTerm)
  | .changingWeylAnomalyNotFlatAmplitudeContribution =>
      PaperFidelity.Separates
        (HasChangingWeylAnomaly
          WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering)
        (WeylCompensatorAnomalyReadout.physicalEulerAnomalyDilatonScattering.weylContributionValue ≠
          0)
  | .eulerMatchingNotSchemeContactElimination =>
      PaperFidelity.Separates
        (HasMatchedEulerAnomalyContribution
          eulerMatchingWithNonzeroSchemeContact)
        (HasZeroSchemeContactContribution
          eulerMatchingWithNonzeroSchemeContact)
  | .eulerMatchingNotForwardAmplitudeNormalization =>
      PaperFidelity.Separates
        (HasMatchedEulerAnomalyContribution
          eulerMatchingWithIncorrectForwardNormalization)
        (HasPrintedForwardAmplitudeNormalization
          eulerMatchingWithIncorrectForwardNormalization)
  | .unitCompensatorVevNotWeakSpectatorHierarchy =>
      PaperFidelity.Separates
        (HasUnitCompensatorVacuumExpectation
          unitCompensatorWithoutWeakSpectator)
        (HasWeakSpectatorScaleHierarchy unitCompensatorWithoutWeakSpectator)
  | .weakSpectatorNotVacuumEnergyTuning =>
      PaperFidelity.Separates
        (HasWeakSpectatorScaleHierarchy weakSpectatorWithUntunedVacuum)
        (HasTunedPhysicalVacuumEnergy weakSpectatorWithUntunedVacuum)
  | .unitCompensatorVevNotOperatorialAnomalyRemoval =>
      PaperFidelity.Separates
        (HasUnitCompensatorVacuumExpectation
          unitCompensatorWithOperatorialAnomaly)
        (HasRemovedOperatorialWeylAnomaly
          unitCompensatorWithOperatorialAnomaly)
  | .weakSpectatorHierarchyNotMomentumWindow =>
      PaperFidelity.Separates
        (HasWeakSpectatorScaleHierarchy weakSpectatorOutsideMomentumWindow)
        (HasControlledMomentumWindow weakSpectatorOutsideMomentumWindow)
  | .nonnegativeCrossSectionNotStrictPositiveChannel =>
      PaperFidelity.Separates
        (HasNonnegativeSelectedCrossSection nonnegativeZeroScatteringChannel)
        (HasStrictPositiveSelectedCrossSection nonnegativeZeroScatteringChannel)
  | .equalWeightedIntegrandsNotStrictPositiveChannel =>
      PaperFidelity.Separates
        (HasEqualWeightedDispersionIntegrands nonnegativeZeroScatteringChannel)
        (HasStrictPositiveSelectedCrossSection nonnegativeZeroScatteringChannel)
  | .crossingSymmetryNotPhysicalSheetAnalyticity =>
      PaperFidelity.Separates
        (HasCrossingSymmetricSelectedAmplitude
          crossingSymmetryWithoutAnalyticity)
        (HasAnalyticPhysicalSheet crossingSymmetryWithoutAnalyticity)
  | .analyticityNotHighEnergyContourClosure =>
      PaperFidelity.Separates
        (HasAnalyticPhysicalSheet analyticAmplitudeWithoutContourClosure)
        (HasClosedHighEnergyContour analyticAmplitudeWithoutContourClosure)
  | .contourClosureNotDispersionIntegralConvergence =>
      PaperFidelity.Separates
        (HasClosedHighEnergyContour closedContourWithDivergentIntegral)
        (HasConvergentDispersionIntegral closedContourWithDivergentIntegral)
  | .pointwiseOpticalIdentityNotIntegratedAnomalySumRule =>
      PaperFidelity.Separates
        (HasSelectedOpticalTheoremIdentity
          opticalChannelWithWrongIntegratedSumRule)
        (HasExactAnomalyDispersionPrefactor
          opticalChannelWithWrongIntegratedSumRule)
  | .runningTailEndpointsNotSpectralNesting =>
      PaperFidelity.Separates
        (HasCorrectRunningTailEndpoints correctRunningEndpointsWithUnnestedTail)
        (HasNestedRunningSpectralTails correctRunningEndpointsWithUnnestedTail)
  | .nestedSpectralTailsNotPrintedRunningFunction =>
      PaperFidelity.Separates
        (HasNestedRunningSpectralTails nestedTailsWithWrongIntermediateAnomaly)
        (HasPrintedIntermediateRunningAnomaly
          nestedTailsWithWrongIntermediateAnomaly)
  | .monotoneRunningAnomalyNotIntermediateCardyIdentification =>
      PaperFidelity.Separates
        DilatonRunningTailReadout.physicalNestedDilatonRunningTails.RetainsPrintedNestedRunningTailsAndOpenInterpretations
        (HasIntermediateCardyIdentification
          DilatonRunningTailReadout.physicalNestedDilatonRunningTails)
  | .monotoneRunningAnomalyNotGradientFlowProof =>
      PaperFidelity.Separates
        DilatonRunningTailReadout.physicalNestedDilatonRunningTails.RetainsPrintedNestedRunningTailsAndOpenInterpretations
        (HasEstablishedGradientFlow
          DilatonRunningTailReadout.physicalNestedDilatonRunningTails)
  | .unitVacuumMassRecoveryNotCompensatorCoupling =>
      PaperFidelity.Separates
        (HasRecoveredScalarMassAtUnitCompensator
          unitVacuumMassRecoveryWithoutCompensatorCoupling)
        unitVacuumMassRecoveryWithoutCompensatorCoupling.HasCompensatedMassCoupling
  | .compensatedMassNotQuadraticFluctuationSource =>
      PaperFidelity.Separates
        compensatedScalarWithWrongFluctuationSource.HasCompensatedMassCoupling
        compensatedScalarWithWrongFluctuationSource.HasPaperFluctuationSource
  | .fluctuationSourceNotFirstLoopIntegral =>
      PaperFidelity.Separates
        compensatedScalarWithWrongFirstLoopCoefficient.HasPaperFluctuationSource
        (HasPrintedFirstLoopIntegralCoefficient
          compensatedScalarWithWrongFirstLoopCoefficient)
  | .firstLoopIntegralNotSourceLaplacianNormalization =>
      PaperFidelity.Separates
        (HasPrintedFirstLoopIntegralCoefficient
          compensatedScalarWithWrongLaplacianCoefficient)
        (HasPrintedSourceLaplacianCoefficient
          compensatedScalarWithWrongLaplacianCoefficient)
  | .exactLoopCoefficientsNotPairProductionThreshold =>
      PaperFidelity.Separates
        exactScalarLoopWithWrongPairThreshold.HasPaperOneLoopCoefficients
        exactScalarLoopWithWrongPairThreshold.HasPairProductionThreshold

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
  | positiveCrossSectionNotAnomalySumRule =>
      exact positive_cross_section_does_not_supply_the_anomaly_dispersion_sum_rule
  | positiveCrossSectionNotOpticalIdentity =>
      exact positive_cross_section_does_not_supply_the_optical_theorem_identity
  | endpointOrderingNotRunningMonotonicity =>
      exact endpoint_anomaly_ordering_does_not_construct_a_monotone_running_function
  | endpointAgreementNotCardyIdentification =>
      exact by have w := endpoint_agreement_does_not_supply_intermediate_cardy_identification; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | weylMetricRescalingNotCompensatedMetricInvariance =>
      exact
        nontrivial_weyl_rescaling_does_not_supply_compensated_metric_invariance
  | eulerMatchingNotOnShellInvariantElimination =>
      exact
        euler_anomaly_matching_does_not_eliminate_invariant_terms_on_shell
  | changingWeylAnomalyNotFlatAmplitudeContribution =>
      exact
        a_changing_weyl_anomaly_does_not_contribute_to_flat_dilaton_scattering
  | eulerMatchingNotSchemeContactElimination =>
      exact euler_anomaly_matching_does_not_remove_scheme_contact_terms
  | eulerMatchingNotForwardAmplitudeNormalization =>
      exact
        euler_anomaly_matching_does_not_fix_forward_amplitude_normalization
  | unitCompensatorVevNotWeakSpectatorHierarchy =>
      exact
        a_unit_compensator_vev_does_not_supply_a_weak_spectator_hierarchy
  | weakSpectatorNotVacuumEnergyTuning =>
      exact a_weak_spectator_does_not_tune_the_physical_vacuum_energy
  | unitCompensatorVevNotOperatorialAnomalyRemoval =>
      exact
        a_unit_compensator_vev_does_not_remove_operatorial_weyl_anomalies
  | weakSpectatorHierarchyNotMomentumWindow =>
      exact
        a_weak_spectator_hierarchy_does_not_supply_the_momentum_window
  | nonnegativeCrossSectionNotStrictPositiveChannel =>
      exact
        nonnegative_cross_section_does_not_supply_a_nontrivial_scattering_channel
  | equalWeightedIntegrandsNotStrictPositiveChannel =>
      exact matching_weighted_integrands_do_not_supply_a_positive_channel
  | crossingSymmetryNotPhysicalSheetAnalyticity =>
      exact crossing_symmetry_does_not_supply_physical_sheet_analyticity
  | analyticityNotHighEnergyContourClosure =>
      exact
        physical_sheet_analyticity_does_not_close_the_high_energy_contour
  | contourClosureNotDispersionIntegralConvergence =>
      exact
        contour_closure_does_not_supply_dispersion_integral_convergence
  | pointwiseOpticalIdentityNotIntegratedAnomalySumRule =>
      exact
        a_pointwise_optical_identity_does_not_fix_the_integrated_anomaly_sum_rule
  | runningTailEndpointsNotSpectralNesting =>
      exact correct_running_tail_endpoints_do_not_supply_spectral_nesting
  | nestedSpectralTailsNotPrintedRunningFunction =>
      exact
        nested_spectral_tails_do_not_determine_an_unrelated_running_function
  | monotoneRunningAnomalyNotIntermediateCardyIdentification =>
      exact
        a_monotone_running_anomaly_does_not_identify_cardys_intermediate_quantity
  | monotoneRunningAnomalyNotGradientFlowProof =>
      exact a_monotone_running_anomaly_does_not_prove_gradient_flow
  | unitVacuumMassRecoveryNotCompensatorCoupling =>
      exact
        unit_vacuum_mass_recovery_does_not_supply_the_full_compensator_coupling
  | compensatedMassNotQuadraticFluctuationSource =>
      exact
        compensated_mass_coupling_does_not_supply_the_quadratic_fluctuation_source
  | fluctuationSourceNotFirstLoopIntegral =>
      exact
        compensated_scalar_source_does_not_calculate_the_first_loop_integral
  | firstLoopIntegralNotSourceLaplacianNormalization =>
      exact
        the_first_loop_integral_does_not_fix_the_source_laplacian_normalization
  | exactLoopCoefficientsNotPairProductionThreshold =>
      exact exact_appendix_b_loop_coefficients_do_not_supply_the_pair_threshold

theorem fidelity_certificate
    {Scale : Type u} {Mass : Type v}
    (context : SemanticContext Scale Mass)
    (dilatonLowEnergyTheorem : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dilatonLowEnergyTheorem)
    (moduliSpaceProof : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .moduliSpaceProof)
    (generalFlowProof : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalFlowProof)
    (freeScalarCheck : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .freeScalarCheck)
    (openQuestions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .openQuestions)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | dilatonLowEnergyTheorem => exact dilatonLowEnergyTheorem
  | moduliSpaceProof => exact moduliSpaceProof
  | generalFlowProof => exact generalFlowProof
  | freeScalarCheck => exact freeScalarCheck
  | openQuestions => exact openQuestions

end Fidelity

end PhysicsLogic.Papers.KomargodskiSchwimmer2011
