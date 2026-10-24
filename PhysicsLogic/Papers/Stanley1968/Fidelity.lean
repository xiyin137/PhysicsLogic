import PhysicsLogic.Papers.Stanley1968.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Stanley1968

All original source claims preserve infinite spin dimensionality, normalized partition and stationary-point free-energy calculations, ten-term support, exact one-dimensional comparison, imported spherical-model input, finite-dimensional expectations, and unresolved critical order of limits.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Stanley1968

open PhysicsLogic.Logic

namespace Fidelity

open SphericalLimitFramework.Countermodels
open CriticalResponseControls
open FluctuationRemainderFamily.Countermodels

def sharedSetupDependencySteps : List StepId :=
  [.realizeSharedSetup, .stateFamilyVariation, .stateNoncriticalTemperature]

def constraintResultDependencySteps : List StepId :=
  [.deriveConstraintResult, .stateModelDefinitions, .stateNormalizedPartition,
   .supplyConstraintCalculation]

def stationaryResultDependencySteps : List StepId :=
  [.deriveStationaryResult, .deriveConstraintResult, .stateModelDefinitions,
   .stateNormalizedPartition, .supplyConstraintCalculation, .supplyStationaryCalculation]

def normalizationResultDependencySteps : List StepId :=
  [.deriveNormalizationResult, .stateNormalizedPartition, .supplyNormalizationCalculation]

def remainderResultDependencySteps : List StepId :=
  [.deriveVanishingRemainder, .deriveStationaryResult, .deriveConstraintResult,
   .stateModelDefinitions, .stateNormalizedPartition, .supplyConstraintCalculation,
   .supplyStationaryCalculation, .supplyRemainderCalculation]

def asymptoticOrganizationDependencySteps : List StepId :=
  [.realizeAsymptoticOrganization, .stateFamilyVariation, .stateNoncriticalTemperature,
   .deriveVanishingRemainder, .deriveStationaryResult, .deriveConstraintResult,
   .stateModelDefinitions, .stateNormalizedPartition, .supplyConstraintCalculation,
   .supplyStationaryCalculation, .supplyRemainderCalculation]

def establishedLimitDependencySteps : List StepId :=
  [.establishSphericalLimit, .realizeSharedSetup, .stateFamilyVariation,
   .stateNoncriticalTemperature, .realizeAsymptoticOrganization, .deriveVanishingRemainder,
   .deriveStationaryResult, .deriveConstraintResult, .stateModelDefinitions,
   .stateNormalizedPartition, .supplyConstraintCalculation, .supplyStationaryCalculation,
   .supplyRemainderCalculation, .deriveNormalizationResult, .supplyNormalizationCalculation,
   .supplyLimitIdentification]

def completeDerivationDependencySteps : List StepId :=
  [.retainCompleteDerivation, .deriveConstraintResult, .stateModelDefinitions,
   .stateNormalizedPartition, .supplyConstraintCalculation, .deriveStationaryResult,
   .supplyStationaryCalculation, .deriveNormalizationResult, .supplyNormalizationCalculation,
   .deriveVanishingRemainder, .supplyRemainderCalculation, .establishSphericalLimit,
   .realizeSharedSetup, .stateFamilyVariation, .stateNoncriticalTemperature,
   .realizeAsymptoticOrganization, .supplyLimitIdentification]

def highTemperatureAgreementDependencySteps : List StepId :=
  [.deriveTenTermAgreement, .stateModelDefinitions, .supplyHighTemperatureCalculation]

def chainLimitDependencySteps : List StepId :=
  [.deriveExactLinearChainLimit, .stateLinearChainSetup, .supplyBesselAsymptotic,
   .supplyLinearChainCalculation]

def inverseSiteEnergyDependencySteps : List StepId :=
  [.calculateInverseSiteEnergy, .importMSphericalTheorem, .supplyInverseSiteEnergyCalculation]

def continuationExpectationDependencySteps : List StepId :=
  [.retainContinuationExpectation, .importMSphericalTheorem, .calculateInverseSiteEnergy,
   .supplyInverseSiteEnergyCalculation, .supplyContinuationAssessment]

def utilityAnchorDependencySteps : List StepId :=
  [.stateUtilityAnchor, .stateUtilityAssessment]

def approximationTestDependencySteps : List StepId :=
  [.stateApproximationTest, .stateUtilityAssessment]

def heisenbergExpectationDependencySteps : List StepId :=
  [.retainHeisenbergExpectation, .stateUtilityAssessment]

def finiteControlScopeDependencySteps : List StepId :=
  [.retainFiniteControlScope, .stateUtilityAssessment]

def criticalOrderScopeDependencySteps : List StepId :=
  [.retainCriticalOrderScope, .stateCriticalScopeAssessment]

def criticalAgreementScopeDependencySteps : List StepId :=
  [.retainCriticalAgreementScope, .stateCriticalScopeAssessment]

def discontinuityScopeDependencySteps : List StepId :=
  [.retainDiscontinuityScope, .stateCriticalScopeAssessment]

def criticalResultDependencySteps : List StepId :=
  [.deriveCriticalScopeResult, .establishSphericalLimit, .realizeSharedSetup,
   .stateFamilyVariation, .stateNoncriticalTemperature, .realizeAsymptoticOrganization,
   .deriveVanishingRemainder, .deriveStationaryResult, .deriveConstraintResult,
   .stateModelDefinitions, .stateNormalizedPartition, .supplyConstraintCalculation,
   .supplyStationaryCalculation, .supplyRemainderCalculation, .deriveNormalizationResult,
   .supplyNormalizationCalculation, .supplyLimitIdentification, .stateCriticalScopeAssessment,
   .retainCriticalOrderScope, .retainCriticalAgreementScope, .retainDiscontinuityScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .definitions, expectedSteps := [.stateModelDefinitions] },
   { claim := .familyVariation, expectedSteps := [.stateFamilyVariation] },
   { claim := .temperatureSetup, expectedSteps := [.stateNoncriticalTemperature] },
   { claim := .sharedSetup, expectedSteps := sharedSetupDependencySteps },
   { claim := .partitionSetup, expectedSteps := [.stateNormalizedPartition] },
   { claim := .constraintCalculation, expectedSteps := [.supplyConstraintCalculation] },
   { claim := .constraintResult, expectedSteps := constraintResultDependencySteps },
   { claim := .stationaryCalculation, expectedSteps := [.supplyStationaryCalculation] },
   { claim := .stationaryResult, expectedSteps := stationaryResultDependencySteps },
   { claim := .normalizationCalculation, expectedSteps := [.supplyNormalizationCalculation] },
   { claim := .normalizationResult, expectedSteps := normalizationResultDependencySteps },
   { claim := .remainderCalculation, expectedSteps := [.supplyRemainderCalculation] },
   { claim := .remainderResult, expectedSteps := remainderResultDependencySteps },
   { claim := .asymptoticOrganization, expectedSteps := asymptoticOrganizationDependencySteps },
   { claim := .limitIdentification, expectedSteps := [.supplyLimitIdentification] },
   { claim := .establishedLimit, expectedSteps := establishedLimitDependencySteps },
   { claim := .completeDerivation, expectedSteps := completeDerivationDependencySteps },
   { claim := .highTemperatureCalculation, expectedSteps := [.supplyHighTemperatureCalculation] },
   { claim := .highTemperatureAgreement, expectedSteps := highTemperatureAgreementDependencySteps },
   { claim := .chainSetup, expectedSteps := [.stateLinearChainSetup] },
   { claim := .besselAsymptotic, expectedSteps := [.supplyBesselAsymptotic] },
   { claim := .chainCalculation, expectedSteps := [.supplyLinearChainCalculation] },
   { claim := .chainLimit, expectedSteps := chainLimitDependencySteps },
   { claim := .mSphericalTheorem, expectedSteps := [.importMSphericalTheorem] },
   { claim := .inverseSiteEnergyCalculation, expectedSteps := [.supplyInverseSiteEnergyCalculation] },
   { claim := .inverseSiteEnergy, expectedSteps := inverseSiteEnergyDependencySteps },
   { claim := .continuationAssessment, expectedSteps := [.supplyContinuationAssessment] },
   { claim := .continuationExpectation, expectedSteps := continuationExpectationDependencySteps },
   { claim := .utilityAssessment, expectedSteps := [.stateUtilityAssessment] },
   { claim := .utilityAnchor, expectedSteps := utilityAnchorDependencySteps },
   { claim := .approximationTest, expectedSteps := approximationTestDependencySteps },
   { claim := .heisenbergExpectation, expectedSteps := heisenbergExpectationDependencySteps },
   { claim := .finiteControlScope, expectedSteps := finiteControlScopeDependencySteps },
   { claim := .criticalScopeAssessment, expectedSteps := [.stateCriticalScopeAssessment] },
   { claim := .criticalOrderScope, expectedSteps := criticalOrderScopeDependencySteps },
   { claim := .criticalAgreementScope, expectedSteps := criticalAgreementScopeDependencySteps },
   { claim := .discontinuityScope, expectedSteps := discontinuityScopeDependencySteps },
   { claim := .criticalResult, expectedSteps := criticalResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .definitions,
     expectedStatuses := [.definition] },
   { claim := .familyVariation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .temperatureSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .sharedSetup,
     expectedStatuses := [.logicalRule, .physicalPrinciple] },
   { claim := .partitionSetup,
     expectedStatuses := [.definition] },
   { claim := .constraintCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .constraintResult,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .stationaryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .stationaryResult,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .normalizationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .normalizationResult,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .remainderCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .remainderResult,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .asymptoticOrganization,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .definition] },
   { claim := .limitIdentification,
     expectedStatuses := [.paperDerivation] },
   { claim := .establishedLimit,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .definition] },
   { claim := .completeDerivation,
     expectedStatuses := [.logicalRule, .paperDerivation, .definition, .physicalPrinciple] },
   { claim := .highTemperatureCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .highTemperatureAgreement,
     expectedStatuses := [.paperDerivation, .definition] },
   { claim := .chainSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .besselAsymptotic,
     expectedStatuses := [.importedResult] },
   { claim := .chainCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .chainLimit,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .mSphericalTheorem,
     expectedStatuses := [.importedResult] },
   { claim := .inverseSiteEnergyCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .inverseSiteEnergy,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .continuationAssessment,
     expectedStatuses := [.authorExpectation] },
   { claim := .continuationExpectation,
     expectedStatuses := [.authorExpectation, .importedResult, .paperDerivation] },
   { claim := .utilityAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .utilityAnchor,
     expectedStatuses := [.interpretiveInference] },
   { claim := .approximationTest,
     expectedStatuses := [.interpretiveInference] },
   { claim := .heisenbergExpectation,
     expectedStatuses := [.authorExpectation, .interpretiveInference] },
   { claim := .finiteControlScope,
     expectedStatuses := [.openObligation, .interpretiveInference] },
   { claim := .criticalScopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .criticalOrderScope,
     expectedStatuses := [.openObligation] },
   { claim := .criticalAgreementScope,
     expectedStatuses := [.openObligation] },
   { claim := .discontinuityScope,
     expectedStatuses := [.openObligation] },
   { claim := .criticalResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .definition, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .modelFamilySetup, expectedRoutes := [] },
   { route := .normalizedPartitionFreeEnergy, expectedRoutes := [.modelFamilySetup] },
   { route := .highTemperatureSupport, expectedRoutes := [.modelFamilySetup] },
   { route := .exactLinearChainCheck, expectedRoutes := [] },
   { route := .mSphericalHeuristic, expectedRoutes := [] },
   { route := .proposedUses, expectedRoutes := [] },
   { route := .criticalIndexScope, expectedRoutes := [.normalizedPartitionFreeEnergy] }]

inductive BoundaryId where
  | exactLinearChainNotTwoDimensionalLimit
  | exactLinearChainNotThreeDimensionalLimit
  | tenTermsNotAllFreeEnergyCoefficients
  | tenTermsNotAllSusceptibilityCoefficients
  | uniformFreeEnergyConvergenceNotCriticalIndexAgreement
  | uniformEntropyConvergenceNotSpecificHeatTransport
  | namedFreeEnergyConvergenceNotPrintedAccounting
  | vanishingRemainderNotZeroFiniteRemainder
  | agreeingIteratedLimitsNotJointLimit
  | diagonalLimitNotJointLimit
  | boundedPositiveSitesNotThermodynamicLimit
  | logarithmAgreementNotPositiveFactor
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .exactLinearChainNotTwoDimensionalLimit =>
      PaperFidelity.Separates
        (ExactLinearChainCheckAt exactLinearChainWithoutHigherDimensionalControl)
        (TwoDimensionalLimitEstablishedAt exactLinearChainWithoutHigherDimensionalControl)
  | .exactLinearChainNotThreeDimensionalLimit =>
      PaperFidelity.Separates
        (ExactLinearChainCheckAt exactLinearChainWithoutHigherDimensionalControl)
        (ThreeDimensionalLimitEstablishedAt exactLinearChainWithoutHigherDimensionalControl)
  | .tenTermsNotAllFreeEnergyCoefficients =>
      PaperFidelity.Separates
        (TenTermHighTemperatureAgreementAt tenTermAgreementWithEleventhOrderDeparture)
        (HighTemperatureSeriesReadout.vectorFreeEnergyCoefficientAt tenTermAgreementWithEleventhOrderDeparture 11 = HighTemperatureSeriesReadout.sphericalFreeEnergyCoefficientAt tenTermAgreementWithEleventhOrderDeparture 11)
  | .tenTermsNotAllSusceptibilityCoefficients =>
      PaperFidelity.Separates
        (TenTermHighTemperatureAgreementAt tenTermAgreementWithEleventhOrderDeparture)
        (HighTemperatureSeriesReadout.vectorSusceptibilityCoefficientAt tenTermAgreementWithEleventhOrderDeparture 11 = HighTemperatureSeriesReadout.sphericalSusceptibilityCoefficientAt tenTermAgreementWithEleventhOrderDeparture 11)
  | .uniformFreeEnergyConvergenceNotCriticalIndexAgreement =>
      PaperFidelity.Separates
        StableCriticalFreeEnergyConvergence
        (constructedCriticalFamily.AppendixAgreementAt (1 / 2) (1 / 4))
  | .uniformEntropyConvergenceNotSpecificHeatTransport =>
      PaperFidelity.Separates
        StableUniformFreeEnergyAndEntropyConvergence
        SpecificHeatTransportAtSelectedTemperature
  | .namedFreeEnergyConvergenceNotPrintedAccounting =>
      PaperFidelity.Separates
        (NamedNoncriticalFreeEnergyConvergenceAt convergedFreeEnergyWithoutEquationTwentyFour)
        (EquationTwentyFourAccountingAt convergedFreeEnergyWithoutEquationTwentyFour)
  | .vanishingRemainderNotZeroFiniteRemainder =>
      PaperFidelity.Separates
        (subextensiveLogFamily.JointLimitAt 0)
        (subextensiveLogFamily.factor 2 3 = 1)
  | .agreeingIteratedLimitsNotJointLimit =>
      PaperFidelity.Separates
        ((ridgeOrderedFamily 2).HasFirstThenSecondLimitAt 0 ∧
          (ridgeOrderedFamily 2).swap.HasFirstThenSecondLimitAt 0)
        ((ridgeFamily 2).JointLimitAt 0)
  | .diagonalLimitNotJointLimit =>
      PaperFidelity.Separates
        (Filter.Tendsto (fun index : Nat => (ridgeFamily 2).normalizedLogAt (index + 1) (index + 1))
          Filter.atTop (nhds 0))
        ((ridgeFamily 2).JointLimitAt 0)
  | .boundedPositiveSitesNotThermodynamicLimit =>
      PaperFidelity.Separates
        (boundedSiteFamily.normalizedLogAt 1 0 = 1)
        (boundedSiteFamily.JointLimitAt 0)
  | .logarithmAgreementNotPositiveFactor =>
      PaperFidelity.Separates
        (∀ dimension sites, negativeFactorFamily.normalizedLogAt dimension sites =
          subextensiveLogFamily.normalizedLogAt dimension sites)
        (negativeFactorFamily.JointLimitAt 0)

set_option maxRecDepth 1100000 in
set_option maxHeartbeats 850000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | exactLinearChainNotTwoDimensionalLimit =>
      have witness := exact_one_dimensional_check_does_not_establish_higher_dimensions
      exact ⟨witness.1, witness.2.1⟩
  | exactLinearChainNotThreeDimensionalLimit =>
      have witness := exact_one_dimensional_check_does_not_establish_higher_dimensions
      exact ⟨witness.1, witness.2.2⟩
  | tenTermsNotAllFreeEnergyCoefficients =>
      have witness := ten_term_high_temperature_agreement_does_not_establish_all_orders
      exact ⟨witness.1, witness.2.1⟩
  | tenTermsNotAllSusceptibilityCoefficients =>
      have witness := ten_term_high_temperature_agreement_does_not_establish_all_orders
      exact ⟨witness.1, witness.2.2⟩
  | uniformFreeEnergyConvergenceNotCriticalIndexAgreement =>
      exact uniform_stable_free_energy_convergence_does_not_establish_critical_index_agreement
  | uniformEntropyConvergenceNotSpecificHeatTransport =>
      exact uniform_free_energy_and_entropy_convergence_do_not_transport_specific_heat
  | namedFreeEnergyConvergenceNotPrintedAccounting =>
      exact named_free_energy_convergence_does_not_supply_equation_twenty_four_accounting
  | vanishingRemainderNotZeroFiniteRemainder =>
      have witness := a_vanishing_joint_remainder_is_not_a_zero_finite_remainder
      exact ⟨witness.1, witness.2.2⟩
  | agreeingIteratedLimitsNotJointLimit =>
      have witness := agreeing_iterated_limits_do_not_supply_the_joint_limit 2 (by norm_num)
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | diagonalLimitNotJointLimit =>
      exact diagonal_vanishing_does_not_supply_the_joint_limit
  | boundedPositiveSitesNotThermodynamicLimit =>
      exact finite_positive_sites_do_not_supply_a_thermodynamic_limit
  | logarithmAgreementNotPositiveFactor =>
      exact a_totalized_logarithm_does_not_supply_a_positive_fluctuation_factor

theorem fidelity_certificate
    {T : StanleyTypes}
    (context : SemanticContext T)
    (modelFamilySetup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelFamilySetup)
    (normalizedPartitionFreeEnergy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .normalizedPartitionFreeEnergy)
    (highTemperatureSupport : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .highTemperatureSupport)
    (exactLinearChainCheck : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactLinearChainCheck)
    (mSphericalHeuristic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mSphericalHeuristic)
    (proposedUses : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .proposedUses)
    (criticalIndexScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .criticalIndexScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | modelFamilySetup => exact modelFamilySetup
  | normalizedPartitionFreeEnergy => exact normalizedPartitionFreeEnergy
  | highTemperatureSupport => exact highTemperatureSupport
  | exactLinearChainCheck => exact exactLinearChainCheck
  | mSphericalHeuristic => exact mSphericalHeuristic
  | proposedUses => exact proposedUses
  | criticalIndexScope => exact criticalIndexScope

end Fidelity

end PhysicsLogic.Papers.Stanley1968
