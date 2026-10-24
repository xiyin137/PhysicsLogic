import PhysicsLogic.Papers.LindeLindeMezhlumian1993.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for LindeLindeMezhlumian1993

Comoving stochastic diffusion, physical-volume branching, local and global stationarity, clock-dependent stationary densities, field-dependent drift, and unresolved Planck-boundary physics remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LindeLindeMezhlumian1993

open PhysicsLogic.Logic

namespace Fidelity

open LLMFormulaReadout.Countermodels
open StochasticInflationFramework.Countermodels

def linearFieldVarianceDependencySteps : List StepId :=
  [.deriveLinearFieldVariance, .stateOrdinaryDiffusionSetup,
   .supplyBrownianStepSpreadCalculation]

def rootTimeFieldSpreadDependencySteps : List StepId :=
  [.deriveRootTimeFieldSpread, .stateOrdinaryDiffusionSetup,
   .supplyBrownianStepSpreadCalculation]

def comovingFormulaDependencySteps : List StepId :=
  [.retainComovingFormula, .stateOrdinaryDiffusionSetup,
   .supplyComovingDiffusionCalculation]

def ordinaryComovingDiffusionDependencySteps : List StepId :=
  [.deriveOrdinaryComovingDiffusion, .stateOrdinaryDiffusionSetup,
   .supplyComovingDiffusionCalculation]

def independentDaughterDomainsDependencySteps : List StepId :=
  [.deriveIndependentDaughters, .stateSelfReproductionSetup,
   .supplyMicrostationarityCalculation]

def localStationarityDependencySteps : List StepId :=
  [.deriveLocalStationarity, .stateSelfReproductionSetup,
   .supplyMicrostationarityCalculation]

def expectedVolumeEquationDependencySteps : List StepId :=
  [.deriveExpectedVolumeEquation, .defineExpectedVolumeMeaning, .stateFirstOrderSplit,
   .identifyDiffusionGenerator, .supplyExpectedVolumeCalculation]

def branchingFormulaDependencySteps : List StepId :=
  [.retainBranchingFormula, .deriveExpectedVolumeEquation, .defineExpectedVolumeMeaning,
   .stateFirstOrderSplit, .identifyDiffusionGenerator, .supplyExpectedVolumeCalculation,
   .identifyDensityDerivative, .identifyAdjointOperators, .supplyKolmogorovCalculation]

def backwardBranchingEquationDependencySteps : List StepId :=
  [.deriveBackwardEquation, .deriveExpectedVolumeEquation, .defineExpectedVolumeMeaning,
   .stateFirstOrderSplit, .identifyDiffusionGenerator, .supplyExpectedVolumeCalculation,
   .identifyDensityDerivative, .identifyAdjointOperators, .supplyKolmogorovCalculation]

def forwardBranchingEquationDependencySteps : List StepId :=
  [.deriveForwardEquation, .deriveExpectedVolumeEquation, .defineExpectedVolumeMeaning,
   .stateFirstOrderSplit, .identifyDiffusionGenerator, .supplyExpectedVolumeCalculation,
   .identifyDensityDerivative, .identifyAdjointOperators, .supplyKolmogorovCalculation]

def clockSelectedDistributionsDependencySteps : List StepId :=
  [.deriveClockSelections, .deriveForwardEquation, .deriveExpectedVolumeEquation,
   .defineExpectedVolumeMeaning, .stateFirstOrderSplit, .identifyDiffusionGenerator,
   .supplyExpectedVolumeCalculation, .identifyDensityDerivative,
   .identifyAdjointOperators, .supplyKolmogorovCalculation,
   .stateBoundaryControlledSetup, .selectSolvedModelClass,
   .supplyStationaryVolumeCalculation]

def physicalVolumeStationarityDependencySteps : List StepId :=
  [.derivePhysicalVolumeStationarity, .deriveForwardEquation,
   .deriveExpectedVolumeEquation, .defineExpectedVolumeMeaning, .stateFirstOrderSplit,
   .identifyDiffusionGenerator, .supplyExpectedVolumeCalculation,
   .identifyDensityDerivative, .identifyAdjointOperators, .supplyKolmogorovCalculation,
   .stateBoundaryControlledSetup, .selectSolvedModelClass,
   .supplyStationaryVolumeCalculation]

def distinctMeasureStatusDependencySteps : List StepId :=
  [.distinguishMeasureStatus, .derivePhysicalVolumeStationarity, .deriveForwardEquation,
   .deriveExpectedVolumeEquation, .defineExpectedVolumeMeaning, .stateFirstOrderSplit,
   .identifyDiffusionGenerator, .supplyExpectedVolumeCalculation,
   .identifyDensityDerivative, .identifyAdjointOperators, .supplyKolmogorovCalculation,
   .stateBoundaryControlledSetup, .selectSolvedModelClass,
   .supplyStationaryVolumeCalculation, .establishComovingNonstationarity]

def clockRobustSensitiveStationarityDependencySteps : List StepId :=
  [.deriveClockRobustSensitiveStationarity, .derivePhysicalVolumeStationarity,
   .deriveForwardEquation, .deriveExpectedVolumeEquation, .defineExpectedVolumeMeaning,
   .stateFirstOrderSplit, .identifyDiffusionGenerator, .supplyExpectedVolumeCalculation,
   .identifyDensityDerivative, .identifyAdjointOperators, .supplyKolmogorovCalculation,
   .stateBoundaryControlledSetup, .selectSolvedModelClass,
   .supplyStationaryVolumeCalculation, .deriveClockSelections,
   .supplyClockDependenceCalculation]

def postInflationaryStationarityDependencySteps : List StepId :=
  [.derivePostInflationaryStationarity, .derivePhysicalVolumeStationarity,
   .deriveForwardEquation, .deriveExpectedVolumeEquation, .defineExpectedVolumeMeaning,
   .stateFirstOrderSplit, .identifyDiffusionGenerator, .supplyExpectedVolumeCalculation,
   .identifyDensityDerivative, .identifyAdjointOperators, .supplyKolmogorovCalculation,
   .stateBoundaryControlledSetup, .selectSolvedModelClass,
   .supplyStationaryVolumeCalculation, .stateHighFieldFeed,
   .supplyInheritanceCalculation]

def noUniversalGlobalStationarityDependencySteps : List StepId :=
  [.deriveNoUniversalGlobalStationarity, .stateRunawaySetup, .supplyRunawayCalculation]

def unresolvedInvariantScopeDependencySteps : List StepId :=
  [.retainUnresolvedInvariantScope, .statePaperScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .ordinaryDiffusionSetup, expectedSteps := [.stateOrdinaryDiffusionSetup] },
   { claim := .brownianStepSpreadCalculation, expectedSteps := [.supplyBrownianStepSpreadCalculation] },
   { claim := .linearFieldVariance, expectedSteps := linearFieldVarianceDependencySteps },
   { claim := .rootTimeFieldSpread, expectedSteps := rootTimeFieldSpreadDependencySteps },
   { claim := .comovingDiffusionCalculation, expectedSteps := [.supplyComovingDiffusionCalculation] },
   { claim := .comovingFormula, expectedSteps := comovingFormulaDependencySteps },
   { claim := .ordinaryComovingDiffusion, expectedSteps := ordinaryComovingDiffusionDependencySteps },
   { claim := .selfReproductionSetup, expectedSteps := [.stateSelfReproductionSetup] },
   { claim := .microstationarityCalculation, expectedSteps := [.supplyMicrostationarityCalculation] },
   { claim := .independentDaughterDomains, expectedSteps := independentDaughterDomainsDependencySteps },
   { claim := .localStationarity, expectedSteps := localStationarityDependencySteps },
   { claim := .expectedVolumeMeaning, expectedSteps := [.defineExpectedVolumeMeaning] },
   { claim := .firstOrderExpansionSplit, expectedSteps := [.stateFirstOrderSplit] },
   { claim := .generatorIdentification, expectedSteps := [.identifyDiffusionGenerator] },
   { claim := .expectedVolumeCalculation, expectedSteps := [.supplyExpectedVolumeCalculation] },
   { claim := .expectedVolumeEquation, expectedSteps := expectedVolumeEquationDependencySteps },
   { claim := .densityDerivative, expectedSteps := [.identifyDensityDerivative] },
   { claim := .adjointOperators, expectedSteps := [.identifyAdjointOperators] },
   { claim := .kolmogorovCalculation, expectedSteps := [.supplyKolmogorovCalculation] },
   { claim := .branchingFormula, expectedSteps := branchingFormulaDependencySteps },
   { claim := .backwardBranchingEquation, expectedSteps := backwardBranchingEquationDependencySteps },
   { claim := .forwardBranchingEquation, expectedSteps := forwardBranchingEquationDependencySteps },
   { claim := .boundaryControlledSetup, expectedSteps := [.stateBoundaryControlledSetup] },
   { claim := .solvedStationaryModelClass, expectedSteps := [.selectSolvedModelClass] },
   { claim := .stationaryVolumeCalculation, expectedSteps := [.supplyStationaryVolumeCalculation] },
   { claim := .clockSelectedDistributions, expectedSteps := clockSelectedDistributionsDependencySteps },
   { claim := .physicalVolumeStationarity, expectedSteps := physicalVolumeStationarityDependencySteps },
   { claim := .comovingNonstationarity, expectedSteps := [.establishComovingNonstationarity] },
   { claim := .distinctMeasureStatus, expectedSteps := distinctMeasureStatusDependencySteps },
   { claim := .clockDependenceCalculation, expectedSteps := [.supplyClockDependenceCalculation] },
   { claim := .clockRobustSensitiveStationarity, expectedSteps := clockRobustSensitiveStationarityDependencySteps },
   { claim := .highFieldDistributionFeedsPostInflation, expectedSteps := [.stateHighFieldFeed] },
   { claim := .inheritanceCalculation, expectedSteps := [.supplyInheritanceCalculation] },
   { claim := .postInflationaryStationarity, expectedSteps := postInflationaryStationarityDependencySteps },
   { claim := .runawaySetup, expectedSteps := [.stateRunawaySetup] },
   { claim := .runawayCalculation, expectedSteps := [.supplyRunawayCalculation] },
   { claim := .noUniversalGlobalStationarity, expectedSteps := noUniversalGlobalStationarityDependencySteps },
   { claim := .paperScopeAssessment, expectedSteps := [.statePaperScope] },
   { claim := .unresolvedInvariantScope, expectedSteps := unresolvedInvariantScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .ordinaryDiffusionSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .brownianStepSpreadCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .linearFieldVariance,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .rootTimeFieldSpread,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .comovingDiffusionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .comovingFormula,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .ordinaryComovingDiffusion,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .selfReproductionSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .microstationarityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .independentDaughterDomains,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .localStationarity,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .expectedVolumeMeaning,
     expectedStatuses := [.definition] },
   { claim := .firstOrderExpansionSplit,
     expectedStatuses := [.controlledApproximation] },
   { claim := .generatorIdentification,
     expectedStatuses := [.importedResult] },
   { claim := .expectedVolumeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .expectedVolumeEquation,
     expectedStatuses := [.paperDerivation, .definition, .controlledApproximation, .importedResult] },
   { claim := .densityDerivative,
     expectedStatuses := [.definition] },
   { claim := .adjointOperators,
     expectedStatuses := [.importedResult] },
   { claim := .kolmogorovCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .branchingFormula,
     expectedStatuses := [.paperDerivation, .definition, .controlledApproximation, .importedResult] },
   { claim := .backwardBranchingEquation,
     expectedStatuses := [.paperDerivation, .definition, .controlledApproximation, .importedResult] },
   { claim := .forwardBranchingEquation,
     expectedStatuses := [.paperDerivation, .definition, .controlledApproximation, .importedResult] },
   { claim := .boundaryControlledSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .solvedStationaryModelClass,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .stationaryVolumeCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .clockSelectedDistributions,
     expectedStatuses := [.paperDerivation, .definition, .controlledApproximation, .importedResult, .physicalPrinciple, .deferredCalculation] },
   { claim := .physicalVolumeStationarity,
     expectedStatuses := [.paperDerivation, .definition, .controlledApproximation, .importedResult, .physicalPrinciple, .deferredCalculation] },
   { claim := .comovingNonstationarity,
     expectedStatuses := [.paperDerivation] },
   { claim := .distinctMeasureStatus,
     expectedStatuses := [.paperDerivation, .definition, .controlledApproximation, .importedResult, .physicalPrinciple, .deferredCalculation] },
   { claim := .clockDependenceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .clockRobustSensitiveStationarity,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .definition, .controlledApproximation, .importedResult, .physicalPrinciple, .deferredCalculation] },
   { claim := .highFieldDistributionFeedsPostInflation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .inheritanceCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .postInflationaryStationarity,
     expectedStatuses := [.paperDerivation, .definition, .controlledApproximation, .importedResult, .physicalPrinciple, .deferredCalculation] },
   { claim := .runawaySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .runawayCalculation,
     expectedStatuses := [.authorExpectation] },
   { claim := .noUniversalGlobalStationarity,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .authorExpectation] },
   { claim := .paperScopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .unresolvedInvariantScope,
     expectedStatuses := [.openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .ordinaryDiffusion, expectedRoutes := [] },
   { route := .microstationarity, expectedRoutes := [] },
   { route := .branchingDiffusion, expectedRoutes := [] },
   { route := .boundaryStationarity, expectedRoutes := [.branchingDiffusion] },
   { route := .measureDistinction, expectedRoutes := [.boundaryStationarity] },
   { route := .clockDependence, expectedRoutes := [.boundaryStationarity] },
   { route := .postInflationaryInheritance, expectedRoutes := [.boundaryStationarity] },
   { route := .runawayAndScope, expectedRoutes := [] }]

inductive BoundaryId where
  | namedDiffusionNotComovingFormula
  | namedDiffusionNotBranchingFormula
  | comovingDiffusionNotVolumeBranching
  | localStationarityNotGlobalVolumeStationarity
  | stationaryClocksNotClockIndependentDensity
  | flatVarianceNotFieldDependentLaw
  | positiveExpansionNotHubbleQuantumKick
  | hubbleQuantumKickNotBrownianVariance
  | brownianVarianceNotDiffusionCoefficient
  | positiveMassNotLightFieldRegime
  | lightMassNotMassiveVarianceLimit
  | eCubedDomainsNotGrowingHalf
  | growingHalfNotQuantumDriftDominance
  | oneGenerationNotTwoStepReproduction
  | growingHalfNotReproductionExponent
  | positiveLeadingEigenvalueNotSpectralGap
  | spectralGapNotRelaxationTime
  | normalizedStationarityNotRawVolumeStationarity
  | rawVolumeGrowthNotNormalizedStationarity
  | spectralGapNotInitialPlanckBoundary
  | initialPlanckBoundaryNotFinalPlanckBoundary
  | normalizedStationarityNotClockIndependentDensity
  | normalizedStationarityNotComovingStationarity
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedDiffusionNotComovingFormula =>
      PaperFidelity.Separates
        (NamedDiffusionAndBranchingOutputsAt wrongNamedOutputs)
        (wrongNamedOutputs.ComovingFormulaBundleAt)
  | .namedDiffusionNotBranchingFormula =>
      PaperFidelity.Separates
        (NamedDiffusionAndBranchingOutputsAt wrongNamedOutputs)
        (wrongNamedOutputs.BranchingFormulaBundleAt)
  | .comovingDiffusionNotVolumeBranching =>
      PaperFidelity.Separates
        (comovingDiffusionWithoutPhysicalVolumeBranching.HasComovingDiffusionEquation)
        (comovingDiffusionWithoutPhysicalVolumeBranching.HasPhysicalVolumeBranchingEquation)
  | .localStationarityNotGlobalVolumeStationarity =>
      PaperFidelity.Separates
        (locallyStationaryWithGrowingPhysicalVolume.HasLocalStationarity)
        (locallyStationaryWithGrowingPhysicalVolume.HasGlobalVolumeStationarity)
  | .stationaryClocksNotClockIndependentDensity =>
      PaperFidelity.Separates
        (stationaryClocksWithDifferentDensityWeights.HasSelectedClockStationaryDistributions)
        (stationaryClocksWithDifferentDensityWeights.HasClockIndependentDistribution)
  | .flatVarianceNotFieldDependentLaw =>
      PaperFidelity.Separates
        (flatDiffusionWithFieldDependentDrift.HasControlledFlatPotentialVariance)
        (flatDiffusionWithFieldDependentDrift.HasSameFieldDependentVarianceLaw)
  | .positiveExpansionNotHubbleQuantumKick =>
      PaperFidelity.Separates
        (HasPositiveHubbleExpansionAt positiveHubbleWithWrongQuantumKick)
        (HasPrintedHubbleQuantumKickAt positiveHubbleWithWrongQuantumKick)
  | .hubbleQuantumKickNotBrownianVariance =>
      PaperFidelity.Separates
        (HasPrintedHubbleQuantumKickAt sourceKickWithWrongBrownianVariance)
        (HasPrintedBrownianVarianceAt sourceKickWithWrongBrownianVariance)
  | .brownianVarianceNotDiffusionCoefficient =>
      PaperFidelity.Separates
        (HasPrintedBrownianVarianceAt
          sourceVarianceWithWrongDiffusionCoefficient)
        (HasPrintedDiffusionCoefficientAt
          sourceVarianceWithWrongDiffusionCoefficient)
  | .positiveMassNotLightFieldRegime =>
      PaperFidelity.Separates
        (0 < positiveMassOutsideLightFieldRegime.lightMassValue)
        (HasLightInflatonMassAt positiveMassOutsideLightFieldRegime)
  | .lightMassNotMassiveVarianceLimit =>
      PaperFidelity.Separates
        (HasLightInflatonMassAt lightFieldWithWrongMassiveVarianceLimit)
        (HasPrintedMassiveVarianceLimitAt
          lightFieldWithWrongMassiveVarianceLimit)
  | .eCubedDomainsNotGrowingHalf =>
      PaperFidelity.Separates
        (HasPrintedTotalHubbleDomainCountAt eCubedDomainsWithoutGrowingHalf)
        (HasPrintedGrowingHalfDomainCountAt eCubedDomainsWithoutGrowingHalf)
  | .growingHalfNotQuantumDriftDominance =>
      PaperFidelity.Separates
        (HasPrintedGrowingHalfDomainCountAt
          growingHalfWithoutQuantumDriftDominance)
        (HasFluctuationDominatedInflatonDriftAt
          growingHalfWithoutQuantumDriftDominance)
  | .oneGenerationNotTwoStepReproduction =>
      PaperFidelity.Separates
        (HasPrintedGrowingHalfDomainCountAt
          growingHalfWithoutTwoStepReproduction)
        (HasPrintedTwoStepReproductionAt
          growingHalfWithoutTwoStepReproduction)
  | .growingHalfNotReproductionExponent =>
      PaperFidelity.Separates
        (HasPrintedGrowingHalfDomainCountAt
          growingHalfWithWrongReproductionExponent)
        (HasPrintedGrowingDomainExponentAt
          growingHalfWithWrongReproductionExponent)
  | .positiveLeadingEigenvalueNotSpectralGap =>
      PaperFidelity.Separates
        (HasPositiveLeadingVolumeEigenvalueAt
          positiveLeadingModeWithoutSpectralGap)
        (HasPositiveSpectralGapAt positiveLeadingModeWithoutSpectralGap)
  | .spectralGapNotRelaxationTime =>
      PaperFidelity.Separates
        (HasPositiveSpectralGapAt spectralGapWithWrongRelaxationTime)
        (HasPrintedSpectralRelaxationTimeAt
          spectralGapWithWrongRelaxationTime)
  | .normalizedStationarityNotRawVolumeStationarity =>
      PaperFidelity.Separates
        (HasStationaryNormalizedPhysicalVolumeAt
          SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode)
        (HasStationaryRawPhysicalVolumeAt
          SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode)
  | .rawVolumeGrowthNotNormalizedStationarity =>
      PaperFidelity.Separates
        (HasGrowingRawPhysicalVolumeAt
          growingRawVolumeWithoutNormalizedStationarity)
        (HasStationaryNormalizedPhysicalVolumeAt
          growingRawVolumeWithoutNormalizedStationarity)
  | .spectralGapNotInitialPlanckBoundary =>
      PaperFidelity.Separates
        (HasPositiveSpectralGapAt
          positiveSpectralGapWithoutInitialPlanckBoundary)
        (HasAbsorbingInitialPlanckBoundaryAt
          positiveSpectralGapWithoutInitialPlanckBoundary)
  | .initialPlanckBoundaryNotFinalPlanckBoundary =>
      PaperFidelity.Separates
        (HasAbsorbingInitialPlanckBoundaryAt
          initialPlanckBoundaryWithoutFinalPlanckBoundary)
        (HasAbsorbingFinalPlanckBoundaryAt
          initialPlanckBoundaryWithoutFinalPlanckBoundary)
  | .normalizedStationarityNotClockIndependentDensity =>
      PaperFidelity.Separates
        (HasStationaryNormalizedPhysicalVolumeAt
          SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode)
        (HasClockIndependentStationaryDensityAt
          SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode)
  | .normalizedStationarityNotComovingStationarity =>
      PaperFidelity.Separates
        (HasStationaryNormalizedPhysicalVolumeAt
          SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode)
        (HasStationaryComovingDensityAt
          SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode)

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
  | namedDiffusionNotComovingFormula =>
      exact by have w := named_outputs_do_not_supply_comoving_or_branching_formulas; exact ⟨w.1, w.2.1⟩
  | namedDiffusionNotBranchingFormula =>
      exact by have w := named_outputs_do_not_supply_comoving_or_branching_formulas; exact ⟨w.1, w.2.2⟩
  | comovingDiffusionNotVolumeBranching =>
      exact ordinary_diffusion_does_not_supply_branching_diffusion
  | localStationarityNotGlobalVolumeStationarity =>
      exact local_stationarity_does_not_imply_global_stationarity
  | stationaryClocksNotClockIndependentDensity =>
      exact stationary_existence_does_not_identify_a_clock_independent_distribution
  | flatVarianceNotFieldDependentLaw =>
      exact flat_regime_variance_does_not_transfer_to_field_dependent_drift
  | positiveExpansionNotHubbleQuantumKick =>
      exact positive_expansion_does_not_fix_the_hubble_over_two_pi_quantum_kick
  | hubbleQuantumKickNotBrownianVariance =>
      exact the_hubble_kick_does_not_supply_the_source_brownian_variance
  | brownianVarianceNotDiffusionCoefficient =>
      exact brownian_variance_does_not_fix_the_factor_of_two_diffusion_coefficient
  | positiveMassNotLightFieldRegime =>
      exact a_positive_inflaton_mass_does_not_supply_the_light_field_regime
  | lightMassNotMassiveVarianceLimit =>
      exact a_light_mass_does_not_supply_the_late_massive_variance_limit
  | eCubedDomainsNotGrowingHalf =>
      exact e_cubed_total_domains_do_not_select_the_rising_field_half
  | growingHalfNotQuantumDriftDominance =>
      exact the_growing_domain_half_does_not_supply_quantum_drift_dominance
  | oneGenerationNotTwoStepReproduction =>
      exact one_hubble_generation_does_not_supply_two_step_reproduction
  | growingHalfNotReproductionExponent =>
      exact the_rising_domain_fraction_does_not_fix_its_growth_exponent
  | positiveLeadingEigenvalueNotSpectralGap =>
      exact positive_leading_volume_growth_does_not_supply_a_spectral_gap
  | spectralGapNotRelaxationTime =>
      exact a_positive_spectral_gap_does_not_fix_the_relaxation_time
  | normalizedStationarityNotRawVolumeStationarity =>
      exact stationary_normalized_volume_does_not_make_raw_volume_stationary
  | rawVolumeGrowthNotNormalizedStationarity =>
      exact growing_raw_volume_does_not_supply_normalized_stationarity
  | spectralGapNotInitialPlanckBoundary =>
      exact a_spectral_gap_does_not_supply_the_initial_planck_boundary
  | initialPlanckBoundaryNotFinalPlanckBoundary =>
      exact the_initial_planck_boundary_does_not_supply_the_final_planck_boundary
  | normalizedStationarityNotClockIndependentDensity =>
      exact a_normalized_stationary_volume_mode_does_not_identify_clock_densities
  | normalizedStationarityNotComovingStationarity =>
      exact a_normalized_stationary_volume_mode_does_not_stop_comoving_decay

theorem fidelity_certificate
    {T : LLMTypes}
    (context : SemanticContext T)
    (ordinaryDiffusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ordinaryDiffusion)
    (microstationarity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .microstationarity)
    (branchingDiffusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .branchingDiffusion)
    (boundaryStationarity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryStationarity)
    (measureDistinction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measureDistinction)
    (clockDependence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .clockDependence)
    (postInflationaryInheritance : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .postInflationaryInheritance)
    (runawayAndScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .runawayAndScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | ordinaryDiffusion => exact ordinaryDiffusion
  | microstationarity => exact microstationarity
  | branchingDiffusion => exact branchingDiffusion
  | boundaryStationarity => exact boundaryStationarity
  | measureDistinction => exact measureDistinction
  | clockDependence => exact clockDependence
  | postInflationaryInheritance => exact postInflationaryInheritance
  | runawayAndScope => exact runawayAndScope

end Fidelity

end PhysicsLogic.Papers.LindeLindeMezhlumian1993
