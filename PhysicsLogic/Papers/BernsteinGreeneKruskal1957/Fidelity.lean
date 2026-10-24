import PhysicsLogic.Papers.BernsteinGreeneKruskal1957.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for BernsteinGreeneKruskal1957

All original source claims preserve printed stationary Boltzmann-Poisson equations, direct-potential and inverse-population formulas, trapped-population nonnegativity and profile qualification, arbitrary traveling waves, singular moment-matched surrogates, analytic-data damping scope, and unresolved actual plasma existence.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BernsteinGreeneKruskal1957

open PhysicsLogic.Logic

namespace Fidelity

open PlasmaWaveFramework.Countermodels
open DirectPotentialFormulaReadout.Countermodels
open InversePopulationFormulaReadout.Countermodels
open OrbitPopulationFormulaReadout
open OrbitPopulationFormulaReadout.Countermodels

def waveFrameFormulaDependencySteps : List StepId :=
  [.retainPrintedWaveFrameEquations, .stateWaveFrameSetup]

def orbitResultDependencySteps : List StepId :=
  [.deriveOrbitResult, .stateWaveFrameSetup, .retainPrintedWaveFrameEquations,
   .supplyOrbitCalculation]

def directFormulaDependencySteps : List StepId :=
  [.retainDirectPotentialFormula, .deriveDirectResult, .deriveOrbitResult,
   .stateWaveFrameSetup, .retainPrintedWaveFrameEquations, .supplyOrbitCalculation,
   .stateDirectSetup, .supplyDirectCalculation]

def directResultDependencySteps : List StepId :=
  [.deriveDirectResult, .deriveOrbitResult, .stateWaveFrameSetup,
   .retainPrintedWaveFrameEquations, .supplyOrbitCalculation, .stateDirectSetup,
   .supplyDirectCalculation]

def inverseFormulaDependencySteps : List StepId :=
  [.retainInversePopulationFormula, .deriveInverseResult, .deriveOrbitResult,
   .stateWaveFrameSetup, .retainPrintedWaveFrameEquations, .supplyOrbitCalculation,
   .stateInverseSetup, .supplyInverseCalculation, .stateEndpointCompatibility,
   .requireNonnegativeDistribution, .supplyLegitimacyBridge]

def inverseEquationTwelveDependencySteps : List StepId :=
  [.retainInverseEquationTwelveFormula, .deriveInverseResult, .deriveOrbitResult,
   .stateWaveFrameSetup, .retainPrintedWaveFrameEquations, .supplyOrbitCalculation,
   .stateInverseSetup, .supplyInverseCalculation, .stateEndpointCompatibility,
   .requireNonnegativeDistribution, .supplyLegitimacyBridge]

def inverseResultDependencySteps : List StepId :=
  [.deriveInverseResult, .deriveOrbitResult, .stateWaveFrameSetup,
   .retainPrintedWaveFrameEquations, .supplyOrbitCalculation, .stateInverseSetup,
   .supplyInverseCalculation, .stateEndpointCompatibility, .requireNonnegativeDistribution,
   .supplyLegitimacyBridge]

def arbitraryResultDependencySteps : List StepId :=
  [.deriveArbitraryResult, .deriveInverseResult, .deriveOrbitResult, .stateWaveFrameSetup,
   .retainPrintedWaveFrameEquations, .supplyOrbitCalculation, .stateInverseSetup,
   .supplyInverseCalculation, .stateEndpointCompatibility, .requireNonnegativeDistribution,
   .supplyLegitimacyBridge, .stateIntervalSetup, .supplyArbitraryCalculation,
   .retainNondissipativeFrontScope, .interpretDispersionFreedom]

def smallResultDependencySteps : List StepId :=
  [.deriveSmallAmplitudeResult, .deriveInverseResult, .deriveOrbitResult,
   .stateWaveFrameSetup, .retainPrintedWaveFrameEquations, .supplyOrbitCalculation,
   .stateInverseSetup, .supplyInverseCalculation, .stateEndpointCompatibility,
   .requireNonnegativeDistribution, .supplyLegitimacyBridge, .stateSmallAmplitudeSetup,
   .supplySmallAmplitudeCalculation, .assessRegularLinearization]

def singularResultDependencySteps : List StepId :=
  [.deriveSingularResult, .deriveSmallAmplitudeResult, .deriveInverseResult,
   .deriveOrbitResult, .stateWaveFrameSetup, .retainPrintedWaveFrameEquations,
   .supplyOrbitCalculation, .stateInverseSetup, .supplyInverseCalculation,
   .stateEndpointCompatibility, .requireNonnegativeDistribution, .supplyLegitimacyBridge,
   .stateSmallAmplitudeSetup, .supplySmallAmplitudeCalculation, .assessRegularLinearization,
   .supplyMomentCalculation, .interpretSingularSurrogate]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .deriveArbitraryResult, .deriveInverseResult, .deriveOrbitResult,
   .stateWaveFrameSetup, .retainPrintedWaveFrameEquations, .supplyOrbitCalculation,
   .stateInverseSetup, .supplyInverseCalculation, .stateEndpointCompatibility,
   .requireNonnegativeDistribution, .supplyLegitimacyBridge, .stateIntervalSetup,
   .supplyArbitraryCalculation, .retainNondissipativeFrontScope, .interpretDispersionFreedom,
   .deriveSingularResult, .deriveSmallAmplitudeResult, .stateSmallAmplitudeSetup,
   .supplySmallAmplitudeCalculation, .assessRegularLinearization, .supplyMomentCalculation,
   .interpretSingularSurrogate, .transformToLaboratoryFrame, .retainOpenPhysicalExistence]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveOrbitResult, .stateWaveFrameSetup,
   .retainPrintedWaveFrameEquations, .supplyOrbitCalculation, .deriveDirectResult,
   .stateDirectSetup, .supplyDirectCalculation, .deriveInverseResult, .stateInverseSetup,
   .supplyInverseCalculation, .stateEndpointCompatibility, .requireNonnegativeDistribution,
   .supplyLegitimacyBridge, .deriveArbitraryResult, .stateIntervalSetup,
   .supplyArbitraryCalculation, .retainNondissipativeFrontScope, .interpretDispersionFreedom,
   .deriveSmallAmplitudeResult, .stateSmallAmplitudeSetup, .supplySmallAmplitudeCalculation,
   .assessRegularLinearization, .deriveSingularResult, .supplyMomentCalculation,
   .interpretSingularSurrogate, .deriveScopeResult, .transformToLaboratoryFrame,
   .retainOpenPhysicalExistence]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .waveFrameSetup, expectedSteps := [.stateWaveFrameSetup] },
   { claim := .waveFrameFormula, expectedSteps := waveFrameFormulaDependencySteps },
   { claim := .orbitCalculation, expectedSteps := [.supplyOrbitCalculation] },
   { claim := .orbitResult, expectedSteps := orbitResultDependencySteps },
   { claim := .directSetup, expectedSteps := [.stateDirectSetup] },
   { claim := .directCalculation, expectedSteps := [.supplyDirectCalculation] },
   { claim := .directFormula, expectedSteps := directFormulaDependencySteps },
   { claim := .directResult, expectedSteps := directResultDependencySteps },
   { claim := .inverseSetup, expectedSteps := [.stateInverseSetup] },
   { claim := .inverseCalculation, expectedSteps := [.supplyInverseCalculation] },
   { claim := .inverseFormula, expectedSteps := inverseFormulaDependencySteps },
   { claim := .inverseEquationTwelve, expectedSteps := inverseEquationTwelveDependencySteps },
   { claim := .endpointCondition, expectedSteps := [.stateEndpointCompatibility] },
   { claim := .nonnegativeCondition, expectedSteps := [.requireNonnegativeDistribution] },
   { claim := .physicalLegitimacy, expectedSteps := [.supplyLegitimacyBridge] },
   { claim := .inverseResult, expectedSteps := inverseResultDependencySteps },
   { claim := .intervalSetup, expectedSteps := [.stateIntervalSetup] },
   { claim := .arbitraryCalculation, expectedSteps := [.supplyArbitraryCalculation] },
   { claim := .frontScope, expectedSteps := [.retainNondissipativeFrontScope] },
   { claim := .dispersionScope, expectedSteps := [.interpretDispersionFreedom] },
   { claim := .arbitraryResult, expectedSteps := arbitraryResultDependencySteps },
   { claim := .smallSetup, expectedSteps := [.stateSmallAmplitudeSetup] },
   { claim := .smallCalculation, expectedSteps := [.supplySmallAmplitudeCalculation] },
   { claim := .regularAssessment, expectedSteps := [.assessRegularLinearization] },
   { claim := .smallResult, expectedSteps := smallResultDependencySteps },
   { claim := .momentCalculation, expectedSteps := [.supplyMomentCalculation] },
   { claim := .singularInterpretation, expectedSteps := [.interpretSingularSurrogate] },
   { claim := .singularResult, expectedSteps := singularResultDependencySteps },
   { claim := .laboratoryCalculation, expectedSteps := [.transformToLaboratoryFrame] },
   { claim := .existenceAssessment, expectedSteps := [.retainOpenPhysicalExistence] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .waveFrameSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .waveFrameFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .orbitCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .orbitResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .directSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .directCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .directFormula,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .directResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .inverseSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .inverseCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .inverseFormula,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .inverseEquationTwelve,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple] },
   { claim := .endpointCondition,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .nonnegativeCondition,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .physicalLegitimacy,
     expectedStatuses := [.paperDerivation] },
   { claim := .inverseResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .intervalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .arbitraryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .frontScope,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .dispersionScope,
     expectedStatuses := [.interpretiveInference] },
   { claim := .arbitraryResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .smallSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .smallCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .regularAssessment,
     expectedStatuses := [.controlledApproximation] },
   { claim := .smallResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .controlledApproximation] },
   { claim := .momentCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .singularInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .singularResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .controlledApproximation, .interpretiveInference] },
   { claim := .laboratoryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .existenceAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .scopeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .interpretiveInference, .controlledApproximation, .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .interpretiveInference, .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .orbitAndTrapping, expectedRoutes := [] },
   { route := .directPotentialConstruction, expectedRoutes := [.orbitAndTrapping] },
   { route := .inversePopulationConstruction, expectedRoutes := [.orbitAndTrapping] },
   { route := .arbitraryWaveConstruction, expectedRoutes := [.inversePopulationConstruction] },
   { route := .smallAmplitudeObstruction, expectedRoutes := [.inversePopulationConstruction] },
   { route := .singularMomentSurrogate, expectedRoutes := [.smallAmplitudeObstruction] },
   { route := .laboratoryAndPhysicalScope, expectedRoutes := [.arbitraryWaveConstruction, .singularMomentSurrogate] },
   { route := .completeAssessment, expectedRoutes := [.orbitAndTrapping, .directPotentialConstruction, .inversePopulationConstruction, .arbitraryWaveConstruction, .smallAmplitudeObstruction, .singularMomentSurrogate, .laboratoryAndPhysicalScope] }]

inductive BoundaryId where
  | actualStationaryPopulationsNotPoissonClosure
  | namedDerivativeNotActualKineticEquation
  | namedBoltzmannPoissonNotPrintedStationaryEquations
  | namedDirectPotentialNotPrintedFormulas
  | namedInversePopulationNotPrintedFormulas
  | namedSubstitutedInversionNotEquationTwelve
  | energyThresholdNotTurningOrbit
  | turningOrbitNotDisconnectedRegions
  | turningAndReversalNotEqualTrappedOccupation
  | equalTrappedOccupationNotIndependentRegions
  | equalTrappedOccupationNotEqualAcrossRegions
  | directionResolvedPassingNotEqualDirections
  | directionResolvedPassingNotFreePartition
  | inversePopulationNotNonnegative
  | inversePopulationNotLegitimateDistribution
  | prescribedProfileNotDifferentiable
  | prescribedProfileNotCompatibleEndpoint
  | legitimateTrappedPopulationNotAssembledDistribution
  | directConstructionNotInverseProfileConstruction
  | travelingFrontNotDissipativeShock
  | freeWaveParametersNotDispersionLaw
  | momentAgreementNotPointwiseEquality
  | allMomentsNotDensityRepairMechanism
  | exactIdealizedSolutionNotActualPlasmaExistence
  | completedRoutesNotTheoryWorldGrounding
  | theoryWorldGroundingNotInverseCalculation
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .actualStationaryPopulationsNotPoissonClosure =>
      PaperFidelity.Separates
        (ActualStationaryControls.PositiveStationaryPopulationsAt
          ActualStationaryControls.chargedControl)
        (ActualStationaryControls.chargedControl.PoissonAt 0 0)
  | .namedDerivativeNotActualKineticEquation =>
      PaperFidelity.Separates ActualStationaryControls.NamedStationaryReadoutAt
        ActualStationaryControls.ActualStationaryEquationAt
  | .namedBoltzmannPoissonNotPrintedStationaryEquations =>
      PaperFidelity.Separates
        (hasNamedBoltzmannPoissonCoupling wrongPrintedBoltzmannPoissonModel)
        (realizesPrintedStationaryEquationsOneThroughFour wrongPrintedBoltzmannPoissonModel)
  | .namedDirectPotentialNotPrintedFormulas =>
      PaperFidelity.Separates
        (NamedDirectPotentialCalculationAt wrongNamedDirectPotentialCalculation)
        wrongNamedDirectPotentialCalculation.SourceFormulaAt
  | .namedInversePopulationNotPrintedFormulas =>
      PaperFidelity.Separates
        (NamedInversePopulationCalculationAt wrongNamedInversePopulationCalculation)
        wrongNamedInversePopulationCalculation.SourceFormulaAt
  | .namedSubstitutedInversionNotEquationTwelve =>
      PaperFidelity.Separates
        (NamedSubstitutedInversionCalculationAt wrongNamedSubstitutedInversionCalculation)
        wrongNamedSubstitutedInversionCalculation.EquationTwelveSubstitutedInversionAt
  | .energyThresholdNotTurningOrbit =>
      PaperFidelity.Separates
        (thresholdWithoutTurningOrbit.PhysicalOrbitDomainAt ∧
          thresholdWithoutTurningOrbit.ChargeSignedEnergyThresholdAt)
        thresholdWithoutTurningOrbit.TurningOrbitGeometryAt
  | .turningOrbitNotDisconnectedRegions =>
      PaperFidelity.Separates
        turningOrbitWithoutDisconnectedBarrier.TurningOrbitGeometryAt
        turningOrbitWithoutDisconnectedBarrier.DisconnectedTrappingRegionsAt
  | .turningAndReversalNotEqualTrappedOccupation =>
      PaperFidelity.Separates
        (turningOrbitWithUnequalTrappedDirections.TurningOrbitGeometryAt ∧
          turningOrbitWithUnequalTrappedDirections.VelocityReversalAndEnergyAt)
        (EqualDirectionalTrappedOccupationAt
          turningOrbitWithUnequalTrappedDirections)
  | .equalTrappedOccupationNotIndependentRegions =>
      PaperFidelity.Separates
        (EqualDirectionalTrappedOccupationAt
          equalTrappedOccupationWithoutIndependentRegions)
        (IndependentDisconnectedTrappedPopulationsAt
          equalTrappedOccupationWithoutIndependentRegions)
  | .equalTrappedOccupationNotEqualAcrossRegions =>
      PaperFidelity.Separates
        (physicalIonOrbitPopulation.EqualDirectionalTrappedOccupationAt ∧
          physicalIonOrbitPopulation.DisconnectedTrappingRegionsAt)
        (HasEqualPopulationsAcrossDisconnectedRegionsAt
          physicalIonOrbitPopulation)
  | .directionResolvedPassingNotEqualDirections =>
      PaperFidelity.Separates
        (physicalIonOrbitPopulation.DirectionResolvedPassingEnergyFormAt ∧
          physicalIonOrbitPopulation.FreePassingDirectionalPartitionAt)
        (HasDirectionBlindPassingPopulationAt physicalIonOrbitPopulation)
  | .directionResolvedPassingNotFreePartition =>
      PaperFidelity.Separates
        (DirectionResolvedPassingEnergyFormAt
          passingPartitionLockedToEqualDirections)
        (FreePassingDirectionalPartitionAt
          passingPartitionLockedToEqualDirections)
  | .inversePopulationNotNonnegative =>
      PaperFidelity.Separates
        (HasCalculatedInversePopulationAt invertedNegativeTrappedPopulation)
        (HasNonnegativeTrappedPopulationAt invertedNegativeTrappedPopulation)
  | .inversePopulationNotLegitimateDistribution =>
      PaperFidelity.Separates
        (HasCalculatedInversePopulationAt invertedNegativeTrappedPopulation)
        (HasLegitimateTrappedDistributionAt invertedNegativeTrappedPopulation)
  | .prescribedProfileNotDifferentiable =>
      PaperFidelity.Separates
        (HasPrescribedPotentialProfileAt prescribedUnqualifiedProfile)
        (HasTwiceDifferentiableProfileAt prescribedUnqualifiedProfile)
  | .prescribedProfileNotCompatibleEndpoint =>
      PaperFidelity.Separates
        (HasPrescribedPotentialProfileAt prescribedUnqualifiedProfile)
        (HasCompatibleProfileEndpointAt prescribedUnqualifiedProfile)
  | .legitimateTrappedPopulationNotAssembledDistribution =>
      PaperFidelity.Separates
        (HasLegitimateTrappedPopulationAt legitimateTrappedPopulationWithoutAssembly)
        (HasAssembledExactDistributionAt legitimateTrappedPopulationWithoutAssembly)
  | .directConstructionNotInverseProfileConstruction =>
      PaperFidelity.Separates
        (HasDirectDistributionConstructionAt directConstructionWithoutInverse)
        (HasInverseProfileConstructionAt directConstructionWithoutInverse)
  | .travelingFrontNotDissipativeShock =>
      PaperFidelity.Separates
        (HasTravelingFrontAt nondissipativeTravelingFront)
        (HasDissipativeShockAt nondissipativeTravelingFront)
  | .freeWaveParametersNotDispersionLaw =>
      PaperFidelity.Separates
        (HasFreelyChosenWavelengthAt freeWaveFamilyWithoutDispersion ∧ HasFreelyChosenWaveVelocityAt freeWaveFamilyWithoutDispersion)
        (HasOneToOneDispersionAt freeWaveFamilyWithoutDispersion)
  | .momentAgreementNotPointwiseEquality =>
      PaperFidelity.Separates
        (HasSelectedMomentAgreementAt matchedMomentsWithDifferentPointValue)
        (HasPointwiseDistributionAgreementAt matchedMomentsWithDifferentPointValue)
  | .allMomentsNotDensityRepairMechanism =>
      PaperFidelity.Separates
        (HasAllSelectedMomentsMatchedAt matchedMomentsWithoutRepairMechanism)
        (HasDensityOnlyTrappedCorrectionAt matchedMomentsWithoutRepairMechanism)
  | .exactIdealizedSolutionNotActualPlasmaExistence =>
      PaperFidelity.Separates
        (HasExactCollisionlessConstructionAt exactButPhysicallyUngrounded ∧ HasCandidateActualWaveAt exactButPhysicallyUngrounded)
        (HasEstablishedActualPlasmaWaveAt exactButPhysicallyUngrounded)
  | .completedRoutesNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (HasCompletedTechnicalRoutesAt completedRoutesWithoutGrounding)
        (HasTheoryWorldGroundingAt completedRoutesWithoutGrounding)
  | .theoryWorldGroundingNotInverseCalculation =>
      PaperFidelity.Separates
        (HasTheoryWorldGroundingAt groundedModelWithoutInverseCalculation)
        (HasCompletedTechnicalRoutesAt groundedModelWithoutInverseCalculation)

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | actualStationaryPopulationsNotPoissonClosure =>
      exact
        ActualStationaryControls.positive_stationary_species_do_not_supply_source_poisson_equation
  | namedDerivativeNotActualKineticEquation =>
      exact
        ActualStationaryControls.named_stationary_derivative_does_not_satisfy_actual_kinetic_equation
  | namedBoltzmannPoissonNotPrintedStationaryEquations =>
      exact named_boltzmann_poisson_coupling_does_not_supply_printed_equations_one_through_four
  | namedDirectPotentialNotPrintedFormulas =>
      exact named_direct_potential_calculation_does_not_supply_equations_six_through_eight
  | namedInversePopulationNotPrintedFormulas =>
      exact named_inverse_population_calculation_does_not_supply_equations_nine_through_eleven
  | namedSubstitutedInversionNotEquationTwelve =>
      exact named_substituted_inversion_calculation_does_not_supply_equation_twelve
  | energyThresholdNotTurningOrbit =>
      have witness := energy_threshold_does_not_supply_turning_orbit
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | turningOrbitNotDisconnectedRegions =>
      exact turning_orbit_does_not_supply_disconnected_trapping_regions
  | turningAndReversalNotEqualTrappedOccupation =>
      have witness := turning_and_reversal_do_not_supply_equal_trapped_occupation
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | equalTrappedOccupationNotIndependentRegions =>
      exact equal_trapped_occupation_does_not_supply_independent_regions
  | equalTrappedOccupationNotEqualAcrossRegions =>
      have witness := equal_trapped_directional_occupation_does_not_identify_regions
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | directionResolvedPassingNotEqualDirections =>
      have witness :=
        direction_resolved_energy_form_does_not_force_equal_passing_population
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | directionResolvedPassingNotFreePartition =>
      exact
        direction_resolved_energy_form_does_not_supply_free_passing_partition
  | inversePopulationNotNonnegative =>
      have witness := inversion_without_nonnegativity_does_not_supply_legitimate_distribution
      exact ⟨witness.1, witness.2.1⟩
  | inversePopulationNotLegitimateDistribution =>
      have witness := inversion_without_nonnegativity_does_not_supply_legitimate_distribution
      exact ⟨witness.1, witness.2.2⟩
  | prescribedProfileNotDifferentiable =>
      have witness := prescribed_profile_does_not_supply_construction_qualifications
      exact ⟨witness.1, witness.2.1⟩
  | prescribedProfileNotCompatibleEndpoint =>
      have witness := prescribed_profile_does_not_supply_construction_qualifications
      exact ⟨witness.1, witness.2.2.1⟩
  | legitimateTrappedPopulationNotAssembledDistribution =>
      exact legitimate_trapped_population_does_not_assemble_exact_distribution
  | directConstructionNotInverseProfileConstruction =>
      exact direct_distribution_construction_does_not_supply_inverse_profile_construction
  | travelingFrontNotDissipativeShock =>
      exact a_traveling_front_need_not_be_a_dissipative_shock
  | freeWaveParametersNotDispersionLaw =>
      have witness := freely_chosen_wavelength_and_velocity_do_not_form_a_dispersion_law
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | momentAgreementNotPointwiseEquality =>
      exact moment_agreement_does_not_make_surrogate_pointwise_exact
  | allMomentsNotDensityRepairMechanism =>
      have witness := all_moment_agreement_does_not_supply_density_repair_mechanism
      exact ⟨witness.1, witness.2.1⟩
  | exactIdealizedSolutionNotActualPlasmaExistence =>
      have witness := exact_idealized_solution_does_not_establish_actual_existence
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2⟩
  | completedRoutesNotTheoryWorldGrounding =>
      exact completed_technical_routes_do_not_supply_theory_world_grounding
  | theoryWorldGroundingNotInverseCalculation =>
      exact theory_world_grounding_does_not_perform_the_inverse_calculation

theorem fidelity_certificate
    {T : BGK1957Types}
    (context : SemanticContext T)
    (orbitAndTrapping : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .orbitAndTrapping)
    (directPotentialConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .directPotentialConstruction)
    (inversePopulationConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .inversePopulationConstruction)
    (arbitraryWaveConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .arbitraryWaveConstruction)
    (smallAmplitudeObstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smallAmplitudeObstruction)
    (singularMomentSurrogate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singularMomentSurrogate)
    (laboratoryAndPhysicalScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .laboratoryAndPhysicalScope)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | orbitAndTrapping => exact orbitAndTrapping
  | directPotentialConstruction => exact directPotentialConstruction
  | inversePopulationConstruction => exact inversePopulationConstruction
  | arbitraryWaveConstruction => exact arbitraryWaveConstruction
  | smallAmplitudeObstruction => exact smallAmplitudeObstruction
  | singularMomentSurrogate => exact singularMomentSurrogate
  | laboratoryAndPhysicalScope => exact laboratoryAndPhysicalScope
  | completeAssessment => exact completeAssessment

end Fidelity

namespace SemanticContext

theorem certified_orbit_route_retains_actual_kinetic_and_poisson_equations
    {T : BGK1957Types} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .orbitAndTrapping)
    (time position : Real) :
    (∀ ion velocity, PhysicsLogic.Framework.ElectrostaticKinetic.StationaryAt
      (context.framework.actualParticle ion)
      (context.framework.distributionValueAt (context.framework.actualSpeciesDistribution ion))
      (context.framework.potentialValueAt context.framework.selectedPotential) position velocity) /\
      context.framework.actualPlasma.PoissonAt time position := by
  have result : context.interpretAtom .orbitPopulationResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .orbitAndTrapping .orbitResult (.atom .orbitPopulationResult) certificate
      (by change ClaimId.orbitResult ∈ orbitRoute.outputs; decide) (by rfl)
  exact context.stationary_formula_atom_retains_actual_kinetic_and_poisson_equations
    (context.framework.collisionless_wave_frame_setup_retains_printed_equations_one_through_four
      result.1) time position

end SemanticContext

end PhysicsLogic.Papers.BernsteinGreeneKruskal1957
