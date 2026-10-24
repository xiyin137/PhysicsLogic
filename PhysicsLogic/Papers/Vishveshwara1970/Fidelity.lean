import PhysicsLogic.Papers.Vishveshwara1970.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Vishveshwara1970

Kruskal background regularity, transformed perturbation regularity, odd and even stability, printed master equations, even-mode completeness, linear wave packets, and nonlinear stability remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Vishveshwara1970

open PhysicsLogic.Logic

namespace Fidelity

open Framework.Countermodels

def kruskalResultDependencySteps : List StepId :=
  [.establishKruskalProblem, .stateKruskalSetup, .calculateKruskalBoundaryProblem]

def oddHigherSetupDependencySteps : List StepId :=
  [.stateOddHigherSetup, .establishKruskalProblem, .stateKruskalSetup,
   .calculateKruskalBoundaryProblem]

def oddHigherResultDependencySteps : List StepId :=
  [.establishOddHigherStability, .stateOddHigherSetup, .establishKruskalProblem,
   .stateKruskalSetup, .calculateKruskalBoundaryProblem, .calculateOddHigherExclusion]

def oddDipoleSetupDependencySteps : List StepId :=
  [.stateOddDipoleSetup, .establishKruskalProblem, .stateKruskalSetup,
   .calculateKruskalBoundaryProblem]

def oddDipoleResultDependencySteps : List StepId :=
  [.establishOddDipoleRemoval, .stateOddDipoleSetup, .establishKruskalProblem,
   .stateKruskalSetup, .calculateKruskalBoundaryProblem,
   .calculateOddDipoleGaugeRemoval]

def evenSetupDependencySteps : List StepId :=
  [.stateEvenSetup, .establishKruskalProblem, .stateKruskalSetup,
   .calculateKruskalBoundaryProblem]

def evenResultDependencySteps : List StepId :=
  [.establishEvenStability, .stateEvenSetup, .establishKruskalProblem,
   .stateKruskalSetup, .calculateKruskalBoundaryProblem, .calculateEvenExclusion]

def realPacketSetupDependencySteps : List StepId :=
  [.stateRealPacketSetup, .establishOddHigherStability, .stateOddHigherSetup,
   .establishKruskalProblem, .stateKruskalSetup, .calculateKruskalBoundaryProblem,
   .calculateOddHigherExclusion, .establishEvenStability, .stateEvenSetup,
   .calculateEvenExclusion]

def realPacketResultDependencySteps : List StepId :=
  [.establishRealPackets, .stateRealPacketSetup, .establishOddHigherStability,
   .stateOddHigherSetup, .establishKruskalProblem, .stateKruskalSetup,
   .calculateKruskalBoundaryProblem, .calculateOddHigherExclusion,
   .establishEvenStability, .stateEvenSetup, .calculateEvenExclusion,
   .calculateRealWavePackets]

def stationarySetupDependencySteps : List StepId :=
  [.stateStationarySetup, .establishKruskalProblem, .stateKruskalSetup,
   .calculateKruskalBoundaryProblem]

def stationaryResultDependencySteps : List StepId :=
  [.establishStationarySector, .stateStationarySetup, .establishKruskalProblem,
   .stateKruskalSetup, .calculateKruskalBoundaryProblem, .calculateStationarySector]

def complexSetupDependencySteps : List StepId :=
  [.stateComplexSetup, .establishRealPackets, .stateRealPacketSetup,
   .establishOddHigherStability, .stateOddHigherSetup, .establishKruskalProblem,
   .stateKruskalSetup, .calculateKruskalBoundaryProblem, .calculateOddHigherExclusion,
   .establishEvenStability, .stateEvenSetup, .calculateEvenExclusion,
   .calculateRealWavePackets]

def complexResultDependencySteps : List StepId :=
  [.establishComplexInterpretation, .stateComplexSetup, .establishRealPackets,
   .stateRealPacketSetup, .establishOddHigherStability, .stateOddHigherSetup,
   .establishKruskalProblem, .stateKruskalSetup, .calculateKruskalBoundaryProblem,
   .calculateOddHigherExclusion, .establishEvenStability, .stateEvenSetup,
   .calculateEvenExclusion, .calculateRealWavePackets, .interpretComplexFrequencies]

def completenessSetupDependencySteps : List StepId :=
  [.stateCompletenessSetup, .establishOddHigherStability, .stateOddHigherSetup,
   .establishKruskalProblem, .stateKruskalSetup, .calculateKruskalBoundaryProblem,
   .calculateOddHigherExclusion, .establishOddDipoleRemoval, .stateOddDipoleSetup,
   .calculateOddDipoleGaugeRemoval, .establishEvenStability, .stateEvenSetup,
   .calculateEvenExclusion, .establishRealPackets, .stateRealPacketSetup,
   .calculateRealWavePackets, .establishStationarySector, .stateStationarySetup,
   .calculateStationarySector, .establishComplexInterpretation, .stateComplexSetup,
   .interpretComplexFrequencies]

def completenessResultDependencySteps : List StepId :=
  [.establishCompletenessScope, .stateCompletenessSetup, .establishOddHigherStability,
   .stateOddHigherSetup, .establishKruskalProblem, .stateKruskalSetup,
   .calculateKruskalBoundaryProblem, .calculateOddHigherExclusion,
   .establishOddDipoleRemoval, .stateOddDipoleSetup, .calculateOddDipoleGaugeRemoval,
   .establishEvenStability, .stateEvenSetup, .calculateEvenExclusion,
   .establishRealPackets, .stateRealPacketSetup, .calculateRealWavePackets,
   .establishStationarySector, .stateStationarySetup, .calculateStationarySector,
   .establishComplexInterpretation, .stateComplexSetup, .interpretComplexFrequencies,
   .importOddCompleteness, .retainEvenCompletenessGap]

def completeResultDependencySteps : List StepId :=
  [.combineCompleteResult, .establishKruskalProblem, .stateKruskalSetup,
   .calculateKruskalBoundaryProblem, .establishOddHigherStability,
   .stateOddHigherSetup, .calculateOddHigherExclusion, .establishOddDipoleRemoval,
   .stateOddDipoleSetup, .calculateOddDipoleGaugeRemoval, .establishEvenStability,
   .stateEvenSetup, .calculateEvenExclusion, .establishRealPackets,
   .stateRealPacketSetup, .calculateRealWavePackets, .establishStationarySector,
   .stateStationarySetup, .calculateStationarySector, .establishComplexInterpretation,
   .stateComplexSetup, .interpretComplexFrequencies, .establishCompletenessScope,
   .stateCompletenessSetup, .importOddCompleteness, .retainEvenCompletenessGap]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .kruskalSetup, expectedSteps := [.stateKruskalSetup] },
   { claim := .kruskalCalculation, expectedSteps := [.calculateKruskalBoundaryProblem] },
   { claim := .kruskalResult, expectedSteps := kruskalResultDependencySteps },
   { claim := .oddHigherSetup, expectedSteps := oddHigherSetupDependencySteps },
   { claim := .oddHigherCalculation, expectedSteps := [.calculateOddHigherExclusion] },
   { claim := .oddHigherResult, expectedSteps := oddHigherResultDependencySteps },
   { claim := .oddDipoleSetup, expectedSteps := oddDipoleSetupDependencySteps },
   { claim := .oddDipoleCalculation, expectedSteps := [.calculateOddDipoleGaugeRemoval] },
   { claim := .oddDipoleResult, expectedSteps := oddDipoleResultDependencySteps },
   { claim := .evenSetup, expectedSteps := evenSetupDependencySteps },
   { claim := .evenCalculation, expectedSteps := [.calculateEvenExclusion] },
   { claim := .evenResult, expectedSteps := evenResultDependencySteps },
   { claim := .realPacketSetup, expectedSteps := realPacketSetupDependencySteps },
   { claim := .realPacketCalculation, expectedSteps := [.calculateRealWavePackets] },
   { claim := .realPacketResult, expectedSteps := realPacketResultDependencySteps },
   { claim := .stationarySetup, expectedSteps := stationarySetupDependencySteps },
   { claim := .stationaryCalculation, expectedSteps := [.calculateStationarySector] },
   { claim := .stationaryResult, expectedSteps := stationaryResultDependencySteps },
   { claim := .complexSetup, expectedSteps := complexSetupDependencySteps },
   { claim := .complexCalculation, expectedSteps := [.interpretComplexFrequencies] },
   { claim := .complexResult, expectedSteps := complexResultDependencySteps },
   { claim := .completenessSetup, expectedSteps := completenessSetupDependencySteps },
   { claim := .oddCompletenessInput, expectedSteps := [.importOddCompleteness] },
   { claim := .evenCompletenessGap, expectedSteps := [.retainEvenCompletenessGap] },
   { claim := .completenessResult, expectedSteps := completenessResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .kruskalSetup, expectedStatuses := [.importedResult] },
   { claim := .kruskalCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .kruskalResult, expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .oddHigherSetup, expectedStatuses := [.logicalRule, .paperDerivation, .importedResult] },
   { claim := .oddHigherCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .oddHigherResult, expectedStatuses := [.paperDerivation, .logicalRule, .importedResult] },
   { claim := .oddDipoleSetup, expectedStatuses := [.logicalRule, .paperDerivation, .importedResult] },
   { claim := .oddDipoleCalculation, expectedStatuses := [.importedResult] },
   { claim := .oddDipoleResult, expectedStatuses := [.paperDerivation, .logicalRule, .importedResult] },
   { claim := .evenSetup, expectedStatuses := [.logicalRule, .paperDerivation, .importedResult] },
   { claim := .evenCalculation, expectedStatuses := [.deferredCalculation] },
   { claim := .evenResult, expectedStatuses := [.paperDerivation, .logicalRule, .importedResult, .deferredCalculation] },
   { claim := .realPacketSetup, expectedStatuses := [.logicalRule, .paperDerivation, .importedResult, .deferredCalculation] },
   { claim := .realPacketCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .realPacketResult, expectedStatuses := [.paperDerivation, .logicalRule, .importedResult, .deferredCalculation] },
   { claim := .stationarySetup, expectedStatuses := [.logicalRule, .paperDerivation, .importedResult] },
   { claim := .stationaryCalculation, expectedStatuses := [.interpretiveInference] },
   { claim := .stationaryResult, expectedStatuses := [.paperDerivation, .logicalRule, .importedResult, .interpretiveInference] },
   { claim := .complexSetup, expectedStatuses := [.physicalPrinciple, .paperDerivation, .logicalRule, .importedResult,
     .deferredCalculation] },
   { claim := .complexCalculation, expectedStatuses := [.interpretiveInference] },
   { claim := .complexResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .logicalRule, .importedResult,
     .deferredCalculation, .interpretiveInference] },
   { claim := .completenessSetup, expectedStatuses := [.logicalRule, .paperDerivation, .importedResult, .deferredCalculation,
     .interpretiveInference, .physicalPrinciple] },
   { claim := .oddCompletenessInput, expectedStatuses := [.importedResult] },
   { claim := .evenCompletenessGap, expectedStatuses := [.openObligation] },
   { claim := .completenessResult, expectedStatuses := [.logicalRule, .paperDerivation, .importedResult, .deferredCalculation,
     .interpretiveInference, .physicalPrinciple, .openObligation] },
   { claim := .completeResult, expectedStatuses := [.logicalRule, .paperDerivation, .importedResult, .deferredCalculation,
     .interpretiveInference, .physicalPrinciple, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .kruskalProblem, expectedRoutes := [] },
   { route := .oddHigherModeStability, expectedRoutes := [.kruskalProblem] },
   { route := .oddDipoleGaugeRemoval, expectedRoutes := [.kruskalProblem] },
   { route := .evenModeStability, expectedRoutes := [.kruskalProblem] },
   { route := .realFrequencyWavePackets, expectedRoutes := [.oddHigherModeStability, .evenModeStability] },
   { route := .stationarySector, expectedRoutes := [.kruskalProblem] },
   { route := .complexFrequencyInterpretation, expectedRoutes := [.realFrequencyWavePackets] },
   { route := .completenessScope, expectedRoutes := [.oddHigherModeStability, .oddDipoleGaugeRemoval, .evenModeStability,
     .realFrequencyWavePackets, .stationarySector, .complexFrequencyInterpretation] },
   { route := .completeAssessment, expectedRoutes := [.kruskalProblem, .oddHigherModeStability, .oddDipoleGaugeRemoval,
     .evenModeStability, .realFrequencyWavePackets, .stationarySector,
     .complexFrequencyInterpretation, .completenessScope] }]

inductive BoundaryId where
  | regularBackgroundNotRegularPerturbation
  | oddPotentialPositivityNotEvenModeExclusion
  | namedOddMasterEquationNotPrintedEquations
  | analyzedModeExclusionNotEvenCompleteness
  | linearWavePacketsNotNonlinearStability
  | positiveMassNotExteriorRadius
  | exteriorRadiusNotHigherOddAngularMode
  | higherOddAngularModeNotPositiveImaginaryGrowth
  | imaginaryGrowthNotPrintedTortoiseCoordinate
  | printedTortoiseNotOddMasterNormalization
  | oddMasterNormalizationNotEffectivePotential
  | effectivePotentialNotOddWaveEquation
  | oddWaveEquationNotTemporalReconstruction
  | growingRadialEquationNotTemporalReconstruction
  | outerDecayingBranchNotKruskalRegularity
  | outerDecayNotGrowingHorizonBranch
  | boundedKruskalBackgroundNotRegularForcedBranch
  | oddDipoleAngularModeNotGaugeRemoval
  | dipoleGaugeRemovalNotErasedStationaryRotation
  | stationaryDipoleRotationNotHigherStationaryMode
  | negativeImaginaryFrequencyNotOutgoingInfinity
  | outgoingInfinityNotIncomingHorizon
  | lowerHalfPlaneResonanceNotUpperHalfPlanePoleFreedom
  | oddSturmLiouvilleCompletenessNotEvenCompleteness
  | dampedResonanceNotNonlinearStability
deriving DecidableEq, Repr

noncomputable def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .regularBackgroundNotRegularPerturbation =>
      PaperFidelity.Separates
        (HasRegularKruskalBackgroundAt regularBackgroundWithDivergentPerturbation)
        (HasRegularTransformedPerturbationAt regularBackgroundWithDivergentPerturbation)
  | .oddPotentialPositivityNotEvenModeExclusion =>
      PaperFidelity.Separates
        (HasPositiveOddPotentialAt positiveOddPotentialWithEvenGrowingMode)
        (ExcludesEveryEvenGrowingModeAt positiveOddPotentialWithEvenGrowingMode)
  | .namedOddMasterEquationNotPrintedEquations =>
      PaperFidelity.Separates
        (hasNamedOddMasterEquation wrongPrintedOddMasterEquationModel)
        (realizesPrintedOddMasterEquations wrongPrintedOddMasterEquationModel)
  | .analyzedModeExclusionNotEvenCompleteness =>
      PaperFidelity.Separates
        (HasOnlyNonGrowingAnalyzedModesAt nonGrowingModesWithoutEvenCompleteness)
        (HasCompleteEvenModeExpansionAt nonGrowingModesWithoutEvenCompleteness)
  | .linearWavePacketsNotNonlinearStability =>
      PaperFidelity.Separates
        (HasRegularLinearWavePacketsAt regularPacketsWithNonlinearDeparture)
        (HasNonlinearStabilityAt regularPacketsWithNonlinearDeparture)
  | .positiveMassNotExteriorRadius =>
      PaperFidelity.Separates
        (HasPositiveSchwarzschildMassAt positiveMassAtNonExteriorRadius)
        (HasExteriorSchwarzschildRadiusAt positiveMassAtNonExteriorRadius)
  | .exteriorRadiusNotHigherOddAngularMode =>
      PaperFidelity.Separates
        (HasExteriorSchwarzschildRadiusAt exteriorRadiusWithOddDipole)
        (HasHigherOddAngularModeAt exteriorRadiusWithOddDipole)
  | .higherOddAngularModeNotPositiveImaginaryGrowth =>
      PaperFidelity.Separates
        (HasHigherOddAngularModeAt higherOddModeWithoutImaginaryGrowth)
        (HasPositiveImaginaryGrowthAt higherOddModeWithoutImaginaryGrowth)
  | .imaginaryGrowthNotPrintedTortoiseCoordinate =>
      PaperFidelity.Separates
        (HasPositiveImaginaryGrowthAt imaginaryGrowthWithIncorrectTortoise)
        (HasPrintedTortoiseCoordinateAt imaginaryGrowthWithIncorrectTortoise)
  | .printedTortoiseNotOddMasterNormalization =>
      PaperFidelity.Separates
        (HasPrintedTortoiseCoordinateAt
          printedTortoiseWithIncorrectMasterAmplitude)
        (HasPrintedOddMasterAmplitudeAt
          printedTortoiseWithIncorrectMasterAmplitude)
  | .oddMasterNormalizationNotEffectivePotential =>
      PaperFidelity.Separates
        (HasPrintedOddMasterAmplitudeAt
          normalizedMasterWithIncorrectEffectivePotential)
        (HasPrintedOddEffectivePotentialAt
          normalizedMasterWithIncorrectEffectivePotential)
  | .effectivePotentialNotOddWaveEquation =>
      PaperFidelity.Separates
        (HasPrintedOddEffectivePotentialAt
          printedPotentialWithoutOddWaveEquation)
        (HasPrintedOddWaveEquationAt printedPotentialWithoutOddWaveEquation)
  | .oddWaveEquationNotTemporalReconstruction =>
      PaperFidelity.Separates
        (HasPrintedOddWaveEquationAt
          oddWaveEquationWithoutTemporalReconstruction)
        (HasPrintedTemporalReconstructionAt
          oddWaveEquationWithoutTemporalReconstruction)
  | .growingRadialEquationNotTemporalReconstruction =>
      PaperFidelity.Separates
        (HasPrintedGrowingRadialEquationAt
          oddWaveEquationWithoutTemporalReconstruction)
        (HasPrintedTemporalReconstructionAt
          oddWaveEquationWithoutTemporalReconstruction)
  | .outerDecayingBranchNotKruskalRegularity =>
      PaperFidelity.Separates
        (HasOuterDecayingOddBranchAt physicalOddHorizonGrowingBranch)
        (HasRegularKruskalBranchPerturbationAt
          physicalOddHorizonGrowingBranch)
  | .outerDecayNotGrowingHorizonBranch =>
      PaperFidelity.Separates
        (HasOuterDecayingOddBranchAt outerDecayWithoutGrowingHorizonBranch)
        (HasGrowingHorizonBranchAt outerDecayWithoutGrowingHorizonBranch)
  | .boundedKruskalBackgroundNotRegularForcedBranch =>
      PaperFidelity.Separates
        (HasBoundedKruskalBranchBackgroundAt physicalOddHorizonGrowingBranch)
        (HasRegularKruskalBranchPerturbationAt
          physicalOddHorizonGrowingBranch)
  | .oddDipoleAngularModeNotGaugeRemoval =>
      PaperFidelity.Separates
        (HasOddDipoleAngularModeAt oddDipoleWithoutGaugeRemoval)
        (HasNonstationaryDipoleGaugeRemovalAt oddDipoleWithoutGaugeRemoval)
  | .dipoleGaugeRemovalNotErasedStationaryRotation =>
      PaperFidelity.Separates
        (HasNonstationaryDipoleGaugeRemovalAt
          physicalOddDipoleGaugeAndStationaryRotation)
        (HasErasedStationaryRotationAt
          physicalOddDipoleGaugeAndStationaryRotation)
  | .stationaryDipoleRotationNotHigherStationaryMode =>
      PaperFidelity.Separates
        (HasStationaryRotationalDipoleAt
          physicalOddDipoleGaugeAndStationaryRotation)
        (HasHigherStationaryOddModeAt
          physicalOddDipoleGaugeAndStationaryRotation)
  | .negativeImaginaryFrequencyNotOutgoingInfinity =>
      PaperFidelity.Separates
        (HasNegativeFrequencyImaginaryPartAt
          dampingWithoutOutgoingInfinityBoundary)
        (HasOutgoingInfinityBoundaryAt
          dampingWithoutOutgoingInfinityBoundary)
  | .outgoingInfinityNotIncomingHorizon =>
      PaperFidelity.Separates
        (HasOutgoingInfinityBoundaryAt
          outgoingInfinityWithoutIncomingHorizonBoundary)
        (HasIncomingHorizonBoundaryAt
          outgoingInfinityWithoutIncomingHorizonBoundary)
  | .lowerHalfPlaneResonanceNotUpperHalfPlanePoleFreedom =>
      PaperFidelity.Separates
        (HasLowerHalfPlaneResonancePoleAt lowerResonanceWithUpperHalfPlanePole)
        (HasUpperHalfPlanePoleFreedomAt lowerResonanceWithUpperHalfPlanePole)
  | .oddSturmLiouvilleCompletenessNotEvenCompleteness =>
      PaperFidelity.Separates
        (HasCompleteOddExpansionAt
          physicalDampedResonanceWithOpenEvenCompleteness)
        (HasCompleteEvenExpansionAt
          physicalDampedResonanceWithOpenEvenCompleteness)
  | .dampedResonanceNotNonlinearStability =>
      PaperFidelity.Separates
        (HasLowerHalfPlaneResonancePoleAt
          physicalDampedResonanceWithOpenEvenCompleteness)
        (HasNonlinearStabilityClaimAt
          physicalDampedResonanceWithOpenEvenCompleteness)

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
  | regularBackgroundNotRegularPerturbation =>
      exact a_regular_background_does_not_make_the_perturbation_regular
  | oddPotentialPositivityNotEvenModeExclusion =>
      exact odd_potential_positivity_does_not_supply_even_mode_stability
  | namedOddMasterEquationNotPrintedEquations =>
      exact named_odd_master_equation_does_not_supply_printed_formulas
  | analyzedModeExclusionNotEvenCompleteness =>
      exact mode_by_mode_exclusion_does_not_supply_even_completeness
  | linearWavePacketsNotNonlinearStability =>
      exact regular_linear_wave_packets_do_not_prove_nonlinear_stability
  | positiveMassNotExteriorRadius =>
      exact positive_mass_does_not_select_an_exterior_schwarzschild_radius
  | exteriorRadiusNotHigherOddAngularMode =>
      exact an_exterior_radius_does_not_select_a_higher_odd_angular_mode
  | higherOddAngularModeNotPositiveImaginaryGrowth =>
      exact a_higher_odd_mode_does_not_supply_positive_imaginary_growth
  | imaginaryGrowthNotPrintedTortoiseCoordinate =>
      exact imaginary_growth_does_not_fix_the_printed_tortoise_coordinate
  | printedTortoiseNotOddMasterNormalization =>
      exact the_tortoise_formula_does_not_normalize_the_odd_master_variable
  | oddMasterNormalizationNotEffectivePotential =>
      exact master_normalization_does_not_calculate_the_effective_potential
  | effectivePotentialNotOddWaveEquation =>
      exact the_printed_effective_potential_does_not_supply_the_odd_wave_equation
  | oddWaveEquationNotTemporalReconstruction =>
      exact the_odd_wave_equation_does_not_reconstruct_the_temporal_metric_mode
  | growingRadialEquationNotTemporalReconstruction =>
      exact the_growing_radial_equation_does_not_reconstruct_the_temporal_mode
  | outerDecayingBranchNotKruskalRegularity =>
      exact the_outer_decaying_odd_branch_does_not_remain_kruskal_regular
  | outerDecayNotGrowingHorizonBranch =>
      exact outer_decay_does_not_alone_force_the_growing_horizon_branch
  | boundedKruskalBackgroundNotRegularForcedBranch =>
      exact a_bounded_kruskal_background_does_not_regularize_the_forced_branch
  | oddDipoleAngularModeNotGaugeRemoval =>
      exact angular_momentum_one_does_not_remove_the_nonstationary_dipole
  | dipoleGaugeRemovalNotErasedStationaryRotation =>
      exact nonstationary_gauge_removal_does_not_erase_stationary_source_rotation
  | stationaryDipoleRotationNotHigherStationaryMode =>
      exact stationary_dipole_rotation_does_not_supply_a_higher_stationary_mode
  | negativeImaginaryFrequencyNotOutgoingInfinity =>
      exact negative_frequency_imaginary_part_does_not_impose_outgoing_radiation
  | outgoingInfinityNotIncomingHorizon =>
      exact outgoing_infinity_radiation_does_not_impose_the_ingoing_horizon_branch
  | lowerHalfPlaneResonanceNotUpperHalfPlanePoleFreedom =>
      exact a_lower_half_plane_resonance_does_not_exclude_upper_half_plane_poles
  | oddSturmLiouvilleCompletenessNotEvenCompleteness =>
      exact odd_sturm_liouville_completeness_does_not_supply_even_completeness
  | dampedResonanceNotNonlinearStability =>
      exact a_damped_lower_half_plane_resonance_does_not_prove_nonlinear_stability

theorem fidelity_certificate
    {T : VishveshwaraTypes}
    (context : SemanticContext T)
    (kruskalProblem : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kruskalProblem)
    (oddHigherModeStability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oddHigherModeStability)
    (oddDipoleGaugeRemoval : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oddDipoleGaugeRemoval)
    (evenModeStability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .evenModeStability)
    (realFrequencyWavePackets : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .realFrequencyWavePackets)
    (stationarySector : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationarySector)
    (complexFrequencyInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .complexFrequencyInterpretation)
    (completenessScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completenessScope)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | kruskalProblem => exact kruskalProblem
  | oddHigherModeStability => exact oddHigherModeStability
  | oddDipoleGaugeRemoval => exact oddDipoleGaugeRemoval
  | evenModeStability => exact evenModeStability
  | realFrequencyWavePackets => exact realFrequencyWavePackets
  | stationarySector => exact stationarySector
  | complexFrequencyInterpretation => exact complexFrequencyInterpretation
  | completenessScope => exact completenessScope
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.Vishveshwara1970
