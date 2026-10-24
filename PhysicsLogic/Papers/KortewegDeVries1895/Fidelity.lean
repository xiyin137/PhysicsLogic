import PhysicsLogic.Papers.KortewegDeVries1895.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Korteweg-de Vries 1895

The reviewed ledgers retain the original long-wave approximation, printed
deformation equation and solitary profile, independently calculated periodic
family and kinematics, nonstationary deformation, and explicitly qualified
higher-order stationary support.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KortewegDeVries1895

open PhysicsLogic.Logic

namespace Fidelity

def longWaveSetupDependencySteps : List StepId :=
  [.assembleLongWaveSetup, .statePhysicalFluid, .adoptApproximationSeries]

def deformationEquationFormulaDependencySteps : List StepId :=
  [.retainDeformationEquationFormula, .assembleLongWaveSetup,
    .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation]

def deformationEquationResultDependencySteps : List StepId :=
  [.deriveDeformationEquation, .assembleLongWaveSetup,
    .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation]

def positiveSolitaryProfileFormulaDependencySteps : List StepId :=
  [.retainPositiveSolitaryProfileFormula, .deriveDeformationEquation,
    .assembleLongWaveSetup, .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation,
    .supplyStationarySolitaryWaveCalculation]

def negativeCapillaryProfileFormulaDependencySteps : List StepId :=
  [.retainNegativeCapillarySolitaryProfileFormula,
    .deriveDeformationEquation, .assembleLongWaveSetup,
    .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation,
    .supplyStationarySolitaryWaveCalculation]

def capillaryCriticalDepthFormulaDependencySteps : List StepId :=
  [.retainCapillaryCriticalDepthOrdering,
    .deriveDeformationEquation, .assembleLongWaveSetup,
    .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation,
    .supplyStationarySolitaryWaveCalculation]

def stationarySolitaryWaveDependencySteps : List StepId :=
  [.deriveStationarySolitaryWaves, .deriveDeformationEquation,
    .assembleLongWaveSetup, .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation,
    .supplyStationarySolitaryWaveCalculation]

def periodicCnoidalFamilyDependencySteps : List StepId :=
  [.deriveCnoidalFamily, .deriveStationarySolitaryWaves,
    .deriveDeformationEquation, .assembleLongWaveSetup,
    .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation,
    .supplyStationarySolitaryWaveCalculation,
    .supplyCnoidalFamilyCalculation]

def stationaryFluidKinematicsDependencySteps : List StepId :=
  [.deriveStationaryKinematics, .deriveCnoidalFamily,
    .deriveStationarySolitaryWaves, .deriveDeformationEquation,
    .assembleLongWaveSetup, .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation,
    .supplyStationarySolitaryWaveCalculation,
    .supplyCnoidalFamilyCalculation,
    .supplyStationaryKinematicsCalculation]

def nonstationaryProfileDeformationDependencySteps : List StepId :=
  [.deriveNonstationaryDeformation, .deriveDeformationEquation,
    .assembleLongWaveSetup, .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation,
    .supplyNonstationaryDeformationCalculation]

def convergenceQualificationDependencySteps : List StepId :=
  [.retainConvergenceScope]

def qualifiedHigherOrderStationarityDependencySteps : List StepId :=
  [.deriveQualifiedHigherOrderResult, .deriveStationarySolitaryWaves,
    .deriveDeformationEquation, .assembleLongWaveSetup,
    .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation,
    .supplyStationarySolitaryWaveCalculation,
    .supplyHigherOrderStationaryCalculation, .retainConvergenceScope]

def completeScopedLongWaveDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveDeformationEquation,
    .assembleLongWaveSetup, .statePhysicalFluid, .adoptApproximationSeries,
    .supplyDeformationEquationCalculation,
    .deriveStationarySolitaryWaves,
    .supplyStationarySolitaryWaveCalculation, .deriveCnoidalFamily,
    .supplyCnoidalFamilyCalculation, .deriveStationaryKinematics,
    .supplyStationaryKinematicsCalculation,
    .deriveNonstationaryDeformation,
    .supplyNonstationaryDeformationCalculation,
    .deriveQualifiedHigherOrderResult,
    .supplyHigherOrderStationaryCalculation, .retainConvergenceScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .longWaveSetup,
     expectedSteps := longWaveSetupDependencySteps },
   { claim := .equationFormula,
     expectedSteps := deformationEquationFormulaDependencySteps },
   { claim := .equationResult,
     expectedSteps := deformationEquationResultDependencySteps },
   { claim := .stationaryFormula,
     expectedSteps := positiveSolitaryProfileFormulaDependencySteps },
   { claim := .negativeStationaryFormula,
     expectedSteps := negativeCapillaryProfileFormulaDependencySteps },
   { claim := .criticalDepthFormula,
     expectedSteps := capillaryCriticalDepthFormulaDependencySteps },
   { claim := .stationaryResult,
     expectedSteps := stationarySolitaryWaveDependencySteps },
   { claim := .cnoidalResult,
     expectedSteps := periodicCnoidalFamilyDependencySteps },
   { claim := .kinematicsResult,
     expectedSteps := stationaryFluidKinematicsDependencySteps },
   { claim := .deformationResult,
     expectedSteps := nonstationaryProfileDeformationDependencySteps },
   { claim := .convergenceScope,
     expectedSteps := convergenceQualificationDependencySteps },
   { claim := .higherOrderResult,
     expectedSteps := qualifiedHigherOrderStationarityDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedLongWaveDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .longWaveSetup,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .equationFormula,
     expectedStatuses := [.controlledApproximation, .logicalRule,
       .physicalPrinciple] },
   { claim := .equationResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .stationaryFormula,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .negativeStationaryFormula,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .criticalDepthFormula,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .stationaryResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .cnoidalResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .kinematicsResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .deformationResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .convergenceScope,
     expectedStatuses := [.openObligation] },
   { claim := .higherOrderResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation, .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .longWaveSetup, expectedRoutes := [] },
   { route := .deformationEquation, expectedRoutes := [.longWaveSetup] },
   { route := .stationarySolitaryWaves,
     expectedRoutes := [.deformationEquation] },
   { route := .cnoidalFamily,
     expectedRoutes := [.stationarySolitaryWaves] },
   { route := .stationaryKinematics,
     expectedRoutes := [.cnoidalFamily] },
   { route := .nonstationaryDeformation,
     expectedRoutes := [.deformationEquation] },
   { route := .higherOrderStationarity,
     expectedRoutes := [.stationarySolitaryWaves] },
   { route := .completeScopedResult,
     expectedRoutes := [.deformationEquation, .stationarySolitaryWaves,
       .cnoidalFamily, .stationaryKinematics, .nonstationaryDeformation,
       .higherOrderStationarity] }]

inductive BoundaryId where
  | namedOutputsNotPrintedDeformationEquations
  | namedOutputsNotPrintedPositiveSolitaryProfile
  | positiveProfileNotNegativeCapillaryProfile
  | negativeDispersionNotNegativeProfileShape
  | negativeDispersionNotPrintedNegativeWidth
  | erasedSurfaceTensionNotNegativeSourceCoefficient
  | negativeLabelAtPositiveDepthNotSourceCoefficient
  | criticalDepthNotPositiveSolitaryProfile
  | criticalDepthNotNegativeSolitaryProfile
  | sharedElevationSignNotCriticalDepth
  | sharedDepressionSignNotCriticalDepth
  | sharedDepressionSignNotCorrectDepthRegime
  | sharedDepressionLabelNotActualProfile
  | sharedDepressionSignNotCorrectWidth
  | longWaveAssumptionsNotDeformationCalculation
  | localizedSolitaryPulseNotPeriodicCnoidalFamily
  | finiteOrderStationarityNotAnalyticConvergence
  | oneStationaryProfileNotAllProfileStationarity
deriving DecidableEq, Repr

open LongWaveFormulaReadout.Countermodels
open LongWaveFramework.Countermodels
open CapillaryPolarityReadout.Countermodels
open PhysicsLogic.Framework.SolitaryTravelingWaveContext.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedOutputsNotPrintedDeformationEquations =>
      PaperFidelity.Separates
        (NamedEquationAndProfileOutputsAt zeroNamedOutputs)
        (zeroNamedOutputs.EquationsTwelveAndThirteenDeformationAt)
  | .namedOutputsNotPrintedPositiveSolitaryProfile =>
      PaperFidelity.Separates
        (NamedEquationAndProfileOutputsAt zeroNamedOutputs)
        (zeroNamedOutputs.EquationSeventeenPositiveSolitaryProfileAt)
  | .positiveProfileNotNegativeCapillaryProfile =>
      PaperFidelity.Separates
        (sourceElevationBranch.PositiveSolitaryProfileAt)
        (sourceElevationBranch.NegativeCapillarySolitaryProfileAt)
  | .negativeDispersionNotNegativeProfileShape =>
      PaperFidelity.Separates
        (negativeBranchWithoutProfile.EquationThirteenDispersionAt /\
          negativeBranchWithoutProfile.dispersionCoefficient < 0)
        (negativeBranchWithoutProfile.NegativeCapillarySolitaryProfileAt)
  | .negativeDispersionNotPrintedNegativeWidth =>
      PaperFidelity.Separates
        (negativeBranchWithWrongWidth.EquationThirteenDispersionAt /\
          negativeBranchWithWrongWidth.dispersionCoefficient < 0)
        (negativeBranchWithWrongWidth.NegativeCapillarySolitaryProfileAt)
  | .erasedSurfaceTensionNotNegativeSourceCoefficient =>
      PaperFidelity.Separates
        (negativeBranchWithoutSurfaceTension.PhysicalCoefficientDomainAt /\
          negativeBranchWithoutSurfaceTension.dispersionCoefficient < 0)
        (negativeBranchWithoutSurfaceTension.EquationThirteenDispersionAt)
  | .negativeLabelAtPositiveDepthNotSourceCoefficient =>
      PaperFidelity.Separates
        (negativeBranchAtPositiveDepth.PhysicalCoefficientDomainAt /\
          negativeBranchAtPositiveDepth.dispersionCoefficient < 0)
        (negativeBranchAtPositiveDepth.EquationThirteenDispersionAt)
  | .criticalDepthNotPositiveSolitaryProfile =>
      PaperFidelity.Separates
        (criticalDepthBranch.EquationThirteenDispersionAt)
        (criticalDepthBranch.PositiveSolitaryProfileAt)
  | .criticalDepthNotNegativeSolitaryProfile =>
      PaperFidelity.Separates
        (criticalDepthBranch.EquationThirteenDispersionAt)
        (criticalDepthBranch.NegativeCapillarySolitaryProfileAt)
  | .sharedElevationSignNotCriticalDepth =>
      PaperFidelity.Separates
        (0 < physicalKortewegCriticalDepthErasedControl.capillarityDispersionCoefficientValue)
        (PhysicalKortewegPositiveElevationProfileAt
          physicalKortewegCriticalDepthErasedControl)
  | .sharedDepressionSignNotCriticalDepth =>
      PaperFidelity.Separates
        (physicalKortewegDepressionThresholdChangedControl.capillarityDispersionCoefficientValue < 0)
        (PhysicalKortewegCapillaryDepressionProfileAt
          physicalKortewegDepressionThresholdChangedControl)
  | .sharedDepressionSignNotCorrectDepthRegime =>
      PaperFidelity.Separates
        (physicalKortewegDepressionAtElevationDepthControl.signedAmplitudeValue < 0)
        (PhysicalKortewegCapillaryDepressionProfileAt
          physicalKortewegDepressionAtElevationDepthControl)
  | .sharedDepressionLabelNotActualProfile =>
      PaperFidelity.Separates
        (physicalKortewegDepressionProfileErasedControl.sechSquaredProfileRetained = true)
        (PhysicalKortewegCapillaryDepressionProfileAt
          physicalKortewegDepressionProfileErasedControl)
  | .sharedDepressionSignNotCorrectWidth =>
      PaperFidelity.Separates
        (physicalKortewegDepressionWidthChangedControl.signedAmplitudeValue < 0)
        (PhysicalKortewegCapillaryDepressionProfileAt
          physicalKortewegDepressionWidthChangedControl)
  | .longWaveAssumptionsNotDeformationCalculation =>
      PaperFidelity.Separates
        (longWaveScopeBoundaryReadout.HasLongWaveSetup)
        (longWaveScopeBoundaryReadout.HasDeformationEquation)
  | .localizedSolitaryPulseNotPeriodicCnoidalFamily =>
      PaperFidelity.Separates
        (longWaveScopeBoundaryReadout.HasLocalizedSolitaryProfile)
        (longWaveScopeBoundaryReadout.HasPeriodicCnoidalFamily)
  | .finiteOrderStationarityNotAnalyticConvergence =>
      PaperFidelity.Separates
        (longWaveScopeBoundaryReadout.HasFiniteOrderStationarySupport)
        (longWaveScopeBoundaryReadout.HasModernAnalyticConvergence)
  | .oneStationaryProfileNotAllProfileStationarity =>
      PaperFidelity.Separates
        (longWaveScopeBoundaryReadout.HasSelectedStationaryProfile)
        (longWaveScopeBoundaryReadout.HasArbitraryStationaryProfile)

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
  | namedOutputsNotPrintedDeformationEquations =>
      exact
        ⟨named_outputs_do_not_supply_equations_twelve_thirteen_and_seventeen.1,
         named_outputs_do_not_supply_equations_twelve_thirteen_and_seventeen.2.1⟩
  | namedOutputsNotPrintedPositiveSolitaryProfile =>
      exact
        ⟨named_outputs_do_not_supply_equations_twelve_thirteen_and_seventeen.1,
         named_outputs_do_not_supply_equations_twelve_thirteen_and_seventeen.2.2⟩
  | positiveProfileNotNegativeCapillaryProfile =>
      exact positive_solitary_profile_does_not_supply_negative_capillary_profile
  | negativeDispersionNotNegativeProfileShape =>
      exact
        ⟨⟨negative_dispersion_and_correct_width_do_not_supply_profile_shape.1,
           negative_dispersion_and_correct_width_do_not_supply_profile_shape.2.1⟩,
         negative_dispersion_and_correct_width_do_not_supply_profile_shape.2.2⟩
  | negativeDispersionNotPrintedNegativeWidth =>
      exact
        ⟨⟨negative_dispersion_and_profile_sign_do_not_supply_printed_width.1,
           negative_dispersion_and_profile_sign_do_not_supply_printed_width.2.1⟩,
         negative_dispersion_and_profile_sign_do_not_supply_printed_width.2.2⟩
  | erasedSurfaceTensionNotNegativeSourceCoefficient =>
      exact
        ⟨⟨negative_dispersion_label_without_surface_tension_is_not_source_physics.1,
           negative_dispersion_label_without_surface_tension_is_not_source_physics.2.1⟩,
         negative_dispersion_label_without_surface_tension_is_not_source_physics.2.2⟩
  | negativeLabelAtPositiveDepthNotSourceCoefficient =>
      exact
        ⟨⟨negative_dispersion_label_does_not_move_positive_depth_below_threshold.1,
           negative_dispersion_label_does_not_move_positive_depth_below_threshold.2.1⟩,
         negative_dispersion_label_does_not_move_positive_depth_below_threshold.2.2⟩
  | criticalDepthNotPositiveSolitaryProfile =>
      exact
        ⟨critical_depth_supports_neither_elevation_nor_depression_profile.1,
         critical_depth_supports_neither_elevation_nor_depression_profile.2.1⟩
  | criticalDepthNotNegativeSolitaryProfile =>
      exact
        ⟨critical_depth_supports_neither_elevation_nor_depression_profile.1,
         critical_depth_supports_neither_elevation_nor_depression_profile.2.2⟩
  | sharedElevationSignNotCriticalDepth =>
      refine ⟨by norm_num [physicalKortewegCriticalDepthErasedControl,
        physicalKortewegPositivePulseReadout,
        physicalKortewegCapillarityReadout], ?_⟩
      exact korteweg_critical_depth_negative_profile_and_width_are_independent.2.1
  | sharedDepressionSignNotCriticalDepth =>
      refine ⟨by norm_num [physicalKortewegDepressionThresholdChangedControl,
        physicalKortewegCapillaryDepressionReadout,
        physicalKortewegCapillarityReadout], ?_⟩
      exact
        korteweg_critical_depth_negative_profile_and_width_are_independent.2.2.2.1
  | sharedDepressionSignNotCorrectDepthRegime =>
      refine ⟨by norm_num [physicalKortewegDepressionAtElevationDepthControl,
        physicalKortewegCapillaryDepressionReadout,
        physicalKortewegCapillarityReadout], ?_⟩
      exact
        korteweg_critical_depth_negative_profile_and_width_are_independent.2.2.2.2.1
  | sharedDepressionLabelNotActualProfile =>
      refine ⟨by rfl, ?_⟩
      exact
        korteweg_critical_depth_negative_profile_and_width_are_independent.2.2.2.2.2.1
  | sharedDepressionSignNotCorrectWidth =>
      refine ⟨by norm_num [physicalKortewegDepressionWidthChangedControl,
        physicalKortewegCapillaryDepressionReadout,
        physicalKortewegCapillarityReadout], ?_⟩
      exact
        korteweg_critical_depth_negative_profile_and_width_are_independent.2.2.2.2.2.2
  | longWaveAssumptionsNotDeformationCalculation =>
      exact long_wave_assumptions_do_not_perform_the_deformation_calculation
  | localizedSolitaryPulseNotPeriodicCnoidalFamily =>
      exact a_localized_solitary_profile_does_not_supply_the_periodic_family
  | finiteOrderStationarityNotAnalyticConvergence =>
      exact higher_order_stationary_support_is_not_a_modern_convergence_theorem
  | oneStationaryProfileNotAllProfileStationarity =>
      exact one_stationary_profile_does_not_make_arbitrary_long_waves_stationary

theorem fidelity_certificate
    {T : KdV1895Types}
    (context : SemanticContext T)
    (setup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longWaveSetup)
    (equation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deformationEquation)
    (solitary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationarySolitaryWaves)
    (cnoidal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cnoidalFamily)
    (kinematics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryKinematics)
    (deformation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonstationaryDeformation)
    (higherOrder : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherOrderStationarity)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | longWaveSetup => exact setup
  | deformationEquation => exact equation
  | stationarySolitaryWaves => exact solitary
  | cnoidalFamily => exact cnoidal
  | stationaryKinematics => exact kinematics
  | nonstationaryDeformation => exact deformation
  | higherOrderStationarity => exact higherOrder
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.KortewegDeVries1895
