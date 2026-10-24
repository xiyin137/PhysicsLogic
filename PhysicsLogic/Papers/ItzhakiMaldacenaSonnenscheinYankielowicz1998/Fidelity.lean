import PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for ItzhakiMaldacenaSonnenscheinYankielowicz1998

Energy-dependent D-brane validity windows, independent bulk-description identification, supergravity curvature control, D2 decoupling, and the separate massive-escape and Hawking-radiation inputs to D6 nondecoupling remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels

def d2SetupDependencySteps : List StepId :=
  [.deriveD2Setup, .stateSetup, .supplyD2LocalSetup]

def d2DecouplingResultDependencySteps : List StepId :=
  [.deriveD2Decoupling, .deriveD2Setup, .stateSetup, .supplyD2LocalSetup,
   .stateD2Limit, .supplyD2DecouplingCalculation]

def nonoverlapDependencySteps : List StepId :=
  [.deriveNonoverlap, .supplyValidityWindowCalculation]

def d2ChartDependencySteps : List StepId :=
  [.deriveD2Chart, .supplyD2RegimeCalculation]

def d1ChartDependencySteps : List StepId :=
  [.deriveD1Chart, .supplyD1RegimeCalculation]

def d0ChartDependencySteps : List StepId :=
  [.deriveD0Chart, .supplyD0RegimeCalculation]

def d4ChartDependencySteps : List StepId :=
  [.deriveD4Chart, .supplyD4RegimeCalculation]

def d5ChartDependencySteps : List StepId :=
  [.deriveD5Chart, .supplyD5RegimeCalculation]

def ns5ChartDependencySteps : List StepId :=
  [.deriveNS5Chart, .supplyNS5Calculation]

def d6ChartDependencySteps : List StepId :=
  [.deriveD6Chart, .supplyD6RegimeCalculation]

def d6RadiationDependencySteps : List StepId :=
  [.deriveD6Radiation, .stateD6Escape, .supplyD6RadiationCalculation]

def d6NondecouplingDependencySteps : List StepId :=
  [.deriveD6Nondecoupling, .deriveD6Radiation, .stateD6Escape,
   .supplyD6RadiationCalculation, .stateD6Obstruction]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .setup, expectedSteps := [.stateSetup] },
   { claim := .d2Local, expectedSteps := [.supplyD2LocalSetup] },
   { claim := .d2Setup, expectedSteps := d2SetupDependencySteps },
   { claim := .d2Limit, expectedSteps := [.stateD2Limit] },
   { claim := .d2DecouplingCalculation, expectedSteps := [.supplyD2DecouplingCalculation] },
   { claim := .d2DecouplingResult, expectedSteps := d2DecouplingResultDependencySteps },
   { claim := .effectiveCoupling, expectedSteps := [.supplyEffectiveCouplingCalculation] },
   { claim := .validityWindow, expectedSteps := [.supplyValidityWindowCalculation] },
   { claim := .nonoverlap, expectedSteps := nonoverlapDependencySteps },
   { claim := .d2Calculation, expectedSteps := [.supplyD2RegimeCalculation] },
   { claim := .d2Chart, expectedSteps := d2ChartDependencySteps },
   { claim := .d1Calculation, expectedSteps := [.supplyD1RegimeCalculation] },
   { claim := .d1Chart, expectedSteps := d1ChartDependencySteps },
   { claim := .d0Calculation, expectedSteps := [.supplyD0RegimeCalculation] },
   { claim := .d0Chart, expectedSteps := d0ChartDependencySteps },
   { claim := .d4Calculation, expectedSteps := [.supplyD4RegimeCalculation] },
   { claim := .d4Chart, expectedSteps := d4ChartDependencySteps },
   { claim := .d5Calculation, expectedSteps := [.supplyD5RegimeCalculation] },
   { claim := .d5Chart, expectedSteps := d5ChartDependencySteps },
   { claim := .ns5Calculation, expectedSteps := [.supplyNS5Calculation] },
   { claim := .ns5Chart, expectedSteps := ns5ChartDependencySteps },
   { claim := .d6Calculation, expectedSteps := [.supplyD6RegimeCalculation] },
   { claim := .d6Chart, expectedSteps := d6ChartDependencySteps },
   { claim := .d6Escape, expectedSteps := [.stateD6Escape] },
   { claim := .d6RadiationCalculation, expectedSteps := [.supplyD6RadiationCalculation] },
   { claim := .d6Radiation, expectedSteps := d6RadiationDependencySteps },
   { claim := .d6Obstruction, expectedSteps := [.stateD6Obstruction] },
   { claim := .d6Nondecoupling, expectedSteps := d6NondecouplingDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .setup, expectedStatuses := [.physicalPrinciple] },
   { claim := .d2Local, expectedStatuses := [.physicalPrinciple] },
   { claim := .d2Setup, expectedStatuses := [.logicalRule, .physicalPrinciple] },
   { claim := .d2Limit, expectedStatuses := [.physicalPrinciple] },
   { claim := .d2DecouplingCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .d2DecouplingResult, expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation] },
   { claim := .effectiveCoupling, expectedStatuses := [.paperDerivation] },
   { claim := .validityWindow, expectedStatuses := [.controlledApproximation] },
   { claim := .nonoverlap, expectedStatuses := [.logicalRule, .controlledApproximation] },
   { claim := .d2Calculation, expectedStatuses := [.paperDerivation] },
   { claim := .d2Chart, expectedStatuses := [.logicalRule, .paperDerivation] },
   { claim := .d1Calculation, expectedStatuses := [.paperDerivation] },
   { claim := .d1Chart, expectedStatuses := [.logicalRule, .paperDerivation] },
   { claim := .d0Calculation, expectedStatuses := [.paperDerivation] },
   { claim := .d0Chart, expectedStatuses := [.logicalRule, .paperDerivation] },
   { claim := .d4Calculation, expectedStatuses := [.paperDerivation] },
   { claim := .d4Chart, expectedStatuses := [.logicalRule, .paperDerivation] },
   { claim := .d5Calculation, expectedStatuses := [.paperDerivation] },
   { claim := .d5Chart, expectedStatuses := [.logicalRule, .paperDerivation] },
   { claim := .ns5Calculation, expectedStatuses := [.paperDerivation] },
   { claim := .ns5Chart, expectedStatuses := [.logicalRule, .paperDerivation] },
   { claim := .d6Calculation, expectedStatuses := [.paperDerivation] },
   { claim := .d6Chart, expectedStatuses := [.logicalRule, .paperDerivation] },
   { claim := .d6Escape, expectedStatuses := [.paperDerivation] },
   { claim := .d6RadiationCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .d6Radiation, expectedStatuses := [.logicalRule, .paperDerivation] },
   { claim := .d6Obstruction, expectedStatuses := [.physicalPrinciple] },
   { claim := .d6Nondecoupling, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .d2WorldvolumeDecoupling, expectedRoutes := [] },
   { route := .generalValidity, expectedRoutes := [] },
   { route := .d2Flow, expectedRoutes := [] },
   { route := .d1Flow, expectedRoutes := [] },
   { route := .d0Flow, expectedRoutes := [] },
   { route := .d4Flow, expectedRoutes := [] },
   { route := .fivebraneFlows, expectedRoutes := [] },
   { route := .d6Nondecoupling, expectedRoutes := [] }]

inductive BoundaryId where
  | weakCouplingNotDescriptionIdentification
  | perturbativeCouplingNotCurvatureControl
  | massiveEscapeNotThermalRadiation
  | positiveRankCouplingNotPrintedUpperBound
  | rankOneThresholdsNotInhabitedD2Window
  | weakDilatonNotCurvatureControl
  | smallCurvatureNotWeakDilaton
  | upperWindowEndpointNotControlledRegion
  | unitCouplingEndpointNotSupergravityRegion
  | fixedScalesNotVanishingStringScale
  | zeroStringScaleNotPositiveStringScale
  | escapingModeNotInfiniteThroat
  | infiniteThroatNotAboveThresholdMode
  | flatALEGeometryNotClosedWorldvolume
  | flatCurvatureNotOrbifoldIdentification
  | positiveFluxNotMassiveGeodesic
  | positiveTemperatureNotHawkingFlux
  | hawkingFluxNotWorldvolumeEnergyBridge
  | positiveTemperatureNotPrintedHorizonRadius
  | d2DecouplingNotD6Decoupling
  | d6NondecouplingNotD2Nondecoupling
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .weakCouplingNotDescriptionIdentification =>
      PaperFidelity.Separates
        (weakCouplingWithoutSupergravityIdentification.HasWeakEffectiveCoupling)
        (weakCouplingWithoutSupergravityIdentification.HasIdentifiedSupergravityDescription)
  | .perturbativeCouplingNotCurvatureControl =>
      PaperFidelity.Separates
        (weakCouplingWithoutSupergravityIdentification.HasWeakEffectiveCoupling)
        (weakCouplingWithoutSupergravityIdentification.HasControlledSupergravityCurvature)
  | .massiveEscapeNotThermalRadiation =>
      PaperFidelity.Separates
        (massiveEscapeWithoutThermalEmission.HasMassiveEscape)
        (massiveEscapeWithoutThermalEmission.HasHawkingRadiation)
  | .positiveRankCouplingNotPrintedUpperBound =>
      PaperFidelity.Separates
        (HasPositiveRankCouplingAndEnergy wrongD6UpperBound)
        (wrongD6UpperBound.RetainsPrintedEffectiveCouplingCurvatureAndDilaton)
  | .rankOneThresholdsNotInhabitedD2Window =>
      PaperFidelity.Separates
        rankOneD2Regime.HasPrintedD2Thresholds
        rankOneD2Regime.HasInhabitedIIAWindow
  | .weakDilatonNotCurvatureControl =>
      PaperFidelity.Separates
        weakDilatonLargeCurvature.HasSmallLocalStringCoupling
        weakDilatonLargeCurvature.HasSmallStringCurvature
  | .smallCurvatureNotWeakDilaton =>
      PaperFidelity.Separates
        strongCouplingAtD6UpperBoundary.HasSmallStringCurvature
        strongCouplingAtD6UpperBoundary.HasSmallLocalStringCoupling
  | .upperWindowEndpointNotControlledRegion =>
      PaperFidelity.Separates
        strongCouplingAtD6UpperBoundary.HasSmallStringCurvature
        strongCouplingAtD6UpperBoundary.IsInsidePrintedTypeIIWindow
  | .unitCouplingEndpointNotSupergravityRegion =>
      PaperFidelity.Separates
        (HasPositiveRankCouplingAndEnergy unitCouplingAtD6LowerBoundary)
        unitCouplingAtD6LowerBoundary.IsInsidePrintedTypeIIWindow
  | .fixedScalesNotVanishingStringScale =>
      PaperFidelity.Separates
        (fixedScalesWithoutStringLimit.PositiveStringScale ∧
          fixedScalesWithoutStringLimit.FixedRadialEnergyScale ∧
            fixedScalesWithoutStringLimit.FixedFieldTheoryEnergy)
        fixedScalesWithoutStringLimit.AlphaPrimeTendsToZero
  | .zeroStringScaleNotPositiveStringScale =>
      PaperFidelity.Separates
        collapsedStringScaleProfile.AlphaPrimeTendsToZero
        collapsedStringScaleProfile.PositiveStringScale
  | .escapingModeNotInfiniteThroat =>
      PaperFidelity.Separates
        (HasEscapingModeAndSmallThroatCurvature finiteLengthThroat)
        finiteLengthThroat.RetainsPrintedInfiniteThroat
  | .infiniteThroatNotAboveThresholdMode =>
      PaperFidelity.Separates
        (HasUnboundedThroatLength trappedModeInInfiniteThroat)
        (HasAboveThresholdEscapingMode trappedModeInInfiniteThroat)
  | .flatALEGeometryNotClosedWorldvolume =>
      PaperFidelity.Separates
        (HasFlatALEOrbifold D6AsymptoticGeometryReadout.physicalD6ALEGeometry)
        (HasClosedWorldvolumeEnergy
          D6AsymptoticGeometryReadout.physicalD6ALEGeometry)
  | .flatCurvatureNotOrbifoldIdentification =>
      PaperFidelity.Separates
        (wrongD6OrbifoldPeriod.riemannCurvatureValue = 0)
        wrongD6OrbifoldPeriod.RetainsPrintedALEGeometryAndMassiveEscape
  | .positiveFluxNotMassiveGeodesic =>
      PaperFidelity.Separates
        (0 < masslessEscapeOnly.asymptoticEscapeFluxValue)
        masslessEscapeOnly.RetainsPrintedALEGeometryAndMassiveEscape
  | .positiveTemperatureNotHawkingFlux =>
      PaperFidelity.Separates
        (HasPositiveHawkingTemperature positiveTemperatureWithoutEmission)
        (HasAsymptoticHawkingFlux positiveTemperatureWithoutEmission)
  | .hawkingFluxNotWorldvolumeEnergyBridge =>
      PaperFidelity.Separates
        (HasAsymptoticHawkingFlux emissionWithoutWorldvolumeLeakage)
        (HawkingFluxAccountsForWorldvolumeLeakage
          emissionWithoutWorldvolumeLeakage)
  | .positiveTemperatureNotPrintedHorizonRadius =>
      PaperFidelity.Separates
        (HasPositiveHawkingTemperature wrongNonextremalHorizonRadius)
        (wrongNonextremalHorizonRadius
          |>.RetainsPrintedNonextremalHorizonTemperatureAndFlux)
  | .d2DecouplingNotD6Decoupling =>
      PaperFidelity.Separates
        d2DecoupledD6Radiating.HasDecoupledD2Sectors
        d2DecoupledD6Radiating.HasDecoupledD6Sectors
  | .d6NondecouplingNotD2Nondecoupling =>
      PaperFidelity.Separates
        (¬d2DecoupledD6Radiating.HasDecoupledD6Sectors)
        (¬d2DecoupledD6Radiating.HasDecoupledD2Sectors)

set_option maxRecDepth 3000000 in
set_option maxHeartbeats 2500000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | weakCouplingNotDescriptionIdentification =>
      exact weak_effective_coupling_does_not_by_itself_identify_a_description
  | perturbativeCouplingNotCurvatureControl =>
      exact perturbative_reliability_does_not_supply_supergravity_reliability
  | massiveEscapeNotThermalRadiation =>
      exact massive_escape_does_not_logically_supply_hawking_radiation
  | positiveRankCouplingNotPrintedUpperBound =>
      exact positive_large_rank_and_coupling_do_not_supply_the_printed_upper_bound
  | rankOneThresholdsNotInhabitedD2Window =>
      exact printed_d2_thresholds_at_rank_one_do_not_supply_a_supergravity_region
  | weakDilatonNotCurvatureControl =>
      exact a_small_local_string_coupling_does_not_control_string_curvature
  | smallCurvatureNotWeakDilaton =>
      exact small_string_curvature_does_not_control_the_local_dilaton
  | upperWindowEndpointNotControlledRegion =>
      exact the_printed_upper_window_endpoint_is_not_a_controlled_type_ii_region
  | unitCouplingEndpointNotSupergravityRegion =>
      exact the_unit_effective_coupling_endpoint_is_not_a_type_ii_region
  | fixedScalesNotVanishingStringScale =>
      have witness :=
        fixed_radial_and_field_theory_scales_do_not_imply_alpha_prime_limit
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | zeroStringScaleNotPositiveStringScale =>
      exact a_zero_string_scale_limit_does_not_supply_positive_string_scales
  | escapingModeNotInfiniteThroat =>
      exact an_escaping_mode_and_small_curvature_do_not_make_the_throat_infinite
  | infiniteThroatNotAboveThresholdMode =>
      exact an_infinite_ns5_throat_does_not_make_every_mode_energetic_enough_to_escape
  | flatALEGeometryNotClosedWorldvolume =>
      exact flat_ale_curvature_does_not_supply_a_decoupled_d6_worldvolume
  | flatCurvatureNotOrbifoldIdentification =>
      exact flat_asymptotic_curvature_does_not_supply_the_ale_identification
  | positiveFluxNotMassiveGeodesic =>
      exact positive_asymptotic_flux_does_not_supply_an_escaping_massive_geodesic
  | positiveTemperatureNotHawkingFlux =>
      exact a_positive_hawking_temperature_does_not_supply_bulk_emission
  | hawkingFluxNotWorldvolumeEnergyBridge =>
      exact asymptotic_emission_requires_a_separate_worldvolume_energy_bridge
  | positiveTemperatureNotPrintedHorizonRadius =>
      exact a_positive_temperature_does_not_supply_the_printed_horizon_radius
  | d2DecouplingNotD6Decoupling =>
      exact decoupled_d2_worldvolume_does_not_imply_decoupled_d6_worldvolume
  | d6NondecouplingNotD2Nondecoupling =>
      have witness :=
        nondecoupled_d6_bulk_does_not_destroy_the_d2_worldvolume_limit
      exact ⟨witness.1, fun contradiction => contradiction witness.2⟩

theorem fidelity_certificate
    (context : SemanticContext)
    (d2WorldvolumeDecoupling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d2WorldvolumeDecoupling)
    (generalValidity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalValidity)
    (d2Flow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d2Flow)
    (d1Flow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d1Flow)
    (d0Flow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d0Flow)
    (d4Flow : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d4Flow)
    (fivebraneFlows : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fivebraneFlows)
    (d6Nondecoupling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .d6Nondecoupling)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | d2WorldvolumeDecoupling => exact d2WorldvolumeDecoupling
  | generalValidity => exact generalValidity
  | d2Flow => exact d2Flow
  | d1Flow => exact d1Flow
  | d0Flow => exact d0Flow
  | d4Flow => exact d4Flow
  | fivebraneFlows => exact fivebraneFlows
  | d6Nondecoupling => exact d6Nondecoupling

end Fidelity

end PhysicsLogic.Papers.ItzhakiMaldacenaSonnenscheinYankielowicz1998
