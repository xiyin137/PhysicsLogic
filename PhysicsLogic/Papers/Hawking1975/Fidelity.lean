import PhysicsLogic.Papers.Hawking1975.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Hawking's 1975 Radiation Argument

The reviewed argument retains collapse-dependent Bogoliubov production,
the original horizon-ray and thermal occupation formulas, observer-relative
particle content, species and rotation extensions, explicitly heuristic pair
imagery, separate local backreaction, thermodynamic compensation, and the
unresolved Planck-scale evaporation endpoint.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hawking1975

open PhysicsLogic.Logic

namespace Fidelity

def semiclassicalValidityDependencySteps : List StepId :=
  [.deriveSemiclassicalResult, .stateSemiclassicalSetup,
    .supplySemiclassicalCalculation]

def interpretedCollapseParticleCreationDependencySteps : List StepId :=
  [.interpretParticleCreation, .deriveSemiclassicalResult,
    .stateSemiclassicalSetup, .supplySemiclassicalCalculation,
    .stateCollapseSetup, .supplyBogoliubovCalculation,
    .stateParticleInterpretation]

def observerRelativeParticleContentDependencySteps : List StepId :=
  [.deriveParticleContentRelativity, .stateCollapseSetup,
    .interpretParticleCreation, .deriveSemiclassicalResult,
    .stateSemiclassicalSetup, .supplySemiclassicalCalculation,
    .supplyBogoliubovCalculation, .stateParticleInterpretation,
    .stateParticleContentInterpretation]

def printedLateTimeThermalFormulaDependencySteps : List StepId :=
  [.deriveThermalFormula, .interpretParticleCreation,
    .deriveSemiclassicalResult, .stateSemiclassicalSetup,
    .supplySemiclassicalCalculation, .stateCollapseSetup,
    .supplyBogoliubovCalculation, .stateParticleInterpretation,
    .stateThermalSetup, .supplyThermalCalculation]

def lateTimeThermalRadiationDependencySteps : List StepId :=
  [.deriveThermalResult, .interpretParticleCreation,
    .deriveSemiclassicalResult, .stateSemiclassicalSetup,
    .supplySemiclassicalCalculation, .stateCollapseSetup,
    .supplyBogoliubovCalculation, .stateParticleInterpretation,
    .stateThermalSetup, .supplyThermalCalculation,
    .deriveThermalFormula]

def spinAndMassSpeciesExtensionDependencySteps : List StepId :=
  [.deriveSpeciesResult, .deriveThermalResult,
    .interpretParticleCreation, .deriveSemiclassicalResult,
    .stateSemiclassicalSetup, .supplySemiclassicalCalculation,
    .stateCollapseSetup, .supplyBogoliubovCalculation,
    .stateParticleInterpretation, .stateThermalSetup,
    .supplyThermalCalculation, .deriveThermalFormula,
    .stateSpeciesSetup, .supplySpeciesCalculation]

def rotatingChargedBlackHoleExtensionDependencySteps : List StepId :=
  [.deriveRotationResult, .deriveThermalResult,
    .interpretParticleCreation, .deriveSemiclassicalResult,
    .stateSemiclassicalSetup, .supplySemiclassicalCalculation,
    .stateCollapseSetup, .supplyBogoliubovCalculation,
    .stateParticleInterpretation, .stateThermalSetup,
    .supplyThermalCalculation, .deriveThermalFormula,
    .stateRotationSetup, .supplyRotationCalculation]

def qualifiedHeuristicPairPictureDependencySteps : List StepId :=
  [.qualifyHeuristicPicture, .stateHeuristicPicture,
    .stateHeuristicQualification]

def renormalizedFluxBackreactionDependencySteps : List StepId :=
  [.deriveBackreactionResult, .deriveThermalResult,
    .interpretParticleCreation, .deriveSemiclassicalResult,
    .stateSemiclassicalSetup, .supplySemiclassicalCalculation,
    .stateCollapseSetup, .supplyBogoliubovCalculation,
    .stateParticleInterpretation, .stateThermalSetup,
    .supplyThermalCalculation, .deriveThermalFormula,
    .stateBackreactionSetup, .supplyBackreactionCalculation]

def quasiStationaryEvaporationDependencySteps : List StepId :=
  [.deriveEvaporationResult, .deriveBackreactionResult,
    .deriveThermalResult, .interpretParticleCreation,
    .deriveSemiclassicalResult, .stateSemiclassicalSetup,
    .supplySemiclassicalCalculation, .stateCollapseSetup,
    .supplyBogoliubovCalculation, .stateParticleInterpretation,
    .stateThermalSetup, .supplyThermalCalculation,
    .deriveThermalFormula, .stateBackreactionSetup,
    .supplyBackreactionCalculation, .stateEvaporationSetup,
    .supplyEvaporationCalculation]

def bridgedBlackHoleThermodynamicsDependencySteps : List StepId :=
  [.deriveThermodynamicResult, .deriveThermalResult,
    .interpretParticleCreation, .deriveSemiclassicalResult,
    .stateSemiclassicalSetup, .supplySemiclassicalCalculation,
    .stateCollapseSetup, .supplyBogoliubovCalculation,
    .stateParticleInterpretation, .stateThermalSetup,
    .supplyThermalCalculation, .deriveThermalFormula,
    .stateThermodynamicSetup, .interpretThermodynamics,
    .supplyThermodynamicCompensationBridge,
    .supplyThermodynamicConclusionBridge]

def unresolvedPlanckEndpointDependencySteps : List StepId :=
  [.deriveEndpointAssessment, .deriveEvaporationResult,
    .deriveBackreactionResult, .deriveThermalResult,
    .interpretParticleCreation, .deriveSemiclassicalResult,
    .stateSemiclassicalSetup, .supplySemiclassicalCalculation,
    .stateCollapseSetup, .supplyBogoliubovCalculation,
    .stateParticleInterpretation, .stateThermalSetup,
    .supplyThermalCalculation, .deriveThermalFormula,
    .stateBackreactionSetup, .supplyBackreactionCalculation,
    .stateEvaporationSetup, .supplyEvaporationCalculation,
    .stateEndpointSetup, .stateEndpointExpectation]

def completeScopedHawkingRadiationDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveSemiclassicalResult,
    .stateSemiclassicalSetup, .supplySemiclassicalCalculation,
    .interpretParticleCreation, .stateCollapseSetup,
    .supplyBogoliubovCalculation, .stateParticleInterpretation,
    .deriveParticleContentRelativity,
    .stateParticleContentInterpretation, .deriveThermalResult,
    .stateThermalSetup, .supplyThermalCalculation,
    .deriveThermalFormula, .deriveSpeciesResult, .stateSpeciesSetup,
    .supplySpeciesCalculation, .deriveRotationResult,
    .stateRotationSetup, .supplyRotationCalculation,
    .qualifyHeuristicPicture, .stateHeuristicPicture,
    .stateHeuristicQualification, .deriveBackreactionResult,
    .stateBackreactionSetup, .supplyBackreactionCalculation,
    .deriveEvaporationResult, .stateEvaporationSetup,
    .supplyEvaporationCalculation, .deriveThermodynamicResult,
    .stateThermodynamicSetup, .interpretThermodynamics,
    .supplyThermodynamicCompensationBridge,
    .supplyThermodynamicConclusionBridge, .deriveEndpointAssessment,
    .stateEndpointSetup, .stateEndpointExpectation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .semiclassicalResult,
     expectedSteps := semiclassicalValidityDependencySteps },
   { claim := .creationResult,
     expectedSteps := interpretedCollapseParticleCreationDependencySteps },
   { claim := .particleContentRelativity,
     expectedSteps := observerRelativeParticleContentDependencySteps },
   { claim := .thermalFormula,
     expectedSteps := printedLateTimeThermalFormulaDependencySteps },
   { claim := .thermalResult,
     expectedSteps := lateTimeThermalRadiationDependencySteps },
   { claim := .speciesResult,
     expectedSteps := spinAndMassSpeciesExtensionDependencySteps },
   { claim := .rotationResult,
     expectedSteps := rotatingChargedBlackHoleExtensionDependencySteps },
   { claim := .heuristicResult,
     expectedSteps := qualifiedHeuristicPairPictureDependencySteps },
   { claim := .backreactionResult,
     expectedSteps := renormalizedFluxBackreactionDependencySteps },
   { claim := .evaporationResult,
     expectedSteps := quasiStationaryEvaporationDependencySteps },
   { claim := .thermodynamicResult,
     expectedSteps := bridgedBlackHoleThermodynamicsDependencySteps },
   { claim := .endpointAssessment,
     expectedSteps := unresolvedPlanckEndpointDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedHawkingRadiationDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .semiclassicalResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation] },
   { claim := .creationResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .particleContentRelativity,
     expectedStatuses := [.interpretiveInference, .definition,
       .paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .thermalFormula,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .thermalResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .speciesResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .rotationResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple, .deferredCalculation, .definition,
       .importedResult] },
   { claim := .heuristicResult,
     expectedStatuses := [.interpretiveInference, .authorExpectation] },
   { claim := .backreactionResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .evaporationResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple, .deferredCalculation, .definition,
       .controlledApproximation] },
   { claim := .thermodynamicResult,
     expectedStatuses := [.paperDerivation, .interpretiveInference,
       .physicalPrinciple, .deferredCalculation, .definition,
       .importedResult] },
   { claim := .endpointAssessment,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple, .deferredCalculation, .definition,
       .controlledApproximation, .openObligation, .authorExpectation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
       .deferredCalculation, .interpretiveInference, .definition,
       .importedResult, .authorExpectation, .controlledApproximation,
       .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .semiclassicalValidity, expectedRoutes := [] },
   { route := .collapseBogoliubovCreation,
     expectedRoutes := [.semiclassicalValidity] },
   { route := .lateTimeThermality,
     expectedRoutes := [.collapseBogoliubovCreation] },
   { route := .spinMassExtensions,
     expectedRoutes := [.lateTimeThermality] },
   { route := .angularMomentumAndCharge,
     expectedRoutes := [.lateTimeThermality] },
   { route := .heuristicPairPicture, expectedRoutes := [] },
   { route := .renormalizedBackreaction,
     expectedRoutes := [.lateTimeThermality] },
   { route := .quasiStationaryEvaporation,
     expectedRoutes := [.renormalizedBackreaction] },
   { route := .blackHoleThermodynamics,
     expectedRoutes := [.lateTimeThermality] },
   { route := .qualifiedEndpoint,
     expectedRoutes := [.quasiStationaryEvaporation] },
   { route := .completeScopedResult,
     expectedRoutes := [.semiclassicalValidity,
       .collapseBogoliubovCreation, .lateTimeThermality,
       .spinMassExtensions, .angularMomentumAndCharge,
       .heuristicPairPicture, .renormalizedBackreaction,
       .quasiStationaryEvaporation, .blackHoleThermodynamics,
       .qualifiedEndpoint] }]

inductive BoundaryId where
  | namedHorizonRayTraceNotPrintedSourceFormulas
  | namedThermalFactorNotPrintedOccupationEquations
  | exponentialRayTraceNotLateTimeWavePacket
  | bogoliubovExpansionNotOutgoingParticleCreation
  | stationaryFinalGeometryNotCollapseMixingRoute
  | heuristicPairPictureNotThermalOccupationCalculation
  | outgoingFluxNotLocalRenormalizedStressEnergy
  | quasiStationaryEvaporationNotControlledEndpoint
  | thermalEmissionNotGeneralizedSecondLaw
deriving DecidableEq, Repr

open HorizonRayTraceFormulaReadout.Countermodels
open CollapseFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedHorizonRayTraceNotPrintedSourceFormulas =>
      PaperFidelity.Separates
        (NamedHorizonRayTraceOutputAt wrongNamedHorizonRayTraceFormulaReadout)
        (wrongNamedHorizonRayTraceFormulaReadout.SourceFormulaAt)
  | .namedThermalFactorNotPrintedOccupationEquations =>
      PaperFidelity.Separates
        (namedThermalFactorWithoutEquationsTwoTwentyEightAndTwentyNine
          wrongThermalFactorReadout)
        (retainsEquationsTwoTwentyEightAndTwentyNine
          wrongThermalFactorReadout)
  | .exponentialRayTraceNotLateTimeWavePacket =>
      PaperFidelity.Separates
        (ExponentialHorizonRayTraceAt rayTraceWithoutLatePacket)
        (LateTimeHighFrequencyWavePacketAt rayTraceWithoutLatePacket)
  | .bogoliubovExpansionNotOutgoingParticleCreation =>
      PaperFidelity.Separates
        (BogoliubovExpansionAt stationaryExpansionWithoutCreation)
        (OutgoingParticleCreationAt stationaryExpansionWithoutCreation)
  | .stationaryFinalGeometryNotCollapseMixingRoute =>
      PaperFidelity.Separates
        (StationaryFinalGeometryAt stationaryExpansionWithoutCreation)
        (CollapseMixingRouteAt stationaryExpansionWithoutCreation)
  | .heuristicPairPictureNotThermalOccupationCalculation =>
      PaperFidelity.Separates
        (HeuristicPairPictureAt pairPictureWithoutThermalCalculation)
        (ThermalOccupationCalculationAt pairPictureWithoutThermalCalculation)
  | .outgoingFluxNotLocalRenormalizedStressEnergy =>
      PaperFidelity.Separates
        (OutgoingThermalFluxAt sameOutgoingFluxWithDifferentLocalStress)
        (LocalStressEnergyFixedAt sameOutgoingFluxWithDifferentLocalStress)
  | .quasiStationaryEvaporationNotControlledEndpoint =>
      PaperFidelity.Separates
        (QuasiStationaryEvaporationAt quasiStationaryWithoutControlledEndpoint)
        (ControlledClassicalEndpointAt quasiStationaryWithoutControlledEndpoint)
  | .thermalEmissionNotGeneralizedSecondLaw =>
      PaperFidelity.Separates
        (ThermalEmissionAt thermalEmissionWithoutEntropyCompensation)
        (GeneralizedEntropyNondecreaseAt
          thermalEmissionWithoutEntropyCompensation)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedHorizonRayTraceNotPrintedSourceFormulas =>
      exact named_horizon_ray_trace_does_not_supply_printed_formulas
  | namedThermalFactorNotPrintedOccupationEquations =>
      exact
        named_thermal_factor_does_not_supply_equations_two_twenty_eight_and_twenty_nine
  | exponentialRayTraceNotLateTimeWavePacket =>
      exact exponential_horizon_ray_trace_does_not_supply_late_time_wave_packet
  | bogoliubovExpansionNotOutgoingParticleCreation =>
      exact a_bogoliubov_expansion_does_not_by_itself_establish_creation
  | stationaryFinalGeometryNotCollapseMixingRoute =>
      exact stationary_final_geometry_does_not_remove_the_collapse_route
  | heuristicPairPictureNotThermalOccupationCalculation =>
      exact the_heuristic_pair_picture_does_not_supply_the_thermal_calculation
  | outgoingFluxNotLocalRenormalizedStressEnergy =>
      exact outgoing_thermal_flux_does_not_by_itself_fix_local_stress_energy
  | quasiStationaryEvaporationNotControlledEndpoint =>
      exact quasi_stationary_evaporation_does_not_determine_the_planck_endpoint
  | thermalEmissionNotGeneralizedSecondLaw =>
      exact thermal_emission_does_not_by_itself_prove_the_generalized_second_law

theorem fidelity_certificate
    {T : HawkingTypes}
    (context : SemanticContext T)
    (semiclassical : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .semiclassicalValidity)
    (creation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .collapseBogoliubovCreation)
    (thermal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lateTimeThermality)
    (species : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinMassExtensions)
    (rotation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angularMomentumAndCharge)
    (heuristic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heuristicPairPicture)
    (backreaction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .renormalizedBackreaction)
    (evaporation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quasiStationaryEvaporation)
    (thermodynamics : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .blackHoleThermodynamics)
    (endpoint : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedEndpoint)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | semiclassicalValidity => exact semiclassical
  | collapseBogoliubovCreation => exact creation
  | lateTimeThermality => exact thermal
  | spinMassExtensions => exact species
  | angularMomentumAndCharge => exact rotation
  | heuristicPairPicture => exact heuristic
  | renormalizedBackreaction => exact backreaction
  | quasiStationaryEvaporation => exact evaporation
  | blackHoleThermodynamics => exact thermodynamics
  | qualifiedEndpoint => exact endpoint
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.Hawking1975
