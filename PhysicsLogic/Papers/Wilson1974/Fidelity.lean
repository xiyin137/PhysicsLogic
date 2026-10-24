import PhysicsLogic.Papers.Wilson1974.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Wilson's 1974 Confinement Paper

The independently reviewed ledgers distinguish finite-spacing gauge
construction, the conditional transfer matrix, controlled strong-coupling
surface formulas, the area-law binding bridge and vacuum-loop restriction,
qualified string resemblance, incomplete weak-coupling/phase assessment,
and the expressly unproved continuum-confinement transfer.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Wilson1974

open PhysicsLogic.Logic

namespace Fidelity

def finiteSpacingGaugeDependencySteps : List StepId :=
  [.deriveGaugeConclusion, .stateLatticeSetup, .supplyGaugeCalculation]

def transferMatrixDependencySteps : List StepId :=
  [.deriveTransferConclusion, .stateTransferSetup, .stateLatticeSetup,
    .supplyTransferCalculation, .stateTransferScope]

def strongCouplingSourceFormulaDependencySteps : List StepId :=
  [.retainSurfaceFormula, .stateStrongSetup, .stateLatticeSetup,
    .supplySurfaceCalculation]

def spanningSurfaceDependencySteps : List StepId :=
  [.deriveSurfaceConclusion, .stateStrongSetup, .stateLatticeSetup,
    .supplySurfaceCalculation, .retainSurfaceFormula]

def areaLawSourceFormulaDependencySteps : List StepId :=
  [.retainAreaFormula, .stateStrongSetup, .stateLatticeSetup,
    .supplySurfaceCalculation, .supplyAreaCalculation]

def qualifiedConfinementDependencySteps : List StepId :=
  [.deriveConfinementConclusion, .stateStrongSetup, .stateLatticeSetup,
    .supplySurfaceCalculation, .retainSurfaceFormula,
    .supplyAreaCalculation, .retainAreaFormula, .stateSeparatedLoop,
    .stateVacuumLoopScope, .supplyBindingBridge]

def qualifiedStringStructureDependencySteps : List StepId :=
  [.deriveStringConclusion, .deriveSurfaceConclusion, .stateStrongSetup,
    .stateLatticeSetup, .supplySurfaceCalculation, .retainSurfaceFormula,
    .supplyQuarkLoopCalculation, .supplyStringCalculation]

def unresolvedPhaseConclusionDependencySteps : List StepId :=
  [.derivePhaseConclusion, .deriveConfinementConclusion,
    .stateStrongSetup, .stateLatticeSetup, .supplySurfaceCalculation,
    .retainSurfaceFormula, .supplyAreaCalculation, .retainAreaFormula,
    .stateSeparatedLoop, .stateVacuumLoopScope, .supplyBindingBridge,
    .stateWeakSetup, .supplyWeakAssessment, .supplyPhaseBridge,
    .stateMeanFieldAssessment]

def regulatedOnlyConfinementDependencySteps : List StepId :=
  [.deriveContinuumConclusion, .supplyRegulatedCalculation,
    .deriveConfinementConclusion, .stateStrongSetup, .stateLatticeSetup,
    .supplySurfaceCalculation, .retainSurfaceFormula,
    .supplyAreaCalculation, .retainAreaFormula, .stateSeparatedLoop,
    .stateVacuumLoopScope, .supplyBindingBridge, .stateContinuumScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .gaugeConclusion,
     expectedSteps := finiteSpacingGaugeDependencySteps },
   { claim := .transferConclusion,
     expectedSteps := transferMatrixDependencySteps },
   { claim := .surfaceFormula,
     expectedSteps := strongCouplingSourceFormulaDependencySteps },
   { claim := .surfaceConclusion,
     expectedSteps := spanningSurfaceDependencySteps },
   { claim := .areaFormula,
     expectedSteps := areaLawSourceFormulaDependencySteps },
   { claim := .confinementConclusion,
     expectedSteps := qualifiedConfinementDependencySteps },
   { claim := .stringConclusion,
     expectedSteps := qualifiedStringStructureDependencySteps },
   { claim := .phaseConclusion,
     expectedSteps := unresolvedPhaseConclusionDependencySteps },
   { claim := .continuumConclusion,
     expectedSteps := regulatedOnlyConfinementDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .gaugeConclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .transferConclusion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .openObligation] },
   { claim := .surfaceFormula,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .surfaceConclusion,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .areaFormula,
     expectedStatuses :=
       [.authorExpectation, .controlledApproximation,
         .physicalPrinciple, .paperDerivation] },
   { claim := .confinementConclusion,
     expectedStatuses :=
       [.interpretiveInference, .controlledApproximation,
         .physicalPrinciple, .paperDerivation, .authorExpectation] },
   { claim := .stringConclusion,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation,
         .controlledApproximation, .physicalPrinciple] },
   { claim := .phaseConclusion,
     expectedStatuses :=
       [.authorExpectation, .interpretiveInference,
         .controlledApproximation, .physicalPrinciple,
         .paperDerivation, .deferredCalculation] },
   { claim := .continuumConclusion,
     expectedStatuses :=
       [.interpretiveInference, .controlledApproximation,
         .physicalPrinciple, .paperDerivation,
         .authorExpectation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .latticeGaugeConstruction, expectedRoutes := [] },
   { route := .transferMatrixQuantization,
     expectedRoutes := [.latticeGaugeConstruction] },
   { route := .strongCouplingSurfaces,
     expectedRoutes := [.latticeGaugeConstruction] },
   { route := .areaLawConfinement,
     expectedRoutes := [.strongCouplingSurfaces] },
   { route := .loopSurfaceStringStructure,
     expectedRoutes := [.latticeGaugeConstruction,
       .strongCouplingSurfaces] },
   { route := .weakCouplingAndPhase,
     expectedRoutes := [.latticeGaugeConstruction,
       .areaLawConfinement] },
   { route := .continuumScope,
     expectedRoutes := [.areaLawConfinement] }]

inductive BoundaryId where
  | namedStrongCouplingAreaNotPrintedFormulas
  | namedGaugeTransformationNotEquationThreeFour
  | namedAngularLinkNotEquationThreeSix
  | namedPlaquetteActionNotEquationThreeEight
  | tiledSurfaceAreaNotLeadingCouplingPower
  | areaLawNotConfinementInference
  | areaLawSeparatedLoopNotVacuumLoopScope
  | areaLawSeparatedLoopNotConfinementWithoutVacuumScope
  | expectedTransitionNotControlledMeanFieldOrder
  | expectedTransitionNotEstablishedTransitionOrder
  | regulatedConfinementNotContinuumTransfer
deriving DecidableEq, Repr

open LatticeGaugeFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedStrongCouplingAreaNotPrintedFormulas =>
      PaperFidelity.Separates
        (NamedStrongCouplingAreaOutputAt wrongNamedStrongCouplingFormulaReadout)
        wrongNamedStrongCouplingFormulaReadout.SourceFormulaAt
  | .namedGaugeTransformationNotEquationThreeFour =>
      PaperFidelity.Separates
        boundaryReducedWilsonGaugeReadout.HasSelectedGaugeRelatedPairAt
        boundaryReducedWilsonGaugeReadout.HasEquationThreeFourAt
  | .namedAngularLinkNotEquationThreeSix =>
      PaperFidelity.Separates
        boundaryReducedWilsonGaugeReadout.HasCompactAngularLinkAt
        boundaryReducedWilsonGaugeReadout.HasEquationThreeSixAt
  | .namedPlaquetteActionNotEquationThreeEight =>
      PaperFidelity.Separates
        boundaryReducedWilsonGaugeReadout.HasPlaquetteActionAt
        boundaryReducedWilsonGaugeReadout.HasEquationThreeEightAt
  | .tiledSurfaceAreaNotLeadingCouplingPower =>
      PaperFidelity.Separates
        boundaryReducedWilsonGaugeReadout.HasPositiveTiledAreaAt
        boundaryReducedWilsonGaugeReadout.HasLeadingPowerEqualityAt
  | .areaLawNotConfinementInference =>
      PaperFidelity.Separates
        boundaryReducedWilsonGaugeReadout.HasIsolatedLoopAreaLawAt
        boundaryReducedWilsonGaugeReadout.HasNoFreeQuarkInferenceAt
  | .areaLawSeparatedLoopNotVacuumLoopScope =>
      PaperFidelity.Separates
        (boundaryReducedWilsonGaugeReadout.HasIsolatedLoopAreaLawAt ∧
          boundaryReducedWilsonGaugeReadout.HasSeparatedShieldedLoopAt)
        boundaryReducedWilsonGaugeReadout.HasSmallHoppingVacuumLoopScopeAt
  | .areaLawSeparatedLoopNotConfinementWithoutVacuumScope =>
      PaperFidelity.Separates
        (boundaryReducedWilsonGaugeReadout.HasIsolatedLoopAreaLawAt ∧
          boundaryReducedWilsonGaugeReadout.HasSeparatedShieldedLoopAt)
        boundaryReducedWilsonGaugeReadout.HasNoFreeQuarkInferenceAt
  | .expectedTransitionNotControlledMeanFieldOrder =>
      PaperFidelity.Separates
        (boundaryReducedWilsonGaugeReadout.HasExpectedStrongWeakTransitionAt ∧
          boundaryReducedWilsonGaugeReadout.HasMeanFieldFirstOrderSuggestionAt)
        boundaryReducedWilsonGaugeReadout.HasControlledMeanFieldOrderAt
  | .expectedTransitionNotEstablishedTransitionOrder =>
      PaperFidelity.Separates
        (boundaryReducedWilsonGaugeReadout.HasExpectedStrongWeakTransitionAt ∧
          boundaryReducedWilsonGaugeReadout.HasMeanFieldFirstOrderSuggestionAt)
        boundaryReducedWilsonGaugeReadout.HasEstablishedTransitionOrderAt
  | .regulatedConfinementNotContinuumTransfer =>
      PaperFidelity.Separates
        boundaryReducedWilsonGaugeReadout.HasRegulatedConfinementResultAt
        boundaryReducedWilsonGaugeReadout.HasContinuumConfinementTransferAt

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedStrongCouplingAreaNotPrintedFormulas =>
      exact named_strong_coupling_area_output_does_not_supply_printed_formulas
  | namedGaugeTransformationNotEquationThreeFour =>
      exact named_gauge_transformation_does_not_supply_equation_three_four
  | namedAngularLinkNotEquationThreeSix =>
      exact named_angular_link_does_not_supply_equation_three_six
  | namedPlaquetteActionNotEquationThreeEight =>
      exact named_plaquette_action_does_not_supply_equation_three_eight
  | tiledSurfaceAreaNotLeadingCouplingPower =>
      exact tiled_surface_area_does_not_supply_leading_power_equality
  | areaLawNotConfinementInference =>
      exact area_law_statement_does_not_by_itself_supply_confinement
  | areaLawSeparatedLoopNotVacuumLoopScope =>
      obtain ⟨area, separated, _positive, notVacuum, _notConfinement⟩ :=
        area_law_and_separated_loop_do_not_supply_confinement_without_vacuum_loop_scope
      exact ⟨⟨area, separated⟩, notVacuum⟩
  | areaLawSeparatedLoopNotConfinementWithoutVacuumScope =>
      obtain ⟨area, separated, _positive, _notVacuum, notConfinement⟩ :=
        area_law_and_separated_loop_do_not_supply_confinement_without_vacuum_loop_scope
      exact ⟨⟨area, separated⟩, notConfinement⟩
  | expectedTransitionNotControlledMeanFieldOrder =>
      obtain ⟨expected, suggested, notControlled, _notEstablished⟩ :=
        expected_phase_transition_does_not_establish_its_order
      exact ⟨⟨expected, suggested⟩, notControlled⟩
  | expectedTransitionNotEstablishedTransitionOrder =>
      obtain ⟨expected, suggested, _notControlled, notEstablished⟩ :=
        expected_phase_transition_does_not_establish_its_order
      exact ⟨⟨expected, suggested⟩, notEstablished⟩
  | regulatedConfinementNotContinuumTransfer =>
      exact regulated_result_does_not_logically_supply_continuum_transfer

theorem fidelity_certificate
    {T : WilsonTypes}
    (context : SemanticContext T)
    (gauge : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .latticeGaugeConstruction)
    (transfer : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transferMatrixQuantization)
    (surface : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .strongCouplingSurfaces)
    (confinement : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .areaLawConfinement)
    (string : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .loopSurfaceStringStructure)
    (phase : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakCouplingAndPhase)
    (continuum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuumScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | latticeGaugeConstruction => exact gauge
  | transferMatrixQuantization => exact transfer
  | strongCouplingSurfaces => exact surface
  | areaLawConfinement => exact confinement
  | loopSurfaceStringStructure => exact string
  | weakCouplingAndPhase => exact phase
  | continuumScope => exact continuum

end Fidelity

end PhysicsLogic.Papers.Wilson1974
