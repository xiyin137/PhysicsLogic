import PhysicsLogic.Papers.Hannay1985.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Hannay's 1985 Classical Angle Holonomy

The independently reviewed ledgers distinguish approximate adiabatic action
invariance from classical angle holonomy and retain the separate oscillator,
rotating-hoop, driven-top, integrable-many-freedom, and scope routes without
identifying the classical angle with a quantum Berry phase.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Hannay1985

open PhysicsLogic.Logic

namespace Fidelity

def adiabaticActionInvarianceDependencySteps : List StepId :=
  [.deriveActionResult, .stateActionSetup, .stateActionPrinciples,
    .supplyActionCalculation]

def classicalAngleHolonomyDependencySteps : List StepId :=
  [.deriveHolonomyResult, .deriveActionResult, .stateActionSetup,
    .stateActionPrinciples, .supplyActionCalculation,
    .stateHolonomySetup, .supplyAngleEvolutionCalculation,
    .supplyConventionCurvatureCalculation]

def quadraticOscillatorApplicationDependencySteps : List StepId :=
  [.deriveOscillatorResult, .deriveHolonomyResult,
    .deriveActionResult, .stateActionSetup, .stateActionPrinciples,
    .supplyActionCalculation, .stateHolonomySetup,
    .supplyAngleEvolutionCalculation,
    .supplyConventionCurvatureCalculation, .stateOscillatorSetup,
    .supplyOscillatorCalculation]

def rotatingHoopApplicationDependencySteps : List StepId :=
  [.deriveHoopResult, .deriveHolonomyResult, .deriveActionResult,
    .stateActionSetup, .stateActionPrinciples, .supplyActionCalculation,
    .stateHolonomySetup, .supplyAngleEvolutionCalculation,
    .supplyConventionCurvatureCalculation, .stateHoopSetup,
    .supplyHoopCalculation]

def drivenTopApplicationDependencySteps : List StepId :=
  [.deriveTopResult, .deriveHolonomyResult, .deriveActionResult,
    .stateActionSetup, .stateActionPrinciples, .supplyActionCalculation,
    .stateHolonomySetup, .supplyAngleEvolutionCalculation,
    .supplyConventionCurvatureCalculation, .stateTopSetup,
    .supplyTopCalculation]

def integrableManyFreedomExtensionDependencySteps : List StepId :=
  [.deriveManyFreedomResult, .deriveHolonomyResult,
    .deriveActionResult, .stateActionSetup, .stateActionPrinciples,
    .supplyActionCalculation, .stateHolonomySetup,
    .supplyAngleEvolutionCalculation,
    .supplyConventionCurvatureCalculation, .stateManyFreedomSetup,
    .supplyManyFreedomCalculation]

def completeQualifiedClassicalHolonomyDependencySteps : List StepId :=
  [.deriveScopedConclusion, .deriveActionResult, .stateActionSetup,
    .stateActionPrinciples, .supplyActionCalculation,
    .deriveHolonomyResult, .stateHolonomySetup,
    .supplyAngleEvolutionCalculation,
    .supplyConventionCurvatureCalculation, .deriveOscillatorResult,
    .stateOscillatorSetup, .supplyOscillatorCalculation,
    .deriveHoopResult, .stateHoopSetup, .supplyHoopCalculation,
    .deriveTopResult, .stateTopSetup, .supplyTopCalculation,
    .deriveManyFreedomResult, .stateManyFreedomSetup,
    .supplyManyFreedomCalculation, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .actionResult,
     expectedSteps := adiabaticActionInvarianceDependencySteps },
   { claim := .holonomyResult,
     expectedSteps := classicalAngleHolonomyDependencySteps },
   { claim := .oscillatorResult,
     expectedSteps := quadraticOscillatorApplicationDependencySteps },
   { claim := .hoopResult,
     expectedSteps := rotatingHoopApplicationDependencySteps },
   { claim := .topResult,
     expectedSteps := drivenTopApplicationDependencySteps },
   { claim := .manyFreedomResult,
     expectedSteps := integrableManyFreedomExtensionDependencySteps },
   { claim := .scopedConclusion,
     expectedSteps := completeQualifiedClassicalHolonomyDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .actionResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .holonomyResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .oscillatorResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .hoopResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .topResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .manyFreedomResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .scopedConclusion,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .actionInvariance, expectedRoutes := [] },
   { route := .angleHolonomy, expectedRoutes := [.actionInvariance] },
   { route := .quadraticOscillator, expectedRoutes := [.angleHolonomy] },
   { route := .rotatingHoop, expectedRoutes := [.angleHolonomy] },
   { route := .drivenTop, expectedRoutes := [.angleHolonomy] },
   { route := .integrableGeneralization,
     expectedRoutes := [.angleHolonomy] },
   { route := .scope,
     expectedRoutes :=
       [.quadraticOscillator, .rotatingHoop, .drivenTop,
         .integrableGeneralization] }]

inductive BoundaryId where
  | namedAngleHolonomyNotPrintedEquationPackage
  | genericHoopShapeFormulaNotCircularSpecialization
  | slowLocalContinuationNotClosedCycle
  | connectionInvariantNotCurvatureHolonomy
  | completedHolonomyNotPhysicalSignificance
  | slowOpenExcursionNotClosedParameterCircuit
  | invariantCurvatureNotOpenPathGaugeInvariance
  | retracedPathNotNontrivialEnclosedArea
  | retracedPathNotNonzeroHolonomy
  | enclosedAreaNotNonzeroCurvatureHolonomy
  | normalizedActionNotExactActionRate
  | dynamicalAngleNotTotalRotation
  | positiveQuadraticDiagonalsNotEllipticContours
  | ellipticContoursNotAxisRatioConnection
  | ellipseConnectionNotRadialCurvature
  | oneHoopRotationNotCircularAngle
  | hoopShapeAngleNotCanonicalMomentum
  | canonicalMomentumNotHoopActionIntegral
  | circularGeometryNotSignedRotationAngle
  | sourceGeneralHoopNotCircularSpecialization
  | axialSpinNotParallelTransportAngle
  | geometricTopAngleNotPositiveAxialSpin
  | spinningTopNotOnlyDynamicalRotation
  | absenceOfGravityNotUnitSphereCurvature
deriving DecidableEq, Repr

open AngleHolonomyFramework

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedAngleHolonomyNotPrintedEquationPackage =>
      PaperFidelity.Separates
        (Countermodels.namedAngleHolonomyOutputWithoutEquations
          Countermodels.wrongCurlHannayAngleFormulaReadout)
        (Countermodels.wrongCurlHannayAngleFormulaReadout.OriginalEquationsOneThroughNineFormulaPackageAt)
  | .genericHoopShapeFormulaNotCircularSpecialization =>
      PaperFidelity.Separates
        (∃ area perimeter angle : Real,
          0 < area ∧ 0 < perimeter ∧
            angle = -(8 * Real.pi ^ 2 * area / perimeter ^ 2))
        (∀ area perimeter angle : Real,
          0 < area → 0 < perimeter →
            angle = -(8 * Real.pi ^ 2 * area / perimeter ^ 2) →
              angle = -(2 * Real.pi))
  | .slowLocalContinuationNotClosedCycle =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.openCycleModel.cycleIsSlowEnough () () ∧
          PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.openCycleModel.localContinuationDefined () () ())
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.openCycleModel.Setup
  | .connectionInvariantNotCurvatureHolonomy =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.connectionWithoutCurvatureModel.Setup ∧
          PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.connectionWithoutCurvatureModel.cycleInvariantObtainedFromConnection
            () () () ())
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.connectionWithoutCurvatureModel.HolonomyCalculation
  | .completedHolonomyNotPhysicalSignificance =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.calculationWithoutSignificanceModel.Setup ∧
          PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.calculationWithoutSignificanceModel.HolonomyCalculation)
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.calculationWithoutSignificanceModel.SignificanceBridge
  | .slowOpenExcursionNotClosedParameterCircuit =>
      PaperFidelity.Separates
        (Countermodels.HasSlowParameterExcursion
          Countermodels.openConventionDependentExcursion)
        (Countermodels.HasClosedTwoParameterCircuit
          Countermodels.openConventionDependentExcursion)
  | .invariantCurvatureNotOpenPathGaugeInvariance =>
      PaperFidelity.Separates
        (Countermodels.HasConventionIndependentCurvature
          Countermodels.openConventionDependentExcursion)
        (Countermodels.HasConventionIndependentGeometricAngle
          Countermodels.openConventionDependentExcursion)
  | .retracedPathNotNontrivialEnclosedArea =>
      PaperFidelity.Separates
        (Countermodels.HasSlowParameterExcursion
          Countermodels.retracedOneParameterCircuit)
        (Countermodels.HasNontrivialEnclosedParameterArea
          Countermodels.retracedOneParameterCircuit)
  | .retracedPathNotNonzeroHolonomy =>
      PaperFidelity.Separates
        (Countermodels.HasSlowParameterExcursion
          Countermodels.retracedOneParameterCircuit)
        (Countermodels.HasNonzeroCircuitHolonomy
          Countermodels.retracedOneParameterCircuit)
  | .enclosedAreaNotNonzeroCurvatureHolonomy =>
      PaperFidelity.Separates
        (Countermodels.HasNontrivialEnclosedParameterArea
          Countermodels.closedFlatParameterCircuit)
        (Countermodels.HasNonzeroCircuitHolonomy
          Countermodels.closedFlatParameterCircuit)
  | .normalizedActionNotExactActionRate =>
      PaperFidelity.Separates
        Countermodels.wrongExactActionRate.ActionNormalizationAt
        Countermodels.wrongExactActionRate.EquationTwoExactActionRateAt
  | .dynamicalAngleNotTotalRotation =>
      PaperFidelity.Separates
        HannayAngleFormulaReadout.physicalNonzeroAngleHolonomyReadout.DynamicalAndExtraAngleSplitAt
        (Countermodels.HasOnlyDynamicalAngle
          HannayAngleFormulaReadout.physicalNonzeroAngleHolonomyReadout)
  | .positiveQuadraticDiagonalsNotEllipticContours =>
      PaperFidelity.Separates
        (Countermodels.HasPositiveQuadraticDiagonalCoefficients
          Countermodels.hyperbolicQuadraticOscillator)
        (Countermodels.HasEllipticQuadraticContours
          Countermodels.hyperbolicQuadraticOscillator)
  | .ellipticContoursNotAxisRatioConnection =>
      PaperFidelity.Separates
        (Countermodels.HasEllipticQuadraticContours
          Countermodels.ellipticOscillatorWithWrongConnection)
        (Countermodels.HasPrintedEllipseConnection
          Countermodels.ellipticOscillatorWithWrongConnection)
  | .ellipseConnectionNotRadialCurvature =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedEllipseConnection
          Countermodels.ellipticOscillatorWithWrongCurvature)
        (Countermodels.HasPrintedRadialOscillatorCurvature
          Countermodels.ellipticOscillatorWithWrongCurvature)
  | .oneHoopRotationNotCircularAngle =>
      PaperFidelity.Separates
        (Countermodels.HasOneFullHoopRotation
          RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop)
        (Countermodels.HasCircularOneTurnAngle
          RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop)
  | .hoopShapeAngleNotCanonicalMomentum =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedHoopShapeAngle
          Countermodels.wrongHoopCanonicalMomentum)
        (Countermodels.HasPrintedHoopCanonicalMomentum
          Countermodels.wrongHoopCanonicalMomentum)
  | .canonicalMomentumNotHoopActionIntegral =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedHoopCanonicalMomentum
          Countermodels.wrongHoopActionIntegral)
        (Countermodels.HasPrintedHoopActionIntegral
          Countermodels.wrongHoopActionIntegral)
  | .circularGeometryNotSignedRotationAngle =>
      PaperFidelity.Separates
        Countermodels.circularHoopWithoutCorrectRotationAngle.HasCircularEuclideanGeometry
        (Countermodels.HasCircularOneTurnAngle
          Countermodels.circularHoopWithoutCorrectRotationAngle)
  | .sourceGeneralHoopNotCircularSpecialization =>
      PaperFidelity.Separates
        RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop.RetainsPrintedRotatingMomentumActionAndShapeAngle
        RotatingHoopIllustrationReadout.physicalNoncircularRotatingHoop.HasCircularEuclideanGeometry
  | .axialSpinNotParallelTransportAngle =>
      PaperFidelity.Separates
        (Countermodels.HasPositiveAxialTopSpin
          Countermodels.spinningTopWithoutCorrectSolidAngle)
        (Countermodels.HasPrintedSolidAngleTopRotation
          Countermodels.spinningTopWithoutCorrectSolidAngle)
  | .geometricTopAngleNotPositiveAxialSpin =>
      PaperFidelity.Separates
        (Countermodels.HasPrintedSolidAngleTopRotation
          DrivenTopIllustrationReadout.physicalNonspinningDrivenTop)
        (Countermodels.HasPositiveAxialTopSpin
          DrivenTopIllustrationReadout.physicalNonspinningDrivenTop)
  | .spinningTopNotOnlyDynamicalRotation =>
      PaperFidelity.Separates
        DrivenTopIllustrationReadout.physicalSpinningDrivenTop.RetainsPrintedDrivenTopParallelTransport
        (Countermodels.HasOnlyDynamicalTopRotation
          DrivenTopIllustrationReadout.physicalSpinningDrivenTop)
  | .absenceOfGravityNotUnitSphereCurvature =>
      PaperFidelity.Separates
        (Countermodels.HasNoTopGravityContribution
          Countermodels.gravityFreeTopWithoutUnitCurvature)
        (Countermodels.HasUnitSphereTopCurvature
          Countermodels.gravityFreeTopWithoutUnitCurvature)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 30000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedAngleHolonomyNotPrintedEquationPackage =>
      exact
        Countermodels.named_angle_holonomy_output_does_not_supply_equations_one_through_nine
  | genericHoopShapeFormulaNotCircularSpecialization =>
      obtain ⟨area, perimeter, angle, positiveArea, positivePerimeter,
        formula, notCircular⟩ :=
          Countermodels.generic_hoop_shape_formula_does_not_supply_circular_specialization
      exact
        ⟨⟨area, perimeter, angle, positiveArea, positivePerimeter, formula⟩,
          fun circular =>
            notCircular (circular area perimeter angle positiveArea
              positivePerimeter formula)⟩
  | slowLocalContinuationNotClosedCycle =>
      obtain ⟨slow, continuation, notSetup⟩ :=
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.slow_local_continuation_does_not_supply_closed_cycle
      exact ⟨⟨slow, continuation⟩, notSetup⟩
  | connectionInvariantNotCurvatureHolonomy =>
      obtain ⟨setup, connection, notCalculation⟩ :=
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.connection_invariant_does_not_supply_curvature_route
      exact ⟨⟨setup, connection⟩, notCalculation⟩
  | completedHolonomyNotPhysicalSignificance =>
      obtain ⟨setup, calculation, notSignificance⟩ :=
        PhysicsLogic.Framework.AdiabaticHolonomyContext.Countermodels.holonomy_calculation_does_not_supply_physical_significance
      exact ⟨⟨setup, calculation⟩, notSignificance⟩
  | slowOpenExcursionNotClosedParameterCircuit =>
      exact
        Countermodels.a_slow_open_excursion_does_not_restore_comparable_angle_coordinates
  | invariantCurvatureNotOpenPathGaugeInvariance =>
      exact
        Countermodels.invariant_curvature_does_not_make_open_path_angles_convention_independent
  | retracedPathNotNontrivialEnclosedArea =>
      have witness :=
        Countermodels.a_retraced_one_parameter_excursion_has_no_geometric_holonomy
      exact ⟨witness.1, witness.2.1⟩
  | retracedPathNotNonzeroHolonomy =>
      have witness :=
        Countermodels.a_retraced_one_parameter_excursion_has_no_geometric_holonomy
      exact ⟨witness.1, witness.2.2⟩
  | enclosedAreaNotNonzeroCurvatureHolonomy =>
      exact
        Countermodels.an_enclosed_parameter_area_does_not_supply_nonzero_curvature_holonomy
  | normalizedActionNotExactActionRate =>
      exact
        Countermodels.normalized_phase_plane_area_does_not_supply_the_exact_action_rate
  | dynamicalAngleNotTotalRotation =>
      exact
        Countermodels.the_printed_dynamical_angle_does_not_exhaust_closed_cycle_rotation
  | positiveQuadraticDiagonalsNotEllipticContours =>
      exact
        Countermodels.positive_quadratic_diagonal_terms_do_not_exclude_hyperbolic_contours
  | ellipticContoursNotAxisRatioConnection =>
      exact
        Countermodels.elliptic_contours_do_not_supply_the_axis_ratio_connection
  | ellipseConnectionNotRadialCurvature =>
      exact
        Countermodels.the_elliptic_connection_does_not_supply_radial_inverse_square_curvature
  | oneHoopRotationNotCircularAngle =>
      exact
        Countermodels.one_complete_rotation_of_a_noncircular_hoop_is_not_one_negative_turn
  | hoopShapeAngleNotCanonicalMomentum =>
      exact
        Countermodels.the_general_hoop_shape_angle_does_not_supply_rotating_frame_momentum
  | canonicalMomentumNotHoopActionIntegral =>
      exact
        Countermodels.rotating_frame_momentum_does_not_supply_the_hoop_action_integral
  | circularGeometryNotSignedRotationAngle =>
      exact
        Countermodels.circular_hoop_geometry_does_not_supply_the_signed_rotation_angle
  | sourceGeneralHoopNotCircularSpecialization =>
      exact
        Countermodels.the_general_hoop_source_witness_is_genuinely_noncircular
  | axialSpinNotParallelTransportAngle =>
      exact Countermodels.axial_spin_does_not_supply_parallel_transport_solid_angle
  | geometricTopAngleNotPositiveAxialSpin =>
      exact Countermodels.zero_axial_spin_does_not_remove_geometric_top_rotation
  | spinningTopNotOnlyDynamicalRotation =>
      exact Countermodels.a_spinning_driven_top_has_more_than_its_dynamical_rotation
  | absenceOfGravityNotUnitSphereCurvature =>
      exact
        Countermodels.absence_of_gravity_does_not_supply_unit_sphere_parallel_transport

theorem fidelity_certificate
    {T : HannayTypes}
    (context : SemanticContext T)
    (action : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .actionInvariance)
    (holonomy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angleHolonomy)
    (oscillator : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quadraticOscillator)
    (hoop : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rotatingHoop)
    (top : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .drivenTop)
    (manyFreedom : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integrableGeneralization)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | actionInvariance => exact action
  | angleHolonomy => exact holonomy
  | quadraticOscillator => exact oscillator
  | rotatingHoop => exact hoop
  | drivenTop => exact top
  | integrableGeneralization => exact manyFreedom
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.Hannay1985
