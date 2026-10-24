import PhysicsLogic.Papers.Friedmann1922.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Friedmann 1922

The ledgers separately audit nonstationary curvature dynamics, the qualified
periodic-world interpretation, the merely illustrative numerical period, and
the complete source-scoped conclusion. Concrete curvature countermodels keep
branch classification, finite world existence, periodicity, and empirical
underdetermination logically distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Friedmann1922

open PhysicsLogic.Logic

namespace Fidelity

def nonstationaryDependencySteps : List StepId :=
  [.deriveNonstationaryReduction, .deriveBranchSplit,
    .assembleCurvatureSetup, .statePhysicalAssumptions,
    .adoptOrthogonalTimeChoice, .supplyBranchSplitCalculation,
    .stateNonstationaryMassSetup, .supplyNonstationaryCalculation,
    .deriveRadiusEvolutionFormula]

def temporalInterpretationDependencySteps : List StepId :=
  [.derivePeriodicTemporalInterpretation, .derivePeriodicWorldAssessment,
    .deriveRootClassification, .deriveNonstationaryReduction,
    .deriveBranchSplit, .assembleCurvatureSetup, .statePhysicalAssumptions,
    .adoptOrthogonalTimeChoice, .supplyBranchSplitCalculation,
    .stateNonstationaryMassSetup, .supplyNonstationaryCalculation,
    .deriveRadiusEvolutionFormula, .supplyRootCalculation,
    .supplyPeriodicCalculation, .supplyPeriodicTemporalInterpretation]

def illustrativePeriodDependencySteps : List StepId :=
  [.retainPeriodIllustration, .statePeriodIllustrationInputs,
    .supplyPeriodCalculation, .retainPeriodQualification]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .assembleCurvatureSetup,
    .statePhysicalAssumptions, .adoptOrthogonalTimeChoice,
    .deriveBranchSplit, .supplyBranchSplitCalculation,
    .deriveStationaryClassification, .supplyStationaryCalculation,
    .deriveNonstationaryReduction, .stateNonstationaryMassSetup,
    .supplyNonstationaryCalculation, .deriveRadiusEvolutionFormula,
    .deriveRootClassification, .supplyRootCalculation,
    .deriveMonotoneWorldAssessment, .supplyMonotoneCalculation,
    .supplyExpansionInterpretation, .derivePeriodicWorldAssessment,
    .supplyPeriodicCalculation, .derivePeriodicTemporalInterpretation,
    .supplyPeriodicTemporalInterpretation, .assembleQualifiedScope,
    .retainOrthogonalityQualification, .retainWorldUnderdetermination,
    .retainParameterUnderdetermination, .retainWorldChoiceGuidance,
    .retainParameterGuidance, .statePeriodIllustrationInputs,
    .retainPeriodIllustration, .supplyPeriodCalculation,
    .retainPeriodQualification]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .nonstationaryResult,
     expectedSteps := nonstationaryDependencySteps },
   { claim := .periodicTemporalResult,
     expectedSteps := temporalInterpretationDependencySteps },
   { claim := .periodIllustration,
     expectedSteps := illustrativePeriodDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeResultDependencySteps },
   { claim := .periodicResult,
     expectedSteps :=
       [.derivePeriodicWorldAssessment, .deriveRootClassification,
        .deriveNonstationaryReduction, .deriveBranchSplit, .assembleCurvatureSetup,
        .statePhysicalAssumptions, .adoptOrthogonalTimeChoice,
        .supplyBranchSplitCalculation, .stateNonstationaryMassSetup,
        .supplyNonstationaryCalculation, .deriveRadiusEvolutionFormula,
        .supplyRootCalculation, .supplyPeriodicCalculation] },
   { claim := .qualifiedScope,
     expectedSteps :=
       [.assembleQualifiedScope, .retainOrthogonalityQualification,
        .retainWorldUnderdetermination, .retainParameterUnderdetermination,
        .retainWorldChoiceGuidance, .retainParameterGuidance,
        .statePeriodIllustrationInputs, .retainPeriodIllustration, .supplyPeriodCalculation,
        .retainPeriodQualification] },
   { claim := .rootResult,
     expectedSteps :=
       [.deriveRootClassification, .deriveNonstationaryReduction, .deriveBranchSplit,
        .assembleCurvatureSetup, .statePhysicalAssumptions, .adoptOrthogonalTimeChoice,
        .supplyBranchSplitCalculation, .stateNonstationaryMassSetup,
        .supplyNonstationaryCalculation, .deriveRadiusEvolutionFormula,
        .supplyRootCalculation] },
   { claim := .splitResult,
     expectedSteps :=
       [.deriveBranchSplit, .assembleCurvatureSetup, .statePhysicalAssumptions,
        .adoptOrthogonalTimeChoice, .supplyBranchSplitCalculation] },
   { claim := .stationaryResult,
     expectedSteps :=
       [.deriveStationaryClassification, .deriveBranchSplit, .assembleCurvatureSetup,
        .statePhysicalAssumptions, .adoptOrthogonalTimeChoice,
        .supplyBranchSplitCalculation, .supplyStationaryCalculation] },
   { claim := .monotoneResult,
     expectedSteps :=
       [.deriveMonotoneWorldAssessment, .deriveRootClassification,
        .deriveNonstationaryReduction, .deriveBranchSplit, .assembleCurvatureSetup,
        .statePhysicalAssumptions, .adoptOrthogonalTimeChoice,
        .supplyBranchSplitCalculation, .stateNonstationaryMassSetup,
        .supplyNonstationaryCalculation, .deriveRadiusEvolutionFormula,
        .supplyRootCalculation, .supplyMonotoneCalculation, .supplyExpansionInterpretation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .nonstationaryResult,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .periodicTemporalResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .logicalRule,
         .physicalPrinciple, .controlledApproximation] },
   { claim := .periodIllustration,
     expectedStatuses := [.controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple,
         .controlledApproximation, .interpretiveInference, .openObligation,
         .authorExpectation] },
   { claim := .periodicResult,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .qualifiedScope,
     expectedStatuses :=
       [.logicalRule, .openObligation, .authorExpectation, .controlledApproximation] },
   { claim := .rootResult,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .splitResult,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .stationaryResult,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .monotoneResult,
     expectedStatuses :=
       [.paperDerivation, .logicalRule, .physicalPrinciple, .controlledApproximation,
        .interpretiveInference] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .variableRadiusSetup, expectedRoutes := [] },
   { route := .stationaryNonstationarySplit,
     expectedRoutes := [.variableRadiusSetup] },
   { route := .stationaryClassification,
     expectedRoutes := [.stationaryNonstationarySplit] },
   { route := .nonstationaryReduction,
     expectedRoutes := [.stationaryNonstationarySplit] },
   { route := .rootClassification,
     expectedRoutes := [.nonstationaryReduction] },
   { route := .monotoneWorldAssessment,
     expectedRoutes := [.rootClassification] },
   { route := .periodicWorldAssessment,
     expectedRoutes := [.rootClassification] },
   { route := .periodicTemporalInterpretation,
     expectedRoutes := [.periodicWorldAssessment] },
   { route := .epistemicScope, expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes :=
       [.variableRadiusSetup, .stationaryNonstationarySplit,
         .stationaryClassification, .nonstationaryReduction,
         .rootClassification, .monotoneWorldAssessment,
         .periodicWorldAssessment, .periodicTemporalInterpretation,
         .epistemicScope] }]

inductive BoundaryId where
  | dustFirstIntegralNotAccelerationAtTurningPoint
  | fullFieldEquationsNotExpansion
  | namedReductionNotPrintedEvolutionEquation
  | positiveMassNotMassRadiusRelation
  | branchSplitNotStationaryClassification
  | nonstationaryReductionNotRootClassification
  | turningRootsNotBetweenRootAdmissibility
  | finiteExistenceNotGenuinePeriodicity
  | genuinePeriodicityNotFiniteExistence
  | calculatedPeriodNotTemporalInterpretation
  | illustrativePeriodNotActualWorldDetermination
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .dustFirstIntegralNotAccelerationAtTurningPoint =>
      PaperFidelity.Separates
        (ActualDynamicsControls.RetainsRegularUnitMassDustConstraint
          ActualDynamicsControls.stalledDustHistory)
        (ActualDynamicsControls.stalledDustHistory.PressureEquationAt 0)
  | .fullFieldEquationsNotExpansion =>
      PaperFidelity.Separates
        (ActualDynamicsControls.einsteinDustHistory.NonvacuousHomogeneousFluidEvolutionAt 0 ∧
          0 < ActualDynamicsControls.einsteinDustHistory.density 0)
        (ActualDynamicsControls.einsteinDustHistory.radius 0 <
          ActualDynamicsControls.einsteinDustHistory.radius 1)
  | .namedReductionNotPrintedEvolutionEquation =>
      PaperFidelity.Separates
        (Countermodels.ReducedFriedmannCurvatureReadout.HasRadiusDensityReductionAt
          Countermodels.radiusDensityReductionWithoutEquationSix)
        (Countermodels.ReducedFriedmannCurvatureReadout.HasEquationSixAt
          Countermodels.radiusDensityReductionWithoutEquationSix)
  | .positiveMassNotMassRadiusRelation =>
      PaperFidelity.Separates
        (Countermodels.ReducedFriedmannCurvatureReadout.HasPositiveTotalMassAt
          Countermodels.positiveMassWithoutEquationNine)
        (Countermodels.ReducedFriedmannCurvatureReadout.HasEquationNineAt
          Countermodels.positiveMassWithoutEquationNine)
  | .branchSplitNotStationaryClassification =>
      PaperFidelity.Separates
        (Countermodels.ReducedFriedmannCurvatureReadout.HasBranchSplitAt
          Countermodels.branchSplitWithoutStationaryClassification)
        (Countermodels.ReducedFriedmannCurvatureReadout.HasStationaryClassificationAt
          Countermodels.branchSplitWithoutStationaryClassification)
  | .nonstationaryReductionNotRootClassification =>
      PaperFidelity.Separates
        (Countermodels.ReducedFriedmannCurvatureReadout.HasNonstationaryReductionAt
          Countermodels.nonstationaryReductionWithoutRootClassification)
        (Countermodels.ReducedFriedmannCurvatureReadout.HasTwoPositiveTurningRootsAt
          Countermodels.nonstationaryReductionWithoutRootClassification)
  | .turningRootsNotBetweenRootAdmissibility =>
      PaperFidelity.Separates
        (Countermodels.ReducedFriedmannCurvatureReadout.HasTwoPositiveTurningRootsAt
          Countermodels.completeReducedFriedmannCurvatureReadout)
        (Countermodels.ReducedFriedmannCurvatureReadout.HasAdmissibleBetweenRootRadiusAt
          Countermodels.completeReducedFriedmannCurvatureReadout)
  | .finiteExistenceNotGenuinePeriodicity =>
      PaperFidelity.Separates
        (Countermodels.ReducedFriedmannCurvatureReadout.HasFiniteWorldExistenceAt
          Countermodels.completeReducedFriedmannCurvatureReadout)
        (Countermodels.ReducedFriedmannCurvatureReadout.HasGenuineCurvaturePeriodicityAt
          Countermodels.completeReducedFriedmannCurvatureReadout)
  | .genuinePeriodicityNotFiniteExistence =>
      PaperFidelity.Separates
        (Countermodels.ReducedFriedmannCurvatureReadout.HasGenuineCurvaturePeriodicityAt
          Countermodels.unboundedTimePeriodicCurvatureReadout)
        (Countermodels.ReducedFriedmannCurvatureReadout.HasFiniteWorldExistenceAt
          Countermodels.unboundedTimePeriodicCurvatureReadout)
  | .calculatedPeriodNotTemporalInterpretation =>
      PaperFidelity.Separates
        (Countermodels.ReducedFriedmannCurvatureReadout.HasCalculatedWorldPeriodAt
          Countermodels.completeReducedFriedmannCurvatureReadout)
        (Countermodels.ReducedFriedmannCurvatureReadout.HasSelectedTemporalReadingAt
          Countermodels.completeReducedFriedmannCurvatureReadout)
  | .illustrativePeriodNotActualWorldDetermination =>
      PaperFidelity.Separates
        (Countermodels.ReducedFriedmannCurvatureReadout.HasIllustrativePeriodAt
          Countermodels.completeReducedFriedmannCurvatureReadout)
        (Countermodels.ReducedFriedmannCurvatureReadout.HasActualWorldDeterminationAt
          Countermodels.completeReducedFriedmannCurvatureReadout)

set_option maxRecDepth 100000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | dustFirstIntegralNotAccelerationAtTurningPoint =>
      exact ActualDynamicsControls.regular_dust_constraint_and_conservation_do_not_supply_acceleration
  | fullFieldEquationsNotExpansion =>
      exact ActualDynamicsControls.full_field_equations_and_positive_matter_do_not_force_expansion
  | namedReductionNotPrintedEvolutionEquation =>
      exact
        Countermodels.named_nonstationary_reduction_does_not_supply_equation_six_formula
  | positiveMassNotMassRadiusRelation =>
      exact Countermodels.positive_total_mass_does_not_supply_equation_nine
  | branchSplitNotStationaryClassification =>
      exact Countermodels.a_branch_split_does_not_supply_stationary_classification
  | nonstationaryReductionNotRootClassification =>
      exact
        Countermodels.a_nonstationary_reduction_does_not_supply_root_classification
  | turningRootsNotBetweenRootAdmissibility =>
      exact
        Countermodels.two_positive_roots_do_not_make_the_between_root_radius_admissible
  | finiteExistenceNotGenuinePeriodicity =>
      exact
        Countermodels.period_identification_does_not_supply_genuine_curvature_periodicity
  | genuinePeriodicityNotFiniteExistence =>
      exact
        Countermodels.unbounded_time_periodicity_does_not_supply_finite_world_existence
  | calculatedPeriodNotTemporalInterpretation =>
      exact Countermodels.a_period_calculation_does_not_select_a_temporal_reading
  | illustrativePeriodNotActualWorldDetermination =>
      exact
        Countermodels.an_illustrative_period_does_not_determine_the_actual_world

theorem fidelity_certificate
    {T : FriedmannTypes}
    (context : SemanticContext T)
    (setup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variableRadiusSetup)
    (split : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryNonstationarySplit)
    (stationary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryClassification)
    (nonstationary : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonstationaryReduction)
    (roots : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rootClassification)
    (monotone : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monotoneWorldAssessment)
    (periodic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicWorldAssessment)
    (temporal : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicTemporalInterpretation)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .epistemicScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | variableRadiusSetup => exact setup
  | stationaryNonstationarySplit => exact split
  | stationaryClassification => exact stationary
  | nonstationaryReduction => exact nonstationary
  | rootClassification => exact roots
  | monotoneWorldAssessment => exact monotone
  | periodicWorldAssessment => exact periodic
  | periodicTemporalInterpretation => exact temporal
  | epistemicScope => exact scope
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.Friedmann1922
