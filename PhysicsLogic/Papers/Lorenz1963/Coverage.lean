import PhysicsLogic.Papers.Lorenz1963
import PhysicsLogic.Papers.Lorenz1963.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Lorenz 1963

Every source-map atom is interpreted by paper-local semantics, and every
declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Lorenz1963

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : LorenzTypes) where
  framework : LorenzFramework T

namespace SemanticContext

variable {T : LorenzTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .centralNonperiodicSetup =>
      context.framework.CentralNonperiodicSetup
  | .centralStabilityCalculations =>
      context.framework.CentralTrajectoryOwnLimitBridge ∧
        context.framework.StableLimitQuasiPeriodicityCalculation ∧
        context.framework.NonperiodicityExclusionBridge
  | .centralTrajectoryUnstable =>
      ¬context.framework.stableTrajectoryAt
        context.framework.selectedTrajectory
          context.framework.finiteHydrodynamicSystem
            context.framework.finiteModelRegime
  | .noncentralNonperiodicSetup =>
      context.framework.NoncentralNonperiodicSetup
  | .noncentralLimitCalculation =>
      context.framework.UniformStabilityLimitCalculation ∧
        context.framework.StableLimitQuasiPeriodicityCalculation ∧
        context.framework.NonperiodicityExclusionBridge
  | .noncentralTrajectoryNotUniformlyStable =>
      ¬context.framework.uniformlyStableTrajectoryAt
        context.framework.selectedTrajectory
          context.framework.finiteHydrodynamicSystem
            context.framework.finiteModelRegime
  | .finitePrecisionSetup =>
      context.framework.FinitePrecisionTrajectorySetup
  | .trajectoryDeterminismRealization =>
      context.framework.FiniteModelDeterminismRealization
  | .finitePrecisionDivergenceCalculation =>
      context.framework.FinitePrecisionDivergenceCalculation
  | .pointPredictionReliabilityBridge =>
      context.framework.PointPredictionReliabilityBridge
  | .sharedFinitePrecisionPredictabilityLimit =>
      context.framework.toSharedTrajectoryContext
        |>.EstablishedFinitePrecisionPredictabilityLimitAt
          context.framework.selectedFinitePrecisionTrajectoryModel
  | .numericalMethodSetup =>
      context.framework.NumericalMethodSetup
  | .numericalMethodCalculations =>
      context.framework.FiniteMemoryRecurrenceCalculation ∧
        context.framework.DissipativeStepBoundCalculation ∧
        context.framework.CenteredDifferenceFailureCalculation
  | .numericalMethodScope =>
      context.framework.eventuallyPeriodicRunAt context.framework.selectedRun
          context.framework.reducedConvectionModel
            context.framework.numericalRegime ∧
        context.framework.boundedNumericalRunAt context.framework.selectedRun
          context.framework.reducedConvectionModel
            context.framework.numericalRegime ∧
        ¬context.framework.schemeDeterminesUniqueFutureAt
          context.framework.centeredDifferenceScheme
            context.framework.reducedConvectionModel
              context.framework.numericalRegime
  | .threeModeReductionSetup =>
      context.framework.ThreeModeReductionSetup
  | .threeModeReductionCalculation =>
      context.framework.ThreeModeReductionCalculation ∧
        context.framework.ReductionScopeBridge
  | .boundedThreeModeModelWithLimitedScope =>
      context.framework.threeModeSystemAt
          context.framework.reducedConvectionModel
            context.framework.nearOnsetRegime ∧
        context.framework.variablesRetainConvectionMeaningAt
          context.framework.reducedConvectionModel
            context.framework.nearOnsetRegime ∧
        context.framework.forcedDissipativeAt
          context.framework.reducedConvectionModel
            context.framework.nearOnsetRegime ∧
        context.framework.boundedPhaseRegionAt
          context.framework.reducedConvectionModel
            context.framework.nearOnsetRegime ∧
        context.framework.phaseVolumeContractsAt
          context.framework.reducedConvectionModel
            context.framework.nearOnsetRegime ∧
        context.framework.threeSteadyStatesAt
          context.framework.reducedConvectionModel
            context.framework.nearOnsetRegime ∧
        context.framework.SourceConvectionReductionAt ∧
        context.framework.SourceLinearizedStabilityAt ∧
        context.framework.physicallyRepresentsNearOnsetAt
          context.framework.reducedConvectionModel
            context.framework.finiteHydrodynamicSystem
              context.framework.nearOnsetRegime ∧
        ¬context.framework.strongConvectionFidelityEstablishedAt
          context.framework.reducedConvectionModel
            context.framework.finiteHydrodynamicSystem
              context.framework.strongConvectionRegime
  | .numericalEvidenceSetup =>
      context.framework.NumericalEvidenceSetup
  | .returnMapEvidenceCalculation =>
      context.framework.ReturnMapEvidenceCalculation ∧
        context.framework.NumericalEvidenceQualification
  | .qualifiedNonperiodicEvidence =>
      context.framework.irregularTransitionsObservedAt
          context.framework.selectedRun
            context.framework.reducedConvectionModel
              context.framework.numericalRegime ∧
        context.framework.returnMapCalculatedAt context.framework.selectedRun
          context.framework.reducedConvectionModel
            context.framework.numericalRegime ∧
        context.framework.expandingReturnMapAt context.framework.selectedRun
          context.framework.reducedConvectionModel
            context.framework.numericalRegime ∧
        context.framework.selectedTrajectoriesUnstableAt
          context.framework.selectedRun context.framework.reducedConvectionModel
            context.framework.numericalRegime ∧
        context.framework.nonperiodicFlowSupportedAt
          context.framework.selectedRun context.framework.reducedConvectionModel
            context.framework.numericalRegime ∧
        context.framework.SourceIdealizedReturnMapAt ∧
        context.framework.SelectedNumericalInstabilityAt ∧
        ¬context.framework.nonperiodicFlowMathematicallyProvenAt
          context.framework.selectedRun context.framework.reducedConvectionModel
            context.framework.numericalRegime
  | .atmosphericApplicationConditional =>
      context.framework.AtmosphericApplicationConditional
  | .atmosphericScopeQualifications =>
      context.framework.AtmosphericScopeQualifications
  | .qualifiedAtmosphericForecastConclusion =>
      context.framework.AtmosphericApplicationConditional ∧
        context.framework.AtmosphericScopeQualifications

/-- The actual reduction result retains the convection PDE and Jacobian. -/
theorem reduction_result_atom_exposes_original_convection_and_linearization
    (context : SemanticContext T)
    (result : context.interpretAtom .boundedThreeModeModelWithLimitedScope) :
    context.framework.SourceConvectionReductionAt ∧
      context.framework.SourceLinearizedStabilityAt := by
  rcases result with
    ⟨_, _, _, _, _, _, sourceConvection, sourceLinearization, _, _⟩
  exact ⟨sourceConvection, sourceLinearization⟩

/-- The evidence result retains the exact surrogate without claiming proof. -/
theorem evidence_result_atom_exposes_partial_map_threshold_and_open_proof
    (context : SemanticContext T)
    (result : context.interpretAtom .qualifiedNonperiodicEvidence) :
    context.framework.SourceIdealizedReturnMapAt ∧
      context.framework.SelectedNumericalInstabilityAt ∧
      ¬context.framework.nonperiodicFlowMathematicallyProvenAt
        context.framework.selectedRun context.framework.reducedConvectionModel
          context.framework.numericalRegime := by
  rcases result with
    ⟨_, _, _, _, _, idealizedMap, numericalInstability, notProven⟩
  exact ⟨idealizedMap, numericalInstability, notProven⟩

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T) (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem central_nonperiodic_instability_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CentralNonperiodicSetup)
    (ownLimit : context.framework.CentralTrajectoryOwnLimitBridge)
    (calculation :
      context.framework.StableLimitQuasiPeriodicityCalculation)
    (exclusion : context.framework.NonperiodicityExclusionBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .centralNonperiodicInstability := by
  have setupClaim :=
    atomClaim context .centralSetup .centralNonperiodicSetup (by rfl) setup
  have calculationsClaim :=
    atomClaim context .centralCalculations .centralStabilityCalculations
      (by rfl) ⟨ownLimit, calculation, exclusion⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom centralRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCentralSetup, .supplyCentralCalculations,
        .deriveCentralInstability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCentralSetup
        .centralSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCentralCalculations
        .centralCalculations (by decide) calculationsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCentralInstability
          [.centralSetup, .centralCalculations]
          .centralInstability (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .centralSetup
          .centralNonperiodicSetup (by simp) (by rfl)
      have selectedCalculations :=
        atomOfPremise context premises .centralCalculations
          .centralStabilityCalculations (by simp) (by rfl)
      exact atomClaim context .centralInstability
        .centralTrajectoryUnstable (by rfl)
          (context.framework
            |>.central_nonperiodic_trajectory_is_unstable
              selectedSetup selectedCalculations.1
                selectedCalculations.2.1 selectedCalculations.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds centralRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .centralNonperiodicInstability centralRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem noncentral_nonuniform_instability_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.NoncentralNonperiodicSetup)
    (limitCalculation : context.framework.UniformStabilityLimitCalculation)
    (quasiCalculation :
      context.framework.StableLimitQuasiPeriodicityCalculation)
    (exclusion : context.framework.NonperiodicityExclusionBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .noncentralNonuniformInstability := by
  have setupClaim :=
    atomClaim context .noncentralSetup .noncentralNonperiodicSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .noncentralCalculation .noncentralLimitCalculation
      (by rfl) ⟨limitCalculation, quasiCalculation, exclusion⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom noncentralRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNoncentralSetup, .supplyNoncentralCalculation,
        .deriveNoncentralInstability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNoncentralSetup
        .noncentralSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNoncentralCalculation
        .noncentralCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNoncentralInstability
          [.noncentralSetup, .noncentralCalculation]
          .noncentralInstability (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .noncentralSetup
          .noncentralNonperiodicSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .noncentralCalculation
          .noncentralLimitCalculation (by simp) (by rfl)
      exact atomClaim context .noncentralInstability
        .noncentralTrajectoryNotUniformlyStable (by rfl)
          (context.framework
            |>.noncentral_nonperiodic_trajectory_is_not_uniformly_stable
              selectedSetup selectedCalculation.1
                selectedCalculation.2.1 selectedCalculation.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds noncentralRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .noncentralNonuniformInstability
      noncentralRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem finite_precision_prediction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FinitePrecisionTrajectorySetup)
    (determinism : context.framework.FiniteModelDeterminismRealization)
    (calculation : context.framework.FinitePrecisionDivergenceCalculation)
    (bridge : context.framework.PointPredictionReliabilityBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finitePrecisionPrediction := by
  have setupClaim :=
    atomClaim context .predictionSetup .finitePrecisionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .divergenceCalculation
      .finitePrecisionDivergenceCalculation (by rfl) calculation
  have determinismClaim :=
    atomClaim context .trajectoryDeterminism
      .trajectoryDeterminismRealization (by rfl) determinism
  have bridgeClaim :=
    atomClaim context .predictionBridge .pointPredictionReliabilityBridge
      (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom predictionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePredictionSetup, .supplyTrajectoryDeterminism,
        .supplyDivergenceCalculation, .supplyPredictionBridge,
        .derivePredictionLimit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePredictionSetup
        .predictionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTrajectoryDeterminism
        .trajectoryDeterminism (by decide) determinismClaim
    · exact certifyPremiseFreeStep context .supplyDivergenceCalculation
        .divergenceCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyPredictionBridge
        .predictionBridge (by decide) bridgeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePredictionLimit
          [.predictionSetup, .trajectoryDeterminism,
            .divergenceCalculation, .predictionBridge]
          .predictionLimit (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .predictionSetup
          .finitePrecisionSetup (by simp) (by rfl)
      have selectedDeterminism :=
        atomOfPremise context premises .trajectoryDeterminism
          .trajectoryDeterminismRealization (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .divergenceCalculation
          .finitePrecisionDivergenceCalculation (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremise context premises .predictionBridge
          .pointPredictionReliabilityBridge (by simp) (by rfl)
      exact atomClaim context .predictionLimit
        .sharedFinitePrecisionPredictabilityLimit (by rfl)
          (context.framework
            |>.lorenz_finite_model_realizes_shared_predictability_limit
              selectedSetup selectedDeterminism selectedCalculation
                selectedBridge)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds predictionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .finitePrecisionPrediction predictionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_numerical_method_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.NumericalMethodSetup)
    (recurrence : context.framework.FiniteMemoryRecurrenceCalculation)
    (bounded : context.framework.DissipativeStepBoundCalculation)
    (centered : context.framework.CenteredDifferenceFailureCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteNumericalMethod := by
  have setupClaim :=
    atomClaim context .methodSetup .numericalMethodSetup (by rfl) setup
  have calculationsClaim :=
    atomClaim context .methodCalculations .numericalMethodCalculations
      (by rfl) ⟨recurrence, bounded, centered⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom methodRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMethodSetup, .supplyMethodCalculations, .deriveMethodResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMethodSetup
        .methodSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMethodCalculations
        .methodCalculations (by decide) calculationsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMethodResult
          [.methodSetup, .methodCalculations]
          .methodResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .methodSetup
          .numericalMethodSetup (by simp) (by rfl)
      have selectedCalculations :=
        atomOfPremise context premises .methodCalculations
          .numericalMethodCalculations (by simp) (by rfl)
      exact atomClaim context .methodResult .numericalMethodScope
        (by rfl)
          (context.framework
            |>.finite_numerical_method_has_recurrence_bound_and_scheme_scope
              selectedSetup selectedCalculations.1
                selectedCalculations.2.1 selectedCalculations.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds methodRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .finiteNumericalMethod methodRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem three_mode_convection_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ThreeModeReductionSetup)
    (calculation : context.framework.ThreeModeReductionCalculation)
    (scope : context.framework.ReductionScopeBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeModeConvectionReduction := by
  have setupClaim :=
    atomClaim context .reductionSetup .threeModeReductionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .reductionCalculation .threeModeReductionCalculation
      (by rfl) ⟨calculation, scope⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom reductionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReductionSetup, .supplyReductionCalculation,
        .deriveReductionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateReductionSetup
        .reductionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyReductionCalculation
        .reductionCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveReductionResult
          [.reductionSetup, .reductionCalculation]
          .reductionResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .reductionSetup
          .threeModeReductionSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .reductionCalculation
          .threeModeReductionCalculation (by simp) (by rfl)
      exact atomClaim context .reductionResult
        .boundedThreeModeModelWithLimitedScope (by rfl)
          (context.framework
            |>.severe_truncation_yields_bounded_three_mode_model_with_limited_scope
              selectedSetup selectedCalculation.1 selectedCalculation.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds reductionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .threeModeConvectionReduction reductionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_numerical_evidence_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.NumericalEvidenceSetup)
    (calculation : context.framework.ReturnMapEvidenceCalculation)
    (qualification : context.framework.NumericalEvidenceQualification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedNumericalEvidence := by
  have setupClaim :=
    atomClaim context .evidenceSetup .numericalEvidenceSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .evidenceCalculation .returnMapEvidenceCalculation
      (by rfl) ⟨calculation, qualification⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom evidenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEvidenceSetup, .supplyEvidenceCalculation,
        .deriveEvidenceResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEvidenceSetup
        .evidenceSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEvidenceCalculation
        .evidenceCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveEvidenceResult
          [.evidenceSetup, .evidenceCalculation]
          .evidenceResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context premises .evidenceSetup
          .numericalEvidenceSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context premises .evidenceCalculation
          .returnMapEvidenceCalculation (by simp) (by rfl)
      exact atomClaim context .evidenceResult
        .qualifiedNonperiodicEvidence (by rfl)
          (context.framework
            |>.finite_return_map_calculation_supports_but_does_not_prove_nonperiodic_flow
              selectedSetup selectedCalculation.1 selectedCalculation.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds evidenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .qualifiedNumericalEvidence evidenceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem atmospheric_forecast_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (conditional : context.framework.AtmosphericApplicationConditional)
    (qualifications : context.framework.AtmosphericScopeQualifications) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .atmosphericForecastScope := by
  have conditionalClaim :=
    atomClaim context .atmosphereConditional
      .atmosphericApplicationConditional (by rfl) conditional
  have qualificationsClaim :=
    atomClaim context .atmosphereQualifications
      .atmosphericScopeQualifications (by rfl) qualifications
  have stepsSound :
      argument.StepsSound context.interpretAtom atmosphereRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAtmosphericConditional, .stateAtmosphericQualifications,
        .deriveAtmosphericResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAtmosphericConditional
        .atmosphereConditional (by decide) conditionalClaim
    · exact certifyPremiseFreeStep context .stateAtmosphericQualifications
        .atmosphereQualifications (by decide) qualificationsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveAtmosphericResult
          [.atmosphereConditional, .atmosphereQualifications]
          .atmosphereResult (by decide) (by decide)
      intro premises
      have selectedConditional :=
        atomOfPremise context premises .atmosphereConditional
          .atmosphericApplicationConditional (by simp) (by rfl)
      have selectedQualifications :=
        atomOfPremise context premises .atmosphereQualifications
          .atmosphericScopeQualifications (by simp) (by rfl)
      exact atomClaim context .atmosphereResult
        .qualifiedAtmosphericForecastConclusion (by rfl)
          (context.framework
            |>.atmospheric_forecast_limit_is_conditional_and_horizon_remains_open
              selectedConditional selectedQualifications)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds atmosphereRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .atmosphericForecastScope atmosphereRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (centralSetup : context.framework.CentralNonperiodicSetup)
    (centralOwnLimit : context.framework.CentralTrajectoryOwnLimitBridge)
    (centralCalculation :
      context.framework.StableLimitQuasiPeriodicityCalculation)
    (centralExclusion : context.framework.NonperiodicityExclusionBridge)
    (noncentralSetup : context.framework.NoncentralNonperiodicSetup)
    (noncentralLimit :
      context.framework.UniformStabilityLimitCalculation)
    (noncentralCalculation :
      context.framework.StableLimitQuasiPeriodicityCalculation)
    (noncentralExclusion :
      context.framework.NonperiodicityExclusionBridge)
    (predictionSetup : context.framework.FinitePrecisionTrajectorySetup)
    (predictionDeterminism :
      context.framework.FiniteModelDeterminismRealization)
    (predictionCalculation :
      context.framework.FinitePrecisionDivergenceCalculation)
    (predictionBridge : context.framework.PointPredictionReliabilityBridge)
    (methodSetup : context.framework.NumericalMethodSetup)
    (methodRecurrence : context.framework.FiniteMemoryRecurrenceCalculation)
    (methodBounded : context.framework.DissipativeStepBoundCalculation)
    (methodCentered :
      context.framework.CenteredDifferenceFailureCalculation)
    (reductionSetup : context.framework.ThreeModeReductionSetup)
    (reductionCalculation :
      context.framework.ThreeModeReductionCalculation)
    (reductionScope : context.framework.ReductionScopeBridge)
    (evidenceSetup : context.framework.NumericalEvidenceSetup)
    (evidenceCalculation : context.framework.ReturnMapEvidenceCalculation)
    (evidenceQualification :
      context.framework.NumericalEvidenceQualification)
    (atmosphericConditional :
      context.framework.AtmosphericApplicationConditional)
    (atmosphericQualifications :
      context.framework.AtmosphericScopeQualifications) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have central :=
    context.central_nonperiodic_instability_route_is_semantically_realized
      centralSetup centralOwnLimit centralCalculation centralExclusion
  have noncentral :=
    context.noncentral_nonuniform_instability_route_is_semantically_realized
      noncentralSetup noncentralLimit noncentralCalculation
        noncentralExclusion
  have prediction :=
    context.finite_precision_prediction_route_is_semantically_realized
      predictionSetup predictionDeterminism predictionCalculation
        predictionBridge
  have method :=
    context.finite_numerical_method_route_is_semantically_realized
      methodSetup methodRecurrence methodBounded methodCentered
  have reduction :=
    context.three_mode_convection_reduction_route_is_semantically_realized
      reductionSetup reductionCalculation reductionScope
  have evidence :=
    context.qualified_numerical_evidence_route_is_semantically_realized
      evidenceSetup evidenceCalculation evidenceQualification
  have atmosphere :=
    context.atmospheric_forecast_scope_route_is_semantically_realized
      atmosphericConditional atmosphericQualifications
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.centralNonperiodicInstability, .noncentralNonuniformInstability,
      .finitePrecisionPrediction, .finiteNumericalMethod,
      .threeModeConvectionReduction, .qualifiedNumericalEvidence,
      .atmosphericForecastScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact central
  · exact noncentral
  · exact prediction
  · exact method
  · exact reduction
  · exact evidence
  · exact atmosphere

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Lorenz1963
