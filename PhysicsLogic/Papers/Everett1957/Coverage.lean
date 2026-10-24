import PhysicsLogic.Papers.Everett1957
import PhysicsLogic.Papers.Everett1957.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Everett 1957

Every source-map atom receives proposition-valued paper-local semantics and
every named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Everett1957

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : EverettTypes) where
  framework : RelativeStateFramework T

namespace SemanticContext

variable {T : EverettTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .closedObserverSystemSetup =>
      context.framework.ExternalObservationProblemSetup
  | .externalObservationLimitation =>
      context.framework.ExternalObservationLimitation
  | .externalFormulationInsufficient =>
      ¬context.framework.externalObservationAvailable
          context.framework.universeSystem context.framework.closedRegime ∧
        ¬context.framework.processOneApplicable
          context.framework.universeSystem context.framework.closedRegime ∧
        ¬context.framework.approximateMeasurementCoveredGenerally
          context.framework.externalObserverDescription
            context.framework.closedRegime ∧
        ¬context.framework.closedUniverseCoveredBy
          context.framework.externalObserverDescription
            context.framework.closedRegime
  | .pureWaveTheorySetup =>
      context.framework.PureWaveTheorySetup
  | .universalCompletionCalculation =>
      context.framework.PureWaveCompletionCalculation
  | .pureProcessTwoTheory =>
      context.framework.completeMathematicalModelFor
          context.framework.universalDescription context.framework.universeSystem
            context.framework.closedRegime ∧
        context.framework.toLinearRelativeStateContext.completeness.CompleteAt
          context.framework.universalDescription context.framework.closedRegime ∧
        context.framework.linearEvolution
          context.framework.processTwoDynamics context.framework.closedRegime ∧
        context.framework.toLinearRelativeStateContext.UniversalDynamicsAt
          context.framework.processTwoDynamics context.framework.closedRegime ∧
        ¬context.framework.fundamentalCollapse
          context.framework.processTwoDynamics context.framework.closedRegime
  | .relativeStateSetup =>
      context.framework.RelativeStateSetup
  | .relativeStateCalculation =>
      context.framework.RelativeStateCalculation
  | .relativeSubsystemStates =>
      ¬context.framework.absoluteStateAssigned
          context.framework.initialCompositeState context.framework.objectSystem
            context.framework.initialObjectState context.framework.closedRegime ∧
        context.framework.relativeStateAssigned
          context.framework.initialCompositeState context.framework.objectSystem
            context.framework.firstEigenstate context.framework.observerSystem
              context.framework.firstObserverState
                context.framework.closedRegime ∧
        context.framework.relativeStateUnique
          context.framework.initialCompositeState context.framework.objectSystem
            context.framework.firstEigenstate context.framework.observerSystem
              context.framework.closedRegime ∧
        context.framework.subsystemStatesCorrelated
          context.framework.initialCompositeState context.framework.objectSystem
            context.framework.observerSystem context.framework.closedRegime ∧
          (context.framework.originalRelativeSubsystemReadout
            |>.RetainsOriginalCompositeExpansionAndRelativeSubsystemStates)
  | .goodMeasurementSetup =>
      context.framework.GoodMeasurementSetup
  | .linearMeasurementCalculation =>
      context.framework.LinearMeasurementCalculation
  | .relativeRecordInterpretation =>
      context.framework.RelativeRecordInterpretation
  | .relativeRecordsWithoutSelection =>
      context.framework.stateContainsBranch
          context.framework.correlatedMeasurementState context.framework.firstBranch
            context.framework.measurementRegime ∧
        context.framework.stateContainsBranch
          context.framework.correlatedMeasurementState context.framework.secondBranch
            context.framework.measurementRegime ∧
        context.framework.recordDefiniteRelativeTo
          context.framework.firstRecord context.framework.firstObserverState
            context.framework.firstBranch context.framework.measurementRegime ∧
        context.framework.recordDefiniteRelativeTo
          context.framework.secondRecord context.framework.secondObserverState
            context.framework.secondBranch context.framework.measurementRegime ∧
        ¬context.framework.globallySelectsSingleOutcome
          context.framework.correlatedMeasurementState
            context.framework.measurementRegime ∧
          (context.framework.originalCalibratedBranchMemoryReadout
            |>.RetainsOriginalLinearBranchMemoryAndUnequalWeights)
  | .repeatedObservationSetup =>
      context.framework.RepeatedObservationSetup
  | .repeatedObservationCalculation =>
      context.framework.RepeatedObservationCalculation
  | .branchingRepeatability =>
      context.framework.recordsAgreeWithinBranch
          context.framework.firstRecord context.framework.firstRepeatedRecord
            context.framework.firstBranch
              context.framework.repeatedObservationRegime ∧
        context.framework.recordsAgreeWithinBranch
          context.framework.secondRecord context.framework.secondRepeatedRecord
            context.framework.secondBranch
              context.framework.repeatedObservationRegime ∧
        context.framework.observerMemoryFormsBranchingTree
          context.framework.observerSystem context.framework.repeatedMeasurementState
            context.framework.repeatedObservationRegime ∧
        context.framework.allBranchesSimultaneouslyRetained
          context.framework.repeatedMeasurementState
            context.framework.repeatedObservationRegime ∧
        ¬context.framework.possibleToActualTransitionOccurs
          context.framework.repeatedMeasurementState
            context.framework.repeatedObservationRegime
  | .measureAxioms =>
      context.framework.MeasureAxioms
  | .measureUniquenessCalculation =>
      context.framework.MeasureUniquenessCalculation
  | .squareAmplitudeMeasure =>
      context.framework.SquareAmplitudeMeasureResult
  | .memorySequenceProductMeasures =>
      context.framework.MemorySequenceProductMeasures
  | .statisticalTypicalitySetup =>
      context.framework.StatisticalTypicalitySetup
  | .statisticalLimitCalculation =>
      context.framework.StatisticalTypicalityCalculation
  | .memorySequenceTypicalityBridge =>
      context.framework.MemorySequenceTypicalityBridge
  | .processOneStatisticsAlmostEverywhere =>
      context.framework.processOneIndependentWeightsRecovered
          context.framework.selectedMeasure context.framework.asymptoticRegime ∧
        context.framework.exceptionalSetHasMeasureTendingToZero
          context.framework.exceptionalSequences context.framework.selectedMeasure
            context.framework.asymptoticRegime ∧
        context.framework.processOneAveragesHoldOutside
          context.framework.exceptionalSequences context.framework.selectedMeasure
            context.framework.asymptoticRegime ∧
        context.framework.processOneStatisticsAppearValidToObserver
          context.framework.observerSystem context.framework.selectedMeasure
            context.framework.asymptoticRegime ∧
          (context.framework.originalFiniteProductMeasureReadout
            |>.RetainsOriginalProductMeasureFiniteExceptionsAndTypicalityLimit)
  | .typicalMemorySequenceProcessOneAverages =>
      ∀ sequence,
        context.framework.toTypicalitySelectionContext.typical
            context.framework.selectedMeasure sequence →
          context.framework.toTypicalitySelectionContext.hasProperty
            sequence context.framework.asymptoticRegime
  | .multipleObserverSetup =>
      context.framework.MultipleObserverSetup
  | .multipleObserverCalculation =>
      context.framework.MultipleObserverCalculation
  | .observerConsistency =>
      context.framework.observerRecordsAgree
          context.framework.observerSystem context.framework.secondObserverSystem
            context.framework.selectedObservable
              context.framework.multipleObserverRegime ∧
        ¬context.framework.repeatCorrelationPreserved
          context.framework.observerSystem context.framework.selectedObservable
            context.framework.multipleObserverRegime ∧
        ¬context.framework.remoteObservationChangesLocalRepeatResult
          context.framework.remoteMeasurementInteraction
            context.framework.remoteSystem context.framework.objectSystem
              context.framework.multipleObserverRegime ∧
          (context.framework.originalObserverInterventionReadout
            |>.RetainsOriginalAgreementLocalDisturbanceAndRemoteNoninteraction)
  | .qualifiedUniversalRealizationBridge =>
      context.framework.QualifiedUniversalRealizationBridge
  | .qualifiedConclusionSetup =>
      context.framework.QualifiedConclusionSetup
  | .qualifiedConclusionCalculation =>
      context.framework.QualifiedConclusionCalculation
  | .qualifiedRelativeStateConclusion =>
      context.framework.QualifiedConclusionResult

theorem observer_consistency_atom_retains_actual_record_access
    (context : SemanticContext T) (result : context.interpretAtom .observerConsistency) :
    context.framework.recordProcess.NonvacuousRecordComparisonAt :=
  result.1.2.2.2.2.2.2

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

/--
The square-amplitude source atom retains Everett's literal
equations-(27)-(31) formula beside the generic measure conclusion.
-/
theorem
    square_amplitude_measure_atom_retains_equations_twenty_seven_through_thirty_one
    (context : SemanticContext T)
    (result : context.interpretAtom .squareAmplitudeMeasure) :
    context.framework.EquationsTwentySevenThroughThirtyOneSquareAmplitudeFormulaAt := by
  change context.framework.SquareAmplitudeMeasureResult at result
  exact
    context.framework
      |>.square_amplitude_measure_result_retains_equations_twenty_seven_through_thirty_one
        result

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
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

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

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

theorem external_observation_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExternalObservationProblemSetup)
    (calculation : context.framework.ExternalObservationLimitation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .externalObservationLimit := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        externalObservationLimitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExternalSetup, .supplyExternalCalculation,
        .deriveExternalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateExternalSetup
        .externalSetup .closedObserverSystemSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyExternalCalculation
        .externalCalculation .externalObservationLimitation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveExternalResult
        [.externalSetup, .externalCalculation] .externalResult
        .externalFormulationInsufficient
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.external_observation_formulation_does_not_cover_closed_observer_systems
                (atomOfPremise context premises .externalSetup
                  .closedObserverSystemSetup (by simp) (by rfl))
                (atomOfPremise context premises .externalCalculation
                  .externalObservationLimitation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .externalObservationLimit
      externalObservationLimitRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem pure_wave_theory_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.PureWaveTheorySetup)
    (calculation : context.framework.PureWaveCompletionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pureWaveTheory := by
  have stepsSound :
      argument.StepsSound context.interpretAtom pureWaveTheoryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePureSetup, .supplyPureCalculation, .derivePureResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePureSetup
        .pureSetup .pureWaveTheorySetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyPureCalculation
        .pureCalculation .universalCompletionCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .derivePureResult
        [.pureSetup, .pureCalculation] .pureResult .pureProcessTwoTheory
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.pure_process_two_supplies_the_internal_closed_system_theory
                (atomOfPremise context premises .pureSetup
                  .pureWaveTheorySetup (by simp) (by rfl))
                (atomOfPremise context premises .pureCalculation
                  .universalCompletionCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .pureWaveTheory pureWaveTheoryRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem relative_state_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RelativeStateSetup)
    (calculation : context.framework.RelativeStateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeState := by
  have stepsSound :
      argument.StepsSound context.interpretAtom relativeStateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRelativeSetup, .supplyRelativeCalculation,
        .deriveRelativeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRelativeSetup
        .relativeSetup .relativeStateSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyRelativeCalculation
        .relativeCalculation .relativeStateCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveRelativeResult
        [.relativeSetup, .relativeCalculation] .relativeResult
        .relativeSubsystemStates
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.composite_formalism_yields_unique_relative_not_absolute_subsystem_state
                (atomOfPremise context premises .relativeSetup
                  .relativeStateSetup (by simp) (by rfl))
                (atomOfPremise context premises .relativeCalculation
                  .relativeStateCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .relativeState relativeStateRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem linear_measurement_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GoodMeasurementSetup)
    (calculation : context.framework.LinearMeasurementCalculation)
    (interpretation : context.framework.RelativeRecordInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearMeasurement := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        linearMeasurementRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeasurementSetup, .supplyMeasurementCalculation,
        .supplyMeasurementInterpretation, .deriveMeasurementResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMeasurementSetup
        .measurementSetup .goodMeasurementSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep
        context .supplyMeasurementCalculation
        .measurementCalculation .linearMeasurementCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep
        context .supplyMeasurementInterpretation
        .measurementInterpretation .relativeRecordInterpretation
          (by decide) (by rfl) interpretation
    · exact certifyPremiseAwareStep context .deriveMeasurementResult
        [.measurementSetup, .measurementCalculation,
          .measurementInterpretation]
        .measurementResult .relativeRecordsWithoutSelection
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.linear_measurement_produces_correlated_relative_records_without_selection
                (atomOfPremise context premises .measurementSetup
                  .goodMeasurementSetup (by simp) (by rfl))
                (atomOfPremise context premises .measurementCalculation
                  .linearMeasurementCalculation (by simp) (by rfl))
                (atomOfPremise context premises .measurementInterpretation
                  .relativeRecordInterpretation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .linearMeasurement linearMeasurementRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem repeated_branching_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RepeatedObservationSetup)
    (calculation : context.framework.RepeatedObservationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .repeatedBranching := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        repeatedBranchingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRepeatSetup, .supplyRepeatCalculation, .deriveRepeatResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRepeatSetup
        .repeatSetup .repeatedObservationSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyRepeatCalculation
        .repeatCalculation .repeatedObservationCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveRepeatResult
        [.repeatSetup, .repeatCalculation] .repeatResult
        .branchingRepeatability
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.repeated_observation_is_repeatable_within_every_retained_branch
                (atomOfPremise context premises .repeatSetup
                  .repeatedObservationSetup (by simp) (by rfl))
                (atomOfPremise context premises .repeatCalculation
                  .repeatedObservationCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .repeatedBranching repeatedBranchingRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem measure_uniqueness_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MeasureAxioms)
    (calculation : context.framework.MeasureUniquenessCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .measureUniqueness := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        measureUniquenessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeasureSetup, .supplyMeasureCalculation, .deriveMeasureResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMeasureSetup
        .measureSetup .measureAxioms
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyMeasureCalculation
        .measureCalculation .measureUniquenessCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveMeasureResult
        [.measureSetup, .measureCalculation] .measureResult
        .squareAmplitudeMeasure
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.additive_branch_conserved_measure_retains_equations_twenty_seven_through_thirty_one
                (atomOfPremise context premises .measureSetup
                  .measureAxioms (by simp) (by rfl))
                (atomOfPremise context premises .measureCalculation
                  .measureUniquenessCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .measureUniqueness measureUniquenessRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem statistical_typicality_route_is_semantically_realized
    (context : SemanticContext T)
    (measureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .measureUniqueness)
    (productMeasures : context.framework.MemorySequenceProductMeasures)
    (calculation : context.framework.StatisticalTypicalityCalculation)
    (bridge : context.framework.MemorySequenceTypicalityBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalTypicality := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        statisticalTypicalityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyTypicalityProducts, .deriveTypicalitySetup,
        .supplyTypicalityCalculation, .stateTypicalityBridge,
        .deriveTypicalityResult, .deriveTypicalSequenceResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyTypicalityProducts
        .typicalityProducts .memorySequenceProductMeasures
          (by decide) (by rfl) productMeasures
    · exact certifyPremiseAwareStep context .deriveTypicalitySetup
        [.measureResult, .typicalityProducts] .typicalitySetup
        .statisticalTypicalitySetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.square_amplitude_result_and_product_measures_establish_typicality_setup
                (atomOfPremise context premises .measureResult
                  .squareAmplitudeMeasure (by simp) (by rfl)).1
                (atomOfPremise context premises .typicalityProducts
                  .memorySequenceProductMeasures (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep
        context .supplyTypicalityCalculation
        .typicalityCalculation .statisticalLimitCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .stateTypicalityBridge
        .typicalityBridge .memorySequenceTypicalityBridge
          (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep context .deriveTypicalityResult
        [.typicalitySetup, .typicalityCalculation] .typicalityResult
        .processOneStatisticsAlmostEverywhere
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.product_measure_and_limit_recover_process_one_statistics_almost_everywhere
                (atomOfPremise context premises .typicalitySetup
                  .statisticalTypicalitySetup (by simp) (by rfl))
                (atomOfPremise context premises .typicalityCalculation
                  .statisticalLimitCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .deriveTypicalSequenceResult
        [.typicalitySetup, .typicalityCalculation, .typicalityBridge]
        .typicalSequenceResult .typicalMemorySequenceProcessOneAverages
          (by decide) (by rfl) fun premises =>
            fun sequence typical =>
              context.framework
                |>.typical_memory_sequence_inherits_process_one_averages
                  (atomOfPremise context premises .typicalitySetup
                    .statisticalTypicalitySetup (by simp) (by rfl))
                  (atomOfPremise context premises .typicalityCalculation
                    .statisticalLimitCalculation (by simp) (by rfl))
                  sequence typical
                  (atomOfPremise context premises .typicalityBridge
                    .memorySequenceTypicalityBridge (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds statisticalTypicalityRoute) := by
    intro routeId routeMem
    change routeId ∈ [.measureUniqueness] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact measureCertificate
  exact
    certifyRoute context .statisticalTypicality statisticalTypicalityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem multiple_observers_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MultipleObserverSetup)
    (calculation : context.framework.MultipleObserverCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multipleObservers := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        multipleObserversRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateObserversSetup, .supplyObserversCalculation,
        .deriveObserversResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateObserversSetup
        .observersSetup .multipleObserverSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyObserversCalculation
        .observersCalculation .multipleObserverCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveObserversResult
        [.observersSetup, .observersCalculation] .observersResult
        .observerConsistency
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.multiple_observers_agree_with_the_qualified_intervention_rules
                (atomOfPremise context premises .observersSetup
                  .multipleObserverSetup (by simp) (by rfl))
                (atomOfPremise context premises .observersCalculation
                  .multipleObserverCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .multipleObservers multipleObserversRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_conclusion_route_is_semantically_realized
    (context : SemanticContext T)
    (pureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pureWaveTheory)
    (measureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .measureUniqueness)
    (typicalityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .statisticalTypicality)
    (observersCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .multipleObservers)
    (bridge : context.framework.QualifiedUniversalRealizationBridge)
    (calculation : context.framework.QualifiedConclusionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedConclusion := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        qualifiedConclusionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyConclusionBridge, .deriveConclusionSetup,
        .supplyConclusionCalculation, .deriveConclusionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyConclusionBridge
        .conclusionBridge .qualifiedUniversalRealizationBridge
          (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep context .deriveConclusionSetup
        [.pureResult, .typicalityResult, .observersResult,
          .conclusionBridge]
        .conclusionSetup .qualifiedConclusionSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.prior_outputs_and_universal_bridge_establish_qualified_conclusion_setup
                (atomOfPremise context premises .pureResult
                  .pureProcessTwoTheory (by simp) (by rfl))
                (atomOfPremise context premises .typicalityResult
                  .processOneStatisticsAlmostEverywhere (by simp) (by rfl))
                (atomOfPremise context premises .observersResult
                  .observerConsistency (by simp) (by rfl))
                (atomOfPremise context premises .conclusionBridge
                  .qualifiedUniversalRealizationBridge (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep
        context .supplyConclusionCalculation
        .conclusionCalculation .qualifiedConclusionCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveConclusionResult
        [.conclusionSetup, .conclusionCalculation] .conclusionResult
        .qualifiedRelativeStateConclusion
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.relative_state_formulation_has_the_paper_s_qualified_scope
                (atomOfPremise context premises .conclusionSetup
                  .qualifiedConclusionSetup (by simp) (by rfl))
                (atomOfPremise context premises .conclusionCalculation
                  .qualifiedConclusionCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds qualifiedConclusionRoute) := by
    intro routeId routeMem
    change routeId ∈
      [.pureWaveTheory, .statisticalTypicality, .multipleObservers,
        .measureUniqueness] at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact pureCertificate
    · exact typicalityCertificate
    · exact observersCertificate
    · exact measureCertificate
  exact
    certifyRoute context .qualifiedConclusion qualifiedConclusionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (externalSetup : context.framework.ExternalObservationProblemSetup)
    (externalCalculation : context.framework.ExternalObservationLimitation)
    (pureSetup : context.framework.PureWaveTheorySetup)
    (pureCalculation : context.framework.PureWaveCompletionCalculation)
    (relativeSetup : context.framework.RelativeStateSetup)
    (relativeCalculation : context.framework.RelativeStateCalculation)
    (measurementSetup : context.framework.GoodMeasurementSetup)
    (measurementCalculation : context.framework.LinearMeasurementCalculation)
    (measurementInterpretation : context.framework.RelativeRecordInterpretation)
    (repeatSetup : context.framework.RepeatedObservationSetup)
    (repeatCalculation : context.framework.RepeatedObservationCalculation)
    (measureSetup : context.framework.MeasureAxioms)
    (measureCalculation : context.framework.MeasureUniquenessCalculation)
    (typicalityProducts : context.framework.MemorySequenceProductMeasures)
    (typicalityCalculation : context.framework.StatisticalTypicalityCalculation)
    (typicalityBridge : context.framework.MemorySequenceTypicalityBridge)
    (observersSetup : context.framework.MultipleObserverSetup)
    (observersCalculation : context.framework.MultipleObserverCalculation)
    (conclusionBridge : context.framework.QualifiedUniversalRealizationBridge)
    (conclusionCalculation : context.framework.QualifiedConclusionCalculation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have externalCertificate :=
    external_observation_limit_route_is_semantically_realized
      context externalSetup externalCalculation
  have pureCertificate :=
    pure_wave_theory_route_is_semantically_realized
      context pureSetup pureCalculation
  have relativeCertificate :=
    relative_state_route_is_semantically_realized
      context relativeSetup relativeCalculation
  have measurementCertificate :=
    linear_measurement_route_is_semantically_realized
      context measurementSetup measurementCalculation measurementInterpretation
  have repeatCertificate :=
    repeated_branching_route_is_semantically_realized
      context repeatSetup repeatCalculation
  have measureCertificate :=
    measure_uniqueness_route_is_semantically_realized
      context measureSetup measureCalculation
  have typicalityCertificate :=
    statistical_typicality_route_is_semantically_realized
      context measureCertificate typicalityProducts
        typicalityCalculation typicalityBridge
  have observersCertificate :=
    multiple_observers_route_is_semantically_realized
      context observersSetup observersCalculation
  have conclusionCertificate :=
    qualified_conclusion_route_is_semantically_realized
      context pureCertificate measureCertificate typicalityCertificate
        observersCertificate conclusionBridge conclusionCalculation
  intro routeId
  cases routeId with
  | externalObservationLimit => exact externalCertificate
  | pureWaveTheory => exact pureCertificate
  | relativeState => exact relativeCertificate
  | linearMeasurement => exact measurementCertificate
  | repeatedBranching => exact repeatCertificate
  | measureUniqueness => exact measureCertificate
  | statisticalTypicality => exact typicalityCertificate
  | multipleObservers => exact observersCertificate
  | qualifiedConclusion => exact conclusionCertificate

end SemanticContext

end PhysicsLogic.Papers.Everett1957
