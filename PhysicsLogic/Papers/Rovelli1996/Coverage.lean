import PhysicsLogic.Papers.Rovelli1996
import PhysicsLogic.Papers.Rovelli1996.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Rovelli 1996

Every source-map atom is interpreted by paper-local semantics, and every
declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rovelli1996

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : RovelliTypes) where
  framework : RelationalFramework T

namespace SemanticContext

variable {T : RovelliTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .thirdPersonMeasurementSetup =>
      context.framework.ThirdPersonMeasurementSetup
  | .thirdPersonLinearCalculation =>
      context.framework.ThirdPersonLinearCalculation
  | .relativeRecordInterpretation =>
      context.framework.RelativeRecordInterpretation
  | .correlatedRelativeRecords =>
      context.framework.stateContainsAlternative
          context.framework.correlatedState context.framework.firstAlternative
            context.framework.measurementRegime ∧
        context.framework.stateContainsAlternative
          context.framework.correlatedState context.framework.secondAlternative
            context.framework.measurementRegime ∧
        context.framework.alternativeCorrelates
          context.framework.correlatedState context.framework.firstAlternative
            context.framework.firstEigenstate
              context.framework.firstObserverState context.framework.firstRecord
                context.framework.measurementRegime ∧
        context.framework.alternativeCorrelates
          context.framework.correlatedState context.framework.secondAlternative
            context.framework.secondEigenstate
              context.framework.secondObserverState
                context.framework.secondRecord
                  context.framework.measurementRegime ∧
        context.framework.recordDefiniteRelativeTo context.framework.firstRecord
          context.framework.firstObserverState context.framework.firstAlternative
            context.framework.measurementRegime ∧
        context.framework.recordDefiniteRelativeTo
          context.framework.secondRecord context.framework.secondObserverState
            context.framework.secondAlternative
              context.framework.measurementRegime ∧
        ¬context.framework.globallySelectsSingleOutcome
          context.framework.correlatedState context.framework.measurementRegime
  | .observerRelativeDescriptionSetup =>
      context.framework.ObserverRelativeDescriptionSetup
  | .observerRelativeDescriptionCalculation =>
      context.framework.ObserverRelativeDescriptionCalculation
  | .distinctRelativeDescriptions =>
      context.framework.stateAssignedRelativeTo
          context.framework.relationalDescription
            context.framework.firstEigenstate context.framework.targetSystem
              context.framework.firstObserver
                context.framework.measurementRegime ∧
        context.framework.quantityValueRelativeTo
          context.framework.selectedObservable context.framework.firstValue
            context.framework.targetSystem context.framework.firstObserver
              context.framework.measurementRegime ∧
        context.framework.stateAssignedRelativeTo
          context.framework.relationalDescription
            context.framework.correlatedState context.framework.combinedSystem
              context.framework.secondObserver
                context.framework.measurementRegime ∧
        context.framework.descriptionsDifferForEvent
          context.framework.relationalDescription context.framework.firstObserver
            context.framework.secondObserver
              context.framework.measurementRegime ∧
        ¬context.framework.stateAssignedAbsolutely
          context.framework.relationalDescription
            context.framework.firstEigenstate context.framework.targetSystem
              context.framework.measurementRegime
  | .correlationInformationSetup =>
      context.framework.CorrelationInformationSetup
  | .correlationInformationCalculation =>
      context.framework.CorrelationInformationCalculation
  | .measurementKnownWithoutOutcome =>
      context.framework.observerKnowsMeasurementOccurred
          context.framework.secondObserver context.framework.firstObserver
            context.framework.measurementRegime ∧
        context.framework.observerHasInformation
          context.framework.secondObserver context.framework.selectedInformation
            context.framework.combinedSystem
              context.framework.measurementRegime ∧
        ¬context.framework.observerKnowsOutcome
          context.framework.secondObserver context.framework.firstObserver
            context.framework.firstValue context.framework.measurementRegime ∧
        ¬context.framework.observerKnowsOutcome
          context.framework.secondObserver context.framework.firstObserver
            context.framework.secondValue context.framework.measurementRegime
  | .observerComparisonSetup =>
      context.framework.ObserverComparisonSetup
  | .observerComparisonCalculation =>
      context.framework.ObserverComparisonCalculation
  | .consistentComparisonRecords =>
      context.framework.observersPhysicallyCompare
          context.framework.comparisonInteraction
            context.framework.firstObserver context.framework.secondObserver
              context.framework.comparisonRegime ∧
        context.framework.comparisonResultsAgree
          context.framework.firstObserver context.framework.secondObserver
            context.framework.selectedObservable
              context.framework.comparisonRegime
  | .informationPostulates =>
      context.framework.InformationPostulates
  | .reconstructionSuperpositionInput =>
      context.framework.ReconstructionSuperpositionInput
  | .reconstructionSupplementaryInput =>
      context.framework.ReconstructionSupplementaryInput
  | .reconstructionCalculation =>
      context.framework.QualifiedReconstructionCalculation
  | .qualifiedReconstruction =>
      context.framework.hilbertFormalismRecovered
          context.framework.reconstructionRegime ∧
        context.framework.reconstructionFiniteDimensional
          context.framework.reconstructionRegime ∧
        ¬context.framework.reconstructionFullyRigorous
          context.framework.reconstructionRegime
  | .relationalCommitmentInputs =>
      context.framework.RelationalCommitmentInputs
  | .relationalStateAssignment =>
      context.framework.toRelationalAssignmentContext.RelationalStateAssignmentAt
        context.framework.relationalDescription
          context.framework.universalDynamics context.framework.measurementRegime

theorem comparison_atom_retains_actual_record_access
    (context : SemanticContext T) (result : context.interpretAtom .consistentComparisonRecords) :
    context.framework.comparisonProcess.NonvacuousRecordComparisonAt :=
  result.2.2.2.2.2.2.2

theorem information_atom_retains_actual_correlation_projector
    (context : SemanticContext T) (result : context.interpretAtom .measurementKnownWithoutOutcome) :
    PhysicsLogic.Framework.CoherentRecordMeasurement.HasCertainCorrelation
      (context.framework.measuredRecordCoefficientsAt context.framework.secondObserver
        context.framework.correlatedState) :=
  result.1.2.2.2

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

theorem third_person_measurement_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ThirdPersonMeasurementSetup)
    (calculation : context.framework.ThirdPersonLinearCalculation)
    (interpretation : context.framework.RelativeRecordInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thirdPersonMeasurement := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        thirdPersonMeasurementRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeasurementSetup, .supplyMeasurementCalculation,
        .stateMeasurementInterpretation, .deriveMeasurementResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMeasurementSetup
        .measurementSetup .thirdPersonMeasurementSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyMeasurementCalculation
        .measurementCalculation .thirdPersonLinearCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .stateMeasurementInterpretation
        .measurementInterpretation .relativeRecordInterpretation
          (by decide) (by rfl) interpretation
    · exact certifyPremiseAwareStep context .deriveMeasurementResult
        [.measurementSetup, .measurementCalculation,
          .measurementInterpretation]
        .measurementResult .correlatedRelativeRecords
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.third_person_linear_measurement_yields_correlated_relative_records
                (atomOfPremise context premises .measurementSetup
                  .thirdPersonMeasurementSetup (by simp) (by rfl))
                (atomOfPremise context premises .measurementCalculation
                  .thirdPersonLinearCalculation (by simp) (by rfl))
                (atomOfPremise context premises .measurementInterpretation
                  .relativeRecordInterpretation (by simp) (by rfl))
  exact certifyIndependentRoute
    context .thirdPersonMeasurement thirdPersonMeasurementRoute
      (by rfl) (by rfl) stepsSound (by decide) (by decide) (by decide)

theorem relative_descriptions_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ObserverRelativeDescriptionSetup)
    (calculation : context.framework.ObserverRelativeDescriptionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeDescriptions := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        relativeDescriptionsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRelativeSetup, .supplyRelativeCalculation,
        .deriveRelativeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRelativeSetup
        .relativeSetup .observerRelativeDescriptionSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyRelativeCalculation
        .relativeCalculation .observerRelativeDescriptionCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveRelativeResult
        [.relativeSetup, .relativeCalculation]
        .relativeResult .distinctRelativeDescriptions
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.same_event_admits_distinct_correct_relative_descriptions
                (atomOfPremise context premises .relativeSetup
                  .observerRelativeDescriptionSetup (by simp) (by rfl))
                (atomOfPremise context premises .relativeCalculation
                  .observerRelativeDescriptionCalculation (by simp) (by rfl))
  exact certifyIndependentRoute
    context .relativeDescriptions relativeDescriptionsRoute
      (by rfl) (by rfl) stepsSound (by decide) (by decide) (by decide)

theorem correlation_information_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CorrelationInformationSetup)
    (calculation : context.framework.CorrelationInformationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationInformation := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        correlationInformationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInformationSetup, .supplyInformationCalculation,
        .deriveInformationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateInformationSetup
        .informationSetup .correlationInformationSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyInformationCalculation
        .informationCalculation .correlationInformationCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveInformationResult
        [.informationSetup, .informationCalculation]
        .informationResult .measurementKnownWithoutOutcome
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.correlation_reveals_measurement_without_revealing_outcome
                (atomOfPremise context premises .informationSetup
                  .correlationInformationSetup (by simp) (by rfl))
                (atomOfPremise context premises .informationCalculation
                  .correlationInformationCalculation (by simp) (by rfl))
  exact certifyIndependentRoute
    context .correlationInformation correlationInformationRoute
      (by rfl) (by rfl) stepsSound (by decide) (by decide) (by decide)

theorem observer_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ObserverComparisonSetup)
    (calculation : context.framework.ObserverComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observerComparison := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        observerComparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateComparisonSetup, .supplyComparisonCalculation,
        .deriveComparisonResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateComparisonSetup
        .comparisonSetup .observerComparisonSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyComparisonCalculation
        .comparisonCalculation .observerComparisonCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveComparisonResult
        [.comparisonSetup, .comparisonCalculation]
        .comparisonResult .consistentComparisonRecords
          (by decide) (by rfl) fun premises =>
            context.framework.physical_comparison_yields_consistent_records
              (atomOfPremise context premises .comparisonSetup
                .observerComparisonSetup (by simp) (by rfl))
              (atomOfPremise context premises .comparisonCalculation
                .observerComparisonCalculation (by simp) (by rfl))
  exact certifyIndependentRoute
    context .observerComparison observerComparisonRoute
      (by rfl) (by rfl) stepsSound (by decide) (by decide) (by decide)

theorem qualified_reconstruction_route_is_semantically_realized
    (context : SemanticContext T)
    (postulates : context.framework.InformationPostulates)
    (superposition : context.framework.ReconstructionSuperpositionInput)
    (supplements : context.framework.ReconstructionSupplementaryInput)
    (calculation : context.framework.QualifiedReconstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedReconstruction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        qualifiedReconstructionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReconstructionSetup, .stateReconstructionSuperposition,
        .stateReconstructionSupplements, .supplyReconstructionCalculation,
        .deriveReconstructionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateReconstructionSetup
        .reconstructionSetup .informationPostulates
          (by decide) (by rfl) postulates
    · exact certifyPremiseFreeAtomStep context
        .stateReconstructionSuperposition .reconstructionSuperposition
        .reconstructionSuperpositionInput
          (by decide) (by rfl) superposition
    · exact certifyPremiseFreeAtomStep context
        .stateReconstructionSupplements .reconstructionSupplements
        .reconstructionSupplementaryInput
          (by decide) (by rfl) supplements
    · exact certifyPremiseFreeAtomStep context .supplyReconstructionCalculation
        .reconstructionCalculation .reconstructionCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveReconstructionResult
        [.reconstructionSetup, .reconstructionSuperposition,
          .reconstructionSupplements, .reconstructionCalculation]
        .reconstructionResult .qualifiedReconstruction
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.information_postulates_support_only_qualified_reconstruction
                (atomOfPremise context premises .reconstructionSetup
                  .informationPostulates (by simp) (by rfl))
                (atomOfPremise context premises .reconstructionSuperposition
                  .reconstructionSuperpositionInput (by simp) (by rfl))
                (atomOfPremise context premises .reconstructionSupplements
                  .reconstructionSupplementaryInput (by simp) (by rfl))
                (atomOfPremise context premises .reconstructionCalculation
                  .reconstructionCalculation (by simp) (by rfl))
  exact certifyIndependentRoute
    context .qualifiedReconstruction qualifiedReconstructionRoute
      (by rfl) (by rfl) stepsSound (by decide) (by decide) (by decide)

theorem relational_commitment_route_is_semantically_realized
    (context : SemanticContext T)
    (inputs : context.framework.RelationalCommitmentInputs) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relationalCommitment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        relationalCommitmentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCommitmentSetup, .deriveCommitmentResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateCommitmentSetup
        .commitmentSetup .relationalCommitmentInputs
          (by decide) (by rfl) inputs
    · exact certifyPremiseAwareStep context .deriveCommitmentResult
        [.commitmentSetup] .commitmentResult .relationalStateAssignment
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.paper_commitments_realize_relational_state_assignment
                (atomOfPremise context premises .commitmentSetup
                  .relationalCommitmentInputs (by simp) (by rfl))
  exact certifyIndependentRoute
    context .relationalCommitment relationalCommitmentRoute
      (by rfl) (by rfl) stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (measurement :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thirdPersonMeasurement)
    (relative :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeDescriptions)
    (information :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .correlationInformation)
    (comparison :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observerComparison)
    (reconstruction :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedReconstruction)
    (commitment :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relationalCommitment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.Rovelli1996
