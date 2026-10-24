import PhysicsLogic.Papers.EPR1935
import PhysicsLogic.Papers.EPR1935.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Einstein-Podolsky-Rosen 1935

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EPR1935

open PhysicsLogic.Logic

structure SemanticContext (T : EPRTypes) where
  framework : CompletenessFramework T

namespace SemanticContext

variable {T : EPRTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .empiricalCorrectnessCriterion =>
      context.framework.EmpiricalCorrectnessCriterion
  | .satisfactionRequiresCorrectnessAndCompleteness =>
      context.framework.SatisfactionRequiresCorrectnessAndCompleteness
  | .completenessQuestionSelectedForStudy =>
      context.framework.CompletenessQuestionSelectedForStudy
  | .sufficientRealityCriterion =>
      context.framework.ProcedureRelativeRealityCriterion
  | .completenessCondition =>
      context.framework.CompletenessCondition
  | .singleSystemQuantumCalculation =>
      context.framework.SingleSystemQuantumCalculation
  | .singleSystemRepresentationObstructionCalculation =>
      context.framework.SingleSystemRepresentationObstructionCalculation
  | .wavefunctionAlternative =>
      ¬context.framework.completenessContext.CompleteAt
          context.framework.wavefunctionDescription
            context.framework.selectedRegime ∨
        ¬(context.framework.physicallyAdmissible
            context.framework.firstRemoteQuantity
              context.framework.selectedRegime ∧
          context.framework.physicallyAdmissible
            context.framework.secondRemoteQuantity
              context.framework.selectedRegime)
  | .separatedSystemsSetup =>
      context.framework.SeparatedSystemsSetup
  | .conditionalStateCalculation =>
      context.framework.ConditionalStateCalculation
  | .concretePositionMomentumCalculation =>
      context.framework.ConcretePositionMomentumCalculation
  | .remoteCorrelationCalculation =>
      context.framework.RemoteCorrelationCalculation
  | .predictionReadoutPrinciple =>
      context.framework.RemotePredictionReadoutPrinciple
  | .separationNonDisturbancePrinciple =>
      context.framework.SeparationNonDisturbancePrinciple
  | .sharedRemoteCorrelationPrediction =>
      context.framework.toRemoteCorrelationPredictionContext
        |>.EstablishedRemoteCorrelationPrediction
  | .sameRemoteRealityTransferPrinciple =>
      context.framework.SameRemoteRealityTransferPrinciple
  | .commonRemoteRealityBridge =>
      context.framework.CommonRemoteRealityBridge
  | .jointRepresentationObstructionCalculation =>
      context.framework.JointRepresentationObstructionCalculation
  | .wavefunctionDescriptionIncomplete =>
      ¬context.framework.completenessContext.CompleteAt
        context.framework.wavefunctionDescription
          context.framework.selectedRegime
  | .simultaneousMeasurementRealityRestriction =>
      context.framework.SimultaneousMeasurementRealityRestriction
  | .distantChoiceDependenceCalculation =>
      context.framework.DistantChoiceDependenceCalculation
  | .distantChoiceDependenceResult =>
      context.framework.DistantChoiceDependenceResult
  | .reasonableRealityExcludesDistantChoiceDependence =>
      context.framework.ReasonableRealityExcludesDistantChoiceDependence
  | .simultaneousMeasurementObjectionRejected =>
      ¬context.framework.SimultaneousMeasurementRealityRestriction
  | .alternativeTheoryAssessment =>
      context.framework.AlternativeTheoryAssessment
  | .completeAlternativeTheoryNotSupplied =>
      ¬context.framework.completeAlternativeTheorySupplied
        context.framework.selectedRegime
  | .completeAlternativeTheoryExpected =>
      context.framework.completeAlternativeTheoryExpected
        context.framework.selectedRegime

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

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

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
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
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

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

theorem criteria_route_is_semantically_realized
    (context : SemanticContext T)
    (satisfaction :
      context.framework.SatisfactionRequiresCorrectnessAndCompleteness)
    (selectedQuestion :
      context.framework.CompletenessQuestionSelectedForStudy)
    (criterion :
      context.framework.ProcedureRelativeRealityCriterion) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .criteria := by
  have correctness :=
    context.framework
      |>.empirical_correctness_is_agreement_between_conclusions_and_experience
  have completeness :=
    context.framework
      |>.completeness_condition_requires_reality_element_and_represents_every_one
  have correctnessClaim :=
    atomClaim context .correctnessCriterion
      .empiricalCorrectnessCriterion (by rfl) correctness
  have satisfactionClaim :=
    atomClaim context .satisfactionRequirement
      .satisfactionRequiresCorrectnessAndCompleteness
        (by rfl) satisfaction
  have selectedQuestionClaim :=
    atomClaim context .selectedQuestionScope
      .completenessQuestionSelectedForStudy
        (by rfl) selectedQuestion
  have criterionClaim :=
    atomClaim context .realityCriterion .sufficientRealityCriterion
      (by rfl) criterion
  have completenessClaim :=
    atomClaim context .completenessCondition .completenessCondition
      (by rfl) completeness
  have stepsSound :
      argument.StepsSound context.interpretAtom criteriaRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.defineEmpiricalCorrectness, .stateSatisfactionRequirement,
        .stateSelectedQuestionScope, .stateRealityCriterion,
        .defineCompletenessCondition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .defineEmpiricalCorrectness
        .correctnessCriterion (by decide) correctnessClaim
    · exact certifyPremiseFreeStep context .stateSatisfactionRequirement
        .satisfactionRequirement (by decide) satisfactionClaim
    · exact certifyPremiseFreeStep context .stateSelectedQuestionScope
        .selectedQuestionScope (by decide) selectedQuestionClaim
    · exact certifyPremiseFreeStep context .stateRealityCriterion
        .realityCriterion (by decide) criterionClaim
    · exact certifyPremiseFreeStep context .defineCompletenessCondition
        .completenessCondition (by decide) completenessClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds criteriaRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .criteria criteriaRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem single_system_alternative_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.SingleSystemQuantumCalculation)
    (obstructionCalculation :
      context.framework.SingleSystemRepresentationObstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singleSystemAlternative := by
  have calculationClaim :=
    atomClaim context .singleSystemCalculation
      .singleSystemQuantumCalculation (by rfl) calculation
  have obstructionClaim :=
    atomClaim context .singleSystemObstructionCalculation
      .singleSystemRepresentationObstructionCalculation
        (by rfl) obstructionCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom singleSystemRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySingleSystemCalculation,
        .supplySingleSystemObstructionCalculation,
        .deriveAlternative]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplySingleSystemCalculation
        .singleSystemCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .supplySingleSystemObstructionCalculation
        .singleSystemObstructionCalculation (by decide) obstructionClaim
    · apply certifyPremiseAwareStep context .deriveAlternative
        [.singleSystemCalculation, .singleSystemObstructionCalculation]
          .alternativeResult (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.singleSystemCalculation, .singleSystemObstructionCalculation]
          premises .singleSystemCalculation .singleSystemQuantumCalculation
            (by simp) (by rfl)
      have obstructionFromPremises := atomOfPremise context
        [.singleSystemCalculation, .singleSystemObstructionCalculation]
          premises .singleSystemObstructionCalculation
            .singleSystemRepresentationObstructionCalculation
              (by simp) (by rfl)
      exact atomClaim context .alternativeResult .wavefunctionAlternative
        (by rfl)
        (context.framework
          |>.noncommuting_single_system_example_yields_papers_alternative
            calculationFromPremises obstructionFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds singleSystemRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .singleSystemAlternative
      singleSystemRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem separated_conditional_states_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SeparatedSystemsSetup)
    (conditional : context.framework.ConditionalStateCalculation)
    (concrete : context.framework.ConcretePositionMomentumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .separatedConditionalStates := by
  have setupClaim :=
    atomClaim context .separatedSetup .separatedSystemsSetup
      (by rfl) setup
  have conditionalClaim :=
    atomClaim context .conditionalCalculation .conditionalStateCalculation
      (by rfl) conditional
  have concreteClaim :=
    atomClaim context .concretePairCalculation
      .concretePositionMomentumCalculation (by rfl) concrete
  have stepsSound :
      argument.StepsSound context.interpretAtom separatedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSeparatedSetup, .supplyConditionalCalculation,
        .supplyConcretePairCalculation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSeparatedSetup
        .separatedSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyConditionalCalculation
        .conditionalCalculation (by decide) conditionalClaim
    · exact certifyPremiseFreeStep context .supplyConcretePairCalculation
        .concretePairCalculation (by decide) concreteClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds separatedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .separatedConditionalStates
      separatedRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem separated_conditional_states_retain_equations_seven_through_eighteen
    (context : SemanticContext T)
    (conditional : context.framework.ConditionalStateCalculation)
    (concrete : context.framework.ConcretePositionMomentumCalculation) :
    context.framework.EquationsSevenThroughEighteenFormulaPackageAt :=
  context.framework
    |>.conditional_and_concrete_calculations_retain_equations_seven_through_eighteen
      conditional concrete

theorem separated_conditional_states_retain_nonzero_distributional_idealization
    (context : SemanticContext T)
    (conditional : context.framework.ConditionalStateCalculation)
    (concrete : context.framework.ConcretePositionMomentumCalculation) :
    (context.framework.conditionalWavefunctionFormulaReadout
        |>.FormulaDomainAt) /\
      (context.framework.conditionalWavefunctionFormulaReadout
          |>.DistributionalContinuumSemanticsAt) /\
        (context.framework.conditionalWavefunctionFormulaReadout
            |>.JointContinuumDistributionNontrivialAt) /\
          (context.framework.conditionalWavefunctionFormulaReadout
              |>.DistributionalIdealizationScopeAt) := by
  have formulas :=
    context.framework
      |>.conditional_and_concrete_calculations_retain_equations_seven_through_eighteen
        conditional concrete
  have semantics :=
    context.framework
      |>.concrete_position_momentum_calculation_retains_distributional_semantics
        concrete
  have nonzeroIdeal :=
    context.framework
      |>.concrete_position_momentum_calculation_retains_nonzero_ideal_state
        concrete
  exact ⟨formulas.1.1, semantics, nonzeroIdeal.1, nonzeroIdeal.2⟩

theorem separated_conditional_states_realize_shared_distributional_idealization
    (context : SemanticContext T)
    (conditional : context.framework.ConditionalStateCalculation)
    (concrete : context.framework.ConcretePositionMomentumCalculation) :
    PhysicsLogic.Framework.RemoteCorrelationPredictionContext.Countermodels.PhysicalEPRDistributionalContinuumIdealizationAt
      context.framework.toSourceValuedDistributionalIdealizationReadout :=
  context.framework
    |>.concrete_position_momentum_calculation_realizes_shared_distributional_scope
      conditional concrete

theorem remote_prediction_route_is_semantically_realized
    (context : SemanticContext T)
    (separatedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .separatedConditionalStates)
    (prediction : context.framework.RemotePredictionReadoutPrinciple)
    (nonDisturbance :
      context.framework.SeparationNonDisturbancePrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .remotePrediction := by
  have predictionClaim :=
    atomClaim context .predictionPrinciple .predictionReadoutPrinciple
      (by rfl) prediction
  have nonDisturbanceClaim :=
    atomClaim context .nonDisturbancePrinciple
      .separationNonDisturbancePrinciple (by rfl) nonDisturbance
  have stepsSound :
      argument.StepsSound
        context.interpretAtom remotePredictionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.deriveRemoteCorrelations, .statePredictionPrinciple,
        .stateNonDisturbancePrinciple, .realizeSharedPrediction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .deriveRemoteCorrelations
        [.conditionalCalculation, .concretePairCalculation]
          .remoteCorrelationCalculation (by decide)
      intro premises
      have conditionalFromPremises := atomOfPremise context
        [.conditionalCalculation, .concretePairCalculation]
          premises .conditionalCalculation .conditionalStateCalculation
            (by simp) (by rfl)
      have concreteFromPremises := atomOfPremise context
        [.conditionalCalculation, .concretePairCalculation]
          premises .concretePairCalculation .concretePositionMomentumCalculation
            (by simp) (by rfl)
      exact atomClaim context .remoteCorrelationCalculation
        .remoteCorrelationCalculation (by rfl)
        (context.framework
          |>.conditional_states_and_concrete_pair_establish_remote_correlations
            conditionalFromPremises concreteFromPremises)
    · exact certifyPremiseFreeStep context .statePredictionPrinciple
        .predictionPrinciple (by decide) predictionClaim
    · exact certifyPremiseFreeStep context .stateNonDisturbancePrinciple
        .nonDisturbancePrinciple (by decide) nonDisturbanceClaim
    · apply certifyPremiseAwareStep context .realizeSharedPrediction
        [.separatedSetup, .remoteCorrelationCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple]
        .sharedPredictionResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.separatedSetup, .remoteCorrelationCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple]
          premises .separatedSetup .separatedSystemsSetup
            (by simp) (by rfl)
      have correlationsFromPremises := atomOfPremise context
        [.separatedSetup, .remoteCorrelationCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple]
          premises .remoteCorrelationCalculation .remoteCorrelationCalculation
            (by simp) (by rfl)
      have predictionFromPremises := atomOfPremise context
        [.separatedSetup, .remoteCorrelationCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple]
          premises .predictionPrinciple .predictionReadoutPrinciple
            (by simp) (by rfl)
      have nonDisturbanceFromPremises := atomOfPremise context
        [.separatedSetup, .remoteCorrelationCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple]
          premises .nonDisturbancePrinciple .separationNonDisturbancePrinciple
            (by simp) (by rfl)
      exact atomClaim context .sharedPredictionResult
        .sharedRemoteCorrelationPrediction (by rfl)
        (context.framework
          |>.epr_remote_prediction_realizes_shared_correlation_route
            setupFromPremises correlationsFromPremises
              predictionFromPremises nonDisturbanceFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds remotePredictionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.separatedConditionalStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact separatedCertificate
  exact
    certifyRoute context .remotePrediction
      remotePredictionRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem common_remote_reality_route_is_semantically_realized
    (context : SemanticContext T)
    (separatedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .separatedConditionalStates)
    (sameRealityTransfer :
      context.framework.SameRemoteRealityTransferPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .commonRemoteReality := by
  have transferClaim :=
    atomClaim context .sameRealityTransferPrinciple
      .sameRemoteRealityTransferPrinciple (by rfl) sameRealityTransfer
  have stepsSound :
      argument.StepsSound context.interpretAtom commonRealityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSameRealityTransferPrinciple, .deriveCommonRemoteReality]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateSameRealityTransferPrinciple
        .sameRealityTransferPrinciple (by decide) transferClaim
    · apply certifyPremiseAwareStep context .deriveCommonRemoteReality
        [.conditionalCalculation, .sameRealityTransferPrinciple]
          .commonRealityBridge (by decide)
      intro premises
      have conditionalFromPremises := atomOfPremise context
        [.conditionalCalculation, .sameRealityTransferPrinciple]
          premises .conditionalCalculation .conditionalStateCalculation
            (by simp) (by rfl)
      have transferFromPremises := atomOfPremise context
        [.conditionalCalculation, .sameRealityTransferPrinciple]
          premises .sameRealityTransferPrinciple
            .sameRemoteRealityTransferPrinciple
              (by simp) (by rfl)
      exact atomClaim context .commonRealityBridge .commonRemoteRealityBridge
        (by rfl)
        (context.framework
          |>.conditional_states_and_same_reality_transfer_establish_common_remote_reality
            conditionalFromPremises transferFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds commonRealityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.separatedConditionalStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact separatedCertificate
  exact
    certifyRoute context .commonRemoteReality commonRealityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem incompleteness_route_is_semantically_realized
    (context : SemanticContext T)
    (criteriaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .criteria)
    (separatedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .separatedConditionalStates)
    (remoteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .remotePrediction)
    (commonRealityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .commonRemoteReality)
    (obstruction :
      context.framework.JointRepresentationObstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .incompleteness := by
  have obstructionClaim :=
    atomClaim context .obstructionCalculation
      .jointRepresentationObstructionCalculation (by rfl) obstruction
  have stepsSound :
      argument.StepsSound context.interpretAtom incompletenessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyObstructionCalculation, .deriveIncompleteness]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyObstructionCalculation
        .obstructionCalculation (by decide) obstructionClaim
    · apply certifyPremiseAwareStep context .deriveIncompleteness
        [.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation]
        .incompletenessResult (by decide)
      intro premises
      have criterionFromPremises := atomOfPremise context
        [.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation]
          premises .realityCriterion .sufficientRealityCriterion
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation]
          premises .separatedSetup .separatedSystemsSetup
            (by simp) (by rfl)
      have conditionalFromPremises := atomOfPremise context
        [.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation]
          premises .conditionalCalculation .conditionalStateCalculation
            (by simp) (by rfl)
      have concreteFromPremises := atomOfPremise context
        [.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation]
          premises .concretePairCalculation
            .concretePositionMomentumCalculation
              (by simp) (by rfl)
      have predictionFromPremises := atomOfPremise context
        [.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation]
          premises .predictionPrinciple .predictionReadoutPrinciple
            (by simp) (by rfl)
      have nonDisturbanceFromPremises := atomOfPremise context
        [.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation]
          premises .nonDisturbancePrinciple
            .separationNonDisturbancePrinciple
              (by simp) (by rfl)
      have commonRealityFromPremises := atomOfPremise context
        [.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation]
          premises .commonRealityBridge .commonRemoteRealityBridge
            (by simp) (by rfl)
      have obstructionFromPremises := atomOfPremise context
        [.realityCriterion, .separatedSetup,
          .conditionalCalculation, .concretePairCalculation,
          .predictionPrinciple, .nonDisturbancePrinciple,
          .commonRealityBridge, .obstructionCalculation]
          premises .obstructionCalculation
            .jointRepresentationObstructionCalculation
              (by simp) (by rfl)
      exact atomClaim context .incompletenessResult
        .wavefunctionDescriptionIncomplete (by rfl)
        (context.framework
          |>.separated_correlations_and_reality_criterion_exclude_completeness
            setupFromPremises conditionalFromPremises concreteFromPremises
              predictionFromPremises nonDisturbanceFromPremises
                criterionFromPremises commonRealityFromPremises
                  obstructionFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds incompletenessRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.criteria, .remotePrediction, .commonRemoteReality,
          .separatedConditionalStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact criteriaCertificate
    · exact remoteCertificate
    · exact commonRealityCertificate
    · exact separatedCertificate
  exact
    certifyRoute context .incompleteness incompletenessRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem simultaneous_measurement_objection_route_is_semantically_realized
    (context : SemanticContext T)
    (separatedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .separatedConditionalStates)
    (remoteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .remotePrediction)
    (dependence : context.framework.DistantChoiceDependenceCalculation)
    (realityIndependent :
      context.framework.ReasonableRealityExcludesDistantChoiceDependence) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .simultaneousMeasurementObjection := by
  have dependenceCalculationClaim :=
    atomClaim context .dependenceCalculation
      .distantChoiceDependenceCalculation (by rfl) dependence
  have independenceClaim :=
    atomClaim context .realityIndependence
      .reasonableRealityExcludesDistantChoiceDependence
        (by rfl) realityIndependent
  have stepsSound :
      argument.StepsSound context.interpretAtom objectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSimultaneousRestriction, .supplyDependenceCalculation,
        .deriveDistantChoiceDependence, .stateRealityIndependence,
        .rejectObjection]
    have stepIdsNodup : argument.stepIds.Nodup := by
      decide
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_reductio_hypothesis_lookup
        argument context.interpretAtom .stateSimultaneousRestriction
          stepIdsNodup (by decide)
    · exact certifyPremiseFreeStep context .supplyDependenceCalculation
        .dependenceCalculation (by decide) dependenceCalculationClaim
    · apply certifyPremiseAwareStep context .deriveDistantChoiceDependence
          [.sharedPredictionResult, .simultaneousRestriction,
            .dependenceCalculation]
          .dependenceResult (by decide)
      intro premises
      have prediction := atomOfPremise context
        [.sharedPredictionResult, .simultaneousRestriction,
          .dependenceCalculation]
          premises .sharedPredictionResult .sharedRemoteCorrelationPrediction
            (by simp) (by rfl)
      have restriction := atomOfPremise context
        [.sharedPredictionResult, .simultaneousRestriction,
          .dependenceCalculation]
          premises .simultaneousRestriction
            .simultaneousMeasurementRealityRestriction
              (by simp) (by rfl)
      have calculation := atomOfPremise context
        [.sharedPredictionResult, .simultaneousRestriction,
          .dependenceCalculation]
          premises .dependenceCalculation .distantChoiceDependenceCalculation
            (by simp) (by rfl)
      exact atomClaim context .dependenceResult
        .distantChoiceDependenceResult (by rfl)
          (context.framework
            |>.distant_choice_dependence_calculation_establishes_distant_choice_dependence
              prediction restriction calculation)
    · exact certifyPremiseFreeStep context .stateRealityIndependence
        .realityIndependence (by decide) independenceClaim
    · apply certifyPremiseAwareStep context .rejectObjection
          [.dependenceResult, .realityIndependence]
          .objectionResult (by decide)
      intro premises
      have dependenceResult := atomOfPremise context
        [.dependenceResult, .realityIndependence]
          premises .dependenceResult .distantChoiceDependenceResult
            (by simp) (by rfl)
      have independence := atomOfPremise context
        [.dependenceResult, .realityIndependence]
          premises .realityIndependence
            .reasonableRealityExcludesDistantChoiceDependence
              (by simp) (by rfl)
      exact atomClaim context .objectionResult
        .simultaneousMeasurementObjectionRejected (by rfl)
          (False.elim (independence dependenceResult))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds objectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.remotePrediction, .separatedConditionalStates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact remoteCertificate
    · exact separatedCertificate
  have dependencyClaims :=
    RoutedArgument.routeDependencyClaimsHold_of_certified_routes
      routedArgument context.interpretAtom objectionRoute
        (by decide) dependencies
  have established := atomOfPremise context
    (routedArgument.routeDependencyClaims objectionRoute)
      dependencyClaims .sharedPredictionResult
        .sharedRemoteCorrelationPrediction (by decide) (by rfl)
  have resultClaim :=
    atomClaim context .objectionResult
      .simultaneousMeasurementObjectionRejected (by rfl)
      (context.framework.simultaneous_measurement_objection_is_rejected
        established dependence realityIndependent)
  constructor
  · exact stepsSound
  · change argument.ClaimsHold context.interpretAtom [.objectionResult]
    intro claimId claimMem
    simp at claimMem
    rcases claimMem with rfl
    exact resultClaim

theorem alternative_theory_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.AlternativeTheoryAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .alternativeTheoryScope := by
  have assessmentClaim :=
    atomClaim context .theoryAssessment .alternativeTheoryAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom theoryScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTheoryAssessment, .retainNoTheorySupplied,
        .retainTheoryExpectation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTheoryAssessment
        .theoryAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .retainNoTheorySupplied
        [.theoryAssessment] .noTheorySupplied
          (by decide)
      intro premises
      have assessmentFromPremises := atomOfPremise context
        [.theoryAssessment] premises .theoryAssessment
          .alternativeTheoryAssessment (by simp) (by rfl)
      have result :=
        context.framework.paper_leaves_complete_alternative_theory_open
          assessmentFromPremises
      exact atomClaim context .noTheorySupplied
        .completeAlternativeTheoryNotSupplied (by rfl) result.1
    · apply certifyPremiseAwareStep context .retainTheoryExpectation
        [.theoryAssessment] .theoryExpected
          (by decide)
      intro premises
      have assessmentFromPremises := atomOfPremise context
        [.theoryAssessment] premises .theoryAssessment
          .alternativeTheoryAssessment (by simp) (by rfl)
      have result :=
        context.framework.paper_leaves_complete_alternative_theory_open
          assessmentFromPremises
      exact atomClaim context .theoryExpected
        .completeAlternativeTheoryExpected (by rfl) result.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds theoryScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .alternativeTheoryScope
      theoryScopeRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (satisfaction :
      context.framework.SatisfactionRequiresCorrectnessAndCompleteness)
    (selectedQuestion :
      context.framework.CompletenessQuestionSelectedForStudy)
    (criterion :
      context.framework.ProcedureRelativeRealityCriterion)
    (singleCalculation : context.framework.SingleSystemQuantumCalculation)
    (singleObstruction :
      context.framework.SingleSystemRepresentationObstructionCalculation)
    (setup : context.framework.SeparatedSystemsSetup)
    (conditional : context.framework.ConditionalStateCalculation)
    (concrete : context.framework.ConcretePositionMomentumCalculation)
    (prediction : context.framework.RemotePredictionReadoutPrinciple)
    (nonDisturbance :
      context.framework.SeparationNonDisturbancePrinciple)
    (sameRealityTransfer :
      context.framework.SameRemoteRealityTransferPrinciple)
    (jointObstruction :
      context.framework.JointRepresentationObstructionCalculation)
    (dependence : context.framework.DistantChoiceDependenceCalculation)
    (realityIndependent :
      context.framework.ReasonableRealityExcludesDistantChoiceDependence)
    (alternativeAssessment :
      context.framework.AlternativeTheoryAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have criteriaCertificate :=
    criteria_route_is_semantically_realized context satisfaction
      selectedQuestion criterion
  have singleCertificate :=
    single_system_alternative_route_is_semantically_realized context
      singleCalculation singleObstruction
  have separatedCertificate :=
    separated_conditional_states_route_is_semantically_realized context
      setup conditional concrete
  have remoteCertificate :=
    remote_prediction_route_is_semantically_realized context
      separatedCertificate prediction nonDisturbance
  have commonRealityCertificate :=
    common_remote_reality_route_is_semantically_realized context
      separatedCertificate sameRealityTransfer
  have incompleteCertificate :=
    incompleteness_route_is_semantically_realized context
      criteriaCertificate separatedCertificate remoteCertificate
        commonRealityCertificate jointObstruction
  have objectionCertificate :=
    simultaneous_measurement_objection_route_is_semantically_realized
      context separatedCertificate remoteCertificate
        dependence realityIndependent
  have scopeCertificate :=
    alternative_theory_scope_route_is_semantically_realized context
      alternativeAssessment
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.EPR1935
