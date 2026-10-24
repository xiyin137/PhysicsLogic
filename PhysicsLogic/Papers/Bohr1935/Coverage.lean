import PhysicsLogic.Papers.Bohr1935
import PhysicsLogic.Papers.Bohr1935.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bohr 1935

Every source-map atom receives paper-local proposition-valued semantics, and
every route is certified from explicit setup, calculation, and assessment
hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bohr1935

open PhysicsLogic.Logic

structure SemanticContext (T : Bohr1935Types) where
  framework : ComplementarityFramework T

namespace SemanticContext

variable {T : Bohr1935Types}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .fixedDiaphragmSetup => context.framework.FixedDiaphragmSetup
  | .fixedDiaphragmCalculation => context.framework.FixedDiaphragmCalculation
  | .fixedDiaphragmResult => context.framework.FixedDiaphragmResult
  | .recoilControlledSetup => context.framework.RecoilControlledSetup
  | .recoilControlledCalculation => context.framework.RecoilControlledCalculation
  | .recoilControlledResult => context.framework.RecoilControlledResult
  | .slitComplementarityAssessment =>
      context.framework.SlitComplementarityAssessment
  | .slitComplementarityResult =>
      context.framework.SlitComplementarityResult
  | .eprPairSetup => context.framework.EPRPairSetup
  | .eprArrangementCalculation => context.framework.EPRArrangementCalculation
  | .eprArrangementResult => context.framework.EPRArrangementResult
  | .eprCriterionAssessment => context.framework.EPRCriterionAssessment
  | .eprReplyResult => context.framework.EPRReplyResult
  | .timeEnergySetup => context.framework.TimeEnergySetup
  | .timeEnergyCalculation => context.framework.TimeEnergyCalculation
  | .timeEnergyResult => context.framework.TimeEnergyResult
  | .classicalDescriptionSetup => context.framework.ClassicalDescriptionSetup
  | .classicalDescriptionAssessment =>
      context.framework.ClassicalDescriptionAssessment
  | .classicalDescriptionResult => context.framework.ClassicalDescriptionResult
  | .furtherTreatmentDeferred =>
      context.framework.furtherMathematicalTreatmentDeferredAt
        context.framework.selectedRegime
  | .contextualRepresentationCalculation =>
      context.framework.ContextualRepresentationCalculation
  | .contextualCompleteness =>
      context.framework.toArrangementContext.ContextuallyCompleteAt
        context.framework.quantumDescription context.framework.selectedRegime
  | .usesAllUnambiguousPredictions =>
      context.framework.quantumDescriptionUsesAllUnambiguousPredictionsAt
        context.framework.quantumDescription context.framework.selectedRegime
  | .completenessAssessment => context.framework.CompletenessAssessment
  | .scopedCompletenessResult => context.framework.ScopedCompletenessResult
  | .completePaperResult => context.framework.CompletePaperResult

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

theorem fixed_diaphragm_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FixedDiaphragmSetup)
    (calculation : context.framework.FixedDiaphragmCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fixedDiaphragm := by
  have setupClaim := atomClaim context .fixedSetup
    .fixedDiaphragmSetup (by rfl) setup
  have calculationClaim := atomClaim context .fixedCalculation
    .fixedDiaphragmCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom fixedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFixedSetup, .supplyFixedCalculation, .deriveFixedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFixedSetup .fixedSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFixedCalculation
        .fixedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFixedResult
        [.fixedSetup, .fixedCalculation] .fixedResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.fixedSetup, .fixedCalculation] premises .fixedSetup
          .fixedDiaphragmSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fixedSetup, .fixedCalculation] premises .fixedCalculation
          .fixedDiaphragmCalculation (by simp) (by rfl)
      exact atomClaim context .fixedResult .fixedDiaphragmResult
        (by rfl)
        (context.framework
          |>.fixed_diaphragm_establishes_position_prediction_scope
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fixedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .fixedDiaphragm fixedRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem recoil_controlled_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RecoilControlledSetup)
    (calculation : context.framework.RecoilControlledCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .recoilControlled := by
  have setupClaim := atomClaim context .recoilSetup
    .recoilControlledSetup (by rfl) setup
  have calculationClaim := atomClaim context .recoilCalculation
    .recoilControlledCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom recoilRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRecoilSetup, .supplyRecoilCalculation, .deriveRecoilResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRecoilSetup .recoilSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyRecoilCalculation
        .recoilCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRecoilResult
        [.recoilSetup, .recoilCalculation] .recoilResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.recoilSetup, .recoilCalculation] premises .recoilSetup
          .recoilControlledSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.recoilSetup, .recoilCalculation] premises .recoilCalculation
          .recoilControlledCalculation (by simp) (by rfl)
      exact atomClaim context .recoilResult .recoilControlledResult
        (by rfl)
        (context.framework
          |>.recoil_control_establishes_momentum_prediction_scope
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds recoilRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .recoilControlled recoilRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem slit_complementarity_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds complementarityRoute))
    (assessment : context.framework.SlitComplementarityAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .slitComplementarity := by
  have assessmentClaim := atomClaim context .complementarityAssessment
    .slitComplementarityAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        complementarityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyComplementarityAssessment, .deriveComplementarity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyComplementarityAssessment .complementarityAssessment
          (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveComplementarity
        [.fixedResult, .recoilResult, .complementarityAssessment]
          .complementarityResult (by decide)
      intro premises
      have fixedFromPremises := atomOfPremise context
        [.fixedResult, .recoilResult, .complementarityAssessment]
        premises .fixedResult .fixedDiaphragmResult (by simp) (by rfl)
      have recoilFromPremises := atomOfPremise context
        [.fixedResult, .recoilResult, .complementarityAssessment]
        premises .recoilResult .recoilControlledResult (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.fixedResult, .recoilResult, .complementarityAssessment]
        premises .complementarityAssessment .slitComplementarityAssessment
          (by simp) (by rfl)
      exact atomClaim context .complementarityResult
        .slitComplementarityResult (by rfl)
        (context.framework
          |>.slit_arrangements_establish_complementary_description
            fixedFromPremises recoilFromPremises assessmentFromPremises)
  exact certifyRoute context .slitComplementarity
    complementarityRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem epr_reply_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds eprRoute))
    (setup : context.framework.EPRPairSetup)
    (calculation : context.framework.EPRArrangementCalculation)
    (assessment : context.framework.EPRCriterionAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .eprReply := by
  have setupClaim := atomClaim context .eprSetup .eprPairSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .eprCalculation
    .eprArrangementCalculation (by rfl) calculation
  have assessmentClaim := atomClaim context .eprAssessment
    .eprCriterionAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom eprRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEPRSetup, .supplyEPRCalculation, .deriveEPRArrangement,
        .supplyEPRAssessment, .deriveEPRReply]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEPRSetup .eprSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEPRCalculation
        .eprCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEPRArrangement
        [.eprSetup, .eprCalculation] .eprArrangementResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.eprSetup, .eprCalculation] premises .eprSetup .eprPairSetup
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.eprSetup, .eprCalculation] premises .eprCalculation
          .eprArrangementCalculation (by simp) (by rfl)
      exact atomClaim context .eprArrangementResult
        .eprArrangementResult (by rfl)
        (context.framework
          |>.correlated_pair_exposes_arrangement_relative_prediction_conditions
            setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .supplyEPRAssessment
        .eprAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveEPRReply
        [.complementarityResult, .eprArrangementResult, .eprAssessment]
          .eprReply (by decide)
      intro premises
      have complementarityFromPremises := atomOfPremise context
        [.complementarityResult, .eprArrangementResult, .eprAssessment]
        premises .complementarityResult .slitComplementarityResult
          (by simp) (by rfl)
      have eprFromPremises := atomOfPremise context
        [.complementarityResult, .eprArrangementResult, .eprAssessment]
        premises .eprArrangementResult .eprArrangementResult
          (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.complementarityResult, .eprArrangementResult, .eprAssessment]
        premises .eprAssessment .eprCriterionAssessment
          (by simp) (by rfl)
      exact atomClaim context .eprReply .eprReplyResult (by rfl)
        (context.framework
          |>.arrangement_change_without_remote_mechanical_disturbance_blocks_epr_inference
            complementarityFromPremises eprFromPremises
              assessmentFromPremises)
  exact certifyRoute context .eprReply eprRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem time_energy_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.TimeEnergySetup)
    (calculation : context.framework.TimeEnergyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .timeEnergy := by
  have setupClaim := atomClaim context .timeSetup .timeEnergySetup
    (by rfl) setup
  have calculationClaim := atomClaim context .timeCalculation
    .timeEnergyCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom timeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTimeSetup, .supplyTimeCalculation, .deriveTimeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTimeSetup .timeSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTimeCalculation
        .timeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTimeResult
        [.timeSetup, .timeCalculation] .timeResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.timeSetup, .timeCalculation] premises .timeSetup
          .timeEnergySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.timeSetup, .timeCalculation] premises .timeCalculation
          .timeEnergyCalculation (by simp) (by rfl)
      exact atomClaim context .timeResult .timeEnergyResult (by rfl)
        (context.framework
          |>.moving_clock_analysis_extends_complementarity_to_time_and_energy
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds timeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .timeEnergy timeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem classical_description_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds classicalRoute))
    (setup : context.framework.ClassicalDescriptionSetup)
    (assessment : context.framework.ClassicalDescriptionAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalDescription := by
  have setupClaim := atomClaim context .classicalSetup
    .classicalDescriptionSetup (by rfl) setup
  have assessmentClaim := atomClaim context .classicalAssessment
    .classicalDescriptionAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom classicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateClassicalSetup, .supplyClassicalAssessment,
        .deriveClassicalResult, .retainDeferredTreatment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateClassicalSetup
        .classicalSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyClassicalAssessment
        .classicalAssessment
          (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveClassicalResult
        [.timeResult, .classicalSetup, .classicalAssessment]
          .classicalResult
          (by decide)
      intro premises
      have timeFromPremises := atomOfPremise context
        [.timeResult, .classicalSetup, .classicalAssessment]
        premises .timeResult .timeEnergyResult (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.timeResult, .classicalSetup, .classicalAssessment]
        premises .classicalSetup .classicalDescriptionSetup
          (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.timeResult, .classicalSetup, .classicalAssessment]
        premises .classicalAssessment .classicalDescriptionAssessment
          (by simp) (by rfl)
      exact atomClaim context .classicalResult
        .classicalDescriptionResult (by rfl)
        (context.framework
          |>.classical_apparatus_description_retains_flexible_cut_and_scope
            timeFromPremises setupFromPremises assessmentFromPremises)
    · apply certifyPremiseAwareStep context .retainDeferredTreatment
        [.classicalResult] .deferredTreatment (by decide)
      intro premises
      have classicalFromPremises := atomOfPremise context
        [.classicalResult] premises .classicalResult
          .classicalDescriptionResult (by simp) (by rfl)
      exact atomClaim context .deferredTreatment .furtherTreatmentDeferred
        (by rfl) classicalFromPremises.2.2.2.2.2
  exact certifyRoute context .classicalDescription
    classicalRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem scoped_completeness_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completenessRoute))
    (representation : context.framework.ContextualRepresentationCalculation)
    (usesAll :
      context.framework.quantumDescriptionUsesAllUnambiguousPredictionsAt
        context.framework.quantumDescription
          context.framework.selectedRegime)
    (assessment : context.framework.CompletenessAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopedCompleteness := by
  have representationClaim := atomClaim context .representationCalculation
    .contextualRepresentationCalculation (by rfl) representation
  have usesAllClaim := atomClaim context .usesAllPredictions
    .usesAllUnambiguousPredictions (by rfl) usesAll
  have assessmentClaim := atomClaim context .completenessAssessment
    .completenessAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom completenessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRepresentationCalculation, .realizeContextualCompleteness,
        .stateUsesAllPredictions, .supplyCompletenessAssessment,
        .deriveScopedCompleteness]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyRepresentationCalculation .representationCalculation
          (by decide) representationClaim
    · apply certifyPremiseAwareStep context
        .realizeContextualCompleteness
        [.representationCalculation, .classicalResult]
          .contextualCompleteness (by decide)
      intro premises
      have representationFromPremises := atomOfPremise context
        [.representationCalculation, .classicalResult]
        premises .representationCalculation .contextualRepresentationCalculation
          (by simp) (by rfl)
      have classicalFromPremises := atomOfPremise context
        [.representationCalculation, .classicalResult]
        premises .classicalResult .classicalDescriptionResult
          (by simp) (by rfl)
      exact atomClaim context .contextualCompleteness
        .contextualCompleteness (by rfl)
        (context.framework
          |>.contextual_representation_calculation_realizes_shared_completeness
            classicalFromPremises representationFromPremises)
    · exact certifyPremiseFreeStep context .stateUsesAllPredictions
        .usesAllPredictions
          (by decide) usesAllClaim
    · exact certifyPremiseFreeStep context
        .supplyCompletenessAssessment .completenessAssessment
          (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveScopedCompleteness
        [.classicalResult, .eprReply, .contextualCompleteness,
          .usesAllPredictions, .completenessAssessment]
          .scopedCompleteness
          (by decide)
      intro premises
      have classicalFromPremises := atomOfPremise context
        [.classicalResult, .eprReply, .contextualCompleteness,
          .usesAllPredictions, .completenessAssessment]
        premises .classicalResult .classicalDescriptionResult
          (by simp) (by rfl)
      have replyFromPremises := atomOfPremise context
        [.classicalResult, .eprReply, .contextualCompleteness,
          .usesAllPredictions, .completenessAssessment]
        premises .eprReply .eprReplyResult (by simp) (by rfl)
      have contextualFromPremises := atomOfPremise context
        [.classicalResult, .eprReply, .contextualCompleteness,
          .usesAllPredictions, .completenessAssessment]
        premises .contextualCompleteness .contextualCompleteness
          (by simp) (by rfl)
      have usesAllFromPremises := atomOfPremise context
        [.classicalResult, .eprReply, .contextualCompleteness,
          .usesAllPredictions, .completenessAssessment]
        premises .usesAllPredictions .usesAllUnambiguousPredictions
          (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.classicalResult, .eprReply, .contextualCompleteness,
          .usesAllPredictions, .completenessAssessment]
        premises .completenessAssessment .completenessAssessment
          (by simp) (by rfl)
      exact atomClaim context .scopedCompleteness
        .scopedCompletenessResult (by rfl)
        (context.framework
          |>.contextual_completeness_and_assessment_establish_scoped_completeness
            classicalFromPremises replyFromPremises contextualFromPremises
              usesAllFromPremises assessmentFromPremises)
  exact certifyRoute context .scopedCompleteness
    completenessRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompletePaper]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompletePaper
      [.fixedResult, .recoilResult, .complementarityResult, .eprReply,
        .timeResult, .classicalResult, .scopedCompleteness]
      .completeResult (by decide)
    intro premises
    have fixedFromPremises := atomOfPremise context
      [.fixedResult, .recoilResult, .complementarityResult, .eprReply,
        .timeResult, .classicalResult, .scopedCompleteness]
      premises .fixedResult .fixedDiaphragmResult (by simp) (by rfl)
    have recoilFromPremises := atomOfPremise context
      [.fixedResult, .recoilResult, .complementarityResult, .eprReply,
        .timeResult, .classicalResult, .scopedCompleteness]
      premises .recoilResult .recoilControlledResult (by simp) (by rfl)
    have complementarityFromPremises := atomOfPremise context
      [.fixedResult, .recoilResult, .complementarityResult, .eprReply,
        .timeResult, .classicalResult, .scopedCompleteness]
      premises .complementarityResult .slitComplementarityResult
        (by simp) (by rfl)
    have replyFromPremises := atomOfPremise context
      [.fixedResult, .recoilResult, .complementarityResult, .eprReply,
        .timeResult, .classicalResult, .scopedCompleteness]
      premises .eprReply .eprReplyResult (by simp) (by rfl)
    have timeFromPremises := atomOfPremise context
      [.fixedResult, .recoilResult, .complementarityResult, .eprReply,
        .timeResult, .classicalResult, .scopedCompleteness]
      premises .timeResult .timeEnergyResult (by simp) (by rfl)
    have classicalFromPremises := atomOfPremise context
      [.fixedResult, .recoilResult, .complementarityResult, .eprReply,
        .timeResult, .classicalResult, .scopedCompleteness]
      premises .classicalResult .classicalDescriptionResult
        (by simp) (by rfl)
    have completenessFromPremises := atomOfPremise context
      [.fixedResult, .recoilResult, .complementarityResult, .eprReply,
        .timeResult, .classicalResult, .scopedCompleteness]
      premises .scopedCompleteness .scopedCompletenessResult
        (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_bohr_1935_result
          fixedFromPremises recoilFromPremises
            complementarityFromPremises replyFromPremises timeFromPremises
              classicalFromPremises completenessFromPremises)
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (fixedSetup : context.framework.FixedDiaphragmSetup)
    (fixedCalculation : context.framework.FixedDiaphragmCalculation)
    (recoilSetup : context.framework.RecoilControlledSetup)
    (recoilCalculation : context.framework.RecoilControlledCalculation)
    (complementarityAssessment :
      context.framework.SlitComplementarityAssessment)
    (eprSetup : context.framework.EPRPairSetup)
    (eprCalculation : context.framework.EPRArrangementCalculation)
    (eprAssessment : context.framework.EPRCriterionAssessment)
    (timeSetup : context.framework.TimeEnergySetup)
    (timeCalculation : context.framework.TimeEnergyCalculation)
    (classicalSetup : context.framework.ClassicalDescriptionSetup)
    (classicalAssessment : context.framework.ClassicalDescriptionAssessment)
    (representation :
      context.framework.ContextualRepresentationCalculation)
    (usesAll :
      context.framework.quantumDescriptionUsesAllUnambiguousPredictionsAt
        context.framework.quantumDescription
          context.framework.selectedRegime)
    (completenessAssessment : context.framework.CompletenessAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have fixedCertificate :=
    fixed_diaphragm_route_is_semantically_realized context
      fixedSetup fixedCalculation
  have recoilCertificate :=
    recoil_controlled_route_is_semantically_realized context
      recoilSetup recoilCalculation
  have complementarityDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds complementarityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fixedDiaphragm, .recoilControlled]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact fixedCertificate
    · exact recoilCertificate
  have complementarityCertificate :=
    slit_complementarity_route_is_semantically_realized context
      complementarityDependencies complementarityAssessment
  have eprDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds eprRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.slitComplementarity, .fixedDiaphragm, .recoilControlled]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact complementarityCertificate
    · exact fixedCertificate
    · exact recoilCertificate
  have eprCertificate :=
    epr_reply_route_is_semantically_realized context eprDependencies
      eprSetup eprCalculation eprAssessment
  have timeCertificate :=
    time_energy_route_is_semantically_realized context
      timeSetup timeCalculation
  have classicalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds classicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.timeEnergy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact timeCertificate
  have classicalCertificate :=
    classical_description_route_is_semantically_realized context
      classicalDependencies classicalSetup classicalAssessment
  have completenessDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completenessRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.eprReply, .classicalDescription, .slitComplementarity,
        .timeEnergy, .fixedDiaphragm, .recoilControlled]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact eprCertificate
    · exact classicalCertificate
    · exact complementarityCertificate
    · exact timeCertificate
    · exact fixedCertificate
    · exact recoilCertificate
  have completenessCertificate :=
    scoped_completeness_route_is_semantically_realized context
      completenessDependencies representation usesAll completenessAssessment
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fixedDiaphragm, .recoilControlled, .slitComplementarity,
        .eprReply, .timeEnergy, .classicalDescription,
        .scopedCompleteness]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fixedCertificate
    · exact recoilCertificate
    · exact complementarityCertificate
    · exact eprCertificate
    · exact timeCertificate
    · exact classicalCertificate
    · exact completenessCertificate
  have completeCertificate :=
    complete_paper_route_is_semantically_realized context
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.fixedDiaphragm, .recoilControlled, .slitComplementarity,
      .eprReply, .timeEnergy, .classicalDescription,
      .scopedCompleteness, .completePaper]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedCertificate
  · exact recoilCertificate
  · exact complementarityCertificate
  · exact eprCertificate
  · exact timeCertificate
  · exact classicalCertificate
  · exact completenessCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (fixedSetup : context.framework.FixedDiaphragmSetup)
    (fixedCalculation : context.framework.FixedDiaphragmCalculation)
    (recoilSetup : context.framework.RecoilControlledSetup)
    (recoilCalculation : context.framework.RecoilControlledCalculation)
    (complementarityAssessment :
      context.framework.SlitComplementarityAssessment)
    (eprSetup : context.framework.EPRPairSetup)
    (eprCalculation : context.framework.EPRArrangementCalculation)
    (eprAssessment : context.framework.EPRCriterionAssessment)
    (timeSetup : context.framework.TimeEnergySetup)
    (timeCalculation : context.framework.TimeEnergyCalculation)
    (classicalSetup : context.framework.ClassicalDescriptionSetup)
    (classicalAssessment : context.framework.ClassicalDescriptionAssessment)
    (representation :
      context.framework.ContextualRepresentationCalculation)
    (usesAll :
      context.framework.quantumDescriptionUsesAllUnambiguousPredictionsAt
        context.framework.quantumDescription
          context.framework.selectedRegime)
    (completenessAssessment : context.framework.CompletenessAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context fixedSetup
    fixedCalculation recoilSetup recoilCalculation
      complementarityAssessment eprSetup eprCalculation eprAssessment
        timeSetup timeCalculation classicalSetup classicalAssessment
          representation usesAll completenessAssessment

end SemanticContext

end PhysicsLogic.Papers.Bohr1935
