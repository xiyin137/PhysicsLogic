import PhysicsLogic.Papers.Choptuik1993
import PhysicsLogic.Papers.Choptuik1993.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Choptuik 1993

Every source-map atom is interpreted by the paper-local scalar-collapse
semantics. Every numerical, conjectural, and interpretive route has a checked
semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Choptuik1993

open PhysicsLogic.Logic

structure SemanticContext (T : ChoptuikTypes) where
  framework : ScalarCollapseContext T

namespace SemanticContext

variable {T : ChoptuikTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .thresholdSetup => context.framework.ThresholdSetup
  | .thresholdOutcomeCalculation =>
      context.framework.ThresholdOutcomeCalculation
  | .massScalingCalculation => context.framework.MassScalingCalculation
  | .massScalingConjectureAssessment =>
      context.framework.MassScalingConjectureAssessment
  | .massScalingConjectureStatus =>
      context.framework.massScalingConjectureSupportedAt
          context.framework.selectedFamily
          context.framework.scalingExponent
          context.framework.nearCriticalRegime /\
        ¬context.framework.massScalingMathematicallyEstablishedAt
          context.framework.selectedFamily
          context.framework.scalingExponent
          context.framework.nearCriticalRegime
  | .vanishingMassBridge => context.framework.VanishingMassBridge
  | .qualifiedCriticalScaling =>
      context.framework.QualifiedCriticalScaling
  | .massScalingFormulaPackage =>
      context.framework.SelectedMassScalingFormulaPackageAt
  | .echoingEvidenceSetup => context.framework.EchoingEvidenceSetup
  | .echoingEvidenceCalculation =>
      context.framework.EchoingEvidenceCalculation
  | .qualifiedEchoingEvidence =>
      context.framework.profilesAgreeAfterRescalingAt
          context.framework.firstProfile context.framework.echoProfile
          context.framework.firstScale context.framework.echoScale
          context.framework.nearCriticalRegime /\
        context.framework.discreteEchoingSupportedAt
            context.framework.selectedFamily
            context.framework.nearCriticalRegime /\
          ¬context.framework.discreteEchoingMathematicallyEstablishedAt
            context.framework.selectedFamily
            context.framework.nearCriticalRegime
  | .universalityEvidenceSetup =>
      context.framework.UniversalityEvidenceSetup
  | .universalityEvidenceCalculation =>
      context.framework.UniversalityEvidenceCalculation
  | .qualifiedUniversalityEvidence =>
      context.framework.universalityConjectureSupportedAt
          context.framework.scalingExponent
          context.framework.nearCriticalRegime /\
        ¬context.framework.universalityMathematicallyEstablishedAt
          context.framework.scalingExponent
          context.framework.nearCriticalRegime
  | .infinitesimalOnsetBridge =>
      context.framework.InfinitesimalOnsetInterpretationBridge
  | .infinitesimalOnsetInterpretation =>
      context.framework.infinitesimalMassOnsetInterpretedAt
        context.framework.selectedFamily context.framework.nearCriticalRegime
  | .completePaperConclusions =>
      ScalarCollapseContext.PaperConclusions context.framework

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

theorem qualified_scaling_retains_equation_twelve_formula_package
    (context : SemanticContext T)
    (qualified : context.framework.QualifiedCriticalScaling) :
    context.framework.SelectedMassScalingFormulaPackageAt :=
  qualified.2.2.2.1

theorem threshold_scaling_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ThresholdSetup)
    (outcomeCalculation : context.framework.ThresholdOutcomeCalculation)
    (massCalculation : context.framework.MassScalingCalculation)
    (massAssessment : context.framework.MassScalingConjectureAssessment)
    (limitBridge : context.framework.VanishingMassBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thresholdScaling := by
  have setupClaim :=
    atomClaim context .thresholdSetup .thresholdSetup (by rfl) setup
  have outcomeClaim :=
    atomClaim context .outcomeCalculation .thresholdOutcomeCalculation
      (by rfl) outcomeCalculation
  have massClaim :=
    atomClaim context .massCalculation .massScalingCalculation
      (by rfl) massCalculation
  have massAssessmentClaim :=
    atomClaim context .massAssessment .massScalingConjectureAssessment
      (by rfl) massAssessment
  have bridgeClaim :=
    atomClaim context .limitBridge .vanishingMassBridge
      (by rfl) limitBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom thresholdRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThresholdSetup, .calculateThresholdOutcomes,
        .fitBlackHoleMassScaling, .stateMassScalingConjectureAssessment,
        .retainMassScalingConjectureStatus,
        .stateVanishingMassBridge, .inferCriticalScaling,
        .retainMassScalingFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateThresholdSetup
        .thresholdSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateThresholdOutcomes
        .outcomeCalculation (by decide) outcomeClaim
    · exact certifyPremiseFreeStep context .fitBlackHoleMassScaling
        .massCalculation (by decide) massClaim
    · exact certifyPremiseFreeStep context
        .stateMassScalingConjectureAssessment .massAssessment
          (by decide) massAssessmentClaim
    · apply certifyPremiseAwareStep context
        .retainMassScalingConjectureStatus
        [.thresholdSetup, .massCalculation, .massAssessment]
          .massConjectureStatus (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.thresholdSetup, .massCalculation, .massAssessment] premises
          .thresholdSetup .thresholdSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.thresholdSetup, .massCalculation, .massAssessment] premises
          .massCalculation .massScalingCalculation (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.thresholdSetup, .massCalculation, .massAssessment] premises
          .massAssessment .massScalingConjectureAssessment
            (by simp) (by rfl)
      exact atomClaim context .massConjectureStatus
        .massScalingConjectureStatus (by rfl)
        (context.framework.mass_scaling_fit_retains_conjectural_status
          setupFromPremises calculationFromPremises assessmentFromPremises)
    · exact certifyPremiseFreeStep context .stateVanishingMassBridge
        .limitBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .inferCriticalScaling
        [.thresholdSetup, .outcomeCalculation, .massCalculation,
          .massConjectureStatus, .limitBridge]
          .criticalScaling (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.thresholdSetup, .outcomeCalculation, .massCalculation,
          .massConjectureStatus, .limitBridge]
        premises .thresholdSetup .thresholdSetup (by simp) (by rfl)
      have outcomeFromPremises := atomOfPremise context
        [.thresholdSetup, .outcomeCalculation, .massCalculation,
          .massConjectureStatus, .limitBridge]
        premises .outcomeCalculation .thresholdOutcomeCalculation
          (by simp) (by rfl)
      have massFromPremises := atomOfPremise context
        [.thresholdSetup, .outcomeCalculation, .massCalculation,
          .massConjectureStatus, .limitBridge]
        premises .massCalculation .massScalingCalculation
          (by simp) (by rfl)
      have statusFromPremises := atomOfPremise context
        [.thresholdSetup, .outcomeCalculation, .massCalculation,
          .massConjectureStatus, .limitBridge]
        premises .massConjectureStatus .massScalingConjectureStatus
          (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.thresholdSetup, .outcomeCalculation, .massCalculation,
          .massConjectureStatus, .limitBridge]
        premises .limitBridge .vanishingMassBridge (by simp) (by rfl)
      have shared :=
        context.framework.scalar_threshold_and_mass_fit_establish_shared_scaling
          setupFromPremises outcomeFromPremises massFromPremises
            bridgeFromPremises
      have formulaPackage :=
        context.framework
          |>.mass_scaling_calculation_retains_equation_twelve_formula_package
            setupFromPremises massFromPremises
      exact atomClaim context .criticalScaling .qualifiedCriticalScaling
        (by rfl)
        ⟨shared, statusFromPremises.1, statusFromPremises.2, formulaPackage,
          (context.framework.continuum_extrapolation_and_realization_exclude_a_positive_mass_gap
            (massFromPremises setupFromPremises).2.2.1 bridgeFromPremises).1⟩
    · apply certifyPremiseAwareStep context
        .retainMassScalingFormulaPackage
        [.thresholdSetup, .massCalculation] .massFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.thresholdSetup, .massCalculation] premises .thresholdSetup
          .thresholdSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.thresholdSetup, .massCalculation] premises .massCalculation
          .massScalingCalculation (by simp) (by rfl)
      exact atomClaim context .massFormula
        .massScalingFormulaPackage (by rfl)
        (context.framework.mass_scaling_calculation_retains_equation_twelve_formula_package
          setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thresholdRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .thresholdScaling thresholdRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem echoing_evidence_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.EchoingEvidenceSetup)
    (calculation : context.framework.EchoingEvidenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .echoingEvidence := by
  have setupClaim :=
    atomClaim context .echoSetup .echoingEvidenceSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .echoCalculation .echoingEvidenceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom echoRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEchoingSetup, .compareRescaledProfiles,
        .inferQualifiedEchoingEvidence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEchoingSetup
        .echoSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .compareRescaledProfiles
        .echoCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .inferQualifiedEchoingEvidence
        [.echoSetup, .echoCalculation] .echoEvidence (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.echoSetup, .echoCalculation] premises .echoSetup
          .echoingEvidenceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.echoSetup, .echoCalculation] premises .echoCalculation
          .echoingEvidenceCalculation (by simp) (by rfl)
      exact atomClaim context .echoEvidence .qualifiedEchoingEvidence
        (by rfl)
        (context.framework.echoing_evidence_retains_conjectural_status
          setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds echoRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .echoingEvidence echoRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem universality_evidence_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.UniversalityEvidenceSetup)
    (calculation : context.framework.UniversalityEvidenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .universalityEvidence := by
  have setupClaim :=
    atomClaim context .universalitySetup .universalityEvidenceSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .universalityCalculation
      .universalityEvidenceCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom universalityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateUniversalitySetup, .compareFamilies,
        .inferQualifiedUniversalityEvidence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateUniversalitySetup
        .universalitySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .compareFamilies
        .universalityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .inferQualifiedUniversalityEvidence
        [.universalitySetup, .universalityCalculation]
          .universalityEvidence (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.universalitySetup, .universalityCalculation] premises
          .universalitySetup .universalityEvidenceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.universalitySetup, .universalityCalculation] premises
          .universalityCalculation .universalityEvidenceCalculation
            (by simp) (by rfl)
      exact atomClaim context .universalityEvidence
        .qualifiedUniversalityEvidence (by rfl)
        (context.framework.universality_evidence_retains_conjectural_status
          setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds universalityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .universalityEvidence universalityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem infinitesimal_onset_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds onsetRoute))
    (bridge : context.framework.InfinitesimalOnsetInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infinitesimalOnset := by
  have bridgeClaim :=
    atomClaim context .onsetBridge .infinitesimalOnsetBridge
      (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom onsetRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOnsetBridge, .interpretInfinitesimalOnset]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateOnsetBridge
        .onsetBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context
        .interpretInfinitesimalOnset
        [.criticalScaling, .echoEvidence, .onsetBridge] .onsetInterpretation (by decide)
      intro premises
      have qualifiedFromPremises := atomOfPremise context
        [.criticalScaling, .echoEvidence, .onsetBridge] premises .criticalScaling
          .qualifiedCriticalScaling (by simp) (by rfl)
      have echoFromPremises := atomOfPremise context
        [.criticalScaling, .echoEvidence, .onsetBridge] premises .echoEvidence
          .qualifiedEchoingEvidence (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.criticalScaling, .echoEvidence, .onsetBridge] premises .onsetBridge
          .infinitesimalOnsetBridge (by simp) (by rfl)
      exact atomClaim context .onsetInterpretation
        .infinitesimalOnsetInterpretation (by rfl)
        (context.framework
          |>.shared_vanishing_mass_supports_infinitesimal_onset_interpretation
            qualifiedFromPremises.1 echoFromPremises.2.1 bridgeFromPremises)
  exact certifyRoute context .infinitesimalOnset onsetRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.criticalScaling, .thresholdSetup, .massCalculation,
        .echoEvidence, .universalitySetup, .universalityEvidence,
        .onsetInterpretation]
      .completeResult (by decide)
    intro premises
    have qualifiedFromPremises := atomOfPremise context
      [.criticalScaling, .thresholdSetup, .massCalculation,
        .echoEvidence, .universalitySetup, .universalityEvidence,
        .onsetInterpretation]
      premises .criticalScaling .qualifiedCriticalScaling
        (by simp) (by rfl)
    have thresholdSetupFromPremises := atomOfPremise context
      [.criticalScaling, .thresholdSetup, .massCalculation,
        .echoEvidence, .universalitySetup, .universalityEvidence,
        .onsetInterpretation]
      premises .thresholdSetup .thresholdSetup (by simp) (by rfl)
    have massCalculationFromPremises := atomOfPremise context
      [.criticalScaling, .thresholdSetup, .massCalculation,
        .echoEvidence, .universalitySetup, .universalityEvidence,
        .onsetInterpretation]
      premises .massCalculation .massScalingCalculation
        (by simp) (by rfl)
    have echoFromPremises := atomOfPremise context
      [.criticalScaling, .thresholdSetup, .massCalculation,
        .echoEvidence, .universalitySetup, .universalityEvidence,
        .onsetInterpretation]
      premises .echoEvidence .qualifiedEchoingEvidence
        (by simp) (by rfl)
    have universalitySetupFromPremises := atomOfPremise context
      [.criticalScaling, .thresholdSetup, .massCalculation,
        .echoEvidence, .universalitySetup, .universalityEvidence,
        .onsetInterpretation]
      premises .universalitySetup .universalityEvidenceSetup
        (by simp) (by rfl)
    have universalFromPremises := atomOfPremise context
      [.criticalScaling, .thresholdSetup, .massCalculation,
        .echoEvidence, .universalitySetup, .universalityEvidence,
        .onsetInterpretation]
      premises .universalityEvidence .qualifiedUniversalityEvidence
        (by simp) (by rfl)
    have onsetFromPremises := atomOfPremise context
      [.criticalScaling, .thresholdSetup, .massCalculation,
        .echoEvidence, .universalitySetup, .universalityEvidence,
        .onsetInterpretation]
      premises .onsetInterpretation .infinitesimalOnsetInterpretation
        (by simp) (by rfl)
    have massOutputs :=
      massCalculationFromPremises thresholdSetupFromPremises
    exact atomClaim context .completeResult .completePaperConclusions
      (by rfl)
      { sharedScaling := qualifiedFromPremises.1
        massScalingFormulaPackage := qualifiedFromPremises.2.2.2.1
        arbitrarilySmallBlackHoles := qualifiedFromPremises.2.2.2.2
        exactExponentNotEstablished := massOutputs.2.2.2.1
        massScalingSupported := qualifiedFromPremises.2.1
        massScalingNotProved := qualifiedFromPremises.2.2.1
        rescaledProfilesAgree := echoFromPremises.1
        echoingSupported := echoFromPremises.2.1
        echoingNotProved := echoFromPremises.2.2
        universalitySupported := universalFromPremises.1
        universalityNotProved := universalFromPremises.2
        crossFamilyProfileAgreement := universalitySetupFromPremises.2.1
        crossFamilyExponentAgreement := universalitySetupFromPremises.2.2
        infinitesimalOnsetInterpretation := onsetFromPremises }
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (thresholdSetup : context.framework.ThresholdSetup)
    (outcomeCalculation : context.framework.ThresholdOutcomeCalculation)
    (massCalculation : context.framework.MassScalingCalculation)
    (massAssessment : context.framework.MassScalingConjectureAssessment)
    (limitBridge : context.framework.VanishingMassBridge)
    (echoSetup : context.framework.EchoingEvidenceSetup)
    (echoCalculation : context.framework.EchoingEvidenceCalculation)
    (universalitySetup : context.framework.UniversalityEvidenceSetup)
    (universalityCalculation :
      context.framework.UniversalityEvidenceCalculation)
    (onsetBridge :
      context.framework.InfinitesimalOnsetInterpretationBridge) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have thresholdCertificate :=
    threshold_scaling_route_is_semantically_realized context
      thresholdSetup outcomeCalculation massCalculation massAssessment
        limitBridge
  have echoCertificate :=
    echoing_evidence_route_is_semantically_realized context
      echoSetup echoCalculation
  have universalityCertificate :=
    universality_evidence_route_is_semantically_realized context
      universalitySetup universalityCalculation
  have onsetDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds onsetRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.thresholdScaling, .echoingEvidence]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact thresholdCertificate
    · exact echoCertificate
  have onsetCertificate :=
    infinitesimal_onset_route_is_semantically_realized context
      onsetDependencies onsetBridge
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.thresholdScaling, .echoingEvidence, .universalityEvidence,
        .infinitesimalOnset]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact thresholdCertificate
    · exact echoCertificate
    · exact universalityCertificate
    · exact onsetCertificate
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized context
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.thresholdScaling, .echoingEvidence, .universalityEvidence,
      .infinitesimalOnset, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl
  · exact thresholdCertificate
  · exact echoCertificate
  · exact universalityCertificate
  · exact onsetCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (thresholdSetup : context.framework.ThresholdSetup)
    (outcomeCalculation : context.framework.ThresholdOutcomeCalculation)
    (massCalculation : context.framework.MassScalingCalculation)
    (massAssessment : context.framework.MassScalingConjectureAssessment)
    (limitBridge : context.framework.VanishingMassBridge)
    (echoSetup : context.framework.EchoingEvidenceSetup)
    (echoCalculation : context.framework.EchoingEvidenceCalculation)
    (universalitySetup : context.framework.UniversalityEvidenceSetup)
    (universalityCalculation :
      context.framework.UniversalityEvidenceCalculation)
    (onsetBridge :
      context.framework.InfinitesimalOnsetInterpretationBridge) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context thresholdSetup
    outcomeCalculation massCalculation massAssessment limitBridge
      echoSetup echoCalculation universalitySetup universalityCalculation
        onsetBridge

end SemanticContext

end PhysicsLogic.Papers.Choptuik1993
