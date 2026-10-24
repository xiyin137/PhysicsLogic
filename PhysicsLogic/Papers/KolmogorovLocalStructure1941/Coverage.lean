import PhysicsLogic.Papers.KolmogorovLocalStructure1941
import PhysicsLogic.Papers.KolmogorovLocalStructure1941.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kolmogorov 1941 Local Turbulence

Every source-map atom is interpreted by a paper-local proposition, and every
named route has a checked semantic realization theorem. Dependent routes
recover predecessor results from certified route outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KolmogorovLocalStructure1941

open PhysicsLogic.Logic

structure SemanticContext (T : Kolmogorov1941Types) where
  framework : LocalTurbulenceFramework T

namespace SemanticContext

variable {T : Kolmogorov1941Types}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .randomIncrementSetup => context.framework.RandomIncrementSetup
  | .conditionalVersionScope => context.framework.velocitySemantics.ConditionalVersionScope
  | .localHomogeneityDefinition =>
      context.framework.LocalHomogeneityDefinition
  | .localIsotropyDefinition => context.framework.LocalIsotropyDefinition
  | .localWholeFlowDistinction =>
      context.framework.localIsotropyDistinguishedFromWholeFlowIsotropyAt
        context.framework.selectedFlow context.framework.selectedRegion
          context.framework.wholeFlowRegion
            context.framework.localIsotropyRegime
  | .localDefinitionsResult => context.framework.LocalDefinitionsResult
  | .highReInteriorSetup => context.framework.HighReInteriorSetup
  | .localIsotropyApplicabilityHypothesis =>
      context.framework.LocalIsotropyApplicabilityHypothesis
  | .selectedLawCorrespondence =>
      context.framework.velocitySemantics.SelectedLawCorrespondence
  | .cascadeHeuristicAssessment =>
      context.framework.CascadeHeuristicAssessment
  | .localIsotropyApplicabilityResult =>
      context.framework.LocalIsotropyApplicabilityResult
  | .isotropicMomentSetup => context.framework.IsotropicMomentSetup
  | .isotropicMomentCalculation =>
      context.framework.IsotropicMomentCalculation
  | .isotropicMomentResult => context.framework.IsotropicMomentResult
  | .incompressibleMomentSetup =>
      context.framework.IncompressibleMomentSetup
  | .incompressibilityMomentCalculation =>
      context.framework.IncompressibilityMomentCalculation
  | .localMomentResult => context.framework.LocalMomentResult
  | .finitePointSimilaritySetup => context.framework.FinitePointSimilaritySetup
  | .firstSimilarityHypothesis => context.framework.FirstSimilarityHypothesis
  | .dimensionalNormalizationCalculation =>
      context.framework.DimensionalNormalizationCalculation
  | .firstSimilarityResult => context.framework.FirstSimilarityResult
  | .inertialRangeSetup => context.framework.InertialRangeSetup
  | .inertialLimitPathSetup => context.framework.InertialLimitPathSetup
  | .secondSimilarityHypothesis =>
      context.framework.SecondSimilarityHypothesis
  | .inertialScalingCalculation =>
      context.framework.InertialScalingCalculation
  | .inertialRangeResult => context.framework.InertialRangeResult
  | .viscousRangeSetup => context.framework.ViscousRangeSetup
  | .longitudinalTransverseCalculation =>
      context.framework.LongitudinalTransverseCalculation
  | .longitudinalTransverseResult =>
      context.framework.LongitudinalTransverseResult
  | .experimentalTestability =>
      context.framework.calculatedConsequencesOfferedForExperimentalTestAt
        context.framework.selectedFlow context.framework.experimentalTestRegime
  | .exactGlobalNonclaim =>
      ¬context.framework.exactGlobalValidityClaimedAt
        context.framework.selectedFlow context.framework.wholeFlowRegime
  | .completePaperResult =>
      context.framework.CompleteKolmogorov1941Result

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

theorem local_definitions_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RandomIncrementSetup)
    (homogeneityDefinition : context.framework.LocalHomogeneityDefinition)
    (isotropyDefinition : context.framework.LocalIsotropyDefinition)
    (distinction :
      context.framework.localIsotropyDistinguishedFromWholeFlowIsotropyAt
        context.framework.selectedFlow context.framework.selectedRegion
          context.framework.wholeFlowRegion
            context.framework.localIsotropyRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localDefinitions := by
  have setupClaim :=
    atomClaim context .randomSetup .randomIncrementSetup (by rfl) setup
  have homogeneityClaim :=
    atomClaim context .homogeneityDefinition .localHomogeneityDefinition
      (by rfl) homogeneityDefinition
  have isotropyClaim :=
    atomClaim context .isotropyDefinition .localIsotropyDefinition
      (by rfl) isotropyDefinition
  have distinctionClaim :=
    atomClaim context .localDistinction .localWholeFlowDistinction
      (by rfl) distinction
  have stepsSound :
      argument.StepsSound context.interpretAtom definitionsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRandomSetup, .qualifyConditionalVersions, .defineLocalHomogeneity, .defineLocalIsotropy,
        .distinguishWholeFlowIsotropy, .deriveDefinitionsResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRandomSetup
        .randomSetup (by decide) setupClaim
    · apply certifyPremiseAwareStep context .qualifyConditionalVersions
        [.randomSetup] .conditionalVersions (by decide)
      intro premises
      have actualSetup := atomOfPremise context [.randomSetup] premises
        .randomSetup .randomIncrementSetup (by simp) (by rfl)
      exact atomClaim context .conditionalVersions .conditionalVersionScope (by rfl)
        (context.framework.random_increment_setup_determines_conditional_version_scope actualSetup)
    · exact certifyPremiseFreeStep context .defineLocalHomogeneity
        .homogeneityDefinition (by decide) homogeneityClaim
    · exact certifyPremiseFreeStep context .defineLocalIsotropy
        .isotropyDefinition (by decide) isotropyClaim
    · exact certifyPremiseFreeStep context .distinguishWholeFlowIsotropy
        .localDistinction (by decide) distinctionClaim
    · apply certifyPremiseAwareStep context .deriveDefinitionsResult
        [.randomSetup, .conditionalVersions, .homogeneityDefinition, .isotropyDefinition,
          .localDistinction] .definitionsResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.randomSetup, .conditionalVersions, .homogeneityDefinition, .isotropyDefinition,
            .localDistinction]
          premises .randomSetup .randomIncrementSetup
            (by simp) (by rfl)
      have versionScopeFromPremises :=
        atomOfPremise context
          [.randomSetup, .conditionalVersions, .homogeneityDefinition, .isotropyDefinition,
            .localDistinction]
          premises .conditionalVersions .conditionalVersionScope
            (by simp) (by rfl)
      have homogeneityFromPremises :=
        atomOfPremise context
          [.randomSetup, .conditionalVersions, .homogeneityDefinition, .isotropyDefinition,
            .localDistinction]
          premises .homogeneityDefinition .localHomogeneityDefinition
            (by simp) (by rfl)
      have isotropyFromPremises :=
        atomOfPremise context
          [.randomSetup, .conditionalVersions, .homogeneityDefinition, .isotropyDefinition,
            .localDistinction]
          premises .isotropyDefinition .localIsotropyDefinition
            (by simp) (by rfl)
      have distinctionFromPremises :=
        atomOfPremise context
          [.randomSetup, .conditionalVersions, .homogeneityDefinition, .isotropyDefinition,
            .localDistinction]
          premises .localDistinction .localWholeFlowDistinction
            (by simp) (by rfl)
      exact atomClaim context .definitionsResult .localDefinitionsResult
        (by rfl)
          (context.framework
            |>.relative_increment_laws_define_local_homogeneity_and_isotropy
              setupFromPremises versionScopeFromPremises homogeneityFromPremises
                isotropyFromPremises distinctionFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds definitionsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .localDefinitions definitionsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem local_isotropy_applicability_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDefinitions)
    (setup : context.framework.HighReInteriorSetup)
    (hypothesis : context.framework.LocalIsotropyApplicabilityHypothesis)
    (correspondence : context.framework.velocitySemantics.SelectedLawCorrespondence)
    (heuristic : context.framework.CascadeHeuristicAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localIsotropyApplicability := by
  have setupClaim :=
    atomClaim context .highReSetup .highReInteriorSetup (by rfl) setup
  have hypothesisClaim :=
    atomClaim context .localHypothesis
      .localIsotropyApplicabilityHypothesis (by rfl) hypothesis
  have correspondenceClaim :=
    atomClaim context .lawCorrespondence .selectedLawCorrespondence
      (by rfl) correspondence
  have heuristicClaim :=
    atomClaim context .cascadeHeuristic .cascadeHeuristicAssessment
      (by rfl) heuristic
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds applicabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.localDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact definitionsCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom applicabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHighReInteriorSetup, .advanceLocalIsotropyHypothesis,
        .stateSelectedLawCorrespondence, .retainCascadeHeuristic,
        .deriveApplicabilityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHighReInteriorSetup
        .highReSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .advanceLocalIsotropyHypothesis .localHypothesis
          (by decide) hypothesisClaim
    · exact certifyPremiseFreeStep context
        .stateSelectedLawCorrespondence .lawCorrespondence
          (by decide) correspondenceClaim
    · exact certifyPremiseFreeStep context .retainCascadeHeuristic
        .cascadeHeuristic (by decide) heuristicClaim
    · apply certifyPremiseAwareStep context .deriveApplicabilityResult
        [.definitionsResult, .highReSetup, .localHypothesis,
          .lawCorrespondence, .cascadeHeuristic] .applicabilityResult (by decide)
      intro premises
      have definitionsFromPremises :=
        atomOfPremise context
          [.definitionsResult, .highReSetup, .localHypothesis,
            .lawCorrespondence, .cascadeHeuristic]
          premises .definitionsResult .localDefinitionsResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.definitionsResult, .highReSetup, .localHypothesis,
            .lawCorrespondence, .cascadeHeuristic]
          premises .highReSetup .highReInteriorSetup
            (by simp) (by rfl)
      have hypothesisFromPremises :=
        atomOfPremise context
          [.definitionsResult, .highReSetup, .localHypothesis,
            .lawCorrespondence, .cascadeHeuristic]
          premises .localHypothesis .localIsotropyApplicabilityHypothesis
            (by simp) (by rfl)
      have correspondenceFromPremises :=
        atomOfPremise context
          [.definitionsResult, .highReSetup, .localHypothesis,
            .lawCorrespondence, .cascadeHeuristic]
          premises .lawCorrespondence .selectedLawCorrespondence
            (by simp) (by rfl)
      have heuristicFromPremises :=
        atomOfPremise context
          [.definitionsResult, .highReSetup, .localHypothesis,
            .lawCorrespondence, .cascadeHeuristic]
          premises .cascadeHeuristic .cascadeHeuristicAssessment
            (by simp) (by rfl)
      exact atomClaim context .applicabilityResult
        .localIsotropyApplicabilityResult (by rfl)
          (context.framework
            |>.high_reynolds_interior_scope_supports_tentative_local_isotropy
              definitionsFromPremises setupFromPremises
                hypothesisFromPremises correspondenceFromPremises heuristicFromPremises)
  exact
    certifyRoute context .localIsotropyApplicability applicabilityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem local_moment_structure_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDefinitions)
    (applicabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localIsotropyApplicability)
    (isotropicCalculation : context.framework.IsotropicMomentCalculation)
    (setup : context.framework.IncompressibleMomentSetup)
    (incompressibilityCalculation :
      context.framework.IncompressibilityMomentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localMomentStructure := by
  have isotropicCalculationClaim :=
    atomClaim context .isotropicCalculation .isotropicMomentCalculation
      (by rfl) isotropicCalculation
  have setupClaim :=
    atomClaim context .momentSetup .incompressibleMomentSetup
      (by rfl) setup
  have incompressibilityCalculationClaim :=
    atomClaim context .incompressibilityCalculation
      .incompressibilityMomentCalculation
        (by rfl) incompressibilityCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds momentsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.localIsotropyApplicability, .localDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact applicabilityCertificate
    · exact definitionsCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom momentsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.extractIsotropicMomentSetup, .supplyIsotropicMomentCalculation,
        .deriveIsotropicMomentResult, .stateIncompressibleMomentSetup,
        .supplyIncompressibilityMomentCalculation, .deriveMomentResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .extractIsotropicMomentSetup
        [.applicabilityResult] .isotropicSetup (by decide)
      intro premises
      have applicabilityFromPremises :=
        atomOfPremise context [.applicabilityResult] premises
          .applicabilityResult .localIsotropyApplicabilityResult
            (by simp) (by rfl)
      exact atomClaim context .isotropicSetup .isotropicMomentSetup
        (by rfl)
          (context.framework
            |>.local_isotropy_result_supplies_isotropic_moment_setup
              applicabilityFromPremises)
    · exact certifyPremiseFreeStep context
        .supplyIsotropicMomentCalculation .isotropicCalculation
          (by decide) isotropicCalculationClaim
    · apply certifyPremiseAwareStep context .deriveIsotropicMomentResult
        [.isotropicSetup, .isotropicCalculation] .isotropicResult
          (by decide)
      intro premises
      have isotropyFromPremises :=
        atomOfPremise context [.isotropicSetup, .isotropicCalculation]
          premises .isotropicSetup .isotropicMomentSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.isotropicSetup, .isotropicCalculation]
          premises .isotropicCalculation .isotropicMomentCalculation
            (by simp) (by rfl)
      exact atomClaim context .isotropicResult .isotropicMomentResult
        (by rfl)
          (context.framework
            |>.local_isotropy_determines_selected_moment_structure_without_incompressibility
              isotropyFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateIncompressibleMomentSetup
        .momentSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyIncompressibilityMomentCalculation
          .incompressibilityCalculation (by decide)
            incompressibilityCalculationClaim
    · apply certifyPremiseAwareStep context .deriveMomentResult
        [.isotropicResult, .momentSetup, .incompressibilityCalculation]
          .momentResult (by decide)
      intro premises
      have isotropicFromPremises :=
        atomOfPremise context
          [.isotropicResult, .momentSetup, .incompressibilityCalculation]
          premises .isotropicResult .isotropicMomentResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.isotropicResult, .momentSetup, .incompressibilityCalculation]
          premises .momentSetup .incompressibleMomentSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.isotropicResult, .momentSetup, .incompressibilityCalculation]
          premises .incompressibilityCalculation
            .incompressibilityMomentCalculation
              (by simp) (by rfl)
      exact atomClaim context .momentResult .localMomentResult
        (by rfl)
          (context.framework
            |>.incompressibility_adds_moment_relation_and_dissipation
              isotropicFromPremises setupFromPremises
                calculationFromPremises)
  exact
    certifyRoute context .localMomentStructure momentsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem first_similarity_scaling_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDefinitions)
    (applicabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localIsotropyApplicability)
    (momentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localMomentStructure)
    (setup : context.framework.FinitePointSimilaritySetup)
    (hypothesis : context.framework.FirstSimilarityHypothesis)
    (calculation : context.framework.DimensionalNormalizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .firstSimilarityScaling := by
  have setupClaim := atomClaim context .similarityEnsembles .finitePointSimilaritySetup (by rfl) setup
  have hypothesisClaim :=
    atomClaim context .firstHypothesis .firstSimilarityHypothesis
      (by rfl) hypothesis
  have calculationClaim :=
    atomClaim context .normalizationCalculation
      .dimensionalNormalizationCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds firstSimilarityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.localMomentStructure, .localIsotropyApplicability,
          .localDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact momentCertificate
    · exact applicabilityCertificate
    · exact definitionsCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom
        firstSimilarityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectSimilarityEnsembles, .advanceFirstSimilarityHypothesis, .supplyDimensionalNormalization,
        .deriveFirstSimilarityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .selectSimilarityEnsembles
        .similarityEnsembles (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .advanceFirstSimilarityHypothesis .firstHypothesis
          (by decide) hypothesisClaim
    · exact certifyPremiseFreeStep context .supplyDimensionalNormalization
        .normalizationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFirstSimilarityResult
        [.momentResult, .similarityEnsembles, .firstHypothesis, .normalizationCalculation]
          .firstResult (by decide)
      intro premises
      have momentsFromPremises :=
        atomOfPremise context
          [.momentResult, .similarityEnsembles, .firstHypothesis, .normalizationCalculation]
          premises .momentResult .localMomentResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.momentResult, .similarityEnsembles, .firstHypothesis, .normalizationCalculation]
          premises .similarityEnsembles .finitePointSimilaritySetup (by simp) (by rfl)
      have hypothesisFromPremises :=
        atomOfPremise context
          [.momentResult, .similarityEnsembles, .firstHypothesis, .normalizationCalculation]
          premises .firstHypothesis .firstSimilarityHypothesis
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.momentResult, .similarityEnsembles, .firstHypothesis, .normalizationCalculation]
          premises .normalizationCalculation
            .dimensionalNormalizationCalculation
              (by simp) (by rfl)
      exact atomClaim context .firstResult .firstSimilarityResult
        (by rfl)
          (context.framework
            |>.first_similarity_and_dimensional_rescaling_yield_universal_viscous_form
              momentsFromPremises setupFromPremises hypothesisFromPremises
                calculationFromPremises)
  exact
    certifyRoute context .firstSimilarityScaling firstSimilarityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem inertial_range_scaling_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDefinitions)
    (applicabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localIsotropyApplicability)
    (momentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localMomentStructure)
    (firstCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .firstSimilarityScaling)
    (setup : context.framework.InertialRangeSetup)
    (pathSetup : context.framework.InertialLimitPathSetup)
    (hypothesis : context.framework.SecondSimilarityHypothesis)
    (calculation : context.framework.InertialScalingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .inertialRangeScaling := by
  have setupClaim :=
    atomClaim context .inertialSetup .inertialRangeSetup (by rfl) setup
  have pathClaim :=
    atomClaim context .inertialLimitPath .inertialLimitPathSetup (by rfl) pathSetup
  have hypothesisClaim :=
    atomClaim context .secondHypothesis .secondSimilarityHypothesis
      (by rfl) hypothesis
  have calculationClaim :=
    atomClaim context .inertialCalculation .inertialScalingCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds inertialRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.firstSimilarityScaling, .localMomentStructure,
          .localIsotropyApplicability, .localDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact firstCertificate
    · exact momentCertificate
    · exact applicabilityCertificate
    · exact definitionsCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom inertialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInertialRangeSetup, .selectPhysicalInertialLimitPath, .advanceSecondSimilarityHypothesis,
        .supplyInertialScalingCalculation, .deriveInertialRangeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateInertialRangeSetup
        .inertialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .selectPhysicalInertialLimitPath
        .inertialLimitPath (by decide) pathClaim
    · exact certifyPremiseFreeStep context
        .advanceSecondSimilarityHypothesis .secondHypothesis
          (by decide) hypothesisClaim
    · exact certifyPremiseFreeStep context
        .supplyInertialScalingCalculation .inertialCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveInertialRangeResult
        [.firstResult, .inertialSetup, .inertialLimitPath, .secondHypothesis,
          .inertialCalculation] .inertialResult (by decide)
      intro premises
      have firstFromPremises :=
        atomOfPremise context
          [.firstResult, .inertialSetup, .inertialLimitPath, .secondHypothesis,
            .inertialCalculation]
          premises .firstResult .firstSimilarityResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.firstResult, .inertialSetup, .inertialLimitPath, .secondHypothesis,
            .inertialCalculation]
          premises .inertialSetup .inertialRangeSetup
            (by simp) (by rfl)
      have pathFromPremises :=
        atomOfPremise context
          [.firstResult, .inertialSetup, .inertialLimitPath, .secondHypothesis,
            .inertialCalculation]
          premises .inertialLimitPath .inertialLimitPathSetup
            (by simp) (by rfl)
      have hypothesisFromPremises :=
        atomOfPremise context
          [.firstResult, .inertialSetup, .inertialLimitPath, .secondHypothesis,
            .inertialCalculation]
          premises .secondHypothesis .secondSimilarityHypothesis
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.firstResult, .inertialSetup, .inertialLimitPath, .secondHypothesis,
            .inertialCalculation]
          premises .inertialCalculation .inertialScalingCalculation
            (by simp) (by rfl)
      exact atomClaim context .inertialResult .inertialRangeResult
        (by rfl)
          (context.framework
            |>.second_similarity_yields_viscosity_independent_two_thirds_law
              firstFromPremises setupFromPremises pathFromPremises hypothesisFromPremises
                calculationFromPremises)
  exact
    certifyRoute context .inertialRangeScaling inertialRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem longitudinal_transverse_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDefinitions)
    (applicabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localIsotropyApplicability)
    (momentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localMomentStructure)
    (firstCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .firstSimilarityScaling)
    (inertialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inertialRangeScaling)
    (setup : context.framework.ViscousRangeSetup)
    (calculation : context.framework.LongitudinalTransverseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longitudinalTransverseRelations := by
  have setupClaim :=
    atomClaim context .viscousSetup .viscousRangeSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .ratioCalculation
      .longitudinalTransverseCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds ratioRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.localMomentStructure, .inertialRangeScaling,
        .localIsotropyApplicability, .firstSimilarityScaling,
        .localDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact momentCertificate
    · exact inertialCertificate
    · exact applicabilityCertificate
    · exact firstCertificate
    · exact definitionsCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom ratioRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateViscousRangeSetup,
        .supplyLongitudinalTransverseCalculation,
        .deriveLongitudinalTransverseResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateViscousRangeSetup
        .viscousSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyLongitudinalTransverseCalculation .ratioCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveLongitudinalTransverseResult
        [.momentResult, .inertialResult, .viscousSetup, .ratioCalculation]
          .ratioResult (by decide)
      intro premises
      have momentsFromPremises :=
        atomOfPremise context
          [.momentResult, .inertialResult, .viscousSetup,
            .ratioCalculation]
          premises .momentResult .localMomentResult
            (by simp) (by rfl)
      have inertialFromPremises :=
        atomOfPremise context
          [.momentResult, .inertialResult, .viscousSetup,
            .ratioCalculation]
          premises .inertialResult .inertialRangeResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.momentResult, .inertialResult, .viscousSetup,
            .ratioCalculation]
          premises .viscousSetup .viscousRangeSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.momentResult, .inertialResult, .viscousSetup,
            .ratioCalculation]
          premises .ratioCalculation .longitudinalTransverseCalculation
            (by simp) (by rfl)
      exact atomClaim context .ratioResult .longitudinalTransverseResult
        (by rfl)
          (context.framework
            |>.incompressibility_relates_transverse_and_longitudinal_ranges
              momentsFromPremises inertialFromPremises setupFromPremises
                calculationFromPremises)
  exact
    certifyRoute context .longitudinalTransverseRelations ratioRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localDefinitions)
    (applicabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localIsotropyApplicability)
    (momentCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .localMomentStructure)
    (firstCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .firstSimilarityScaling)
    (inertialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inertialRangeScaling)
    (ratioCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longitudinalTransverseRelations)
    (testable :
      context.framework.calculatedConsequencesOfferedForExperimentalTestAt
        context.framework.selectedFlow context.framework.experimentalTestRegime)
    (notGlobal :
      ¬context.framework.exactGlobalValidityClaimedAt
        context.framework.selectedFlow context.framework.wholeFlowRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have testabilityClaim :=
    atomClaim context .testability .experimentalTestability
      (by rfl) testable
  have nonGlobalClaim :=
    atomClaim context .nonGlobalScope .exactGlobalNonclaim
      (by rfl) notGlobal
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.localDefinitions, .localIsotropyApplicability,
        .localMomentStructure, .firstSimilarityScaling,
        .inertialRangeScaling, .longitudinalTransverseRelations]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact definitionsCertificate
    · exact applicabilityCertificate
    · exact momentCertificate
    · exact firstCertificate
    · exact inertialCertificate
    · exact ratioCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainExperimentalTestability, .retainNonGlobalScope,
        .assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .retainExperimentalTestability
        .testability (by decide) testabilityClaim
    · exact certifyPremiseFreeStep context .retainNonGlobalScope
        .nonGlobalScope (by decide) nonGlobalClaim
    · apply certifyPremiseAwareStep context .assembleCompleteResult
        [.definitionsResult, .applicabilityResult, .momentResult,
          .firstResult, .inertialResult, .ratioResult, .testability,
          .nonGlobalScope] .completeResult (by decide)
      intro premises
      have definitionsFromPremises :=
        atomOfPremise context
          [.definitionsResult, .applicabilityResult, .momentResult,
            .firstResult, .inertialResult, .ratioResult, .testability,
            .nonGlobalScope]
          premises .definitionsResult .localDefinitionsResult
            (by simp) (by rfl)
      have applicabilityFromPremises :=
        atomOfPremise context
          [.definitionsResult, .applicabilityResult, .momentResult,
            .firstResult, .inertialResult, .ratioResult, .testability,
            .nonGlobalScope]
          premises .applicabilityResult .localIsotropyApplicabilityResult
            (by simp) (by rfl)
      have momentsFromPremises :=
        atomOfPremise context
          [.definitionsResult, .applicabilityResult, .momentResult,
            .firstResult, .inertialResult, .ratioResult, .testability,
            .nonGlobalScope]
          premises .momentResult .localMomentResult
            (by simp) (by rfl)
      have firstFromPremises :=
        atomOfPremise context
          [.definitionsResult, .applicabilityResult, .momentResult,
            .firstResult, .inertialResult, .ratioResult, .testability,
            .nonGlobalScope]
          premises .firstResult .firstSimilarityResult
            (by simp) (by rfl)
      have inertialFromPremises :=
        atomOfPremise context
          [.definitionsResult, .applicabilityResult, .momentResult,
            .firstResult, .inertialResult, .ratioResult, .testability,
            .nonGlobalScope]
          premises .inertialResult .inertialRangeResult
            (by simp) (by rfl)
      have ratiosFromPremises :=
        atomOfPremise context
          [.definitionsResult, .applicabilityResult, .momentResult,
            .firstResult, .inertialResult, .ratioResult, .testability,
            .nonGlobalScope]
          premises .ratioResult .longitudinalTransverseResult
            (by simp) (by rfl)
      have testabilityFromPremises :=
        atomOfPremise context
          [.definitionsResult, .applicabilityResult, .momentResult,
            .firstResult, .inertialResult, .ratioResult, .testability,
            .nonGlobalScope]
          premises .testability .experimentalTestability
            (by simp) (by rfl)
      have nonGlobalFromPremises :=
        atomOfPremise context
          [.definitionsResult, .applicabilityResult, .momentResult,
            .firstResult, .inertialResult, .ratioResult, .testability,
            .nonGlobalScope]
          premises .nonGlobalScope .exactGlobalNonclaim
            (by simp) (by rfl)
      exact atomClaim context .completeResult .completePaperResult
        (by rfl)
          (context.framework
            |>.paper_routes_retain_hypotheses_calculations_and_experimental_scope
              definitionsFromPremises applicabilityFromPremises
                momentsFromPremises firstFromPremises inertialFromPremises
                  ratiosFromPremises testabilityFromPremises
                    nonGlobalFromPremises)
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (randomSetup : context.framework.RandomIncrementSetup)
    (homogeneityDefinition : context.framework.LocalHomogeneityDefinition)
    (isotropyDefinition : context.framework.LocalIsotropyDefinition)
    (distinction :
      context.framework.localIsotropyDistinguishedFromWholeFlowIsotropyAt
        context.framework.selectedFlow context.framework.selectedRegion
          context.framework.wholeFlowRegion
            context.framework.localIsotropyRegime)
    (highReSetup : context.framework.HighReInteriorSetup)
    (localHypothesis :
      context.framework.LocalIsotropyApplicabilityHypothesis)
    (lawCorrespondence : context.framework.velocitySemantics.SelectedLawCorrespondence)
    (heuristic : context.framework.CascadeHeuristicAssessment)
    (isotropicMomentCalculation :
      context.framework.IsotropicMomentCalculation)
    (momentSetup : context.framework.IncompressibleMomentSetup)
    (incompressibilityMomentCalculation :
      context.framework.IncompressibilityMomentCalculation)
    (similaritySetup : context.framework.FinitePointSimilaritySetup)
    (firstHypothesis : context.framework.FirstSimilarityHypothesis)
    (normalizationCalculation :
      context.framework.DimensionalNormalizationCalculation)
    (inertialSetup : context.framework.InertialRangeSetup)
    (inertialPath : context.framework.InertialLimitPathSetup)
    (secondHypothesis : context.framework.SecondSimilarityHypothesis)
    (inertialCalculation : context.framework.InertialScalingCalculation)
    (viscousSetup : context.framework.ViscousRangeSetup)
    (ratioCalculation :
      context.framework.LongitudinalTransverseCalculation)
    (testable :
      context.framework.calculatedConsequencesOfferedForExperimentalTestAt
        context.framework.selectedFlow context.framework.experimentalTestRegime)
    (notGlobal :
      ¬context.framework.exactGlobalValidityClaimedAt
        context.framework.selectedFlow context.framework.wholeFlowRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have definitionsCertificate :=
    local_definitions_route_is_semantically_realized context randomSetup
      homogeneityDefinition isotropyDefinition distinction
  have applicabilityCertificate :=
    local_isotropy_applicability_route_is_semantically_realized
      context definitionsCertificate highReSetup localHypothesis lawCorrespondence heuristic
  have momentCertificate :=
    local_moment_structure_route_is_semantically_realized
      context definitionsCertificate applicabilityCertificate
        isotropicMomentCalculation momentSetup
          incompressibilityMomentCalculation
  have firstCertificate :=
    first_similarity_scaling_route_is_semantically_realized
      context definitionsCertificate applicabilityCertificate
        momentCertificate similaritySetup firstHypothesis normalizationCalculation
  have inertialCertificate :=
    inertial_range_scaling_route_is_semantically_realized
      context definitionsCertificate applicabilityCertificate
        momentCertificate firstCertificate inertialSetup inertialPath
          secondHypothesis inertialCalculation
  have ratioCertificate :=
    longitudinal_transverse_route_is_semantically_realized
      context definitionsCertificate applicabilityCertificate
        momentCertificate firstCertificate inertialCertificate
          viscousSetup ratioCalculation
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context definitionsCertificate applicabilityCertificate
        momentCertificate firstCertificate inertialCertificate
          ratioCertificate testable notGlobal
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.localDefinitions, .localIsotropyApplicability,
        .localMomentStructure, .firstSimilarityScaling,
        .inertialRangeScaling, .longitudinalTransverseRelations,
        .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact definitionsCertificate
  · exact applicabilityCertificate
  · exact momentCertificate
  · exact firstCertificate
  · exact inertialCertificate
  · exact ratioCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.KolmogorovLocalStructure1941
