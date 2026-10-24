import PhysicsLogic.Papers.HawkingOpenUniverses1965
import PhysicsLogic.Papers.HawkingOpenUniverses1965.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Hawking 1965 Open Universes

Every source-map atom has paper-local proposition-valued semantics. The route
certificates distinguish the exact large-sphere calculation, the imported
global incompleteness theorem, finite-margin perturbation robustness, the
weaker global proposal, and the paper's directional scope. Ordinary result
steps rebuild their conclusions from exact checked premise maps; the two
reductio routes keep temporary completeness explicit while retaining imported
contracts as independent source inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HawkingOpenUniverses1965

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : HawkingTypes) where
  framework : OpenUniverseFramework T

namespace SemanticContext

variable {T : HawkingTypes}

def PastTrappedResult (context : SemanticContext T) : Prop :=
  context.framework.opticalConvergenceCalculation
      context.framework.homogeneousSpacetime
        context.framework.homogeneousLargeSphere
          context.framework.pastDirection context.framework.selectedRegime ∧
    context.framework.convergencePositiveByMargin
      context.framework.inwardPastFamily
        context.framework.homogeneousLargeSphere
          context.framework.pastDirection
            context.framework.homogeneousSpacetime
              context.framework.positiveConvergenceMargin
                context.framework.selectedRegime ∧
    context.framework.convergencePositiveByMargin
      context.framework.outwardPastFamily
        context.framework.homogeneousLargeSphere
          context.framework.pastDirection
            context.framework.homogeneousSpacetime
              context.framework.positiveConvergenceMargin
                context.framework.selectedRegime ∧
    context.framework.finitePositiveMargin
      context.framework.positiveConvergenceMargin ∧
    context.framework.closedSpacelikeSurfaceIn
      context.framework.homogeneousLargeSphere
        context.framework.homogeneousSpacetime
          context.framework.selectedRegime ∧
    context.framework.trappedToward
      context.framework.homogeneousLargeSphere context.framework.pastDirection
        context.framework.homogeneousSpacetime
          context.framework.selectedRegime

def PerturbationLocalInputs (context : SemanticContext T) : Prop :=
  context.framework.perturbationOf
      context.framework.selectedPerturbation
        context.framework.homogeneousSpacetime
          context.framework.perturbedSpacetime
            context.framework.selectedRegime ∧
    context.framework.perturbationSmallRelativeToMargin
      context.framework.selectedPerturbation
        context.framework.positiveConvergenceMargin
          context.framework.selectedRegime ∧
    context.framework.largeScaleSimilar
      context.framework.perturbedSpacetime
        context.framework.homogeneousSpacetime
          context.framework.selectedRegime ∧
    (¬context.framework.exactLocalSymmetry
      context.framework.perturbedSpacetime context.framework.selectedRegime) ∧
    context.framework.SelectedFiniteConvergenceMarginAt

def PerturbedTrappedResult (context : SemanticContext T) : Prop :=
  context.framework.convergenceMarginPreserved
      context.framework.selectedPerturbation context.framework.inwardPastFamily
        context.framework.perturbedLargeSphere context.framework.pastDirection
          context.framework.perturbedSpacetime
            context.framework.positiveConvergenceMargin
              context.framework.selectedRegime ∧
    context.framework.convergenceMarginPreserved
      context.framework.selectedPerturbation context.framework.outwardPastFamily
        context.framework.perturbedLargeSphere context.framework.pastDirection
          context.framework.perturbedSpacetime
            context.framework.positiveConvergenceMargin
              context.framework.selectedRegime ∧
    context.framework.PastTrappedSurfaceSetupAt
      context.framework.perturbedSpacetime
        context.framework.perturbedCauchySurface
          context.framework.perturbedLargeSphere
            context.framework.perturbedPastBoundary

def RobustResult (context : SemanticContext T) : Prop :=
  (¬context.framework.nullCompleteToward
      context.framework.perturbedSpacetime context.framework.pastDirection
        context.framework.selectedRegime) ∧
    ¬context.framework.localIrregularitiesPreventPastIncompleteness
      context.framework.perturbedSpacetime context.framework.selectedRegime

def QualifiedConclusion (context : SemanticContext T) : Prop :=
  (¬context.framework.nullCompleteToward
      context.framework.perturbedSpacetime context.framework.pastDirection
        context.framework.selectedRegime) ∧
    context.framework.physicalSingularityInterpretation
      context.framework.perturbedSpacetime context.framework.pastDirection
        context.framework.selectedRegime ∧
    ¬context.framework.curvatureDivergenceCalculated
      context.framework.perturbedSpacetime context.framework.selectedRegime ∧
    ¬context.framework.futureIncompletenessEstablished
      context.framework.perturbedSpacetime context.framework.selectedRegime ∧
    ¬context.framework.closedUniverseExtensionEstablished
      context.framework.selectedRegime

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .historicalMotivation =>
      context.framework.HistoricalMotivation
  | .earlierSymmetryScope =>
      context.framework.exactSymmetryRequiredByEarlierResult
          context.framework.homogeneousSpacetime
            context.framework.selectedRegime ∧
        context.framework.perturbationsAvoidPastSingularityClaimed
          context.framework.perturbedSpacetime context.framework.selectedRegime
  | .openUniverseModelSetup =>
      context.framework.OpenUniverseModelSetup
  | .largeSphereConvergenceCalculation =>
      context.framework.LargeSpherePastConvergenceCalculation
  | .printedLargeSphereConvergenceFormula =>
      context.framework.PrintedLargeSphereConvergenceFormulaAt
  | .pastTrappedSurface =>
      context.PastTrappedResult
  | .homogeneousGlobalSetup =>
      context.framework.GlobalCausalSetupAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary
  | .homogeneousPastCompletenessHypothesis =>
      context.framework.nullCompleteToward
        context.framework.homogeneousSpacetime context.framework.pastDirection
          context.framework.selectedRegime
  | .importedHomogeneousFocusingCalculation =>
      context.framework.ImportedFocusingCalculationAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary
  | .homogeneousFocusingResult =>
      context.framework.orthogonalNullCongruencesFocusAtFiniteAffineParameter
        context.framework.homogeneousLargeSphere
          context.framework.pastDirection
            context.framework.homogeneousSpacetime
              context.framework.selectedRegime
  | .importedHomogeneousBoundaryCalculation =>
      context.framework.ImportedCompactBoundaryCalculationAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary
  | .homogeneousBoundaryResult =>
      context.framework.causalBoundaryOf
          context.framework.homogeneousPastBoundary
            context.framework.homogeneousLargeSphere
              context.framework.pastDirection
                context.framework.homogeneousSpacetime
                  context.framework.selectedRegime ∧
        context.framework.boundaryCompact
          context.framework.homogeneousPastBoundary
  | .importedHomogeneousTopologyCalculation =>
      context.framework.ImportedTopologyObstructionAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary
  | .homogeneousPastIncompleteness =>
      ¬context.framework.nullCompleteToward
        context.framework.homogeneousSpacetime context.framework.pastDirection
          context.framework.selectedRegime
  | .perturbationLocalInputs =>
      context.PerturbationLocalInputs
  | .perturbationSetup =>
      context.framework.PerturbationRobustnessSetup
  | .perturbationCalculation =>
      context.framework.PerturbationRobustnessCalculation
  | .perturbedPastTrappedSurface =>
      context.PerturbedTrappedResult
  | .perturbedGlobalSetup =>
      context.framework.GlobalCausalSetupAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary
  | .perturbedPastCompletenessHypothesis =>
      context.framework.nullCompleteToward
        context.framework.perturbedSpacetime context.framework.pastDirection
          context.framework.selectedRegime
  | .importedPerturbedFocusingCalculation =>
      context.framework.ImportedFocusingCalculationAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary
  | .perturbedFocusingResult =>
      context.framework.orthogonalNullCongruencesFocusAtFiniteAffineParameter
        context.framework.perturbedLargeSphere context.framework.pastDirection
          context.framework.perturbedSpacetime
            context.framework.selectedRegime
  | .importedPerturbedBoundaryCalculation =>
      context.framework.ImportedCompactBoundaryCalculationAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary
  | .perturbedBoundaryResult =>
      context.framework.causalBoundaryOf
          context.framework.perturbedPastBoundary
            context.framework.perturbedLargeSphere
              context.framework.pastDirection
                context.framework.perturbedSpacetime
                  context.framework.selectedRegime ∧
        context.framework.boundaryCompact
          context.framework.perturbedPastBoundary
  | .importedPerturbedTopologyCalculation =>
      context.framework.ImportedTopologyObstructionAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary
  | .perturbedPastIncompleteness =>
      ¬context.framework.nullCompleteToward
        context.framework.perturbedSpacetime context.framework.pastDirection
          context.framework.selectedRegime
  | .localIrregularityInterpretation =>
      context.framework.LocalIrregularityInterpretation
  | .robustPastIncompleteness =>
      context.RobustResult
  | .weakerGlobalConditions =>
      context.framework.WeakerGlobalConditions
  | .weakerGlobalCalculation =>
      context.framework.WeakerGlobalReplacementCalculation
  | .weakerGlobalReplacement =>
      context.framework.weakerConditionsReplaceCauchyAssumption
        context.framework.perturbedSpacetime context.framework.selectedRegime
  | .physicalSingularityInterpretation =>
      context.framework.physicalSingularityInterpretation
        context.framework.perturbedSpacetime context.framework.pastDirection
          context.framework.selectedRegime
  | .paperScope =>
      context.framework.PaperScope
  | .qualifiedConclusion =>
      context.QualifiedConclusion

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

theorem cosmological_model_atom_retains_equation_one_and_cover_alternative
    (context : SemanticContext T)
    (setup : context.interpretAtom .openUniverseModelSetup) :
    context.framework.SelectedRobertsonWalkerMetricFormulaAt ∧
      context.framework.SelectedHyperbolicCoveringAlternativeAt :=
  context.framework.cosmological_setup_retains_metric_and_hyperbolic_cover_alternative
    setup

theorem perturbation_setup_atom_retains_quantitative_two_family_margin
    (context : SemanticContext T)
    (setup : context.interpretAtom .perturbationSetup) :
    context.framework.SelectedFiniteConvergenceMarginAt :=
  context.framework.robustness_setup_retains_original_two_family_margin setup

theorem weaker_global_atom_retains_original_density_and_flow_bounds
    (context : SemanticContext T)
    (conditions : context.interpretAtom .weakerGlobalConditions) :
    context.framework.SelectedMatterFlowGlobalConditionsAt :=
  context.framework.weaker_conditions_retain_original_matter_flow_bounds
    conditions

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
    (id : StepId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusionId))
    (holds : argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusionId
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
    (id : StepId) (premises : List ClaimId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusionId))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusionId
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

theorem historical_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (motivation : context.framework.HistoricalMotivation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .historicalScope := by
  have motivationClaim :=
    atomClaim context .historicalMotivation .historicalMotivation
      (by rfl) motivation
  have stepsSound :
      argument.StepsSound context.interpretAtom historicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHistoricalMotivation, .deriveSymmetryScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateHistoricalMotivation
        .historicalMotivation (by decide) motivationClaim
    · apply certifyPremiseAwareStep context .deriveSymmetryScope
        [.historicalMotivation] .symmetryScope (by decide)
      intro premises
      have motivationFromPremises :=
        atomOfPremise context [.historicalMotivation] premises
          .historicalMotivation .historicalMotivation
            (by simp) (by rfl)
      exact atomClaim context .symmetryScope .earlierSymmetryScope
        (by rfl)
          (context.framework
            |>.earlier_exact_results_leave_the_perturbation_claim_open
              motivationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds historicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .historicalScope historicalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem past_trapped_surface_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.OpenUniverseModelSetup)
    (calculation :
      context.framework.LargeSpherePastConvergenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pastTrappedSurface := by
  have setupClaim :=
    atomClaim context .modelSetup .openUniverseModelSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .convergenceCalculation
      .largeSphereConvergenceCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom trappedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOpenModel, .supplyLargeSphereCalculation,
        .retainPrintedLargeSphereFormula, .derivePastTrappedSurface]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateOpenModel
        .modelSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyLargeSphereCalculation
        .convergenceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedLargeSphereFormula
        [.modelSetup, .convergenceCalculation]
        .convergenceFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.modelSetup, .convergenceCalculation]
          premises .modelSetup .openUniverseModelSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.modelSetup, .convergenceCalculation]
          premises .convergenceCalculation
            .largeSphereConvergenceCalculation (by simp) (by rfl)
      exact atomClaim context .convergenceFormula
        .printedLargeSphereConvergenceFormula (by rfl)
          (context.framework
            |>.large_sphere_calculation_retains_printed_convergence_formula
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .derivePastTrappedSurface
        [.modelSetup, .convergenceCalculation] .trappedResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.modelSetup, .convergenceCalculation]
          premises .modelSetup .openUniverseModelSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.modelSetup, .convergenceCalculation]
          premises .convergenceCalculation
            .largeSphereConvergenceCalculation (by simp) (by rfl)
      exact atomClaim context .trappedResult .pastTrappedSurface
        (by rfl)
          (context.framework
            |>.sufficiently_large_flat_or_open_sphere_is_past_trapped
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds trappedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .pastTrappedSurface trappedRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem homogeneous_incompleteness_route_is_semantically_realized
    (context : SemanticContext T)
    (trappedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pastTrappedSurface)
    (global :
      context.framework.GlobalCausalSetupAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary)
    (focusing :
      context.framework.ImportedFocusingCalculationAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary)
    (boundary :
      context.framework.ImportedCompactBoundaryCalculationAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary)
    (topology :
      context.framework.ImportedTopologyObstructionAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .homogeneousIncompleteness := by
  have globalClaim :=
    atomClaim context .homogeneousGlobal .homogeneousGlobalSetup
      (by rfl) global
  have focusingClaim :=
    atomClaim context .homogeneousFocusingCalculation
      .importedHomogeneousFocusingCalculation (by rfl) focusing
  have boundaryClaim :=
    atomClaim context .homogeneousBoundaryCalculation
      .importedHomogeneousBoundaryCalculation (by rfl) boundary
  have topologyClaim :=
    atomClaim context .homogeneousTopologyCalculation
      .importedHomogeneousTopologyCalculation (by rfl) topology
  have stepsSound :
      argument.StepsSound context.interpretAtom homogeneousRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHomogeneousGlobal, .supposeHomogeneousPastCompleteness,
        .supplyHomogeneousFocusingCalculation,
        .deriveHomogeneousFocusing,
        .supplyHomogeneousBoundaryCalculation,
        .deriveHomogeneousBoundary,
        .supplyHomogeneousTopologyCalculation,
        .deriveHomogeneousIncompleteness]
    have stepIdsNodup : argument.stepIds.Nodup := by
      decide
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHomogeneousGlobal
        .homogeneousGlobal (by decide) globalClaim
    · exact PaperArgument.stepSound_of_reductio_hypothesis_lookup
        argument context.interpretAtom
          .supposeHomogeneousPastCompleteness stepIdsNodup (by decide)
    · exact certifyPremiseFreeStep context
        .supplyHomogeneousFocusingCalculation
        .homogeneousFocusingCalculation (by decide) focusingClaim
    · apply certifyPremiseAwareStep context .deriveHomogeneousFocusing
        [.homogeneousGlobal, .trappedResult,
          .homogeneousCompletenessHypothesis,
          .homogeneousFocusingCalculation]
        .homogeneousFocusingResult (by decide)
      intro premises
      have routeGlobal :=
        atomOfPremise context
          [.homogeneousGlobal, .trappedResult,
            .homogeneousCompletenessHypothesis,
            .homogeneousFocusingCalculation]
          premises .homogeneousGlobal .homogeneousGlobalSetup
            (by simp) (by rfl)
      have routeTrapped :=
        atomOfPremise context
          [.homogeneousGlobal, .trappedResult,
            .homogeneousCompletenessHypothesis,
            .homogeneousFocusingCalculation]
          premises .trappedResult .pastTrappedSurface
            (by simp) (by rfl)
      have routeComplete :=
        atomOfPremise context
          [.homogeneousGlobal, .trappedResult,
            .homogeneousCompletenessHypothesis,
            .homogeneousFocusingCalculation]
          premises .homogeneousCompletenessHypothesis
            .homogeneousPastCompletenessHypothesis
              (by simp) (by rfl)
      have routeFocusing :=
        atomOfPremise context
          [.homogeneousGlobal, .trappedResult,
            .homogeneousCompletenessHypothesis,
            .homogeneousFocusingCalculation]
          premises .homogeneousFocusingCalculation
            .importedHomogeneousFocusingCalculation
              (by simp) (by rfl)
      exact atomClaim context .homogeneousFocusingResult
        .homogeneousFocusingResult (by rfl)
          (routeFocusing routeGlobal.2
            ⟨routeTrapped.2.2.2.2.1, routeTrapped.2.2.2.2.2⟩
              routeComplete)
    · exact certifyPremiseFreeStep context
        .supplyHomogeneousBoundaryCalculation
        .homogeneousBoundaryCalculation (by decide) boundaryClaim
    · apply certifyPremiseAwareStep context .deriveHomogeneousBoundary
        [.homogeneousGlobal, .trappedResult,
          .homogeneousCompletenessHypothesis,
          .homogeneousFocusingResult,
          .homogeneousBoundaryCalculation]
        .homogeneousBoundaryResult (by decide)
      intro premises
      have routeGlobal :=
        atomOfPremise context
          [.homogeneousGlobal, .trappedResult,
            .homogeneousCompletenessHypothesis,
            .homogeneousFocusingResult,
            .homogeneousBoundaryCalculation]
          premises .homogeneousGlobal .homogeneousGlobalSetup
            (by simp) (by rfl)
      have routeTrapped :=
        atomOfPremise context
          [.homogeneousGlobal, .trappedResult,
            .homogeneousCompletenessHypothesis,
            .homogeneousFocusingResult,
            .homogeneousBoundaryCalculation]
          premises .trappedResult .pastTrappedSurface
            (by simp) (by rfl)
      have routeComplete :=
        atomOfPremise context
          [.homogeneousGlobal, .trappedResult,
            .homogeneousCompletenessHypothesis,
            .homogeneousFocusingResult,
            .homogeneousBoundaryCalculation]
          premises .homogeneousCompletenessHypothesis
            .homogeneousPastCompletenessHypothesis
              (by simp) (by rfl)
      have routeFocused :=
        atomOfPremise context
          [.homogeneousGlobal, .trappedResult,
            .homogeneousCompletenessHypothesis,
            .homogeneousFocusingResult,
            .homogeneousBoundaryCalculation]
          premises .homogeneousFocusingResult
            .homogeneousFocusingResult (by simp) (by rfl)
      have routeBoundary :=
        atomOfPremise context
          [.homogeneousGlobal, .trappedResult,
            .homogeneousCompletenessHypothesis,
            .homogeneousFocusingResult,
            .homogeneousBoundaryCalculation]
          premises .homogeneousBoundaryCalculation
            .importedHomogeneousBoundaryCalculation
              (by simp) (by rfl)
      exact atomClaim context .homogeneousBoundaryResult
        .homogeneousBoundaryResult (by rfl)
          (routeBoundary routeGlobal.2
            ⟨routeTrapped.2.2.2.2.1, routeTrapped.2.2.2.2.2⟩
              routeComplete routeFocused)
    · exact certifyPremiseFreeStep context
        .supplyHomogeneousTopologyCalculation
        .homogeneousTopologyCalculation (by decide) topologyClaim
    · apply certifyPremiseAwareStep context
        .deriveHomogeneousIncompleteness
        [.homogeneousCompletenessHypothesis, .homogeneousGlobal,
          .trappedResult, .homogeneousBoundaryResult,
          .homogeneousTopologyCalculation]
        .homogeneousIncompleteness (by decide)
      intro premises
      have routeGlobal :=
        atomOfPremise context
          [.homogeneousCompletenessHypothesis, .homogeneousGlobal,
            .trappedResult, .homogeneousBoundaryResult,
            .homogeneousTopologyCalculation]
          premises .homogeneousGlobal .homogeneousGlobalSetup
            (by simp) (by rfl)
      have routeTrapped :=
        atomOfPremise context
          [.homogeneousCompletenessHypothesis, .homogeneousGlobal,
            .trappedResult, .homogeneousBoundaryResult,
            .homogeneousTopologyCalculation]
          premises .trappedResult .pastTrappedSurface
            (by simp) (by rfl)
      have routeBoundary :=
        atomOfPremise context
          [.homogeneousCompletenessHypothesis, .homogeneousGlobal,
            .trappedResult, .homogeneousBoundaryResult,
            .homogeneousTopologyCalculation]
          premises .homogeneousBoundaryResult
            .homogeneousBoundaryResult (by simp) (by rfl)
      have routeTopology :=
        atomOfPremise context
          [.homogeneousCompletenessHypothesis, .homogeneousGlobal,
            .trappedResult, .homogeneousBoundaryResult,
            .homogeneousTopologyCalculation]
          premises .homogeneousTopologyCalculation
            .importedHomogeneousTopologyCalculation
              (by simp) (by rfl)
      exact atomClaim context .homogeneousIncompleteness
        .homogeneousPastIncompleteness (by rfl) fun _ =>
          routeTopology routeGlobal.2
            ⟨routeTrapped.2.2.2.2.1, routeTrapped.2.2.2.2.2⟩
              routeBoundary.1 routeBoundary.2
  constructor
  · exact stepsSound
  · change argument.ClaimsHold context.interpretAtom
      [.homogeneousIncompleteness]
    have dependencies :
        routedArgument.RoutesSemanticallyCertified context.interpretAtom
          (routedArgument.routeDependencyIds homogeneousRoute) := by
      change routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.pastTrappedSurface]
      intro routeId routeMem
      simp at routeMem
      rcases routeMem with rfl
      exact trappedCertificate
    have dependencyClaims :=
      RoutedArgument.routeDependencyClaimsHold_of_certified_routes
        routedArgument context.interpretAtom homogeneousRoute
          (by decide) dependencies
    have inheritedTrappedResult :=
      atomOfPremise context
        (routedArgument.routeDependencyClaims homogeneousRoute)
        dependencyClaims .trappedResult .pastTrappedSurface
          (by decide) (by rfl)
    have trapped :
        context.framework.PastTrappedSurfaceSetupAt
          context.framework.homogeneousSpacetime
            context.framework.homogeneousCauchySurface
              context.framework.homogeneousLargeSphere
                context.framework.homogeneousPastBoundary :=
      ⟨rfl, inheritedTrappedResult.2.2.2.2.1,
        inheritedTrappedResult.2.2.2.2.2⟩
    have result :=
      context.framework
        |>.expanding_flat_or_open_model_is_past_null_incomplete
          global trapped focusing boundary topology
    intro claimId claimMem
    simp at claimMem
    rcases claimMem with rfl
    exact atomClaim context .homogeneousIncompleteness
      .homogeneousPastIncompleteness (by rfl) result

theorem perturbation_robustness_route_is_semantically_realized
    (context : SemanticContext T)
    (trappedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pastTrappedSurface)
    (localInputs : context.PerturbationLocalInputs)
    (calculation : context.framework.PerturbationRobustnessCalculation)
    (global :
      context.framework.GlobalCausalSetupAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary)
    (focusing :
      context.framework.ImportedFocusingCalculationAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary)
    (boundary :
      context.framework.ImportedCompactBoundaryCalculationAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary)
    (topology :
      context.framework.ImportedTopologyObstructionAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary)
    (interpretation :
      context.framework.LocalIrregularityInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbationRobustness := by
  have localInputsClaim :=
    atomClaim context .perturbationInputs .perturbationLocalInputs
      (by rfl) localInputs
  have calculationClaim :=
    atomClaim context .perturbationCalculation .perturbationCalculation
      (by rfl) calculation
  have globalClaim :=
    atomClaim context .perturbedGlobal .perturbedGlobalSetup
      (by rfl) global
  have focusingClaim :=
    atomClaim context .perturbedFocusingCalculation
      .importedPerturbedFocusingCalculation (by rfl) focusing
  have boundaryClaim :=
    atomClaim context .perturbedBoundaryCalculation
      .importedPerturbedBoundaryCalculation (by rfl) boundary
  have topologyClaim :=
    atomClaim context .perturbedTopologyCalculation
      .importedPerturbedTopologyCalculation (by rfl) topology
  have interpretationClaim :=
    atomClaim context .irregularityInterpretation
      .localIrregularityInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom perturbationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePerturbationInputs, .derivePerturbationSetup,
        .supplyPerturbationCalculation,
        .derivePerturbedTrappedSurface, .statePerturbedGlobal,
        .supposePerturbedPastCompleteness,
        .supplyPerturbedFocusingCalculation,
        .derivePerturbedFocusing,
        .supplyPerturbedBoundaryCalculation,
        .derivePerturbedBoundary,
        .supplyPerturbedTopologyCalculation,
        .derivePerturbedIncompleteness,
        .stateIrregularityInterpretation, .deriveRobustIncompleteness]
    have stepIdsNodup : argument.stepIds.Nodup := by
      decide
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePerturbationInputs
        .perturbationInputs (by decide) localInputsClaim
    · apply certifyPremiseAwareStep context .derivePerturbationSetup
        [.trappedResult, .perturbationInputs]
        .perturbationSetup (by decide)
      intro premises
      have homogeneousTrapped :=
        atomOfPremise context [.trappedResult, .perturbationInputs]
          premises .trappedResult .pastTrappedSurface
            (by simp) (by rfl)
      have selectedLocalInputs :=
        atomOfPremise context [.trappedResult, .perturbationInputs]
          premises .perturbationInputs .perturbationLocalInputs
            (by simp) (by rfl)
      exact atomClaim context .perturbationSetup .perturbationSetup
        (by rfl)
          ⟨homogeneousTrapped.2.2.2.1, selectedLocalInputs⟩
    · exact certifyPremiseFreeStep context .supplyPerturbationCalculation
        .perturbationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .derivePerturbedTrappedSurface
        [.perturbationSetup, .perturbationCalculation]
        .perturbedTrapped (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.perturbationSetup, .perturbationCalculation]
          premises .perturbationSetup .perturbationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.perturbationSetup, .perturbationCalculation]
          premises .perturbationCalculation .perturbationCalculation
            (by simp) (by rfl)
      exact atomClaim context .perturbedTrapped
        .perturbedPastTrappedSurface (by rfl)
          (context.framework
            |>.finite_convergence_margin_preserves_a_past_trapped_surface
              setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .statePerturbedGlobal
        .perturbedGlobal (by decide) globalClaim
    · exact PaperArgument.stepSound_of_reductio_hypothesis_lookup
        argument context.interpretAtom
          .supposePerturbedPastCompleteness stepIdsNodup (by decide)
    · exact certifyPremiseFreeStep context
        .supplyPerturbedFocusingCalculation
        .perturbedFocusingCalculation (by decide) focusingClaim
    · apply certifyPremiseAwareStep context .derivePerturbedFocusing
        [.perturbedGlobal, .perturbedTrapped,
          .perturbedCompletenessHypothesis,
          .perturbedFocusingCalculation]
        .perturbedFocusingResult (by decide)
      intro premises
      have routeGlobal :=
        atomOfPremise context
          [.perturbedGlobal, .perturbedTrapped,
            .perturbedCompletenessHypothesis,
            .perturbedFocusingCalculation]
          premises .perturbedGlobal .perturbedGlobalSetup
            (by simp) (by rfl)
      have routeTrapped :=
        atomOfPremise context
          [.perturbedGlobal, .perturbedTrapped,
            .perturbedCompletenessHypothesis,
            .perturbedFocusingCalculation]
          premises .perturbedTrapped .perturbedPastTrappedSurface
            (by simp) (by rfl)
      have routeComplete :=
        atomOfPremise context
          [.perturbedGlobal, .perturbedTrapped,
            .perturbedCompletenessHypothesis,
            .perturbedFocusingCalculation]
          premises .perturbedCompletenessHypothesis
            .perturbedPastCompletenessHypothesis
              (by simp) (by rfl)
      have routeFocusing :=
        atomOfPremise context
          [.perturbedGlobal, .perturbedTrapped,
            .perturbedCompletenessHypothesis,
            .perturbedFocusingCalculation]
          premises .perturbedFocusingCalculation
            .importedPerturbedFocusingCalculation
              (by simp) (by rfl)
      exact atomClaim context .perturbedFocusingResult
        .perturbedFocusingResult (by rfl)
          (routeFocusing routeGlobal.2 routeTrapped.2.2.2
            routeComplete)
    · exact certifyPremiseFreeStep context
        .supplyPerturbedBoundaryCalculation
        .perturbedBoundaryCalculation (by decide) boundaryClaim
    · apply certifyPremiseAwareStep context .derivePerturbedBoundary
        [.perturbedGlobal, .perturbedTrapped,
          .perturbedCompletenessHypothesis,
          .perturbedFocusingResult,
          .perturbedBoundaryCalculation]
        .perturbedBoundaryResult (by decide)
      intro premises
      have routeGlobal :=
        atomOfPremise context
          [.perturbedGlobal, .perturbedTrapped,
            .perturbedCompletenessHypothesis,
            .perturbedFocusingResult,
            .perturbedBoundaryCalculation]
          premises .perturbedGlobal .perturbedGlobalSetup
            (by simp) (by rfl)
      have routeTrapped :=
        atomOfPremise context
          [.perturbedGlobal, .perturbedTrapped,
            .perturbedCompletenessHypothesis,
            .perturbedFocusingResult,
            .perturbedBoundaryCalculation]
          premises .perturbedTrapped .perturbedPastTrappedSurface
            (by simp) (by rfl)
      have routeComplete :=
        atomOfPremise context
          [.perturbedGlobal, .perturbedTrapped,
            .perturbedCompletenessHypothesis,
            .perturbedFocusingResult,
            .perturbedBoundaryCalculation]
          premises .perturbedCompletenessHypothesis
            .perturbedPastCompletenessHypothesis
              (by simp) (by rfl)
      have routeFocused :=
        atomOfPremise context
          [.perturbedGlobal, .perturbedTrapped,
            .perturbedCompletenessHypothesis,
            .perturbedFocusingResult,
            .perturbedBoundaryCalculation]
          premises .perturbedFocusingResult
            .perturbedFocusingResult (by simp) (by rfl)
      have routeBoundary :=
        atomOfPremise context
          [.perturbedGlobal, .perturbedTrapped,
            .perturbedCompletenessHypothesis,
            .perturbedFocusingResult,
            .perturbedBoundaryCalculation]
          premises .perturbedBoundaryCalculation
            .importedPerturbedBoundaryCalculation
              (by simp) (by rfl)
      exact atomClaim context .perturbedBoundaryResult
        .perturbedBoundaryResult (by rfl)
          (routeBoundary routeGlobal.2 routeTrapped.2.2.2
            routeComplete routeFocused)
    · exact certifyPremiseFreeStep context
        .supplyPerturbedTopologyCalculation
        .perturbedTopologyCalculation (by decide) topologyClaim
    · apply certifyPremiseAwareStep context
        .derivePerturbedIncompleteness
        [.perturbedCompletenessHypothesis, .perturbedGlobal,
          .perturbedTrapped, .perturbedBoundaryResult,
          .perturbedTopologyCalculation]
        .perturbedIncompleteness (by decide)
      intro premises
      have routeGlobal :=
        atomOfPremise context
          [.perturbedCompletenessHypothesis, .perturbedGlobal,
            .perturbedTrapped, .perturbedBoundaryResult,
            .perturbedTopologyCalculation]
          premises .perturbedGlobal .perturbedGlobalSetup
            (by simp) (by rfl)
      have routeTrapped :=
        atomOfPremise context
          [.perturbedCompletenessHypothesis, .perturbedGlobal,
            .perturbedTrapped, .perturbedBoundaryResult,
            .perturbedTopologyCalculation]
          premises .perturbedTrapped .perturbedPastTrappedSurface
            (by simp) (by rfl)
      have routeBoundary :=
        atomOfPremise context
          [.perturbedCompletenessHypothesis, .perturbedGlobal,
            .perturbedTrapped, .perturbedBoundaryResult,
            .perturbedTopologyCalculation]
          premises .perturbedBoundaryResult .perturbedBoundaryResult
            (by simp) (by rfl)
      have routeTopology :=
        atomOfPremise context
          [.perturbedCompletenessHypothesis, .perturbedGlobal,
            .perturbedTrapped, .perturbedBoundaryResult,
            .perturbedTopologyCalculation]
          premises .perturbedTopologyCalculation
            .importedPerturbedTopologyCalculation
              (by simp) (by rfl)
      exact atomClaim context .perturbedIncompleteness
        .perturbedPastIncompleteness (by rfl) fun _ =>
          routeTopology routeGlobal.2 routeTrapped.2.2.2
            routeBoundary.1 routeBoundary.2
    · exact certifyPremiseFreeStep context .stateIrregularityInterpretation
        .irregularityInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveRobustIncompleteness
        [.perturbedIncompleteness, .irregularityInterpretation]
        .robustIncompleteness (by decide)
      intro premises
      have routeIncomplete :=
        atomOfPremise context
          [.perturbedIncompleteness, .irregularityInterpretation]
          premises .perturbedIncompleteness
            .perturbedPastIncompleteness (by simp) (by rfl)
      have routeInterpretation :=
        atomOfPremise context
          [.perturbedIncompleteness, .irregularityInterpretation]
          premises .irregularityInterpretation
            .localIrregularityInterpretation (by simp) (by rfl)
      exact atomClaim context .robustIncompleteness
        .robustPastIncompleteness (by rfl)
          ⟨routeIncomplete, routeInterpretation routeIncomplete⟩
  constructor
  · exact stepsSound
  · change argument.ClaimsHold context.interpretAtom
      [.robustIncompleteness]
    have dependencies :
        routedArgument.RoutesSemanticallyCertified context.interpretAtom
          (routedArgument.routeDependencyIds perturbationRoute) := by
      change routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.pastTrappedSurface]
      intro routeId routeMem
      simp at routeMem
      rcases routeMem with rfl
      exact trappedCertificate
    have dependencyClaims :=
      RoutedArgument.routeDependencyClaimsHold_of_certified_routes
        routedArgument context.interpretAtom perturbationRoute
          (by decide) dependencies
    have homogeneousTrapped :=
      atomOfPremise context
        (routedArgument.routeDependencyClaims perturbationRoute)
        dependencyClaims .trappedResult .pastTrappedSurface
          (by decide) (by rfl)
    have routeSetup : context.framework.PerturbationRobustnessSetup :=
      ⟨homogeneousTrapped.2.2.2.1, localInputs⟩
    have result :=
      context.framework
        |>.local_irregularities_do_not_remove_past_incompleteness
          routeSetup calculation global focusing boundary topology
            interpretation
    intro claimId claimMem
    simp at claimMem
    rcases claimMem with rfl
    exact atomClaim context .robustIncompleteness
      .robustPastIncompleteness (by rfl) result

theorem weaker_global_conditions_route_is_semantically_realized
    (context : SemanticContext T)
    (conditions : context.framework.WeakerGlobalConditions)
    (calculation :
      context.framework.WeakerGlobalReplacementCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakerGlobalConditions := by
  have conditionsClaim :=
    atomClaim context .weakerConditions .weakerGlobalConditions
      (by rfl) conditions
  have calculationClaim :=
    atomClaim context .weakerCalculation .weakerGlobalCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom weakerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWeakerConditions, .supplyWeakerCalculation,
        .deriveWeakerReplacement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateWeakerConditions
        .weakerConditions (by decide) conditionsClaim
    · exact certifyPremiseFreeStep context .supplyWeakerCalculation
        .weakerCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveWeakerReplacement
        [.weakerConditions, .weakerCalculation] .weakerResult
          (by decide)
      intro premises
      have conditionsFromPremises :=
        atomOfPremise context [.weakerConditions, .weakerCalculation]
          premises .weakerConditions .weakerGlobalConditions
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.weakerConditions, .weakerCalculation]
          premises .weakerCalculation .weakerGlobalCalculation
            (by simp) (by rfl)
      exact atomClaim context .weakerResult .weakerGlobalReplacement
        (by rfl)
          (context.framework
            |>.matter_flow_conditions_supply_the_proposed_global_replacement
              conditionsFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds weakerRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .weakerGlobalConditions weakerRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (trappedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pastTrappedSurface)
    (robustCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbationRobustness)
    (interpretation :
      context.framework.physicalSingularityInterpretation
        context.framework.perturbedSpacetime context.framework.pastDirection
          context.framework.selectedRegime)
    (scope : context.framework.PaperScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have interpretationClaim :=
    atomClaim context .physicalInterpretation
      .physicalSingularityInterpretation (by rfl) interpretation
  have scopeClaim :=
    atomClaim context .scope .paperScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePhysicalInterpretation, .statePaperScope,
        .retainQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePhysicalInterpretation
        .physicalInterpretation (by decide) interpretationClaim
    · exact certifyPremiseFreeStep context .statePaperScope
        .scope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedConclusion
        [.robustIncompleteness, .physicalInterpretation, .scope]
        .conclusion (by decide)
      intro premises
      have robustFromPremises :=
        atomOfPremise context
          [.robustIncompleteness, .physicalInterpretation, .scope]
          premises .robustIncompleteness .robustPastIncompleteness
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremise context
          [.robustIncompleteness, .physicalInterpretation, .scope]
          premises .physicalInterpretation
            .physicalSingularityInterpretation (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.robustIncompleteness, .physicalInterpretation, .scope]
          premises .scope .paperScope (by simp) (by rfl)
      exact atomClaim context .conclusion .qualifiedConclusion
        (by rfl)
          (context.framework
            |>.paper_scope_keeps_direction_and_open_universe_extension_explicit
              robustFromPremises.1 interpretationFromPremises
                scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.perturbationRobustness, .pastTrappedSurface]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact robustCertificate
    · exact trappedCertificate
  exact
    certifyRoute context .scope scopeRoute (by rfl)
      dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (motivation : context.framework.HistoricalMotivation)
    (modelSetup : context.framework.OpenUniverseModelSetup)
    (convergenceCalculation :
      context.framework.LargeSpherePastConvergenceCalculation)
    (homogeneousGlobal :
      context.framework.GlobalCausalSetupAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary)
    (homogeneousFocusing :
      context.framework.ImportedFocusingCalculationAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary)
    (homogeneousBoundary :
      context.framework.ImportedCompactBoundaryCalculationAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary)
    (homogeneousTopology :
      context.framework.ImportedTopologyObstructionAt
        context.framework.homogeneousSpacetime
          context.framework.homogeneousCauchySurface
            context.framework.homogeneousLargeSphere
              context.framework.homogeneousPastBoundary)
    (perturbationInputs : context.PerturbationLocalInputs)
    (perturbationCalculation :
      context.framework.PerturbationRobustnessCalculation)
    (perturbedGlobal :
      context.framework.GlobalCausalSetupAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary)
    (perturbedFocusing :
      context.framework.ImportedFocusingCalculationAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary)
    (perturbedBoundary :
      context.framework.ImportedCompactBoundaryCalculationAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary)
    (perturbedTopology :
      context.framework.ImportedTopologyObstructionAt
        context.framework.perturbedSpacetime
          context.framework.perturbedCauchySurface
            context.framework.perturbedLargeSphere
              context.framework.perturbedPastBoundary)
    (irregularityInterpretation :
      context.framework.LocalIrregularityInterpretation)
    (weakerConditions : context.framework.WeakerGlobalConditions)
    (weakerCalculation :
      context.framework.WeakerGlobalReplacementCalculation)
    (physicalInterpretation :
      context.framework.physicalSingularityInterpretation
        context.framework.perturbedSpacetime context.framework.pastDirection
          context.framework.selectedRegime)
    (paperScope : context.framework.PaperScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have historical :=
    historical_scope_route_is_semantically_realized context motivation
  have trapped :=
    past_trapped_surface_route_is_semantically_realized
      context modelSetup convergenceCalculation
  have homogeneous :=
    homogeneous_incompleteness_route_is_semantically_realized
      context trapped homogeneousGlobal homogeneousFocusing
        homogeneousBoundary homogeneousTopology
  have perturbation :=
    perturbation_robustness_route_is_semantically_realized
      context trapped perturbationInputs perturbationCalculation
        perturbedGlobal perturbedFocusing perturbedBoundary
          perturbedTopology irregularityInterpretation
  have weaker :=
    weaker_global_conditions_route_is_semantically_realized
      context weakerConditions weakerCalculation
  have scope :=
    scope_route_is_semantically_realized
      context trapped perturbation physicalInterpretation paperScope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.historicalScope, .pastTrappedSurface,
      .homogeneousIncompleteness, .perturbationRobustness,
      .weakerGlobalConditions, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact historical
  · exact trapped
  · exact homogeneous
  · exact perturbation
  · exact weaker
  · exact scope

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.HawkingOpenUniverses1965
