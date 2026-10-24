import PhysicsLogic.Papers.NiuThoulessWu1985
import PhysicsLogic.Papers.NiuThoulessWu1985.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Niu-Thouless-Wu 1985

Every provenance atom is interpreted by paper-local proposition-valued
semantics, and every route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.NiuThoulessWu1985

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : NTWTypes) where
  framework : PaperFramework T

namespace SemanticContext

variable {T : NTWTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .twistedBoundarySetup => context.framework.TwistedBoundarySetup
  | .KuboTwistCalculation => context.framework.KuboTwistCalculation
  | .KuboFormulaPackage => context.framework.SelectedKuboFormulaPackageAt
  | .KuboTwistResult => context.framework.KuboTwistResult
  | .thermodynamicAveragingSetup =>
      context.framework.ThermodynamicAveragingSetup
  | .boundaryInsensitivityCalculation =>
      context.framework.BoundaryInsensitivityCalculation
  | .averagingFormulaPackage =>
      context.framework.SelectedAveragingFormulaPackageAt
  | .thermodynamicAveragingResult =>
      context.framework.ThermodynamicAveragingResult
  | .integerQuantizationSetup =>
      context.framework.IntegerQuantizationSetup
  | .integerTopologicalCalculation =>
      context.framework.IntegerTopologicalCalculation
  | .integerFormulaPackage =>
      context.framework.SelectedIntegerFormulaPackageAt
  | .integerQuantizedBulkHallResult =>
      context.framework.IntegerQuantizedBulkHallResult
  | .deformationStabilitySetup =>
      context.framework.DeformationStabilitySetup
  | .deformationStabilityCalculation =>
      context.framework.DeformationStabilityCalculation
  | .deformationStabilityResult =>
      context.framework.DeformationStabilityResult
  | .fractionalDegenerateSetup =>
      context.framework.FractionalDegenerateSetup
  | .fractionalDegenerateCalculation =>
      context.framework.FractionalDegenerateCalculation
  | .fractionalFormulaPackage =>
      context.framework.SelectedFractionalFormulaPackageAt
  | .conditionalFractionalTopologicalResult =>
      context.framework.ConditionalFractionalTopologicalResult
  | .parentStateSetup => context.framework.ParentStateSetup
  | .parentStateCalculation => context.framework.ParentStateCalculation
  | .parentStateFormulaPackage =>
      context.framework.SelectedParentStateFormulaPackageAt
  | .parentStateNonrigorousStatus =>
      context.framework.authorsDoNotClaimRigorousProofOfParentStateScenario
          context.framework.selectedParentStates /\
        context.framework.evenDenominatorAndGeometryQuestionsRemainOpen
          context.framework.selectedFillingFraction
  | .parentStateScenarioAssessment =>
      context.framework.ParentStateScenarioAssessment
  | .bulkTransportScopeCalculation =>
      context.framework.BulkTransportScopeCalculation
  | .bulkTransportScopeResult => context.framework.BulkTransportScopeResult
  | .completeScopedResult => context.framework.CompleteScopedResult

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

theorem twisted_boundary_Kubo_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.TwistedBoundarySetup)
    (calculation : context.framework.KuboTwistCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twistedBoundaryKubo := by
  have setupClaim :=
    atomClaim context .twistedBoundarySetup .twistedBoundarySetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .KuboTwistCalculation .KuboTwistCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        twistedBoundaryKuboRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTwistedBoundarySetup, .calculateKuboTwistResponse,
        .retainKuboFormula, .deriveKuboTwistResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTwistedBoundarySetup
        .twistedBoundarySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateKuboTwistResponse
        .KuboTwistCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainKuboFormula
        [.twistedBoundarySetup, .KuboTwistCalculation]
        .KuboFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.twistedBoundarySetup, .KuboTwistCalculation] premises
          .twistedBoundarySetup .twistedBoundarySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.twistedBoundarySetup, .KuboTwistCalculation] premises
          .KuboTwistCalculation .KuboTwistCalculation
            (by simp) (by rfl)
      exact atomClaim context .KuboFormula .KuboFormulaPackage
        (by rfl)
        (context.framework
          |>.Kubo_calculation_retains_printed_formula_package
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveKuboTwistResult
        [.twistedBoundarySetup, .KuboTwistCalculation, .KuboFormula]
          .KuboTwistResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.twistedBoundarySetup, .KuboTwistCalculation, .KuboFormula]
          premises
          .twistedBoundarySetup .twistedBoundarySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.twistedBoundarySetup, .KuboTwistCalculation, .KuboFormula] premises
          .KuboTwistCalculation .KuboTwistCalculation
            (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.twistedBoundarySetup, .KuboTwistCalculation, .KuboFormula]
          premises .KuboFormula .KuboFormulaPackage (by simp) (by rfl)
      exact atomClaim context .KuboTwistResult .KuboTwistResult
        (by rfl)
        (context.framework
          |>.many_body_Kubo_formula_yields_twist_curvature_response
            setupFromPremises calculationFromPremises formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twistedBoundaryKuboRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .twistedBoundaryKubo twistedBoundaryKuboRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem thermodynamic_averaging_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicAveragingRoute))
    (setup : context.framework.ThermodynamicAveragingSetup)
    (calculation : context.framework.BoundaryInsensitivityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicAveraging := by
  have setupClaim :=
    atomClaim context .thermodynamicAveragingSetup
      .thermodynamicAveragingSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .boundaryInsensitivityCalculation
      .boundaryInsensitivityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        thermodynamicAveragingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThermodynamicAveragingSetup,
        .calculateBoundaryInsensitivity,
        .retainAveragingFormula, .deriveThermodynamicAveragingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateThermodynamicAveragingSetup .thermodynamicAveragingSetup
          (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .calculateBoundaryInsensitivity .boundaryInsensitivityCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainAveragingFormula
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation] .averagingFormula
          (by decide)
      intro premises
      have KuboFromPremises := atomOfPremise context
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation] premises
          .KuboTwistResult .KuboTwistResult (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation] premises
          .thermodynamicAveragingSetup .thermodynamicAveragingSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation] premises
          .boundaryInsensitivityCalculation .boundaryInsensitivityCalculation
            (by simp) (by rfl)
      exact atomClaim context .averagingFormula .averagingFormulaPackage
        (by rfl)
        (context.framework
          |>.boundary_insensitivity_calculation_retains_printed_formula_package
            KuboFromPremises setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveThermodynamicAveragingResult
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation, .averagingFormula]
          .thermodynamicAveragingResult (by decide)
      intro premises
      have KuboFromPremises := atomOfPremise context
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation, .averagingFormula] premises
          .KuboTwistResult .KuboTwistResult (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation, .averagingFormula] premises
          .thermodynamicAveragingSetup .thermodynamicAveragingSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation, .averagingFormula] premises
          .boundaryInsensitivityCalculation .boundaryInsensitivityCalculation
            (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.KuboTwistResult, .thermodynamicAveragingSetup,
          .boundaryInsensitivityCalculation, .averagingFormula] premises
          .averagingFormula .averagingFormulaPackage (by simp) (by rfl)
      exact atomClaim context .thermodynamicAveragingResult
        .thermodynamicAveragingResult (by rfl)
        (context.framework
          |>.short_range_correlations_and_thermodynamic_limit_justify_twist_average
            KuboFromPremises setupFromPremises calculationFromPremises
              formulaFromPremises)
  exact
    certifyRoute context .thermodynamicAveraging
      thermodynamicAveragingRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem integer_quantization_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds integerQuantizationRoute))
    (setup : context.framework.IntegerQuantizationSetup)
    (calculation : context.framework.IntegerTopologicalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integerQuantization := by
  have setupClaim :=
    atomClaim context .integerQuantizationSetup .integerQuantizationSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .integerTopologicalCalculation
      .integerTopologicalCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        integerQuantizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIntegerQuantizationSetup, .calculateIntegerTopology,
        .retainIntegerFormula, .deriveIntegerQuantizedBulkHallResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateIntegerQuantizationSetup
        .integerQuantizationSetup
          (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateIntegerTopology
        .integerTopologicalCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainIntegerFormula
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation] .integerFormula (by decide)
      intro premises
      have averagingFromPremises := atomOfPremise context
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation] premises
          .thermodynamicAveragingResult .thermodynamicAveragingResult
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation] premises
          .integerQuantizationSetup .integerQuantizationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation] premises
          .integerTopologicalCalculation .integerTopologicalCalculation
            (by simp) (by rfl)
      exact atomClaim context .integerFormula .integerFormulaPackage
        (by rfl)
        (context.framework
          |>.integer_calculation_retains_printed_formula_package
            averagingFromPremises setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveIntegerQuantizedBulkHallResult
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation, .integerFormula]
          .integerQuantizedBulkHallResult (by decide)
      intro premises
      have averagingFromPremises := atomOfPremise context
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation, .integerFormula] premises
          .thermodynamicAveragingResult .thermodynamicAveragingResult
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation, .integerFormula] premises
          .integerQuantizationSetup .integerQuantizationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation, .integerFormula] premises
          .integerTopologicalCalculation .integerTopologicalCalculation
            (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.thermodynamicAveragingResult, .integerQuantizationSetup,
          .integerTopologicalCalculation, .integerFormula] premises
          .integerFormula .integerFormulaPackage (by simp) (by rfl)
      exact atomClaim context .integerQuantizedBulkHallResult
        .integerQuantizedBulkHallResult (by rfl)
        (context.framework
          |>.nondegenerate_gapped_ground_state_yields_integer_bulk_Hall_response
            averagingFromPremises setupFromPremises calculationFromPremises
              formulaFromPremises)
  exact
    certifyRoute context .integerQuantization integerQuantizationRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem deformation_stability_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deformationStabilityRoute))
    (setup : context.framework.DeformationStabilitySetup)
    (calculation : context.framework.DeformationStabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deformationStability := by
  have setupClaim :=
    atomClaim context .deformationStabilitySetup .deformationStabilitySetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .deformationStabilityCalculation
      .deformationStabilityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        deformationStabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDeformationStabilitySetup, .calculateDeformationStability,
        .deriveDeformationStabilityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateDeformationStabilitySetup .deformationStabilitySetup
          (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateDeformationStability
        .deformationStabilityCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveDeformationStabilityResult
        [.integerQuantizedBulkHallResult, .deformationStabilitySetup,
          .deformationStabilityCalculation]
          .deformationStabilityResult (by decide)
      intro premises
      have integerFromPremises := atomOfPremise context
        [.integerQuantizedBulkHallResult, .deformationStabilitySetup,
          .deformationStabilityCalculation] premises
          .integerQuantizedBulkHallResult .integerQuantizedBulkHallResult
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.integerQuantizedBulkHallResult, .deformationStabilitySetup,
          .deformationStabilityCalculation] premises
          .deformationStabilitySetup .deformationStabilitySetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.integerQuantizedBulkHallResult, .deformationStabilitySetup,
          .deformationStabilityCalculation] premises
          .deformationStabilityCalculation .deformationStabilityCalculation
            (by simp) (by rfl)
      exact atomClaim context .deformationStabilityResult
        .deformationStabilityResult (by rfl)
        (context.framework
          |>.open_gap_preserves_the_integer_topological_response
            integerFromPremises setupFromPremises calculationFromPremises)
  exact
    certifyRoute context .deformationStability deformationStabilityRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem fractional_degenerate_ground_space_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FractionalDegenerateSetup)
    (calculation : context.framework.FractionalDegenerateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fractionalDegenerateGroundSpace := by
  have setupClaim :=
    atomClaim context .fractionalDegenerateSetup .fractionalDegenerateSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .fractionalDegenerateCalculation
      .fractionalDegenerateCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        fractionalDegenerateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFractionalDegenerateSetup, .calculateDegenerateChernAverage,
        .retainFractionalFormula,
        .deriveConditionalFractionalTopologicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateFractionalDegenerateSetup .fractionalDegenerateSetup
          (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .calculateDegenerateChernAverage .fractionalDegenerateCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainFractionalFormula
        [.fractionalDegenerateSetup, .fractionalDegenerateCalculation]
        .fractionalFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.fractionalDegenerateSetup, .fractionalDegenerateCalculation]
          premises .fractionalDegenerateSetup .fractionalDegenerateSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fractionalDegenerateSetup, .fractionalDegenerateCalculation]
          premises .fractionalDegenerateCalculation
            .fractionalDegenerateCalculation (by simp) (by rfl)
      exact atomClaim context .fractionalFormula .fractionalFormulaPackage
        (by rfl)
        (context.framework
          |>.fractional_calculation_retains_printed_formula_package
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveConditionalFractionalTopologicalResult
        [.fractionalDegenerateSetup, .fractionalDegenerateCalculation,
          .fractionalFormula]
          .conditionalFractionalTopologicalResult
            (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.fractionalDegenerateSetup, .fractionalDegenerateCalculation,
          .fractionalFormula]
          premises .fractionalDegenerateSetup .fractionalDegenerateSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.fractionalDegenerateSetup, .fractionalDegenerateCalculation,
          .fractionalFormula]
          premises .fractionalDegenerateCalculation
            .fractionalDegenerateCalculation (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.fractionalDegenerateSetup, .fractionalDegenerateCalculation,
          .fractionalFormula]
          premises .fractionalFormula .fractionalFormulaPackage
            (by simp) (by rfl)
      exact atomClaim context .conditionalFractionalTopologicalResult
        .conditionalFractionalTopologicalResult (by rfl)
        (context.framework
          |>.degenerate_ground_space_gives_a_conditional_fractional_invariant_route
            setupFromPremises calculationFromPremises formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fractionalDegenerateRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .fractionalDegenerateGroundSpace
      fractionalDegenerateRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem parent_state_scenario_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parentStateScenarioRoute))
    (setup : context.framework.ParentStateSetup)
    (calculation : context.framework.ParentStateCalculation)
    (notRigorous :
      context.framework.authorsDoNotClaimRigorousProofOfParentStateScenario
        context.framework.selectedParentStates)
    (openQuestions :
      context.framework.evenDenominatorAndGeometryQuestionsRemainOpen
        context.framework.selectedFillingFraction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parentStateScenario := by
  have status : context.interpretAtom .parentStateNonrigorousStatus :=
    ⟨notRigorous, openQuestions⟩
  have setupClaim :=
    atomClaim context .parentStateSetup .parentStateSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .parentStateCalculation .parentStateCalculation
      (by rfl) calculation
  have statusClaim :=
    atomClaim context .parentStateNonrigorousStatus
      .parentStateNonrigorousStatus (by rfl) status
  have stepsSound :
      argument.StepsSound context.interpretAtom
        parentStateScenarioRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateParentStateSetup, .calculateParentStateScenario,
        .retainParentStateFormula,
        .recordParentStateNonrigorousStatus,
        .deriveParentStateScenarioAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateParentStateSetup
        .parentStateSetup
          (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateParentStateScenario
        .parentStateCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainParentStateFormula
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation]
        .parentStateFormula (by decide)
      intro premises
      have fractionalFromPremises := atomOfPremise context
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation]
          premises .conditionalFractionalTopologicalResult
            .conditionalFractionalTopologicalResult (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation]
          premises .parentStateSetup .parentStateSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation]
          premises .parentStateCalculation .parentStateCalculation
            (by simp) (by rfl)
      exact atomClaim context .parentStateFormula .parentStateFormulaPackage
        (by rfl)
        (context.framework
          |>.parent_state_calculation_retains_printed_formula_package
            fractionalFromPremises setupFromPremises
              calculationFromPremises)
    · exact certifyPremiseFreeStep context
        .recordParentStateNonrigorousStatus .parentStateNonrigorousStatus
          (by decide) statusClaim
    · apply certifyPremiseAwareStep context
        .deriveParentStateScenarioAssessment
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation,
          .parentStateFormula,
          .parentStateNonrigorousStatus] .parentStateScenarioAssessment
          (by decide)
      intro premises
      have fractionalFromPremises := atomOfPremise context
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation, .parentStateFormula,
          .parentStateNonrigorousStatus]
          premises .conditionalFractionalTopologicalResult
            .conditionalFractionalTopologicalResult (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation, .parentStateFormula,
          .parentStateNonrigorousStatus]
          premises .parentStateSetup .parentStateSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation, .parentStateFormula,
          .parentStateNonrigorousStatus]
          premises .parentStateCalculation .parentStateCalculation
            (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation, .parentStateFormula,
          .parentStateNonrigorousStatus]
          premises .parentStateFormula .parentStateFormulaPackage
            (by simp) (by rfl)
      have statusFromPremises := atomOfPremise context
        [.conditionalFractionalTopologicalResult, .parentStateSetup,
          .parentStateCalculation, .parentStateFormula,
          .parentStateNonrigorousStatus]
          premises .parentStateNonrigorousStatus
            .parentStateNonrigorousStatus (by simp) (by rfl)
      rcases statusFromPremises with
        ⟨notRigorousFromPremises, openQuestionsFromPremises⟩
      exact atomClaim context .parentStateScenarioAssessment
        .parentStateScenarioAssessment (by rfl)
        (context.framework
          |>.parent_state_counting_remains_a_nonrigorous_fractional_scenario
            fractionalFromPremises setupFromPremises
              calculationFromPremises formulaFromPremises
                notRigorousFromPremises
                openQuestionsFromPremises)
  exact
    certifyRoute context .parentStateScenario parentStateScenarioRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem bulk_transport_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds bulkTransportScopeRoute))
    (calculation : context.framework.BulkTransportScopeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bulkTransportScope := by
  have calculationClaim :=
    atomClaim context .bulkTransportScopeCalculation
      .bulkTransportScopeCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        bulkTransportScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateBulkTransportScope, .deriveBulkTransportScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateBulkTransportScope
        .bulkTransportScopeCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveBulkTransportScopeResult
        [.integerQuantizedBulkHallResult, .bulkTransportScopeCalculation]
          .bulkTransportScopeResult (by decide)
      intro premises
      have integerFromPremises := atomOfPremise context
        [.integerQuantizedBulkHallResult, .bulkTransportScopeCalculation]
          premises .integerQuantizedBulkHallResult
            .integerQuantizedBulkHallResult (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.integerQuantizedBulkHallResult, .bulkTransportScopeCalculation]
          premises .bulkTransportScopeCalculation
            .bulkTransportScopeCalculation (by simp) (by rfl)
      exact atomClaim context .bulkTransportScopeResult
        .bulkTransportScopeResult (by rfl)
        (context.framework
          |>.transport_interpretation_retains_bulk_edge_and_approximation_scope
            integerFromPremises calculationFromPremises)
  exact
    certifyRoute context .bulkTransportScope bulkTransportScopeRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeScopedResultRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        completeScopedResultRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteScopedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteScopedResult
      [.KuboTwistResult, .thermodynamicAveragingResult,
        .integerQuantizedBulkHallResult, .deformationStabilityResult,
        .conditionalFractionalTopologicalResult,
        .parentStateScenarioAssessment, .bulkTransportScopeResult]
      .completeScopedResult (by decide)
    intro premises
    have KuboFromPremises := atomOfPremise context
      [.KuboTwistResult, .thermodynamicAveragingResult,
        .integerQuantizedBulkHallResult, .deformationStabilityResult,
        .conditionalFractionalTopologicalResult,
        .parentStateScenarioAssessment, .bulkTransportScopeResult]
        premises .KuboTwistResult .KuboTwistResult (by simp) (by rfl)
    have averagingFromPremises := atomOfPremise context
      [.KuboTwistResult, .thermodynamicAveragingResult,
        .integerQuantizedBulkHallResult, .deformationStabilityResult,
        .conditionalFractionalTopologicalResult,
        .parentStateScenarioAssessment, .bulkTransportScopeResult]
        premises .thermodynamicAveragingResult .thermodynamicAveragingResult
          (by simp) (by rfl)
    have integerFromPremises := atomOfPremise context
      [.KuboTwistResult, .thermodynamicAveragingResult,
        .integerQuantizedBulkHallResult, .deformationStabilityResult,
        .conditionalFractionalTopologicalResult,
        .parentStateScenarioAssessment, .bulkTransportScopeResult]
        premises .integerQuantizedBulkHallResult
          .integerQuantizedBulkHallResult (by simp) (by rfl)
    have stabilityFromPremises := atomOfPremise context
      [.KuboTwistResult, .thermodynamicAveragingResult,
        .integerQuantizedBulkHallResult, .deformationStabilityResult,
        .conditionalFractionalTopologicalResult,
        .parentStateScenarioAssessment, .bulkTransportScopeResult]
        premises .deformationStabilityResult .deformationStabilityResult
          (by simp) (by rfl)
    have fractionalFromPremises := atomOfPremise context
      [.KuboTwistResult, .thermodynamicAveragingResult,
        .integerQuantizedBulkHallResult, .deformationStabilityResult,
        .conditionalFractionalTopologicalResult,
        .parentStateScenarioAssessment, .bulkTransportScopeResult]
        premises .conditionalFractionalTopologicalResult
          .conditionalFractionalTopologicalResult (by simp) (by rfl)
    have parentFromPremises := atomOfPremise context
      [.KuboTwistResult, .thermodynamicAveragingResult,
        .integerQuantizedBulkHallResult, .deformationStabilityResult,
        .conditionalFractionalTopologicalResult,
        .parentStateScenarioAssessment, .bulkTransportScopeResult]
        premises .parentStateScenarioAssessment .parentStateScenarioAssessment
          (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.KuboTwistResult, .thermodynamicAveragingResult,
        .integerQuantizedBulkHallResult, .deformationStabilityResult,
        .conditionalFractionalTopologicalResult,
        .parentStateScenarioAssessment, .bulkTransportScopeResult]
        premises .bulkTransportScopeResult .bulkTransportScopeResult
          (by simp) (by rfl)
    exact atomClaim context .completeScopedResult .completeScopedResult
      (by rfl)
      (context.framework.independent_routes_establish_complete_scoped_result
        KuboFromPremises averagingFromPremises integerFromPremises
          stabilityFromPremises fractionalFromPremises parentFromPremises
            scopeFromPremises)
  exact
    certifyRoute context .completeScopedResult completeScopedResultRoute
      (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (twistedSetup : context.framework.TwistedBoundarySetup)
    (KuboCalculation : context.framework.KuboTwistCalculation)
    (thermodynamicSetup : context.framework.ThermodynamicAveragingSetup)
    (boundaryCalculation :
      context.framework.BoundaryInsensitivityCalculation)
    (integerSetup : context.framework.IntegerQuantizationSetup)
    (integerCalculation : context.framework.IntegerTopologicalCalculation)
    (deformationSetup : context.framework.DeformationStabilitySetup)
    (deformationCalculation :
      context.framework.DeformationStabilityCalculation)
    (fractionalSetup : context.framework.FractionalDegenerateSetup)
    (fractionalCalculation :
      context.framework.FractionalDegenerateCalculation)
    (parentSetup : context.framework.ParentStateSetup)
    (parentCalculation : context.framework.ParentStateCalculation)
    (notRigorous :
      context.framework.authorsDoNotClaimRigorousProofOfParentStateScenario
        context.framework.selectedParentStates)
    (openQuestions :
      context.framework.evenDenominatorAndGeometryQuestionsRemainOpen
        context.framework.selectedFillingFraction)
    (bulkCalculation : context.framework.BulkTransportScopeCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have KuboCertificate :=
    twisted_boundary_Kubo_route_is_semantically_realized
      context twistedSetup KuboCalculation
  have averagingDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicAveragingRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.twistedBoundaryKubo]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact KuboCertificate
  have averagingCertificate :=
    thermodynamic_averaging_route_is_semantically_realized
      context averagingDependencies thermodynamicSetup boundaryCalculation
  have integerDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds integerQuantizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.thermodynamicAveraging, .twistedBoundaryKubo]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact averagingCertificate
    · exact KuboCertificate
  have integerCertificate :=
    integer_quantization_route_is_semantically_realized
      context integerDependencies integerSetup integerCalculation
  have stabilityDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deformationStabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.integerQuantization, .thermodynamicAveraging,
          .twistedBoundaryKubo]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact integerCertificate
    · exact averagingCertificate
    · exact KuboCertificate
  have stabilityCertificate :=
    deformation_stability_route_is_semantically_realized
      context stabilityDependencies deformationSetup deformationCalculation
  have fractionalCertificate :=
    fractional_degenerate_ground_space_route_is_semantically_realized
      context fractionalSetup fractionalCalculation
  have parentDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parentStateScenarioRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.fractionalDegenerateGroundSpace]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact fractionalCertificate
  have parentCertificate :=
    parent_state_scenario_route_is_semantically_realized
      context parentDependencies parentSetup parentCalculation
        notRigorous openQuestions
  have scopeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds bulkTransportScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.integerQuantization, .thermodynamicAveraging,
          .twistedBoundaryKubo]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact integerCertificate
    · exact averagingCertificate
    · exact KuboCertificate
  have scopeCertificate :=
    bulk_transport_scope_route_is_semantically_realized
      context scopeDependencies bulkCalculation
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeScopedResultRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.deformationStability, .parentStateScenario, .bulkTransportScope,
          .integerQuantization, .fractionalDegenerateGroundSpace,
          .thermodynamicAveraging, .twistedBoundaryKubo]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stabilityCertificate
    · exact parentCertificate
    · exact scopeCertificate
    · exact integerCertificate
    · exact fractionalCertificate
    · exact averagingCertificate
    · exact KuboCertificate
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.twistedBoundaryKubo, .thermodynamicAveraging,
      .integerQuantization, .deformationStability,
      .fractionalDegenerateGroundSpace, .parentStateScenario,
      .bulkTransportScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact KuboCertificate
  · exact averagingCertificate
  · exact integerCertificate
  · exact stabilityCertificate
  · exact fractionalCertificate
  · exact parentCertificate
  · exact scopeCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.NiuThoulessWu1985
