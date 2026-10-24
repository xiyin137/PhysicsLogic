import PhysicsLogic.Papers.ReggeWheeler1957
import PhysicsLogic.Papers.ReggeWheeler1957.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Regge and Wheeler 1957

Every source-map atom is interpreted by a paper-local proposition and every
declared route is certified through its substantive paper theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.ReggeWheeler1957

open PhysicsLogic.Logic

structure SemanticContext (T : ReggeWheelerTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : ReggeWheelerTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .linearSetup => context.framework.LinearProblemSetup
  | .linearCalculation => context.framework.LinearProblemCalculation
  | .establishedLinearProblem => context.framework.EstablishedLinearProblem
  | .paritySetup => context.framework.ParityDecompositionSetup
  | .parityCalculation => context.framework.ParityDecompositionCalculation
  | .establishedParityDecomposition =>
      context.framework.EstablishedParityDecomposition
  | .oddMasterSetup => context.framework.OddMasterSetup
  | .oddMasterCalculation => context.framework.OddMasterCalculation
  | .printedOddMasterEquationsTwentyThreeThroughTwentySixB =>
      context.framework.PrintedOddMasterEquationsTwentyThreeThroughTwentySixB
  | .establishedOddMaster => context.framework.EstablishedOddMasterReduction
  | .oddStabilitySetup => context.framework.OddStabilitySetup
  | .oddStabilityCalculation => context.framework.OddStabilityCalculation
  | .establishedOddStability => context.framework.EstablishedOddModeStability
  | .evenStabilitySetup => context.framework.EvenStabilitySetup
  | .evenStabilityCalculation => context.framework.EvenStabilityCalculation
  | .establishedEvenStability => context.framework.EstablishedEvenModeStability
  | .staticSetup => context.framework.StaticSectorSetup
  | .staticCalculation => context.framework.StaticSectorCalculation
  | .establishedStaticInterpretation =>
      context.framework.EstablishedStaticSectorInterpretation
  | .scopeSetup => context.framework.ScopeAndConclusionSetup
  | .scopeCalculation => context.framework.ScopeAndConclusionCalculation
  | .establishedScope => context.framework.EstablishedScopedStabilityConclusion
  | .completeResult => context.framework.CompleteResult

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
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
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

theorem linear_problem_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LinearProblemSetup)
    (calculation : context.framework.LinearProblemCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .linearProblem := by
  have setupClaim := atomClaim context .linearSetup .linearSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .linearCalculation
    .linearCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom linearRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLinearSetup, .deriveLinearProblem, .establishLinearProblem]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLinearSetup
        .linearSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .deriveLinearProblem
        .linearCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishLinearProblem
        [.linearSetup, .linearCalculation] .linearResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.linearSetup, .linearCalculation] premises .linearSetup
          .linearSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.linearSetup, .linearCalculation] premises .linearCalculation
          .linearCalculation (by simp) (by rfl)
      exact atomClaim context .linearResult .establishedLinearProblem
        (by rfl)
        (context.framework
          |>.first_order_vacuum_equations_define_the_mode_problem
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds linearRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .linearProblem linearRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem parity_decomposition_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearProblem)
    (setup : context.framework.ParityDecompositionSetup)
    (calculation : context.framework.ParityDecompositionCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .parityDecomposition := by
  have setupClaim := atomClaim context .paritySetup .paritySetup
    (by rfl) setup
  have calculationClaim := atomClaim context .parityCalculation
    .parityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom parityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateParitySetup, .calculateParityDecomposition,
        .establishParityDecomposition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateParitySetup
        .paritySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateParityDecomposition
        .parityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishParityDecomposition
        [.linearResult, .paritySetup, .parityCalculation]
          .parityResult (by decide)
      intro premises
      have linearFromPremises := atomOfPremise context
        [.linearResult, .paritySetup, .parityCalculation] premises
          .linearResult .establishedLinearProblem (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.linearResult, .paritySetup, .parityCalculation] premises
          .paritySetup .paritySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.linearResult, .paritySetup, .parityCalculation] premises
          .parityCalculation .parityCalculation (by simp) (by rfl)
      exact atomClaim context .parityResult
        .establishedParityDecomposition (by rfl)
        (context.framework
          |>.tensor_harmonics_and_gauge_split_odd_and_even_modes
            linearFromPremises setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact linearCertificate
  exact certifyRoute context .parityDecomposition parityRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem odd_master_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearProblem)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityDecomposition)
    (setup : context.framework.OddMasterSetup)
    (calculation : context.framework.OddMasterCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .oddMasterReduction := by
  have setupClaim := atomClaim context .oddMasterSetup .oddMasterSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .oddMasterCalculation
    .oddMasterCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom oddMasterRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOddMasterSetup, .calculateOddMasterEquation,
        .retainPrintedOddMasterEquations, .establishOddMasterReduction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateOddMasterSetup
        .oddMasterSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateOddMasterEquation
        .oddMasterCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedOddMasterEquations
        [.parityResult, .oddMasterSetup, .oddMasterCalculation]
          .oddMasterFormula (by decide)
      intro premises
      have parityFromPremises := atomOfPremise context
        [.parityResult, .oddMasterSetup, .oddMasterCalculation]
          premises .parityResult .establishedParityDecomposition
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.parityResult, .oddMasterSetup, .oddMasterCalculation]
          premises .oddMasterSetup .oddMasterSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.parityResult, .oddMasterSetup, .oddMasterCalculation]
          premises .oddMasterCalculation .oddMasterCalculation
            (by simp) (by rfl)
      exact atomClaim context .oddMasterFormula
        .printedOddMasterEquationsTwentyThreeThroughTwentySixB
          (by rfl)
          (context.framework
            |>.odd_master_calculation_retains_printed_equations_twenty_three_through_twenty_six_b
              parityFromPremises setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .establishOddMasterReduction
        [.parityResult, .oddMasterSetup, .oddMasterCalculation,
          .oddMasterFormula]
          .oddMasterResult (by decide)
      intro premises
      have parityFromPremises := atomOfPremise context
        [.parityResult, .oddMasterSetup, .oddMasterCalculation,
          .oddMasterFormula]
          premises .parityResult .establishedParityDecomposition
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.parityResult, .oddMasterSetup, .oddMasterCalculation,
          .oddMasterFormula]
          premises .oddMasterSetup .oddMasterSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.parityResult, .oddMasterSetup, .oddMasterCalculation,
          .oddMasterFormula]
          premises .oddMasterCalculation .oddMasterCalculation
            (by simp) (by rfl)
      have printedEquationsFromPremises := atomOfPremise context
        [.parityResult, .oddMasterSetup, .oddMasterCalculation,
          .oddMasterFormula]
          premises .oddMasterFormula
            .printedOddMasterEquationsTwentyThreeThroughTwentySixB
              (by simp) (by rfl)
      exact atomClaim context .oddMasterResult .establishedOddMaster
        (by rfl)
        (context.framework
          |>.odd_radial_equations_reduce_to_a_single_effective_potential_equation
            parityFromPremises setupFromPremises calculationFromPremises
              printedEquationsFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oddMasterRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.parityDecomposition, .linearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact parityCertificate
    · exact linearCertificate
  exact certifyRoute context .oddMasterReduction oddMasterRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem odd_mode_stability_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearProblem)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityDecomposition)
    (masterCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oddMasterReduction)
    (setup : context.framework.OddStabilitySetup)
    (calculation : context.framework.OddStabilityCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .oddModeStability := by
  have setupClaim := atomClaim context .oddStabilitySetup .oddStabilitySetup
    (by rfl) setup
  have calculationClaim := atomClaim context .oddStabilityCalculation
    .oddStabilityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom oddStabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOddStabilitySetup, .calculateOddBoundaryExclusion,
        .establishOddStability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateOddStabilitySetup
        .oddStabilitySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateOddBoundaryExclusion
        .oddStabilityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishOddStability
        [.oddMasterResult, .oddStabilitySetup, .oddStabilityCalculation]
          .oddStabilityResult (by decide)
      intro premises
      have masterFromPremises := atomOfPremise context
        [.oddMasterResult, .oddStabilitySetup, .oddStabilityCalculation]
          premises .oddMasterResult .establishedOddMaster
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.oddMasterResult, .oddStabilitySetup, .oddStabilityCalculation]
          premises .oddStabilitySetup .oddStabilitySetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.oddMasterResult, .oddStabilitySetup, .oddStabilityCalculation]
          premises .oddStabilityCalculation .oddStabilityCalculation
            (by simp) (by rfl)
      exact atomClaim context .oddStabilityResult
        .establishedOddStability (by rfl)
        (context.framework
          |>.incompatible_inner_and_outer_behavior_excludes_growing_odd_modes
            masterFromPremises setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oddStabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.oddMasterReduction, .parityDecomposition, .linearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact masterCertificate
    · exact parityCertificate
    · exact linearCertificate
  exact certifyRoute context .oddModeStability oddStabilityRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem even_mode_stability_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearProblem)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityDecomposition)
    (masterCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oddMasterReduction)
    (oddCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oddModeStability)
    (setup : context.framework.EvenStabilitySetup)
    (calculation : context.framework.EvenStabilityCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .evenModeStability := by
  have setupClaim := atomClaim context .evenStabilitySetup
    .evenStabilitySetup (by rfl) setup
  have calculationClaim := atomClaim context .evenStabilityCalculation
    .evenStabilityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom evenStabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEvenStabilitySetup, .calculateEvenBoundaryExclusion,
        .establishEvenStability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEvenStabilitySetup
        .evenStabilitySetup
          (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateEvenBoundaryExclusion
        .evenStabilityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishEvenStability
        [.parityResult, .oddStabilityResult, .evenStabilitySetup,
          .evenStabilityCalculation]
          .evenStabilityResult (by decide)
      intro premises
      have parityFromPremises := atomOfPremise context
        [.parityResult, .oddStabilityResult, .evenStabilitySetup,
          .evenStabilityCalculation]
          premises .parityResult .establishedParityDecomposition
            (by simp) (by rfl)
      have oddFromPremises := atomOfPremise context
        [.parityResult, .oddStabilityResult, .evenStabilitySetup,
          .evenStabilityCalculation]
          premises .oddStabilityResult .establishedOddStability
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.parityResult, .oddStabilityResult, .evenStabilitySetup,
          .evenStabilityCalculation]
          premises .evenStabilitySetup .evenStabilitySetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.parityResult, .oddStabilityResult, .evenStabilitySetup,
          .evenStabilityCalculation]
          premises .evenStabilityCalculation .evenStabilityCalculation
            (by simp) (by rfl)
      exact atomClaim context .evenStabilityResult
        .establishedEvenStability (by rfl)
        (context.framework
          |>.constrained_even_equations_extend_the_boundary_stability_argument
            parityFromPremises oddFromPremises setupFromPremises
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds evenStabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.parityDecomposition, .oddModeStability, .linearProblem,
        .oddMasterReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact parityCertificate
    · exact oddCertificate
    · exact linearCertificate
    · exact masterCertificate
  exact certifyRoute context .evenModeStability evenStabilityRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem static_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearProblem)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityDecomposition)
    (setup : context.framework.StaticSectorSetup)
    (calculation : context.framework.StaticSectorCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .staticInterpretation := by
  have setupClaim := atomClaim context .staticSetup .staticSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .staticCalculation
    .staticCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom staticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStaticSetup, .interpretStaticSector,
        .establishStaticInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStaticSetup
        .staticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .interpretStaticSector
        .staticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishStaticInterpretation
        [.parityResult, .staticSetup, .staticCalculation] .staticResult
          (by decide)
      intro premises
      have parityFromPremises := atomOfPremise context
        [.parityResult, .staticSetup, .staticCalculation] premises
          .parityResult .establishedParityDecomposition
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.parityResult, .staticSetup, .staticCalculation] premises
          .staticSetup .staticSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.parityResult, .staticSetup, .staticCalculation] premises
          .staticCalculation .staticCalculation (by simp) (by rfl)
      exact atomClaim context .staticResult
        .establishedStaticInterpretation (by rfl)
        (context.framework
          |>.static_deformations_are_separate_from_the_dynamical_stability_test
            parityFromPremises setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds staticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.parityDecomposition, .linearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact parityCertificate
    · exact linearCertificate
  exact certifyRoute context .staticInterpretation staticRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scoped_conclusion_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearProblem)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityDecomposition)
    (masterCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oddMasterReduction)
    (oddCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oddModeStability)
    (evenCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .evenModeStability)
    (staticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .staticInterpretation)
    (setup : context.framework.ScopeAndConclusionSetup)
    (calculation : context.framework.ScopeAndConclusionCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .scopedConclusion := by
  have setupClaim := atomClaim context .scopeSetup .scopeSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .scopeCalculation
    .scopeCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .assessFirstOrderScope, .establishScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeSetup .scopeSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .assessFirstOrderScope
        .scopeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishScope
        [.oddStabilityResult, .evenStabilityResult, .staticResult,
          .scopeSetup, .scopeCalculation] .scopeResult
          (by decide)
      intro premises
      have oddFromPremises := atomOfPremise context
        [.oddStabilityResult, .evenStabilityResult, .staticResult,
          .scopeSetup, .scopeCalculation]
          premises .oddStabilityResult .establishedOddStability
            (by simp) (by rfl)
      have evenFromPremises := atomOfPremise context
        [.oddStabilityResult, .evenStabilityResult, .staticResult,
          .scopeSetup, .scopeCalculation]
          premises .evenStabilityResult .establishedEvenStability
            (by simp) (by rfl)
      have staticFromPremises := atomOfPremise context
        [.oddStabilityResult, .evenStabilityResult, .staticResult,
          .scopeSetup, .scopeCalculation]
          premises .staticResult .establishedStaticInterpretation
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.oddStabilityResult, .evenStabilityResult, .staticResult,
          .scopeSetup, .scopeCalculation]
          premises .scopeSetup .scopeSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.oddStabilityResult, .evenStabilityResult, .staticResult,
          .scopeSetup, .scopeCalculation]
          premises .scopeCalculation .scopeCalculation
            (by simp) (by rfl)
      exact atomClaim context .scopeResult .establishedScope (by rfl)
        (context.framework
          |>.odd_and_even_mode_exclusion_supports_only_first_order_stability
            oddFromPremises evenFromPremises staticFromPremises
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.oddModeStability, .evenModeStability, .staticInterpretation,
        .oddMasterReduction, .parityDecomposition, .linearProblem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact oddCertificate
    · exact evenCertificate
    · exact staticCertificate
    · exact masterCertificate
    · exact parityCertificate
    · exact linearCertificate
  exact certifyRoute context .scopedConclusion scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearProblem)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityDecomposition)
    (masterCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oddMasterReduction)
    (oddCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oddModeStability)
    (evenCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .evenModeStability)
    (staticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .staticInterpretation)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopedConclusion) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.linearResult, .parityResult, .oddMasterResult, .oddStabilityResult,
        .evenStabilityResult, .staticResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have linearFromPremises := atomOfPremise context
      [.linearResult, .parityResult, .oddMasterResult, .oddStabilityResult,
        .evenStabilityResult, .staticResult, .scopeResult]
      premises .linearResult .establishedLinearProblem (by simp) (by rfl)
    have parityFromPremises := atomOfPremise context
      [.linearResult, .parityResult, .oddMasterResult, .oddStabilityResult,
        .evenStabilityResult, .staticResult, .scopeResult]
      premises .parityResult .establishedParityDecomposition
        (by simp) (by rfl)
    have masterFromPremises := atomOfPremise context
      [.linearResult, .parityResult, .oddMasterResult, .oddStabilityResult,
        .evenStabilityResult, .staticResult, .scopeResult]
      premises .oddMasterResult .establishedOddMaster (by simp) (by rfl)
    have oddFromPremises := atomOfPremise context
      [.linearResult, .parityResult, .oddMasterResult, .oddStabilityResult,
        .evenStabilityResult, .staticResult, .scopeResult]
      premises .oddStabilityResult .establishedOddStability
        (by simp) (by rfl)
    have evenFromPremises := atomOfPremise context
      [.linearResult, .parityResult, .oddMasterResult, .oddStabilityResult,
        .evenStabilityResult, .staticResult, .scopeResult]
      premises .evenStabilityResult .establishedEvenStability
        (by simp) (by rfl)
    have staticFromPremises := atomOfPremise context
      [.linearResult, .parityResult, .oddMasterResult, .oddStabilityResult,
        .evenStabilityResult, .staticResult, .scopeResult]
      premises .staticResult .establishedStaticInterpretation
        (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.linearResult, .parityResult, .oddMasterResult, .oddStabilityResult,
        .evenStabilityResult, .staticResult, .scopeResult]
      premises .scopeResult .establishedScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult (by rfl)
      (context.framework.complete_regge_wheeler_1957_logic
        linearFromPremises parityFromPremises masterFromPremises
          oddFromPremises evenFromPremises staticFromPremises
            scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearProblem, .parityDecomposition, .oddMasterReduction,
        .oddModeStability, .evenModeStability, .staticInterpretation,
        .scopedConclusion]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact linearCertificate
    · exact parityCertificate
    · exact masterCertificate
    · exact oddCertificate
    · exact evenCertificate
    · exact staticCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (linearSetup : context.framework.LinearProblemSetup)
    (linearCalculation : context.framework.LinearProblemCalculation)
    (paritySetup : context.framework.ParityDecompositionSetup)
    (parityCalculation : context.framework.ParityDecompositionCalculation)
    (oddMasterSetup : context.framework.OddMasterSetup)
    (oddMasterCalculation : context.framework.OddMasterCalculation)
    (oddStabilitySetup : context.framework.OddStabilitySetup)
    (oddStabilityCalculation : context.framework.OddStabilityCalculation)
    (evenStabilitySetup : context.framework.EvenStabilitySetup)
    (evenStabilityCalculation : context.framework.EvenStabilityCalculation)
    (staticSetup : context.framework.StaticSectorSetup)
    (staticCalculation : context.framework.StaticSectorCalculation)
    (scopeSetup : context.framework.ScopeAndConclusionSetup)
    (scopeCalculation : context.framework.ScopeAndConclusionCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have linearCertificate :=
    linear_problem_route_is_semantically_realized
      context linearSetup linearCalculation
  have parityCertificate :=
    parity_decomposition_route_is_semantically_realized
      context linearCertificate paritySetup parityCalculation
  have masterCertificate :=
    odd_master_reduction_route_is_semantically_realized
      context linearCertificate parityCertificate oddMasterSetup
        oddMasterCalculation
  have oddCertificate :=
    odd_mode_stability_route_is_semantically_realized
      context linearCertificate parityCertificate masterCertificate
        oddStabilitySetup oddStabilityCalculation
  have evenCertificate :=
    even_mode_stability_route_is_semantically_realized
      context linearCertificate parityCertificate masterCertificate
        oddCertificate evenStabilitySetup evenStabilityCalculation
  have staticCertificate :=
    static_interpretation_route_is_semantically_realized
      context linearCertificate parityCertificate staticSetup
        staticCalculation
  have scopeCertificate :=
    scoped_conclusion_route_is_semantically_realized
      context linearCertificate parityCertificate masterCertificate
        oddCertificate evenCertificate staticCertificate scopeSetup
          scopeCalculation
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context linearCertificate parityCertificate masterCertificate
        oddCertificate evenCertificate staticCertificate scopeCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.linearProblem, .parityDecomposition, .oddMasterReduction,
      .oddModeStability, .evenModeStability, .staticInterpretation,
      .scopedConclusion, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact linearCertificate
  · exact parityCertificate
  · exact masterCertificate
  · exact oddCertificate
  · exact evenCertificate
  · exact staticCertificate
  · exact scopeCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (linearSetup : context.framework.LinearProblemSetup)
    (linearCalculation : context.framework.LinearProblemCalculation)
    (paritySetup : context.framework.ParityDecompositionSetup)
    (parityCalculation : context.framework.ParityDecompositionCalculation)
    (oddMasterSetup : context.framework.OddMasterSetup)
    (oddMasterCalculation : context.framework.OddMasterCalculation)
    (oddStabilitySetup : context.framework.OddStabilitySetup)
    (oddStabilityCalculation : context.framework.OddStabilityCalculation)
    (evenStabilitySetup : context.framework.EvenStabilitySetup)
    (evenStabilityCalculation : context.framework.EvenStabilityCalculation)
    (staticSetup : context.framework.StaticSectorSetup)
    (staticCalculation : context.framework.StaticSectorCalculation)
    (scopeSetup : context.framework.ScopeAndConclusionSetup)
    (scopeCalculation : context.framework.ScopeAndConclusionCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context linearSetup
    linearCalculation paritySetup parityCalculation oddMasterSetup
      oddMasterCalculation oddStabilitySetup oddStabilityCalculation
        evenStabilitySetup evenStabilityCalculation staticSetup
          staticCalculation scopeSetup scopeCalculation

end SemanticContext

end PhysicsLogic.Papers.ReggeWheeler1957
