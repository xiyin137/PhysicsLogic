import PhysicsLogic.Papers.Higgs1964
import PhysicsLogic.Papers.Higgs1964.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Higgs 1964

Every source-map atom is interpreted by a paper-local proposition and every
declared route is certified through its substantive paper theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Higgs1964

open PhysicsLogic.Logic

structure SemanticContext (T : HiggsTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : HiggsTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .brokenU1Setup => context.framework.BrokenU1Setup
  | .brokenU1VacuumSelection => context.framework.BrokenU1VacuumSelection
  | .establishedBrokenU1 => context.framework.EstablishedBrokenU1Vacuum
  | .linearizedMassSetup => context.framework.LinearizedMassSetup
  | .linearizedMassCalculation => context.framework.LinearizedMassCalculation
  | .equationsThreeAndFourGaugeMassFormula =>
      context.framework.EquationsThreeAndFourGaugeMassFormulaAt
  | .establishedLinearizedMass =>
      context.framework.EstablishedLinearizedMassGeneration
  | .zeroCouplingSetup => context.framework.ZeroCouplingSetup
  | .zeroCouplingBridge => context.framework.ZeroCouplingModeBridge
  | .establishedZeroCoupling =>
      context.framework.EstablishedZeroCouplingModeConversion
  | .semisimpleSetup => context.framework.SemisimpleExtensionSetup
  | .semisimpleCalculation => context.framework.SemisimpleMassCalculation
  | .establishedSemisimpleSelection =>
      context.framework.EstablishedSemisimpleMassSelection
  | .outlookSetup => context.framework.PhenomenologicalOutlookSetup
  | .outlookExpectation => context.framework.PhenomenologicalOutlookExpectation
  | .outlookDeferral => context.framework.PhenomenologicalOutlookDeferral
  | .establishedOutlook => context.framework.EstablishedPhenomenologicalOutlook
  | .scopeSetup => context.framework.QuantizationScopeSetup
  | .classicalScopeAssessment => context.framework.ClassicalScopeAssessment
  | .quantumMassConjecture => context.framework.QuantumMassConjecture
  | .establishedScope => context.framework.EstablishedQuantizationScope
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

theorem broken_u1_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.BrokenU1Setup)
    (selection : context.framework.BrokenU1VacuumSelection) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .brokenU1Vacuum := by
  have setupClaim := atomClaim context .vacuumSetup .brokenU1Setup
    (by rfl) setup
  have selectionClaim := atomClaim context .vacuumSelection
    .brokenU1VacuumSelection (by rfl) selection
  have stepsSound :
      argument.StepsSound context.interpretAtom brokenU1Route.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBrokenU1Setup, .selectBrokenU1Vacuum,
        .establishBrokenU1Vacuum]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBrokenU1Setup .vacuumSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .selectBrokenU1Vacuum
        .vacuumSelection (by decide) selectionClaim
    · apply certifyPremiseAwareStep context .establishBrokenU1Vacuum
        [.vacuumSetup, .vacuumSelection] .vacuumResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumSelection] premises .vacuumSetup
          .brokenU1Setup (by simp) (by rfl)
      have selectionFromPremises := atomOfPremise context
        [.vacuumSetup, .vacuumSelection] premises .vacuumSelection
          .brokenU1VacuumSelection (by simp) (by rfl)
      exact atomClaim context .vacuumResult .establishedBrokenU1
        (by rfl)
        (context.framework.stationary_nonzero_vacuum_breaks_the_u1_symmetry
          setupFromPremises selectionFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds brokenU1Route) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .brokenU1Vacuum brokenU1Route
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem linearized_mass_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenU1Vacuum)
    (setup : context.framework.LinearizedMassSetup)
    (calculation : context.framework.LinearizedMassCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearizedMassGeneration := by
  have setupClaim := atomClaim context .linearizedSetup .linearizedMassSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .linearizedCalculation
    .linearizedMassCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom linearizedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLinearizedSetup, .calculateLinearizedMass,
        .deriveLinearizedMassFormula, .establishLinearizedMass]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLinearizedSetup
        .linearizedSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateLinearizedMass
        .linearizedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveLinearizedMassFormula
        [.vacuumResult, .linearizedSetup, .linearizedCalculation]
          .linearizedFormula (by decide)
      intro premises
      have vacuumFromPremises := atomOfPremise context
        [.vacuumResult, .linearizedSetup, .linearizedCalculation]
          premises .vacuumResult .establishedBrokenU1
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.vacuumResult, .linearizedSetup, .linearizedCalculation]
          premises .linearizedSetup .linearizedMassSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.vacuumResult, .linearizedSetup, .linearizedCalculation]
          premises .linearizedCalculation .linearizedMassCalculation
            (by simp) (by rfl)
      exact atomClaim context .linearizedFormula
        .equationsThreeAndFourGaugeMassFormula (by rfl)
          (context.framework
            |>.linearized_calculation_retains_equations_three_and_four_gauge_mass_formula
              vacuumFromPremises setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .establishLinearizedMass
        [.vacuumResult, .linearizedSetup, .linearizedCalculation,
          .linearizedFormula]
          .linearizedResult (by decide)
      intro premises
      have vacuumFromPremises := atomOfPremise context
        [.vacuumResult, .linearizedSetup, .linearizedCalculation,
          .linearizedFormula]
          premises .vacuumResult .establishedBrokenU1
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.vacuumResult, .linearizedSetup, .linearizedCalculation,
          .linearizedFormula]
          premises .linearizedSetup .linearizedMassSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.vacuumResult, .linearizedSetup, .linearizedCalculation,
          .linearizedFormula]
          premises .linearizedCalculation .linearizedMassCalculation
            (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.vacuumResult, .linearizedSetup, .linearizedCalculation,
          .linearizedFormula]
          premises .linearizedFormula
            .equationsThreeAndFourGaugeMassFormula
              (by simp) (by rfl)
      exact atomClaim context .linearizedResult .establishedLinearizedMass
        (by rfl)
        (context.framework
          |>.linearized_equations_give_a_transverse_massive_vector
            vacuumFromPremises setupFromPremises calculationFromPremises
              formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds linearizedRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.brokenU1Vacuum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact vacuumCertificate
  exact certifyRoute context .linearizedMassGeneration
    linearizedRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem zero_coupling_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenU1Vacuum)
    (linearizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearizedMassGeneration)
    (setup : context.framework.ZeroCouplingSetup)
    (bridge : context.framework.ZeroCouplingModeBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroCouplingModeConversion := by
  have setupClaim := atomClaim context .zeroCouplingSetup .zeroCouplingSetup
    (by rfl) setup
  have bridgeClaim := atomClaim context .zeroCouplingBridge
    .zeroCouplingBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom zeroCouplingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateZeroCouplingSetup, .identifyZeroCouplingModes,
        .establishZeroCouplingConversion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateZeroCouplingSetup
        .zeroCouplingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .identifyZeroCouplingModes
          .zeroCouplingBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context
        .establishZeroCouplingConversion
          [.linearizedResult, .zeroCouplingSetup, .zeroCouplingBridge]
            .zeroCouplingResult (by decide)
      intro premises
      have linearizedFromPremises := atomOfPremise context
        [.linearizedResult, .zeroCouplingSetup, .zeroCouplingBridge]
          premises .linearizedResult .establishedLinearizedMass
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.linearizedResult, .zeroCouplingSetup, .zeroCouplingBridge]
          premises .zeroCouplingSetup .zeroCouplingSetup
            (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.linearizedResult, .zeroCouplingSetup, .zeroCouplingBridge]
          premises .zeroCouplingBridge .zeroCouplingBridge
            (by simp) (by rfl)
      exact atomClaim context .zeroCouplingResult .establishedZeroCoupling
        (by rfl)
        (context.framework
          |>.longitudinal_vector_mode_returns_to_the_goldstone_scalar
            linearizedFromPremises setupFromPremises bridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds zeroCouplingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearizedMassGeneration, .brokenU1Vacuum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact linearizedCertificate
    · exact vacuumCertificate
  exact certifyRoute context .zeroCouplingModeConversion
    zeroCouplingRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem semisimple_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenU1Vacuum)
    (linearizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearizedMassGeneration)
    (setup : context.framework.SemisimpleExtensionSetup)
    (calculation : context.framework.SemisimpleMassCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .semisimpleMassSelection := by
  have setupClaim := atomClaim context .semisimpleSetup .semisimpleSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .semisimpleCalculation
    .semisimpleCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom semisimpleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSemisimpleSetup, .calculateSemisimpleSelection,
        .establishSemisimpleSelection]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSemisimpleSetup
        .semisimpleSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateSemisimpleSelection
        .semisimpleCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .establishSemisimpleSelection
        [.linearizedResult, .semisimpleSetup, .semisimpleCalculation]
          .semisimpleResult (by decide)
      intro premises
      have linearizedFromPremises := atomOfPremise context
        [.linearizedResult, .semisimpleSetup, .semisimpleCalculation]
          premises .linearizedResult .establishedLinearizedMass
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.linearizedResult, .semisimpleSetup, .semisimpleCalculation]
          premises .semisimpleSetup .semisimpleSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.linearizedResult, .semisimpleSetup, .semisimpleCalculation]
          premises .semisimpleCalculation .semisimpleCalculation
            (by simp) (by rfl)
      exact atomClaim context .semisimpleResult
        .establishedSemisimpleSelection (by rfl)
        (context.framework
          |>.broken_directions_become_massive_while_residual_directions_stay_massless
            linearizedFromPremises setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds semisimpleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearizedMassGeneration, .brokenU1Vacuum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact linearizedCertificate
    · exact vacuumCertificate
  exact certifyRoute context .semisimpleMassSelection
    semisimpleRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem outlook_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenU1Vacuum)
    (linearizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearizedMassGeneration)
    (semisimpleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semisimpleMassSelection)
    (setup : context.framework.PhenomenologicalOutlookSetup)
    (expectation : context.framework.PhenomenologicalOutlookExpectation)
    (deferral : context.framework.PhenomenologicalOutlookDeferral) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phenomenologicalOutlook := by
  have setupClaim := atomClaim context .outlookSetup .outlookSetup
    (by rfl) setup
  have expectationClaim := atomClaim context .outlookExpectation
    .outlookExpectation (by rfl) expectation
  have deferralClaim := atomClaim context .outlookDeferral
    .outlookDeferral (by rfl) deferral
  have stepsSound :
      argument.StepsSound context.interpretAtom outlookRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOutlookSetup, .statePhenomenologicalExpectations,
        .deferDetailedPhenomenology, .establishOutlook]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateOutlookSetup
        .outlookSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .statePhenomenologicalExpectations
          .outlookExpectation (by decide) expectationClaim
    · exact certifyPremiseFreeStep context .deferDetailedPhenomenology
          .outlookDeferral (by decide) deferralClaim
    · apply certifyPremiseAwareStep context .establishOutlook
        [.semisimpleResult, .outlookSetup, .outlookExpectation,
          .outlookDeferral]
        .outlookResult (by decide)
      intro premises
      have semisimpleFromPremises := atomOfPremise context
        [.semisimpleResult, .outlookSetup, .outlookExpectation,
          .outlookDeferral]
          premises .semisimpleResult .establishedSemisimpleSelection
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.semisimpleResult, .outlookSetup, .outlookExpectation,
          .outlookDeferral]
          premises .outlookSetup .outlookSetup (by simp) (by rfl)
      have expectationFromPremises := atomOfPremise context
        [.semisimpleResult, .outlookSetup, .outlookExpectation,
          .outlookDeferral]
          premises .outlookExpectation .outlookExpectation
            (by simp) (by rfl)
      have deferralFromPremises := atomOfPremise context
        [.semisimpleResult, .outlookSetup, .outlookExpectation,
          .outlookDeferral]
          premises .outlookDeferral .outlookDeferral
            (by simp) (by rfl)
      exact atomClaim context .outlookResult .establishedOutlook
        (by rfl)
        (context.framework
          |>.phenomenological_extensions_remain_predictions_and_expectations
            semisimpleFromPremises setupFromPremises
              expectationFromPremises deferralFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds outlookRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.semisimpleMassSelection, .linearizedMassGeneration,
        .brokenU1Vacuum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact semisimpleCertificate
    · exact linearizedCertificate
    · exact vacuumCertificate
  exact certifyRoute context .phenomenologicalOutlook
    outlookRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem quantization_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenU1Vacuum)
    (linearizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearizedMassGeneration)
    (zeroCouplingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroCouplingModeConversion)
    (semisimpleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semisimpleMassSelection)
    (setup : context.framework.QuantizationScopeSetup)
    (classicalScope : context.framework.ClassicalScopeAssessment)
    (quantumConjecture : context.framework.QuantumMassConjecture) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantizationScope := by
  have setupClaim := atomClaim context .scopeSetup .scopeSetup
    (by rfl) setup
  have classicalClaim := atomClaim context .classicalScope
    .classicalScopeAssessment (by rfl) classicalScope
  have conjectureClaim := atomClaim context .quantumConjecture
    .quantumMassConjecture (by rfl) quantumConjecture
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .assessClassicalScope,
        .stateQuantumMassConjecture, .establishScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeSetup
          .scopeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .assessClassicalScope
        .classicalScope (by decide) classicalClaim
    · exact certifyPremiseFreeStep context .stateQuantumMassConjecture
        .quantumConjecture (by decide) conjectureClaim
    · apply certifyPremiseAwareStep context .establishScope
        [.linearizedResult, .zeroCouplingResult, .semisimpleResult,
          .scopeSetup, .classicalScope, .quantumConjecture]
        .scopeResult (by decide)
      intro premises
      have linearizedFromPremises := atomOfPremise context
        [.linearizedResult, .zeroCouplingResult, .semisimpleResult,
          .scopeSetup, .classicalScope, .quantumConjecture]
          premises .linearizedResult .establishedLinearizedMass
            (by simp) (by rfl)
      have zeroCouplingFromPremises := atomOfPremise context
        [.linearizedResult, .zeroCouplingResult, .semisimpleResult,
          .scopeSetup, .classicalScope, .quantumConjecture]
          premises .zeroCouplingResult .establishedZeroCoupling
            (by simp) (by rfl)
      have semisimpleFromPremises := atomOfPremise context
        [.linearizedResult, .zeroCouplingResult, .semisimpleResult,
          .scopeSetup, .classicalScope, .quantumConjecture]
          premises .semisimpleResult .establishedSemisimpleSelection
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.linearizedResult, .zeroCouplingResult, .semisimpleResult,
          .scopeSetup, .classicalScope, .quantumConjecture]
          premises .scopeSetup .scopeSetup (by simp) (by rfl)
      have classicalFromPremises := atomOfPremise context
        [.linearizedResult, .zeroCouplingResult, .semisimpleResult,
          .scopeSetup, .classicalScope, .quantumConjecture]
          premises .classicalScope .classicalScopeAssessment
            (by simp) (by rfl)
      have conjectureFromPremises := atomOfPremise context
        [.linearizedResult, .zeroCouplingResult, .semisimpleResult,
          .scopeSetup, .classicalScope, .quantumConjecture]
          premises .quantumConjecture .quantumMassConjecture
            (by simp) (by rfl)
      exact atomClaim context .scopeResult .establishedScope
        (by rfl)
        (context.framework
          |>.classical_linearized_result_retains_conjectural_quantum_scope
            linearizedFromPremises zeroCouplingFromPremises
              semisimpleFromPremises setupFromPremises
                classicalFromPremises conjectureFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearizedMassGeneration, .zeroCouplingModeConversion,
        .semisimpleMassSelection, .brokenU1Vacuum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact linearizedCertificate
    · exact zeroCouplingCertificate
    · exact semisimpleCertificate
    · exact vacuumCertificate
  exact certifyRoute context .quantizationScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenU1Vacuum)
    (linearizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearizedMassGeneration)
    (zeroCouplingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeroCouplingModeConversion)
    (semisimpleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .semisimpleMassSelection)
    (outlookCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .phenomenologicalOutlook)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .quantizationScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.vacuumResult, .linearizedResult, .zeroCouplingResult,
        .semisimpleResult, .outlookResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have vacuumFromPremises := atomOfPremise context
      [.vacuumResult, .linearizedResult, .zeroCouplingResult,
        .semisimpleResult, .outlookResult, .scopeResult]
        premises .vacuumResult .establishedBrokenU1
          (by simp) (by rfl)
    have linearizedFromPremises := atomOfPremise context
      [.vacuumResult, .linearizedResult, .zeroCouplingResult,
        .semisimpleResult, .outlookResult, .scopeResult]
        premises .linearizedResult .establishedLinearizedMass
          (by simp) (by rfl)
    have zeroCouplingFromPremises := atomOfPremise context
      [.vacuumResult, .linearizedResult, .zeroCouplingResult,
        .semisimpleResult, .outlookResult, .scopeResult]
        premises .zeroCouplingResult .establishedZeroCoupling
          (by simp) (by rfl)
    have semisimpleFromPremises := atomOfPremise context
      [.vacuumResult, .linearizedResult, .zeroCouplingResult,
        .semisimpleResult, .outlookResult, .scopeResult]
        premises .semisimpleResult .establishedSemisimpleSelection
          (by simp) (by rfl)
    have outlookFromPremises := atomOfPremise context
      [.vacuumResult, .linearizedResult, .zeroCouplingResult,
        .semisimpleResult, .outlookResult, .scopeResult]
        premises .outlookResult .establishedOutlook
          (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.vacuumResult, .linearizedResult, .zeroCouplingResult,
        .semisimpleResult, .outlookResult, .scopeResult]
        premises .scopeResult .establishedScope
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult
      (by rfl)
      (context.framework.complete_higgs_1964_logic
        vacuumFromPremises linearizedFromPremises
          zeroCouplingFromPremises semisimpleFromPremises
            outlookFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.brokenU1Vacuum, .linearizedMassGeneration,
        .zeroCouplingModeConversion, .semisimpleMassSelection,
        .phenomenologicalOutlook, .quantizationScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vacuumCertificate
    · exact linearizedCertificate
    · exact zeroCouplingCertificate
    · exact semisimpleCertificate
    · exact outlookCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (vacuumSetup : context.framework.BrokenU1Setup)
    (vacuumSelection : context.framework.BrokenU1VacuumSelection)
    (linearizedSetup : context.framework.LinearizedMassSetup)
    (linearizedCalculation : context.framework.LinearizedMassCalculation)
    (zeroCouplingSetup : context.framework.ZeroCouplingSetup)
    (zeroCouplingBridge : context.framework.ZeroCouplingModeBridge)
    (semisimpleSetup : context.framework.SemisimpleExtensionSetup)
    (semisimpleCalculation : context.framework.SemisimpleMassCalculation)
    (outlookSetup : context.framework.PhenomenologicalOutlookSetup)
    (outlookExpectation :
      context.framework.PhenomenologicalOutlookExpectation)
    (outlookDeferral : context.framework.PhenomenologicalOutlookDeferral)
    (scopeSetup : context.framework.QuantizationScopeSetup)
    (classicalScope : context.framework.ClassicalScopeAssessment)
    (quantumConjecture : context.framework.QuantumMassConjecture) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have vacuum :=
    broken_u1_route_is_semantically_realized
      context vacuumSetup vacuumSelection
  have linearized :=
    linearized_mass_route_is_semantically_realized
      context vacuum linearizedSetup linearizedCalculation
  have zeroCoupling :=
    zero_coupling_route_is_semantically_realized
      context vacuum linearized zeroCouplingSetup zeroCouplingBridge
  have semisimple :=
    semisimple_route_is_semantically_realized
      context vacuum linearized semisimpleSetup semisimpleCalculation
  have outlook :=
    outlook_route_is_semantically_realized
      context vacuum linearized semisimple outlookSetup
        outlookExpectation outlookDeferral
  have scope :=
    quantization_scope_route_is_semantically_realized
      context vacuum linearized zeroCoupling semisimple scopeSetup
        classicalScope quantumConjecture
  have complete :=
    complete_assessment_route_is_semantically_realized
      context vacuum linearized zeroCoupling semisimple outlook scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.brokenU1Vacuum, .linearizedMassGeneration,
      .zeroCouplingModeConversion, .semisimpleMassSelection,
      .phenomenologicalOutlook, .quantizationScope,
      .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vacuum
  · exact linearized
  · exact zeroCoupling
  · exact semisimple
  · exact outlook
  · exact scope
  · exact complete

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (vacuumSetup : context.framework.BrokenU1Setup)
    (vacuumSelection : context.framework.BrokenU1VacuumSelection)
    (linearizedSetup : context.framework.LinearizedMassSetup)
    (linearizedCalculation : context.framework.LinearizedMassCalculation)
    (zeroCouplingSetup : context.framework.ZeroCouplingSetup)
    (zeroCouplingBridge : context.framework.ZeroCouplingModeBridge)
    (semisimpleSetup : context.framework.SemisimpleExtensionSetup)
    (semisimpleCalculation : context.framework.SemisimpleMassCalculation)
    (outlookSetup : context.framework.PhenomenologicalOutlookSetup)
    (outlookExpectation :
      context.framework.PhenomenologicalOutlookExpectation)
    (outlookDeferral : context.framework.PhenomenologicalOutlookDeferral)
    (scopeSetup : context.framework.QuantizationScopeSetup)
    (classicalScope : context.framework.ClassicalScopeAssessment)
    (quantumConjecture : context.framework.QuantumMassConjecture) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context vacuumSetup
    vacuumSelection linearizedSetup linearizedCalculation
      zeroCouplingSetup zeroCouplingBridge semisimpleSetup
        semisimpleCalculation outlookSetup outlookExpectation
          outlookDeferral scopeSetup classicalScope quantumConjecture

end SemanticContext

end PhysicsLogic.Papers.Higgs1964
