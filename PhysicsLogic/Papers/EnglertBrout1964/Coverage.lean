import PhysicsLogic.Papers.EnglertBrout1964
import PhysicsLogic.Papers.EnglertBrout1964.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Englert and Brout 1964

Every source-map atom is interpreted by a paper-local proposition. Each
premise-bearing step reconstructs its selected setup or result only from the
checked premise bundle declared in the source map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EnglertBrout1964

open PhysicsLogic.Logic

structure SemanticContext (T : EnglertBroutTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : EnglertBroutTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .brokenVacuumSetup => context.framework.BrokenVacuumSetup
  | .brokenVacuumAssessment => context.framework.BrokenVacuumAssessment
  | .establishedBrokenVacuum => context.framework.EstablishedBrokenVacuum
  | .abelianMassLocalSetup => context.framework.AbelianMassLocalSetup
  | .abelianMassSetup => context.framework.AbelianMassSetup
  | .abelianPolarizationCalculation =>
      context.framework.AbelianPolarizationCalculation
  | .establishedAbelianMass =>
      context.framework.EstablishedAbelianMassGeneration
  | .printedAbelianGaugeMassFormulae =>
      context.framework.PrintedAbelianGaugeMassFormulaeAt
  | .compactGroupLocalSetup => context.framework.CompactGroupMassLocalSetup
  | .compactGroupSetup => context.framework.CompactGroupMassSetup
  | .compactGroupCalculation => context.framework.CompactGroupMassCalculation
  | .establishedCompactSelection =>
      context.framework.EstablishedCompactGroupMassSelection
  | .printedCompactGaugeMassFormulae =>
      context.framework.PrintedCompactGaugeMassFormulaeAt
  | .chiralLocalSetup => context.framework.ChiralModelLocalSetup
  | .chiralSetup => context.framework.ChiralModelSetup
  | .chiralWardCalculation => context.framework.ChiralWardCalculation
  | .establishedChiralMass =>
      context.framework.EstablishedChiralPseudovectorMass
  | .interpretationLocalSetup =>
      context.framework.RotatedVacuumInterpretationLocalSetup
  | .interpretationSetup => context.framework.RotatedVacuumInterpretationSetup
  | .interpretationBridge =>
      context.framework.RotatedVacuumInterpretationBridge
  | .establishedInterpretation =>
      context.framework.EstablishedRotatedVacuumInterpretation
  | .scopeSetup => context.framework.ScopeAssessmentSetup
  | .scopeCalculation => context.framework.ScopeAssessmentCalculation
  | .establishedScope => context.framework.EstablishedScopeAssessment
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

theorem broken_vacuum_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.BrokenVacuumSetup)
    (assessment : context.framework.BrokenVacuumAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .brokenVacuum := by
  have stepsSound :
      argument.StepsSound context.interpretAtom brokenVacuumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBrokenVacuumSetup, .assessBrokenVacuum,
        .establishBrokenVacuum]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBrokenVacuumSetup
        .vacuumSetup (by decide)
        (atomClaim context .vacuumSetup .brokenVacuumSetup (by rfl) setup)
    · exact certifyPremiseFreeStep context .assessBrokenVacuum
        .vacuumAssessment (by decide)
        (atomClaim context .vacuumAssessment .brokenVacuumAssessment
          (by rfl) assessment)
    · apply certifyPremiseAwareStep context .establishBrokenVacuum
        [.vacuumSetup, .vacuumAssessment] .vacuumResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.vacuumSetup, .vacuumAssessment] premises .vacuumSetup
          .brokenVacuumSetup (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.vacuumSetup, .vacuumAssessment] premises .vacuumAssessment
          .brokenVacuumAssessment (by simp) (by rfl)
      exact atomClaim context .vacuumResult .establishedBrokenVacuum
        (by rfl)
        (context.framework
          |>.assumed_mechanism_selects_degenerate_broken_vacuum
            selectedSetup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds brokenVacuumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .brokenVacuum brokenVacuumRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem abelian_mass_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenVacuum)
    (localSetup : context.framework.AbelianMassLocalSetup)
    (calculation : context.framework.AbelianPolarizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .abelianMassGeneration := by
  have stepsSound :
      argument.StepsSound context.interpretAtom abelianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAbelianLocalSetup, .assembleAbelianSetup,
        .calculateAbelianPolarization, .establishAbelianMass,
        .retainPrintedAbelianFormulae]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAbelianLocalSetup
        .abelianLocalSetup (by decide)
        (atomClaim context .abelianLocalSetup .abelianMassLocalSetup
          (by rfl) localSetup)
    · apply certifyPremiseAwareStep context .assembleAbelianSetup
        [.vacuumResult, .abelianLocalSetup] .abelianSetup (by decide)
      intro premises
      have vacuum := atomOfPremise context
        [.vacuumResult, .abelianLocalSetup] premises .vacuumResult
          .establishedBrokenVacuum (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.vacuumResult, .abelianLocalSetup] premises .abelianLocalSetup
          .abelianMassLocalSetup (by simp) (by rfl)
      exact atomClaim context .abelianSetup .abelianMassSetup
        (by rfl) ⟨vacuum, selectedLocalSetup⟩
    · exact certifyPremiseFreeStep context .calculateAbelianPolarization
        .abelianCalculation (by decide)
        (atomClaim context .abelianCalculation
          .abelianPolarizationCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .establishAbelianMass
        [.abelianSetup, .abelianCalculation] .abelianResult (by decide)
      intro premises
      have setup := atomOfPremise context
        [.abelianSetup, .abelianCalculation] premises .abelianSetup
          .abelianMassSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.abelianSetup, .abelianCalculation] premises .abelianCalculation
          .abelianPolarizationCalculation (by simp) (by rfl)
      exact atomClaim context .abelianResult .establishedAbelianMass
        (by rfl)
        (context.framework
          |>.transverse_broken_vacuum_polarization_generates_abelian_mass
            setup selectedCalculation)
    · apply certifyPremiseAwareStep context .retainPrintedAbelianFormulae
        [.abelianResult] .abelianFormulae (by decide)
      intro premises
      have result := atomOfPremise context
        [.abelianResult] premises .abelianResult
          .establishedAbelianMass (by simp) (by rfl)
      exact atomClaim context .abelianFormulae
        .printedAbelianGaugeMassFormulae (by rfl)
        (context.framework
          |>.established_abelian_mass_retains_printed_equations_two_and_three
            result)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds abelianRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.brokenVacuum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact vacuumCertificate
  exact certifyRoute context .abelianMassGeneration abelianRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem compact_group_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenVacuum)
    (localSetup : context.framework.CompactGroupMassLocalSetup)
    (calculation : context.framework.CompactGroupMassCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compactGroupSelection := by
  have stepsSound :
      argument.StepsSound context.interpretAtom compactRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCompactLocalSetup, .assembleCompactSetup,
        .calculateCompactSelection, .establishCompactSelection,
        .retainPrintedCompactFormulae]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCompactLocalSetup
        .compactLocalSetup (by decide)
        (atomClaim context .compactLocalSetup .compactGroupLocalSetup
          (by rfl) localSetup)
    · apply certifyPremiseAwareStep context .assembleCompactSetup
        [.vacuumResult, .compactLocalSetup] .compactSetup (by decide)
      intro premises
      have vacuum := atomOfPremise context
        [.vacuumResult, .compactLocalSetup] premises .vacuumResult
          .establishedBrokenVacuum (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.vacuumResult, .compactLocalSetup] premises .compactLocalSetup
          .compactGroupLocalSetup (by simp) (by rfl)
      exact atomClaim context .compactSetup .compactGroupSetup
        (by rfl) ⟨vacuum, selectedLocalSetup⟩
    · exact certifyPremiseFreeStep context .calculateCompactSelection
        .compactCalculation (by decide)
        (atomClaim context .compactCalculation .compactGroupCalculation
          (by rfl) calculation)
    · apply certifyPremiseAwareStep context .establishCompactSelection
        [.compactSetup, .compactCalculation] .compactResult (by decide)
      intro premises
      have setup := atomOfPremise context
        [.compactSetup, .compactCalculation] premises .compactSetup
          .compactGroupSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.compactSetup, .compactCalculation] premises .compactCalculation
          .compactGroupCalculation (by simp) (by rfl)
      exact atomClaim context .compactResult .establishedCompactSelection
        (by rfl)
        (context.framework
          |>.only_gauge_fields_for_generators_rotating_vacuum_acquire_mass
            setup selectedCalculation)
    · apply certifyPremiseAwareStep context .retainPrintedCompactFormulae
        [.compactResult] .compactFormulae (by decide)
      intro premises
      have result := atomOfPremise context
        [.compactResult] premises .compactResult
          .establishedCompactSelection (by simp) (by rfl)
      exact atomClaim context .compactFormulae
        .printedCompactGaugeMassFormulae (by rfl)
        (context.framework
          |>.established_compact_selection_retains_printed_polarization_and_equation_six
            result)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds compactRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.brokenVacuum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact vacuumCertificate
  exact certifyRoute context .compactGroupSelection compactRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem chiral_pseudovector_route_is_semantically_realized
    (context : SemanticContext T)
    (localSetup : context.framework.ChiralModelLocalSetup)
    (calculation : context.framework.ChiralWardCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chiralPseudovectorMass := by
  have stepsSound :
      argument.StepsSound context.interpretAtom chiralRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChiralLocalSetup, .assembleChiralSetup,
        .calculateChiralWardRoute, .establishChiralMass]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateChiralLocalSetup
        .chiralLocalSetup (by decide)
        (atomClaim context .chiralLocalSetup .chiralLocalSetup
          (by rfl) localSetup)
    · apply certifyPremiseAwareStep context .assembleChiralSetup
        [.chiralLocalSetup] .chiralSetup (by decide)
      intro premises
      have selectedLocalSetup := atomOfPremise context
        [.chiralLocalSetup] premises .chiralLocalSetup
          .chiralLocalSetup (by simp) (by rfl)
      exact atomClaim context .chiralSetup .chiralSetup
        (by rfl) selectedLocalSetup
    · exact certifyPremiseFreeStep context .calculateChiralWardRoute
        .chiralCalculation (by decide)
        (atomClaim context .chiralCalculation .chiralWardCalculation
          (by rfl) calculation)
    · apply certifyPremiseAwareStep context .establishChiralMass
        [.chiralSetup, .chiralCalculation] .chiralResult (by decide)
      intro premises
      have setup := atomOfPremise context
        [.chiralSetup, .chiralCalculation] premises .chiralSetup
          .chiralSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.chiralSetup, .chiralCalculation] premises .chiralCalculation
          .chiralWardCalculation (by simp) (by rfl)
      exact atomClaim context .chiralResult .establishedChiralMass
        (by rfl)
        (context.framework
          |>.ward_identity_singularity_generates_pseudovector_not_spurious_vector_mass
            setup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds chiralRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .chiralPseudovectorMass chiralRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem rotated_vacuum_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenVacuum)
    (compactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactGroupSelection)
    (localSetup : context.framework.RotatedVacuumInterpretationLocalSetup)
    (bridge : context.framework.RotatedVacuumInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rotatedVacuumInterpretation := by
  have stepsSound :
      argument.StepsSound context.interpretAtom interpretationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInterpretationLocalSetup, .assembleInterpretationSetup,
        .interpretRotatedVacuum, .establishInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateInterpretationLocalSetup
        .interpretationLocalSetup (by decide)
        (atomClaim context .interpretationLocalSetup
          .interpretationLocalSetup (by rfl) localSetup)
    · apply certifyPremiseAwareStep context .assembleInterpretationSetup
        [.compactResult, .interpretationLocalSetup]
          .interpretationSetup (by decide)
      intro premises
      have compact := atomOfPremise context
        [.compactResult, .interpretationLocalSetup] premises .compactResult
          .establishedCompactSelection (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.compactResult, .interpretationLocalSetup] premises
          .interpretationLocalSetup .interpretationLocalSetup
            (by simp) (by rfl)
      exact atomClaim context .interpretationSetup .interpretationSetup
        (by rfl) ⟨compact, selectedLocalSetup⟩
    · exact certifyPremiseFreeStep context .interpretRotatedVacuum
        .interpretationBridge (by decide)
        (atomClaim context .interpretationBridge .interpretationBridge
          (by rfl) bridge)
    · apply certifyPremiseAwareStep context .establishInterpretation
        [.interpretationSetup, .interpretationBridge]
          .interpretationResult (by decide)
      intro premises
      have setup := atomOfPremise context
        [.interpretationSetup, .interpretationBridge] premises
          .interpretationSetup .interpretationSetup (by simp) (by rfl)
      have selectedBridge := atomOfPremise context
        [.interpretationSetup, .interpretationBridge] premises
          .interpretationBridge .interpretationBridge (by simp) (by rfl)
      exact atomClaim context .interpretationResult
        .establishedInterpretation (by rfl)
        (context.framework
          |>.rotated_vacuum_intermediate_states_explain_zero_momentum_mass_effect
            setup selectedBridge)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interpretationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.compactGroupSelection, .brokenVacuum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact compactCertificate
    · exact vacuumCertificate
  exact certifyRoute context .rotatedVacuumInterpretation
    interpretationRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem scope_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenVacuum)
    (abelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .abelianMassGeneration)
    (compactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactGroupSelection)
    (chiralCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chiralPseudovectorMass)
    (interpretationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rotatedVacuumInterpretation)
    (calculation : context.framework.ScopeAssessmentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleScopeSetup, .assessScope, .establishScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .assembleScopeSetup
        [.abelianResult, .compactResult, .chiralResult,
          .interpretationResult] .scopeSetup (by decide)
      intro premises
      have abelian := atomOfPremise context
        [.abelianResult, .compactResult, .chiralResult,
          .interpretationResult] premises .abelianResult
            .establishedAbelianMass (by simp) (by rfl)
      have compact := atomOfPremise context
        [.abelianResult, .compactResult, .chiralResult,
          .interpretationResult] premises .compactResult
            .establishedCompactSelection (by simp) (by rfl)
      have chiral := atomOfPremise context
        [.abelianResult, .compactResult, .chiralResult,
          .interpretationResult] premises .chiralResult
            .establishedChiralMass (by simp) (by rfl)
      have interpretation := atomOfPremise context
        [.abelianResult, .compactResult, .chiralResult,
          .interpretationResult] premises .interpretationResult
            .establishedInterpretation (by simp) (by rfl)
      exact atomClaim context .scopeSetup .scopeSetup
        (by rfl) ⟨abelian, compact, chiral, interpretation⟩
    · exact certifyPremiseFreeStep context .assessScope
        .scopeCalculation (by decide)
        (atomClaim context .scopeCalculation .scopeCalculation
          (by rfl) calculation)
    · apply certifyPremiseAwareStep context .establishScope
        [.scopeSetup, .scopeCalculation] .scopeResult (by decide)
      intro premises
      have setup := atomOfPremise context
        [.scopeSetup, .scopeCalculation] premises .scopeSetup
          .scopeSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.scopeSetup, .scopeCalculation] premises .scopeCalculation
          .scopeCalculation (by simp) (by rfl)
      exact atomClaim context .scopeResult .establishedScope
        (by rfl)
        (context.framework
          |>.lowest_order_result_retains_absent_all_order_proof_and_hoped_application
            setup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.abelianMassGeneration, .compactGroupSelection,
        .chiralPseudovectorMass, .rotatedVacuumInterpretation,
        .brokenVacuum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact abelianCertificate
    · exact compactCertificate
    · exact chiralCertificate
    · exact interpretationCertificate
    · exact vacuumCertificate
  exact certifyRoute context .scopeAssessment scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenVacuum)
    (abelianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .abelianMassGeneration)
    (compactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactGroupSelection)
    (chiralCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chiralPseudovectorMass)
    (interpretationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rotatedVacuumInterpretation)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .combineCompleteResult
      [.vacuumResult, .abelianResult, .compactResult, .chiralResult,
        .interpretationResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have vacuum := atomOfPremise context
      [.vacuumResult, .abelianResult, .compactResult, .chiralResult,
        .interpretationResult, .scopeResult] premises .vacuumResult
          .establishedBrokenVacuum (by simp) (by rfl)
    have abelian := atomOfPremise context
      [.vacuumResult, .abelianResult, .compactResult, .chiralResult,
        .interpretationResult, .scopeResult] premises .abelianResult
          .establishedAbelianMass (by simp) (by rfl)
    have compact := atomOfPremise context
      [.vacuumResult, .abelianResult, .compactResult, .chiralResult,
        .interpretationResult, .scopeResult] premises .compactResult
          .establishedCompactSelection (by simp) (by rfl)
    have chiral := atomOfPremise context
      [.vacuumResult, .abelianResult, .compactResult, .chiralResult,
        .interpretationResult, .scopeResult] premises .chiralResult
          .establishedChiralMass (by simp) (by rfl)
    have interpretation := atomOfPremise context
      [.vacuumResult, .abelianResult, .compactResult, .chiralResult,
        .interpretationResult, .scopeResult] premises .interpretationResult
          .establishedInterpretation (by simp) (by rfl)
    have scope := atomOfPremise context
      [.vacuumResult, .abelianResult, .compactResult, .chiralResult,
        .interpretationResult, .scopeResult] premises .scopeResult
          .establishedScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeResult
      (by rfl)
      (context.framework.complete_englert_brout_1964_logic
        vacuum abelian compact chiral interpretation scope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.brokenVacuum, .abelianMassGeneration, .compactGroupSelection,
        .chiralPseudovectorMass, .rotatedVacuumInterpretation,
        .scopeAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vacuumCertificate
    · exact abelianCertificate
    · exact compactCertificate
    · exact chiralCertificate
    · exact interpretationCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (vacuumSetup : context.framework.BrokenVacuumSetup)
    (vacuumAssessment : context.framework.BrokenVacuumAssessment)
    (abelianLocalSetup : context.framework.AbelianMassLocalSetup)
    (abelianCalculation : context.framework.AbelianPolarizationCalculation)
    (compactLocalSetup : context.framework.CompactGroupMassLocalSetup)
    (compactCalculation : context.framework.CompactGroupMassCalculation)
    (chiralLocalSetup : context.framework.ChiralModelLocalSetup)
    (chiralCalculation : context.framework.ChiralWardCalculation)
    (interpretationLocalSetup :
      context.framework.RotatedVacuumInterpretationLocalSetup)
    (interpretationBridge :
      context.framework.RotatedVacuumInterpretationBridge)
    (scopeCalculation : context.framework.ScopeAssessmentCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have vacuumCertificate :=
    broken_vacuum_route_is_semantically_realized context
      vacuumSetup vacuumAssessment
  have abelianCertificate :=
    abelian_mass_route_is_semantically_realized context
      vacuumCertificate abelianLocalSetup abelianCalculation
  have compactCertificate :=
    compact_group_route_is_semantically_realized context
      vacuumCertificate compactLocalSetup compactCalculation
  have chiralCertificate :=
    chiral_pseudovector_route_is_semantically_realized context
      chiralLocalSetup chiralCalculation
  have interpretationCertificate :=
    rotated_vacuum_interpretation_route_is_semantically_realized context
      vacuumCertificate compactCertificate interpretationLocalSetup
        interpretationBridge
  have scopeCertificate :=
    scope_assessment_route_is_semantically_realized context
      vacuumCertificate abelianCertificate compactCertificate
        chiralCertificate interpretationCertificate scopeCalculation
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized context
      vacuumCertificate abelianCertificate compactCertificate
        chiralCertificate interpretationCertificate scopeCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.brokenVacuum, .abelianMassGeneration, .compactGroupSelection,
      .chiralPseudovectorMass, .rotatedVacuumInterpretation,
      .scopeAssessment, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vacuumCertificate
  · exact abelianCertificate
  · exact compactCertificate
  · exact chiralCertificate
  · exact interpretationCertificate
  · exact scopeCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.EnglertBrout1964
