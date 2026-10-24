import PhysicsLogic.Papers.Berry1984
import PhysicsLogic.Papers.Berry1984.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Berry 1984

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every declared route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Berry1984

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : BerryTypes) where
  framework : GeometricalPhaseFramework T

namespace SemanticContext

variable {T : BerryTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .adiabaticSetup =>
      context.framework.AdiabaticCycleSetup
  | .adiabaticCalculation =>
      context.framework.AdiabaticEvolutionCalculation
  | .interferenceBridge =>
      context.framework.InterferenceBridge
  | .adiabaticResult =>
      context.framework.AdiabaticCycleResult
  | .curvatureSetup =>
      context.framework.CurvatureSetup
  | .curvatureCalculation =>
      context.framework.CurvatureCalculation
  | .printedEquationsSixAndNinePhaseFormula =>
      context.framework.PrintedEquationsSixAndNinePhaseFormula
  | .holonomyInterpretationBridge =>
      context.framework.HolonomyInterpretationBridge
  | .curvatureResult =>
      context.framework.CurvatureResult
  | .degeneracySetup =>
      context.framework.DegeneracySetup
  | .degeneracyCalculation =>
      context.framework.DegeneracyCalculation
  | .printedTwoLevelDegeneracyFormulaPackage =>
      context.framework.SelectedTwoLevelDegeneracyFormulaPackageAt
  | .degeneracyResult =>
      context.framework.DegeneracyResult
  | .spinSetup =>
      context.framework.SpinSetup
  | .spinCalculation =>
      context.framework.SpinCalculation
  | .printedSpinFormulaPackage =>
      context.framework.SelectedSpinFormulaPackageAt
  | .spinObservationBridge =>
      context.framework.SpinObservationBridge
  | .spinResult =>
      context.framework.SpinResult
  | .aharonovBohmSetup =>
      context.framework.AharonovBohmSetup
  | .aharonovBohmCalculation =>
      context.framework.AharonovBohmCalculation
  | .printedTransportedBoxFluxFormulaPackage =>
      context.framework.SelectedTransportedBoxFluxFormulaPackageAt
  | .aharonovBohmObservationBridge =>
      context.framework.AharonovBohmObservationBridge
  | .aharonovBohmResult =>
      context.framework.AharonovBohmResult
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .scopedConclusion =>
      context.framework.ScopedPaperConclusion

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
    (stepId : StepId) (claimId : ClaimId)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (holds : argument.ClaimHolds context.interpretAtom claimId) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom stepId claimId
      (by decide) stepLookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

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

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (premiseIds : List ClaimId)
    (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some (premiseIds, claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom stepId premiseIds claimId
      (by decide) stepLookup (fun premises =>
        atomClaim context claimId atom formulaLookup (derive premises))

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

theorem adiabatic_cycle_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AdiabaticCycleSetup)
    (calculation : context.framework.AdiabaticEvolutionCalculation)
    (interference : context.framework.InterferenceBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adiabaticCycle := by
  have stepsSound :
      argument.StepsSound context.interpretAtom adiabaticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAdiabaticSetup, .supplyAdiabaticCalculation,
        .stateInterferenceBridge, .deriveAdiabaticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateAdiabaticSetup
        .adiabaticSetup .adiabaticSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyAdiabaticCalculation .adiabaticCalculation
          .adiabaticCalculation (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .stateInterferenceBridge
        .interferenceBridge .interferenceBridge
          (by decide) (by rfl) interference
    · apply certifyPremiseAwareAtomStep context .deriveAdiabaticResult
        [.adiabaticSetup, .adiabaticCalculation, .interferenceBridge]
          .adiabaticResult .adiabaticResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .adiabaticSetup .adiabaticSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .adiabaticCalculation .adiabaticCalculation (by simp) (by rfl)
      have selectedInterference := atomOfPremiseIn context premises
        .interferenceBridge .interferenceBridge (by simp) (by rfl)
      exact context.framework
        |>.slow_closed_transport_yields_observable_geometrical_phase
          selectedSetup selectedCalculation selectedInterference
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds adiabaticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .adiabaticCycle adiabaticRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem curvature_flux_route_is_semantically_realized
    (context : SemanticContext T)
    (adiabaticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCycle)
    (setup : context.framework.CurvatureSetup)
    (calculation : context.framework.CurvatureCalculation)
    (holonomy : context.framework.HolonomyInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .curvatureFlux := by
  have stepsSound :
      argument.StepsSound context.interpretAtom curvatureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCurvatureSetup, .supplyCurvatureCalculation,
        .retainPrintedPhaseFormula, .stateHolonomyInterpretationBridge,
        .deriveCurvatureResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateCurvatureSetup
        .curvatureSetup .curvatureSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyCurvatureCalculation .curvatureCalculation
          .curvatureCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context
        .retainPrintedPhaseFormula
        [.adiabaticResult, .curvatureSetup, .curvatureCalculation]
        .phaseFormula .printedEquationsSixAndNinePhaseFormula
        (by decide) (by rfl)
      intro premises
      have adiabaticResult := atomOfPremiseIn context premises
        .adiabaticResult .adiabaticResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .curvatureSetup .curvatureSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .curvatureCalculation .curvatureCalculation (by simp) (by rfl)
      exact context.framework
        |>.curvature_calculation_retains_printed_equations_six_and_nine
          adiabaticResult selectedSetup selectedCalculation
    · exact certifyPremiseFreeAtomStep context
        .stateHolonomyInterpretationBridge .holonomyInterpretationBridge
          .holonomyInterpretationBridge (by decide) (by rfl) holonomy
    · apply certifyPremiseAwareAtomStep context .deriveCurvatureResult
        [.adiabaticResult, .curvatureSetup, .curvatureCalculation,
          .phaseFormula, .holonomyInterpretationBridge]
          .curvatureResult .curvatureResult
          (by decide) (by rfl)
      intro premises
      have adiabaticResult := atomOfPremiseIn context premises
        .adiabaticResult .adiabaticResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .curvatureSetup .curvatureSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .curvatureCalculation .curvatureCalculation (by simp) (by rfl)
      have printedFormula := atomOfPremiseIn context premises
        .phaseFormula .printedEquationsSixAndNinePhaseFormula
          (by simp) (by rfl)
      have selectedHolonomy := atomOfPremiseIn context premises
        .holonomyInterpretationBridge .holonomyInterpretationBridge
          (by simp) (by rfl)
      exact context.framework
        |>.spectral_calculation_yields_gauge_invariant_curvature_flux
          adiabaticResult selectedSetup selectedCalculation
            printedFormula selectedHolonomy
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds curvatureRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.adiabaticCycle]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact adiabaticCertificate
  exact
    certifyRoute context .curvatureFlux curvatureRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem near_degeneracy_route_is_semantically_realized
    (context : SemanticContext T)
    (adiabaticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCycle)
    (curvatureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .curvatureFlux)
    (setup : context.framework.DegeneracySetup)
    (calculation : context.framework.DegeneracyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearDegeneracy := by
  have stepsSound :
      argument.StepsSound context.interpretAtom degeneracyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDegeneracySetup, .supplyDegeneracyCalculation,
        .retainPrintedDegeneracyFormula, .deriveDegeneracyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateDegeneracySetup
        .degeneracySetup .degeneracySetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyDegeneracyCalculation .degeneracyCalculation
          .degeneracyCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context
        .retainPrintedDegeneracyFormula
        [.curvatureResult, .degeneracySetup, .degeneracyCalculation]
        .degeneracyFormula .printedTwoLevelDegeneracyFormulaPackage
        (by decide) (by rfl)
      intro premises
      have curvatureResult := atomOfPremiseIn context premises
        .curvatureResult .curvatureResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .degeneracySetup .degeneracySetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .degeneracyCalculation .degeneracyCalculation (by simp) (by rfl)
      exact context.framework
        |>.two_level_calculation_retains_printed_formula_package
          curvatureResult selectedSetup selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveDegeneracyResult
        [.curvatureResult, .degeneracySetup, .degeneracyCalculation,
          .degeneracyFormula]
          .degeneracyResult .degeneracyResult (by decide) (by rfl)
      intro premises
      have curvatureResult := atomOfPremiseIn context premises
        .curvatureResult .curvatureResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .degeneracySetup .degeneracySetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .degeneracyCalculation .degeneracyCalculation (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .degeneracyFormula .printedTwoLevelDegeneracyFormulaPackage
          (by simp) (by rfl)
      exact context.framework
        |>.two_level_reduction_yields_monopole_phase_and_real_sign_rule
          curvatureResult selectedSetup selectedCalculation selectedFormula
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds degeneracyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.curvatureFlux, .adiabaticCycle]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact curvatureCertificate
    · exact adiabaticCertificate
  exact
    certifyRoute context .nearDegeneracy degeneracyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem spinning_particle_route_is_semantically_realized
    (context : SemanticContext T)
    (adiabaticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCycle)
    (curvatureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .curvatureFlux)
    (setup : context.framework.SpinSetup)
    (calculation : context.framework.SpinCalculation)
    (observation : context.framework.SpinObservationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinningParticle := by
  have stepsSound :
      argument.StepsSound context.interpretAtom spinRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSpinSetup, .supplySpinCalculation,
        .retainPrintedSpinFormula, .stateSpinObservationBridge,
        .deriveSpinResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSpinSetup
        .spinSetup .spinSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplySpinCalculation
        .spinCalculation .spinCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context
        .retainPrintedSpinFormula
        [.curvatureResult, .spinSetup, .spinCalculation]
        .spinFormula .printedSpinFormulaPackage (by decide) (by rfl)
      intro premises
      have curvatureResult := atomOfPremiseIn context premises
        .curvatureResult .curvatureResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .spinSetup .spinSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .spinCalculation .spinCalculation (by simp) (by rfl)
      exact context.framework
        |>.spin_calculation_retains_printed_formula_package
          curvatureResult selectedSetup selectedCalculation
    · exact certifyPremiseFreeAtomStep context .stateSpinObservationBridge
        .spinObservationBridge .spinObservationBridge
          (by decide) (by rfl) observation
    · apply certifyPremiseAwareAtomStep context .deriveSpinResult
        [.curvatureResult, .spinSetup, .spinCalculation,
          .spinFormula, .spinObservationBridge] .spinResult .spinResult
          (by decide) (by rfl)
      intro premises
      have curvatureResult := atomOfPremiseIn context premises
        .curvatureResult .curvatureResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .spinSetup .spinSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .spinCalculation .spinCalculation (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .spinFormula .printedSpinFormulaPackage (by simp) (by rfl)
      have selectedObservation := atomOfPremiseIn context premises
        .spinObservationBridge .spinObservationBridge (by simp) (by rfl)
      exact context.framework
        |>.spin_monopole_calculation_yields_statistics_independent_phase_test
          curvatureResult selectedSetup selectedCalculation selectedFormula
            selectedObservation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spinRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.curvatureFlux, .adiabaticCycle]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact curvatureCertificate
    · exact adiabaticCertificate
  exact
    certifyRoute context .spinningParticle spinRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem aharonov_bohm_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AharonovBohmSetup)
    (calculation : context.framework.AharonovBohmCalculation)
    (observation : context.framework.AharonovBohmObservationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .aharonovBohm := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        aharonovBohmRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAharonovBohmSetup, .supplyAharonovBohmCalculation,
        .retainPrintedAharonovBohmFormula,
        .stateAharonovBohmObservationBridge, .deriveAharonovBohmResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateAharonovBohmSetup
        .aharonovBohmSetup .aharonovBohmSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyAharonovBohmCalculation .aharonovBohmCalculation
          .aharonovBohmCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context
        .retainPrintedAharonovBohmFormula
        [.aharonovBohmSetup, .aharonovBohmCalculation]
        .aharonovBohmFormula .printedTransportedBoxFluxFormulaPackage
        (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .aharonovBohmSetup .aharonovBohmSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .aharonovBohmCalculation .aharonovBohmCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.transported_box_calculation_retains_printed_formula_package
          selectedSetup selectedCalculation
    · exact certifyPremiseFreeAtomStep context
        .stateAharonovBohmObservationBridge .aharonovBohmObservationBridge
          .aharonovBohmObservationBridge (by decide) (by rfl) observation
    · apply certifyPremiseAwareAtomStep context .deriveAharonovBohmResult
        [.aharonovBohmSetup, .aharonovBohmCalculation,
          .aharonovBohmFormula, .aharonovBohmObservationBridge]
          .aharonovBohmResult
          .aharonovBohmResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .aharonovBohmSetup .aharonovBohmSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .aharonovBohmCalculation .aharonovBohmCalculation
          (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .aharonovBohmFormula
          .printedTransportedBoxFluxFormulaPackage (by simp) (by rfl)
      have selectedObservation := atomOfPremiseIn context premises
        .aharonovBohmObservationBridge .aharonovBohmObservationBridge
          (by simp) (by rfl)
      exact context.framework
        |>.transported_box_yields_aharonov_bohm_geometrical_phase
          selectedSetup selectedCalculation selectedFormula
            selectedObservation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds aharonovBohmRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .aharonovBohm aharonovBohmRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (adiabaticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCycle)
    (curvatureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .curvatureFlux)
    (degeneracyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nearDegeneracy)
    (spinCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .spinningParticle)
    (aharonovBohmCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .aharonovBohm)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .deriveScopedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScopeAssessment
        .scopeAssessment .scopeAssessment (by decide) (by rfl) assessment
    · apply certifyPremiseAwareAtomStep context .deriveScopedConclusion
        [.adiabaticResult, .curvatureResult, .degeneracyResult,
          .spinResult, .aharonovBohmResult, .scopeAssessment]
          .scopedConclusion .scopedConclusion (by decide) (by rfl)
      intro premises
      have adiabatic := atomOfPremiseIn context premises
        .adiabaticResult .adiabaticResult (by simp) (by rfl)
      have curvature := atomOfPremiseIn context premises
        .curvatureResult .curvatureResult (by simp) (by rfl)
      have degeneracy := atomOfPremiseIn context premises
        .degeneracyResult .degeneracyResult (by simp) (by rfl)
      have spin := atomOfPremiseIn context premises
        .spinResult .spinResult (by simp) (by rfl)
      have aharonovBohm := atomOfPremiseIn context premises
        .aharonovBohmResult .aharonovBohmResult (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact context.framework
        |>.paper_routes_and_scope_yield_scoped_geometrical_phase_conclusion
          adiabatic curvature degeneracy spin aharonovBohm
            selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.nearDegeneracy, .spinningParticle, .aharonovBohm,
          .curvatureFlux, .adiabaticCycle]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact degeneracyCertificate
    · exact spinCertificate
    · exact aharonovBohmCertificate
    · exact curvatureCertificate
    · exact adiabaticCertificate
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (adiabaticSetup : context.framework.AdiabaticCycleSetup)
    (adiabaticCalculation :
      context.framework.AdiabaticEvolutionCalculation)
    (interference : context.framework.InterferenceBridge)
    (curvatureSetup : context.framework.CurvatureSetup)
    (curvatureCalculation : context.framework.CurvatureCalculation)
    (holonomy : context.framework.HolonomyInterpretationBridge)
    (degeneracySetup : context.framework.DegeneracySetup)
    (degeneracyCalculation : context.framework.DegeneracyCalculation)
    (spinSetup : context.framework.SpinSetup)
    (spinCalculation : context.framework.SpinCalculation)
    (spinObservation : context.framework.SpinObservationBridge)
    (aharonovBohmSetup : context.framework.AharonovBohmSetup)
    (aharonovBohmCalculation :
      context.framework.AharonovBohmCalculation)
    (aharonovBohmObservation :
      context.framework.AharonovBohmObservationBridge)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have adiabatic :=
    adiabatic_cycle_route_is_semantically_realized
      context adiabaticSetup adiabaticCalculation interference
  have curvature :=
    curvature_flux_route_is_semantically_realized
      context adiabatic curvatureSetup curvatureCalculation holonomy
  have degeneracy :=
    near_degeneracy_route_is_semantically_realized
      context adiabatic curvature degeneracySetup degeneracyCalculation
  have spin :=
    spinning_particle_route_is_semantically_realized
      context adiabatic curvature spinSetup spinCalculation spinObservation
  have aharonovBohm :=
    aharonov_bohm_route_is_semantically_realized
      context aharonovBohmSetup aharonovBohmCalculation
        aharonovBohmObservation
  have scope :=
    scope_route_is_semantically_realized
      context adiabatic curvature degeneracy spin aharonovBohm assessment
  change routedArgument.RoutesSemanticallyCertified
    context.interpretAtom
      [.adiabaticCycle, .curvatureFlux, .nearDegeneracy,
        .spinningParticle, .aharonovBohm, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact adiabatic
  · exact curvature
  · exact degeneracy
  · exact spin
  · exact aharonovBohm
  · exact scope

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (adiabaticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adiabaticCycle)
    (curvatureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .curvatureFlux)
    (degeneracyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nearDegeneracy)
    (spinCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .spinningParticle)
    (aharonovBohmCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .aharonovBohm)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scope) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | adiabaticCycle => exact adiabaticCertificate
  | curvatureFlux => exact curvatureCertificate
  | nearDegeneracy => exact degeneracyCertificate
  | spinningParticle => exact spinCertificate
  | aharonovBohm => exact aharonovBohmCertificate
  | scope => exact scopeCertificate

end SemanticContext

end PhysicsLogic.Papers.Berry1984
