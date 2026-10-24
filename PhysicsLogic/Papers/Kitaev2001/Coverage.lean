import PhysicsLogic.Papers.Kitaev2001
import PhysicsLogic.Papers.Kitaev2001.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kitaev 2001

Every source-map atom is interpreted by the paper-local Majorana-wire
semantics, and every route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kitaev2001

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : KitaevTypes) where
  framework : MajoranaWireFramework T

namespace SemanticContext

variable {T : KitaevTypes}

open MajoranaWireFramework

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .specialPointSetup => context.framework.ExactSpecialPointSetup
  | .specialPointCalculation =>
      context.framework.ExactSpecialPointCalculation
  | .exactBoundaryDoublet => context.framework.ExactSpecialPointResult
  | .boundaryPhaseSetup => context.framework.BoundaryPhaseSetup
  | .boundaryRootCalculation => context.framework.BoundaryModeCalculation
  | .boundaryFormulaPackage =>
      context.framework.SelectedBoundaryFormulaPackageAt
  | .boundaryPhaseClassification => context.framework.BoundaryPhaseResult
  | .finiteChainSetup => context.framework.FiniteChainSetup
  | .finiteSizeTunnelingCalculation =>
      context.framework.FiniteSizeTunnelingCalculation
  | .finiteSizeFormulaPackage =>
      context.framework.SelectedFiniteSizeFormulaPackageAt
  | .exponentialFiniteSizeSplitting => context.framework.FiniteSizeResult
  | .phaseCycleSetup => context.framework.PhaseCycleSetup
  | .phaseCycleCalculation => context.framework.PhaseCycleCalculation
  | .phaseCycleFormulaPackage =>
      context.framework.SelectedPhaseCycleFormulaPackageAt
  | .parityResolvedPhaseCycle => context.framework.PhaseCycleResult
  | .majoranaNumberSetup => context.framework.MajoranaNumberSetup
  | .loopReconnectionCalculation =>
      context.framework.LoopReconnectionCalculation
  | .loopFormulaPackage => context.framework.SelectedLoopFormulaPackageAt
  | .loopParityDiagnostic => context.framework.MajoranaNumberResult
  | .pfaffianSetup => context.framework.PfaffianSetup
  | .pfaffianCalculation => context.framework.PfaffianCalculation
  | .pfaffianFormulaPackage =>
      context.framework.SelectedPfaffianFormulaPackageAt
  | .endpointPfaffianFormula => context.framework.PfaffianResult
  | .weakPairingSetup => context.framework.WeakPairingSetup
  | .weakPairingCalculation => context.framework.WeakPairingCalculation
  | .weakPairingFormulaPackage =>
      context.framework.SelectedWeakPairingFormulaPackageAt
  | .oddFermiPointCriterion => context.framework.WeakPairingResult
  | .josephsonSetup => context.framework.JosephsonTestSetup
  | .josephsonCalculation => context.framework.JosephsonResponseCalculation
  | .physicalRealizationOpenScope =>
      ¬context.framework.physicalRealizationEstablished
        context.framework.wireJunction
  | .quantumGateFaultToleranceOpenScope =>
      ¬context.framework.quantumGateFaultToleranceEstablished
        context.framework.wireJunction
  | .qualifiedJosephsonTest => context.framework.JosephsonTestResult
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

theorem exact_special_point_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ExactSpecialPointSetup)
    (calculation : context.framework.ExactSpecialPointCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSpecialPoint := by
  have setupClaim :=
    atomClaim context .specialSetup .specialPointSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .specialCalculation .specialPointCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        exactSpecialPointRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSpecialSetup, .supplySpecialCalculation,
        .deriveSpecialResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSpecialSetup
        .specialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySpecialCalculation
        .specialCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSpecialResult
        [.specialSetup, .specialCalculation] .specialResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.specialSetup, .specialCalculation] premises .specialSetup
          .specialPointSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.specialSetup, .specialCalculation] premises .specialCalculation
          .specialPointCalculation (by simp) (by rfl)
      exact atomClaim context .specialResult .exactBoundaryDoublet
        (by rfl)
        (context.framework
          |>.exact_special_point_has_parity_distinguished_boundary_doublet
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds exactSpecialPointRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .exactSpecialPoint exactSpecialPointRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem boundary_phase_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.BoundaryPhaseSetup)
    (calculation : context.framework.BoundaryModeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryPhase := by
  have setupClaim :=
    atomClaim context .boundarySetup .boundaryPhaseSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .boundaryCalculation .boundaryRootCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom boundaryPhaseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBoundarySetup, .supplyBoundaryCalculation,
        .retainBoundaryFormula,
        .deriveBoundaryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBoundarySetup
        .boundarySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyBoundaryCalculation
        .boundaryCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainBoundaryFormula
        [.boundarySetup, .boundaryCalculation] .boundaryFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.boundarySetup, .boundaryCalculation] premises .boundarySetup
          .boundaryPhaseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.boundarySetup, .boundaryCalculation] premises
          .boundaryCalculation .boundaryRootCalculation
            (by simp) (by rfl)
      exact atomClaim context .boundaryFormula .boundaryFormulaPackage
        (by rfl)
        (context.framework
          |>.boundary_calculation_retains_scalar_formula_package
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveBoundaryResult
        [.boundarySetup, .boundaryCalculation, .boundaryFormula]
          .boundaryResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.boundarySetup, .boundaryCalculation, .boundaryFormula]
        premises .boundarySetup .boundaryPhaseSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.boundarySetup, .boundaryCalculation, .boundaryFormula]
        premises .boundaryCalculation .boundaryRootCalculation
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.boundarySetup, .boundaryCalculation, .boundaryFormula]
        premises .boundaryFormula .boundaryFormulaPackage
          (by simp) (by rfl)
      exact atomClaim context .boundaryResult
        .boundaryPhaseClassification (by rfl)
        (context.framework
          |>.boundary_root_calculation_distinguishes_the_two_gapped_phases
            setupFromPremises calculationFromPremises formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds boundaryPhaseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .boundaryPhase boundaryPhaseRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem finite_chain_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteChainRoute))
    (localSetup : context.framework.FiniteChainLocalSetup)
    (calculation : context.framework.FiniteSizeTunnelingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteChain := by
  have calculationClaim :=
    atomClaim context .finiteCalculation .finiteSizeTunnelingCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom finiteChainRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteSetup, .supplyFiniteCalculation, .retainFiniteFormula,
        .deriveFiniteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateFiniteSetup
        [.boundaryResult] .finiteSetup (by decide)
      intro premises
      have boundaryFromPremises := atomOfPremise context
        [.boundaryResult] premises .boundaryResult
          .boundaryPhaseClassification (by simp) (by rfl)
      exact atomClaim context .finiteSetup .finiteChainSetup
        (by rfl) ⟨boundaryFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyFiniteCalculation
        .finiteCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainFiniteFormula
        [.finiteSetup, .finiteCalculation] .finiteFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.finiteSetup, .finiteCalculation] premises .finiteSetup
          .finiteChainSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.finiteSetup, .finiteCalculation] premises .finiteCalculation
          .finiteSizeTunnelingCalculation (by simp) (by rfl)
      exact atomClaim context .finiteFormula .finiteSizeFormulaPackage
        (by rfl)
        (context.framework
          |>.finite_size_calculation_retains_scalar_formula_package
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveFiniteResult
        [.finiteSetup, .finiteCalculation, .finiteFormula]
          .finiteResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.finiteSetup, .finiteCalculation, .finiteFormula]
        premises .finiteSetup .finiteChainSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.finiteSetup, .finiteCalculation, .finiteFormula]
        premises .finiteCalculation .finiteSizeTunnelingCalculation
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.finiteSetup, .finiteCalculation, .finiteFormula]
        premises .finiteFormula .finiteSizeFormulaPackage
          (by simp) (by rfl)
      exact atomClaim context .finiteResult
        .exponentialFiniteSizeSplitting (by rfl)
        (context.framework
          |>.finite_chain_has_exponentially_split_not_exactly_degenerate_states
            setupFromPremises calculationFromPremises formulaFromPremises)
  exact certifyRoute context .finiteChain finiteChainRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem phase_cycle_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds phaseCycleRoute))
    (localSetup : context.framework.PhaseCycleLocalSetup)
    (calculation : context.framework.PhaseCycleCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseCycle := by
  have calculationClaim :=
    atomClaim context .cycleCalculation .phaseCycleCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom phaseCycleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCycleSetup, .supplyCycleCalculation, .retainCycleFormula,
        .deriveCycleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateCycleSetup
        [.finiteResult] .cycleSetup (by decide)
      intro premises
      have finiteFromPremises := atomOfPremise context
        [.finiteResult] premises .finiteResult
          .exponentialFiniteSizeSplitting (by simp) (by rfl)
      exact atomClaim context .cycleSetup .phaseCycleSetup
        (by rfl) ⟨finiteFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyCycleCalculation
        .cycleCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainCycleFormula
        [.cycleSetup, .cycleCalculation] .cycleFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.cycleSetup, .cycleCalculation] premises .cycleSetup
          .phaseCycleSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.cycleSetup, .cycleCalculation] premises .cycleCalculation
          .phaseCycleCalculation (by simp) (by rfl)
      exact atomClaim context .cycleFormula .phaseCycleFormulaPackage
        (by rfl)
        (context.framework
          |>.phase_cycle_calculation_retains_scalar_formula_package
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveCycleResult
        [.cycleSetup, .cycleCalculation, .cycleFormula]
          .cycleResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.cycleSetup, .cycleCalculation, .cycleFormula]
        premises .cycleSetup .phaseCycleSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.cycleSetup, .cycleCalculation, .cycleFormula]
        premises .cycleCalculation .phaseCycleCalculation
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.cycleSetup, .cycleCalculation, .cycleFormula]
        premises .cycleFormula .phaseCycleFormulaPackage
          (by simp) (by rfl)
      exact atomClaim context .cycleResult .parityResolvedPhaseCycle
        (by rfl)
        (context.framework
          |>.two_pi_phase_cycle_acts_by_the_ground_state_parity
            setupFromPremises calculationFromPremises formulaFromPremises)
  exact certifyRoute context .phaseCycle phaseCycleRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem majorana_number_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MajoranaNumberSetup)
    (calculation : context.framework.LoopReconnectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .majoranaNumber := by
  have setupClaim :=
    atomClaim context .numberSetup .majoranaNumberSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .numberCalculation .loopReconnectionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        majoranaNumberRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNumberSetup, .supplyNumberCalculation, .retainLoopFormula,
        .deriveNumberResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNumberSetup
        .numberSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNumberCalculation
        .numberCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainLoopFormula
        [.numberSetup, .numberCalculation] .loopFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.numberSetup, .numberCalculation] premises .numberSetup
          .majoranaNumberSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.numberSetup, .numberCalculation] premises .numberCalculation
          .loopReconnectionCalculation (by simp) (by rfl)
      exact atomClaim context .loopFormula .loopFormulaPackage
        (by rfl)
        (context.framework
          |>.loop_calculation_retains_scalar_formula_package
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveNumberResult
        [.numberSetup, .numberCalculation, .loopFormula]
          .numberResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.numberSetup, .numberCalculation, .loopFormula]
        premises .numberSetup .majoranaNumberSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.numberSetup, .numberCalculation, .loopFormula]
        premises .numberCalculation .loopReconnectionCalculation
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.numberSetup, .numberCalculation, .loopFormula]
        premises .loopFormula .loopFormulaPackage (by simp) (by rfl)
      exact atomClaim context .numberResult .loopParityDiagnostic
        (by rfl)
        (context.framework
          |>.loop_reconnection_exposes_the_majorana_number
            setupFromPremises calculationFromPremises formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds majoranaNumberRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .majoranaNumber majoranaNumberRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem pfaffian_invariant_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds pfaffianRoute))
    (localSetup : context.framework.PfaffianLocalSetup)
    (calculation : context.framework.PfaffianCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pfaffianInvariant := by
  have calculationClaim :=
    atomClaim context .pfaffianCalculation .pfaffianCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom pfaffianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePfaffianSetup, .supplyPfaffianCalculation,
        .retainPfaffianFormula,
        .derivePfaffianResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .statePfaffianSetup
        [.numberResult] .pfaffianSetup (by decide)
      intro premises
      have numberFromPremises := atomOfPremise context
        [.numberResult] premises .numberResult .loopParityDiagnostic
          (by simp) (by rfl)
      exact atomClaim context .pfaffianSetup .pfaffianSetup
        (by rfl) ⟨numberFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyPfaffianCalculation
        .pfaffianCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainPfaffianFormula
        [.pfaffianSetup, .pfaffianCalculation] .pfaffianFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.pfaffianSetup, .pfaffianCalculation] premises .pfaffianSetup
          .pfaffianSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.pfaffianSetup, .pfaffianCalculation] premises
          .pfaffianCalculation .pfaffianCalculation (by simp) (by rfl)
      exact atomClaim context .pfaffianFormula .pfaffianFormulaPackage
        (by rfl)
        (context.framework
          |>.pfaffian_calculation_retains_scalar_formula_package
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .derivePfaffianResult
        [.pfaffianSetup, .pfaffianCalculation, .pfaffianFormula]
          .pfaffianResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.pfaffianSetup, .pfaffianCalculation, .pfaffianFormula]
        premises .pfaffianSetup .pfaffianSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.pfaffianSetup, .pfaffianCalculation, .pfaffianFormula]
        premises .pfaffianCalculation .pfaffianCalculation
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.pfaffianSetup, .pfaffianCalculation, .pfaffianFormula]
        premises .pfaffianFormula .pfaffianFormulaPackage
          (by simp) (by rfl)
      exact atomClaim context .pfaffianResult .endpointPfaffianFormula
        (by rfl)
        (context.framework
          |>.quadratic_chain_majorana_number_is_fixed_by_endpoint_pfaffians
            setupFromPremises calculationFromPremises formulaFromPremises)
  exact certifyRoute context .pfaffianInvariant pfaffianRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem weak_pairing_criterion_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds weakPairingRoute))
    (localSetup : context.framework.WeakPairingLocalSetup)
    (calculation : context.framework.WeakPairingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakPairingCriterion := by
  have calculationClaim :=
    atomClaim context .weakCalculation .weakPairingCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom weakPairingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWeakSetup, .supplyWeakCalculation, .retainWeakFormula,
        .deriveWeakResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateWeakSetup
        [.pfaffianResult] .weakSetup (by decide)
      intro premises
      have pfaffianFromPremises := atomOfPremise context
        [.pfaffianResult] premises .pfaffianResult
          .endpointPfaffianFormula (by simp) (by rfl)
      exact atomClaim context .weakSetup .weakPairingSetup
        (by rfl) ⟨pfaffianFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyWeakCalculation
        .weakCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainWeakFormula
        [.weakSetup, .weakCalculation] .weakFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.weakSetup, .weakCalculation] premises .weakSetup
          .weakPairingSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.weakSetup, .weakCalculation] premises .weakCalculation
          .weakPairingCalculation (by simp) (by rfl)
      exact atomClaim context .weakFormula .weakPairingFormulaPackage
        (by rfl)
        (context.framework
          |>.weak_pairing_calculation_retains_scalar_formula_package
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveWeakResult
        [.weakSetup, .weakCalculation, .weakFormula]
          .weakResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.weakSetup, .weakCalculation, .weakFormula]
        premises .weakSetup .weakPairingSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.weakSetup, .weakCalculation, .weakFormula]
        premises .weakCalculation .weakPairingCalculation
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.weakSetup, .weakCalculation, .weakFormula]
        premises .weakFormula .weakPairingFormulaPackage
          (by simp) (by rfl)
      exact atomClaim context .weakResult .oddFermiPointCriterion
        (by rfl)
        (context.framework
          |>.odd_fermi_point_parity_with_gap_opening_gives_majorana_wire
            setupFromPremises calculationFromPremises formulaFromPremises)
  exact certifyRoute context .weakPairingCriterion weakPairingRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem josephson_test_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds josephsonRoute))
    (localSetup : context.framework.JosephsonTestLocalSetup)
    (calculation : context.framework.JosephsonResponseCalculation)
    (realizationOpen :
      ¬context.framework.physicalRealizationEstablished
        context.framework.wireJunction)
    (faultToleranceOpen :
      ¬context.framework.quantumGateFaultToleranceEstablished
        context.framework.wireJunction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .josephsonTest := by
  have calculationClaim :=
    atomClaim context .josephsonCalculation .josephsonCalculation
      (by rfl) calculation
  have realizationOpenClaim :=
    atomClaim context .realizationOpen .physicalRealizationOpenScope
      (by rfl) realizationOpen
  have faultToleranceOpenClaim :=
    atomClaim context .faultToleranceOpen
      .quantumGateFaultToleranceOpenScope (by rfl) faultToleranceOpen
  have stepsSound :
      argument.StepsSound context.interpretAtom josephsonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateJosephsonSetup, .supplyJosephsonCalculation,
        .retainRealizationOpen, .retainFaultToleranceOpen,
        .deriveJosephsonResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateJosephsonSetup
        [.cycleResult] .josephsonSetup (by decide)
      intro premises
      have cycleFromPremises := atomOfPremise context
        [.cycleResult] premises .cycleResult .parityResolvedPhaseCycle
          (by simp) (by rfl)
      exact atomClaim context .josephsonSetup .josephsonSetup
        (by rfl) ⟨cycleFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyJosephsonCalculation
        .josephsonCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainRealizationOpen
        .realizationOpen (by decide) realizationOpenClaim
    · exact certifyPremiseFreeStep context .retainFaultToleranceOpen
        .faultToleranceOpen (by decide) faultToleranceOpenClaim
    · apply certifyPremiseAwareStep context .deriveJosephsonResult
        [.josephsonSetup, .josephsonCalculation,
          .realizationOpen, .faultToleranceOpen]
          .josephsonResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.josephsonSetup, .josephsonCalculation,
          .realizationOpen, .faultToleranceOpen]
        premises .josephsonSetup .josephsonSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.josephsonSetup, .josephsonCalculation,
          .realizationOpen, .faultToleranceOpen]
        premises .josephsonCalculation .josephsonCalculation
          (by simp) (by rfl)
      have realizationFromPremises := atomOfPremise context
        [.josephsonSetup, .josephsonCalculation,
          .realizationOpen, .faultToleranceOpen]
        premises .realizationOpen .physicalRealizationOpenScope
          (by simp) (by rfl)
      have faultToleranceFromPremises := atomOfPremise context
        [.josephsonSetup, .josephsonCalculation,
          .realizationOpen, .faultToleranceOpen]
        premises .faultToleranceOpen .quantumGateFaultToleranceOpenScope
          (by simp) (by rfl)
      exact atomClaim context .josephsonResult .qualifiedJosephsonTest
        (by rfl)
        (context.framework
          |>.localized_parity_branch_gives_qualified_four_pi_josephson_test
            setupFromPremises calculationFromPremises
              realizationFromPremises faultToleranceFromPremises)
  exact certifyRoute context .josephsonTest josephsonRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.specialResult, .boundaryResult, .finiteResult, .cycleResult,
        .numberResult, .pfaffianResult, .weakResult, .josephsonResult]
      .completeResult (by decide)
    intro premises
    have specialFromPremises := atomOfPremise context
      [.specialResult, .boundaryResult, .finiteResult, .cycleResult,
        .numberResult, .pfaffianResult, .weakResult, .josephsonResult]
      premises .specialResult .exactBoundaryDoublet (by simp) (by rfl)
    have boundaryFromPremises := atomOfPremise context
      [.specialResult, .boundaryResult, .finiteResult, .cycleResult,
        .numberResult, .pfaffianResult, .weakResult, .josephsonResult]
      premises .boundaryResult .boundaryPhaseClassification
        (by simp) (by rfl)
    have finiteFromPremises := atomOfPremise context
      [.specialResult, .boundaryResult, .finiteResult, .cycleResult,
        .numberResult, .pfaffianResult, .weakResult, .josephsonResult]
      premises .finiteResult .exponentialFiniteSizeSplitting
        (by simp) (by rfl)
    have cycleFromPremises := atomOfPremise context
      [.specialResult, .boundaryResult, .finiteResult, .cycleResult,
        .numberResult, .pfaffianResult, .weakResult, .josephsonResult]
      premises .cycleResult .parityResolvedPhaseCycle
        (by simp) (by rfl)
    have numberFromPremises := atomOfPremise context
      [.specialResult, .boundaryResult, .finiteResult, .cycleResult,
        .numberResult, .pfaffianResult, .weakResult, .josephsonResult]
      premises .numberResult .loopParityDiagnostic (by simp) (by rfl)
    have pfaffianFromPremises := atomOfPremise context
      [.specialResult, .boundaryResult, .finiteResult, .cycleResult,
        .numberResult, .pfaffianResult, .weakResult, .josephsonResult]
      premises .pfaffianResult .endpointPfaffianFormula
        (by simp) (by rfl)
    have weakFromPremises := atomOfPremise context
      [.specialResult, .boundaryResult, .finiteResult, .cycleResult,
        .numberResult, .pfaffianResult, .weakResult, .josephsonResult]
      premises .weakResult .oddFermiPointCriterion (by simp) (by rfl)
    have josephsonFromPremises := atomOfPremise context
      [.specialResult, .boundaryResult, .finiteResult, .cycleResult,
        .numberResult, .pfaffianResult, .weakResult, .josephsonResult]
      premises .josephsonResult .qualifiedJosephsonTest
        (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework.established_routes_establish_complete_scoped_result
        specialFromPremises boundaryFromPremises finiteFromPremises
          cycleFromPremises numberFromPremises pfaffianFromPremises
            weakFromPremises josephsonFromPremises)
  exact certifyRoute context .completeScopedResult completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (specialSetup : context.framework.ExactSpecialPointSetup)
    (specialCalculation : context.framework.ExactSpecialPointCalculation)
    (boundarySetup : context.framework.BoundaryPhaseSetup)
    (boundaryCalculation : context.framework.BoundaryModeCalculation)
    (finiteLocalSetup : context.framework.FiniteChainLocalSetup)
    (finiteCalculation : context.framework.FiniteSizeTunnelingCalculation)
    (cycleLocalSetup : context.framework.PhaseCycleLocalSetup)
    (cycleCalculation : context.framework.PhaseCycleCalculation)
    (numberSetup : context.framework.MajoranaNumberSetup)
    (numberCalculation : context.framework.LoopReconnectionCalculation)
    (pfaffianLocalSetup : context.framework.PfaffianLocalSetup)
    (pfaffianCalculation : context.framework.PfaffianCalculation)
    (weakLocalSetup : context.framework.WeakPairingLocalSetup)
    (weakCalculation : context.framework.WeakPairingCalculation)
    (josephsonLocalSetup : context.framework.JosephsonTestLocalSetup)
    (josephsonCalculation : context.framework.JosephsonResponseCalculation)
    (realizationOpen :
      ¬context.framework.physicalRealizationEstablished
        context.framework.wireJunction)
    (faultToleranceOpen :
      ¬context.framework.quantumGateFaultToleranceEstablished
        context.framework.wireJunction) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have specialCertificate :=
    exact_special_point_route_is_semantically_realized context
      specialSetup specialCalculation
  have boundaryCertificate :=
    boundary_phase_route_is_semantically_realized context
      boundarySetup boundaryCalculation
  have finiteDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteChainRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.boundaryPhase]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact boundaryCertificate
  have finiteCertificate :=
    finite_chain_route_is_semantically_realized context
      finiteDependencies finiteLocalSetup finiteCalculation
  have cycleDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds phaseCycleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteChain, .boundaryPhase]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact finiteCertificate
    · exact boundaryCertificate
  have cycleCertificate :=
    phase_cycle_route_is_semantically_realized context
      cycleDependencies cycleLocalSetup cycleCalculation
  have numberCertificate :=
    majorana_number_route_is_semantically_realized context
      numberSetup numberCalculation
  have pfaffianDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds pfaffianRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.majoranaNumber]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact numberCertificate
  have pfaffianCertificate :=
    pfaffian_invariant_route_is_semantically_realized context
      pfaffianDependencies pfaffianLocalSetup pfaffianCalculation
  have weakDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds weakPairingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pfaffianInvariant, .majoranaNumber]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact pfaffianCertificate
    · exact numberCertificate
  have weakCertificate :=
    weak_pairing_criterion_route_is_semantically_realized context
      weakDependencies weakLocalSetup weakCalculation
  have josephsonDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds josephsonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.phaseCycle, .finiteChain, .boundaryPhase]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact cycleCertificate
    · exact finiteCertificate
    · exact boundaryCertificate
  have josephsonCertificate :=
    josephson_test_route_is_semantically_realized context
      josephsonDependencies josephsonLocalSetup josephsonCalculation
        realizationOpen faultToleranceOpen
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.exactSpecialPoint, .boundaryPhase, .finiteChain, .phaseCycle,
        .majoranaNumber, .pfaffianInvariant, .weakPairingCriterion,
        .josephsonTest]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact specialCertificate
    · exact boundaryCertificate
    · exact finiteCertificate
    · exact cycleCertificate
    · exact numberCertificate
    · exact pfaffianCertificate
    · exact weakCertificate
    · exact josephsonCertificate
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized context
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.exactSpecialPoint, .boundaryPhase, .finiteChain, .phaseCycle,
      .majoranaNumber, .pfaffianInvariant, .weakPairingCriterion,
      .josephsonTest, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact specialCertificate
  · exact boundaryCertificate
  · exact finiteCertificate
  · exact cycleCertificate
  · exact numberCertificate
  · exact pfaffianCertificate
  · exact weakCertificate
  · exact josephsonCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (specialSetup : context.framework.ExactSpecialPointSetup)
    (specialCalculation : context.framework.ExactSpecialPointCalculation)
    (boundarySetup : context.framework.BoundaryPhaseSetup)
    (boundaryCalculation : context.framework.BoundaryModeCalculation)
    (finiteLocalSetup : context.framework.FiniteChainLocalSetup)
    (finiteCalculation : context.framework.FiniteSizeTunnelingCalculation)
    (cycleLocalSetup : context.framework.PhaseCycleLocalSetup)
    (cycleCalculation : context.framework.PhaseCycleCalculation)
    (numberSetup : context.framework.MajoranaNumberSetup)
    (numberCalculation : context.framework.LoopReconnectionCalculation)
    (pfaffianLocalSetup : context.framework.PfaffianLocalSetup)
    (pfaffianCalculation : context.framework.PfaffianCalculation)
    (weakLocalSetup : context.framework.WeakPairingLocalSetup)
    (weakCalculation : context.framework.WeakPairingCalculation)
    (josephsonLocalSetup : context.framework.JosephsonTestLocalSetup)
    (josephsonCalculation : context.framework.JosephsonResponseCalculation)
    (realizationOpen :
      ¬context.framework.physicalRealizationEstablished
        context.framework.wireJunction)
    (faultToleranceOpen :
      ¬context.framework.quantumGateFaultToleranceEstablished
        context.framework.wireJunction) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context specialSetup
    specialCalculation boundarySetup boundaryCalculation finiteLocalSetup
      finiteCalculation cycleLocalSetup cycleCalculation numberSetup
        numberCalculation pfaffianLocalSetup pfaffianCalculation
          weakLocalSetup weakCalculation josephsonLocalSetup
            josephsonCalculation realizationOpen faultToleranceOpen

end SemanticContext

end PhysicsLogic.Papers.Kitaev2001
