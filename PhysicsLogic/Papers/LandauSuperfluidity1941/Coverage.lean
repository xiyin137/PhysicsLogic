import PhysicsLogic.Papers.LandauSuperfluidity1941
import PhysicsLogic.Papers.LandauSuperfluidity1941.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Landau 1941

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LandauSuperfluidity1941

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : LandauTypes) where
  framework : HeliumTwoMotionFramework T

namespace SemanticContext

variable {T : LandauTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .quantumLiquidSetup => context.framework.QuantumLiquidSetup
  | .potentialVortexOrderingAssumption =>
      context.framework.PotentialVortexOrderingAssumption
  | .quantumLiquidSpectrumCalculation =>
      context.framework.QuantumLiquidSpectrumCalculation
  | .establishedQuantumLiquidSpectrum =>
      context.framework.EstablishedQuantumLiquidSpectrum
  | .phononRotonDispersionFormulaPackage =>
      context.framework.PhononRotonDispersionFormulaPackageAt
  | .excitationThermodynamicCalculation =>
      context.framework.ExcitationThermodynamicCalculation
  | .establishedExcitationThermodynamics =>
      context.framework.EstablishedExcitationThermodynamics
  | .subthresholdFlowCalculation =>
      context.framework.SubthresholdFlowCalculation
  | .attainedRotonCriticalVelocityMinimum =>
      context.framework.RotonEnergyPerMomentumMinimumAt
        context.framework.rotonClass context.framework.elementarySpectrum
          context.framework.helium context.framework.zeroTemperatureRegime
  | .establishedSubthresholdFlow =>
      context.framework.EstablishedSubthresholdFlow
  | .twoMotionStatisticalCalculation =>
      context.framework.TwoMotionStatisticalCalculation
  | .establishedTwoMotionStatistics =>
      context.framework.EstablishedTwoMotionStatistics
  | .hydrodynamicCalculation =>
      context.framework.HydrodynamicCalculation
  | .establishedHydrodynamics =>
      context.framework.EstablishedHydrodynamics
  | .qualifiedScope => context.framework.QualifiedScope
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

theorem quantum_liquid_spectrum_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.QuantumLiquidSetup)
    (ordering : context.framework.PotentialVortexOrderingAssumption)
    (calculation : context.framework.QuantumLiquidSpectrumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantumLiquidSpectrum := by
  have setupClaim :=
    atomClaim context .spectrumSetup .quantumLiquidSetup (by rfl) setup
  have orderingClaim :=
    atomClaim context .orderingAssumption
      .potentialVortexOrderingAssumption (by rfl) ordering
  have calculationClaim :=
    atomClaim context .spectrumCalculation
      .quantumLiquidSpectrumCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom spectrumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuantumLiquidSetup, .statePotentialVortexOrdering,
        .calculateQuantumLiquidSpectrum, .deriveQuantumLiquidSpectrum,
        .retainSpectrumDispersionFormulas]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateQuantumLiquidSetup
        .spectrumSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .statePotentialVortexOrdering
        .orderingAssumption (by decide) orderingClaim
    · exact certifyPremiseFreeStep context .calculateQuantumLiquidSpectrum
        .spectrumCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveQuantumLiquidSpectrum
        [.spectrumSetup, .orderingAssumption, .spectrumCalculation]
          .spectrumResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.spectrumSetup, .orderingAssumption, .spectrumCalculation]
          premises .spectrumSetup .quantumLiquidSetup
            (by simp) (by rfl)
      have orderingFromPremises := atomOfPremise context
        [.spectrumSetup, .orderingAssumption, .spectrumCalculation]
          premises .orderingAssumption .potentialVortexOrderingAssumption
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.spectrumSetup, .orderingAssumption, .spectrumCalculation]
          premises .spectrumCalculation .quantumLiquidSpectrumCalculation
            (by simp) (by rfl)
      exact atomClaim context .spectrumResult
        .establishedQuantumLiquidSpectrum (by rfl)
        (context.framework
          |>.operator_quantization_and_spectrum_assumptions_establish_quantum_liquid_spectrum
            setupFromPremises orderingFromPremises
              calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainSpectrumDispersionFormulas [.spectrumResult]
          .spectrumFormula (by decide)
      intro premises
      have spectrumFromPremises := atomOfPremise context
        [.spectrumResult] premises .spectrumResult
          .establishedQuantumLiquidSpectrum (by simp) (by rfl)
      exact atomClaim context .spectrumFormula
        .phononRotonDispersionFormulaPackage (by rfl)
        (context.framework
          |>.established_quantum_liquid_spectrum_retains_dispersion_formula_package
            spectrumFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectrumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .quantumLiquidSpectrum spectrumRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem excitation_thermodynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          excitationThermodynamicsRoute))
    (calculation :
      context.framework.ExcitationThermodynamicCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excitationThermodynamics := by
  have calculationClaim :=
    atomClaim context .thermodynamicCalculation
      .excitationThermodynamicCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        excitationThermodynamicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateExcitationThermodynamics,
        .deriveExcitationThermodynamics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateExcitationThermodynamics .thermodynamicCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveExcitationThermodynamics
        [.spectrumResult, .thermodynamicCalculation]
          .thermodynamicResult (by decide)
      intro premises
      have spectrumFromPremises := atomOfPremise context
        [.spectrumResult, .thermodynamicCalculation]
          premises .spectrumResult .establishedQuantumLiquidSpectrum
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.spectrumResult, .thermodynamicCalculation]
          premises .thermodynamicCalculation
            .excitationThermodynamicCalculation (by simp) (by rfl)
      exact atomClaim context .thermodynamicResult
        .establishedExcitationThermodynamics (by rfl)
        (context.framework
          |>.ideal_phonon_roton_gas_establishes_low_temperature_thermodynamics
            spectrumFromPremises calculationFromPremises)
  exact
    certifyRoute context .excitationThermodynamics
      excitationThermodynamicsRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem subthreshold_flow_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds flowRoute))
    (calculation : context.framework.SubthresholdFlowCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .subthresholdFlow := by
  have calculationClaim :=
    atomClaim context .flowCalculation .subthresholdFlowCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom flowRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateSubthresholdFlow, .deriveRotonMinimum,
        .deriveSubthresholdFlow]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateSubthresholdFlow
        .flowCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRotonMinimum
        [.spectrumResult, .flowCalculation] .rotonMinimum
          (by decide)
      intro premises
      have spectrumFromPremises := atomOfPremise context
        [.spectrumResult, .flowCalculation] premises
          .spectrumResult .establishedQuantumLiquidSpectrum
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.spectrumResult, .flowCalculation] premises
          .flowCalculation .subthresholdFlowCalculation
            (by simp) (by rfl)
      exact atomClaim context .rotonMinimum
        .attainedRotonCriticalVelocityMinimum (by rfl)
        (context.framework.selected_wall_setup_derives_attained_roton_minimum
          spectrumFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveSubthresholdFlow
        [.spectrumResult, .flowCalculation, .rotonMinimum] .flowResult
          (by decide)
      intro premises
      have spectrumFromPremises := atomOfPremise context
        [.spectrumResult, .flowCalculation, .rotonMinimum] premises
          .spectrumResult .establishedQuantumLiquidSpectrum
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.spectrumResult, .flowCalculation, .rotonMinimum] premises
          .flowCalculation .subthresholdFlowCalculation
            (by simp) (by rfl)
      have minimumFromPremises := atomOfPremise context
        [.spectrumResult, .flowCalculation, .rotonMinimum] premises
          .rotonMinimum .attainedRotonCriticalVelocityMinimum
            (by simp) (by rfl)
      exact atomClaim context .flowResult .establishedSubthresholdFlow
        (by rfl)
        (context.framework
          |>.phonon_roton_threshold_and_minimum_exclude_selected_wall_dissipation
            spectrumFromPremises calculationFromPremises
              minimumFromPremises)
  exact
    certifyRoute context .subthresholdFlow flowRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem two_motion_statistics_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds statisticsRoute))
    (calculation : context.framework.TwoMotionStatisticalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoMotionStatistics := by
  have calculationClaim :=
    atomClaim context .statisticsCalculation
      .twoMotionStatisticalCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom statisticsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateTwoMotionStatistics, .deriveTwoMotionStatistics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateTwoMotionStatistics
        .statisticsCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTwoMotionStatistics
        [.thermodynamicResult, .statisticsCalculation] .statisticsResult
          (by decide)
      intro premises
      have thermodynamicsFromPremises := atomOfPremise context
        [.thermodynamicResult, .statisticsCalculation]
          premises .thermodynamicResult
            .establishedExcitationThermodynamics (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.thermodynamicResult, .statisticsCalculation]
          premises .statisticsCalculation .twoMotionStatisticalCalculation
            (by simp) (by rfl)
      exact atomClaim context .statisticsResult
        .establishedTwoMotionStatistics (by rfl)
        (context.framework
          |>.rotating_vessel_statistics_establish_two_motion_description
            thermodynamicsFromPremises calculationFromPremises)
  exact
    certifyRoute context .twoMotionStatistics statisticsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem hydrodynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hydrodynamicsRoute))
    (calculation : context.framework.HydrodynamicCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hydrodynamics := by
  have calculationClaim :=
    atomClaim context .hydrodynamicCalculation .hydrodynamicCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom hydrodynamicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateHydrodynamics, .deriveHydrodynamics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateHydrodynamics
        .hydrodynamicCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveHydrodynamics
        [.statisticsResult, .hydrodynamicCalculation]
          .hydrodynamicResult (by decide)
      intro premises
      have statisticsFromPremises := atomOfPremise context
        [.statisticsResult, .hydrodynamicCalculation]
          premises .statisticsResult .establishedTwoMotionStatistics
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.statisticsResult, .hydrodynamicCalculation]
          premises .hydrodynamicCalculation .hydrodynamicCalculation
            (by simp) (by rfl)
      exact atomClaim context .hydrodynamicResult .establishedHydrodynamics
        (by rfl)
        (context.framework
          |>.two_motion_description_yields_landau_hydrodynamics_and_second_sound
            statisticsFromPremises calculationFromPremises)
  exact
    certifyRoute context .hydrodynamics hydrodynamicsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.QualifiedScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope := by
  have scopeClaim :=
    atomClaim context .scope .qualifiedScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .retainQualifiedScope
      .scope (by decide) scopeClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .qualifiedScope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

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
      [.spectrumResult, .thermodynamicResult, .flowResult,
        .statisticsResult, .hydrodynamicResult, .scope]
      .completeResult (by decide)
    intro premises
    have spectrumFromPremises := atomOfPremise context
      [.spectrumResult, .thermodynamicResult, .flowResult,
        .statisticsResult, .hydrodynamicResult, .scope]
        premises .spectrumResult .establishedQuantumLiquidSpectrum
          (by simp) (by rfl)
    have thermodynamicsFromPremises := atomOfPremise context
      [.spectrumResult, .thermodynamicResult, .flowResult,
        .statisticsResult, .hydrodynamicResult, .scope]
        premises .thermodynamicResult
          .establishedExcitationThermodynamics (by simp) (by rfl)
    have flowFromPremises := atomOfPremise context
      [.spectrumResult, .thermodynamicResult, .flowResult,
        .statisticsResult, .hydrodynamicResult, .scope]
        premises .flowResult .establishedSubthresholdFlow
          (by simp) (by rfl)
    have statisticsFromPremises := atomOfPremise context
      [.spectrumResult, .thermodynamicResult, .flowResult,
        .statisticsResult, .hydrodynamicResult, .scope]
        premises .statisticsResult .establishedTwoMotionStatistics
          (by simp) (by rfl)
    have hydrodynamicsFromPremises := atomOfPremise context
      [.spectrumResult, .thermodynamicResult, .flowResult,
        .statisticsResult, .hydrodynamicResult, .scope]
        premises .hydrodynamicResult .establishedHydrodynamics
          (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.spectrumResult, .thermodynamicResult, .flowResult,
        .statisticsResult, .hydrodynamicResult, .scope]
        premises .scope .qualifiedScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_landau_result
          spectrumFromPremises thermodynamicsFromPremises
            flowFromPremises statisticsFromPremises
              hydrodynamicsFromPremises scopeFromPremises)
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.QuantumLiquidSetup)
    (ordering : context.framework.PotentialVortexOrderingAssumption)
    (spectrumCalculation :
      context.framework.QuantumLiquidSpectrumCalculation)
    (thermodynamicCalculation :
      context.framework.ExcitationThermodynamicCalculation)
    (flowCalculation : context.framework.SubthresholdFlowCalculation)
    (statisticsCalculation :
      context.framework.TwoMotionStatisticalCalculation)
    (hydrodynamicCalculation : context.framework.HydrodynamicCalculation)
    (scope : context.framework.QualifiedScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have spectrum :=
    context.quantum_liquid_spectrum_route_is_semantically_realized
      setup ordering spectrumCalculation
  have thermodynamicsDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          excitationThermodynamicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.quantumLiquidSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact spectrum
  have thermodynamics :=
    context.excitation_thermodynamics_route_is_semantically_realized
      thermodynamicsDependencies thermodynamicCalculation
  have flowDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds flowRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.quantumLiquidSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact spectrum
  have flow :=
    context.subthreshold_flow_route_is_semantically_realized
      flowDependencies flowCalculation
  have statisticsDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds statisticsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.excitationThermodynamics, .quantumLiquidSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact thermodynamics
    · exact spectrum
  have statistics :=
    context.two_motion_statistics_route_is_semantically_realized
      statisticsDependencies statisticsCalculation
  have hydrodynamicsDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hydrodynamicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.twoMotionStatistics, .excitationThermodynamics,
        .quantumLiquidSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact statistics
    · exact thermodynamics
    · exact spectrum
  have hydrodynamics :=
    context.hydrodynamics_route_is_semantically_realized
      hydrodynamicsDependencies hydrodynamicCalculation
  have qualifiedScope :=
    context.qualified_scope_route_is_semantically_realized scope
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.quantumLiquidSpectrum, .excitationThermodynamics,
        .subthresholdFlow, .twoMotionStatistics, .hydrodynamics,
        .qualifiedScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact spectrum
    · exact thermodynamics
    · exact flow
    · exact statistics
    · exact hydrodynamics
    · exact qualifiedScope
  have complete :=
    context.complete_scoped_result_route_is_semantically_realized
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.quantumLiquidSpectrum, .excitationThermodynamics,
      .subthresholdFlow, .twoMotionStatistics, .hydrodynamics,
      .qualifiedScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact spectrum
  · exact thermodynamics
  · exact flow
  · exact statistics
  · exact hydrodynamics
  · exact qualifiedScope
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

theorem rotating_statistics_atom_retains_actual_inertia_and_temperature_fractions
    {T : LandauTypes} (context : SemanticContext T)
    (statistics : context.interpretAtom .establishedTwoMotionStatistics) :
    context.framework.originalTwoMotionCounterflowReadout.RetainsRotatingMassFractions :=
  context.framework.rotating_vessel_route_retains_carried_inertia_and_temperature_fractions statistics

theorem hydrodynamic_atom_retains_the_transport_domain
    {T : LandauTypes} (context : SemanticContext T)
    (hydrodynamics : context.interpretAtom .establishedHydrodynamics) :
    context.framework.originalTwoMotionCounterflowReadout.TransportDomainAt :=
  context.framework.hydrodynamic_route_retains_the_transport_domain hydrodynamics

theorem hydrodynamic_atom_supports_arbitrarily_small_constitutive_counterflow
    {T : LandauTypes} (context : SemanticContext T)
    (hydrodynamics : context.interpretAtom .establishedHydrodynamics)
    (bound : Real) (positiveBound : 0 < bound) :
    (context.framework.originalTwoMotionCounterflowReadout.smallCounterflowAt bound).HasZeroMassCounterflowWithNonzeroHeat /\
      |(context.framework.originalTwoMotionCounterflowReadout.smallCounterflowAt bound).normalVelocityValue| < bound /\
        |(context.framework.originalTwoMotionCounterflowReadout.smallCounterflowAt bound).superfluidVelocityValue| < bound :=
  context.framework.hydrodynamic_coefficients_admit_arbitrarily_small_heat_counterflow
    hydrodynamics bound positiveBound

theorem rotating_statistics_atom_retains_distinct_temperature_density_normalizations
    {T : LandauTypes} (context : SemanticContext T)
    (statistics : context.interpretAtom .establishedTwoMotionStatistics) :
    (0 < context.framework.totalDensityValueAt context.framework.helium context.framework.zeroTemperatureRegime /\
      context.framework.densityValueAt context.framework.normalDensity context.framework.helium context.framework.zeroTemperatureRegime /
        context.framework.totalDensityValueAt context.framework.helium context.framework.zeroTemperatureRegime = 0) /\
    (0 < context.framework.totalDensityValueAt context.framework.helium context.framework.lambdaPointRegime /\
      context.framework.densityValueAt context.framework.normalDensity context.framework.helium context.framework.lambdaPointRegime /
        context.framework.totalDensityValueAt context.framework.helium context.framework.lambdaPointRegime = 1) :=
  context.framework.the_temperature_endpoints_use_their_own_positive_total_densities statistics

theorem thermodynamic_atom_retains_the_same_selected_excitation_gas
    (context : SemanticContext T)
    (holds : context.interpretAtom .establishedExcitationThermodynamics) :
    context.framework.SelectedThermalReconstructionAt :=
  holds.2.2.2.2.2

theorem thermodynamic_atom_retains_actual_temperature_families
    (context : SemanticContext T)
    (holds : context.interpretAtom .establishedExcitationThermodynamics) :
    context.framework.selectedThermalReadout.ThermalModelFamiliesAt :=
  (context.framework.thermodynamic_route_retains_original_roton_dispersion_and_heat_capacity holds).2.1.1.2.1

theorem thermodynamic_atom_retains_the_actual_heat_capacity_split
    (context : SemanticContext T)
    (holds : context.interpretAtom .establishedExcitationThermodynamics) :
    context.framework.heatCapacitySplitsIntoPhononAndRotonPartsAt
      context.framework.helium context.framework.lowTemperatureRegime :=
  context.framework.the_selected_thermal_reconstruction_derives_the_actual_heat_split
    (context.thermodynamic_atom_retains_the_same_selected_excitation_gas holds)

theorem thermodynamic_atom_retains_the_literal_heat_exponent_boundary
    (context : SemanticContext T)
    (holds : context.interpretAtom .establishedExcitationThermodynamics) :
    ∀ upperTemperature, 0 < upperTemperature ->
      Not (context.framework.selectedThermalReadout.LiteralQuarticPhononHeatFamilyAt upperTemperature) :=
  (context.framework.thermodynamic_route_retains_original_roton_dispersion_and_heat_capacity holds).2.1.2.2.2

theorem rotating_statistics_atom_retains_actual_normal_density_and_statistics_control
    (context : SemanticContext T)
    (holds : context.interpretAtom .establishedTwoMotionStatistics) :
    context.framework.SelectedControlledNormalDensityResultAt :=
  context.framework.rotating_vessel_route_retains_actual_normal_density_and_statistics_control holds

theorem hydrodynamic_atom_retains_the_same_selected_sound_family
    (context : SemanticContext T) (holds : context.interpretAtom .establishedHydrodynamics) :
    context.framework.SoundReadoutRepresentsSelectedPhysicsAt :=
  context.framework.hydrodynamic_route_retains_the_same_selected_sound_family_and_state holds

theorem hydrodynamic_atom_retains_actual_thermodynamic_derivatives
    (context : SemanticContext T) (holds : context.interpretAtom .establishedHydrodynamics) :
    context.framework.originalTwoSoundHydrodynamicReadout.ThermodynamicCoefficientsAt :=
  context.framework.hydrodynamic_route_retains_actual_thermodynamic_derivatives holds

theorem hydrodynamic_atom_retains_actual_one_sided_sound_limits
    (context : SemanticContext T) (holds : context.interpretAtom .establishedHydrodynamics) :
    context.framework.originalTwoSoundHydrodynamicReadout.HasOriginalZeroTemperatureAndLambdaPointLimits :=
  context.framework.hydrodynamic_route_retains_actual_one_sided_sound_limits holds

theorem hydrodynamic_atom_retains_both_coupled_dispersion_relations
    (context : SemanticContext T) (holds : context.interpretAtom .establishedHydrodynamics) :
    context.framework.originalTwoSoundHydrodynamicReadout.selectedState.characteristic
        (context.framework.originalTwoSoundHydrodynamicReadout.firstSoundSpeedValue ^ 2) = 0 /\
      context.framework.originalTwoSoundHydrodynamicReadout.selectedState.characteristic
        (context.framework.originalTwoSoundHydrodynamicReadout.secondSoundSpeedValue ^ 2) = 0 :=
  context.framework.hydrodynamic_route_derives_both_coupled_dispersion_relations holds

theorem hydrodynamic_atom_uses_the_same_actual_mass_current
    (context : SemanticContext T) (holds : context.interpretAtom .establishedHydrodynamics)
    (mode : SoundPropagation.LongitudinalMode) :
    mode.massCurrentAmplitude context.framework.originalTwoSoundHydrodynamicReadout.selectedState =
      context.framework.linearizedMassCurrentValueAt context.framework.helium context.framework.hydrodynamicRegime
        mode.normalVelocityAmplitude mode.superfluidVelocityAmplitude :=
  context.framework.the_sound_mass_current_is_the_selected_hydrodynamic_current holds mode

theorem microscopic_atom_retains_actual_density_and_velocity_interpretation
    (context : SemanticContext T) (holds : context.interpretAtom .establishedQuantumLiquidSpectrum) :
    context.framework.selectedMicroscopicLiquid.velocity.RegulatedMicroscopicInterpretationAt :=
  context.framework.spectrum_route_retains_the_actual_microscopic_interpretation holds

theorem microscopic_atom_retains_actual_sector_energy_minima
    (context : SemanticContext T) (holds : context.interpretAtom .establishedQuantumLiquidSpectrum) :
    context.framework.selectedMicroscopicLiquid.levels.ActualSectorGroundStatesAt :=
  context.framework.spectrum_route_retains_actual_sector_ground_states holds

theorem microscopic_atom_retains_the_selected_vorticity_state_domain
    (context : SemanticContext T) (holds : context.interpretAtom .establishedQuantumLiquidSpectrum) :
    ¬context.framework.selectedMicroscopicLiquid.dynamics.ArbitrarilyWeakVortexStatesAt
      context.framework.selectedMicroscopicLiquid.vorticityStateScope
        MicroscopicMotion.MicroscopicLiquidData.probeSize :=
  context.framework.spectrum_route_excludes_weak_states_only_in_the_selected_domain holds

theorem microscopic_atom_retains_the_whole_liquid_excitation_energy_reference
    (context : SemanticContext T) (holds : context.interpretAtom .establishedQuantumLiquidSpectrum) :
    context.framework.energyScaleValue context.framework.rotonGap =
      context.framework.selectedMicroscopicLiquid.vortexEnergy -
        context.framework.selectedMicroscopicLiquid.potentialEnergy /\
      0 < context.framework.energyScaleValue context.framework.rotonGap :=
  context.framework.spectrum_route_measures_the_roton_gap_from_the_actual_potential_ground_energy holds

end SemanticContext

end PhysicsLogic.Papers.LandauSuperfluidity1941
