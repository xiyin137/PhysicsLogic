import PhysicsLogic.Papers.BornCollisions1926
import PhysicsLogic.Papers.BornCollisions1926.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Born 1926

Every source-map atom is interpreted by paper-local collision semantics.
Every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BornCollisions1926

open PhysicsLogic.Logic

structure SemanticContext (T : BornTypes) where
  framework : BornFramework T

namespace SemanticContext

variable {T : BornTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .interpretationTestScope => context.framework.InterpretationTestScope
  | .periodicSetup => context.framework.PeriodicWeightSetup
  | .periodicCalculation => context.framework.PeriodicWeightCalculation
  | .periodicResult => context.framework.EstablishedPeriodicStateFrequencies
  | .continuumSetup => context.framework.ContinuumWeightLocalSetup
  | .continuumCalculation => context.framework.ContinuumWeightCalculation
  | .continuumResult => context.framework.EstablishedContinuumFrequencies
  | .oneDimensionalSetup =>
      context.framework.OneDimensionalChannelLocalSetup
  | .asymptoticCalculation =>
      context.framework.OneDimensionalAsymptoticCalculation
  | .fluxCalculation => context.framework.FluxBalanceCalculation
  | .oneDimensionalResult =>
      context.framework.EstablishedOneDimensionalFluxBalance
  | .directionalSetup => context.framework.DirectionalScatteringLocalSetup
  | .directionalCalculation =>
      context.framework.DirectionalScatteringCalculation
  | .directionalFormula =>
      context.framework.equationNineteenDirectionalFrequencyValueAt
        context.framework.directionalWeight
          context.framework.directionalAmplitude
            context.framework.selectedDirection
  | .directionalResult => context.framework.EstablishedDirectionalScattering
  | .elasticSetup => context.framework.ElasticScatteringLocalSetup
  | .elasticCalculation => context.framework.ElasticScatteringCalculation
  | .elasticResult => context.framework.EstablishedElasticScattering
  | .inelasticSetup => context.framework.InelasticChannelLocalSetup
  | .inelasticCalculation => context.framework.InelasticChannelCalculation
  | .inelasticFormula =>
      context.framework.EquationsNineAndTenInelasticFormulaAt
  | .inelasticResult => context.framework.EstablishedInelasticTransition
  | .thresholdSetup => context.framework.ThresholdLocalSetup
  | .belowFirstThreshold =>
      context.framework.initialEnergyBelowFirstExcitationAt
        context.framework.initialElectronEnergy context.framework.selectedAtom
          context.framework.asymptoticRegime
  | .aboveFirstThreshold =>
      context.framework.energyBetweenFirstAndSecondExcitationsAt
        context.framework.aboveFirstThresholdElectronEnergy
          context.framework.selectedAtom context.framework.asymptoticRegime
  | .thresholdCalculation => context.framework.ThresholdCalculation
  | .thresholdResult => context.framework.EstablishedThresholdStructure
  | .dipoleSetup => context.framework.DipoleAssessmentLocalSetup
  | .dipoleCalculation => context.framework.DipoleAssessmentCalculation
  | .dipoleResult => context.framework.EstablishedDipoleAssessment
  | .evidenceSetup => context.framework.EvidenceLocalSetup
  | .evidenceAssessment => context.framework.EvidenceAssessment
  | .evidenceResult => context.framework.EstablishedQualifiedEvidence
  | .conservationRestrictedChannelScope =>
      context.framework.ConservationRestrictedChannelScope
  | .interpretationSetup =>
      context.framework.ProbabilisticInterpretationLocalSetup
  | .interpretationAssessment =>
      context.framework.PracticalIndeterminismAssessment
  | .interpretationResult =>
      context.framework.EstablishedPracticalIndeterminism
  | .radiationSetup => context.framework.RadiationExtensionSetup
  | .radiationOpen => context.framework.RadiationPredictionProgramOpen
  | .radiationResult => context.framework.EstablishedOpenRadiationExtension
  | .completePaperResult => context.framework.CompletePaperResult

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

theorem interpretation_test_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.InterpretationTestScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpretationTestScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        interpretationTestScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInterpretationTestScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .stateInterpretationTestScope
      .interpretationTestScope .interpretationTestScope
        (by decide) (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interpretationTestScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .interpretationTestScope
    interpretationTestScopeRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem periodic_frequency_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.PeriodicWeightSetup)
    (calculation : context.framework.PeriodicWeightCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicFrequencies := by
  have stepsSound :
      argument.StepsSound context.interpretAtom periodicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePeriodicSetup, .supplyPeriodicCalculation,
        .derivePeriodicResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePeriodicSetup
        .periodicSetup .periodicSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyPeriodicCalculation
        .periodicCalculation .periodicCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePeriodicResult
          [.periodicSetup, .periodicCalculation]
          .periodicResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .periodicSetup
          .periodicSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .periodicCalculation
          .periodicCalculation (by simp) (by rfl)
      exact atomClaim context .periodicResult .periodicResult
        (by rfl)
          (context.framework
            |>.normalized_superposition_weights_define_periodic_state_frequencies
              selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds periodicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .periodicFrequencies periodicRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem continuum_frequency_route_is_semantically_realized
    (context : SemanticContext T)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (setup : context.framework.ContinuumWeightLocalSetup)
    (calculation : context.framework.ContinuumWeightCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuumFrequencies := by
  have stepsSound :
      argument.StepsSound context.interpretAtom continuumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateContinuumSetup, .supplyContinuumCalculation,
        .deriveContinuumResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateContinuumSetup
        .continuumSetup .continuumSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyContinuumCalculation
        .continuumCalculation .continuumCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveContinuumResult
          [.periodicResult, .continuumSetup, .continuumCalculation]
          .continuumResult (by decide) (by decide)
      intro premises
      have periodic :=
        atomOfPremiseIn context premises .periodicResult
          .periodicResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .continuumSetup
          .continuumSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .continuumCalculation
          .continuumCalculation (by simp) (by rfl)
      have composedSetup : context.framework.ContinuumWeightSetup :=
        ⟨periodic, selectedSetup⟩
      exact atomClaim context .continuumResult .continuumResult
        (by rfl)
          (context.framework
            |>.periodic_limit_and_mean_normalization_define_continuum_frequencies
              composedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds continuumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.periodicFrequencies]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ periodicCertificate
  exact certifyRoute context .continuumFrequencies continuumRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem one_dimensional_flux_route_is_semantically_realized
    (context : SemanticContext T)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumFrequencies)
    (setup : context.framework.OneDimensionalChannelLocalSetup)
    (asymptotics : context.framework.OneDimensionalAsymptoticCalculation)
    (flux : context.framework.FluxBalanceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneDimensionalFlux := by
  have stepsSound :
      argument.StepsSound context.interpretAtom oneDimensionalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOneDimensionalSetup, .supplyAsymptoticCalculation,
        .supplyFluxCalculation, .deriveOneDimensionalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateOneDimensionalSetup
        .oneDimensionalSetup .oneDimensionalSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyAsymptoticCalculation
        .asymptoticCalculation .asymptoticCalculation
          (by decide) (by rfl) asymptotics
    · exact certifyPremiseFreeAtomStep context .supplyFluxCalculation
        .fluxCalculation .fluxCalculation
          (by decide) (by rfl) flux
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOneDimensionalResult
          [.continuumResult, .oneDimensionalSetup,
            .asymptoticCalculation, .fluxCalculation]
          .oneDimensionalResult (by decide) (by decide)
      intro premises
      have continuum :=
        atomOfPremiseIn context premises .continuumResult
          .continuumResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .oneDimensionalSetup
          .oneDimensionalSetup (by simp) (by rfl)
      have selectedAsymptotics :=
        atomOfPremiseIn context premises .asymptoticCalculation
          .asymptoticCalculation (by simp) (by rfl)
      have selectedFlux :=
        atomOfPremiseIn context premises .fluxCalculation
          .fluxCalculation (by simp) (by rfl)
      have composedSetup : context.framework.OneDimensionalChannelSetup :=
        ⟨continuum, selectedSetup⟩
      exact atomClaim context .oneDimensionalResult .oneDimensionalResult
        (by rfl)
          (context.framework
            |>.asymptotic_channels_and_flux_conservation_fix_outcome_balance
              composedSetup selectedAsymptotics selectedFlux)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oneDimensionalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.continuumFrequencies, .periodicFrequencies]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact continuumCertificate
    · exact periodicCertificate
  exact certifyRoute context .oneDimensionalFlux oneDimensionalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem directional_scattering_route_is_semantically_realized
    (context : SemanticContext T)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumFrequencies)
    (setup : context.framework.DirectionalScatteringLocalSetup)
    (calculation : context.framework.DirectionalScatteringCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .directionalScattering := by
  have stepsSound :
      argument.StepsSound context.interpretAtom directionalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDirectionalSetup, .supplyDirectionalCalculation,
        .deriveDirectionalFormula, .deriveDirectionalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateDirectionalSetup
        .directionalSetup .directionalSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyDirectionalCalculation
        .directionalCalculation .directionalCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDirectionalFormula
          [.continuumResult, .directionalSetup, .directionalCalculation]
          .directionalFormula (by decide) (by decide)
      intro premises
      have continuum :=
        atomOfPremiseIn context premises .continuumResult
          .continuumResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .directionalSetup
          .directionalSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .directionalCalculation
          .directionalCalculation (by simp) (by rfl)
      have composedSetup : context.framework.DirectionalScatteringSetup :=
        ⟨continuum, selectedSetup⟩
      exact atomClaim context .directionalFormula .directionalFormula
        (by rfl)
          (context.framework
            |>.directional_scattering_calculation_retains_equation_nineteen
              composedSetup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDirectionalResult
          [.continuumResult, .directionalSetup, .directionalCalculation,
            .directionalFormula]
          .directionalResult (by decide) (by decide)
      intro premises
      have continuum :=
        atomOfPremiseIn context premises .continuumResult
          .continuumResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .directionalSetup
          .directionalSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .directionalCalculation
          .directionalCalculation (by simp) (by rfl)
      have selectedFormula :=
        atomOfPremiseIn context premises .directionalFormula
          .directionalFormula (by simp) (by rfl)
      have composedSetup : context.framework.DirectionalScatteringSetup :=
        ⟨continuum, selectedSetup⟩
      exact atomClaim context .directionalResult .directionalResult
        (by rfl)
          (context.framework
            |>.spherical_asymptotics_assign_directional_particle_frequencies
              composedSetup selectedCalculation selectedFormula)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds directionalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.continuumFrequencies, .periodicFrequencies]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact continuumCertificate
    · exact periodicCertificate
  exact certifyRoute context .directionalScattering directionalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem elastic_scattering_route_is_semantically_realized
    (context : SemanticContext T)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumFrequencies)
    (directionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .directionalScattering)
    (setup : context.framework.ElasticScatteringLocalSetup)
    (calculation : context.framework.ElasticScatteringCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .elasticScattering := by
  have stepsSound :
      argument.StepsSound context.interpretAtom elasticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateElasticSetup, .supplyElasticCalculation, .deriveElasticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateElasticSetup
        .elasticSetup .elasticSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyElasticCalculation
        .elasticCalculation .elasticCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveElasticResult
          [.directionalResult, .elasticSetup, .elasticCalculation]
          .elasticResult (by decide) (by decide)
      intro premises
      have directional :=
        atomOfPremiseIn context premises .directionalResult
          .directionalResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .elasticSetup
          .elasticSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .elasticCalculation
          .elasticCalculation (by simp) (by rfl)
      have composedSetup : context.framework.ElasticScatteringSetup :=
        ⟨directional, selectedSetup⟩
      exact atomClaim context .elasticResult .elasticResult
        (by rfl)
          (context.framework
            |>.first_born_asymptotics_assign_elastic_scattering_probability
              composedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds elasticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.directionalScattering, .continuumFrequencies, .periodicFrequencies]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact directionalCertificate
    · exact continuumCertificate
    · exact periodicCertificate
  exact certifyRoute context .elasticScattering elasticRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem inelastic_transition_route_is_semantically_realized
    (context : SemanticContext T)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumFrequencies)
    (directionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .directionalScattering)
    (elasticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .elasticScattering)
    (setup : context.framework.InelasticChannelLocalSetup)
    (calculation : context.framework.InelasticChannelCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .inelasticTransition := by
  have stepsSound :
      argument.StepsSound context.interpretAtom inelasticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInelasticSetup, .supplyInelasticCalculation,
        .deriveInelasticFormula, .deriveInelasticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateInelasticSetup
        .inelasticSetup .inelasticSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyInelasticCalculation
          .inelasticCalculation .inelasticCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveInelasticFormula
          [.elasticResult, .inelasticSetup, .inelasticCalculation]
          .inelasticFormula (by decide) (by decide)
      intro premises
      have elastic :=
        atomOfPremiseIn context premises .elasticResult
          .elasticResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .inelasticSetup
          .inelasticSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .inelasticCalculation
          .inelasticCalculation (by simp) (by rfl)
      have method :=
        context.framework
          |>.established_elastic_scattering_supplies_scattering_method
            elastic
      have composedSetup : context.framework.InelasticChannelSetup :=
        ⟨method, selectedSetup⟩
      exact atomClaim context .inelasticFormula .inelasticFormula
        (by rfl)
          (context.framework
            |>.inelastic_channel_calculation_retains_equations_nine_and_ten
              composedSetup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveInelasticResult
          [.elasticResult, .inelasticSetup, .inelasticCalculation,
            .inelasticFormula]
          .inelasticResult (by decide) (by decide)
      intro premises
      have elastic :=
        atomOfPremiseIn context premises .elasticResult
          .elasticResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .inelasticSetup
          .inelasticSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .inelasticCalculation
          .inelasticCalculation (by simp) (by rfl)
      have selectedFormula :=
        atomOfPremiseIn context premises .inelasticFormula
          .inelasticFormula (by simp) (by rfl)
      have method :=
        context.framework
          |>.established_elastic_scattering_supplies_scattering_method
            elastic
      have composedSetup : context.framework.InelasticChannelSetup :=
        ⟨method, selectedSetup⟩
      exact atomClaim context .inelasticResult .inelasticResult
        (by rfl)
          (context.framework
            |>.matrix_element_channels_assign_energy_shifted_transition_probabilities
              composedSetup selectedCalculation selectedFormula)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds inelasticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.elasticScattering, .directionalScattering,
        .continuumFrequencies, .periodicFrequencies]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact elasticCertificate
    · exact directionalCertificate
    · exact continuumCertificate
    · exact periodicCertificate
  exact certifyRoute context .inelasticTransition inelasticRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem threshold_structure_route_is_semantically_realized
    (context : SemanticContext T)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumFrequencies)
    (directionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .directionalScattering)
    (elasticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .elasticScattering)
    (inelasticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inelasticTransition)
    (setup : context.framework.ThresholdLocalSetup)
    (below : context.framework.initialEnergyBelowFirstExcitationAt
      context.framework.initialElectronEnergy context.framework.selectedAtom
        context.framework.asymptoticRegime)
    (above : context.framework.energyBetweenFirstAndSecondExcitationsAt
      context.framework.aboveFirstThresholdElectronEnergy
        context.framework.selectedAtom context.framework.asymptoticRegime)
    (calculation : context.framework.ThresholdCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thresholdStructure := by
  have stepsSound :
      argument.StepsSound context.interpretAtom thresholdRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThresholdSetup, .stateBelowFirstThreshold,
        .stateAboveFirstThreshold, .supplyThresholdCalculation,
        .deriveThresholdResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateThresholdSetup
        .thresholdSetup .thresholdSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .stateBelowFirstThreshold
        .belowFirstThreshold .belowFirstThreshold
          (by decide) (by rfl) below
    · exact certifyPremiseFreeAtomStep context .stateAboveFirstThreshold
        .aboveFirstThreshold .aboveFirstThreshold
          (by decide) (by rfl) above
    · exact certifyPremiseFreeAtomStep context .supplyThresholdCalculation
        .thresholdCalculation .thresholdCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveThresholdResult
          [.inelasticResult, .thresholdSetup,
            .belowFirstThreshold, .aboveFirstThreshold,
            .thresholdCalculation]
          .thresholdResult (by decide) (by decide)
      intro premises
      have inelastic :=
        atomOfPremiseIn context premises .inelasticResult
          .inelasticResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .thresholdSetup
          .thresholdSetup (by simp) (by rfl)
      have selectedBelow :=
        atomOfPremiseIn context premises .belowFirstThreshold
          .belowFirstThreshold (by simp) (by rfl)
      have selectedAbove :=
        atomOfPremiseIn context premises .aboveFirstThreshold
          .aboveFirstThreshold (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .thresholdCalculation
          .thresholdCalculation (by simp) (by rfl)
      have energy :=
        context.framework
          |>.established_inelastic_transition_supplies_energy_balance
            inelastic
      have composedSetup : context.framework.ThresholdSetup :=
        ⟨energy, selectedSetup⟩
      exact atomClaim context .thresholdResult .thresholdResult
        (by rfl)
          (context.framework
            |>.channel_energy_balance_yields_excitation_thresholds
              composedSetup selectedBelow selectedAbove selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thresholdRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.inelasticTransition, .elasticScattering, .directionalScattering,
        .continuumFrequencies, .periodicFrequencies]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact inelasticCertificate
    · exact elasticCertificate
    · exact directionalCertificate
    · exact continuumCertificate
    · exact periodicCertificate
  exact certifyRoute context .thresholdStructure thresholdRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem dipole_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumFrequencies)
    (directionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .directionalScattering)
    (elasticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .elasticScattering)
    (inelasticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inelasticTransition)
    (setup : context.framework.DipoleAssessmentLocalSetup)
    (calculation : context.framework.DipoleAssessmentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dipoleAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom dipoleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDipoleSetup, .supplyDipoleCalculation, .deriveDipoleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateDipoleSetup
        .dipoleSetup .dipoleSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyDipoleCalculation
        .dipoleCalculation .dipoleCalculation
          (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveDipoleResult
          [.inelasticResult, .dipoleSetup, .dipoleCalculation]
          .dipoleResult (by decide) (by decide)
      intro premises
      have inelastic :=
        atomOfPremiseIn context premises .inelasticResult
          .inelasticResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .dipoleSetup
          .dipoleSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .dipoleCalculation
          .dipoleCalculation (by simp) (by rfl)
      have transitionWeight :=
        context.framework
          |>.established_inelastic_transition_supplies_transition_weight
            inelastic
      have composedSetup : context.framework.DipoleAssessmentSetup :=
        ⟨transitionWeight, selectedSetup⟩
      exact atomClaim context .dipoleResult .dipoleResult
        (by rfl)
          (context.framework
            |>.dipole_approximation_matches_induced_transitions_but_not_elastic_scope
              composedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dipoleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.inelasticTransition, .elasticScattering, .directionalScattering,
        .continuumFrequencies, .periodicFrequencies]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact inelasticCertificate
    · exact elasticCertificate
    · exact directionalCertificate
    · exact continuumCertificate
    · exact periodicCertificate
  exact certifyRoute context .dipoleAssessment dipoleRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem qualified_evidence_route_is_semantically_realized
    (context : SemanticContext T)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumFrequencies)
    (directionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .directionalScattering)
    (setup : context.framework.EvidenceLocalSetup)
    (assessment : context.framework.EvidenceAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedEvidence := by
  have stepsSound :
      argument.StepsSound context.interpretAtom evidenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEvidenceSetup, .supplyEvidenceAssessment, .deriveEvidenceResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateEvidenceSetup
        .evidenceSetup .evidenceSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyEvidenceAssessment
        .evidenceAssessment .evidenceAssessment
          (by decide) (by rfl) assessment
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveEvidenceResult
          [.directionalResult, .evidenceSetup, .evidenceAssessment]
          .evidenceResult (by decide) (by decide)
      intro premises
      have directional :=
        atomOfPremiseIn context premises .directionalResult
          .directionalResult (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .evidenceSetup
          .evidenceSetup (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremiseIn context premises .evidenceAssessment
          .evidenceAssessment (by simp) (by rfl)
      have composedSetup : context.framework.EvidenceSetup :=
        ⟨directional, selectedSetup⟩
      exact atomClaim context .evidenceResult .evidenceResult
        (by rfl)
          (context.framework
            |>.interference_evidence_supports_diffraction_without_testing_formula
              composedSetup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds evidenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.directionalScattering, .continuumFrequencies, .periodicFrequencies]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact directionalCertificate
    · exact continuumCertificate
    · exact periodicCertificate
  exact certifyRoute context .qualifiedEvidence evidenceRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem practical_indeterminism_route_is_semantically_realized
    (context : SemanticContext T)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumFrequencies)
    (directionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .directionalScattering)
    (elasticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .elasticScattering)
    (inelasticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inelasticTransition)
    (conservationScope :
      context.framework.ConservationRestrictedChannelScope)
    (setup : context.framework.ProbabilisticInterpretationLocalSetup)
    (assessment : context.framework.PracticalIndeterminismAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .practicalIndeterminism := by
  have stepsSound :
      argument.StepsSound context.interpretAtom interpretationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConservationRestrictedChannelScope,
        .stateInterpretationSetup, .supplyInterpretationAssessment,
        .deriveInterpretationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateConservationRestrictedChannelScope
        .conservationRestrictedChannelScope
          .conservationRestrictedChannelScope
          (by decide) (by rfl) conservationScope
    · exact certifyPremiseFreeAtomStep context .stateInterpretationSetup
        .interpretationSetup .interpretationSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyInterpretationAssessment
          .interpretationAssessment
          .interpretationAssessment (by decide) (by rfl) assessment
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveInterpretationResult
          [.inelasticResult, .conservationRestrictedChannelScope,
            .interpretationSetup, .interpretationAssessment]
          .interpretationResult (by decide) (by decide)
      intro premises
      have inelastic :=
        atomOfPremiseIn context premises .inelasticResult
          .inelasticResult (by simp) (by rfl)
      have selectedConservationScope :=
        atomOfPremiseIn context premises
          .conservationRestrictedChannelScope
          .conservationRestrictedChannelScope (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .interpretationSetup
          .interpretationSetup (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremiseIn context premises .interpretationAssessment
          .interpretationAssessment (by simp) (by rfl)
      have transitionWeight :=
        context.framework
          |>.established_inelastic_transition_supplies_transition_weight
            inelastic
      have composedSetup :
          context.framework.ProbabilisticInterpretationSetup :=
        ⟨transitionWeight, selectedSetup, selectedConservationScope⟩
      exact atomClaim context .interpretationResult .interpretationResult
        (by rfl)
          (context.framework
            |>.causal_probability_evolution_retains_practical_indeterminism
              composedSetup selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interpretationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.inelasticTransition, .elasticScattering,
        .directionalScattering, .continuumFrequencies,
        .periodicFrequencies]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact inelasticCertificate
    · exact elasticCertificate
    · exact directionalCertificate
    · exact continuumCertificate
    · exact periodicCertificate
  exact certifyRoute context .practicalIndeterminism interpretationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem open_radiation_extension_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RadiationExtensionSetup)
    (openProgram : context.framework.RadiationPredictionProgramOpen) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .openRadiationExtension := by
  have stepsSound :
      argument.StepsSound context.interpretAtom radiationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRadiationSetup, .stateRadiationOpen, .deriveRadiationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRadiationSetup
        .radiationSetup .radiationSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .stateRadiationOpen
        .radiationOpen .radiationOpen (by decide) (by rfl) openProgram
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRadiationResult
          [.radiationSetup, .radiationOpen]
          .radiationResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .radiationSetup
          .radiationSetup (by simp) (by rfl)
      have selectedOpenProgram :=
        atomOfPremiseIn context premises .radiationOpen
          .radiationOpen (by simp) (by rfl)
      exact atomClaim context .radiationResult .radiationResult
        (by rfl)
          (context.framework
            |>.expected_radiation_analogy_does_not_close_unknown_coupling
              selectedSetup selectedOpenProgram)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds radiationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .openRadiationExtension radiationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .interpretationTestScope)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicFrequencies)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumFrequencies)
    (oneDimensionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneDimensionalFlux)
    (directionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .directionalScattering)
    (elasticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .elasticScattering)
    (inelasticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inelasticTransition)
    (thresholdCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thresholdStructure)
    (dipoleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dipoleAssessment)
    (evidenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedEvidence)
    (interpretationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .practicalIndeterminism)
    (radiationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .openRadiationExtension) :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompletePaper]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .assembleCompletePaper
        [.interpretationTestScope, .periodicResult, .continuumResult,
          .oneDimensionalResult,
          .directionalResult, .elasticResult, .inelasticResult,
          .thresholdResult, .dipoleResult, .evidenceResult,
          .interpretationResult, .radiationResult]
        .completePaperResult (by decide) (by decide)
    intro premises
    have testScope :=
      atomOfPremiseIn context premises .interpretationTestScope
        .interpretationTestScope (by simp) (by rfl)
    have periodic :=
      atomOfPremiseIn context premises .periodicResult
        .periodicResult (by simp) (by rfl)
    have continuum :=
      atomOfPremiseIn context premises .continuumResult
        .continuumResult (by simp) (by rfl)
    have oneDimensional :=
      atomOfPremiseIn context premises .oneDimensionalResult
        .oneDimensionalResult (by simp) (by rfl)
    have directional :=
      atomOfPremiseIn context premises .directionalResult
        .directionalResult (by simp) (by rfl)
    have elastic :=
      atomOfPremiseIn context premises .elasticResult
        .elasticResult (by simp) (by rfl)
    have inelastic :=
      atomOfPremiseIn context premises .inelasticResult
        .inelasticResult (by simp) (by rfl)
    have thresholds :=
      atomOfPremiseIn context premises .thresholdResult
        .thresholdResult (by simp) (by rfl)
    have dipole :=
      atomOfPremiseIn context premises .dipoleResult
        .dipoleResult (by simp) (by rfl)
    have evidence :=
      atomOfPremiseIn context premises .evidenceResult
        .evidenceResult (by simp) (by rfl)
    have interpretation :=
      atomOfPremiseIn context premises .interpretationResult
        .interpretationResult (by simp) (by rfl)
    have radiation :=
      atomOfPremiseIn context premises .radiationResult
        .radiationResult (by simp) (by rfl)
    exact atomClaim context .completePaperResult .completePaperResult
      (by rfl)
        (context.framework.paper_conclusions_from_distinct_routes
          testScope periodic continuum oneDimensional directional elastic
            inelastic thresholds dipole evidence interpretation radiation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.interpretationTestScope, .periodicFrequencies,
        .continuumFrequencies, .oneDimensionalFlux,
        .directionalScattering, .elasticScattering, .inelasticTransition,
        .thresholdStructure, .dipoleAssessment, .qualifiedEvidence,
        .practicalIndeterminism, .openRadiationExtension]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact scopeCertificate
    · exact periodicCertificate
    · exact continuumCertificate
    · exact oneDimensionalCertificate
    · exact directionalCertificate
    · exact elasticCertificate
    · exact inelasticCertificate
    · exact thresholdCertificate
    · exact dipoleCertificate
    · exact evidenceCertificate
    · exact interpretationCertificate
    · exact radiationCertificate
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Born route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (testScope : context.framework.InterpretationTestScope)
    (periodicSetup : context.framework.PeriodicWeightSetup)
    (periodicCalculation : context.framework.PeriodicWeightCalculation)
    (continuumSetup : context.framework.ContinuumWeightLocalSetup)
    (continuumCalculation : context.framework.ContinuumWeightCalculation)
    (oneDimensionalSetup : context.framework.OneDimensionalChannelLocalSetup)
    (asymptoticCalculation :
      context.framework.OneDimensionalAsymptoticCalculation)
    (fluxCalculation : context.framework.FluxBalanceCalculation)
    (directionalSetup : context.framework.DirectionalScatteringLocalSetup)
    (directionalCalculation :
      context.framework.DirectionalScatteringCalculation)
    (elasticSetup : context.framework.ElasticScatteringLocalSetup)
    (elasticCalculation : context.framework.ElasticScatteringCalculation)
    (inelasticSetup : context.framework.InelasticChannelLocalSetup)
    (inelasticCalculation : context.framework.InelasticChannelCalculation)
    (thresholdSetup : context.framework.ThresholdLocalSetup)
    (belowFirstThreshold :
      context.framework.initialEnergyBelowFirstExcitationAt
        context.framework.initialElectronEnergy context.framework.selectedAtom
          context.framework.asymptoticRegime)
    (aboveFirstThreshold :
      context.framework.energyBetweenFirstAndSecondExcitationsAt
        context.framework.aboveFirstThresholdElectronEnergy
          context.framework.selectedAtom context.framework.asymptoticRegime)
    (thresholdCalculation : context.framework.ThresholdCalculation)
    (dipoleSetup : context.framework.DipoleAssessmentLocalSetup)
    (dipoleCalculation : context.framework.DipoleAssessmentCalculation)
    (evidenceSetup : context.framework.EvidenceLocalSetup)
    (evidenceAssessment : context.framework.EvidenceAssessment)
    (conservationScope :
      context.framework.ConservationRestrictedChannelScope)
    (interpretationSetup :
      context.framework.ProbabilisticInterpretationLocalSetup)
    (interpretationAssessment :
      context.framework.PracticalIndeterminismAssessment)
    (radiationSetup : context.framework.RadiationExtensionSetup)
    (radiationOpen : context.framework.RadiationPredictionProgramOpen) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have scopeCertificate :=
    interpretation_test_scope_route_is_semantically_realized context testScope
  have periodicCertificate :=
    periodic_frequency_route_is_semantically_realized context periodicSetup
      periodicCalculation
  have continuumCertificate :=
    continuum_frequency_route_is_semantically_realized context
      periodicCertificate continuumSetup continuumCalculation
  have oneDimensionalCertificate :=
    one_dimensional_flux_route_is_semantically_realized context
      periodicCertificate continuumCertificate oneDimensionalSetup
        asymptoticCalculation fluxCalculation
  have directionalCertificate :=
    directional_scattering_route_is_semantically_realized context
      periodicCertificate continuumCertificate directionalSetup
        directionalCalculation
  have elasticCertificate :=
    elastic_scattering_route_is_semantically_realized context
      periodicCertificate continuumCertificate directionalCertificate
        elasticSetup elasticCalculation
  have inelasticCertificate :=
    inelastic_transition_route_is_semantically_realized context
      periodicCertificate continuumCertificate directionalCertificate
        elasticCertificate inelasticSetup inelasticCalculation
  have thresholdCertificate :=
    threshold_structure_route_is_semantically_realized context
      periodicCertificate continuumCertificate directionalCertificate
        elasticCertificate inelasticCertificate thresholdSetup
          belowFirstThreshold aboveFirstThreshold thresholdCalculation
  have dipoleCertificate :=
    dipole_assessment_route_is_semantically_realized context
      periodicCertificate continuumCertificate directionalCertificate
        elasticCertificate inelasticCertificate dipoleSetup
          dipoleCalculation
  have evidenceCertificate :=
    qualified_evidence_route_is_semantically_realized context
      periodicCertificate continuumCertificate directionalCertificate
        evidenceSetup evidenceAssessment
  have interpretationCertificate :=
    practical_indeterminism_route_is_semantically_realized context
      periodicCertificate continuumCertificate directionalCertificate
        elasticCertificate inelasticCertificate conservationScope
          interpretationSetup interpretationAssessment
  have radiationCertificate :=
    open_radiation_extension_route_is_semantically_realized context
      radiationSetup radiationOpen
  have completeCertificate :=
    complete_paper_route_is_semantically_realized context scopeCertificate
      periodicCertificate continuumCertificate oneDimensionalCertificate
        directionalCertificate elasticCertificate inelasticCertificate
          thresholdCertificate dipoleCertificate evidenceCertificate
            interpretationCertificate radiationCertificate
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scopeCertificate
  · exact periodicCertificate
  · exact continuumCertificate
  · exact oneDimensionalCertificate
  · exact directionalCertificate
  · exact elasticCertificate
  · exact inelasticCertificate
  · exact thresholdCertificate
  · exact dipoleCertificate
  · exact evidenceCertificate
  · exact interpretationCertificate
  · exact radiationCertificate
  · exact completeCertificate

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (testScope : context.framework.InterpretationTestScope)
    (periodicSetup : context.framework.PeriodicWeightSetup)
    (periodicCalculation : context.framework.PeriodicWeightCalculation)
    (continuumSetup : context.framework.ContinuumWeightLocalSetup)
    (continuumCalculation : context.framework.ContinuumWeightCalculation)
    (oneDimensionalSetup : context.framework.OneDimensionalChannelLocalSetup)
    (asymptoticCalculation :
      context.framework.OneDimensionalAsymptoticCalculation)
    (fluxCalculation : context.framework.FluxBalanceCalculation)
    (directionalSetup : context.framework.DirectionalScatteringLocalSetup)
    (directionalCalculation :
      context.framework.DirectionalScatteringCalculation)
    (elasticSetup : context.framework.ElasticScatteringLocalSetup)
    (elasticCalculation : context.framework.ElasticScatteringCalculation)
    (inelasticSetup : context.framework.InelasticChannelLocalSetup)
    (inelasticCalculation : context.framework.InelasticChannelCalculation)
    (thresholdSetup : context.framework.ThresholdLocalSetup)
    (belowFirstThreshold :
      context.framework.initialEnergyBelowFirstExcitationAt
        context.framework.initialElectronEnergy context.framework.selectedAtom
          context.framework.asymptoticRegime)
    (aboveFirstThreshold :
      context.framework.energyBetweenFirstAndSecondExcitationsAt
        context.framework.aboveFirstThresholdElectronEnergy
          context.framework.selectedAtom context.framework.asymptoticRegime)
    (thresholdCalculation : context.framework.ThresholdCalculation)
    (dipoleSetup : context.framework.DipoleAssessmentLocalSetup)
    (dipoleCalculation : context.framework.DipoleAssessmentCalculation)
    (evidenceSetup : context.framework.EvidenceLocalSetup)
    (evidenceAssessment : context.framework.EvidenceAssessment)
    (conservationScope :
      context.framework.ConservationRestrictedChannelScope)
    (interpretationSetup :
      context.framework.ProbabilisticInterpretationLocalSetup)
    (interpretationAssessment :
      context.framework.PracticalIndeterminismAssessment)
    (radiationSetup : context.framework.RadiationExtensionSetup)
    (radiationOpen : context.framework.RadiationPredictionProgramOpen) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context testScope periodicSetup
      periodicCalculation continuumSetup continuumCalculation
        oneDimensionalSetup asymptoticCalculation fluxCalculation
          directionalSetup directionalCalculation elasticSetup
            elasticCalculation inelasticSetup inelasticCalculation
              thresholdSetup belowFirstThreshold aboveFirstThreshold
                thresholdCalculation dipoleSetup dipoleCalculation
                  evidenceSetup evidenceAssessment conservationScope
                    interpretationSetup interpretationAssessment
                      radiationSetup radiationOpen
  intro routeId
  cases routeId with
  | interpretationTestScope =>
      exact routesCertified .interpretationTestScope (by native_decide)
  | periodicFrequencies =>
      exact routesCertified .periodicFrequencies (by native_decide)
  | continuumFrequencies =>
      exact routesCertified .continuumFrequencies (by native_decide)
  | oneDimensionalFlux =>
      exact routesCertified .oneDimensionalFlux (by native_decide)
  | directionalScattering =>
      exact routesCertified .directionalScattering (by native_decide)
  | elasticScattering =>
      exact routesCertified .elasticScattering (by native_decide)
  | inelasticTransition =>
      exact routesCertified .inelasticTransition (by native_decide)
  | thresholdStructure =>
      exact routesCertified .thresholdStructure (by native_decide)
  | dipoleAssessment =>
      exact routesCertified .dipoleAssessment (by native_decide)
  | qualifiedEvidence =>
      exact routesCertified .qualifiedEvidence (by native_decide)
  | practicalIndeterminism =>
      exact routesCertified .practicalIndeterminism (by native_decide)
  | openRadiationExtension =>
      exact routesCertified .openRadiationExtension (by native_decide)
  | completePaper =>
      exact routesCertified .completePaper (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.BornCollisions1926
