import PhysicsLogic.Papers.Feynman1948
import PhysicsLogic.Papers.Feynman1948.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Feynman 1948

Every source atom is interpreted by a paper-local proposition. Each route is
certified by the corresponding checked theorem rather than by the source-map
metadata.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Feynman1948

open PhysicsLogic.Logic

structure SemanticContext (T : FeynmanTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : FeynmanTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .alternativeSetup => context.framework.AlternativeSuperpositionSetup
  | .coherentAlternativeCalculation =>
      context.framework.CoherentAlternativeCalculation
  | .measuredAlternativeCalculation =>
      context.framework.MeasuredAlternativeCalculation
  | .alternativeRuleDistinction =>
      context.framework.coherentAndMeasuredRulesDistinguishedAt
        context.framework.initialOutcome context.framework.finalOutcome
          context.framework.intermediateMeasurement context.framework.system
  | .alternativeSuperposition =>
      context.framework.EstablishedAlternativeSuperposition
  | .pathSetup => context.framework.PathPostulateSetup
  | .pathSuperpositionCalculation =>
      context.framework.PathSuperpositionCalculation
  | .actionPhasePostulate => context.framework.ActionPhasePostulate
  | .combinedPathAmplitudeCalculation =>
      context.framework.CombinedPathAmplitudeCalculation
  | .pathProbabilityInterpretation =>
      context.framework.PathProbabilityInterpretation
  | .pathAmplitudePostulates =>
      context.framework.EstablishedPathAmplitudePostulates
  | .waveFunctionSetup => context.framework.WaveFunctionSetup
  | .waveFunctionCalculation =>
      context.framework.WaveFunctionFactorizationCalculation
  | .waveFunctionBridge => context.framework.WaveFunctionPredictionBridge
  | .waveFunctionFactorization =>
      context.framework.EstablishedWaveFunctionFactorization
  | .schrodingerSetup => context.framework.SchrodingerEquivalenceSetup
  | .shortTimeCalculation => context.framework.ShortTimeWaveCalculation
  | .schrodingerDerivation => context.framework.SchrodingerDerivation
  | .shortTimeSchrodingerSourceFormula =>
      context.framework.ShortTimeSchrodingerSourceFormulaAt
  | .schrodingerEquivalence =>
      context.framework.EstablishedSchrodingerEquivalence
  | .finiteSmallClassicalSetup =>
      context.framework.FiniteSmallPlanckSetup
  | .finiteSmallStationaryCalculation =>
      context.framework.FiniteSmallPlanckStationaryPhaseCalculation
  | .finiteSmallApproximationBridge =>
      context.framework.FiniteSmallPlanckApproximationBridge
  | .finiteSmallClassicalApproximation =>
      context.framework.EstablishedFiniteSmallPlanckApproximation
  | .classicalSetup => context.framework.ClassicalLimitSetup
  | .classicalStationaryCalculation =>
      context.framework.ClassicalStationaryPhaseCalculation
  | .classicalActionBridge => context.framework.ClassicalActionBridge
  | .classicalLimit => context.framework.EstablishedClassicalLimit
  | .classicalExactnessBridge =>
      context.framework.ClassicalRecoveryExactnessBridge
  | .effectiveClassicalRecovery =>
      context.framework.EffectiveClassicalRecoveryResult
  | .transitionSetup => context.framework.TransitionElementSetup
  | .transitionCalculation => context.framework.TransitionElementCalculation
  | .displacementCalculation =>
      context.framework.DisplacementFunctionalCalculation
  | .transitionDynamics =>
      context.framework.EstablishedTransitionElementDynamics
  | .nonlocalSetup => context.framework.NonlocalActionSetup
  | .nonlocalAssessment => context.framework.NonlocalActionAssessment
  | .nonlocalGeneralization =>
      context.framework.EstablishedNonlocalActionGeneralization
  | .oscillatorSetup => context.framework.OscillatorEliminationSetup
  | .oscillatorCalculation =>
      context.framework.OscillatorEliminationCalculation
  | .electromagneticExtension => context.framework.ElectromagneticExtension
  | .oscillatorElimination =>
      context.framework.EstablishedOscillatorElimination
  | .statisticalSetup => context.framework.StatisticalMechanicsSetup
  | .statisticalDensityMatrixCalculation =>
      context.framework.StatisticalDensityMatrixCalculation
  | .statisticalDensityMatrix =>
      context.framework.EstablishedStatisticalDensityMatrix
  | .unspecifiedFinalStateCalculation =>
      context.framework.UnspecifiedFinalOscillatorStateCalculation
  | .statisticalMechanicsResult =>
      context.framework.EstablishedStatisticalMechanics
  | .formalEquationSetup =>
      context.framework.FormalEquationExtensionSetup
  | .spinFormalExtensionCalculation =>
      context.framework.SpinFormalExtensionCalculation
  | .relativisticFormalExtensionCalculation =>
      context.framework.RelativisticFormalExtensionCalculation
  | .formalEquationExtensions =>
      context.framework.EstablishedFormalEquationExtensions
  | .scopeSetup => context.framework.ScopeAssessmentSetup
  | .scopeAssessment => context.framework.ScopeAssessment
  | .scopeResult => context.framework.EstablishedScopeAssessment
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

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context : SemanticContext T)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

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

theorem alternative_superposition_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AlternativeSuperpositionSetup)
    (coherent : context.framework.CoherentAlternativeCalculation)
    (measured : context.framework.MeasuredAlternativeCalculation)
    (distinction :
      context.framework.coherentAndMeasuredRulesDistinguishedAt
        context.framework.initialOutcome context.framework.finalOutcome
          context.framework.intermediateMeasurement context.framework.system) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .alternativeSuperposition := by
  have setupClaim := atomClaim context .alternativeSetup .alternativeSetup
    (by rfl) setup
  have coherentClaim := atomClaim context .coherentCalculation
    .coherentAlternativeCalculation (by rfl) coherent
  have measuredClaim := atomClaim context .measuredCalculation
    .measuredAlternativeCalculation (by rfl) measured
  have distinctionClaim := atomClaim context .ruleDistinction
    .alternativeRuleDistinction (by rfl) distinction
  have stepsSound :
      argument.StepsSound context.interpretAtom alternativeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAlternativeSetup, .supplyCoherentCalculation,
        .supplyMeasuredCalculation, .stateRuleDistinction,
        .deriveAlternativeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAlternativeSetup
        .alternativeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCoherentCalculation
        .coherentCalculation (by decide) coherentClaim
    · exact certifyPremiseFreeStep context .supplyMeasuredCalculation
        .measuredCalculation (by decide) measuredClaim
    · exact certifyPremiseFreeStep context .stateRuleDistinction
        .ruleDistinction (by decide) distinctionClaim
    · apply certifyPremiseAwareAtomStep context .deriveAlternativeResult
        [.alternativeSetup, .coherentCalculation, .measuredCalculation,
          .ruleDistinction]
        .alternativeResult .alternativeSuperposition (by decide) (by rfl)
      intro premises
      have setupFromPremises :=
        atomOfPremiseIn context premises .alternativeSetup
          .alternativeSetup (by simp) (by rfl)
      have coherentFromPremises :=
        atomOfPremiseIn context premises .coherentCalculation
          .coherentAlternativeCalculation
            (by simp) (by rfl)
      have measuredFromPremises :=
        atomOfPremiseIn context premises .measuredCalculation
          .measuredAlternativeCalculation
            (by simp) (by rfl)
      have distinctionFromPremises :=
        atomOfPremiseIn context premises .ruleDistinction
          .alternativeRuleDistinction
            (by simp) (by rfl)
      exact context.framework
        |>.measurement_choice_distinguishes_probability_and_amplitude_sums
          setupFromPremises coherentFromPremises measuredFromPremises
            distinctionFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds alternativeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .alternativeSuperposition alternativeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem path_amplitude_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (setup : context.framework.PathPostulateSetup)
    (superposition : context.framework.PathSuperpositionCalculation)
    (phase : context.framework.ActionPhasePostulate)
    (combination : context.framework.CombinedPathAmplitudeCalculation)
    (interpretation : context.framework.PathProbabilityInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pathAmplitudePostulates := by
  have setupClaim := atomClaim context .pathSetup .pathSetup (by rfl) setup
  have superpositionClaim := atomClaim context .pathSuperposition
    .pathSuperpositionCalculation (by rfl) superposition
  have phaseClaim := atomClaim context .actionPhase .actionPhasePostulate
    (by rfl) phase
  have combinationClaim := atomClaim context .combinedPathAmplitude
    .combinedPathAmplitudeCalculation (by rfl) combination
  have interpretationClaim := atomClaim context .pathInterpretation
    .pathProbabilityInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom pathRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePathSetup, .supplyPathSuperposition, .stateActionPhasePostulate,
        .supplyPathInterpretation, .supplyCombinedPathAmplitude,
        .derivePathResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePathSetup
        .pathSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPathSuperposition
        .pathSuperposition (by decide) superpositionClaim
    · exact certifyPremiseFreeStep context .stateActionPhasePostulate
        .actionPhase (by decide) phaseClaim
    · exact certifyPremiseFreeStep context .supplyPathInterpretation
        .pathInterpretation (by decide) interpretationClaim
    · exact certifyPremiseFreeStep context .supplyCombinedPathAmplitude
        .combinedPathAmplitude (by decide) combinationClaim
    · apply certifyPremiseAwareAtomStep context .derivePathResult
        [.alternativeResult, .pathSetup, .pathSuperposition, .actionPhase,
          .pathInterpretation, .combinedPathAmplitude]
        .pathResult .pathAmplitudePostulates (by decide) (by rfl)
      intro premises
      have alternativesFromPremises :=
        atomOfPremiseIn context premises .alternativeResult
          .alternativeSuperposition
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .pathSetup .pathSetup
          (by simp) (by rfl)
      have superpositionFromPremises :=
        atomOfPremiseIn context premises .pathSuperposition
          .pathSuperpositionCalculation
            (by simp) (by rfl)
      have phaseFromPremises :=
        atomOfPremiseIn context premises .actionPhase .actionPhasePostulate
          (by simp) (by rfl)
      have combinationFromPremises :=
        atomOfPremiseIn context premises .combinedPathAmplitude
          .combinedPathAmplitudeCalculation
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremiseIn context premises .pathInterpretation
          .pathProbabilityInterpretation
            (by simp) (by rfl)
      exact context.framework
        |>.two_postulates_establish_path_region_probability_amplitude
          alternativesFromPremises setupFromPremises superpositionFromPremises
            phaseFromPremises combinationFromPremises interpretationFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds pathRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact alternativeCertificate
  exact certifyRoute context .pathAmplitudePostulates pathRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem wave_function_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (setup : context.framework.WaveFunctionSetup)
    (calculation : context.framework.WaveFunctionFactorizationCalculation)
    (bridge : context.framework.WaveFunctionPredictionBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .waveFunctionFactorization := by
  have setupClaim := atomClaim context .waveSetup .waveFunctionSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .waveCalculation
    .waveFunctionCalculation (by rfl) calculation
  have bridgeClaim := atomClaim context .waveBridge .waveFunctionBridge
    (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom waveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWaveSetup, .supplyWaveCalculation, .supplyWaveBridge,
        .deriveWaveResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateWaveSetup
        .waveSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyWaveCalculation
        .waveCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyWaveBridge
        .waveBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareAtomStep context .deriveWaveResult
        [.pathResult, .waveSetup, .waveCalculation, .waveBridge]
        .waveResult .waveFunctionFactorization (by decide) (by rfl)
      intro premises
      have pathsFromPremises :=
        atomOfPremiseIn context premises .pathResult
          .pathAmplitudePostulates (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .waveSetup .waveFunctionSetup
          (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremiseIn context premises .waveCalculation
          .waveFunctionCalculation
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremiseIn context premises .waveBridge .waveFunctionBridge
          (by simp) (by rfl)
      exact context.framework
        |>.additive_action_factorization_defines_predictive_wave_function
          pathsFromPremises setupFromPremises calculationFromPremises
            bridgeFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds waveRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pathAmplitudePostulates, .alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact pathCertificate
    · exact alternativeCertificate
  exact certifyRoute context .waveFunctionFactorization waveRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem schrodinger_equivalence_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (waveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .waveFunctionFactorization)
    (setup : context.framework.SchrodingerEquivalenceSetup)
    (calculation : context.framework.ShortTimeWaveCalculation)
    (derivation : context.framework.SchrodingerDerivation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .schrodingerEquivalence := by
  have setupClaim := atomClaim context .schrodingerSetup .schrodingerSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .shortTimeCalculation
    .shortTimeCalculation (by rfl) calculation
  have derivationClaim := atomClaim context .schrodingerDerivation
    .schrodingerDerivation (by rfl) derivation
  have stepsSound :
      argument.StepsSound context.interpretAtom schrodingerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSchrodingerSetup, .supplyShortTimeCalculation,
        .supplySchrodingerDerivation, .retainSchrodingerSourceFormula,
        .deriveSchrodingerResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSchrodingerSetup
        .schrodingerSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyShortTimeCalculation
        .shortTimeCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplySchrodingerDerivation
        .schrodingerDerivation (by decide) derivationClaim
    · apply certifyPremiseAwareAtomStep context
        .retainSchrodingerSourceFormula
        [.waveResult, .schrodingerSetup, .shortTimeCalculation,
          .schrodingerDerivation]
        .schrodingerSourceFormula .shortTimeSchrodingerSourceFormula
          (by decide) (by rfl)
      intro premises
      have waveFromPremises :=
        atomOfPremiseIn context premises .waveResult
          .waveFunctionFactorization
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .schrodingerSetup
          .schrodingerSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremiseIn context premises .shortTimeCalculation
          .shortTimeCalculation
            (by simp) (by rfl)
      have derivationFromPremises :=
        atomOfPremiseIn context premises .schrodingerDerivation
          .schrodingerDerivation
            (by simp) (by rfl)
      exact context.framework
        |>.controlled_short_time_expansion_retains_source_formulas
          waveFromPremises setupFromPremises calculationFromPremises
            derivationFromPremises
    · apply certifyPremiseAwareAtomStep context .deriveSchrodingerResult
        [.waveResult, .schrodingerSetup, .shortTimeCalculation,
          .schrodingerDerivation]
        .schrodingerResult .schrodingerEquivalence (by decide) (by rfl)
      intro premises
      have waveFromPremises :=
        atomOfPremiseIn context premises .waveResult
          .waveFunctionFactorization
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .schrodingerSetup
          .schrodingerSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremiseIn context premises .shortTimeCalculation
          .shortTimeCalculation
            (by simp) (by rfl)
      have derivationFromPremises :=
        atomOfPremiseIn context premises .schrodingerDerivation
          .schrodingerDerivation
            (by simp) (by rfl)
      exact context.framework
        |>.controlled_short_time_expansion_derives_schrodinger_equation
          waveFromPremises setupFromPremises calculationFromPremises
            derivationFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds schrodingerRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.waveFunctionFactorization, .pathAmplitudePostulates,
        .alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact waveCertificate
    · exact pathCertificate
    · exact alternativeCertificate
  exact certifyRoute context .schrodingerEquivalence
    schrodingerRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem schrodinger_equivalence_route_exposes_source_formula
    (context : SemanticContext T)
    (wave : context.framework.EstablishedWaveFunctionFactorization)
    (setup : context.framework.SchrodingerEquivalenceSetup)
    (calculation : context.framework.ShortTimeWaveCalculation)
    (derivation : context.framework.SchrodingerDerivation) :
    context.interpretAtom .shortTimeSchrodingerSourceFormula :=
  context.framework
    |>.controlled_short_time_expansion_retains_source_formulas
      wave setup calculation derivation

theorem finite_small_classical_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (setup : context.framework.FiniteSmallPlanckSetup)
    (calculation :
      context.framework.FiniteSmallPlanckStationaryPhaseCalculation)
    (bridge : context.framework.FiniteSmallPlanckApproximationBridge)
    (exactnessBridge : context.framework.ClassicalRecoveryExactnessBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteSmallClassicalApproximation := by
  have setupClaim := atomClaim context .finiteSmallClassicalSetup
    .finiteSmallClassicalSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .finiteSmallClassicalCalculation
    .finiteSmallStationaryCalculation (by rfl) calculation
  have bridgeClaim := atomClaim context .finiteSmallClassicalBridge
    .finiteSmallApproximationBridge (by rfl) bridge
  have exactnessBridgeClaim :=
    atomClaim context .classicalExactnessBridge .classicalExactnessBridge
      (by rfl) exactnessBridge
  have stepsSound :
      argument.StepsSound
        context.interpretAtom finiteSmallClassicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteSmallClassicalSetup,
        .supplyFiniteSmallClassicalCalculation,
        .supplyFiniteSmallClassicalBridge,
        .deriveFiniteSmallClassicalResult,
        .supplyClassicalExactnessBridge, .deriveEffectiveClassicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFiniteSmallClassicalSetup
        .finiteSmallClassicalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyFiniteSmallClassicalCalculation
        .finiteSmallClassicalCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .supplyFiniteSmallClassicalBridge
        .finiteSmallClassicalBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveFiniteSmallClassicalResult
        [.pathResult, .finiteSmallClassicalSetup,
          .finiteSmallClassicalCalculation, .finiteSmallClassicalBridge]
        .finiteSmallClassicalResult .finiteSmallClassicalApproximation
          (by decide) (by rfl)
      intro premises
      have pathsFromPremises :=
        atomOfPremiseIn context premises .pathResult
          .pathAmplitudePostulates (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .finiteSmallClassicalSetup
          .finiteSmallClassicalSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremiseIn context premises .finiteSmallClassicalCalculation
          .finiteSmallStationaryCalculation (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremiseIn context premises .finiteSmallClassicalBridge
          .finiteSmallApproximationBridge (by simp) (by rfl)
      exact context.framework
        |>.finite_small_planck_stationary_phase_selects_approximate_classical_path
          pathsFromPremises setupFromPremises calculationFromPremises
            bridgeFromPremises
    · exact certifyPremiseFreeStep context .supplyClassicalExactnessBridge
        .classicalExactnessBridge (by decide) exactnessBridgeClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveEffectiveClassicalResult
        [.finiteSmallClassicalResult, .classicalExactnessBridge]
        .effectiveClassicalResult .effectiveClassicalRecovery
          (by decide) (by rfl)
      intro premises
      have finiteSmallFromPremises :=
        atomOfPremiseIn context premises .finiteSmallClassicalResult
          .finiteSmallClassicalApproximation (by simp) (by rfl)
      have exactnessFromPremises :=
        atomOfPremiseIn context premises .classicalExactnessBridge
          .classicalExactnessBridge
            (by simp) (by rfl)
      exact context.framework
        |>.stationary_phase_realizes_effective_but_not_exact_classical_recovery
          finiteSmallFromPremises exactnessFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteSmallClassicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pathAmplitudePostulates, .alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact pathCertificate
    · exact alternativeCertificate
  exact certifyRoute context .finiteSmallClassicalApproximation
    finiteSmallClassicalRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem classical_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (setup : context.framework.ClassicalLimitSetup)
    (calculation : context.framework.ClassicalStationaryPhaseCalculation)
    (bridge : context.framework.ClassicalActionBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalLimit := by
  have setupClaim := atomClaim context .classicalSetup .classicalSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .classicalCalculation
    .classicalStationaryCalculation (by rfl) calculation
  have bridgeClaim := atomClaim context .classicalBridge
    .classicalActionBridge (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom classicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateClassicalSetup, .supplyClassicalCalculation,
        .supplyClassicalBridge, .deriveClassicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateClassicalSetup
        .classicalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyClassicalCalculation
        .classicalCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyClassicalBridge
        .classicalBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareAtomStep context .deriveClassicalResult
        [.pathResult, .classicalSetup, .classicalCalculation,
          .classicalBridge]
        .classicalResult .classicalLimit (by decide) (by rfl)
      intro premises
      have pathsFromPremises :=
        atomOfPremiseIn context premises .pathResult
          .pathAmplitudePostulates (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .classicalSetup .classicalSetup
          (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremiseIn context premises .classicalCalculation
          .classicalStationaryCalculation
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremiseIn context premises .classicalBridge
          .classicalActionBridge
            (by simp) (by rfl)
      exact context.framework.stationary_path_phase_recovers_classical_equations
        pathsFromPremises setupFromPremises calculationFromPremises
          bridgeFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds classicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pathAmplitudePostulates, .alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact pathCertificate
    · exact alternativeCertificate
  exact certifyRoute context .classicalLimit classicalRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem transition_element_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (setup : context.framework.TransitionElementSetup)
    (calculation : context.framework.TransitionElementCalculation)
    (displacements : context.framework.DisplacementFunctionalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transitionElementDynamics := by
  have setupClaim := atomClaim context .transitionSetup .transitionSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .transitionCalculation
    .transitionCalculation (by rfl) calculation
  have displacementClaim := atomClaim context .displacementCalculation
    .displacementCalculation (by rfl) displacements
  have stepsSound :
      argument.StepsSound context.interpretAtom transitionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTransitionSetup, .supplyTransitionCalculation,
        .supplyDisplacementCalculation, .deriveTransitionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTransitionSetup
        .transitionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTransitionCalculation
        .transitionCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyDisplacementCalculation
        .displacementCalculation (by decide) displacementClaim
    · apply certifyPremiseAwareAtomStep context .deriveTransitionResult
        [.pathResult, .transitionSetup, .transitionCalculation,
          .displacementCalculation]
        .transitionResult .transitionDynamics (by decide) (by rfl)
      intro premises
      have pathsFromPremises :=
        atomOfPremiseIn context premises .pathResult
          .pathAmplitudePostulates (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .transitionSetup .transitionSetup
          (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremiseIn context premises .transitionCalculation
          .transitionCalculation
            (by simp) (by rfl)
      have displacementsFromPremises :=
        atomOfPremiseIn context premises .displacementCalculation
          .displacementCalculation
            (by simp) (by rfl)
      exact context.framework.action_variation_yields_transition_element_dynamics
        pathsFromPremises setupFromPremises calculationFromPremises
          displacementsFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transitionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pathAmplitudePostulates, .alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact pathCertificate
    · exact alternativeCertificate
  exact certifyRoute context .transitionElementDynamics
    transitionRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem nonlocal_action_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (setup : context.framework.NonlocalActionSetup)
    (assessment : context.framework.NonlocalActionAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonlocalActionGeneralization := by
  have setupClaim := atomClaim context .nonlocalSetup .nonlocalSetup
    (by rfl) setup
  have assessmentClaim := atomClaim context .nonlocalAssessment
    .nonlocalAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom nonlocalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNonlocalSetup, .supplyNonlocalAssessment, .deriveNonlocalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNonlocalSetup
        .nonlocalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNonlocalAssessment
        .nonlocalAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareAtomStep context .deriveNonlocalResult
        [.pathResult, .nonlocalSetup, .nonlocalAssessment]
        .nonlocalResult .nonlocalGeneralization (by decide) (by rfl)
      intro premises
      have pathsFromPremises :=
        atomOfPremiseIn context premises .pathResult
          .pathAmplitudePostulates (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .nonlocalSetup .nonlocalSetup
          (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremiseIn context premises .nonlocalAssessment
          .nonlocalAssessment
            (by simp) (by rfl)
      exact context.framework
        |>.nonadditive_action_retains_transition_amplitude_without_wave_function
          pathsFromPremises setupFromPremises assessmentFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds nonlocalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pathAmplitudePostulates, .alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact pathCertificate
    · exact alternativeCertificate
  exact certifyRoute context .nonlocalActionGeneralization
    nonlocalRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem oscillator_elimination_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (nonlocalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonlocalActionGeneralization)
    (setup : context.framework.OscillatorEliminationSetup)
    (calculation : context.framework.OscillatorEliminationCalculation)
    (extension : context.framework.ElectromagneticExtension) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oscillatorElimination := by
  have setupClaim := atomClaim context .oscillatorSetup .oscillatorSetup
    (by rfl) setup
  have calculationClaim := atomClaim context .oscillatorCalculation
    .oscillatorCalculation (by rfl) calculation
  have extensionClaim := atomClaim context .electromagneticExtension
    .electromagneticExtension (by rfl) extension
  have stepsSound :
      argument.StepsSound context.interpretAtom oscillatorRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOscillatorSetup, .supplyOscillatorCalculation,
        .supplyElectromagneticExtension, .deriveOscillatorResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateOscillatorSetup
        .oscillatorSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyOscillatorCalculation
        .oscillatorCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyElectromagneticExtension
        .electromagneticExtension (by decide) extensionClaim
    · apply certifyPremiseAwareAtomStep context .deriveOscillatorResult
        [.nonlocalResult, .oscillatorSetup, .oscillatorCalculation,
          .electromagneticExtension]
        .oscillatorResult .oscillatorElimination (by decide) (by rfl)
      intro premises
      have nonlocalFromPremises :=
        atomOfPremiseIn context premises .nonlocalResult
          .nonlocalGeneralization
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .oscillatorSetup .oscillatorSetup
          (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremiseIn context premises .oscillatorCalculation
          .oscillatorCalculation
            (by simp) (by rfl)
      have extensionFromPremises :=
        atomOfPremiseIn context premises .electromagneticExtension
          .electromagneticExtension
            (by simp) (by rfl)
      exact context.framework.gaussian_integration_eliminates_oscillator_coordinates
        nonlocalFromPremises setupFromPremises calculationFromPremises
          extensionFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oscillatorRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nonlocalActionGeneralization, .pathAmplitudePostulates,
        .alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact nonlocalCertificate
    · exact pathCertificate
    · exact alternativeCertificate
  exact certifyRoute context .oscillatorElimination oscillatorRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem statistical_mechanics_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (transitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transitionElementDynamics)
    (nonlocalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonlocalActionGeneralization)
    (oscillatorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oscillatorElimination)
    (setup : context.framework.StatisticalMechanicsSetup)
    (densityCalculation :
      context.framework.StatisticalDensityMatrixCalculation)
    (finalStateCalculation :
      context.framework.UnspecifiedFinalOscillatorStateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .statisticalMechanics := by
  have setupClaim :=
    atomClaim context .statisticalSetup .statisticalSetup
      (by rfl) setup
  have densityCalculationClaim :=
    atomClaim context .statisticalDensityMatrixCalculation
      .statisticalDensityMatrixCalculation (by rfl) densityCalculation
  have finalStateCalculationClaim :=
    atomClaim context .unspecifiedFinalStateCalculation
      .unspecifiedFinalStateCalculation (by rfl) finalStateCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom statisticalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStatisticalSetup,
        .supplyStatisticalDensityMatrixCalculation,
        .deriveStatisticalDensityMatrix,
        .supplyUnspecifiedFinalStateCalculation,
        .deriveStatisticalMechanicsResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStatisticalSetup
        .statisticalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyStatisticalDensityMatrixCalculation
        .statisticalDensityMatrixCalculation
          (by decide) densityCalculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveStatisticalDensityMatrix
        [.transitionResult, .statisticalSetup,
          .statisticalDensityMatrixCalculation]
        .statisticalDensityMatrix .statisticalDensityMatrix
          (by decide) (by rfl)
      intro premises
      have transitionFromPremises :=
        atomOfPremiseIn context premises .transitionResult
          .transitionDynamics (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .statisticalSetup
          .statisticalSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremiseIn context premises
          .statisticalDensityMatrixCalculation
          .statisticalDensityMatrixCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.squared_transition_element_yields_two_history_density_matrix
            transitionFromPremises setupFromPremises
              calculationFromPremises
    · exact certifyPremiseFreeStep context
        .supplyUnspecifiedFinalStateCalculation
        .unspecifiedFinalStateCalculation
          (by decide) finalStateCalculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveStatisticalMechanicsResult
        [.oscillatorResult, .statisticalDensityMatrix,
          .unspecifiedFinalStateCalculation]
        .statisticalResult .statisticalMechanicsResult
          (by decide) (by rfl)
      intro premises
      have oscillatorsFromPremises :=
        atomOfPremiseIn context premises .oscillatorResult
          .oscillatorElimination (by simp) (by rfl)
      have densityMatrixFromPremises :=
        atomOfPremiseIn context premises .statisticalDensityMatrix
          .statisticalDensityMatrix (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremiseIn context premises
          .unspecifiedFinalStateCalculation
          .unspecifiedFinalStateCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.unspecified_final_oscillator_state_uses_density_matrix_sum
            oscillatorsFromPremises densityMatrixFromPremises
              calculationFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds statisticalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.transitionElementDynamics, .oscillatorElimination,
        .pathAmplitudePostulates, .nonlocalActionGeneralization,
        .alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact transitionCertificate
    · exact oscillatorCertificate
    · exact pathCertificate
    · exact nonlocalCertificate
    · exact alternativeCertificate
  exact certifyRoute context .statisticalMechanics statisticalRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem formal_equation_extensions_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (setup : context.framework.FormalEquationExtensionSetup)
    (spinCalculation :
      context.framework.SpinFormalExtensionCalculation)
    (relativisticCalculation :
      context.framework.RelativisticFormalExtensionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .formalEquationExtensions := by
  have setupClaim :=
    atomClaim context .formalEquationSetup .formalEquationSetup
      (by rfl) setup
  have spinCalculationClaim :=
    atomClaim context .spinFormalExtensionCalculation
      .spinFormalExtensionCalculation (by rfl) spinCalculation
  have relativisticCalculationClaim :=
    atomClaim context .relativisticFormalExtensionCalculation
      .relativisticFormalExtensionCalculation
        (by rfl) relativisticCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        formalEquationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFormalEquationSetup,
        .supplySpinFormalExtensionCalculation,
        .supplyRelativisticFormalExtensionCalculation,
        .deriveFormalEquationExtensions]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFormalEquationSetup
        .formalEquationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplySpinFormalExtensionCalculation
        .spinFormalExtensionCalculation
          (by decide) spinCalculationClaim
    · exact certifyPremiseFreeStep context
        .supplyRelativisticFormalExtensionCalculation
        .relativisticFormalExtensionCalculation
          (by decide) relativisticCalculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveFormalEquationExtensions
        [.pathResult, .formalEquationSetup,
          .spinFormalExtensionCalculation,
          .relativisticFormalExtensionCalculation]
        .formalEquationResult .formalEquationExtensions
          (by decide) (by rfl)
      intro premises
      have pathsFromPremises :=
        atomOfPremiseIn context premises .pathResult
          .pathAmplitudePostulates (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremiseIn context premises .formalEquationSetup
          .formalEquationSetup (by simp) (by rfl)
      have spinFromPremises :=
        atomOfPremiseIn context premises
          .spinFormalExtensionCalculation
          .spinFormalExtensionCalculation (by simp) (by rfl)
      have relativisticFromPremises :=
        atomOfPremiseIn context premises
          .relativisticFormalExtensionCalculation
          .relativisticFormalExtensionCalculation (by simp) (by rfl)
      exact
        context.framework
          |>.path_formalism_yields_formal_pauli_and_relativistic_equations
            pathsFromPremises setupFromPremises spinFromPremises
              relativisticFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds formalEquationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pathAmplitudePostulates, .alternativeSuperposition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact pathCertificate
    · exact alternativeCertificate
  exact certifyRoute context .formalEquationExtensions formalEquationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ScopeAssessmentSetup)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment := by
  have setupClaim := atomClaim context .scopeSetup .scopeSetup (by rfl) setup
  have assessmentClaim := atomClaim context .scopeAssessment .scopeAssessment
    (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .supplyScopeAssessment, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeSetup
        .scopeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareAtomStep context .deriveScopeResult
        [.scopeSetup, .scopeAssessment] .scopeResult .scopeResult
          (by decide) (by rfl)
      intro premises
      have setupFromPremises :=
        atomOfPremiseIn context premises .scopeSetup .scopeSetup
          (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremiseIn context premises .scopeAssessment .scopeAssessment
          (by simp) (by rfl)
      exact context.framework.stated_limitations_bound_the_formulation
        setupFromPremises assessmentFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .scopeAssessment scopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (alternativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .alternativeSuperposition)
    (pathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pathAmplitudePostulates)
    (waveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .waveFunctionFactorization)
    (schrodingerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .schrodingerEquivalence)
    (finiteSmallCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteSmallClassicalApproximation)
    (classicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .classicalLimit)
    (transitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transitionElementDynamics)
    (nonlocalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonlocalActionGeneralization)
    (oscillatorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oscillatorElimination)
    (statisticalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .statisticalMechanics)
    (formalEquationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .formalEquationExtensions)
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
    apply certifyPremiseAwareAtomStep context .combineCompleteResult
      [.alternativeResult, .pathResult, .waveResult, .schrodingerResult,
        .finiteSmallClassicalResult, .classicalResult,
        .effectiveClassicalResult, .transitionResult, .nonlocalResult,
        .oscillatorResult, .statisticalResult, .formalEquationResult,
        .scopeResult]
      .completeResult .completeResult (by decide) (by rfl)
    intro premises
    have alternativesFromPremises :=
      atomOfPremiseIn context premises .alternativeResult
        .alternativeSuperposition (by simp) (by rfl)
    have pathsFromPremises :=
      atomOfPremiseIn context premises .pathResult .pathAmplitudePostulates
        (by simp) (by rfl)
    have waveFromPremises :=
      atomOfPremiseIn context premises .waveResult
        .waveFunctionFactorization (by simp) (by rfl)
    have schrodingerFromPremises :=
      atomOfPremiseIn context premises .schrodingerResult
        .schrodingerEquivalence (by simp) (by rfl)
    have finiteSmallFromPremises :=
      atomOfPremiseIn context premises .finiteSmallClassicalResult
        .finiteSmallClassicalApproximation (by simp) (by rfl)
    have classicalFromPremises :=
      atomOfPremiseIn context premises .classicalResult .classicalLimit
        (by simp) (by rfl)
    have effectiveFromPremises :=
      atomOfPremiseIn context premises .effectiveClassicalResult
        .effectiveClassicalRecovery (by simp) (by rfl)
    have transitionFromPremises :=
      atomOfPremiseIn context premises .transitionResult
        .transitionDynamics (by simp) (by rfl)
    have nonlocalFromPremises :=
      atomOfPremiseIn context premises .nonlocalResult
        .nonlocalGeneralization (by simp) (by rfl)
    have oscillatorsFromPremises :=
      atomOfPremiseIn context premises .oscillatorResult
        .oscillatorElimination (by simp) (by rfl)
    have statisticalFromPremises :=
      atomOfPremiseIn context premises .statisticalResult
        .statisticalMechanicsResult (by simp) (by rfl)
    have formalEquationsFromPremises :=
      atomOfPremiseIn context premises .formalEquationResult
        .formalEquationExtensions (by simp) (by rfl)
    have scopeFromPremises :=
      atomOfPremiseIn context premises .scopeResult .scopeResult
        (by simp) (by rfl)
    exact context.framework.complete_feynman_1948_logic
      alternativesFromPremises pathsFromPremises waveFromPremises
        schrodingerFromPremises finiteSmallFromPremises classicalFromPremises
          effectiveFromPremises transitionFromPremises nonlocalFromPremises
            oscillatorsFromPremises statisticalFromPremises
              formalEquationsFromPremises scopeFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.alternativeSuperposition, .pathAmplitudePostulates,
        .waveFunctionFactorization, .schrodingerEquivalence,
        .finiteSmallClassicalApproximation, .classicalLimit,
        .transitionElementDynamics, .nonlocalActionGeneralization,
        .oscillatorElimination, .statisticalMechanics,
        .formalEquationExtensions, .scopeAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl
    · exact alternativeCertificate
    · exact pathCertificate
    · exact waveCertificate
    · exact schrodingerCertificate
    · exact finiteSmallCertificate
    · exact classicalCertificate
    · exact transitionCertificate
    · exact nonlocalCertificate
    · exact oscillatorCertificate
    · exact statisticalCertificate
    · exact formalEquationCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Feynman route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (alternativeSetup : context.framework.AlternativeSuperpositionSetup)
    (coherent : context.framework.CoherentAlternativeCalculation)
    (measured : context.framework.MeasuredAlternativeCalculation)
    (distinction :
      context.framework.coherentAndMeasuredRulesDistinguishedAt
        context.framework.initialOutcome context.framework.finalOutcome
          context.framework.intermediateMeasurement context.framework.system)
    (pathSetup : context.framework.PathPostulateSetup)
    (superposition : context.framework.PathSuperpositionCalculation)
    (phase : context.framework.ActionPhasePostulate)
    (combination : context.framework.CombinedPathAmplitudeCalculation)
    (interpretation : context.framework.PathProbabilityInterpretation)
    (waveSetup : context.framework.WaveFunctionSetup)
    (waveCalculation :
      context.framework.WaveFunctionFactorizationCalculation)
    (waveBridge : context.framework.WaveFunctionPredictionBridge)
    (schrodingerSetup : context.framework.SchrodingerEquivalenceSetup)
    (shortTimeCalculation : context.framework.ShortTimeWaveCalculation)
    (schrodingerDerivation : context.framework.SchrodingerDerivation)
    (finiteSmallSetup : context.framework.FiniteSmallPlanckSetup)
    (finiteSmallCalculation :
      context.framework.FiniteSmallPlanckStationaryPhaseCalculation)
    (finiteSmallBridge :
      context.framework.FiniteSmallPlanckApproximationBridge)
    (exactnessBridge : context.framework.ClassicalRecoveryExactnessBridge)
    (classicalSetup : context.framework.ClassicalLimitSetup)
    (classicalCalculation :
      context.framework.ClassicalStationaryPhaseCalculation)
    (classicalBridge : context.framework.ClassicalActionBridge)
    (transitionSetup : context.framework.TransitionElementSetup)
    (transitionCalculation : context.framework.TransitionElementCalculation)
    (displacements :
      context.framework.DisplacementFunctionalCalculation)
    (nonlocalSetup : context.framework.NonlocalActionSetup)
    (nonlocalAssessment : context.framework.NonlocalActionAssessment)
    (oscillatorSetup : context.framework.OscillatorEliminationSetup)
    (oscillatorCalculation :
      context.framework.OscillatorEliminationCalculation)
    (electromagneticExtension :
      context.framework.ElectromagneticExtension)
    (statisticalSetup : context.framework.StatisticalMechanicsSetup)
    (densityCalculation :
      context.framework.StatisticalDensityMatrixCalculation)
    (finalStateCalculation :
      context.framework.UnspecifiedFinalOscillatorStateCalculation)
    (formalEquationSetup :
      context.framework.FormalEquationExtensionSetup)
    (spinCalculation :
      context.framework.SpinFormalExtensionCalculation)
    (relativisticCalculation :
      context.framework.RelativisticFormalExtensionCalculation)
    (scopeSetup : context.framework.ScopeAssessmentSetup)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have alternatives :=
    alternative_superposition_route_is_semantically_realized
      context alternativeSetup coherent measured distinction
  have paths :=
    path_amplitude_route_is_semantically_realized
      context alternatives pathSetup superposition phase combination
        interpretation
  have wave :=
    wave_function_route_is_semantically_realized
      context alternatives paths waveSetup waveCalculation waveBridge
  have schrodinger :=
    schrodinger_equivalence_route_is_semantically_realized
      context alternatives paths wave schrodingerSetup shortTimeCalculation
        schrodingerDerivation
  have finiteSmall :=
    finite_small_classical_route_is_semantically_realized
      context alternatives paths finiteSmallSetup finiteSmallCalculation
        finiteSmallBridge exactnessBridge
  have classical :=
    classical_limit_route_is_semantically_realized
      context alternatives paths classicalSetup classicalCalculation
        classicalBridge
  have transitionElements :=
    transition_element_route_is_semantically_realized
      context alternatives paths transitionSetup transitionCalculation
        displacements
  have nonlocalAction :=
    nonlocal_action_route_is_semantically_realized
      context alternatives paths nonlocalSetup nonlocalAssessment
  have oscillators :=
    oscillator_elimination_route_is_semantically_realized
      context alternatives paths nonlocalAction oscillatorSetup
        oscillatorCalculation electromagneticExtension
  have statistical :=
    statistical_mechanics_route_is_semantically_realized
      context alternatives paths transitionElements nonlocalAction
        oscillators statisticalSetup densityCalculation finalStateCalculation
  have formalEquations :=
    formal_equation_extensions_route_is_semantically_realized
      context alternatives paths formalEquationSetup spinCalculation
        relativisticCalculation
  have scope :=
    scope_assessment_route_is_semantically_realized
      context scopeSetup scopeAssessment
  have complete :=
    complete_assessment_route_is_semantically_realized
      context alternatives paths wave schrodinger finiteSmall classical
        transitionElements nonlocalAction oscillators statistical
          formalEquations scope
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
  · exact alternatives
  · exact paths
  · exact wave
  · exact schrodinger
  · exact finiteSmall
  · exact classical
  · exact transitionElements
  · exact nonlocalAction
  · exact oscillators
  · exact statistical
  · exact formalEquations
  · exact scope
  · exact complete

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (alternativeSetup : context.framework.AlternativeSuperpositionSetup)
    (coherent : context.framework.CoherentAlternativeCalculation)
    (measured : context.framework.MeasuredAlternativeCalculation)
    (distinction :
      context.framework.coherentAndMeasuredRulesDistinguishedAt
        context.framework.initialOutcome context.framework.finalOutcome
          context.framework.intermediateMeasurement context.framework.system)
    (pathSetup : context.framework.PathPostulateSetup)
    (superposition : context.framework.PathSuperpositionCalculation)
    (phase : context.framework.ActionPhasePostulate)
    (combination : context.framework.CombinedPathAmplitudeCalculation)
    (interpretation : context.framework.PathProbabilityInterpretation)
    (waveSetup : context.framework.WaveFunctionSetup)
    (waveCalculation :
      context.framework.WaveFunctionFactorizationCalculation)
    (waveBridge : context.framework.WaveFunctionPredictionBridge)
    (schrodingerSetup : context.framework.SchrodingerEquivalenceSetup)
    (shortTimeCalculation : context.framework.ShortTimeWaveCalculation)
    (schrodingerDerivation : context.framework.SchrodingerDerivation)
    (finiteSmallSetup : context.framework.FiniteSmallPlanckSetup)
    (finiteSmallCalculation :
      context.framework.FiniteSmallPlanckStationaryPhaseCalculation)
    (finiteSmallBridge :
      context.framework.FiniteSmallPlanckApproximationBridge)
    (exactnessBridge : context.framework.ClassicalRecoveryExactnessBridge)
    (classicalSetup : context.framework.ClassicalLimitSetup)
    (classicalCalculation :
      context.framework.ClassicalStationaryPhaseCalculation)
    (classicalBridge : context.framework.ClassicalActionBridge)
    (transitionSetup : context.framework.TransitionElementSetup)
    (transitionCalculation : context.framework.TransitionElementCalculation)
    (displacements :
      context.framework.DisplacementFunctionalCalculation)
    (nonlocalSetup : context.framework.NonlocalActionSetup)
    (nonlocalAssessment : context.framework.NonlocalActionAssessment)
    (oscillatorSetup : context.framework.OscillatorEliminationSetup)
    (oscillatorCalculation :
      context.framework.OscillatorEliminationCalculation)
    (electromagneticExtension :
      context.framework.ElectromagneticExtension)
    (statisticalSetup : context.framework.StatisticalMechanicsSetup)
    (densityCalculation :
      context.framework.StatisticalDensityMatrixCalculation)
    (finalStateCalculation :
      context.framework.UnspecifiedFinalOscillatorStateCalculation)
    (formalEquationSetup :
      context.framework.FormalEquationExtensionSetup)
    (spinCalculation :
      context.framework.SpinFormalExtensionCalculation)
    (relativisticCalculation :
      context.framework.RelativisticFormalExtensionCalculation)
    (scopeSetup : context.framework.ScopeAssessmentSetup)
    (scopeAssessment : context.framework.ScopeAssessment) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context alternativeSetup coherent
      measured distinction pathSetup superposition phase combination
        interpretation
        waveSetup waveCalculation waveBridge schrodingerSetup
          shortTimeCalculation schrodingerDerivation finiteSmallSetup
            finiteSmallCalculation finiteSmallBridge exactnessBridge
              classicalSetup classicalCalculation classicalBridge
                transitionSetup transitionCalculation displacements
                  nonlocalSetup nonlocalAssessment oscillatorSetup
                    oscillatorCalculation electromagneticExtension
                      statisticalSetup densityCalculation
                        finalStateCalculation formalEquationSetup
                          spinCalculation relativisticCalculation
                            scopeSetup scopeAssessment
  intro routeId
  cases routeId with
  | alternativeSuperposition =>
      exact routesCertified .alternativeSuperposition (by native_decide)
  | pathAmplitudePostulates =>
      exact routesCertified .pathAmplitudePostulates (by native_decide)
  | waveFunctionFactorization =>
      exact routesCertified .waveFunctionFactorization (by native_decide)
  | schrodingerEquivalence =>
      exact routesCertified .schrodingerEquivalence (by native_decide)
  | finiteSmallClassicalApproximation =>
      exact routesCertified .finiteSmallClassicalApproximation
        (by native_decide)
  | classicalLimit =>
      exact routesCertified .classicalLimit (by native_decide)
  | transitionElementDynamics =>
      exact routesCertified .transitionElementDynamics (by native_decide)
  | nonlocalActionGeneralization =>
      exact routesCertified .nonlocalActionGeneralization (by native_decide)
  | oscillatorElimination =>
      exact routesCertified .oscillatorElimination (by native_decide)
  | statisticalMechanics =>
      exact routesCertified .statisticalMechanics (by native_decide)
  | formalEquationExtensions =>
      exact routesCertified .formalEquationExtensions (by native_decide)
  | scopeAssessment =>
      exact routesCertified .scopeAssessment (by native_decide)
  | completeAssessment =>
      exact routesCertified .completeAssessment (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Feynman1948
