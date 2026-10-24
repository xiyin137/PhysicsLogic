import PhysicsLogic.Papers.FeynmanCohen1956
import PhysicsLogic.Papers.FeynmanCohen1956.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Feynman-Cohen 1956

Every source-map atom is interpreted by a paper-local proposition-valued
definition, and every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FeynmanCohen1956

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : FeynmanCohenTypes) where
  framework : CorrelatedExcitationFramework T

namespace SemanticContext

variable {T : FeynmanCohenTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .landauSpectrumBenchmark => context.framework.LandauSpectrumBenchmark
  | .simpleTrialSetup => context.framework.SimpleTrialSetup
  | .simpleTrialCalculation => context.framework.SimpleTrialCalculation
  | .establishedSimpleTrialBenchmark =>
      context.framework.EstablishedSimpleTrialBenchmark
  | .equationNineFormulaPackage =>
      context.framework.EquationNineFormulaPackageAt
  | .localizedPacketDiagnosisCalculation =>
      context.framework.LocalizedPacketDiagnosisCalculation
  | .establishedLocalizedPacketDiagnosis =>
      context.framework.EstablishedLocalizedPacketDiagnosis
  | .returnFlowMechanismCalculation =>
      context.framework.ReturnFlowMechanismCalculation
  | .establishedReturnFlowMechanism =>
      context.framework.EstablishedReturnFlowMechanism
  | .backflowTrialCalculation => context.framework.BackflowTrialCalculation
  | .establishedBackflowTrial => context.framework.EstablishedBackflowTrial
  | .vortexInterpretationAssessment =>
      context.framework.VortexInterpretationAssessment
  | .establishedQualifiedVortexInterpretation =>
      context.framework.EstablishedQualifiedVortexInterpretation
  | .establishedDiffractionDataScope =>
      context.framework.EstablishedDiffractionDataScope
  | .establishedCorrelationIdentityScope =>
      context.framework.EstablishedCorrelationIdentityScope
  | .kirkwoodCorrectionCalculation =>
      context.framework.KirkwoodCorrectionCalculation
  | .establishedKirkwoodCorrection =>
      context.framework.EstablishedKirkwoodCorrection
  | .correlationRemainderCalculation =>
      context.framework.CorrelationRemainderCalculation
  | .establishedControlledCorrelationInputs =>
      context.framework.EstablishedControlledCorrelationInputs
  | .improvedNormCalculation => context.framework.ImprovedNormCalculation
  | .establishedImprovedNorm => context.framework.EstablishedImprovedNorm
  | .improvedNumeratorCalculation =>
      context.framework.ImprovedNumeratorCalculation
  | .establishedImprovedNumerator =>
      context.framework.EstablishedImprovedNumerator
  | .improvedVariationalCalculation =>
      context.framework.ImprovedVariationalCalculation
  | .establishedImprovedVariationalSpectrum =>
      context.framework.EstablishedImprovedVariationalSpectrum
  | .equationSixtyOneFormulaPackage =>
      context.framework.EquationSixtyOneFormulaPackageAt
  | .optimizedGapCalculation => context.framework.OptimizedGapCalculation
  | .establishedOptimizedRotonGap =>
      context.framework.EstablishedOptimizedRotonGap
  | .equationSixtyThreeFormulaPackage =>
      context.framework.EquationSixtyThreeFormulaPackageAt
  | .momentumRegimeAssessment => context.framework.MomentumRegimeAssessment
  | .establishedMomentumRegimeScope =>
      context.framework.EstablishedMomentumRegimeScope
  | .accuracyAssessmentCalculation =>
      context.framework.AccuracyAssessmentCalculation
  | .establishedAccuracyAssessment =>
      context.framework.EstablishedAccuracyAssessment
  | .thermodynamicScopeAssessment =>
      context.framework.ThermodynamicScopeAssessment
  | .establishedThermodynamicScope =>
      context.framework.EstablishedThermodynamicScope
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

theorem landau_benchmark_route_is_semantically_realized
    (context : SemanticContext T)
    (benchmark : context.framework.LandauSpectrumBenchmark) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .landauBenchmark := by
  have claim :=
    atomClaim context .landauBenchmark .landauSpectrumBenchmark
      (by rfl) benchmark
  apply certifyRoute context .landauBenchmark landauRoute (by rfl)
  · change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  · change argument.StepsSound context.interpretAtom
      [.stateLandauBenchmark]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .stateLandauBenchmark
      .landauBenchmark (by decide) claim
  · rfl
  · rfl
  · rfl

theorem simple_benchmark_retains_equation_nine_formula_package
    (context : SemanticContext T)
    (landau : context.framework.LandauSpectrumBenchmark)
    (setup : context.framework.SimpleTrialSetup)
    (calculation : context.framework.SimpleTrialCalculation) :
    context.framework.EquationNineFormulaPackageAt :=
  context.framework
    |>.established_simple_benchmark_retains_equation_nine_formula_package
      (context.framework
        |>.landau_input_and_density_mode_calculation_establish_simple_benchmark
          landau setup calculation)

theorem simple_trial_route_is_semantically_realized
    (context : SemanticContext T)
    (landauCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .landauBenchmark)
    (setup : context.framework.SimpleTrialSetup)
    (calculation : context.framework.SimpleTrialCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .simpleTrial := by
  have setupClaim :=
    atomClaim context .simpleSetup .simpleTrialSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .simpleCalculation .simpleTrialCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds simpleRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact landauCertificate
  apply certifyRoute context .simpleTrial
    simpleRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.stateSimpleSetup, .importSimpleCalculation, .deriveSimpleBenchmark,
        .retainEquationNineFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSimpleSetup
        .simpleSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .importSimpleCalculation
        .simpleCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSimpleBenchmark
          [.landauBenchmark, .simpleSetup, .simpleCalculation]
          .simpleBenchmark (by decide) (by decide)
      intro premises
      have landau :=
        atomOfPremiseIn context premises .landauBenchmark
          .landauSpectrumBenchmark (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremiseIn context premises .simpleSetup
          .simpleTrialSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .simpleCalculation
          .simpleTrialCalculation (by simp) (by rfl)
      exact atomClaim context .simpleBenchmark
        .establishedSimpleTrialBenchmark (by rfl)
          (context.framework
            |>.landau_input_and_density_mode_calculation_establish_simple_benchmark
              landau selectedSetup selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainEquationNineFormulaPackage
          [.simpleBenchmark] .simpleFormula (by decide) (by decide)
      intro premises
      have benchmarkFromPremises :=
        atomOfPremiseIn context premises .simpleBenchmark
          .establishedSimpleTrialBenchmark (by simp) (by rfl)
      exact atomClaim context .simpleFormula .equationNineFormulaPackage
        (by rfl)
          (context.framework
            |>.established_simple_benchmark_retains_equation_nine_formula_package
              benchmarkFromPremises)
  · rfl
  · rfl
  · rfl

theorem localized_packet_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.LocalizedPacketDiagnosisCalculation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds packetRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .localizedPacket := by
  have calculationClaim :=
    atomClaim context .packetCalculation
      .localizedPacketDiagnosisCalculation (by rfl) calculation
  apply certifyRoute context .localizedPacket
    packetRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importPacketCalculation, .derivePacketDiagnosis]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importPacketCalculation
        .packetCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePacketDiagnosis
          [.simpleBenchmark, .packetCalculation]
          .packetDiagnosis (by decide) (by decide)
      intro premises
      have simple :=
        atomOfPremiseIn context premises .simpleBenchmark
          .establishedSimpleTrialBenchmark (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .packetCalculation
          .localizedPacketDiagnosisCalculation (by simp) (by rfl)
      exact atomClaim context .packetDiagnosis
        .establishedLocalizedPacketDiagnosis (by rfl)
          (context.framework
            |>.simple_trial_packet_calculation_establishes_continuity_failure
              simple selectedCalculation)
  · rfl
  · rfl
  · rfl

theorem return_flow_mechanism_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.ReturnFlowMechanismCalculation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds mechanismRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .returnFlowMechanism := by
  have calculationClaim :=
    atomClaim context .mechanismCalculation .returnFlowMechanismCalculation
      (by rfl) calculation
  apply certifyRoute context .returnFlowMechanism
    mechanismRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importMechanismCalculation, .deriveReturnFlowMechanism]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importMechanismCalculation
        .mechanismCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveReturnFlowMechanism
          [.packetDiagnosis, .mechanismCalculation]
          .returnFlowMechanism (by decide) (by decide)
      intro premises
      have packet :=
        atomOfPremiseIn context premises .packetDiagnosis
          .establishedLocalizedPacketDiagnosis (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .mechanismCalculation
          .returnFlowMechanismCalculation (by simp) (by rfl)
      exact atomClaim context .returnFlowMechanism
        .establishedReturnFlowMechanism (by rfl)
          (context.framework
            |>.continuity_failure_and_variation_establish_return_flow_mechanism
              packet selectedCalculation)
  · rfl
  · rfl
  · rfl

theorem backflow_trial_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.BackflowTrialCalculation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds trialRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .backflowTrial := by
  have calculationClaim :=
    atomClaim context .trialCalculation .backflowTrialCalculation
      (by rfl) calculation
  apply certifyRoute context .backflowTrial
    trialRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importTrialCalculation, .deriveBackflowTrial]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importTrialCalculation
        .trialCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveBackflowTrial
          [.returnFlowMechanism, .trialCalculation]
          .backflowTrial (by decide) (by decide)
      intro premises
      have mechanism :=
        atomOfPremiseIn context premises .returnFlowMechanism
          .establishedReturnFlowMechanism (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .trialCalculation
          .backflowTrialCalculation (by simp) (by rfl)
      exact atomClaim context .backflowTrial
        .establishedBackflowTrial (by rfl)
          (context.framework
            |>.return_flow_mechanism_establishes_symmetrized_linearized_trial
              mechanism selectedCalculation)
  · rfl
  · rfl
  · rfl

theorem vortex_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.VortexInterpretationAssessment)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds vortexRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vortexInterpretation := by
  have assessmentClaim :=
    atomClaim context .vortexAssessment .vortexInterpretationAssessment
      (by rfl) assessment
  apply certifyRoute context .vortexInterpretation
    vortexRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importVortexAssessment, .deriveVortexInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importVortexAssessment
        .vortexAssessment (by decide) assessmentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveVortexInterpretation
          [.backflowTrial, .vortexAssessment]
          .vortexInterpretation (by decide) (by decide)
      intro premises
      have trial :=
        atomOfPremiseIn context premises .backflowTrial
          .establishedBackflowTrial (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremiseIn context premises .vortexAssessment
          .vortexInterpretationAssessment (by simp) (by rfl)
      exact atomClaim context .vortexInterpretation
        .establishedQualifiedVortexInterpretation (by rfl)
          (context.framework
            |>.backflow_trial_and_qualified_assessment_establish_vortex_picture
              trial selectedAssessment)
  · rfl
  · rfl
  · rfl

theorem diffraction_data_route_is_semantically_realized
    (context : SemanticContext T)
    (dataScope : context.framework.EstablishedDiffractionDataScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .diffractionData := by
  have claim :=
    atomClaim context .diffractionData .establishedDiffractionDataScope
      (by rfl) dataScope
  apply certifyRoute context .diffractionData diffractionRoute (by rfl)
  · change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  · change argument.StepsSound context.interpretAtom
      [.stateDiffractionData]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .stateDiffractionData
      .diffractionData (by decide) claim
  · rfl
  · rfl
  · rfl

theorem correlation_identity_route_is_semantically_realized
    (context : SemanticContext T)
    (identityScope : context.framework.EstablishedCorrelationIdentityScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationIdentities := by
  have claim :=
    atomClaim context .correlationIdentities
      .establishedCorrelationIdentityScope (by rfl) identityScope
  apply certifyRoute context .correlationIdentities identityRoute (by rfl)
  · change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  · change argument.StepsSound context.interpretAtom
      [.stateCorrelationIdentities]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .stateCorrelationIdentities
      .correlationIdentities (by decide) claim
  · rfl
  · rfl
  · rfl

theorem kirkwood_correction_route_is_semantically_realized
    (context : SemanticContext T)
    (dataCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .diffractionData)
    (identityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .correlationIdentities)
    (calculation : context.framework.KirkwoodCorrectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kirkwoodCorrection := by
  have calculationClaim :=
    atomClaim context .kirkwoodCalculation .kirkwoodCorrectionCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds kirkwoodRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.diffractionData, .correlationIdentities]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dataCertificate
    · exact identityCertificate
  apply certifyRoute context .kirkwoodCorrection
    kirkwoodRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importKirkwoodCalculation, .deriveKirkwoodCorrection]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importKirkwoodCalculation
        .kirkwoodCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveKirkwoodCorrection
          [.diffractionData, .correlationIdentities, .kirkwoodCalculation]
          .kirkwoodCorrection (by decide) (by decide)
      intro premises
      have dataScope :=
        atomOfPremiseIn context premises .diffractionData
          .establishedDiffractionDataScope (by simp) (by rfl)
      have identityScope :=
        atomOfPremiseIn context premises .correlationIdentities
          .establishedCorrelationIdentityScope (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .kirkwoodCalculation
          .kirkwoodCorrectionCalculation (by simp) (by rfl)
      exact atomClaim context .kirkwoodCorrection
        .establishedKirkwoodCorrection (by rfl)
          (context.framework
            |>.diffraction_and_identity_inputs_establish_kirkwood_correction
              dataScope identityScope selectedCalculation)
  · rfl
  · rfl
  · rfl

theorem correlation_remainder_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.CorrelationRemainderCalculation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds remainderRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationRemainders := by
  have calculationClaim :=
    atomClaim context .remainderCalculation .correlationRemainderCalculation
      (by rfl) calculation
  apply certifyRoute context .correlationRemainders
    remainderRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importRemainderCalculation, .deriveControlledCorrelations]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importRemainderCalculation
        .remainderCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveControlledCorrelations
          [.kirkwoodCorrection, .remainderCalculation]
          .controlledCorrelations (by decide) (by decide)
      intro premises
      have kirkwood :=
        atomOfPremiseIn context premises .kirkwoodCorrection
          .establishedKirkwoodCorrection (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .remainderCalculation
          .correlationRemainderCalculation (by simp) (by rfl)
      exact atomClaim context .controlledCorrelations
        .establishedControlledCorrelationInputs (by rfl)
          (context.framework
            |>.corrected_kirkwood_input_establishes_controlled_correlation_integrals
              kirkwood selectedCalculation)
  · rfl
  · rfl
  · rfl

theorem improved_norm_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.ImprovedNormCalculation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds normRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .improvedNorm := by
  have calculationClaim :=
    atomClaim context .normCalculation .improvedNormCalculation
      (by rfl) calculation
  apply certifyRoute context .improvedNorm
    normRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importNormCalculation, .deriveImprovedNorm]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importNormCalculation
        .normCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveImprovedNorm
          [.backflowTrial, .controlledCorrelations, .normCalculation]
          .improvedNorm (by decide) (by decide)
      intro premises
      have trial :=
        atomOfPremiseIn context premises .backflowTrial
          .establishedBackflowTrial (by simp) (by rfl)
      have correlations :=
        atomOfPremiseIn context premises .controlledCorrelations
          .establishedControlledCorrelationInputs (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .normCalculation
          .improvedNormCalculation (by simp) (by rfl)
      exact atomClaim context .improvedNorm
        .establishedImprovedNorm (by rfl)
          (context.framework
            |>.backflow_and_correlations_establish_nonzero_norm
              trial correlations selectedCalculation)
  · rfl
  · rfl
  · rfl

theorem improved_numerator_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.ImprovedNumeratorCalculation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds numeratorRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .improvedNumerator := by
  have calculationClaim :=
    atomClaim context .numeratorCalculation .improvedNumeratorCalculation
      (by rfl) calculation
  apply certifyRoute context .improvedNumerator
    numeratorRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importNumeratorCalculation, .deriveImprovedNumerator]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importNumeratorCalculation
        .numeratorCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveImprovedNumerator
          [.backflowTrial, .controlledCorrelations, .numeratorCalculation]
          .improvedNumerator (by decide) (by decide)
      intro premises
      have trial :=
        atomOfPremiseIn context premises .backflowTrial
          .establishedBackflowTrial (by simp) (by rfl)
      have correlations :=
        atomOfPremiseIn context premises .controlledCorrelations
          .establishedControlledCorrelationInputs (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .numeratorCalculation
          .improvedNumeratorCalculation (by simp) (by rfl)
      exact atomClaim context .improvedNumerator
        .establishedImprovedNumerator (by rfl)
          (context.framework
            |>.backflow_and_correlations_establish_energy_numerator
              trial correlations selectedCalculation)
  · rfl
  · rfl
  · rfl

theorem variational_spectrum_retains_equation_sixty_one_formula_package
    (context : SemanticContext T)
    (norm : context.framework.EstablishedImprovedNorm)
    (numerator : context.framework.EstablishedImprovedNumerator)
    (calculation : context.framework.ImprovedVariationalCalculation) :
    context.framework.EquationSixtyOneFormulaPackageAt :=
  context.framework
    |>.established_improved_spectrum_retains_equation_sixty_one_formula_package
      (context.framework
        |>.norm_numerator_and_variational_calculation_establish_improved_spectrum
          norm numerator calculation)

theorem variational_spectrum_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.ImprovedVariationalCalculation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds variationalRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variationalSpectrum := by
  have calculationClaim :=
    atomClaim context .variationalCalculation .improvedVariationalCalculation
      (by rfl) calculation
  apply certifyRoute context .variationalSpectrum
    variationalRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importVariationalCalculation, .deriveImprovedSpectrum,
        .retainEquationSixtyOneFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .importVariationalCalculation
        .variationalCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveImprovedSpectrum
          [.improvedNorm, .improvedNumerator, .variationalCalculation]
          .improvedSpectrum (by decide) (by decide)
      intro premises
      have norm :=
        atomOfPremiseIn context premises .improvedNorm
          .establishedImprovedNorm (by simp) (by rfl)
      have numerator :=
        atomOfPremiseIn context premises .improvedNumerator
          .establishedImprovedNumerator (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .variationalCalculation
          .improvedVariationalCalculation (by simp) (by rfl)
      exact atomClaim context .improvedSpectrum
        .establishedImprovedVariationalSpectrum (by rfl)
          (context.framework
            |>.norm_numerator_and_variational_calculation_establish_improved_spectrum
              norm numerator selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .retainEquationSixtyOneFormulaPackage
          [.improvedSpectrum] .spectrumFormula (by decide) (by decide)
      intro premises
      have spectrumFromPremises :=
        atomOfPremiseIn context premises .improvedSpectrum
          .establishedImprovedVariationalSpectrum (by simp) (by rfl)
      exact atomClaim context .spectrumFormula
        .equationSixtyOneFormulaPackage (by rfl)
          (context.framework
            |>.established_improved_spectrum_retains_equation_sixty_one_formula_package
              spectrumFromPremises)
  · rfl
  · rfl
  · rfl

theorem optimized_gap_retains_equation_sixty_three_formula_package
    (context : SemanticContext T)
    (spectrum : context.framework.EstablishedImprovedVariationalSpectrum)
    (calculation : context.framework.OptimizedGapCalculation) :
    context.framework.EquationSixtyThreeFormulaPackageAt :=
  context.framework
    |>.established_optimized_gap_retains_equation_sixty_three_formula_package
      (context.framework
        |>.variational_spectrum_and_optimization_establish_roton_gap
          spectrum calculation)

theorem optimized_gap_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.OptimizedGapCalculation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds optimizationRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .optimizedGap := by
  have calculationClaim :=
    atomClaim context .optimizationCalculation .optimizedGapCalculation
      (by rfl) calculation
  apply certifyRoute context .optimizedGap
    optimizationRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importOptimizationCalculation, .deriveOptimizedGap,
        .retainEquationSixtyThreeFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .importOptimizationCalculation
        .optimizationCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOptimizedGap
          [.improvedSpectrum, .optimizationCalculation]
          .optimizedGap (by decide) (by decide)
      intro premises
      have spectrum :=
        atomOfPremiseIn context premises .improvedSpectrum
          .establishedImprovedVariationalSpectrum (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .optimizationCalculation
          .optimizedGapCalculation (by simp) (by rfl)
      exact atomClaim context .optimizedGap
        .establishedOptimizedRotonGap (by rfl)
          (context.framework
            |>.variational_spectrum_and_optimization_establish_roton_gap
              spectrum selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .retainEquationSixtyThreeFormulaPackage
          [.optimizedGap] .gapFormula (by decide) (by decide)
      intro premises
      have gapFromPremises :=
        atomOfPremiseIn context premises .optimizedGap
          .establishedOptimizedRotonGap (by simp) (by rfl)
      exact atomClaim context .gapFormula
        .equationSixtyThreeFormulaPackage (by rfl)
          (context.framework
            |>.established_optimized_gap_retains_equation_sixty_three_formula_package
              gapFromPremises)
  · rfl
  · rfl
  · rfl

theorem momentum_regime_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.MomentumRegimeAssessment)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds regimeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .momentumRegimes := by
  have assessmentClaim :=
    atomClaim context .regimeAssessment .momentumRegimeAssessment
      (by rfl) assessment
  apply certifyRoute context .momentumRegimes
    regimeRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importRegimeAssessment, .deriveMomentumScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importRegimeAssessment
        .regimeAssessment (by decide) assessmentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMomentumScope
          [.optimizedGap, .regimeAssessment]
          .momentumScope (by decide) (by decide)
      intro premises
      have gap :=
        atomOfPremiseIn context premises .optimizedGap
          .establishedOptimizedRotonGap (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremiseIn context premises .regimeAssessment
          .momentumRegimeAssessment (by simp) (by rfl)
      exact atomClaim context .momentumScope
        .establishedMomentumRegimeScope (by rfl)
          (context.framework
            |>.optimized_spectrum_and_regime_assessment_establish_momentum_scope
              gap selectedAssessment)
  · rfl
  · rfl
  · rfl

theorem accuracy_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.AccuracyAssessmentCalculation)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds accuracyRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .accuracyAssessment := by
  have calculationClaim :=
    atomClaim context .accuracyCalculation .accuracyAssessmentCalculation
      (by rfl) calculation
  apply certifyRoute context .accuracyAssessment
    accuracyRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importAccuracyCalculation, .deriveAccuracyAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importAccuracyCalculation
        .accuracyCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveAccuracyAssessment
          [.controlledCorrelations, .optimizedGap, .accuracyCalculation]
          .accuracyAssessment (by decide) (by decide)
      intro premises
      have correlations :=
        atomOfPremiseIn context premises .controlledCorrelations
          .establishedControlledCorrelationInputs (by simp) (by rfl)
      have gap :=
        atomOfPremiseIn context premises .optimizedGap
          .establishedOptimizedRotonGap (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .accuracyCalculation
          .accuracyAssessmentCalculation (by simp) (by rfl)
      exact atomClaim context .accuracyAssessment
        .establishedAccuracyAssessment (by rfl)
          (context.framework
            |>.correlations_gap_and_error_budget_establish_accuracy_scope
              correlations gap selectedCalculation)
  · rfl
  · rfl
  · rfl

theorem thermodynamic_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.ThermodynamicScopeAssessment)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicScope := by
  have assessmentClaim :=
    atomClaim context .thermodynamicAssessment .thermodynamicScopeAssessment
      (by rfl) assessment
  apply certifyRoute context .thermodynamicScope
    thermodynamicRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.importThermodynamicAssessment, .deriveThermodynamicScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .importThermodynamicAssessment
        .thermodynamicAssessment (by decide) assessmentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveThermodynamicScope
          [.optimizedGap, .momentumScope, .thermodynamicAssessment]
          .thermodynamicScope (by decide) (by decide)
      intro premises
      have gap :=
        atomOfPremiseIn context premises .optimizedGap
          .establishedOptimizedRotonGap (by simp) (by rfl)
      have regime :=
        atomOfPremiseIn context premises .momentumScope
          .establishedMomentumRegimeScope (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremiseIn context premises .thermodynamicAssessment
          .thermodynamicScopeAssessment (by simp) (by rfl)
      exact atomClaim context .thermodynamicScope
        .establishedThermodynamicScope (by rfl)
          (context.framework
            |>.optimized_gap_and_regime_scope_establish_thermodynamic_qualification
              gap regime selectedAssessment)
  · rfl
  · rfl
  · rfl

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  apply certifyRoute context .completeScopedResult
    completeRoute (by rfl) dependencies
  · change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply PaperArgument.stepSound_of_rule_lookup
      argument context.interpretAtom .assembleCompleteResult
        [.simpleBenchmark, .packetDiagnosis, .returnFlowMechanism,
          .backflowTrial, .vortexInterpretation, .diffractionData,
          .correlationIdentities, .controlledCorrelations, .improvedSpectrum,
          .optimizedGap, .momentumScope, .accuracyAssessment,
          .thermodynamicScope]
        .completeResult (by decide) (by decide)
    intro premises
    have simple :=
      atomOfPremiseIn context premises .simpleBenchmark
        .establishedSimpleTrialBenchmark (by simp) (by rfl)
    have packet :=
      atomOfPremiseIn context premises .packetDiagnosis
        .establishedLocalizedPacketDiagnosis (by simp) (by rfl)
    have mechanism :=
      atomOfPremiseIn context premises .returnFlowMechanism
        .establishedReturnFlowMechanism (by simp) (by rfl)
    have trial :=
      atomOfPremiseIn context premises .backflowTrial
        .establishedBackflowTrial (by simp) (by rfl)
    have vortex :=
      atomOfPremiseIn context premises .vortexInterpretation
        .establishedQualifiedVortexInterpretation (by simp) (by rfl)
    have dataScope :=
      atomOfPremiseIn context premises .diffractionData
        .establishedDiffractionDataScope (by simp) (by rfl)
    have identityScope :=
      atomOfPremiseIn context premises .correlationIdentities
        .establishedCorrelationIdentityScope (by simp) (by rfl)
    have correlations :=
      atomOfPremiseIn context premises .controlledCorrelations
        .establishedControlledCorrelationInputs (by simp) (by rfl)
    have spectrum :=
      atomOfPremiseIn context premises .improvedSpectrum
        .establishedImprovedVariationalSpectrum (by simp) (by rfl)
    have gap :=
      atomOfPremiseIn context premises .optimizedGap
        .establishedOptimizedRotonGap (by simp) (by rfl)
    have regime :=
      atomOfPremiseIn context premises .momentumScope
        .establishedMomentumRegimeScope (by simp) (by rfl)
    have accuracy :=
      atomOfPremiseIn context premises .accuracyAssessment
        .establishedAccuracyAssessment (by simp) (by rfl)
    have thermodynamics :=
      atomOfPremiseIn context premises .thermodynamicScope
        .establishedThermodynamicScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
        (context.framework.all_routes_establish_complete_scoped_result
          simple packet mechanism trial vortex dataScope identityScope
            correlations spectrum gap regime accuracy thermodynamics)
  · rfl
  · rfl
  · rfl

/-- Raw paper-local inputs construct every Feynman-Cohen route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (landauBenchmark : context.framework.LandauSpectrumBenchmark)
    (simpleSetup : context.framework.SimpleTrialSetup)
    (simpleCalculation : context.framework.SimpleTrialCalculation)
    (packetCalculation :
      context.framework.LocalizedPacketDiagnosisCalculation)
    (mechanismCalculation : context.framework.ReturnFlowMechanismCalculation)
    (trialCalculation : context.framework.BackflowTrialCalculation)
    (vortexAssessment : context.framework.VortexInterpretationAssessment)
    (diffractionDataScope :
      context.framework.EstablishedDiffractionDataScope)
    (correlationIdentityScope :
      context.framework.EstablishedCorrelationIdentityScope)
    (kirkwoodCalculation : context.framework.KirkwoodCorrectionCalculation)
    (remainderCalculation :
      context.framework.CorrelationRemainderCalculation)
    (normCalculation : context.framework.ImprovedNormCalculation)
    (numeratorCalculation :
      context.framework.ImprovedNumeratorCalculation)
    (variationalCalculation :
      context.framework.ImprovedVariationalCalculation)
    (gapCalculation : context.framework.OptimizedGapCalculation)
    (regimeAssessment : context.framework.MomentumRegimeAssessment)
    (accuracyCalculation : context.framework.AccuracyAssessmentCalculation)
    (thermodynamicAssessment :
      context.framework.ThermodynamicScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have landauCertificate :=
    landau_benchmark_route_is_semantically_realized context landauBenchmark
  have simpleCertificate :=
    simple_trial_route_is_semantically_realized context landauCertificate
      simpleSetup simpleCalculation
  have packetDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds packetRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.simpleTrial, .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact simpleCertificate
    · exact landauCertificate
  have packetCertificate :=
    localized_packet_route_is_semantically_realized context
      packetCalculation packetDependencies
  have mechanismDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds mechanismRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.localizedPacket, .simpleTrial, .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact packetCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have mechanismCertificate :=
    return_flow_mechanism_route_is_semantically_realized context
      mechanismCalculation mechanismDependencies
  have trialDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds trialRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.returnFlowMechanism, .localizedPacket, .simpleTrial,
        .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact mechanismCertificate
    · exact packetCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have trialCertificate :=
    backflow_trial_route_is_semantically_realized context trialCalculation
      trialDependencies
  have vortexDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds vortexRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.backflowTrial, .returnFlowMechanism, .localizedPacket,
        .simpleTrial, .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact trialCertificate
    · exact mechanismCertificate
    · exact packetCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have vortexCertificate :=
    vortex_interpretation_route_is_semantically_realized context
      vortexAssessment vortexDependencies
  have dataCertificate :=
    diffraction_data_route_is_semantically_realized context
      diffractionDataScope
  have identityCertificate :=
    correlation_identity_route_is_semantically_realized context
      correlationIdentityScope
  have kirkwoodCertificate :=
    kirkwood_correction_route_is_semantically_realized context
      dataCertificate identityCertificate kirkwoodCalculation
  have correlationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds remainderRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.kirkwoodCorrection, .diffractionData, .correlationIdentities]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact kirkwoodCertificate
    · exact dataCertificate
    · exact identityCertificate
  have correlationCertificate :=
    correlation_remainder_route_is_semantically_realized context
      remainderCalculation correlationDependencies
  have normDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds normRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.backflowTrial, .correlationRemainders, .returnFlowMechanism,
        .kirkwoodCorrection, .localizedPacket, .diffractionData,
        .correlationIdentities, .simpleTrial, .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact trialCertificate
    · exact correlationCertificate
    · exact mechanismCertificate
    · exact kirkwoodCertificate
    · exact packetCertificate
    · exact dataCertificate
    · exact identityCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have normCertificate :=
    improved_norm_route_is_semantically_realized context normCalculation
      normDependencies
  have numeratorDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds numeratorRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.backflowTrial, .correlationRemainders, .returnFlowMechanism,
        .kirkwoodCorrection, .localizedPacket, .diffractionData,
        .correlationIdentities, .simpleTrial, .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact trialCertificate
    · exact correlationCertificate
    · exact mechanismCertificate
    · exact kirkwoodCertificate
    · exact packetCertificate
    · exact dataCertificate
    · exact identityCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have numeratorCertificate :=
    improved_numerator_route_is_semantically_realized context
      numeratorCalculation numeratorDependencies
  have spectrumDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds variationalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.improvedNorm, .improvedNumerator, .backflowTrial,
        .correlationRemainders, .returnFlowMechanism, .kirkwoodCorrection,
        .localizedPacket, .diffractionData, .correlationIdentities,
        .simpleTrial, .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact normCertificate
    · exact numeratorCertificate
    · exact trialCertificate
    · exact correlationCertificate
    · exact mechanismCertificate
    · exact kirkwoodCertificate
    · exact packetCertificate
    · exact dataCertificate
    · exact identityCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have spectrumCertificate :=
    variational_spectrum_route_is_semantically_realized context
      variationalCalculation spectrumDependencies
  have gapDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds optimizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.variationalSpectrum, .improvedNorm, .improvedNumerator,
        .backflowTrial, .correlationRemainders, .returnFlowMechanism,
        .kirkwoodCorrection, .localizedPacket, .diffractionData,
        .correlationIdentities, .simpleTrial, .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact spectrumCertificate
    · exact normCertificate
    · exact numeratorCertificate
    · exact trialCertificate
    · exact correlationCertificate
    · exact mechanismCertificate
    · exact kirkwoodCertificate
    · exact packetCertificate
    · exact dataCertificate
    · exact identityCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have gapCertificate :=
    optimized_gap_route_is_semantically_realized context gapCalculation
      gapDependencies
  have regimeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds regimeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.optimizedGap, .variationalSpectrum, .improvedNorm,
        .improvedNumerator, .backflowTrial, .correlationRemainders,
        .returnFlowMechanism, .kirkwoodCorrection, .localizedPacket,
        .diffractionData, .correlationIdentities, .simpleTrial,
        .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact gapCertificate
    · exact spectrumCertificate
    · exact normCertificate
    · exact numeratorCertificate
    · exact trialCertificate
    · exact correlationCertificate
    · exact mechanismCertificate
    · exact kirkwoodCertificate
    · exact packetCertificate
    · exact dataCertificate
    · exact identityCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have regimeCertificate :=
    momentum_regime_route_is_semantically_realized context regimeAssessment
      regimeDependencies
  have accuracyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds accuracyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.correlationRemainders, .optimizedGap, .kirkwoodCorrection,
        .variationalSpectrum, .diffractionData, .correlationIdentities,
        .improvedNorm, .improvedNumerator, .backflowTrial,
        .returnFlowMechanism, .localizedPacket, .simpleTrial,
        .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact correlationCertificate
    · exact gapCertificate
    · exact kirkwoodCertificate
    · exact spectrumCertificate
    · exact dataCertificate
    · exact identityCertificate
    · exact normCertificate
    · exact numeratorCertificate
    · exact trialCertificate
    · exact mechanismCertificate
    · exact packetCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have accuracyCertificate :=
    accuracy_assessment_route_is_semantically_realized context
      accuracyCalculation accuracyDependencies
  have thermodynamicDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.optimizedGap, .momentumRegimes, .variationalSpectrum,
        .improvedNorm, .improvedNumerator, .backflowTrial,
        .correlationRemainders, .returnFlowMechanism, .kirkwoodCorrection,
        .localizedPacket, .diffractionData, .correlationIdentities,
        .simpleTrial, .landauBenchmark]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact gapCertificate
    · exact regimeCertificate
    · exact spectrumCertificate
    · exact normCertificate
    · exact numeratorCertificate
    · exact trialCertificate
    · exact correlationCertificate
    · exact mechanismCertificate
    · exact kirkwoodCertificate
    · exact packetCertificate
    · exact dataCertificate
    · exact identityCertificate
    · exact simpleCertificate
    · exact landauCertificate
  have thermodynamicCertificate :=
    thermodynamic_scope_route_is_semantically_realized context
      thermodynamicAssessment thermodynamicDependencies
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.simpleTrial, .localizedPacket, .returnFlowMechanism,
        .backflowTrial, .vortexInterpretation, .diffractionData,
        .correlationIdentities, .correlationRemainders,
        .variationalSpectrum, .optimizedGap, .momentumRegimes,
        .accuracyAssessment, .thermodynamicScope, .landauBenchmark,
        .kirkwoodCorrection, .improvedNorm, .improvedNumerator]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact simpleCertificate
    · exact packetCertificate
    · exact mechanismCertificate
    · exact trialCertificate
    · exact vortexCertificate
    · exact dataCertificate
    · exact identityCertificate
    · exact correlationCertificate
    · exact spectrumCertificate
    · exact gapCertificate
    · exact regimeCertificate
    · exact accuracyCertificate
    · exact thermodynamicCertificate
    · exact landauCertificate
    · exact kirkwoodCertificate
    · exact normCertificate
    · exact numeratorCertificate
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized context
      completeDependencies
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (landauBenchmark : context.framework.LandauSpectrumBenchmark)
    (simpleSetup : context.framework.SimpleTrialSetup)
    (simpleCalculation : context.framework.SimpleTrialCalculation)
    (packetCalculation :
      context.framework.LocalizedPacketDiagnosisCalculation)
    (mechanismCalculation : context.framework.ReturnFlowMechanismCalculation)
    (trialCalculation : context.framework.BackflowTrialCalculation)
    (vortexAssessment : context.framework.VortexInterpretationAssessment)
    (diffractionDataScope :
      context.framework.EstablishedDiffractionDataScope)
    (correlationIdentityScope :
      context.framework.EstablishedCorrelationIdentityScope)
    (kirkwoodCalculation : context.framework.KirkwoodCorrectionCalculation)
    (remainderCalculation :
      context.framework.CorrelationRemainderCalculation)
    (normCalculation : context.framework.ImprovedNormCalculation)
    (numeratorCalculation :
      context.framework.ImprovedNumeratorCalculation)
    (variationalCalculation :
      context.framework.ImprovedVariationalCalculation)
    (gapCalculation : context.framework.OptimizedGapCalculation)
    (regimeAssessment : context.framework.MomentumRegimeAssessment)
    (accuracyCalculation : context.framework.AccuracyAssessmentCalculation)
    (thermodynamicAssessment :
      context.framework.ThermodynamicScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context landauBenchmark
      simpleSetup simpleCalculation packetCalculation mechanismCalculation
        trialCalculation vortexAssessment diffractionDataScope
          correlationIdentityScope kirkwoodCalculation remainderCalculation
            normCalculation numeratorCalculation variationalCalculation
              gapCalculation regimeAssessment accuracyCalculation
                thermodynamicAssessment
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.FeynmanCohen1956
