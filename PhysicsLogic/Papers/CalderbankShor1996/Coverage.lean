import PhysicsLogic.Papers.CalderbankShor1996
import PhysicsLogic.Papers.CalderbankShor1996.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Calderbank-Shor 1996

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CalderbankShor1996

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : CalderbankShorTypes) where
  framework : QuantumCodeFramework T

namespace SemanticContext

variable {T : CalderbankShorTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .quantumCodeSetup => context.framework.QuantumCodeSetup
  | .twoBasisCodeCalculation => context.framework.TwoBasisCodeCalculation
  | .establishedTwoBasisCodeStructure =>
      context.framework.EstablishedTwoBasisCodeStructure
  | .declaredSupportedDecoherence =>
      context.framework.DeclaredSupportedDecoherence
  | .bitSyndromeCalculation => context.framework.BitSyndromeCalculation
  | .establishedBitRecovery => context.framework.EstablishedBitRecovery
  | .phaseSyndromeCalculation => context.framework.PhaseSyndromeCalculation
  | .establishedTwoBasisCorrection =>
      context.framework.EstablishedTwoBasisCorrection
  | .arbitraryDecoherenceCalculation =>
      context.framework.ArbitraryDecoherenceRecoveryCalculation
  | .establishedExactRecovery =>
      context.framework.EstablishedExactSupportedDecoherenceRecovery
  | .weaklySelfDualExistenceCalculation =>
      context.framework.WeaklySelfDualExistenceCalculation
  | .asymptoticBinaryEntropyRateFormula =>
      context.framework.AsymptoticEntropySourceFormulaAt
  | .establishedAsymptoticExistence =>
      context.framework.EstablishedAsymptoticCodeExistence
  | .independentChannelAssumption =>
      context.framework.channelActsIndependentlyOnQubitsAt
        context.framework.memorylessChannel context.framework.channelRegime
  | .singleQubitFidelityAssumption =>
      context.framework.singleQubitWorstCaseFidelitySpecifiedAt
        context.framework.memorylessChannel context.framework.channelRegime
  | .memorylessChannelCalculation =>
      context.framework.MemorylessChannelCalculation
  | .establishedChannelFidelity =>
      context.framework.EstablishedMemorylessChannelFidelity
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
      argument.ClaimsHold context.interpretAtom premises →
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

theorem code_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.QuantumCodeSetup)
    (calculation : context.framework.TwoBasisCodeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .codeConstruction := by
  have setupClaim :=
    atomClaim context .codeSetup .quantumCodeSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .basisCalculation .twoBasisCodeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom codeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCodeSetup, .calculateTwoBasisStructure,
        .deriveTwoBasisStructure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCodeSetup
        .codeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateTwoBasisStructure
        .basisCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTwoBasisStructure
        [.codeSetup, .basisCalculation] .basisResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.codeSetup, .basisCalculation] premises .codeSetup
          .quantumCodeSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.codeSetup, .basisCalculation] premises .basisCalculation
          .twoBasisCodeCalculation (by simp) (by rfl)
      exact atomClaim context .basisResult
        .establishedTwoBasisCodeStructure (by rfl)
        (context.framework
          |>.nested_codes_and_basis_change_establish_two_basis_code_structure
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds codeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .codeConstruction codeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem bit_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (decoherence : context.framework.DeclaredSupportedDecoherence)
    (calculation : context.framework.BitSyndromeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bitRecovery := by
  have decoherenceClaim :=
    atomClaim context .supportedDecoherence .declaredSupportedDecoherence
      (by rfl) decoherence
  have calculationClaim :=
    atomClaim context .bitCalculation .bitSyndromeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom bitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSupportedDecoherence, .calculateBitSyndrome,
        .deriveBitRecovery]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSupportedDecoherence
        .supportedDecoherence (by decide) decoherenceClaim
    · exact certifyPremiseFreeStep context .calculateBitSyndrome
        .bitCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveBitRecovery
        [.basisResult, .supportedDecoherence, .bitCalculation]
        .bitResult (by decide)
      intro premises
      have codeStructureFromPremises := atomOfPremise context
        [.basisResult, .supportedDecoherence, .bitCalculation] premises
          .basisResult .establishedTwoBasisCodeStructure
            (by simp) (by rfl)
      have decoherenceFromPremises := atomOfPremise context
        [.basisResult, .supportedDecoherence, .bitCalculation] premises
          .supportedDecoherence .declaredSupportedDecoherence
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.basisResult, .supportedDecoherence, .bitCalculation] premises
          .bitCalculation .bitSyndromeCalculation (by simp) (by rfl)
      exact atomClaim context .bitResult .establishedBitRecovery
        (by rfl)
        (context.framework
          |>.computational_basis_syndrome_corrects_bit_errors_without_reading_codeword
            codeStructureFromPremises decoherenceFromPremises
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds bitRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.codeConstruction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ codeCertificate
  exact
    certifyRoute context .bitRecovery bitRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem phase_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (bitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bitRecovery)
    (calculation : context.framework.PhaseSyndromeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseRecovery := by
  have calculationClaim :=
    atomClaim context .phaseCalculation .phaseSyndromeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom phaseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculatePhaseSyndrome, .deriveTwoBasisCorrection]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculatePhaseSyndrome
        .phaseCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTwoBasisCorrection
        [.bitResult, .phaseCalculation] .phaseResult
          (by decide)
      intro premises
      have bitResultFromPremises := atomOfPremise context
        [.bitResult, .phaseCalculation] premises .bitResult
          .establishedBitRecovery (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.bitResult, .phaseCalculation] premises .phaseCalculation
          .phaseSyndromeCalculation (by simp) (by rfl)
      exact atomClaim context .phaseResult
        .establishedTwoBasisCorrection (by rfl)
        (context.framework
          |>.rotated_basis_syndrome_adds_phase_recovery_without_spoiling_bit_recovery
            bitResultFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds phaseRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.bitRecovery, .codeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact bitCertificate
    · exact codeCertificate
  exact
    certifyRoute context .phaseRecovery phaseRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem exact_supported_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (bitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bitRecovery)
    (phaseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .phaseRecovery)
    (calculation :
      context.framework.ArbitraryDecoherenceRecoveryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSupportedRecovery := by
  have calculationClaim :=
    atomClaim context .arbitraryCalculation .arbitraryDecoherenceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom exactRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateArbitraryDecoherence, .deriveExactRecovery]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateArbitraryDecoherence
        .arbitraryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveExactRecovery
        [.phaseResult, .arbitraryCalculation] .exactResult
          (by decide)
      intro premises
      have twoBasisFromPremises := atomOfPremise context
        [.phaseResult, .arbitraryCalculation] premises .phaseResult
          .establishedTwoBasisCorrection (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.phaseResult, .arbitraryCalculation] premises
          .arbitraryCalculation .arbitraryDecoherenceCalculation
            (by simp) (by rfl)
      exact atomClaim context .exactResult .establishedExactRecovery
        (by rfl)
        (context.framework
          |>.two_basis_decoding_restores_arbitrary_supported_decoherence
            twoBasisFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds exactRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.phaseRecovery, .bitRecovery, .codeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact phaseCertificate
    · exact bitCertificate
    · exact codeCertificate
  exact
    certifyRoute context .exactSupportedRecovery exactRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem asymptotic_existence_route_is_semantically_realized
    (context : SemanticContext T)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (bitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bitRecovery)
    (phaseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .phaseRecovery)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSupportedRecovery)
    (calculation : context.framework.WeaklySelfDualExistenceCalculation)
    (formula : context.framework.AsymptoticEntropySourceFormulaAt) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .asymptoticExistence := by
  have calculationClaim :=
    atomClaim context .existenceCalculation
      .weaklySelfDualExistenceCalculation (by rfl) calculation
  have formulaClaim :=
    atomClaim context .entropyRateFormula
      .asymptoticBinaryEntropyRateFormula (by rfl) formula
  have stepsSound :
      argument.StepsSound context.interpretAtom existenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateWeaklySelfDualExistence,
        .retainAsymptoticEntropyRateFormula, .deriveAsymptoticExistence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateWeaklySelfDualExistence .existenceCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .retainAsymptoticEntropyRateFormula .entropyRateFormula
          (by decide) formulaClaim
    · apply certifyPremiseAwareStep context .deriveAsymptoticExistence
        [.exactResult, .existenceCalculation, .entropyRateFormula]
          .existenceResult
          (by decide)
      intro premises
      have exactRecoveryFromPremises := atomOfPremise context
        [.exactResult, .existenceCalculation, .entropyRateFormula]
          premises .exactResult .establishedExactRecovery (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.exactResult, .existenceCalculation, .entropyRateFormula] premises
          .existenceCalculation .weaklySelfDualExistenceCalculation
            (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.exactResult, .existenceCalculation, .entropyRateFormula] premises
          .entropyRateFormula .asymptoticBinaryEntropyRateFormula
            (by simp) (by rfl)
      exact atomClaim context .existenceResult
        .establishedAsymptoticExistence (by rfl)
        (context.framework
          |>.weakly_self_dual_counting_proves_nonconstructive_asymptotic_codes
            exactRecoveryFromPremises calculationFromPremises
              formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds existenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.exactSupportedRecovery, .phaseRecovery,
          .bitRecovery, .codeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact exactCertificate
    · exact phaseCertificate
    · exact bitCertificate
    · exact codeCertificate
  exact
    certifyRoute context .asymptoticExistence existenceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem memoryless_channel_fidelity_route_is_semantically_realized
    (context : SemanticContext T)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (bitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bitRecovery)
    (phaseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .phaseRecovery)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSupportedRecovery)
    (independent :
      context.framework.channelActsIndependentlyOnQubitsAt
        context.framework.memorylessChannel context.framework.channelRegime)
    (singleFidelity :
      context.framework.singleQubitWorstCaseFidelitySpecifiedAt
        context.framework.memorylessChannel context.framework.channelRegime)
    (calculation : context.framework.MemorylessChannelCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .memorylessChannelFidelity := by
  have independentClaim :=
    atomClaim context .independentChannel .independentChannelAssumption
      (by rfl) independent
  have singleFidelityClaim :=
    atomClaim context .singleFidelity .singleQubitFidelityAssumption
      (by rfl) singleFidelity
  have calculationClaim :=
    atomClaim context .channelCalculation .memorylessChannelCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom channelRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIndependentChannel, .stateSingleQubitFidelity,
        .calculateMemorylessChannel, .deriveChannelFidelity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateIndependentChannel
        .independentChannel (by decide) independentClaim
    · exact certifyPremiseFreeStep context .stateSingleQubitFidelity
        .singleFidelity (by decide) singleFidelityClaim
    · exact certifyPremiseFreeStep context .calculateMemorylessChannel
        .channelCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveChannelFidelity
        [.exactResult, .independentChannel, .singleFidelity,
          .channelCalculation]
        .channelResult (by decide)
      intro premises
      have exactRecoveryFromPremises := atomOfPremise context
        [.exactResult, .independentChannel, .singleFidelity,
          .channelCalculation] premises .exactResult
            .establishedExactRecovery (by simp) (by rfl)
      have independentFromPremises := atomOfPremise context
        [.exactResult, .independentChannel, .singleFidelity,
          .channelCalculation] premises .independentChannel
            .independentChannelAssumption (by simp) (by rfl)
      have singleFidelityFromPremises := atomOfPremise context
        [.exactResult, .independentChannel, .singleFidelity,
          .channelCalculation] premises .singleFidelity
            .singleQubitFidelityAssumption (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.exactResult, .independentChannel, .singleFidelity,
          .channelCalculation] premises .channelCalculation
            .memorylessChannelCalculation (by simp) (by rfl)
      exact atomClaim context .channelResult
        .establishedChannelFidelity (by rfl)
        (context.framework
          |>.independent_channel_errors_give_high_fidelity_encoded_transmission
            exactRecoveryFromPremises independentFromPremises
              singleFidelityFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds channelRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.exactSupportedRecovery, .phaseRecovery,
          .bitRecovery, .codeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact exactCertificate
    · exact phaseCertificate
    · exact bitCertificate
    · exact codeCertificate
  exact
    certifyRoute context .memorylessChannelFidelity channelRoute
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
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (bitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .bitRecovery)
    (phaseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .phaseRecovery)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSupportedRecovery)
    (existenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .asymptoticExistence)
    (channelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .memorylessChannelFidelity)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedScope) :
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
      [.exactResult, .existenceResult, .channelResult, .scope]
      .completeResult (by decide)
    intro premises
    have exactRecoveryFromPremises := atomOfPremise context
      [.exactResult, .existenceResult, .channelResult, .scope] premises
        .exactResult .establishedExactRecovery (by simp) (by rfl)
    have existenceFromPremises := atomOfPremise context
      [.exactResult, .existenceResult, .channelResult, .scope] premises
        .existenceResult .establishedAsymptoticExistence
          (by simp) (by rfl)
    have channelFromPremises := atomOfPremise context
      [.exactResult, .existenceResult, .channelResult, .scope] premises
        .channelResult .establishedChannelFidelity (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.exactResult, .existenceResult, .channelResult, .scope] premises
        .scope .qualifiedScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.recovery_existence_channel_and_scope_assemble_complete_result
          exactRecoveryFromPremises existenceFromPremises
            channelFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.exactSupportedRecovery, .asymptoticExistence,
          .memorylessChannelFidelity, .qualifiedScope,
          .phaseRecovery, .bitRecovery, .codeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exactCertificate
    · exact existenceCertificate
    · exact channelCertificate
    · exact scopeCertificate
    · exact phaseCertificate
    · exact bitCertificate
    · exact codeCertificate
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.QuantumCodeSetup)
    (basisCalculation : context.framework.TwoBasisCodeCalculation)
    (decoherence : context.framework.DeclaredSupportedDecoherence)
    (bitCalculation : context.framework.BitSyndromeCalculation)
    (phaseCalculation : context.framework.PhaseSyndromeCalculation)
    (arbitraryCalculation :
      context.framework.ArbitraryDecoherenceRecoveryCalculation)
    (existenceCalculation :
      context.framework.WeaklySelfDualExistenceCalculation)
    (entropyFormula : context.framework.AsymptoticEntropySourceFormulaAt)
    (independent :
      context.framework.channelActsIndependentlyOnQubitsAt
        context.framework.memorylessChannel context.framework.channelRegime)
    (singleFidelity :
      context.framework.singleQubitWorstCaseFidelitySpecifiedAt
        context.framework.memorylessChannel context.framework.channelRegime)
    (channelCalculation : context.framework.MemorylessChannelCalculation)
    (scope : context.framework.QualifiedScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have code :=
    code_construction_route_is_semantically_realized
      context setup basisCalculation
  have bit :=
    bit_recovery_route_is_semantically_realized
      context code decoherence bitCalculation
  have phase :=
    phase_recovery_route_is_semantically_realized
      context code bit phaseCalculation
  have exactRecovery :=
    exact_supported_recovery_route_is_semantically_realized
      context code bit phase arbitraryCalculation
  have existence :=
    asymptotic_existence_route_is_semantically_realized
      context code bit phase exactRecovery existenceCalculation entropyFormula
  have channel :=
    memoryless_channel_fidelity_route_is_semantically_realized
      context code bit phase exactRecovery independent singleFidelity
        channelCalculation
  have qualifiedScope :=
    qualified_scope_route_is_semantically_realized context scope
  have complete :=
    complete_scoped_result_route_is_semantically_realized
      context code bit phase exactRecovery existence channel qualifiedScope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.codeConstruction, .bitRecovery, .phaseRecovery,
      .exactSupportedRecovery, .asymptoticExistence,
      .memorylessChannelFidelity, .qualifiedScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact code
  · exact bit
  · exact phase
  · exact exactRecovery
  · exact existence
  · exact channel
  · exact qualifiedScope
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.CalderbankShor1996
