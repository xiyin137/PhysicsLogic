import PhysicsLogic.Papers.Steane1996
import PhysicsLogic.Papers.Steane1996.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Steane 1996

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Steane1996

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : SteaneTypes) where
  framework : QuantumComputerFramework T

namespace SemanticContext

variable {T : SteaneTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .interferenceSetup =>
      context.framework.MultipleParticleInterferenceSetup
  | .parityInterferenceCalculation =>
      context.framework.ParityInterferenceCalculation
  | .establishedParityInterpretation =>
      context.framework.EstablishedParityInterpretation
  | .codeConstructionSetup => context.framework.CodeConstructionSetup
  | .cosetCodeCalculation =>
      context.framework.CosetCodeConstructionCalculation
  | .establishedCosetCode =>
      context.framework.EstablishedCosetCodeConstruction
  | .declaredSupportedDefection =>
      context.framework.DeclaredSupportedDefection
  | .basisOneRecoveryCalculation =>
      context.framework.BasisOneRecoveryCalculation
  | .establishedBasisOneRecovery =>
      context.framework.EstablishedBasisOneRecovery
  | .basisTwoRecoveryCalculation =>
      context.framework.BasisTwoRecoveryCalculation
  | .establishedTwoBasisReduction =>
      context.framework.EstablishedTwoBasisDefectionReduction
  | .exactRestorationCalculation =>
      context.framework.ExactRestorationCalculation
  | .establishedExactRecovery =>
      context.framework.EstablishedExactArbitraryDefectionRecovery
  | .hammingAndClassicalExistenceBounds =>
      context.framework.hammingUpperRateBoundCalculatedAt
          context.framework.quantumRate context.framework.distanceOne
            context.framework.distanceTwo context.framework.asymptoticRegime ∧
        context.framework.gilbertVarshamovClassicalExistenceBoundAt
            context.framework.codeCPlusK context.framework.distanceOne
              context.framework.asymptoticRegime ∧
          context.framework.gilbertVarshamovClassicalExistenceBoundAt
            context.framework.dualC context.framework.distanceTwo
              context.framework.asymptoticRegime
  | .binaryEntropyHammingRateFormula =>
      context.framework.HammingEntropySourceFormulaAt
  | .simultaneousDualExistenceConjecture =>
      context.framework.simultaneousDualCodeExistenceConjecturedAt
        context.framework.codeCPlusK context.framework.dualC
          context.framework.distanceOne context.framework.distanceTwo
            context.framework.asymptoticRegime
  | .equalDistanceExistenceProof =>
      context.framework.equalDistanceWeaklySelfDualExistenceProvedAt
        context.framework.codeCPlusK context.framework.dualC
          context.framework.distanceOne context.framework.asymptoticRegime
  | .equalDistanceInverseEntropyWindowFormula =>
      context.framework.equalDistanceWeaklySelfDualExistenceProvedAt
          context.framework.codeCPlusK context.framework.dualC
            context.framework.distanceOne context.framework.asymptoticRegime ∧
        context.framework.HammingEntropySourceFormulaAt ∧
          context.framework.EqualDistanceEntropyWindowSourceFormulaAt
  | .conditionalQuantumRateConclusion =>
      context.framework.HammingEntropySourceFormulaAt ∧
        context.framework.gilbertVarshamovClassicalExistenceBoundAt
            context.framework.codeCPlusK context.framework.distanceOne
              context.framework.asymptoticRegime ∧
          context.framework.gilbertVarshamovClassicalExistenceBoundAt
              context.framework.dualC context.framework.distanceTwo
                context.framework.asymptoticRegime ∧
            context.framework.simultaneousDualCodeExistenceConjecturedAt
                context.framework.codeCPlusK context.framework.dualC
                  context.framework.distanceOne context.framework.distanceTwo
                    context.framework.asymptoticRegime ∧
              context.framework.ConditionalGilbertVarshamovEntropySourceFormulaAt ∧
                context.framework.lowerQuantumRateBoundDerivedConditionallyAt
                    context.framework.quantumRate context.framework.distanceOne
                      context.framework.distanceTwo context.framework.asymptoticRegime ∧
                  ¬context.framework.fullNoisyQuantumChannelCapacityEstablishedAt
                    context.framework.asymptoticRegime
  | .completeRateScope => context.framework.RateBoundsAndExistenceScope
  | .stochasticDefectionAssumption =>
      context.framework.stochasticDefectionModelAssumedAt
        context.framework.stochasticErrorModel
          context.framework.computationRegime
  | .independentDefectionAssumption =>
      context.framework.differentQubitsDefectIndependentlyAt
        context.framework.stochasticErrorModel
          context.framework.computationRegime
  | .noiselessCorrectionAssumption =>
      context.framework.errorCorrectionIntroducesNoAdditionalDefectionAt
        context.framework.basisOneRecovery context.framework.basisTwoRecovery
          context.framework.computationRegime
  | .stochasticReliabilityCalculation =>
      context.framework.StochasticReliabilityCalculation
  | .establishedModelConditionalReliability =>
      context.framework.EstablishedModelConditionalReliability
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

theorem parity_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MultipleParticleInterferenceSetup)
    (calculation : context.framework.ParityInterferenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityInterpretation := by
  have setupClaim :=
    atomClaim context .interferenceSetup .interferenceSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .parityCalculation .parityInterferenceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom parityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInterferenceSetup, .calculateParityInterference,
        .deriveParityInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateInterferenceSetup
        .interferenceSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateParityInterference
        .parityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveParityInterpretation
        [.interferenceSetup, .parityCalculation] .parityResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.interferenceSetup, .parityCalculation] premises
          .interferenceSetup .interferenceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.interferenceSetup, .parityCalculation] premises
          .parityCalculation .parityInterferenceCalculation
            (by simp) (by rfl)
      exact atomClaim context .parityResult
        .establishedParityInterpretation (by rfl)
        (context.framework
          |>.global_parity_carries_interference_hidden_from_proper_subsets
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .parityInterpretation parityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem code_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CodeConstructionSetup)
    (calculation : context.framework.CosetCodeConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .codeConstruction := by
  have setupClaim :=
    atomClaim context .codeSetup .codeConstructionSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .codeCalculation .cosetCodeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom codeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCodeConstruction, .calculateCosetCode, .deriveCosetCode]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCodeConstruction
        .codeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateCosetCode
        .codeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCosetCode
        [.codeSetup, .codeCalculation] .codeResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.codeSetup, .codeCalculation] premises .codeSetup
          .codeConstructionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.codeSetup, .codeCalculation] premises .codeCalculation
          .cosetCodeCalculation (by simp) (by rfl)
      exact atomClaim context .codeResult .establishedCosetCode
        (by rfl)
        (context.framework
          |>.theorem_five_constructs_coset_code_and_physical_correction_procedures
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

theorem basis_one_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (defection : context.framework.DeclaredSupportedDefection)
    (calculation : context.framework.BasisOneRecoveryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .basisOneRecovery := by
  have defectionClaim :=
    atomClaim context .supportedDefection .declaredSupportedDefection
      (by rfl) defection
  have calculationClaim :=
    atomClaim context .basisOneCalculation .basisOneRecoveryCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom firstBasisRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSupportedDefection, .calculateBasisOneRecovery,
        .deriveBasisOneRecovery]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSupportedDefection
        .supportedDefection (by decide) defectionClaim
    · exact certifyPremiseFreeStep context .calculateBasisOneRecovery
        .basisOneCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveBasisOneRecovery
        [.codeResult, .supportedDefection, .basisOneCalculation]
        .basisOneResult (by decide)
      intro premises
      have constructionFromPremises := atomOfPremise context
        [.codeResult, .supportedDefection, .basisOneCalculation]
          premises .codeResult .establishedCosetCode
            (by simp) (by rfl)
      have defectionFromPremises := atomOfPremise context
        [.codeResult, .supportedDefection, .basisOneCalculation]
          premises .supportedDefection .declaredSupportedDefection
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.codeResult, .supportedDefection, .basisOneCalculation]
          premises .basisOneCalculation .basisOneRecoveryCalculation
            (by simp) (by rfl)
      exact atomClaim context .basisOneResult
        .establishedBasisOneRecovery (by rfl)
        (context.framework
          |>.first_basis_correction_repairs_all_cosets_without_reading_logical_state
            constructionFromPremises defectionFromPremises
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds firstBasisRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.codeConstruction]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ codeCertificate
  exact
    certifyRoute context .basisOneRecovery firstBasisRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem two_basis_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (firstBasisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .basisOneRecovery)
    (calculation : context.framework.BasisTwoRecoveryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoBasisReduction := by
  have calculationClaim :=
    atomClaim context .basisTwoCalculation .basisTwoRecoveryCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom twoBasisRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateBasisTwoRecovery, .deriveTwoBasisReduction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateBasisTwoRecovery
        .basisTwoCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTwoBasisReduction
        [.basisOneResult, .basisTwoCalculation] .basisTwoResult
          (by decide)
      intro premises
      have firstBasisFromPremises := atomOfPremise context
        [.basisOneResult, .basisTwoCalculation] premises
          .basisOneResult .establishedBasisOneRecovery
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.basisOneResult, .basisTwoCalculation] premises
          .basisTwoCalculation .basisTwoRecoveryCalculation
            (by simp) (by rfl)
      exact atomClaim context .basisTwoResult
        .establishedTwoBasisReduction (by rfl)
        (context.framework
          |>.second_basis_correction_reduces_arbitrary_supported_defection
            firstBasisFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoBasisRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.basisOneRecovery, .codeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact firstBasisCertificate
    · exact codeCertificate
  exact
    certifyRoute context .twoBasisReduction twoBasisRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem exact_arbitrary_recovery_route_is_semantically_realized
    (context : SemanticContext T)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (firstBasisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .basisOneRecovery)
    (twoBasisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoBasisReduction)
    (calculation : context.framework.ExactRestorationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactArbitraryRecovery := by
  have calculationClaim :=
    atomClaim context .restorationCalculation .exactRestorationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom exactRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateExactRestoration, .deriveExactRecovery]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateExactRestoration
        .restorationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveExactRecovery
        [.basisTwoResult, .restorationCalculation] .exactResult
          (by decide)
      intro premises
      have twoBasisFromPremises := atomOfPremise context
        [.basisTwoResult, .restorationCalculation] premises
          .basisTwoResult .establishedTwoBasisReduction
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.basisTwoResult, .restorationCalculation] premises
          .restorationCalculation .exactRestorationCalculation
            (by simp) (by rfl)
      exact atomClaim context .exactResult .establishedExactRecovery
        (by rfl)
        (context.framework
          |>.theorem_six_restores_computer_and_disentangles_environment
            twoBasisFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds exactRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.twoBasisReduction, .basisOneRecovery, .codeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact twoBasisCertificate
    · exact firstBasisCertificate
    · exact codeCertificate
  exact
    certifyRoute context .exactArbitraryRecovery exactRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem rate_bounds_and_existence_route_is_semantically_realized
    (context : SemanticContext T)
    (hammingFormula : context.framework.HammingEntropySourceFormulaAt)
    (upper :
      context.framework.hammingUpperRateBoundCalculatedAt
        context.framework.quantumRate context.framework.distanceOne
          context.framework.distanceTwo context.framework.asymptoticRegime)
    (gvOne :
      context.framework.gilbertVarshamovClassicalExistenceBoundAt
        context.framework.codeCPlusK context.framework.distanceOne
          context.framework.asymptoticRegime)
    (gvTwo :
      context.framework.gilbertVarshamovClassicalExistenceBoundAt
        context.framework.dualC context.framework.distanceTwo
          context.framework.asymptoticRegime)
    (conjecture :
      context.framework.simultaneousDualCodeExistenceConjecturedAt
        context.framework.codeCPlusK context.framework.dualC
          context.framework.distanceOne context.framework.distanceTwo
            context.framework.asymptoticRegime)
    (equalDistanceProof :
      context.framework.equalDistanceWeaklySelfDualExistenceProvedAt
        context.framework.codeCPlusK context.framework.dualC
          context.framework.distanceOne context.framework.asymptoticRegime)
    (equalDistanceWindow :
      context.framework.EqualDistanceEntropyWindowSourceFormulaAt)
    (conditionalFormula :
      context.framework.ConditionalGilbertVarshamovEntropySourceFormulaAt)
    (conditionalLower :
      context.framework.lowerQuantumRateBoundDerivedConditionallyAt
        context.framework.quantumRate context.framework.distanceOne
          context.framework.distanceTwo context.framework.asymptoticRegime)
    (capacityOpen :
      ¬context.framework.fullNoisyQuantumChannelCapacityEstablishedAt
        context.framework.asymptoticRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rateBoundsAndExistence := by
  have bounds : context.interpretAtom .hammingAndClassicalExistenceBounds :=
    ⟨upper, gvOne, gvTwo⟩
  have boundsClaim :=
    atomClaim context .establishedClassicalBounds
      .hammingAndClassicalExistenceBounds (by rfl) bounds
  have hammingFormulaClaim :=
    atomClaim context .entropyHammingFormula
      .binaryEntropyHammingRateFormula (by rfl) hammingFormula
  have conjectureClaim :=
    atomClaim context .generalExistenceConjecture
      .simultaneousDualExistenceConjecture (by rfl) conjecture
  have proofClaim :=
    atomClaim context .equalDistanceProof .equalDistanceExistenceProof
      (by rfl) equalDistanceProof
  have stepsSound :
      argument.StepsSound context.interpretAtom rateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateClassicalBounds, .retainBinaryEntropyHammingFormula,
        .retainGeneralExistenceConjecture, .importEqualDistanceProof,
        .calculateEqualDistanceEntropyWindow, .deriveConditionalQuantumRate,
        .assembleRateScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateClassicalBounds
        .establishedClassicalBounds (by decide) boundsClaim
    · exact certifyPremiseFreeStep context .retainBinaryEntropyHammingFormula
        .entropyHammingFormula (by decide) hammingFormulaClaim
    · exact certifyPremiseFreeStep context
        .retainGeneralExistenceConjecture .generalExistenceConjecture
          (by decide) conjectureClaim
    · exact certifyPremiseFreeStep context .importEqualDistanceProof
        .equalDistanceProof (by decide) proofClaim
    · apply certifyPremiseAwareStep context .calculateEqualDistanceEntropyWindow
        [.entropyHammingFormula, .equalDistanceProof]
          .equalDistanceEntropyWindow (by decide)
      intro premises
      have hammingFromPremises := atomOfPremise context
        [.entropyHammingFormula, .equalDistanceProof] premises
          .entropyHammingFormula .binaryEntropyHammingRateFormula
            (by simp) (by rfl)
      have equalProofFromPremises := atomOfPremise context
        [.entropyHammingFormula, .equalDistanceProof] premises
          .equalDistanceProof .equalDistanceExistenceProof
            (by simp) (by rfl)
      exact atomClaim context .equalDistanceEntropyWindow
        .equalDistanceInverseEntropyWindowFormula (by rfl)
          ⟨equalProofFromPremises, hammingFromPremises, equalDistanceWindow⟩
    · apply certifyPremiseAwareStep context .deriveConditionalQuantumRate
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture] .conditionalRate (by decide)
      intro premises
      have boundsFromPremises := atomOfPremise context
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture] premises .establishedClassicalBounds
            .hammingAndClassicalExistenceBounds (by simp) (by rfl)
      have hammingFromPremises := atomOfPremise context
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture] premises .entropyHammingFormula
            .binaryEntropyHammingRateFormula (by simp) (by rfl)
      have conjectureFromPremises := atomOfPremise context
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture] premises .generalExistenceConjecture
            .simultaneousDualExistenceConjecture (by simp) (by rfl)
      exact atomClaim context .conditionalRate
        .conditionalQuantumRateConclusion (by rfl)
          ⟨hammingFromPremises, boundsFromPremises.2.1,
            boundsFromPremises.2.2, conjectureFromPremises,
            conditionalFormula, conditionalLower, capacityOpen⟩
    · apply certifyPremiseAwareStep context .assembleRateScope
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture, .equalDistanceProof,
          .equalDistanceEntropyWindow, .conditionalRate] .rateScope
            (by decide)
      intro premises
      have boundsFromPremises := atomOfPremise context
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture, .equalDistanceProof,
          .equalDistanceEntropyWindow, .conditionalRate] premises
          .establishedClassicalBounds
            .hammingAndClassicalExistenceBounds (by simp) (by rfl)
      have hammingFormulaFromPremises := atomOfPremise context
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture, .equalDistanceProof,
          .equalDistanceEntropyWindow, .conditionalRate] premises
          .entropyHammingFormula .binaryEntropyHammingRateFormula
            (by simp) (by rfl)
      have conjectureFromPremises := atomOfPremise context
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture, .equalDistanceProof,
          .equalDistanceEntropyWindow, .conditionalRate] premises
          .generalExistenceConjecture
            .simultaneousDualExistenceConjecture (by simp) (by rfl)
      have proofFromPremises := atomOfPremise context
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture, .equalDistanceProof,
          .equalDistanceEntropyWindow, .conditionalRate] premises
          .equalDistanceProof .equalDistanceExistenceProof
            (by simp) (by rfl)
      have equalDistanceWindowFromPremises := atomOfPremise context
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture, .equalDistanceProof,
          .equalDistanceEntropyWindow, .conditionalRate] premises
          .equalDistanceEntropyWindow .equalDistanceInverseEntropyWindowFormula
            (by simp) (by rfl)
      have conditionalFromPremises := atomOfPremise context
        [.establishedClassicalBounds, .entropyHammingFormula,
          .generalExistenceConjecture, .equalDistanceProof,
          .equalDistanceEntropyWindow, .conditionalRate] premises
          .conditionalRate .conditionalQuantumRateConclusion
            (by simp) (by rfl)
      rcases boundsFromPremises with
        ⟨upperFromPremises, gvOneFromPremises, gvTwoFromPremises⟩
      rcases equalDistanceWindowFromPremises with
        ⟨_, _, equalDistanceFormulaFromPremises⟩
      rcases conditionalFromPremises with
        ⟨_, _, _, _, conditionalFormulaFromPremises,
          conditionalLowerFromPremises, capacityOpenFromPremises⟩
      exact atomClaim context .rateScope .completeRateScope (by rfl)
        (context.framework
          |>.rate_analysis_retains_conjecture_and_equal_distance_proof_separately
            hammingFormulaFromPremises upperFromPremises
              gvOneFromPremises gvTwoFromPremises conjectureFromPremises
                proofFromPremises equalDistanceFormulaFromPremises
                  conditionalFormulaFromPremises conditionalLowerFromPremises
                    capacityOpenFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rateRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .rateBoundsAndExistence rateRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem stochastic_reliability_route_is_semantically_realized
    (context : SemanticContext T)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (firstBasisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .basisOneRecovery)
    (twoBasisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoBasisReduction)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactArbitraryRecovery)
    (model :
      context.framework.stochasticDefectionModelAssumedAt
        context.framework.stochasticErrorModel
          context.framework.computationRegime)
    (independent :
      context.framework.differentQubitsDefectIndependentlyAt
        context.framework.stochasticErrorModel
          context.framework.computationRegime)
    (noiselessCorrection :
      context.framework.errorCorrectionIntroducesNoAdditionalDefectionAt
        context.framework.basisOneRecovery context.framework.basisTwoRecovery
          context.framework.computationRegime)
    (calculation : context.framework.StochasticReliabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stochasticReliability := by
  have modelClaim :=
    atomClaim context .stochasticModel .stochasticDefectionAssumption
      (by rfl) model
  have independentClaim :=
    atomClaim context .independentDefection
      .independentDefectionAssumption (by rfl) independent
  have noiselessCorrectionClaim :=
    atomClaim context .noiselessCorrection
      .noiselessCorrectionAssumption (by rfl) noiselessCorrection
  have calculationClaim :=
    atomClaim context .stochasticCalculation
      .stochasticReliabilityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom reliabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStochasticModel, .stateIndependentDefection,
        .stateNoiselessCorrection, .calculateStochasticReliability,
        .deriveModelConditionalReliability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStochasticModel
        .stochasticModel (by decide) modelClaim
    · exact certifyPremiseFreeStep context .stateIndependentDefection
        .independentDefection (by decide) independentClaim
    · exact certifyPremiseFreeStep context .stateNoiselessCorrection
        .noiselessCorrection (by decide) noiselessCorrectionClaim
    · exact certifyPremiseFreeStep context .calculateStochasticReliability
        .stochasticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveModelConditionalReliability
        [.exactResult, .stochasticModel, .independentDefection,
          .noiselessCorrection, .stochasticCalculation]
        .reliabilityResult (by decide)
      intro premises
      have exactRecoveryFromPremises := atomOfPremise context
        [.exactResult, .stochasticModel, .independentDefection,
          .noiselessCorrection, .stochasticCalculation]
          premises .exactResult .establishedExactRecovery
            (by simp) (by rfl)
      have modelFromPremises := atomOfPremise context
        [.exactResult, .stochasticModel, .independentDefection,
          .noiselessCorrection, .stochasticCalculation]
          premises .stochasticModel .stochasticDefectionAssumption
            (by simp) (by rfl)
      have independentFromPremises := atomOfPremise context
        [.exactResult, .stochasticModel, .independentDefection,
          .noiselessCorrection, .stochasticCalculation]
          premises .independentDefection .independentDefectionAssumption
            (by simp) (by rfl)
      have noiselessCorrectionFromPremises := atomOfPremise context
        [.exactResult, .stochasticModel, .independentDefection,
          .noiselessCorrection, .stochasticCalculation]
          premises .noiselessCorrection .noiselessCorrectionAssumption
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.exactResult, .stochasticModel, .independentDefection,
          .noiselessCorrection, .stochasticCalculation]
          premises .stochasticCalculation .stochasticReliabilityCalculation
            (by simp) (by rfl)
      exact atomClaim context .reliabilityResult
        .establishedModelConditionalReliability (by rfl)
        (context.framework
          |>.stochastic_independent_errors_give_conditional_exponential_reliability
            exactRecoveryFromPremises modelFromPremises
              independentFromPremises noiselessCorrectionFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds reliabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.exactArbitraryRecovery, .twoBasisReduction,
          .basisOneRecovery, .codeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact exactCertificate
    · exact twoBasisCertificate
    · exact firstBasisCertificate
    · exact codeCertificate
  exact
    certifyRoute context .stochasticReliability reliabilityRoute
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
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityInterpretation)
    (codeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .codeConstruction)
    (firstBasisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .basisOneRecovery)
    (twoBasisCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .twoBasisReduction)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactArbitraryRecovery)
    (rateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rateBoundsAndExistence)
    (reliabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stochasticReliability)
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
      [.parityResult, .codeResult, .exactResult, .rateScope,
        .reliabilityResult, .scope]
      .completeResult (by decide)
    intro premises
    have parityFromPremises := atomOfPremise context
      [.parityResult, .codeResult, .exactResult, .rateScope,
        .reliabilityResult, .scope] premises .parityResult
          .establishedParityInterpretation (by simp) (by rfl)
    have constructionFromPremises := atomOfPremise context
      [.parityResult, .codeResult, .exactResult, .rateScope,
        .reliabilityResult, .scope] premises .codeResult
          .establishedCosetCode (by simp) (by rfl)
    have recoveryFromPremises := atomOfPremise context
      [.parityResult, .codeResult, .exactResult, .rateScope,
        .reliabilityResult, .scope] premises .exactResult
          .establishedExactRecovery (by simp) (by rfl)
    have ratesFromPremises := atomOfPremise context
      [.parityResult, .codeResult, .exactResult, .rateScope,
        .reliabilityResult, .scope] premises .rateScope
          .completeRateScope (by simp) (by rfl)
    have reliabilityFromPremises := atomOfPremise context
      [.parityResult, .codeResult, .exactResult, .rateScope,
        .reliabilityResult, .scope] premises .reliabilityResult
          .establishedModelConditionalReliability (by simp) (by rfl)
    have scopeFromPremises := atomOfPremise context
      [.parityResult, .codeResult, .exactResult, .rateScope,
        .reliabilityResult, .scope] premises .scope
          .qualifiedScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.interference_recovery_rate_model_and_scope_assemble_complete_result
          parityFromPremises constructionFromPremises recoveryFromPremises
            ratesFromPremises reliabilityFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.parityInterpretation, .codeConstruction,
          .exactArbitraryRecovery, .rateBoundsAndExistence,
          .stochasticReliability, .qualifiedScope,
          .twoBasisReduction, .basisOneRecovery]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact parityCertificate
    · exact codeCertificate
    · exact exactCertificate
    · exact rateCertificate
    · exact reliabilityCertificate
    · exact scopeCertificate
    · exact twoBasisCertificate
    · exact firstBasisCertificate
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (interferenceSetup :
      context.framework.MultipleParticleInterferenceSetup)
    (parityCalculation : context.framework.ParityInterferenceCalculation)
    (codeSetup : context.framework.CodeConstructionSetup)
    (codeCalculation : context.framework.CosetCodeConstructionCalculation)
    (defection : context.framework.DeclaredSupportedDefection)
    (basisOneCalculation : context.framework.BasisOneRecoveryCalculation)
    (basisTwoCalculation : context.framework.BasisTwoRecoveryCalculation)
    (restorationCalculation : context.framework.ExactRestorationCalculation)
    (hammingFormula : context.framework.HammingEntropySourceFormulaAt)
    (upper :
      context.framework.hammingUpperRateBoundCalculatedAt
        context.framework.quantumRate context.framework.distanceOne
          context.framework.distanceTwo context.framework.asymptoticRegime)
    (gvOne :
      context.framework.gilbertVarshamovClassicalExistenceBoundAt
        context.framework.codeCPlusK context.framework.distanceOne
          context.framework.asymptoticRegime)
    (gvTwo :
      context.framework.gilbertVarshamovClassicalExistenceBoundAt
        context.framework.dualC context.framework.distanceTwo
          context.framework.asymptoticRegime)
    (conjecture :
      context.framework.simultaneousDualCodeExistenceConjecturedAt
        context.framework.codeCPlusK context.framework.dualC
          context.framework.distanceOne context.framework.distanceTwo
            context.framework.asymptoticRegime)
    (equalDistanceProof :
      context.framework.equalDistanceWeaklySelfDualExistenceProvedAt
        context.framework.codeCPlusK context.framework.dualC
          context.framework.distanceOne context.framework.asymptoticRegime)
    (equalDistanceWindow :
      context.framework.EqualDistanceEntropyWindowSourceFormulaAt)
    (conditionalFormula :
      context.framework.ConditionalGilbertVarshamovEntropySourceFormulaAt)
    (conditionalLower :
      context.framework.lowerQuantumRateBoundDerivedConditionallyAt
        context.framework.quantumRate context.framework.distanceOne
          context.framework.distanceTwo context.framework.asymptoticRegime)
    (capacityOpen :
      ¬context.framework.fullNoisyQuantumChannelCapacityEstablishedAt
        context.framework.asymptoticRegime)
    (model :
      context.framework.stochasticDefectionModelAssumedAt
        context.framework.stochasticErrorModel
          context.framework.computationRegime)
    (independent :
      context.framework.differentQubitsDefectIndependentlyAt
        context.framework.stochasticErrorModel
          context.framework.computationRegime)
    (noiselessCorrection :
      context.framework.errorCorrectionIntroducesNoAdditionalDefectionAt
        context.framework.basisOneRecovery context.framework.basisTwoRecovery
          context.framework.computationRegime)
    (stochasticCalculation :
      context.framework.StochasticReliabilityCalculation)
    (scope : context.framework.QualifiedScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have parity :=
    parity_interpretation_route_is_semantically_realized
      context interferenceSetup parityCalculation
  have code :=
    code_construction_route_is_semantically_realized
      context codeSetup codeCalculation
  have firstBasis :=
    basis_one_recovery_route_is_semantically_realized
      context code defection basisOneCalculation
  have twoBasis :=
    two_basis_reduction_route_is_semantically_realized
      context code firstBasis basisTwoCalculation
  have exactRecovery :=
    exact_arbitrary_recovery_route_is_semantically_realized
      context code firstBasis twoBasis restorationCalculation
  have rates :=
    rate_bounds_and_existence_route_is_semantically_realized
      context hammingFormula upper gvOne gvTwo conjecture equalDistanceProof
        equalDistanceWindow conditionalFormula conditionalLower capacityOpen
  have reliability :=
    stochastic_reliability_route_is_semantically_realized
      context code firstBasis twoBasis exactRecovery model independent
        noiselessCorrection stochasticCalculation
  have qualifiedScope :=
    qualified_scope_route_is_semantically_realized context scope
  have complete :=
    complete_scoped_result_route_is_semantically_realized
      context parity code firstBasis twoBasis exactRecovery rates
        reliability qualifiedScope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.parityInterpretation, .codeConstruction, .basisOneRecovery,
      .twoBasisReduction, .exactArbitraryRecovery,
      .rateBoundsAndExistence, .stochasticReliability,
      .qualifiedScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact parity
  · exact code
  · exact firstBasis
  · exact twoBasis
  · exact exactRecovery
  · exact rates
  · exact reliability
  · exact qualifiedScope
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Steane1996
