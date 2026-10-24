import PhysicsLogic.Papers.Steane1996.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Steane's 1996 Quantum Error Correction

Independently reviewed ledgers distinguish global parity interference, coset
code construction, complementary recovery calculations, exact environmental
decoupling, conjectural general code existence, the proved equal-distance
case, stochastic independent errors, noiseless correction, and open scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Steane1996

open PhysicsLogic.Logic
open PhysicsLogic.Framework.CoherentQuantumRecovery

namespace Fidelity

open PhysicsLogic.Framework.CoherentQuantumRecovery.Countermodels

def parityInterpretationDependencySteps : List StepId :=
  [.deriveParityInterpretation, .stateInterferenceSetup,
    .calculateParityInterference]

def codeConstructionDependencySteps : List StepId :=
  [.deriveCosetCode, .stateCodeConstruction, .calculateCosetCode]

def basisOneRecoveryDependencySteps : List StepId :=
  [.deriveBasisOneRecovery, .deriveCosetCode, .stateCodeConstruction,
    .calculateCosetCode, .stateSupportedDefection,
    .calculateBasisOneRecovery]

def twoBasisReductionDependencySteps : List StepId :=
  [.deriveTwoBasisReduction, .deriveBasisOneRecovery, .deriveCosetCode,
    .stateCodeConstruction, .calculateCosetCode, .stateSupportedDefection,
    .calculateBasisOneRecovery, .calculateBasisTwoRecovery]

def exactRecoveryDependencySteps : List StepId :=
  [.deriveExactRecovery, .deriveTwoBasisReduction, .deriveBasisOneRecovery,
    .deriveCosetCode, .stateCodeConstruction, .calculateCosetCode,
    .stateSupportedDefection, .calculateBasisOneRecovery,
    .calculateBasisTwoRecovery, .calculateExactRestoration]

def rateAndExistenceScopeDependencySteps : List StepId :=
  [.assembleRateScope, .calculateClassicalBounds,
    .retainBinaryEntropyHammingFormula, .retainGeneralExistenceConjecture,
    .importEqualDistanceProof, .calculateEqualDistanceEntropyWindow,
    .deriveConditionalQuantumRate]

def stochasticReliabilityDependencySteps : List StepId :=
  [.deriveModelConditionalReliability, .deriveExactRecovery,
    .deriveTwoBasisReduction, .deriveBasisOneRecovery, .deriveCosetCode,
    .stateCodeConstruction, .calculateCosetCode, .stateSupportedDefection,
    .calculateBasisOneRecovery, .calculateBasisTwoRecovery,
    .calculateExactRestoration, .stateStochasticModel,
    .stateIndependentDefection, .stateNoiselessCorrection,
    .calculateStochasticReliability]

def qualifiedScopeDependencySteps : List StepId :=
  [.retainQualifiedScope]

def completeScopedPaperDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveParityInterpretation,
    .stateInterferenceSetup, .calculateParityInterference, .deriveCosetCode,
    .stateCodeConstruction, .calculateCosetCode, .deriveExactRecovery,
    .deriveTwoBasisReduction, .deriveBasisOneRecovery,
    .stateSupportedDefection, .calculateBasisOneRecovery,
    .calculateBasisTwoRecovery, .calculateExactRestoration,
    .assembleRateScope, .calculateClassicalBounds,
    .retainBinaryEntropyHammingFormula, .retainGeneralExistenceConjecture,
    .importEqualDistanceProof, .calculateEqualDistanceEntropyWindow,
    .deriveConditionalQuantumRate, .deriveModelConditionalReliability,
    .stateStochasticModel, .stateIndependentDefection,
    .stateNoiselessCorrection, .calculateStochasticReliability,
    .retainQualifiedScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .parityResult,
     expectedSteps := parityInterpretationDependencySteps },
   { claim := .codeResult,
     expectedSteps := codeConstructionDependencySteps },
   { claim := .basisOneResult,
     expectedSteps := basisOneRecoveryDependencySteps },
   { claim := .basisTwoResult,
     expectedSteps := twoBasisReductionDependencySteps },
   { claim := .exactResult,
     expectedSteps := exactRecoveryDependencySteps },
   { claim := .entropyHammingFormula,
     expectedSteps := [.retainBinaryEntropyHammingFormula] },
   { claim := .equalDistanceEntropyWindow,
     expectedSteps := [.calculateEqualDistanceEntropyWindow,
       .retainBinaryEntropyHammingFormula, .importEqualDistanceProof] },
   { claim := .rateScope,
     expectedSteps := rateAndExistenceScopeDependencySteps },
   { claim := .reliabilityResult,
     expectedSteps := stochasticReliabilityDependencySteps },
   { claim := .scope,
     expectedSteps := qualifiedScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedPaperDependencySteps },
   { claim := .conditionalRate,
     expectedSteps :=
       [.deriveConditionalQuantumRate, .calculateClassicalBounds,
         .retainBinaryEntropyHammingFormula,
         .retainGeneralExistenceConjecture] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .parityResult,
     expectedStatuses :=
       [.interpretiveInference, .physicalPrinciple, .paperDerivation] },
   { claim := .codeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .basisOneResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .basisTwoResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .exactResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .entropyHammingFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .equalDistanceEntropyWindow,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .rateScope,
     expectedStatuses :=
       [.paperDerivation, .importedResult, .authorExpectation,
         .controlledApproximation] },
   { claim := .reliabilityResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.paperDerivation, .interpretiveInference, .physicalPrinciple,
         .importedResult, .authorExpectation, .controlledApproximation,
         .openObligation] },
   { claim := .conditionalRate,
     expectedStatuses :=
       [.controlledApproximation, .importedResult, .paperDerivation,
         .authorExpectation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .parityInterpretation, expectedRoutes := [] },
   { route := .codeConstruction, expectedRoutes := [] },
   { route := .basisOneRecovery, expectedRoutes := [.codeConstruction] },
   { route := .twoBasisReduction, expectedRoutes := [.basisOneRecovery] },
   { route := .exactArbitraryRecovery,
     expectedRoutes := [.twoBasisReduction] },
   { route := .rateBoundsAndExistence, expectedRoutes := [] },
   { route := .stochasticReliability,
     expectedRoutes := [.exactArbitraryRecovery] },
   { route := .qualifiedScope, expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes := [.parityInterpretation, .codeConstruction,
       .exactArbitraryRecovery, .rateBoundsAndExistence,
       .stochasticReliability, .qualifiedScope] }]

inductive BoundaryId where
  | parityInterferenceNotCodeConstruction
  | provedEqualDistanceNotGeneralExistenceConjecture
  | namedQuantumRateNotHammingEntropyFormula
  | conjecturalRateWindowNotGeneralCodeExistence
  | quantumRateWindowNotNoisyChannelCapacity
  | noiselessExactRecoveryNotNoisyCorrectionAnalysis
  | namedComplementaryReductionNotSignedSyndromeFormula
  | selectedEncodingNotSyndromeRecovery
  | amplitudeRecoveryNotPhaseRecovery
  | twoNamedRecoveryStagesNotArbitraryErrorReduction
  | theoryModelGroundingNotExactRecoveryRoute
  | booleanCodeCertificateNotActualParityMatrix
  | privacyFlagNotActualRecordedSyndrome
  | singleErrorSyndromeNotTwoErrorRecovery
  | eightTermSupportNotDistinctLogicalCosets
  | basisDensityRecoveryNotQuantumCoherence
  | privateRecordProbabilitiesNotQuantumCoherence
  | correctLocalMarginalsNotReferenceEntanglement
  | noiseDecouplingNotReferenceSeparability
deriving DecidableEq, Repr

open QuantumComputerFramework.Countermodels
open BinaryEntropyRateBoundsReadout.Countermodels
open PhysicsLogic.Framework.ExactQuantumErrorRecoveryContext.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .parityInterferenceNotCodeConstruction =>
      PaperFidelity.Separates
        globalParityWithoutCodeConstruction.HasGlobalParityInterference
        globalParityWithoutCodeConstruction.HasErrorCorrectingCode
  | .provedEqualDistanceNotGeneralExistenceConjecture =>
      PaperFidelity.Separates
        equalDistanceWithoutGeneralPairs.HasEqualDistanceExistence
        equalDistanceWithoutGeneralPairs.HasGeneralRelatedCodeExistence
  | .namedQuantumRateNotHammingEntropyFormula =>
      PaperFidelity.Separates
        (NamedCodeRateAt namedRateWithoutPrintedBound)
        namedRateWithoutPrintedBound.EstablishedUpperSourceFormulaAt
  | .conjecturalRateWindowNotGeneralCodeExistence =>
      PaperFidelity.Separates
        (ReducedRateExistenceReadout.HasNumericalQuantumRateWindow
            conditionalRateWindowWithoutExistenceOrCapacity ∧
          ReducedRateExistenceReadout.HasGeneralRelatedCodeConjecture
            conditionalRateWindowWithoutExistenceOrCapacity)
        (ReducedRateExistenceReadout.HasProvedGeneralRelatedCodeExistence
          conditionalRateWindowWithoutExistenceOrCapacity)
  | .quantumRateWindowNotNoisyChannelCapacity =>
      PaperFidelity.Separates
        (ReducedRateExistenceReadout.HasNumericalQuantumRateWindow
          conditionalRateWindowWithoutExistenceOrCapacity)
        (ReducedRateExistenceReadout.HasEstablishedNoisyChannelCapacity
          conditionalRateWindowWithoutExistenceOrCapacity)
  | .noiselessExactRecoveryNotNoisyCorrectionAnalysis =>
      PaperFidelity.Separates
        exactTwoBasisRecoveryWithoutNoiseAnalysis.HasNoiselessExactRecovery
        exactTwoBasisRecoveryWithoutNoiseAnalysis.HasAnalyzedNoisyCorrection
  | .namedComplementaryReductionNotSignedSyndromeFormula =>
      PaperFidelity.Separates
        wrongSignedSyndromeSum.HasComplementaryBasisReductionData
        wrongSignedSyndromeSum.RetainsEquationCij
  | .selectedEncodingNotSyndromeRecovery =>
      PaperFidelity.Separates
        (encodingWithoutSyndrome.SelectedEncodingAt
            (testModel encodingWithoutSyndrome) ∧
          encodingWithoutSyndrome.DeclaredCorrectableErrorAt
            (testModel encodingWithoutSyndrome))
        (encodingWithoutSyndrome.EstablishedAmplitudeRecoveryAt
          (testModel encodingWithoutSyndrome))
  | .amplitudeRecoveryNotPhaseRecovery =>
      PaperFidelity.Separates
        (amplitudeOnly.EstablishedAmplitudeRecoveryAt
          (testModel amplitudeOnly))
        (amplitudeOnly.EstablishedTwoBasisRecoveryAt
          (testModel amplitudeOnly))
  | .twoNamedRecoveryStagesNotArbitraryErrorReduction =>
      PaperFidelity.Separates
        (twoStagesWithoutReduction.EstablishedTwoBasisRecoveryAt
          (testModel twoStagesWithoutReduction))
        (twoStagesWithoutReduction.EstablishedArbitraryErrorReductionAt
          (testModel twoStagesWithoutReduction))
  | .theoryModelGroundingNotExactRecoveryRoute =>
      PaperFidelity.Separates
        (encodingWithoutSyndrome.TheoryModelGroundingAt
          allClaimsDeclaredTrue () () (testModel encodingWithoutSyndrome))
        (encodingWithoutSyndrome.ExactQuantumErrorRecoveryRouteApplicableAt
          (testModel encodingWithoutSyndrome))
  | .booleanCodeCertificateNotActualParityMatrix =>
      PaperFidelity.Separates
        (physicalQecSteaneFalseParityMatrixControl.nestedCodeInclusion = true ∧
          physicalQecSteaneFalseParityMatrixControl.dualCodeOrthogonality = true)
        (PhysicalSourceCssCodeRealizationAt
          physicalQecSteaneFalseParityMatrixControl)
  | .privacyFlagNotActualRecordedSyndrome =>
      PaperFidelity.Separates
        (physicalQecSteaneFalseAmplitudeSyndromeRecordControl.amplitudeSyndromeRevealsLogicalState =
          false)
        (PhysicalSourceCssCodeRealizationAt
          physicalQecSteaneFalseAmplitudeSyndromeRecordControl)
  | .singleErrorSyndromeNotTwoErrorRecovery =>
      PaperFidelity.Separates
        (physicalSevenBitWeight
              (physicalCssFirstTwoQubitErrorWord
                .steane1996CosetParityChecks) = 2 ∧
          physicalCssSyndrome .steane1996CosetParityChecks
                (physicalCssFirstTwoQubitErrorWord
                  .steane1996CosetParityChecks) =
            physicalCssErrorSyndrome .steane1996CosetParityChecks
              .thirdQubit)
        (physicalCssSyndromeRecovery .steane1996CosetParityChecks
              (physicalCssFirstTwoQubitErrorWord
                .steane1996CosetParityChecks) =
          physicalCssLogicalCosetWord .steane1996CosetParityChecks
            .zero .zero)
  | .eightTermSupportNotDistinctLogicalCosets =>
      PaperFidelity.Separates
        (physicalQecSteaneLogicalCosetsMixedControl.computationalCodewordTermCount =
          8)
        (PhysicalSteaneDualCosetCodeAt
          physicalQecSteaneLogicalCosetsMixedControl)
  | .basisDensityRecoveryNotQuantumCoherence =>
      PaperFidelity.Separates
        (IsometricMatrixAt basisRecording ∧ squaredNorm coherentState = 1 ∧
          squaredNorm (liftMatrix basisRecording coherentState) = 1 ∧
          BasisDensitiesRestoredAt basisRecording)
        (SelectedCoherenceRestoredAt basisRecording)
  | .privateRecordProbabilitiesNotQuantumCoherence =>
      PaperFidelity.Separates
        (IsometricMatrixAt phaseError ∧ squaredNorm coherentState = 1 ∧
          squaredNorm (liftMatrix phaseError coherentState) = 1 ∧
          BasisDensitiesRestoredAt phaseError ∧ StateIndependentRecordProbabilitiesAt phaseError)
        (SelectedCoherenceRestoredAt phaseError)
  | .correctLocalMarginalsNotReferenceEntanglement =>
      PaperFidelity.Separates
        BasisDensityAndLocalMarginalChecksAt
        (¬PhysicsLogic.Framework.FiniteQuantumState.Separable recordedReferencePair)
  | .noiseDecouplingNotReferenceSeparability =>
      PaperFidelity.Separates
        NoiseEnvironmentDecoupledAt
        (PhysicsLogic.Framework.FiniteQuantumState.Separable
          (PhysicsLogic.Framework.FiniteQuantumState.partialTraceRight decoupledReferenceParent))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | parityInterferenceNotCodeConstruction =>
      exact parity_interference_does_not_itself_construct_an_error_correcting_code
  | provedEqualDistanceNotGeneralExistenceConjecture =>
      exact equal_distance_existence_does_not_logically_discharge_general_conjecture
  | namedQuantumRateNotHammingEntropyFormula =>
      exact named_quantum_rate_does_not_supply_hamming_entropy_formula
  | conjecturalRateWindowNotGeneralCodeExistence =>
      obtain ⟨window, conjecture, notProved⟩ :=
        conditional_entropy_window_does_not_prove_general_code_existence
      exact ⟨⟨window, conjecture⟩, notProved⟩
  | quantumRateWindowNotNoisyChannelCapacity =>
      exact entropy_rate_window_does_not_establish_noisy_channel_capacity
  | noiselessExactRecoveryNotNoisyCorrectionAnalysis =>
      exact exact_recovery_under_noiseless_correction_does_not_analyze_noisy_recovery
  | namedComplementaryReductionNotSignedSyndromeFormula =>
      exact named_complementary_basis_reduction_does_not_supply_equation_cij
  | selectedEncodingNotSyndromeRecovery =>
      obtain ⟨encoding, error, notRecovered⟩ :=
        selected_encoding_and_declared_error_do_not_supply_a_syndrome
      exact ⟨⟨encoding, error⟩, notRecovered⟩
  | amplitudeRecoveryNotPhaseRecovery =>
      exact amplitude_recovery_does_not_supply_phase_recovery
  | twoNamedRecoveryStagesNotArbitraryErrorReduction =>
      exact two_named_recovery_stages_do_not_reduce_arbitrary_error
  | theoryModelGroundingNotExactRecoveryRoute =>
      exact theory_model_grounding_does_not_supply_recovery_route
  | booleanCodeCertificateNotActualParityMatrix =>
      obtain ⟨nested, dual, notRealized⟩ :=
        actual_steane_parity_matrix_cannot_be_replaced_by_boolean_certification
      exact ⟨⟨nested, dual⟩, notRealized⟩
  | privacyFlagNotActualRecordedSyndrome =>
      exact actual_steane_syndrome_record_cannot_be_replaced_by_privacy_flag
  | singleErrorSyndromeNotTwoErrorRecovery =>
      obtain ⟨weight, _, aliasedSyndrome, _⟩ :=
        physical_css_two_qubit_error_aliases_one_error_and_flips_logical_coset
          .steane1996CosetParityChecks
      exact ⟨⟨weight, aliasedSyndrome⟩,
        physical_css_two_qubit_error_is_not_logically_restored
          .steane1996CosetParityChecks⟩
  | eightTermSupportNotDistinctLogicalCosets =>
      exact ⟨rfl, steane_complementary_logical_cosets_cannot_be_mixed.2⟩
  | basisDensityRecoveryNotQuantumCoherence =>
      exact normalized_basis_recovery_does_not_restore_coherence
  | privateRecordProbabilitiesNotQuantumCoherence =>
      exact identical_record_probabilities_do_not_restore_coherence
  | correctLocalMarginalsNotReferenceEntanglement =>
      exact basis_density_and_local_marginals_do_not_preserve_reference_entanglement
  | noiseDecouplingNotReferenceSeparability =>
      exact environment_decoupling_does_not_erase_reference_entanglement

theorem fidelity_certificate
    {T : SteaneTypes}
    (context : SemanticContext T)
    (parity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityInterpretation)
    (code : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .codeConstruction)
    (basisOne : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .basisOneRecovery)
    (basisTwo : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoBasisReduction)
    (exactRecovery : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactArbitraryRecovery)
    (rate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rateBoundsAndExistence)
    (reliability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stochasticReliability)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | parityInterpretation => exact parity
  | codeConstruction => exact code
  | basisOneRecovery => exact basisOne
  | twoBasisReduction => exact basisTwo
  | exactArbitraryRecovery => exact exactRecovery
  | rateBoundsAndExistence => exact rate
  | stochasticReliability => exact reliability
  | qualifiedScope => exact scope
  | completeScopedResult => exact complete

end Fidelity

namespace SemanticContext

theorem certified_two_basis_reduction_retains_cij_and_coherent_calculation
    {T : SteaneTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoBasisReduction) :
    context.framework.EquationCijCosetDecompositionFormulaAt ∧
      context.framework.CoherentAlgebraicRecoveryAt := by
  have reduction : context.interpretAtom .establishedTwoBasisReduction :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .twoBasisReduction .basisTwoResult (.atom .establishedTwoBasisReduction) certificate
      (by change ClaimId.basisTwoResult ∈ twoBasisRoute.outputs; decide) (by rfl)
  exact ⟨context.framework.second_basis_correction_retains_equation_cij reduction,
    reduction.2.2.2.2.2.1.2⟩

theorem certified_exact_recovery_retains_coherent_operators
    {T : SteaneTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactArbitraryRecovery) :
    context.framework.CoherentSourceRecoveryAt := by
  have recovery : context.interpretAtom .establishedExactRecovery :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .exactArbitraryRecovery .exactResult (.atom .establishedExactRecovery) certificate
      (by change ClaimId.exactResult ∈ exactRoute.outputs; decide) (by rfl)
  exact context.framework.exact_recovery_retains_operator_level_coherent_recovery recovery

theorem certified_exact_recovery_restores_density_and_decouples_environment
    {T : SteaneTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactArbitraryRecovery) :
    let experiment := context.framework.coherentExperiment
    reducedDensity (experiment.model.recovered experiment.noise experiment.amplitude) =
        pureDensity (experiment.model.encode experiment.amplitude) ∧
      squaredNorm (experiment.model.residualEnvironment experiment.environment) = 1 ∧
      experiment.model.FactorizedRecoveryAt experiment.noise experiment.environment := by
  have recovery := (context.certified_exact_recovery_retains_coherent_operators certificate).2
  exact ⟨context.framework.coherentExperiment.coherent_recovery_restores_density recovery,
    context.framework.coherentExperiment.coherent_recovery_has_normalized_state_independent_environment
      recovery⟩

end SemanticContext

end PhysicsLogic.Papers.Steane1996
