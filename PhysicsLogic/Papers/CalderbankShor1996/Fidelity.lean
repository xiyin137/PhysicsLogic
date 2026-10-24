import PhysicsLogic.Papers.CalderbankShor1996.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Calderbank-Shor 1996

All source claims and routes distinguish nested classical-code construction,
computational-basis bit recovery, rotated-basis phase recovery, exact recovery
for the declared supported noise, asymptotic code existence, memoryless
channel fidelity, and the explicitly unresolved fault-tolerance scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CalderbankShor1996

open PhysicsLogic.Logic
open PhysicsLogic.Framework.CoherentQuantumRecovery

namespace Fidelity

open QuantumCodeFramework.Countermodels
open AsymptoticEntropyRateReadout.Countermodels
open PhysicsLogic.Framework.ExactQuantumErrorRecoveryContext.Countermodels
open PhysicsLogic.Framework.CoherentQuantumRecovery.Countermodels

def basisResultDependencySteps : List StepId :=
  [.deriveTwoBasisStructure, .stateCodeSetup, .calculateTwoBasisStructure]

def bitResultDependencySteps : List StepId :=
  [.deriveBitRecovery, .deriveTwoBasisStructure, .stateCodeSetup,
    .calculateTwoBasisStructure, .stateSupportedDecoherence,
    .calculateBitSyndrome]

def phaseResultDependencySteps : List StepId :=
  [.deriveTwoBasisCorrection, .deriveBitRecovery, .deriveTwoBasisStructure,
    .stateCodeSetup, .calculateTwoBasisStructure, .stateSupportedDecoherence,
    .calculateBitSyndrome, .calculatePhaseSyndrome]

def exactResultDependencySteps : List StepId :=
  [.deriveExactRecovery, .deriveTwoBasisCorrection, .deriveBitRecovery,
    .deriveTwoBasisStructure, .stateCodeSetup, .calculateTwoBasisStructure,
    .stateSupportedDecoherence, .calculateBitSyndrome, .calculatePhaseSyndrome,
    .calculateArbitraryDecoherence]

def existenceResultDependencySteps : List StepId :=
  [.deriveAsymptoticExistence, .deriveExactRecovery, .deriveTwoBasisCorrection,
    .deriveBitRecovery, .deriveTwoBasisStructure, .stateCodeSetup,
    .calculateTwoBasisStructure, .stateSupportedDecoherence,
    .calculateBitSyndrome, .calculatePhaseSyndrome,
    .calculateArbitraryDecoherence, .calculateWeaklySelfDualExistence,
    .retainAsymptoticEntropyRateFormula]

def channelResultDependencySteps : List StepId :=
  [.deriveChannelFidelity, .deriveExactRecovery, .deriveTwoBasisCorrection,
    .deriveBitRecovery, .deriveTwoBasisStructure, .stateCodeSetup,
    .calculateTwoBasisStructure, .stateSupportedDecoherence,
    .calculateBitSyndrome, .calculatePhaseSyndrome,
    .calculateArbitraryDecoherence, .stateIndependentChannel,
    .stateSingleQubitFidelity, .calculateMemorylessChannel]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveExactRecovery, .deriveTwoBasisCorrection,
    .deriveBitRecovery, .deriveTwoBasisStructure, .stateCodeSetup,
    .calculateTwoBasisStructure, .stateSupportedDecoherence,
    .calculateBitSyndrome, .calculatePhaseSyndrome,
    .calculateArbitraryDecoherence, .deriveAsymptoticExistence,
    .calculateWeaklySelfDualExistence, .retainAsymptoticEntropyRateFormula,
    .deriveChannelFidelity,
    .stateIndependentChannel, .stateSingleQubitFidelity,
    .calculateMemorylessChannel, .retainQualifiedScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .codeSetup, expectedSteps := [.stateCodeSetup] },
   { claim := .basisCalculation, expectedSteps := [.calculateTwoBasisStructure] },
   { claim := .basisResult, expectedSteps := basisResultDependencySteps },
   { claim := .supportedDecoherence, expectedSteps := [.stateSupportedDecoherence] },
   { claim := .bitCalculation, expectedSteps := [.calculateBitSyndrome] },
   { claim := .bitResult, expectedSteps := bitResultDependencySteps },
   { claim := .phaseCalculation, expectedSteps := [.calculatePhaseSyndrome] },
   { claim := .phaseResult, expectedSteps := phaseResultDependencySteps },
   { claim := .arbitraryCalculation, expectedSteps := [.calculateArbitraryDecoherence] },
   { claim := .exactResult, expectedSteps := exactResultDependencySteps },
   { claim := .existenceCalculation, expectedSteps := [.calculateWeaklySelfDualExistence] },
   { claim := .entropyRateFormula,
     expectedSteps := [.retainAsymptoticEntropyRateFormula] },
   { claim := .existenceResult, expectedSteps := existenceResultDependencySteps },
   { claim := .independentChannel, expectedSteps := [.stateIndependentChannel] },
   { claim := .singleFidelity, expectedSteps := [.stateSingleQubitFidelity] },
   { claim := .channelCalculation, expectedSteps := [.calculateMemorylessChannel] },
   { claim := .channelResult, expectedSteps := channelResultDependencySteps },
   { claim := .scope, expectedSteps := [.retainQualifiedScope] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .codeSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .basisCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .basisResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .supportedDecoherence,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .bitCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .bitResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .phaseCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .phaseResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .arbitraryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .exactResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .existenceCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .entropyRateFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .existenceResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .importedResult] },
   { claim := .independentChannel,
     expectedStatuses := [.controlledApproximation] },
   { claim := .singleFidelity,
     expectedStatuses := [.controlledApproximation] },
   { claim := .channelCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .channelResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .controlledApproximation] },
   { claim := .scope,
     expectedStatuses := [.openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple,
                           .importedResult, .controlledApproximation,
                           .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .codeConstruction,
     expectedRoutes := [] },
   { route := .bitRecovery,
     expectedRoutes := [.codeConstruction] },
   { route := .phaseRecovery,
     expectedRoutes := [.bitRecovery] },
   { route := .exactSupportedRecovery,
     expectedRoutes := [.phaseRecovery] },
   { route := .asymptoticExistence,
     expectedRoutes := [.exactSupportedRecovery] },
   { route := .memorylessChannelFidelity,
     expectedRoutes := [.exactSupportedRecovery] },
   { route := .qualifiedScope,
     expectedRoutes := [] },
   { route := .completeScopedResult,
     expectedRoutes := [.exactSupportedRecovery, .asymptoticExistence,
                         .memorylessChannelFidelity, .qualifiedScope] }]

inductive BoundaryId where
  | codeConstructionNotTwoBasisDecoding
  | exactSupportedRecoveryNotAsymptoticExistence
  | namedQuantumRateNotPrintedEntropyFormula
  | countingBoundNotAbstractCorrectableErrorRate
  | noiselessRecoveryNotNoisyFaultTolerance
  | booleanCodeCertificateNotActualParityMatrix
  | privacyFlagNotActualRecordedSyndrome
  | equalSyndromeValuesNotIdenticalCorrectionBasis
  | singleErrorSyndromeNotTwoErrorRecovery
  | unsignedHammingSupportNotSignedLogicalState
  | basisDensityRecoveryNotQuantumCoherence
  | privateRecordProbabilitiesNotQuantumCoherence
  | correctLocalMarginalsNotReferenceEntanglement
  | noiseDecouplingNotReferenceSeparability
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .codeConstructionNotTwoBasisDecoding =>
      PaperFidelity.Separates
        constructedSevenQubitCodeWithoutDecoding.HasConstructedQuantumCode
        constructedSevenQubitCodeWithoutDecoding.HasTwoBasisDecodingCalculation
  | .exactSupportedRecoveryNotAsymptoticExistence =>
      PaperFidelity.Separates
        exactSevenQubitRecoveryWithoutAsymptoticFamily.HasExactSupportedRecovery
        exactSevenQubitRecoveryWithoutAsymptoticFamily.HasAsymptoticCodeExistence
  | .namedQuantumRateNotPrintedEntropyFormula =>
      PaperFidelity.Separates
        (NamedNonnegativeCodeRateAt namedRateWithoutPrintedFormula)
        namedRateWithoutPrintedFormula.SourceFormulaAt
  | .countingBoundNotAbstractCorrectableErrorRate =>
      PaperFidelity.Separates
        (AsymptoticEntropyRateReadout.GilbertVarshamovQuantumRateBoundAt
          countingBoundWithoutAbstractErrorFormula)
        (AsymptoticEntropyRateReadout.AbstractCorrectableErrorRateFormulaAt
          countingBoundWithoutAbstractErrorFormula)
  | .noiselessRecoveryNotNoisyFaultTolerance =>
      PaperFidelity.Separates
        noiselessRecoveryWithoutFaultTolerance.HasNoiselessExactRecovery
        noiselessRecoveryWithoutFaultTolerance.HasNoisyFaultTolerance
  | .booleanCodeCertificateNotActualParityMatrix =>
      PaperFidelity.Separates
        (physicalQecFalseParityMatrixControl.nestedCodeInclusion = true ∧
          physicalQecFalseParityMatrixControl.dualCodeOrthogonality = true)
        (PhysicalSourceCssCodeRealizationAt
          physicalQecFalseParityMatrixControl)
  | .privacyFlagNotActualRecordedSyndrome =>
      PaperFidelity.Separates
        (physicalQecFalseAmplitudeSyndromeRecordControl.amplitudeSyndromeRevealsLogicalState =
          false)
        (PhysicalSourceCssCodeRealizationAt
          physicalQecFalseAmplitudeSyndromeRecordControl)
  | .equalSyndromeValuesNotIdenticalCorrectionBasis =>
      PaperFidelity.Separates
        (physicalCalderbankShor1996CodeReadout.amplitudeSyndromeRecord.value =
          physicalCalderbankShor1996CodeReadout.phaseSyndromeRecord.value)
        (PhysicalSourceCssCodeRealizationAt
          physicalQecCollapsedComplementarySyndromeControl)
  | .singleErrorSyndromeNotTwoErrorRecovery =>
      PaperFidelity.Separates
        (physicalSevenBitWeight
              (physicalCssFirstTwoQubitErrorWord
                .calderbankShor1996NestedDualCodes) = 2 ∧
          physicalCssSyndrome .calderbankShor1996NestedDualCodes
                (physicalCssFirstTwoQubitErrorWord
                  .calderbankShor1996NestedDualCodes) =
            physicalCssErrorSyndrome .calderbankShor1996NestedDualCodes
              .sixthQubit)
        (physicalCssSyndromeRecovery .calderbankShor1996NestedDualCodes
              (physicalCssFirstTwoQubitErrorWord
                .calderbankShor1996NestedDualCodes) =
          physicalCssLogicalCosetWord .calderbankShor1996NestedDualCodes
            .zero .zero)
  | .unsignedHammingSupportNotSignedLogicalState =>
      PaperFidelity.Separates
        (physicalQecCalderbankLogicalPhaseErasedControl.computationalCodewordTermCount =
          16)
        (PhysicalCalderbankNestedDualCodeAt
          physicalQecCalderbankLogicalPhaseErasedControl)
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

set_option maxRecDepth 450000 in
set_option maxHeartbeats 250000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | codeConstructionNotTwoBasisDecoding =>
      exact code_construction_does_not_supply_decoding_calculation
  | exactSupportedRecoveryNotAsymptoticExistence =>
      exact exact_recovery_does_not_by_itself_prove_asymptotic_existence
  | namedQuantumRateNotPrintedEntropyFormula =>
      exact named_quantum_code_rate_does_not_supply_printed_entropy_formula
  | countingBoundNotAbstractCorrectableErrorRate =>
      exact counting_entropy_bound_does_not_supply_abstract_error_rate_formula
  | noiselessRecoveryNotNoisyFaultTolerance =>
      exact exact_supported_recovery_does_not_establish_noisy_fault_tolerance
  | booleanCodeCertificateNotActualParityMatrix =>
      obtain ⟨nested, dual, notRealized⟩ :=
        actual_css_parity_matrix_cannot_be_replaced_by_boolean_certification
      exact ⟨⟨nested, dual⟩, notRealized⟩
  | privacyFlagNotActualRecordedSyndrome =>
      exact actual_css_syndrome_record_cannot_be_replaced_by_privacy_flag
  | equalSyndromeValuesNotIdenticalCorrectionBasis =>
      obtain ⟨sameValue, _, notRealized⟩ :=
        equal_css_syndrome_values_still_require_distinct_basis_records
      exact ⟨sameValue, notRealized⟩
  | singleErrorSyndromeNotTwoErrorRecovery =>
      obtain ⟨weight, _, aliasedSyndrome, _⟩ :=
        physical_css_two_qubit_error_aliases_one_error_and_flips_logical_coset
          .calderbankShor1996NestedDualCodes
      exact ⟨⟨weight, aliasedSyndrome⟩,
        physical_css_two_qubit_error_is_not_logically_restored
          .calderbankShor1996NestedDualCodes⟩
  | unsignedHammingSupportNotSignedLogicalState =>
      exact ⟨rfl, calderbank_fourier_logical_phase_cannot_be_erased.2⟩
  | basisDensityRecoveryNotQuantumCoherence =>
      exact normalized_basis_recovery_does_not_restore_coherence
  | privateRecordProbabilitiesNotQuantumCoherence =>
      exact identical_record_probabilities_do_not_restore_coherence
  | correctLocalMarginalsNotReferenceEntanglement =>
      exact basis_density_and_local_marginals_do_not_preserve_reference_entanglement
  | noiseDecouplingNotReferenceSeparability =>
      exact environment_decoupling_does_not_erase_reference_entanglement

theorem fidelity_certificate
    {T : CalderbankShorTypes}
    (context : SemanticContext T)
    (construction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .codeConstruction)
    (bit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .bitRecovery)
    (phase : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseRecovery)
    (exactRecovery : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSupportedRecovery)
    (existence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .asymptoticExistence)
    (channel : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .memorylessChannelFidelity)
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
  | codeConstruction => exact construction
  | bitRecovery => exact bit
  | phaseRecovery => exact phase
  | exactSupportedRecovery => exact exactRecovery
  | asymptoticExistence => exact existence
  | memorylessChannelFidelity => exact channel
  | qualifiedScope => exact scope
  | completeScopedResult => exact complete

end Fidelity

namespace SemanticContext

theorem certified_exact_recovery_retains_coherent_operators
    {T : CalderbankShorTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSupportedRecovery) :
    context.framework.CoherentSourceRecoveryAt := by
  have recovery : context.interpretAtom .establishedExactRecovery :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .exactSupportedRecovery .exactResult (.atom .establishedExactRecovery) certificate
      (by change ClaimId.exactResult ∈ exactRoute.outputs; decide) (by rfl)
  exact context.framework.exact_recovery_retains_operator_level_coherent_recovery recovery

theorem certified_exact_recovery_restores_density_and_decouples_environment
    {T : CalderbankShorTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSupportedRecovery) :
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

end PhysicsLogic.Papers.CalderbankShor1996
