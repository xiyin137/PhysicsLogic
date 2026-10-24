import PhysicsLogic.Framework.ExactQuantumErrorRecovery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic

/-!
# Formal Logic of Steane 1996

This module parses Andrew Steane,
*Multiple Particle Interference and Quantum Error Correction*,
Proceedings of the Royal Society of London A 452 (1996), 2551-2577,
from the original final author TeX posted as arXiv:quant-ph/9601029v3.

The formalization separates:

* the parity interpretation of multiple-particle interference;
* Theorem 5, which constructs a quantum code from related classical codes
  and makes encoding and syndrome extraction procedures explicit;
* Theorem 6, which proves that correction in two complementary bases restores
  arbitrary supported errors and disentangles the computer from its
  environment;
* the established Hamming upper bound, the conjectural general simultaneous
  Gilbert-Varshamov construction, and the equal-distance case noted as proved
  independently by Calderbank and Shor;
* the stochastic independent-error model and its conditional exponential
  suppression result;
* the unresolved effect of noise introduced by the correction operation.

The complementary-basis equation Cij is retained as a value-level
complex-amplitude proposition. The remaining mathematical and physical
calculations stay named proposition-valued inputs. Lean checks the paper's
composition without upgrading conjectures or model-conditioned conclusions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Steane1996

open PhysicsLogic.Framework
open scoped BigOperators

universe
  u uReplicationDescription uReplicationSystem uReplicationState
  uReplicationDevice uReplicationMachineState uReplicationOutput
  uReplicationRegime

structure SteaneTypes where
  Description : Type u
  LogicalState : Type u
  EncodedState : Type u
  InterferenceState : Type u
  ClassicalCode : Type u
  QuantumCode : Type u
  Basis : Type u
  Coset : Type u
  ErrorFamily : Type u
  Error : Type u
  Support : Type u
  Syndrome : Type u
  Recovery : Type u
  Apparatus : Type u
  Environment : Type u
  StateCoordinate : Type u
  ErrorModel : Type u
  Distance : Type u
  Rate : Type u
  Regime : Type u
  EnvironmentVector : Type u
  [environmentNormed : NormedAddCommGroup EnvironmentVector]
  [environmentInner : InnerProductSpace Complex EnvironmentVector]

attribute [instance] SteaneTypes.environmentNormed SteaneTypes.environmentInner

inductive SteaneTheory where
  | quantumInterferenceAndErrorCorrection
deriving DecidableEq, Repr

inductive SteaneWorld where
  | selectedEncodedQuantumComputer
deriving DecidableEq, Repr

/-- Steane's paper-local source of exact quantum recovery. -/
inductive SteaneRecoveryDerivation where
  | cosetParityChecksTwoBasisCorrectionAndFinalDisentanglement
deriving DecidableEq, Repr

/-- Coset encoding and parity-check apparatuses do not create a clone. -/
inductive SteaneEncodingCompatibilityDerivation where
  | cosetParityEncodingAndApparatusOnlySyndromes
deriving DecidableEq, Repr

/-- Steane's section-4 definition, retaining its printed reciprocal form. -/
noncomputable def binaryEntropyValue (fraction : Real) : Real :=
  fraction * (Real.log (1 / fraction) / Real.log 2) +
    (1 - fraction) * (Real.log (1 / (1 - fraction)) / Real.log 2)

/-- The distinct dimensions and distances in Steane's two classical codes. -/
structure BinaryEntropyRateBoundsReadout where
  blockLengthValue : Nat
  logicalQubitCountValue : Nat
  firstClassicalCodeDimensionValue : Nat
  secondClassicalCodeDimensionValue : Nat
  firstMinimumDistanceValue : Nat
  secondMinimumDistanceValue : Nat
  quantumCodeRateValue : Real

namespace BinaryEntropyRateBoundsReadout

def FormulaDomainAt (readout : BinaryEntropyRateBoundsReadout) : Prop :=
  0 < readout.blockLengthValue ∧
    readout.logicalQubitCountValue ≤ readout.blockLengthValue ∧
      0 < readout.firstMinimumDistanceValue ∧
        readout.firstMinimumDistanceValue ≤ readout.blockLengthValue ∧
          0 < readout.secondMinimumDistanceValue ∧
            readout.secondMinimumDistanceValue ≤ readout.blockLengthValue

/-- Steane's printed dimension identity `k₁ + k₂ = n + K`. -/
def ClassicalCodeDimensionIdentityAt
    (readout : BinaryEntropyRateBoundsReadout) : Prop :=
  readout.firstClassicalCodeDimensionValue +
      readout.secondClassicalCodeDimensionValue =
    readout.blockLengthValue + readout.logicalQubitCountValue

def QuantumCodeRateIdentityAt
    (readout : BinaryEntropyRateBoundsReadout) : Prop :=
  readout.quantumCodeRateValue =
    (readout.logicalQubitCountValue : Real) /
      (readout.blockLengthValue : Real)

/-- The established Hamming bound, with its two independent distances. -/
def HammingUpperQuantumRateBoundAt
    (readout : BinaryEntropyRateBoundsReadout) : Prop :=
  readout.quantumCodeRateValue ≤
    1 - binaryEntropyValue
        ((readout.firstMinimumDistanceValue : Real) /
          (2 * (readout.blockLengthValue : Real))) -
      binaryEntropyValue
        ((readout.secondMinimumDistanceValue : Real) /
          (2 * (readout.blockLengthValue : Real)))

/-- This lower bound is conditional on the unproved related-code conjecture. -/
def ConditionalGilbertVarshamovQuantumRateBoundAt
    (readout : BinaryEntropyRateBoundsReadout) : Prop :=
  1 - binaryEntropyValue
        ((readout.firstMinimumDistanceValue : Real) /
          (readout.blockLengthValue : Real)) -
      binaryEntropyValue
        ((readout.secondMinimumDistanceValue : Real) /
          (readout.blockLengthValue : Real)) ≤
    readout.quantumCodeRateValue

def EstablishedUpperSourceFormulaAt
    (readout : BinaryEntropyRateBoundsReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.ClassicalCodeDimensionIdentityAt ∧
      readout.QuantumCodeRateIdentityAt ∧
        readout.HammingUpperQuantumRateBoundAt

def ConditionalLowerSourceFormulaAt
    (readout : BinaryEntropyRateBoundsReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.ClassicalCodeDimensionIdentityAt ∧
      readout.QuantumCodeRateIdentityAt ∧
        readout.ConditionalGilbertVarshamovQuantumRateBoundAt

/-- The equal-distance inequality preceding the inverse-entropy window. -/
def EqualDistanceEntropyInequalityAt
    (readout : BinaryEntropyRateBoundsReadout) : Prop :=
  readout.firstMinimumDistanceValue =
      readout.secondMinimumDistanceValue ∧
    (1 - readout.quantumCodeRateValue) / 2 ≤
        binaryEntropyValue
          ((readout.firstMinimumDistanceValue : Real) /
            (readout.blockLengthValue : Real)) ∧
      binaryEntropyValue
          ((readout.firstMinimumDistanceValue : Real) /
            (2 * (readout.blockLengthValue : Real))) ≤
        (1 - readout.quantumCodeRateValue) / 2

theorem upper_and_lower_bounds_imply_equal_distance_entropy_inequality
    (readout : BinaryEntropyRateBoundsReadout)
    (equalDistances :
      readout.firstMinimumDistanceValue =
        readout.secondMinimumDistanceValue)
    (upper : readout.HammingUpperQuantumRateBoundAt)
    (lower : readout.ConditionalGilbertVarshamovQuantumRateBoundAt) :
    readout.EqualDistanceEntropyInequalityAt := by
  refine ⟨equalDistances, ?_, ?_⟩
  · simp only [ConditionalGilbertVarshamovQuantumRateBoundAt,
      ← equalDistances] at lower
    linarith
  · simp only [HammingUpperQuantumRateBoundAt, ← equalDistances] at upper
    linarith

namespace Countermodels

def namedRateWithoutPrintedBound : BinaryEntropyRateBoundsReadout where
  blockLengthValue := 7
  logicalQubitCountValue := 1
  firstClassicalCodeDimensionValue := 4
  secondClassicalCodeDimensionValue := 4
  firstMinimumDistanceValue := 3
  secondMinimumDistanceValue := 3
  quantumCodeRateValue := 1

def NamedCodeRateAt (readout : BinaryEntropyRateBoundsReadout) : Prop :=
  0 < readout.blockLengthValue ∧
    0 ≤ readout.quantumCodeRateValue

theorem named_quantum_rate_does_not_supply_hamming_entropy_formula :
    NamedCodeRateAt namedRateWithoutPrintedBound ∧
      ¬namedRateWithoutPrintedBound.EstablishedUpperSourceFormulaAt := by
  constructor
  · norm_num [NamedCodeRateAt, namedRateWithoutPrintedBound]
  · intro formula
    have rateIdentity := formula.2.2.1
    norm_num [QuantumCodeRateIdentityAt, namedRateWithoutPrintedBound] at rateIdentity

/-- A numerical rate interval does not prove the code family producing it. -/
structure ReducedRateExistenceReadout where
  lowerQuantumRateValue : Real
  selectedQuantumRateValue : Real
  upperQuantumRateValue : Real
  conjecturedGeneralRelatedCodePairs : Nat
  provedGeneralRelatedCodePairs : Nat
  establishedNoisyChannelCapacityTheorems : Nat

def ReducedRateExistenceReadout.HasNumericalQuantumRateWindow
    (readout : ReducedRateExistenceReadout) : Prop :=
  readout.lowerQuantumRateValue ≤ readout.selectedQuantumRateValue ∧
    readout.selectedQuantumRateValue ≤ readout.upperQuantumRateValue

def ReducedRateExistenceReadout.HasGeneralRelatedCodeConjecture
    (readout : ReducedRateExistenceReadout) : Prop :=
  0 < readout.conjecturedGeneralRelatedCodePairs

def ReducedRateExistenceReadout.HasProvedGeneralRelatedCodeExistence
    (readout : ReducedRateExistenceReadout) : Prop :=
  0 < readout.provedGeneralRelatedCodePairs

def ReducedRateExistenceReadout.HasEstablishedNoisyChannelCapacity
    (readout : ReducedRateExistenceReadout) : Prop :=
  0 < readout.establishedNoisyChannelCapacityTheorems

def conditionalRateWindowWithoutExistenceOrCapacity :
    ReducedRateExistenceReadout where
  lowerQuantumRateValue := 0
  selectedQuantumRateValue := 1
  upperQuantumRateValue := 2
  conjecturedGeneralRelatedCodePairs := 1
  provedGeneralRelatedCodePairs := 0
  establishedNoisyChannelCapacityTheorems := 0

theorem conditional_entropy_window_does_not_prove_general_code_existence :
    ReducedRateExistenceReadout.HasNumericalQuantumRateWindow
        conditionalRateWindowWithoutExistenceOrCapacity ∧
      ReducedRateExistenceReadout.HasGeneralRelatedCodeConjecture
          conditionalRateWindowWithoutExistenceOrCapacity ∧
        ¬ReducedRateExistenceReadout.HasProvedGeneralRelatedCodeExistence
            conditionalRateWindowWithoutExistenceOrCapacity := by
  norm_num [ReducedRateExistenceReadout.HasNumericalQuantumRateWindow,
    ReducedRateExistenceReadout.HasGeneralRelatedCodeConjecture,
    ReducedRateExistenceReadout.HasProvedGeneralRelatedCodeExistence,
    conditionalRateWindowWithoutExistenceOrCapacity]

theorem entropy_rate_window_does_not_establish_noisy_channel_capacity :
    ReducedRateExistenceReadout.HasNumericalQuantumRateWindow
        conditionalRateWindowWithoutExistenceOrCapacity ∧
      ¬ReducedRateExistenceReadout.HasEstablishedNoisyChannelCapacity
          conditionalRateWindowWithoutExistenceOrCapacity := by
  norm_num [ReducedRateExistenceReadout.HasNumericalQuantumRateWindow,
    ReducedRateExistenceReadout.HasEstablishedNoisyChannelCapacity,
    conditionalRateWindowWithoutExistenceOrCapacity]

end Countermodels

end BinaryEntropyRateBoundsReadout

/-- The equal-distance, vanishing-logical-rate limit in section 4. -/
structure InverseEntropyDistanceWindowReadout where
  inverseEntropyHalfValue : Real
  relativeMinimumDistanceValue : Real
  asymptoticLogicalRateValue : Real

namespace InverseEntropyDistanceWindowReadout

def InverseEntropyHalfRootAt
    (readout : InverseEntropyDistanceWindowReadout) : Prop :=
  0 < readout.inverseEntropyHalfValue ∧
    readout.inverseEntropyHalfValue < 1 / 2 ∧
      binaryEntropyValue readout.inverseEntropyHalfValue = 1 / 2

def AsymptoticDistanceWindowAt
    (readout : InverseEntropyDistanceWindowReadout) : Prop :=
  readout.asymptoticLogicalRateValue = 0 ∧
    readout.inverseEntropyHalfValue ≤ readout.relativeMinimumDistanceValue ∧
      readout.relativeMinimumDistanceValue ≤
        2 * readout.inverseEntropyHalfValue

def PrintedNumericalDistanceEstimateAt
    (readout : InverseEntropyDistanceWindowReadout) : Prop :=
  (110027 : Real) / 1000000 < readout.inverseEntropyHalfValue ∧
    readout.inverseEntropyHalfValue < (110029 : Real) / 1000000 ∧
      (11 : Real) / 100 < readout.relativeMinimumDistanceValue ∧
        readout.relativeMinimumDistanceValue < (22006 : Real) / 100000

def SourceFormulaAt
    (readout : InverseEntropyDistanceWindowReadout) : Prop :=
  readout.InverseEntropyHalfRootAt ∧
    readout.AsymptoticDistanceWindowAt ∧
      readout.PrintedNumericalDistanceEstimateAt

end InverseEntropyDistanceWindowReadout

/--
Paper-local physical data and proposition-valued relations. No field stores a
proof of a coding theorem, exact recovery, asymptotic rate, or reliable
computation.
-/
structure QuantumComputerFramework (T : SteaneTypes) where
  description : T.Description
  logicalState : T.LogicalState
  encodedState : T.EncodedState
  interferenceState : T.InterferenceState
  codeCPlusK : T.ClassicalCode
  codeC : T.ClassicalCode
  dualC : T.ClassicalCode
  quantumCode : T.QuantumCode
  basisOne : T.Basis
  basisTwo : T.Basis
  selectedCoset : T.Coset
  correctableErrorFamily : T.ErrorFamily
  selectedDefection : T.Error
  selectedSupport : T.Support
  basisOneSyndrome : T.Syndrome
  basisTwoSyndrome : T.Syndrome
  basisOneRecovery : T.Recovery
  basisTwoRecovery : T.Recovery
  basisOneApparatus : T.Apparatus
  basisTwoApparatus : T.Apparatus
  environment : T.Environment
  stochasticErrorModel : T.ErrorModel
  distanceOne : T.Distance
  distanceTwo : T.Distance
  quantumRate : T.Rate
  binaryEntropyRateBoundsReadout : BinaryEntropyRateBoundsReadout
  equalDistanceBinaryEntropyRateBoundsReadout : BinaryEntropyRateBoundsReadout
  inverseEntropyDistanceWindowReadout : InverseEntropyDistanceWindowReadout
  interferenceRegime : T.Regime
  encodingRegime : T.Regime
  recoveryRegime : T.Regime
  asymptoticRegime : T.Regime
  computationRegime : T.Regime
  coherentIndices : CoherentQuantumRecovery.Indices
  coherentExperiment : CoherentQuantumRecovery.Experiment coherentIndices T.EnvironmentVector
  coherentExperimentRepresentsAt :
    CoherentQuantumRecovery.Experiment coherentIndices T.EnvironmentVector ->
      T.QuantumCode -> T.LogicalState -> T.EncodedState -> T.Error -> T.Support ->
      T.Recovery -> T.Recovery -> T.Apparatus -> T.Apparatus -> T.Environment -> T.Regime -> Prop

  logicalQubitCountValue : Nat
  defectingQubitCountValue : Nat
  cosetStateAmplitudeValueAt :
    Nat → Nat → T.StateCoordinate → Complex
  basisTwoSyndromeErroredCodeAmplitudeValueAt :
    Nat → Nat → T.StateCoordinate → Complex
  hammingWeightOfBitwiseAndValueAt : Nat → Nat → Nat
  coherentStateCoordinateAt : coherentIndices.PhysicalBasis -> T.StateCoordinate
  coherentLogicalIndex : coherentIndices.LogicalBasis ≃ Fin (2 ^ logicalQubitCountValue)
  coherentRestrictedIndex : coherentIndices.RestrictedWord ≃ Fin (2 ^ defectingQubitCountValue)
  coherentPhaseIndex : coherentIndices.PhaseError ≃ Fin (2 ^ defectingQubitCountValue)
  coherentPrintedNormalization : Complex

  descriptionValidAt : T.Description → T.Regime → Prop

  multipleParticleInterferenceStateAt :
    T.InterferenceState → T.Regime → Prop
  noProperSubsetMeasurementRevealsInterferencePhaseAt :
    T.InterferenceState → T.Regime → Prop
  fullParityMeasurementRevealsInterferencePhaseAt :
    T.InterferenceState → T.Basis → T.Regime → Prop
  classicalParityCheckDescribesInterferenceAt :
    T.InterferenceState → T.ClassicalCode → T.Basis → T.Regime → Prop
  multipleParityChecksGeneralizeInterferenceAt :
    T.InterferenceState → T.ClassicalCode → T.Regime → Prop

  binaryLinearCodeAt : T.ClassicalCode → T.Regime → Prop
  kthOrderSubcodeOfAt :
    T.ClassicalCode → T.ClassicalCode → T.Regime → Prop
  dualCodeOfAt :
    T.ClassicalCode → T.ClassicalCode → T.Regime → Prop
  minimumDistanceAt :
    T.ClassicalCode → T.Distance → T.Regime → Prop
  selectedSupportCorrectableAt :
    T.Support → T.Distance → T.Regime → Prop
  nonoverlappingCosetsEncodeLogicalAlternativesAt :
    T.Coset → T.ClassicalCode → T.Regime → Prop
  quantumCodeSpannedByCosetsInBasisAt :
    T.QuantumCode → T.ClassicalCode → T.Basis → T.Regime → Prop
  arbitraryLogicalStateAt :
    T.LogicalState → T.Regime → Prop
  encodedAsCosetSuperpositionAt :
    T.QuantumCode → T.LogicalState → T.EncodedState → T.Coset →
      T.Regime → Prop
  parityCheckMatricesSpecifyEncodingAt :
    T.ClassicalCode → T.QuantumCode → T.Regime → Prop
  parityCheckMatricesSpecifySyndromeExtractionAt :
    T.ClassicalCode → T.Syndrome → T.Regime → Prop

  errorBelongsToFamilyAt :
    T.Error → T.ErrorFamily → T.Regime → Prop
  generalDefectionActsOnSupportWithEnvironmentAt :
    T.Error → T.Support → T.EncodedState → T.Environment → T.Regime → Prop
  encodedStateDecomposedByDefectingBitsAt :
    T.EncodedState → T.Support → T.Coset → T.Regime → Prop
  environmentResponseIndependentOfLogicalCosetAt :
    T.Error → T.Coset → T.Environment → T.Regime → Prop
  basisOneSyndromeIdentifiesErrorAt :
    T.Syndrome → T.Error → T.Support → T.ClassicalCode → T.Regime → Prop
  basisTwoSyndromeIdentifiesErrorAt :
    T.Syndrome → T.Error → T.Support → T.ClassicalCode → T.Regime → Prop
  syndromeRevealsLogicalStateAt :
    T.Syndrome → T.LogicalState → T.Regime → Prop
  measuringApparatusRecordsSyndromeAt :
    T.Apparatus → T.Syndrome → T.Regime → Prop

  hammingUpperRateBoundCalculatedAt :
    T.Rate → T.Distance → T.Distance → T.Regime → Prop
  binaryEntropyRateBoundsReadoutRepresentsAt :
    BinaryEntropyRateBoundsReadout →
      T.Rate → T.Distance → T.Distance → T.Regime → Prop
  equalDistanceBinaryEntropyRateBoundsReadoutRepresentsAt :
    BinaryEntropyRateBoundsReadout → T.Rate → T.Distance → T.Regime → Prop
  inverseEntropyDistanceWindowReadoutRepresentsAt :
    InverseEntropyDistanceWindowReadout →
      T.Distance → T.Rate → T.Regime → Prop
  gilbertVarshamovClassicalExistenceBoundAt :
    T.ClassicalCode → T.Distance → T.Regime → Prop
  simultaneousDualCodeExistenceConjecturedAt :
    T.ClassicalCode → T.ClassicalCode → T.Distance → T.Distance →
      T.Regime → Prop
  equalDistanceWeaklySelfDualExistenceProvedAt :
    T.ClassicalCode → T.ClassicalCode → T.Distance → T.Regime → Prop
  lowerQuantumRateBoundDerivedConditionallyAt :
    T.Rate → T.Distance → T.Distance → T.Regime → Prop
  fullNoisyQuantumChannelCapacityEstablishedAt :
    T.Regime → Prop

  stochasticDefectionModelAssumedAt :
    T.ErrorModel → T.Regime → Prop
  differentQubitsDefectIndependentlyAt :
    T.ErrorModel → T.Regime → Prop
  binomialCorrectableProbabilityCalculatedAt :
    T.ErrorModel → T.Distance → T.Regime → Prop
  correctableDistanceExceedsMeanErrorsAt :
    T.Distance → T.ErrorModel → T.Regime → Prop
  failureProbabilityFallsExponentiallyAt :
    T.ErrorModel → T.Distance → T.Regime → Prop
  resourceIncreasePolynomialAt :
    T.QuantumCode → T.Regime → Prop
  errorCorrectionIntroducesNoAdditionalDefectionAt :
    T.Recovery → T.Recovery → T.Regime → Prop
  reliableComputationWithinAssumedModelAt :
    T.ErrorModel → T.QuantumCode → T.Regime → Prop
  noiseDuringCorrectionAnalyzedAt :
    T.QuantumCode → T.Regime → Prop

  theoryUsesSelectedRecoveryModelAt :
    SteaneTheory →
      ExactQuantumErrorRecoveryModel
        T.Description T.QuantumCode T.LogicalState T.EncodedState
          T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime →
      Prop
  selectedRecoveryModelRepresentsWorldAt :
    ExactQuantumErrorRecoveryModel
        T.Description T.QuantumCode T.LogicalState T.EncodedState
          T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime →
      SteaneWorld → Prop
  theoryAcceptsSharedClaimAt :
    SteaneTheory →
      ExactQuantumErrorRecoveryModel
        T.Description T.QuantumCode T.LogicalState T.EncodedState
          T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime →
      ExactQuantumErrorRecoveryClaim → Prop
  worldRealizesSharedClaimAt :
    SteaneWorld →
      ExactQuantumErrorRecoveryModel
        T.Description T.QuantumCode T.LogicalState T.EncodedState
          T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime →
      ExactQuantumErrorRecoveryClaim → Prop

namespace QuantumComputerFramework

variable {T : SteaneTypes}

def SelectedCoherentExperimentAt (framework : QuantumComputerFramework T) : Prop :=
  framework.coherentExperimentRepresentsAt framework.coherentExperiment
    framework.quantumCode framework.logicalState framework.encodedState framework.selectedDefection
    framework.selectedSupport framework.basisOneRecovery framework.basisTwoRecovery
    framework.basisOneApparatus framework.basisTwoApparatus framework.environment framework.recoveryRegime

def CoherentAlgebraicRecoveryAt (framework : QuantumComputerFramework T) : Prop :=
  framework.SelectedCoherentExperimentAt ∧
    framework.coherentExperiment.model.BinaryComponentsAt framework.coherentExperiment.coordinates ∧
    framework.coherentExperiment.model.ComponentCalculationAt ∧
    ∀ environment : framework.coherentIndices.RestrictedWord ->
        framework.coherentIndices.BitError -> T.EnvironmentVector,
      framework.coherentExperiment.model.FactorizedRecoveryAt
        (framework.coherentExperiment.coordinates.coupling environment) environment

def CoherentPhysicalNormalizationInputAt (framework : QuantumComputerFramework T) : Prop :=
  framework.coherentExperiment.model.PhysicalOperationsAt ∧
    CoherentQuantumRecovery.Model.NoisePreservesNormAt framework.coherentExperiment.noise ∧
    CoherentQuantumRecovery.squaredNorm framework.coherentExperiment.amplitude = 1

def CoherentSourceRecoveryAt (framework : QuantumComputerFramework T) : Prop :=
  framework.SelectedCoherentExperimentAt ∧ framework.coherentExperiment.EstablishedCoherentRecoveryAt

theorem algebraic_recovery_and_physical_normalization_give_coherent_recovery
    (framework : QuantumComputerFramework T) (algebraic : framework.CoherentAlgebraicRecoveryAt)
    (physical : framework.CoherentPhysicalNormalizationInputAt) :
    framework.CoherentSourceRecoveryAt := by
  rcases algebraic with ⟨selected, binary, components, _allEnvironmentResponses⟩
  rcases physical with ⟨operations, noiseIsometric, normalized⟩
  exact ⟨selected, framework.coherentExperiment.component_inputs_establish_coherent_recovery
    ⟨binary, operations, noiseIsometric, normalized,
      components.2.1, components.2.2.1, components.2.2.2⟩⟩

/-- Theorem 6's common environment factor removes noise entanglement while
preserving any separately supplied reference. The reference is not a noise apparatus. -/
theorem source_component_calculation_restores_every_reference_input
    (framework : QuantumComputerFramework T)
    (algebraic : framework.CoherentAlgebraicRecoveryAt)
    (physical : framework.CoherentPhysicalNormalizationInputAt)
    {Reference : Type*} [Fintype Reference]
    (amplitude : Reference × framework.coherentIndices.LogicalBasis -> Complex)
    (normalized : CoherentQuantumRecovery.squaredNorm amplitude = 1) :
    framework.SelectedCoherentExperimentAt ∧
      framework.coherentExperiment.model.NonvacuousReferenceRecoveryAt
        framework.coherentExperiment.noise framework.coherentExperiment.environment amplitude := by
  have coherent := framework.algebraic_recovery_and_physical_normalization_give_coherent_recovery algebraic physical
  exact ⟨coherent.1,
    framework.coherentExperiment.coherent_recovery_restores_every_reference_input
      coherent.2 amplitude normalized⟩

theorem source_component_calculation_preserves_reference_entanglement
    (framework : QuantumComputerFramework T)
    (algebraic : framework.CoherentAlgebraicRecoveryAt)
    (physical : framework.CoherentPhysicalNormalizationInputAt)
    {Reference : Type*} [Fintype Reference] [DecidableEq Reference]
    (amplitude : Reference × framework.coherentIndices.LogicalBasis -> Complex)
    (normalized : CoherentQuantumRecovery.squaredNorm amplitude = 1)
    (testVector : Reference × framework.coherentIndices.PhysicalBasis -> Complex)
    (positive : 0 < FiniteQuantumState.pptWitness testVector
      (CoherentQuantumRecovery.pureDensity
        (framework.coherentExperiment.model.encodeWithReference amplitude))) :
    framework.SelectedCoherentExperimentAt ∧
      framework.coherentExperiment.model.NonvacuousEntanglementPreservingRecoveryAt
        framework.coherentExperiment.noise framework.coherentExperiment.environment
        amplitude testVector := by
  have reference := framework.source_component_calculation_restores_every_reference_input
    algebraic physical amplitude normalized
  exact ⟨reference.1,
    framework.coherentExperiment.model.reference_recovery_preserves_calibrated_entanglement
      framework.coherentExperiment.noise framework.coherentExperiment.environment
      amplitude testVector reference.2 positive⟩

theorem source_component_calculation_retains_nonseparable_reference_state
    (framework : QuantumComputerFramework T)
    (algebraic : framework.CoherentAlgebraicRecoveryAt)
    (physical : framework.CoherentPhysicalNormalizationInputAt)
    {Reference : Type*} [Fintype Reference] [DecidableEq Reference]
    (amplitude : Reference × framework.coherentIndices.LogicalBasis -> Complex)
    (normalized : CoherentQuantumRecovery.squaredNorm amplitude = 1)
    (testVector : Reference × framework.coherentIndices.PhysicalBasis -> Complex)
    (positive : 0 < FiniteQuantumState.pptWitness testVector
      (CoherentQuantumRecovery.pureDensity
        (framework.coherentExperiment.model.encodeWithReference amplitude))) :
    ¬FiniteQuantumState.Separable (CoherentQuantumRecovery.reducedDensity
      (framework.coherentExperiment.model.recoverWithReference
        framework.coherentExperiment.noise amplitude)) := by
  have composed := framework.source_component_calculation_preserves_reference_entanglement
    algebraic physical amplitude normalized testVector positive
  exact framework.coherentExperiment.model.entanglement_preserving_recovery_retains_nonseparable_joint_density
    framework.coherentExperiment.noise framework.coherentExperiment.environment
    amplitude testVector composed.2

def SelectedRecoveryParametersAt (framework : QuantumComputerFramework T)
    (first second : T.Recovery) (error : T.Error) (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  first = framework.basisOneRecovery ∧ second = framework.basisTwoRecovery ∧
    error = framework.selectedDefection ∧ encoded = framework.encodedState ∧
    regime = framework.recoveryRegime

def basisOneRecoveryCorrectsAllCosetsInParallelAt (framework : QuantumComputerFramework T)
    (recovery : T.Recovery) (syndrome : T.Syndrome) (error : T.Error)
    (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  recovery = framework.basisOneRecovery ∧ syndrome = framework.basisOneSyndrome ∧
    error = framework.selectedDefection ∧ encoded = framework.encodedState ∧
    regime = framework.recoveryRegime ∧ framework.coherentExperiment.model.FirstBasisCorrectionAt

def basisTwoRecoveryRemovesResidualEntanglementAt (framework : QuantumComputerFramework T)
    (recovery : T.Recovery) (syndrome : T.Syndrome) (error : T.Error)
    (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  recovery = framework.basisTwoRecovery ∧ syndrome = framework.basisTwoSyndrome ∧
    error = framework.selectedDefection ∧ encoded = framework.encodedState ∧
    regime = framework.recoveryRegime ∧ framework.coherentExperiment.model.SecondBasisCorrectionAt

def twoBasisRecoveryReducesArbitraryDefectionAt (framework : QuantumComputerFramework T)
    (first second : T.Recovery) (error : T.Error) (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  framework.SelectedRecoveryParametersAt first second error encoded regime ∧
    framework.CoherentAlgebraicRecoveryAt

def encodedComputerReturnedToInitialStateAt (framework : QuantumComputerFramework T)
    (first second : T.Recovery) (error : T.Error) (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  framework.SelectedRecoveryParametersAt first second error encoded regime ∧
    framework.CoherentSourceRecoveryAt ∧
    CoherentQuantumRecovery.reducedDensity
        (framework.coherentExperiment.model.recovered framework.coherentExperiment.noise
          framework.coherentExperiment.amplitude) =
      CoherentQuantumRecovery.pureDensity
        (framework.coherentExperiment.model.encode framework.coherentExperiment.amplitude)

def computerDisentangledFromEnvironmentAndApparatusAt (framework : QuantumComputerFramework T)
    (first second : T.Recovery) (error : T.Error) (encoded : T.EncodedState)
    (environment : T.Environment) (firstApparatus secondApparatus : T.Apparatus)
    (regime : T.Regime) : Prop :=
  framework.SelectedRecoveryParametersAt first second error encoded regime ∧
    environment = framework.environment ∧ firstApparatus = framework.basisOneApparatus ∧
    secondApparatus = framework.basisTwoApparatus ∧
    CoherentQuantumRecovery.squaredNorm
      (framework.coherentExperiment.model.residualEnvironment framework.coherentExperiment.environment) = 1 ∧
    framework.coherentExperiment.model.FactorizedRecoveryAt
      framework.coherentExperiment.noise framework.coherentExperiment.environment

theorem coherent_recovery_derives_source_restoration_outputs
    (framework : QuantumComputerFramework T) (coherent : framework.CoherentSourceRecoveryAt) :
    framework.encodedComputerReturnedToInitialStateAt
        framework.basisOneRecovery framework.basisTwoRecovery framework.selectedDefection
          framework.encodedState framework.recoveryRegime ∧
      framework.computerDisentangledFromEnvironmentAndApparatusAt
        framework.basisOneRecovery framework.basisTwoRecovery framework.selectedDefection
          framework.encodedState framework.environment framework.basisOneApparatus
            framework.basisTwoApparatus framework.recoveryRegime := by
  have density := framework.coherentExperiment.coherent_recovery_restores_density coherent.2
  have environment :=
    framework.coherentExperiment.coherent_recovery_has_normalized_state_independent_environment coherent.2
  have selected : framework.SelectedRecoveryParametersAt framework.basisOneRecovery
      framework.basisTwoRecovery framework.selectedDefection framework.encodedState framework.recoveryRegime :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨selected, coherent, density⟩, ⟨selected, rfl, rfl, rfl, environment⟩⟩

def MultipleParticleInterferenceSetup
    (framework : QuantumComputerFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.interferenceRegime ∧
    framework.multipleParticleInterferenceStateAt
      framework.interferenceState framework.interferenceRegime

def ParityInterferenceCalculation
    (framework : QuantumComputerFramework T) : Prop :=
  framework.MultipleParticleInterferenceSetup →
    framework.noProperSubsetMeasurementRevealsInterferencePhaseAt
        framework.interferenceState framework.interferenceRegime ∧
      framework.fullParityMeasurementRevealsInterferencePhaseAt
          framework.interferenceState framework.basisTwo
            framework.interferenceRegime ∧
        framework.classicalParityCheckDescribesInterferenceAt
            framework.interferenceState framework.codeC framework.basisTwo
              framework.interferenceRegime ∧
          framework.multipleParityChecksGeneralizeInterferenceAt
            framework.interferenceState framework.codeC
              framework.interferenceRegime

def EstablishedParityInterpretation
    (framework : QuantumComputerFramework T) : Prop :=
  framework.MultipleParticleInterferenceSetup ∧
    framework.noProperSubsetMeasurementRevealsInterferencePhaseAt
        framework.interferenceState framework.interferenceRegime ∧
      framework.fullParityMeasurementRevealsInterferencePhaseAt
          framework.interferenceState framework.basisTwo
            framework.interferenceRegime ∧
        framework.classicalParityCheckDescribesInterferenceAt
            framework.interferenceState framework.codeC framework.basisTwo
              framework.interferenceRegime ∧
          framework.multipleParityChecksGeneralizeInterferenceAt
            framework.interferenceState framework.codeC
              framework.interferenceRegime

theorem global_parity_carries_interference_hidden_from_proper_subsets
    (framework : QuantumComputerFramework T)
    (setup : framework.MultipleParticleInterferenceSetup)
    (calculation : framework.ParityInterferenceCalculation) :
    framework.EstablishedParityInterpretation :=
  ⟨setup, calculation setup⟩

def CodeConstructionSetup
    (framework : QuantumComputerFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.encodingRegime ∧
    framework.binaryLinearCodeAt framework.codeCPlusK
        framework.encodingRegime ∧
      framework.binaryLinearCodeAt framework.codeC
          framework.encodingRegime ∧
        framework.binaryLinearCodeAt framework.dualC
            framework.encodingRegime ∧
          framework.kthOrderSubcodeOfAt
              framework.codeC framework.codeCPlusK
                framework.encodingRegime ∧
            framework.dualCodeOfAt
                framework.codeC framework.dualC framework.encodingRegime ∧
              framework.minimumDistanceAt
                  framework.codeCPlusK framework.distanceOne
                    framework.encodingRegime ∧
                framework.minimumDistanceAt
                    framework.dualC framework.distanceTwo
                      framework.encodingRegime ∧
                  framework.nonoverlappingCosetsEncodeLogicalAlternativesAt
                      framework.selectedCoset framework.codeCPlusK
                        framework.encodingRegime ∧
                    framework.arbitraryLogicalStateAt
                        framework.logicalState framework.encodingRegime

def CosetCodeConstructionCalculation
    (framework : QuantumComputerFramework T) : Prop :=
  framework.CodeConstructionSetup →
    framework.quantumCodeSpannedByCosetsInBasisAt
        framework.quantumCode framework.codeCPlusK framework.basisOne
          framework.encodingRegime ∧
      framework.quantumCodeSpannedByCosetsInBasisAt
          framework.quantumCode framework.dualC framework.basisTwo
            framework.encodingRegime ∧
        framework.encodedAsCosetSuperpositionAt
            framework.quantumCode framework.logicalState
              framework.encodedState framework.selectedCoset
                framework.encodingRegime ∧
          framework.parityCheckMatricesSpecifyEncodingAt
              framework.codeCPlusK framework.quantumCode
                framework.encodingRegime ∧
            framework.parityCheckMatricesSpecifySyndromeExtractionAt
                framework.codeCPlusK framework.basisOneSyndrome
                  framework.encodingRegime ∧
              framework.parityCheckMatricesSpecifySyndromeExtractionAt
                framework.dualC framework.basisTwoSyndrome
                  framework.encodingRegime

def EstablishedCosetCodeConstruction
    (framework : QuantumComputerFramework T) : Prop :=
  framework.CodeConstructionSetup ∧
    framework.quantumCodeSpannedByCosetsInBasisAt
        framework.quantumCode framework.codeCPlusK framework.basisOne
          framework.encodingRegime ∧
      framework.quantumCodeSpannedByCosetsInBasisAt
          framework.quantumCode framework.dualC framework.basisTwo
            framework.encodingRegime ∧
        framework.encodedAsCosetSuperpositionAt
            framework.quantumCode framework.logicalState
              framework.encodedState framework.selectedCoset
                framework.encodingRegime ∧
          framework.parityCheckMatricesSpecifyEncodingAt
              framework.codeCPlusK framework.quantumCode
                framework.encodingRegime ∧
            framework.parityCheckMatricesSpecifySyndromeExtractionAt
                framework.codeCPlusK framework.basisOneSyndrome
                  framework.encodingRegime ∧
              framework.parityCheckMatricesSpecifySyndromeExtractionAt
                framework.dualC framework.basisTwoSyndrome
                  framework.encodingRegime

theorem theorem_five_constructs_coset_code_and_physical_correction_procedures
    (framework : QuantumComputerFramework T)
    (setup : framework.CodeConstructionSetup)
    (calculation : framework.CosetCodeConstructionCalculation) :
    framework.EstablishedCosetCodeConstruction :=
  ⟨setup, calculation setup⟩

def DeclaredSupportedDefection
    (framework : QuantumComputerFramework T) : Prop :=
  framework.errorBelongsToFamilyAt
      framework.selectedDefection framework.correctableErrorFamily
        framework.recoveryRegime ∧
    framework.selectedSupportCorrectableAt
        framework.selectedSupport framework.distanceOne
          framework.recoveryRegime ∧
      framework.selectedSupportCorrectableAt
          framework.selectedSupport framework.distanceTwo
            framework.recoveryRegime ∧
        framework.generalDefectionActsOnSupportWithEnvironmentAt
          framework.selectedDefection framework.selectedSupport
            framework.encodedState framework.environment framework.recoveryRegime

def BasisOneRecoveryCalculation
    (framework : QuantumComputerFramework T) : Prop :=
  framework.EstablishedCosetCodeConstruction →
    framework.DeclaredSupportedDefection →
      framework.encodedStateDecomposedByDefectingBitsAt
          framework.encodedState framework.selectedSupport
            framework.selectedCoset framework.recoveryRegime ∧
        framework.environmentResponseIndependentOfLogicalCosetAt
            framework.selectedDefection framework.selectedCoset
              framework.environment framework.recoveryRegime ∧
          framework.basisOneSyndromeIdentifiesErrorAt
              framework.basisOneSyndrome framework.selectedDefection
                framework.selectedSupport framework.codeCPlusK
                  framework.recoveryRegime ∧
            ¬framework.syndromeRevealsLogicalStateAt
                framework.basisOneSyndrome framework.logicalState
                  framework.recoveryRegime ∧
              framework.measuringApparatusRecordsSyndromeAt
                  framework.basisOneApparatus framework.basisOneSyndrome
                    framework.recoveryRegime ∧
                framework.basisOneRecoveryCorrectsAllCosetsInParallelAt
                  framework.basisOneRecovery framework.basisOneSyndrome
                    framework.selectedDefection framework.encodedState
                      framework.recoveryRegime

def EstablishedBasisOneRecovery
    (framework : QuantumComputerFramework T) : Prop :=
  framework.EstablishedCosetCodeConstruction ∧
    framework.DeclaredSupportedDefection ∧
      framework.encodedStateDecomposedByDefectingBitsAt
          framework.encodedState framework.selectedSupport
            framework.selectedCoset framework.recoveryRegime ∧
        framework.environmentResponseIndependentOfLogicalCosetAt
            framework.selectedDefection framework.selectedCoset
              framework.environment framework.recoveryRegime ∧
          framework.basisOneSyndromeIdentifiesErrorAt
              framework.basisOneSyndrome framework.selectedDefection
                framework.selectedSupport framework.codeCPlusK
                  framework.recoveryRegime ∧
            ¬framework.syndromeRevealsLogicalStateAt
                framework.basisOneSyndrome framework.logicalState
                  framework.recoveryRegime ∧
              framework.measuringApparatusRecordsSyndromeAt
                  framework.basisOneApparatus framework.basisOneSyndrome
                    framework.recoveryRegime ∧
                framework.basisOneRecoveryCorrectsAllCosetsInParallelAt
                  framework.basisOneRecovery framework.basisOneSyndrome
                    framework.selectedDefection framework.encodedState
                      framework.recoveryRegime

theorem first_basis_correction_repairs_all_cosets_without_reading_logical_state
    (framework : QuantumComputerFramework T)
    (construction : framework.EstablishedCosetCodeConstruction)
    (defection : framework.DeclaredSupportedDefection)
    (calculation : framework.BasisOneRecoveryCalculation) :
    framework.EstablishedBasisOneRecovery :=
  ⟨construction, defection, calculation construction defection⟩

/-!
## Complementary-basis coset decomposition

Author TeX equation Cij is the inverse decomposition used before the
second-basis correction in Theorem 6. State equality is retained extensionally
through amplitudes at every represented state coordinate. The finite sum,
syndrome range, and phase sign stay visible; proving the coding identity
remains imported Steane-local mathematics.
-/

/-- The phase factor (-1)^(wt(j and l)) in author-TeX equation Cij. -/
def equationCijPhaseValueAt
    (framework : QuantumComputerFramework T)
    (cosetIndex syndromeIndex : Nat) : Complex :=
  (-1 : Complex) ^
    framework.hammingWeightOfBitwiseAndValueAt cosetIndex syndromeIndex

/--
Author TeX equation Cij: every selected subcoset is the signed sum of
basis-two syndrome-error copies of its parent code.
-/
def EquationCijCosetDecompositionFormulaAt
    (framework : QuantumComputerFramework T) : Prop :=
  Nonempty T.StateCoordinate ∧
    (∀ cosetIndex syndromeIndex : Nat,
      cosetIndex < 2 ^ framework.defectingQubitCountValue →
        syndromeIndex < 2 ^ framework.defectingQubitCountValue →
          framework.hammingWeightOfBitwiseAndValueAt
              cosetIndex syndromeIndex ≤
            framework.defectingQubitCountValue) ∧
      ∀ logicalCosetIndex cosetIndex : Nat,
        logicalCosetIndex < 2 ^ framework.logicalQubitCountValue →
          cosetIndex < 2 ^ framework.defectingQubitCountValue →
            ∀ coordinate : T.StateCoordinate,
              framework.cosetStateAmplitudeValueAt
                  logicalCosetIndex cosetIndex coordinate =
                Finset.sum
                  (Finset.range (2 ^ framework.defectingQubitCountValue))
                  (fun syndromeIndex =>
                    framework.equationCijPhaseValueAt
                        cosetIndex syndromeIndex *
                      framework.basisTwoSyndromeErroredCodeAmplitudeValueAt
                        logicalCosetIndex syndromeIndex coordinate)

/-- The author explicitly suppresses overall normalizations. This bridge
retains the literal printed Cij amplitudes and reinstates the inverse Fourier
factor in the actual normalized code vectors. -/
def NormalizedPrintedCosetCalibrationAt (framework : QuantumComputerFramework T) : Prop :=
  framework.coherentExperiment.coordinates.supportedQubits = framework.defectingQubitCountValue ∧
    framework.coherentExperiment.logicalQubits = framework.logicalQubitCountValue ∧
    framework.coherentPrintedNormalization ≠ 0 ∧
    (∀ logical word physical,
      framework.coherentExperiment.model.restrictedWord logical word physical =
        (framework.coherentPrintedNormalization / (2 : Complex) ^ framework.defectingQubitCountValue) *
          framework.cosetStateAmplitudeValueAt (framework.coherentLogicalIndex logical)
            (framework.coherentRestrictedIndex word) (framework.coherentStateCoordinateAt physical)) ∧
    (∀ logical error physical,
      framework.coherentExperiment.model.phaseDamagedWord logical error physical =
        framework.coherentPrintedNormalization *
          framework.basisTwoSyndromeErroredCodeAmplitudeValueAt (framework.coherentLogicalIndex logical)
            (framework.coherentPhaseIndex error) (framework.coherentStateCoordinateAt physical)) ∧
    (∀ word error, framework.coherentExperiment.model.complementaryCoefficient word error =
      (1 / (2 : Complex) ^ framework.defectingQubitCountValue) *
        framework.equationCijPhaseValueAt (framework.coherentRestrictedIndex word)
          (framework.coherentPhaseIndex error))

def CoherentCosetComponentInputAt (framework : QuantumComputerFramework T) : Prop :=
  framework.SelectedCoherentExperimentAt ∧
    framework.coherentExperiment.model.BinaryComponentsAt framework.coherentExperiment.coordinates ∧
    framework.NormalizedPrintedCosetCalibrationAt

theorem printed_cij_and_normalization_derive_coherent_expansion
    (framework : QuantumComputerFramework T)
    (formula : framework.EquationCijCosetDecompositionFormulaAt)
    (calibration : framework.NormalizedPrintedCosetCalibrationAt) :
    framework.coherentExperiment.model.ComplementaryBasisExpansionAt := by
  rcases calibration with ⟨_supportCount, _logicalCount, _nonzeroNormalization,
    restricted, phase, coefficient⟩
  intro logical word
  ext physical
  rw [restricted logical word physical,
    formula.2.2 (framework.coherentLogicalIndex logical) (framework.coherentRestrictedIndex word)
      (framework.coherentLogicalIndex logical).isLt (framework.coherentRestrictedIndex word).isLt]
  have reindex := framework.coherentPhaseIndex.sum_comp
    (fun error : Fin (2 ^ framework.defectingQubitCountValue) =>
      framework.equationCijPhaseValueAt (framework.coherentRestrictedIndex word) error *
        framework.basisTwoSyndromeErroredCodeAmplitudeValueAt
          (framework.coherentLogicalIndex logical) error (framework.coherentStateCoordinateAt physical))
  have rangeSum := Fin.sum_univ_eq_sum_range
    (fun error : Nat =>
      framework.equationCijPhaseValueAt (framework.coherentRestrictedIndex word) error *
        framework.basisTwoSyndromeErroredCodeAmplitudeValueAt
          (framework.coherentLogicalIndex logical) error (framework.coherentStateCoordinateAt physical))
    (2 ^ framework.defectingQubitCountValue)
  rw [← reindex.trans rangeSum, Finset.mul_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro error _
  rw [coefficient word error, phase logical error physical]
  ring

theorem source_coset_inputs_give_coherent_algebraic_recovery
    (framework : QuantumComputerFramework T)
    (formula : framework.EquationCijCosetDecompositionFormulaAt)
    (inputs : framework.CoherentCosetComponentInputAt)
    (first : framework.coherentExperiment.model.FirstBasisCorrectionAt)
    (second : framework.coherentExperiment.model.SecondBasisCorrectionAt) :
    framework.CoherentAlgebraicRecoveryAt := by
  rcases inputs with ⟨selected, binary, calibration⟩
  have complementary := framework.printed_cij_and_normalization_derive_coherent_expansion formula calibration
  have components : framework.coherentExperiment.model.ComponentCalculationAt :=
    ⟨framework.coherentExperiment.model.binary_components_give_codeword_partition
      framework.coherentExperiment.coordinates binary, first, complementary, second⟩
  refine ⟨selected, binary, components, ?_⟩
  intro environment
  exact framework.coherentExperiment.model.component_calculations_restore_coherent_superpositions
    (framework.coherentExperiment.coordinates.coupling environment) environment
    (framework.coherentExperiment.model.binary_components_give_supported_noise_expansion
      framework.coherentExperiment.coordinates binary environment) components

def BasisTwoRecoveryCalculation
    (framework : QuantumComputerFramework T) : Prop :=
  framework.EstablishedBasisOneRecovery →
    framework.EquationCijCosetDecompositionFormulaAt ∧
      (framework.EquationCijCosetDecompositionFormulaAt →
        framework.basisTwoSyndromeIdentifiesErrorAt
            framework.basisTwoSyndrome framework.selectedDefection
              framework.selectedSupport framework.dualC
                framework.recoveryRegime ∧
          ¬framework.syndromeRevealsLogicalStateAt
              framework.basisTwoSyndrome framework.logicalState
                framework.recoveryRegime ∧
            framework.measuringApparatusRecordsSyndromeAt
                framework.basisTwoApparatus framework.basisTwoSyndrome
                  framework.recoveryRegime ∧
              framework.basisTwoRecoveryRemovesResidualEntanglementAt
                  framework.basisTwoRecovery framework.basisTwoSyndrome
                    framework.selectedDefection framework.encodedState
                      framework.recoveryRegime ∧
                framework.CoherentCosetComponentInputAt)

def EstablishedTwoBasisDefectionReduction
    (framework : QuantumComputerFramework T) : Prop :=
  framework.EstablishedBasisOneRecovery ∧
    framework.basisTwoSyndromeIdentifiesErrorAt
        framework.basisTwoSyndrome framework.selectedDefection
          framework.selectedSupport framework.dualC framework.recoveryRegime ∧
      ¬framework.syndromeRevealsLogicalStateAt
          framework.basisTwoSyndrome framework.logicalState
            framework.recoveryRegime ∧
        framework.measuringApparatusRecordsSyndromeAt
            framework.basisTwoApparatus framework.basisTwoSyndrome
              framework.recoveryRegime ∧
          framework.basisTwoRecoveryRemovesResidualEntanglementAt
              framework.basisTwoRecovery framework.basisTwoSyndrome
                framework.selectedDefection framework.encodedState
                  framework.recoveryRegime ∧
            framework.twoBasisRecoveryReducesArbitraryDefectionAt
              framework.basisOneRecovery framework.basisTwoRecovery
                framework.selectedDefection framework.encodedState
                  framework.recoveryRegime ∧
              framework.EquationCijCosetDecompositionFormulaAt

theorem second_basis_correction_reduces_arbitrary_supported_defection
    (framework : QuantumComputerFramework T)
    (firstBasis : framework.EstablishedBasisOneRecovery)
    (calculation : framework.BasisTwoRecoveryCalculation) :
    framework.EstablishedTwoBasisDefectionReduction := by
  rcases calculation firstBasis with ⟨formula, usesFormula⟩
  rcases usesFormula formula with
    ⟨secondId, secondPrivate, secondRecorded, secondCorrected,
      cosetInputs⟩
  have firstCorrected := firstBasis.2.2.2.2.2.2.2
  have first := firstCorrected.2.2.2.2.2
  have second := secondCorrected.2.2.2.2.2
  have algebraic := framework.source_coset_inputs_give_coherent_algebraic_recovery
    formula cosetInputs first second
  have arbitraryReduction : framework.twoBasisRecoveryReducesArbitraryDefectionAt
      framework.basisOneRecovery framework.basisTwoRecovery framework.selectedDefection
        framework.encodedState framework.recoveryRegime :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, algebraic⟩
  exact
    ⟨firstBasis, secondId, secondPrivate, secondRecorded, secondCorrected,
      arbitraryReduction, formula⟩

/-- The complementary-basis route retains Steane's equation Cij. -/
theorem second_basis_correction_retains_equation_cij
    (framework : QuantumComputerFramework T)
    (reduction : framework.EstablishedTwoBasisDefectionReduction) :
    framework.EquationCijCosetDecompositionFormulaAt :=
  reduction.2.2.2.2.2.2

def ExactRestorationCalculation
    (framework : QuantumComputerFramework T) : Prop :=
  framework.EstablishedTwoBasisDefectionReduction →
    framework.CoherentPhysicalNormalizationInputAt

def EstablishedExactArbitraryDefectionRecovery
    (framework : QuantumComputerFramework T) : Prop :=
  framework.EstablishedTwoBasisDefectionReduction ∧
    framework.encodedComputerReturnedToInitialStateAt
        framework.basisOneRecovery framework.basisTwoRecovery
          framework.selectedDefection framework.encodedState
            framework.recoveryRegime ∧
      framework.computerDisentangledFromEnvironmentAndApparatusAt
        framework.basisOneRecovery framework.basisTwoRecovery
          framework.selectedDefection framework.encodedState
            framework.environment framework.basisOneApparatus
              framework.basisTwoApparatus framework.recoveryRegime

/--
The direct paper-local setup needed to ground Steane's selected recovery
model: an actual encoded arbitrary logical state and a declared supported
defection acting jointly with the environment. Syndrome extraction, both
corrections, restoration, and final disentanglement remain outputs.
-/
def SelectedExactRecoverySetup
    (framework : QuantumComputerFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.encodingRegime ∧
    framework.quantumCodeSpannedByCosetsInBasisAt
        framework.quantumCode framework.codeCPlusK framework.basisOne
          framework.encodingRegime ∧
      framework.arbitraryLogicalStateAt
          framework.logicalState framework.encodingRegime ∧
        framework.encodedAsCosetSuperpositionAt
            framework.quantumCode framework.logicalState framework.encodedState
              framework.selectedCoset framework.encodingRegime ∧
          framework.errorBelongsToFamilyAt
              framework.selectedDefection framework.correctableErrorFamily
                framework.recoveryRegime ∧
            framework.generalDefectionActsOnSupportWithEnvironmentAt
              framework.selectedDefection framework.selectedSupport
                framework.encodedState framework.environment
                  framework.recoveryRegime

theorem established_exact_recovery_exposes_selected_setup
    (framework : QuantumComputerFramework T)
    (recovery : framework.EstablishedExactArbitraryDefectionRecovery) :
    framework.SelectedExactRecoverySetup := by
  rcases recovery with ⟨twoBasis, _restored, _disentangled⟩
  rcases twoBasis with ⟨firstBasis, _secondOutputs⟩
  rcases firstBasis with
    ⟨construction, declared, _decomposition, _environmentIndependent,
      _firstOutputs⟩
  rcases construction with
    ⟨setup, basisOneSpan, _basisTwoSpan, encoding, _procedures⟩
  rcases setup with
    ⟨valid, _cPlusLinear, _cLinear, _dualLinear, _subcode, _dual,
      _firstDistance, _secondDistance, _cosets, arbitraryLogical⟩
  rcases declared with
    ⟨errorInFamily, _firstCorrectable, _secondCorrectable, errorAction⟩
  exact
    ⟨valid, basisOneSpan, arbitraryLogical, encoding, errorInFamily,
      errorAction⟩

theorem theorem_six_restores_computer_and_disentangles_environment
    (framework : QuantumComputerFramework T)
    (twoBasis : framework.EstablishedTwoBasisDefectionReduction)
    (calculation : framework.ExactRestorationCalculation) :
    framework.EstablishedExactArbitraryDefectionRecovery := by
  have algebraic := twoBasis.2.2.2.2.2.1.2
  have coherent := framework.algebraic_recovery_and_physical_normalization_give_coherent_recovery
    algebraic (calculation twoBasis)
  exact ⟨twoBasis, framework.coherent_recovery_derives_source_restoration_outputs coherent⟩

theorem exact_recovery_retains_operator_level_coherent_recovery
    (framework : QuantumComputerFramework T)
    (recovery : framework.EstablishedExactArbitraryDefectionRecovery) :
    framework.CoherentSourceRecoveryAt :=
  recovery.2.1.2.1

def HammingEntropySourceFormulaAt
    (framework : QuantumComputerFramework T) : Prop :=
  framework.binaryEntropyRateBoundsReadoutRepresentsAt
      framework.binaryEntropyRateBoundsReadout framework.quantumRate
        framework.distanceOne framework.distanceTwo
          framework.asymptoticRegime ∧
    framework.binaryEntropyRateBoundsReadout.logicalQubitCountValue =
        framework.logicalQubitCountValue ∧
      2 * framework.defectingQubitCountValue <
          framework.binaryEntropyRateBoundsReadout.firstMinimumDistanceValue ∧
        2 * framework.defectingQubitCountValue <
            framework.binaryEntropyRateBoundsReadout.secondMinimumDistanceValue ∧
          framework.binaryEntropyRateBoundsReadout.EstablishedUpperSourceFormulaAt

def ConditionalGilbertVarshamovEntropySourceFormulaAt
    (framework : QuantumComputerFramework T) : Prop :=
  framework.binaryEntropyRateBoundsReadoutRepresentsAt
      framework.binaryEntropyRateBoundsReadout framework.quantumRate
        framework.distanceOne framework.distanceTwo
          framework.asymptoticRegime ∧
    framework.binaryEntropyRateBoundsReadout.logicalQubitCountValue =
        framework.logicalQubitCountValue ∧
      framework.binaryEntropyRateBoundsReadout.ConditionalLowerSourceFormulaAt

def EqualDistanceEntropyWindowSourceFormulaAt
    (framework : QuantumComputerFramework T) : Prop :=
  framework.equalDistanceBinaryEntropyRateBoundsReadoutRepresentsAt
      framework.equalDistanceBinaryEntropyRateBoundsReadout
        framework.quantumRate framework.distanceOne
          framework.asymptoticRegime ∧
    framework.inverseEntropyDistanceWindowReadoutRepresentsAt
        framework.inverseEntropyDistanceWindowReadout framework.distanceOne
          framework.quantumRate framework.asymptoticRegime ∧
      framework.equalDistanceBinaryEntropyRateBoundsReadout.logicalQubitCountValue =
          framework.logicalQubitCountValue ∧
        2 * framework.defectingQubitCountValue <
            framework.equalDistanceBinaryEntropyRateBoundsReadout.firstMinimumDistanceValue ∧
          framework.equalDistanceBinaryEntropyRateBoundsReadout.EstablishedUpperSourceFormulaAt ∧
            framework.equalDistanceBinaryEntropyRateBoundsReadout.EqualDistanceEntropyInequalityAt ∧
              framework.inverseEntropyDistanceWindowReadout.SourceFormulaAt ∧
                framework.inverseEntropyDistanceWindowReadout.relativeMinimumDistanceValue =
                  (framework.equalDistanceBinaryEntropyRateBoundsReadout.firstMinimumDistanceValue : Real) /
                    (framework.equalDistanceBinaryEntropyRateBoundsReadout.blockLengthValue : Real)

def RateBoundsAndExistenceScope
    (framework : QuantumComputerFramework T) : Prop :=
  framework.HammingEntropySourceFormulaAt ∧
    framework.hammingUpperRateBoundCalculatedAt
        framework.quantumRate framework.distanceOne framework.distanceTwo
          framework.asymptoticRegime ∧
      framework.gilbertVarshamovClassicalExistenceBoundAt
          framework.codeCPlusK framework.distanceOne framework.asymptoticRegime ∧
        framework.gilbertVarshamovClassicalExistenceBoundAt
            framework.dualC framework.distanceTwo framework.asymptoticRegime ∧
          framework.simultaneousDualCodeExistenceConjecturedAt
              framework.codeCPlusK framework.dualC framework.distanceOne
                framework.distanceTwo framework.asymptoticRegime ∧
            framework.equalDistanceWeaklySelfDualExistenceProvedAt
                framework.codeCPlusK framework.dualC framework.distanceOne
                  framework.asymptoticRegime ∧
              framework.EqualDistanceEntropyWindowSourceFormulaAt ∧
                framework.ConditionalGilbertVarshamovEntropySourceFormulaAt ∧
                  framework.lowerQuantumRateBoundDerivedConditionallyAt
                    framework.quantumRate framework.distanceOne
                      framework.distanceTwo framework.asymptoticRegime ∧
                    ¬framework.fullNoisyQuantumChannelCapacityEstablishedAt
                      framework.asymptoticRegime

theorem rate_analysis_retains_conjecture_and_equal_distance_proof_separately
    (framework : QuantumComputerFramework T)
    (hammingFormula : framework.HammingEntropySourceFormulaAt)
    (upper :
      framework.hammingUpperRateBoundCalculatedAt
        framework.quantumRate framework.distanceOne framework.distanceTwo
          framework.asymptoticRegime)
    (gvOne :
      framework.gilbertVarshamovClassicalExistenceBoundAt
        framework.codeCPlusK framework.distanceOne framework.asymptoticRegime)
    (gvTwo :
      framework.gilbertVarshamovClassicalExistenceBoundAt
        framework.dualC framework.distanceTwo framework.asymptoticRegime)
    (conjecture :
      framework.simultaneousDualCodeExistenceConjecturedAt
        framework.codeCPlusK framework.dualC framework.distanceOne
          framework.distanceTwo framework.asymptoticRegime)
    (equalDistanceProof :
      framework.equalDistanceWeaklySelfDualExistenceProvedAt
        framework.codeCPlusK framework.dualC framework.distanceOne
          framework.asymptoticRegime)
    (equalDistanceWindow : framework.EqualDistanceEntropyWindowSourceFormulaAt)
    (conditionalFormula :
      framework.ConditionalGilbertVarshamovEntropySourceFormulaAt)
    (conditionalLower :
      framework.lowerQuantumRateBoundDerivedConditionallyAt
        framework.quantumRate framework.distanceOne framework.distanceTwo
          framework.asymptoticRegime)
    (capacityOpen :
      ¬framework.fullNoisyQuantumChannelCapacityEstablishedAt
        framework.asymptoticRegime) :
    framework.RateBoundsAndExistenceScope :=
  ⟨hammingFormula, upper, gvOne, gvTwo, conjecture, equalDistanceProof,
    equalDistanceWindow, conditionalFormula, conditionalLower, capacityOpen⟩

def StochasticReliabilityCalculation
    (framework : QuantumComputerFramework T) : Prop :=
  framework.EstablishedExactArbitraryDefectionRecovery →
    framework.stochasticDefectionModelAssumedAt
        framework.stochasticErrorModel framework.computationRegime →
      framework.differentQubitsDefectIndependentlyAt
          framework.stochasticErrorModel framework.computationRegime →
        framework.errorCorrectionIntroducesNoAdditionalDefectionAt
            framework.basisOneRecovery framework.basisTwoRecovery
              framework.computationRegime →
          framework.binomialCorrectableProbabilityCalculatedAt
              framework.stochasticErrorModel framework.distanceOne
                framework.computationRegime ∧
            framework.correctableDistanceExceedsMeanErrorsAt
                framework.distanceOne framework.stochasticErrorModel
                  framework.computationRegime ∧
              framework.failureProbabilityFallsExponentiallyAt
                  framework.stochasticErrorModel framework.distanceOne
                    framework.computationRegime ∧
                framework.resourceIncreasePolynomialAt
                    framework.quantumCode framework.computationRegime ∧
                  framework.reliableComputationWithinAssumedModelAt
                    framework.stochasticErrorModel framework.quantumCode
                      framework.computationRegime

def EstablishedModelConditionalReliability
    (framework : QuantumComputerFramework T) : Prop :=
  framework.EstablishedExactArbitraryDefectionRecovery ∧
    framework.stochasticDefectionModelAssumedAt
        framework.stochasticErrorModel framework.computationRegime ∧
      framework.differentQubitsDefectIndependentlyAt
          framework.stochasticErrorModel framework.computationRegime ∧
        framework.errorCorrectionIntroducesNoAdditionalDefectionAt
            framework.basisOneRecovery framework.basisTwoRecovery
              framework.computationRegime ∧
          framework.binomialCorrectableProbabilityCalculatedAt
              framework.stochasticErrorModel framework.distanceOne
                framework.computationRegime ∧
            framework.correctableDistanceExceedsMeanErrorsAt
                framework.distanceOne framework.stochasticErrorModel
                  framework.computationRegime ∧
              framework.failureProbabilityFallsExponentiallyAt
                  framework.stochasticErrorModel framework.distanceOne
                    framework.computationRegime ∧
                framework.resourceIncreasePolynomialAt
                    framework.quantumCode framework.computationRegime ∧
                  framework.reliableComputationWithinAssumedModelAt
                    framework.stochasticErrorModel framework.quantumCode
                      framework.computationRegime

theorem stochastic_independent_errors_give_conditional_exponential_reliability
    (framework : QuantumComputerFramework T)
    (recovery : framework.EstablishedExactArbitraryDefectionRecovery)
    (model :
      framework.stochasticDefectionModelAssumedAt
        framework.stochasticErrorModel framework.computationRegime)
    (independent :
      framework.differentQubitsDefectIndependentlyAt
        framework.stochasticErrorModel framework.computationRegime)
    (noiselessCorrection :
      framework.errorCorrectionIntroducesNoAdditionalDefectionAt
        framework.basisOneRecovery framework.basisTwoRecovery
          framework.computationRegime)
    (calculation : framework.StochasticReliabilityCalculation) :
    framework.EstablishedModelConditionalReliability :=
  ⟨recovery, model, independent, noiselessCorrection,
    calculation recovery model independent noiselessCorrection⟩

def QualifiedScope (framework : QuantumComputerFramework T) : Prop :=
  framework.simultaneousDualCodeExistenceConjecturedAt
      framework.codeCPlusK framework.dualC framework.distanceOne
        framework.distanceTwo framework.asymptoticRegime ∧
    ¬framework.fullNoisyQuantumChannelCapacityEstablishedAt
        framework.asymptoticRegime ∧
      framework.errorCorrectionIntroducesNoAdditionalDefectionAt
          framework.basisOneRecovery framework.basisTwoRecovery
            framework.computationRegime ∧
        ¬framework.noiseDuringCorrectionAnalyzedAt
          framework.quantumCode framework.computationRegime

def CompleteScopedResult (framework : QuantumComputerFramework T) : Prop :=
  framework.EstablishedParityInterpretation ∧
    framework.EstablishedCosetCodeConstruction ∧
      framework.EstablishedExactArbitraryDefectionRecovery ∧
        framework.RateBoundsAndExistenceScope ∧
          framework.EstablishedModelConditionalReliability ∧
            framework.QualifiedScope

theorem interference_recovery_rate_model_and_scope_assemble_complete_result
    (framework : QuantumComputerFramework T)
    (interference : framework.EstablishedParityInterpretation)
    (construction : framework.EstablishedCosetCodeConstruction)
    (recovery : framework.EstablishedExactArbitraryDefectionRecovery)
    (rates : framework.RateBoundsAndExistenceScope)
    (reliability : framework.EstablishedModelConditionalReliability)
    (scope : framework.QualifiedScope) :
    framework.CompleteScopedResult :=
  ⟨interference, construction, recovery, rates, reliability, scope⟩

def toExactQuantumErrorRecoveryContext
    (framework : QuantumComputerFramework T) :
    ExactQuantumErrorRecoveryContext
      T.Description T.QuantumCode T.LogicalState T.EncodedState
        T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime where
  selectedDescription := framework.description
  selectedCode := framework.quantumCode
  selectedLogicalState := framework.logicalState
  selectedEncodedState := framework.encodedState
  selectedErrorFamily := framework.correctableErrorFamily
  selectedError := framework.selectedDefection
  selectedAmplitudeSyndrome := framework.basisOneSyndrome
  selectedPhaseSyndrome := framework.basisTwoSyndrome
  selectedAmplitudeRecovery := framework.basisOneRecovery
  selectedPhaseRecovery := framework.basisTwoRecovery
  selectedEnvironment := framework.environment
  selectedRegime := framework.recoveryRegime
  descriptionValidAt := fun description _ =>
    framework.descriptionValidAt description framework.encodingRegime
  codeSelectedAt := fun code _ =>
    framework.quantumCodeSpannedByCosetsInBasisAt
      code framework.codeCPlusK framework.basisOne framework.encodingRegime
  arbitraryLogicalStateAt := fun logicalState _ =>
    framework.arbitraryLogicalStateAt logicalState framework.encodingRegime
  encodesAt := fun code logicalState encodedState _ =>
    framework.encodedAsCosetSuperpositionAt
      code logicalState encodedState framework.selectedCoset
        framework.encodingRegime
  errorBelongsToFamilyAt := framework.errorBelongsToFamilyAt
  errorActsWithEnvironmentAt := fun error encoded environment regime =>
    framework.generalDefectionActsOnSupportWithEnvironmentAt
      error framework.selectedSupport encoded environment regime
  amplitudeSyndromeIdentifiesCorrectablePartAt :=
    fun syndrome error _ regime =>
      framework.basisOneSyndromeIdentifiesErrorAt
        syndrome error framework.selectedSupport framework.codeCPlusK regime
  amplitudeSyndromeRevealsLogicalStateAt :=
    framework.syndromeRevealsLogicalStateAt
  amplitudeRecoveryRemovesIdentifiedPartAt :=
    framework.basisOneRecoveryCorrectsAllCosetsInParallelAt
  phaseSyndromeIdentifiesCorrectablePartAt :=
    fun syndrome error _ regime =>
      framework.basisTwoSyndromeIdentifiesErrorAt
        syndrome error framework.selectedSupport framework.dualC regime
  phaseSyndromeRevealsLogicalStateAt :=
    framework.syndromeRevealsLogicalStateAt
  phaseRecoveryRemovesIdentifiedPartAt :=
    framework.basisTwoRecoveryRemovesResidualEntanglementAt
  twoBasisRecoveryReducesArbitraryErrorAt :=
    framework.twoBasisRecoveryReducesArbitraryDefectionAt
  encodedStateRestoredAt := framework.encodedComputerReturnedToInitialStateAt
  recoveredSystemIndependentOfEnvironmentAt :=
    fun first second error encoded environment regime =>
      framework.computerDisentangledFromEnvironmentAndApparatusAt
        first second error encoded environment framework.basisOneApparatus
          framework.basisTwoApparatus regime

def toExactQuantumErrorRecoveryModel
    (framework : QuantumComputerFramework T) :
    ExactQuantumErrorRecoveryModel
      T.Description T.QuantumCode T.LogicalState T.EncodedState
        T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime :=
  framework.toExactQuantumErrorRecoveryContext.selectedModel

theorem exact_recovery_model_retains_paper_semantics
    (framework : QuantumComputerFramework T) :
    framework.toExactQuantumErrorRecoveryContext
      |>.SelectedExactRecoverySemanticsAt
        framework.toExactQuantumErrorRecoveryModel :=
  rfl

/-- Map Steane's encoded-state and declared-defection setup to the shared setup. -/
theorem paper_inputs_make_shared_selected_recovery_setup
    (framework : QuantumComputerFramework T)
    (setup : framework.SelectedExactRecoverySetup) :
    framework.toExactQuantumErrorRecoveryContext
      |>.SelectedRecoverySetupAt
        framework.toExactQuantumErrorRecoveryModel := by
  rcases setup with
    ⟨valid, basisOneSpan, arbitraryLogical, encoding, errorInFamily,
      errorAction⟩
  exact
    ⟨framework.exact_recovery_model_retains_paper_semantics,
      ⟨valid, basisOneSpan, arbitraryLogical, encoding⟩,
      ⟨errorInFamily, errorAction⟩⟩

def toExactQuantumErrorRecoveryInterpretation
    (framework : QuantumComputerFramework T) :
    ExactQuantumErrorRecoveryInterpretation
      SteaneTheory SteaneWorld T.Description T.QuantumCode T.LogicalState
        T.EncodedState T.ErrorFamily T.Error T.Syndrome T.Recovery
          T.Environment T.Regime where
  theoryUsesExactRecoveryModel :=
    framework.theoryUsesSelectedRecoveryModelAt
  exactRecoveryModelRepresentsWorld :=
    framework.selectedRecoveryModelRepresentsWorldAt
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

/--
Steane, original arXiv pp. 20-26, Theorems 5-6 and Eqs. (20)-(33): execute the
coset construction, supported defection, first-basis correction,
complementary second-basis correction, and final restoration calculation in
source order to build the complete shared recovery route before any terminal
endpoint exists.
-/
theorem steane_source_inputs_make_shared_recovery_route_applicable
    (framework : QuantumComputerFramework T)
    (setup : framework.CodeConstructionSetup)
    (constructionCalculation : framework.CosetCodeConstructionCalculation)
    (defection : framework.DeclaredSupportedDefection)
    (basisOneCalculation : framework.BasisOneRecoveryCalculation)
    (basisTwoCalculation : framework.BasisTwoRecoveryCalculation)
    (restorationCalculation : framework.ExactRestorationCalculation) :
    framework.toExactQuantumErrorRecoveryContext
      |>.ExactQuantumErrorRecoveryRouteApplicableAt
        framework.toExactQuantumErrorRecoveryModel := by
  have constructionOutputs := constructionCalculation setup
  have construction : framework.EstablishedCosetCodeConstruction :=
    ⟨setup, constructionOutputs⟩
  have basisOneOutputs := basisOneCalculation construction defection
  have basisOne : framework.EstablishedBasisOneRecovery :=
    ⟨construction, defection, basisOneOutputs⟩
  have basisTwoFormulaAndCalculation := basisTwoCalculation basisOne
  rcases basisTwoFormulaAndCalculation with ⟨equationCij, usesEquationCij⟩
  rcases usesEquationCij equationCij with
    ⟨secondId, secondPrivate, secondRecorded, secondCorrected,
      _cosetInputs⟩
  have twoBasis := framework.second_basis_correction_reduces_arbitrary_supported_defection
    basisOne basisTwoCalculation
  have arbitraryReduction := twoBasis.2.2.2.2.2.1
  have restorationOutputs :=
    (framework.theorem_six_restores_computer_and_disentangles_environment
      twoBasis restorationCalculation).2
  rcases setup with
    ⟨valid, _cPlusLinear, _cLinear, _dualLinear, _subcode, _dual,
      _firstDistance, _secondDistance, _cosets, arbitraryLogical⟩
  rcases constructionOutputs with
    ⟨basisOneSpan, _basisTwoSpan, encoding, _encoderProcedure,
      _basisOneProcedure, _basisTwoProcedure⟩
  rcases defection with
    ⟨errorInFamily, _firstCorrectable, _secondCorrectable, errorAction⟩
  rcases basisOneOutputs with
    ⟨_decomposition, _environmentIndependent, firstId, firstPrivate,
      _firstRecorded, firstCorrected⟩
  rcases restorationOutputs with ⟨restored, disentangled⟩
  let shared := framework.toExactQuantumErrorRecoveryContext
  let model := framework.toExactQuantumErrorRecoveryModel
  have sharedEncoding : shared.SelectedEncodingAt model :=
    ⟨valid, basisOneSpan, arbitraryLogical, encoding⟩
  have sharedError : shared.DeclaredCorrectableErrorAt model :=
    ⟨errorInFamily, errorAction⟩
  have amplitudeCalculation :
      shared.AmplitudeRecoveryCalculationAt model := by
    intro _ _
    exact ⟨firstId, firstPrivate, firstCorrected⟩
  have amplitude : shared.EstablishedAmplitudeRecoveryAt model :=
    shared.amplitude_calculation_establishes_nonrevealing_amplitude_recovery
      sharedEncoding sharedError amplitudeCalculation
  have phaseCalculation : shared.PhaseRecoveryCalculationAt model := by
    intro _
    exact ⟨secondId, secondPrivate, secondCorrected⟩
  have complementary : shared.EstablishedTwoBasisRecoveryAt model :=
    shared.phase_calculation_establishes_complementary_recovery
      amplitude phaseCalculation
  have reductionCalculation :
      shared.ArbitraryErrorReductionCalculationAt model := by
    intro _
    exact arbitraryReduction
  have reduction : shared.EstablishedArbitraryErrorReductionAt model :=
    shared.two_basis_calculation_reduces_arbitrary_supported_error
      complementary reductionCalculation
  have sharedRestoration : shared.ExactRestorationCalculationAt model := by
    intro _
    exact ⟨restored, disentangled⟩
  have applicable : shared.ExactQuantumErrorRecoveryRouteApplicableAt model :=
    shared.reduction_and_restoration_calculation_make_route_applicable
      framework.exact_recovery_model_retains_paper_semantics
        reduction sharedRestoration
  exact applicable

/-- The source-ordered route realizes the ordinary shared mechanism directly. -/
theorem steane_source_inputs_realize_mechanistic_recovery_explanation
    (framework : QuantumComputerFramework T)
    (setup : framework.CodeConstructionSetup)
    (constructionCalculation : framework.CosetCodeConstructionCalculation)
    (defection : framework.DeclaredSupportedDefection)
    (basisOneCalculation : framework.BasisOneRecoveryCalculation)
    (basisTwoCalculation : framework.BasisTwoRecoveryCalculation)
    (restorationCalculation : framework.ExactRestorationCalculation) :
    framework.toExactQuantumErrorRecoveryModel
      |>.DirectMechanisticExactRecoveryExplanationAt :=
  framework.toExactQuantumErrorRecoveryContext
    |>.applicable_route_realizes_mechanistic_exact_recovery_explanation
      (framework.steane_source_inputs_make_shared_recovery_route_applicable
        setup constructionCalculation defection basisOneCalculation
          basisTwoCalculation restorationCalculation)

/-!
The source derivation retains the coset-code construction and parity-check
procedures, first-basis correction of all logical cosets in parallel, the
residual environment-entanglement intermediate, complementary-basis removal,
and final disentanglement from both apparatuses and environment.
-/
def steaneRecoveryDerivationObtains
    (framework : QuantumComputerFramework T) :
    SteaneRecoveryDerivation -> Prop
  | .cosetParityChecksTwoBasisCorrectionAndFinalDisentanglement =>
      framework.CodeConstructionSetup ∧
        framework.CosetCodeConstructionCalculation ∧
          framework.DeclaredSupportedDefection ∧
            framework.BasisOneRecoveryCalculation ∧
              framework.BasisTwoRecoveryCalculation ∧
                framework.ExactRestorationCalculation

/-!
The raw coset, parity-check, and two-basis correction inputs realize the
source-sensitive mechanism without consuming an established shared recovery
or its ordinary mechanistic explanation.
-/
theorem
    coset_parity_check_recovery_realizes_source_mechanistic_exact_recovery_explanation
    (framework : QuantumComputerFramework T)
    (setup : framework.CodeConstructionSetup)
    (constructionCalculation : framework.CosetCodeConstructionCalculation)
    (defection : framework.DeclaredSupportedDefection)
    (basisOneCalculation : framework.BasisOneRecoveryCalculation)
    (basisTwoCalculation : framework.BasisTwoRecoveryCalculation)
    (restorationCalculation : framework.ExactRestorationCalculation) :
    framework.toExactQuantumErrorRecoveryModel
      |>.DirectSourceMechanisticExactRecoveryExplanationAt
        .cosetParityChecksTwoBasisCorrectionAndFinalDisentanglement
          framework.steaneRecoveryDerivationObtains := by
  have route :=
    framework.steane_source_inputs_make_shared_recovery_route_applicable
      setup constructionCalculation defection basisOneCalculation
        basisTwoCalculation restorationCalculation
  have sourceRealized :
      framework.steaneRecoveryDerivationObtains
        .cosetParityChecksTwoBasisCorrectionAndFinalDisentanglement :=
    ⟨setup, constructionCalculation, defection, basisOneCalculation,
      basisTwoCalculation, restorationCalculation⟩
  exact
    framework.toExactQuantumErrorRecoveryContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_exact_recovery_explanation
        .cosetParityChecksTwoBasisCorrectionAndFinalDisentanglement
          framework.steaneRecoveryDerivationObtains sourceRealized route

/--
Steane's selected coset-code model can be compared with an independently
sourced no-cloning model over entirely different physical carrier types.
-/
def cosetCodeNoCloningRecoveryHandoff
    (framework : QuantumComputerFramework T)
    {ReplicationDescription : Type uReplicationDescription}
    {ReplicationSystem : Type uReplicationSystem}
    {ReplicationState : Type uReplicationState}
    {ReplicationDevice : Type uReplicationDevice}
    {ReplicationMachineState : Type uReplicationMachineState}
    {ReplicationOutput : Type uReplicationOutput}
    {ReplicationRegime : Type uReplicationRegime}
    (replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime)
    (logicalStateMatchesReplicationStateAt :
      T.LogicalState -> ReplicationState -> Prop)
    (distributedEncodingAt :
      T.QuantumCode -> T.LogicalState -> T.EncodedState -> Prop)
    (encodedStateContainsIndependentCopyAt :
      T.EncodedState -> ReplicationState -> Prop)
    (recoveredStateContainsIndependentCopyAt :
      T.Recovery -> T.Recovery -> T.Error -> T.EncodedState ->
        ReplicationState -> Prop) :
    NoCloningExactRecoveryHandoff
      T.Description T.QuantumCode T.LogicalState T.EncodedState
        T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime
          ReplicationDescription ReplicationSystem ReplicationState
            ReplicationDevice ReplicationMachineState ReplicationOutput
              ReplicationRegime where
  recoveryModel := framework.toExactQuantumErrorRecoveryModel
  replicationModel := replicationContext.selectedModel
  logicalStateMatchesReplicationStateAt :=
    logicalStateMatchesReplicationStateAt
  distributedEncodingAt := distributedEncodingAt
  encodedStateContainsIndependentCopyAt :=
    encodedStateContainsIndependentCopyAt
  recoveredStateContainsIndependentCopyAt :=
    recoveredStateContainsIndependentCopyAt

/--
Steane's compatibility derivation retains the selected coset encoding,
equation Cij, both parity-check apparatus records, and the separate absence
of independent copies after encoding and recovery.
-/
def steaneEncodingCompatibilityDerivationObtains
    (framework : QuantumComputerFramework T)
    {ReplicationDescription : Type uReplicationDescription}
    {ReplicationSystem : Type uReplicationSystem}
    {ReplicationState : Type uReplicationState}
    {ReplicationDevice : Type uReplicationDevice}
    {ReplicationMachineState : Type uReplicationMachineState}
    {ReplicationOutput : Type uReplicationOutput}
    {ReplicationRegime : Type uReplicationRegime}
    (handoff :
      NoCloningExactRecoveryHandoff
        T.Description T.QuantumCode T.LogicalState T.EncodedState
          T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime
            ReplicationDescription ReplicationSystem ReplicationState
              ReplicationDevice ReplicationMachineState ReplicationOutput
                ReplicationRegime) :
    SteaneEncodingCompatibilityDerivation -> Prop
  | .cosetParityEncodingAndApparatusOnlySyndromes =>
      framework.CodeConstructionSetup /\
        framework.CosetCodeConstructionCalculation /\
          framework.DeclaredSupportedDefection /\
            framework.BasisOneRecoveryCalculation /\
              framework.BasisTwoRecoveryCalculation /\
                framework.ExactRestorationCalculation /\
                  framework.encodedAsCosetSuperpositionAt
                      framework.quantumCode framework.logicalState
                        framework.encodedState framework.selectedCoset
                          framework.encodingRegime /\
                    framework.EquationCijCosetDecompositionFormulaAt /\
                      framework.measuringApparatusRecordsSyndromeAt
                          framework.basisOneApparatus
                            framework.basisOneSyndrome
                              framework.recoveryRegime /\
                        framework.measuringApparatusRecordsSyndromeAt
                            framework.basisTwoApparatus
                              framework.basisTwoSyndrome
                                framework.recoveryRegime /\
                          handoff.logicalStateMatchesReplicationStateAt
                              framework.logicalState
                                handoff.replicationModel.superposedState /\
                            handoff.distributedEncodingAt
                                framework.quantumCode framework.logicalState
                                  framework.encodedState /\
                              ¬handoff.encodedStateContainsIndependentCopyAt
                                  framework.encodedState
                                    handoff.replicationModel.superposedState /\
                                ¬handoff.recoveredStateContainsIndependentCopyAt
                                    framework.basisOneRecovery
                                      framework.basisTwoRecovery
                                        framework.selectedDefection
                                          framework.encodedState
                                            handoff.replicationModel.superposedState

/--
Theorem 6's coset/parity-check recovery, independently sourced no-cloning,
and apparatus-only encoding comparison coexist without producing a second
independent copy of the unknown logical state.
-/
theorem
    coset_recovery_and_independent_no_cloning_realize_source_sensitive_compatibility
    (framework : QuantumComputerFramework T)
    {ReplicationDescription : Type uReplicationDescription}
    {ReplicationSystem : Type uReplicationSystem}
    {ReplicationState : Type uReplicationState}
    {ReplicationDevice : Type uReplicationDevice}
    {ReplicationMachineState : Type uReplicationMachineState}
    {ReplicationOutput : Type uReplicationOutput}
    {ReplicationRegime : Type uReplicationRegime}
    (replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime)
    (logicalStateMatchesReplicationStateAt :
      T.LogicalState -> ReplicationState -> Prop)
    (distributedEncodingAt :
      T.QuantumCode -> T.LogicalState -> T.EncodedState -> Prop)
    (encodedStateContainsIndependentCopyAt :
      T.EncodedState -> ReplicationState -> Prop)
    (recoveredStateContainsIndependentCopyAt :
      T.Recovery -> T.Recovery -> T.Error -> T.EncodedState ->
        ReplicationState -> Prop)
    {ReplicationDerivation : Type}
    (replicationSourceDerivation : ReplicationDerivation)
    (replicationDerivationObtains : ReplicationDerivation -> Prop)
    (replicationObstruction :
      replicationContext.selectedModel
        |>.NonvacuousLinearStateReplicationObstructionAt)
    (replicationExplanation :
      replicationContext.selectedModel
        |>.DirectSourceStructuralLinearReplicationObstructionExplanationAt
          replicationSourceDerivation replicationDerivationObtains)
    (setup : framework.CodeConstructionSetup)
    (constructionCalculation : framework.CosetCodeConstructionCalculation)
    (defection : framework.DeclaredSupportedDefection)
    (basisOneCalculation : framework.BasisOneRecoveryCalculation)
    (basisTwoCalculation : framework.BasisTwoRecoveryCalculation)
    (restorationCalculation : framework.ExactRestorationCalculation)
    (stateAlignment :
      logicalStateMatchesReplicationStateAt framework.logicalState
        replicationContext.selectedModel.superposedState)
    (distributedEncoding :
      distributedEncodingAt framework.quantumCode framework.logicalState
        framework.encodedState)
    (encodedNoCopy :
      ¬encodedStateContainsIndependentCopyAt framework.encodedState
        replicationContext.selectedModel.superposedState)
    (recoveredNoCopy :
      ¬recoveredStateContainsIndependentCopyAt
        framework.basisOneRecovery framework.basisTwoRecovery
          framework.selectedDefection framework.encodedState
            replicationContext.selectedModel.superposedState) :
    (framework.cosetCodeNoCloningRecoveryHandoff
      replicationContext logicalStateMatchesReplicationStateAt
        distributedEncodingAt encodedStateContainsIndependentCopyAt
          recoveredStateContainsIndependentCopyAt)
      |>.SourceSensitiveNoCloningExactRecoveryCompositionAt
        framework.toExactQuantumErrorRecoveryContext replicationContext
          .cosetParityChecksTwoBasisCorrectionAndFinalDisentanglement
          framework.steaneRecoveryDerivationObtains
          replicationSourceDerivation replicationDerivationObtains
          .cosetParityEncodingAndApparatusOnlySyndromes
          (framework.steaneEncodingCompatibilityDerivationObtains
            (framework.cosetCodeNoCloningRecoveryHandoff
              replicationContext logicalStateMatchesReplicationStateAt
                distributedEncodingAt encodedStateContainsIndependentCopyAt
                  recoveredStateContainsIndependentCopyAt)) := by
  let handoff :=
    framework.cosetCodeNoCloningRecoveryHandoff
      replicationContext logicalStateMatchesReplicationStateAt
        distributedEncodingAt encodedStateContainsIndependentCopyAt
          recoveredStateContainsIndependentCopyAt
  have recoveryRoute :=
    framework.steane_source_inputs_make_shared_recovery_route_applicable
      setup constructionCalculation defection basisOneCalculation
        basisTwoCalculation restorationCalculation
  have recovery :=
    framework.toExactQuantumErrorRecoveryContext
      |>.applicable_route_exhibits_nonvacuous_exact_quantum_error_recovery
        recoveryRoute
  have compatibility :=
    handoff
      |>.selected_state_distributed_encoding_and_copy_exclusion_realize_compatibility
        recovery stateAlignment distributedEncoding encodedNoCopy
          recoveredNoCopy
  have composed :=
    handoff
      |>.recovery_obstruction_and_encoding_compatibility_realize_no_cloning_composition
        recovery replicationObstruction compatibility
  have construction :=
    framework.theorem_five_constructs_coset_code_and_physical_correction_procedures
      setup constructionCalculation
  have basisOneOutputs := basisOneCalculation construction defection
  have firstBasis : framework.EstablishedBasisOneRecovery :=
    ⟨construction, defection, basisOneOutputs⟩
  have secondBasisData := basisTwoCalculation firstBasis
  have secondBasisOutputs := secondBasisData.2 secondBasisData.1
  exact
    handoff
      |>.source_explanations_and_encoding_derivation_realize_source_sensitive_no_cloning_recovery_composition
        framework.toExactQuantumErrorRecoveryContext replicationContext
        SteaneRecoveryDerivation.cosetParityChecksTwoBasisCorrectionAndFinalDisentanglement
        framework.steaneRecoveryDerivationObtains
        replicationSourceDerivation replicationDerivationObtains
        SteaneEncodingCompatibilityDerivation.cosetParityEncodingAndApparatusOnlySyndromes
        (framework.steaneEncodingCompatibilityDerivationObtains handoff)
        composed framework.exact_recovery_model_retains_paper_semantics rfl
        (framework
          |>.coset_parity_check_recovery_realizes_source_mechanistic_exact_recovery_explanation
            setup constructionCalculation defection basisOneCalculation
              basisTwoCalculation restorationCalculation)
        replicationExplanation
        ⟨setup, constructionCalculation, defection, basisOneCalculation,
          basisTwoCalculation, restorationCalculation,
            (constructionCalculation setup).2.2.1, secondBasisData.1,
              basisOneOutputs.2.2.2.2.1, secondBasisOutputs.2.2.1,
                stateAlignment, distributedEncoding,
                  encodedNoCopy, recoveredNoCopy⟩

theorem theorem_six_realizes_shared_exact_recovery
    (framework : QuantumComputerFramework T)
    (recovery : framework.EstablishedExactArbitraryDefectionRecovery) :
    framework.toExactQuantumErrorRecoveryContext
      |>.EstablishedExactQuantumErrorRecoveryAt
        framework.toExactQuantumErrorRecoveryModel := by
  let shared := framework.toExactQuantumErrorRecoveryContext
  let model := framework.toExactQuantumErrorRecoveryModel
  rcases recovery with ⟨twoBasis, restored, disentangled⟩
  rcases twoBasis with
    ⟨firstBasis, secondId, secondPrivate, secondRecorded,
      secondCorrected, arbitraryReduction, _equationCij⟩
  rcases firstBasis with
    ⟨construction, declared, decomposition, environmentIndependent,
      firstId, firstPrivate, firstRecorded, firstCorrected⟩
  rcases construction with
    ⟨setup, basisOneSpan, basisTwoSpan, encoding, encoderProcedure,
      basisOneProcedure, basisTwoProcedure⟩
  rcases setup with
    ⟨valid, cPlusLinear, cLinear, dualLinear, subcode, dual,
      firstDistance, secondDistance, cosets, arbitraryLogical⟩
  rcases declared with
    ⟨errorInFamily, firstCorrectable, secondCorrectable, errorAction⟩
  have sharedEncoding : shared.SelectedEncodingAt model :=
    ⟨valid, basisOneSpan, arbitraryLogical, encoding⟩
  have sharedError : shared.DeclaredCorrectableErrorAt model :=
    ⟨errorInFamily, errorAction⟩
  have amplitudeCalculation :
      shared.AmplitudeRecoveryCalculationAt model := by
    intro _ _
    exact ⟨firstId, firstPrivate, firstCorrected⟩
  have amplitude : shared.EstablishedAmplitudeRecoveryAt model :=
    shared.amplitude_calculation_establishes_nonrevealing_amplitude_recovery
      sharedEncoding sharedError amplitudeCalculation
  have phaseCalculation :
      shared.PhaseRecoveryCalculationAt model := by
    intro _
    exact ⟨secondId, secondPrivate, secondCorrected⟩
  have complementary : shared.EstablishedTwoBasisRecoveryAt model :=
    shared.phase_calculation_establishes_complementary_recovery
      amplitude phaseCalculation
  have reductionCalculation :
      shared.ArbitraryErrorReductionCalculationAt model := by
    intro _
    exact arbitraryReduction
  have reduction : shared.EstablishedArbitraryErrorReductionAt model :=
    shared.two_basis_calculation_reduces_arbitrary_supported_error
      complementary reductionCalculation
  have restorationCalculation :
      shared.ExactRestorationCalculationAt model := by
    intro _
    exact ⟨restored, disentangled⟩
  have applicable :
      shared.ExactQuantumErrorRecoveryRouteApplicableAt model :=
    shared.reduction_and_restoration_calculation_make_route_applicable
      framework.exact_recovery_model_retains_paper_semantics
        reduction restorationCalculation
  exact
    shared.applicable_route_establishes_exact_quantum_error_recovery
      applicable

/--
Original arXiv p. 26, at the end of Theorem 6, reaches the direct shared
stopping point: the selected encoding and supported error have both
nonrevealing recovery stages, reduction, restoration, and environmental
decoupling. Rate, existence, and noisy-correction claims remain paper-local.
-/
theorem theorem_six_exhibits_nonvacuous_shared_exact_recovery
    (framework : QuantumComputerFramework T)
    (recovery : framework.EstablishedExactArbitraryDefectionRecovery) :
    framework.toExactQuantumErrorRecoveryModel
      |>.NonvacuousExactQuantumErrorRecoveryAt :=
  framework.toExactQuantumErrorRecoveryContext
    |>.established_recovery_exhibits_nonvacuous_exact_quantum_error_recovery
      (framework.theorem_six_realizes_shared_exact_recovery recovery)

/--
Theorem 6's complementary correction stages realize the shared mechanistic
explanation of supported-defection reduction followed by restoration and
disentanglement from apparatus and environment.
-/
theorem theorem_six_realizes_mechanistic_recovery_explanation
    (framework : QuantumComputerFramework T)
    (recovery : framework.EstablishedExactArbitraryDefectionRecovery) :
    framework.toExactQuantumErrorRecoveryModel
      |>.DirectMechanisticExactRecoveryExplanationAt :=
  framework.toExactQuantumErrorRecoveryModel
    |>.nonvacuous_exact_recovery_realizes_mechanistic_explanation
      (framework.theorem_six_exhibits_nonvacuous_shared_exact_recovery
        recovery)

/--
Construct shared theory/model/world grounding from the direct encoded-state
and declared-defection setup plus paper-local semantic bridges, independently
of Theorem 6's syndrome, correction, restoration, and disentanglement outputs.
-/
theorem recovery_model_inputs_establish_shared_grounding
    (framework : QuantumComputerFramework T)
    (setup : framework.SelectedExactRecoverySetup)
    (theoryUse :
      framework.theoryUsesSelectedRecoveryModelAt
        .quantumInterferenceAndErrorCorrection
          framework.toExactQuantumErrorRecoveryModel)
    (represents :
      framework.selectedRecoveryModelRepresentsWorldAt
        framework.toExactQuantumErrorRecoveryModel
          .selectedEncodedQuantumComputer)
    (theoryTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.theoryAcceptsSharedClaimAt
            .quantumInterferenceAndErrorCorrection
              framework.toExactQuantumErrorRecoveryModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.worldRealizesSharedClaimAt
            .selectedEncodedQuantumComputer
              framework.toExactQuantumErrorRecoveryModel claim) :
    framework.toExactQuantumErrorRecoveryContext.TheoryModelGroundingAt
      framework.toExactQuantumErrorRecoveryInterpretation
        .quantumInterferenceAndErrorCorrection
          .selectedEncodedQuantumComputer
            framework.toExactQuantumErrorRecoveryModel := by
  apply
    framework.toExactQuantumErrorRecoveryContext
      |>.theory_model_inputs_establish_grounding
        framework.toExactQuantumErrorRecoveryInterpretation
  · exact framework.paper_inputs_make_shared_selected_recovery_setup setup
  · exact theoryUse
  · exact represents
  · exact theoryTransfer
  · exact worldTransfer

theorem theorem_six_establishes_grounded_shared_recovery
    (framework : QuantumComputerFramework T)
    (recovery : framework.EstablishedExactArbitraryDefectionRecovery)
    (theoryUse :
      framework.theoryUsesSelectedRecoveryModelAt
        .quantumInterferenceAndErrorCorrection
          framework.toExactQuantumErrorRecoveryModel)
    (represents :
      framework.selectedRecoveryModelRepresentsWorldAt
        framework.toExactQuantumErrorRecoveryModel
          .selectedEncodedQuantumComputer)
    (theoryTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.theoryAcceptsSharedClaimAt
            .quantumInterferenceAndErrorCorrection
              framework.toExactQuantumErrorRecoveryModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.worldRealizesSharedClaimAt
            .selectedEncodedQuantumComputer
              framework.toExactQuantumErrorRecoveryModel claim) :
    framework.toExactQuantumErrorRecoveryContext
      |>.TheoryModelGroundedExactQuantumErrorRecoveryAt
        framework.toExactQuantumErrorRecoveryInterpretation
          .quantumInterferenceAndErrorCorrection
            .selectedEncodedQuantumComputer
              framework.toExactQuantumErrorRecoveryModel := by
  have setup :=
    framework.established_exact_recovery_exposes_selected_setup recovery
  exact
    framework.toExactQuantumErrorRecoveryContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toExactQuantumErrorRecoveryInterpretation
          (framework.theorem_six_realizes_shared_exact_recovery recovery)
          (framework.recovery_model_inputs_establish_shared_grounding
            setup theoryUse represents theoryTransfer worldTransfer)

theorem grounded_steane_recovery_transfers_every_shared_claim
    (framework : QuantumComputerFramework T)
    (recovery : framework.EstablishedExactArbitraryDefectionRecovery)
    (theoryUse :
      framework.theoryUsesSelectedRecoveryModelAt
        .quantumInterferenceAndErrorCorrection
          framework.toExactQuantumErrorRecoveryModel)
    (represents :
      framework.selectedRecoveryModelRepresentsWorldAt
        framework.toExactQuantumErrorRecoveryModel
          .selectedEncodedQuantumComputer)
    (theoryTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.theoryAcceptsSharedClaimAt
            .quantumInterferenceAndErrorCorrection
              framework.toExactQuantumErrorRecoveryModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.worldRealizesSharedClaimAt
            .selectedEncodedQuantumComputer
              framework.toExactQuantumErrorRecoveryModel claim) :
    ∀ claim,
      (framework.toExactQuantumErrorRecoveryContext.toTheoryModelContext
          framework.toExactQuantumErrorRecoveryInterpretation).theoryEntails
        (ExactQuantumErrorRecoveryContext.recoveryTheoryAt
          SteaneTheory.quantumInterferenceAndErrorCorrection
            framework.toExactQuantumErrorRecoveryModel) claim () ∧
      (framework.toExactQuantumErrorRecoveryContext.toTheoryModelContext
          framework.toExactQuantumErrorRecoveryInterpretation).trueIn
        (ExactQuantumErrorRecoveryContext.recoveryWorldAt
          SteaneWorld.selectedEncodedQuantumComputer
            framework.toExactQuantumErrorRecoveryModel) claim () :=
  framework.toExactQuantumErrorRecoveryContext
    |>.grounded_recovery_transfers_all_claims_to_theory_and_world
      framework.toExactQuantumErrorRecoveryInterpretation
        (framework.theorem_six_establishes_grounded_shared_recovery
          recovery theoryUse represents theoryTransfer worldTransfer)

open PhysicsLogic.Framework.ExactQuantumErrorRecoveryContext.Countermodels in
theorem original_simplex_code_realizes_private_complementary_coset_recovery :
    PhysicalSteaneDualCosetCodeAt physicalSteane1996CodeReadout ∧
      physicalCssSimplexGeneratorRow .steane1996CosetParityChecks .first =
          ⟨false, false, false, true, true, true, true⟩ ∧
        physicalCssParityCheckRow .steane1996CosetParityChecks .first =
            ⟨false, true, true, true, true, false, false⟩ ∧
          physicalSteane1996CodeReadout.logicalZeroOddSectorCoefficient = 0 ∧
            physicalSteane1996CodeReadout.logicalOneEvenSectorCoefficient = 0 ∧
              (∀ logical index error,
                physicalCssSyndrome .steane1996CosetParityChecks
                    (physicalApplySevenQubitError
                      (physicalCssLogicalCosetWord
                        .steane1996CosetParityChecks logical index)
                      error) =
                  physicalCssErrorSyndrome
                    .steane1996CosetParityChecks error) ∧
                (∀ logical index error,
                  physicalCssSyndromeRecovery
                      .steane1996CosetParityChecks
                      (physicalApplySevenQubitError
                        (physicalCssLogicalCosetWord
                          .steane1996CosetParityChecks logical index)
                        error) =
                    physicalCssLogicalCosetWord
                      .steane1996CosetParityChecks logical index) := by
  exact ⟨physical_steane_dual_coset_code_is_nonvacuous,
    rfl, rfl, rfl, rfl,
    fun logical index error =>
      physical_css_syndrome_reveals_error_but_not_logical_coset
        .steane1996CosetParityChecks logical index error,
    fun logical index error =>
      physical_css_single_qubit_recovery_preserves_every_logical_coset
        .steane1996CosetParityChecks logical index error⟩

namespace Countermodels

structure ReducedParityInterferenceReadout where
  particleCount : Nat
  fullParityChecks : Nat
  properSubsetPhaseSignals : Nat
  constructedCodeLength : Nat
  constructedCodeDistance : Nat

def ReducedParityInterferenceReadout.HasGlobalParityInterference
    (readout : ReducedParityInterferenceReadout) : Prop :=
  1 < readout.particleCount ∧
    0 < readout.fullParityChecks ∧
      readout.properSubsetPhaseSignals = 0

def ReducedParityInterferenceReadout.HasErrorCorrectingCode
    (readout : ReducedParityInterferenceReadout) : Prop :=
  0 < readout.constructedCodeLength ∧
    2 < readout.constructedCodeDistance

def globalParityWithoutCodeConstruction : ReducedParityInterferenceReadout where
  particleCount := 3
  fullParityChecks := 1
  properSubsetPhaseSignals := 0
  constructedCodeLength := 0
  constructedCodeDistance := 0

theorem parity_interference_does_not_itself_construct_an_error_correcting_code :
    globalParityWithoutCodeConstruction.HasGlobalParityInterference ∧
      ¬globalParityWithoutCodeConstruction.HasErrorCorrectingCode := by
  simp [ReducedParityInterferenceReadout.HasGlobalParityInterference,
    ReducedParityInterferenceReadout.HasErrorCorrectingCode,
    globalParityWithoutCodeConstruction]

/--
The paper explicitly marks the simultaneous general dual-code construction as
a conjecture even though the equal-distance weakly self-dual case is proved.
The finite readout keeps the proved equal-distance family separate from
unproved distinct-distance pairs.
-/
structure ReducedCodeExistenceReadout where
  equalDistance : Nat
  provedEqualDistanceFamilies : Nat
  distinctDistancePairs : Nat
  provedDistinctDistancePairs : Nat

def ReducedCodeExistenceReadout.HasEqualDistanceExistence
    (readout : ReducedCodeExistenceReadout) : Prop :=
  2 < readout.equalDistance ∧
    0 < readout.provedEqualDistanceFamilies

def ReducedCodeExistenceReadout.HasGeneralRelatedCodeExistence
    (readout : ReducedCodeExistenceReadout) : Prop :=
  0 < readout.distinctDistancePairs ∧
    readout.distinctDistancePairs ≤ readout.provedDistinctDistancePairs

def equalDistanceWithoutGeneralPairs : ReducedCodeExistenceReadout where
  equalDistance := 3
  provedEqualDistanceFamilies := 1
  distinctDistancePairs := 1
  provedDistinctDistancePairs := 0

theorem equal_distance_existence_does_not_logically_discharge_general_conjecture :
    equalDistanceWithoutGeneralPairs.HasEqualDistanceExistence ∧
      ¬equalDistanceWithoutGeneralPairs.HasGeneralRelatedCodeExistence := by
  simp [ReducedCodeExistenceReadout.HasEqualDistanceExistence,
    ReducedCodeExistenceReadout.HasGeneralRelatedCodeExistence,
    equalDistanceWithoutGeneralPairs]

structure ReducedTwoBasisRecoveryReadout where
  defectingQubitCount : Nat
  correctableBasisOneErrors : Nat
  correctableBasisTwoErrors : Nat
  restoredLogicalStates : Nat
  residualEnvironmentEntanglement : Nat
  noisyCorrectionTrials : Nat

def ReducedTwoBasisRecoveryReadout.HasNoiselessExactRecovery
    (readout : ReducedTwoBasisRecoveryReadout) : Prop :=
  readout.defectingQubitCount ≤ readout.correctableBasisOneErrors ∧
    readout.defectingQubitCount ≤ readout.correctableBasisTwoErrors ∧
      0 < readout.restoredLogicalStates ∧
        readout.residualEnvironmentEntanglement = 0

def ReducedTwoBasisRecoveryReadout.HasAnalyzedNoisyCorrection
    (readout : ReducedTwoBasisRecoveryReadout) : Prop :=
  0 < readout.noisyCorrectionTrials

def exactTwoBasisRecoveryWithoutNoiseAnalysis :
    ReducedTwoBasisRecoveryReadout where
  defectingQubitCount := 1
  correctableBasisOneErrors := 1
  correctableBasisTwoErrors := 1
  restoredLogicalStates := 2
  residualEnvironmentEntanglement := 0
  noisyCorrectionTrials := 0

theorem exact_recovery_under_noiseless_correction_does_not_analyze_noisy_recovery :
    exactTwoBasisRecoveryWithoutNoiseAnalysis.HasNoiselessExactRecovery ∧
      ¬exactTwoBasisRecoveryWithoutNoiseAnalysis.HasAnalyzedNoisyCorrection := by
  simp [ReducedTwoBasisRecoveryReadout.HasNoiselessExactRecovery,
    ReducedTwoBasisRecoveryReadout.HasAnalyzedNoisyCorrection,
    exactTwoBasisRecoveryWithoutNoiseAnalysis]

structure ReducedCijReadout where
  defectingQubitCount : Nat
  cosetIndex : Nat
  syndromeZeroAmplitude : Int
  syndromeOneAmplitude : Int
  hammingWeightOfCosetAndSyndromeOne : Nat
  cosetAmplitude : Int

def ReducedCijReadout.HasComplementaryBasisReductionData
    (readout : ReducedCijReadout) : Prop :=
  readout.defectingQubitCount = 1 ∧
    readout.cosetIndex < 2 ^ readout.defectingQubitCount ∧
      readout.hammingWeightOfCosetAndSyndromeOne ≤
        readout.defectingQubitCount

def ReducedCijReadout.RetainsEquationCij
    (readout : ReducedCijReadout) : Prop :=
  readout.cosetAmplitude =
    readout.syndromeZeroAmplitude +
      (-1 : Int) ^ readout.hammingWeightOfCosetAndSyndromeOne *
        readout.syndromeOneAmplitude

def wrongSignedSyndromeSum : ReducedCijReadout where
  defectingQubitCount := 1
  cosetIndex := 1
  syndromeZeroAmplitude := 1
  syndromeOneAmplitude := 1
  hammingWeightOfCosetAndSyndromeOne := 1
  cosetAmplitude := 1

theorem named_complementary_basis_reduction_does_not_supply_equation_cij :
    wrongSignedSyndromeSum.HasComplementaryBasisReductionData ∧
      ¬wrongSignedSyndromeSum.RetainsEquationCij := by
  norm_num [ReducedCijReadout.HasComplementaryBasisReductionData,
    ReducedCijReadout.RetainsEquationCij, wrongSignedSyndromeSum]

end Countermodels

end QuantumComputerFramework

end PhysicsLogic.Papers.Steane1996
