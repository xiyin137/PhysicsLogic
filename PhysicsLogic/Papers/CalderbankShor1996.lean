import PhysicsLogic.Framework.ExactQuantumErrorRecovery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Calderbank-Shor 1996

This module parses A. R. Calderbank and Peter W. Shor,
*Good Quantum Error-Correcting Codes Exist*, Physical Review A 54 (1996),
1098-1105, from the original author TeX posted as arXiv:quant-ph/9512032v2.

The formalization keeps five claims distinct:

* nested binary linear codes define a quantum code subspace;
* correction in the computational and rotated bases removes amplitude and
  phase components without learning the encoded state;
* the paper's decoding calculation restores an arbitrary encoded state after
  arbitrary decoherence on at most the declared number of qubits;
* a nonconstructive weakly self-dual-code counting argument proves an
  asymptotic existence and rate result;
* an independent, memoryless channel model gives a high-fidelity consequence.

Classical coding lemmas, Hilbert-space identities, the arbitrary-decoherence
expansion, distance calculations, asymptotic counting, binomial estimates, and
channel-capacity bounds remain exact proposition-valued inputs. Lean checks
their logical composition and preserves the paper's scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CalderbankShor1996

open PhysicsLogic.Framework

universe
  u uReplicationDescription uReplicationSystem uReplicationState
  uReplicationDevice uReplicationMachineState uReplicationOutput
  uReplicationRegime

structure CalderbankShorTypes where
  Description : Type u
  LogicalState : Type u
  EncodedState : Type u
  ClassicalCode : Type u
  QuantumCode : Type u
  Basis : Type u
  ErrorFamily : Type u
  Error : Type u
  Support : Type u
  Syndrome : Type u
  Recovery : Type u
  Ancilla : Type u
  Environment : Type u
  CodeFamily : Type u
  Channel : Type u
  Distance : Type u
  Rate : Type u
  Regime : Type u
  EnvironmentVector : Type u
  [environmentNormed : NormedAddCommGroup EnvironmentVector]
  [environmentInner : InnerProductSpace Complex EnvironmentVector]

attribute [instance] CalderbankShorTypes.environmentNormed CalderbankShorTypes.environmentInner

inductive CalderbankShorTheory where
  | quantumErrorCorrectingCodes
deriving DecidableEq, Repr

inductive CalderbankShorWorld where
  | selectedEncodedQuantumSystem
deriving DecidableEq, Repr

/-- Calderbank-Shor's paper-local source of exact quantum recovery. -/
inductive CalderbankShorRecoveryDerivation where
  | nestedCodesFourierBasisDecodingAndAncillaFactorization
deriving DecidableEq, Repr

/-- The nested-code encoding and ancilla syndromes do not create a clone. -/
inductive CalderbankShorEncodingCompatibilityDerivation where
  | nestedDualCodeDistributedEncodingAndAncillaOnlySyndromes
deriving DecidableEq, Repr

/-- The binary entropy function printed in the original paper's abstract. -/
noncomputable def binaryEntropyValue (fraction : Real) : Real :=
  -fraction * (Real.log fraction / Real.log 2) -
    (1 - fraction) * (Real.log (1 - fraction) / Real.log 2)

/--
The original paper uses `k` both for the number of encoded qubits in its
abstract and for the dimension of a weakly self-dual classical code in its
counting section. These values are kept separate rather than identified.
-/
structure AsymptoticEntropyRateReadout where
  blockLengthValue : Nat
  logicalQubitCountValue : Nat
  weaklySelfDualDimensionValue : Nat
  minimumDistanceValue : Nat
  correctableQubitCountValue : Nat
  finiteCodeRateValue : Real
  asymptoticCodeRateValue : Real

namespace AsymptoticEntropyRateReadout

def FormulaDomainAt (readout : AsymptoticEntropyRateReadout) : Prop :=
  0 < readout.blockLengthValue ∧
    2 * readout.weaklySelfDualDimensionValue ≤ readout.blockLengthValue ∧
      0 < readout.minimumDistanceValue ∧
        readout.minimumDistanceValue ≤ readout.blockLengthValue ∧
          0 ≤ readout.finiteCodeRateValue ∧
            0 ≤ readout.asymptoticCodeRateValue

/-- The counting section identifies the quantum dimension as `n - 2k`. -/
def WeaklySelfDualDimensionIdentityAt
    (readout : AsymptoticEntropyRateReadout) : Prop :=
  readout.logicalQubitCountValue =
    readout.blockLengthValue - 2 * readout.weaklySelfDualDimensionValue

def FiniteQuantumCodeRateAt
    (readout : AsymptoticEntropyRateReadout) : Prop :=
  readout.finiteCodeRateValue =
    (readout.logicalQubitCountValue : Real) /
      (readout.blockLengthValue : Real)

/-- Minimum distance strictly exceeds twice the number of corrected errors. -/
def CorrectableErrorDistanceAt
    (readout : AsymptoticEntropyRateReadout) : Prop :=
  2 * readout.correctableQubitCountValue < readout.minimumDistanceValue

/-- The final displayed equation in the weakly self-dual counting section. -/
def GilbertVarshamovQuantumRateBoundAt
    (readout : AsymptoticEntropyRateReadout) : Prop :=
  1 - 2 * binaryEntropyValue
      ((readout.minimumDistanceValue : Real) /
        (readout.blockLengthValue : Real)) ≤
    readout.finiteCodeRateValue

/-- The abstract's separately stated achievable asymptotic error-rate formula. -/
def AbstractCorrectableErrorRateFormulaAt
    (readout : AsymptoticEntropyRateReadout) : Prop :=
  readout.asymptoticCodeRateValue =
    1 - 2 * binaryEntropyValue
      (2 * (readout.correctableQubitCountValue : Real) /
        (readout.blockLengthValue : Real))

def SourceFormulaAt (readout : AsymptoticEntropyRateReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.WeaklySelfDualDimensionIdentityAt ∧
      readout.FiniteQuantumCodeRateAt ∧
        readout.CorrectableErrorDistanceAt ∧
          readout.GilbertVarshamovQuantumRateBoundAt ∧
            readout.AbstractCorrectableErrorRateFormulaAt

namespace Countermodels

def namedRateWithoutPrintedFormula : AsymptoticEntropyRateReadout where
  blockLengthValue := 7
  logicalQubitCountValue := 1
  weaklySelfDualDimensionValue := 3
  minimumDistanceValue := 3
  correctableQubitCountValue := 1
  finiteCodeRateValue := 1
  asymptoticCodeRateValue := 1

def NamedNonnegativeCodeRateAt
    (readout : AsymptoticEntropyRateReadout) : Prop :=
  0 < readout.blockLengthValue ∧
    0 ≤ readout.finiteCodeRateValue ∧
      0 ≤ readout.asymptoticCodeRateValue

theorem named_quantum_code_rate_does_not_supply_printed_entropy_formula :
    NamedNonnegativeCodeRateAt namedRateWithoutPrintedFormula ∧
      ¬namedRateWithoutPrintedFormula.SourceFormulaAt := by
  constructor
  · norm_num [NamedNonnegativeCodeRateAt, namedRateWithoutPrintedFormula]
  · intro formula
    have rateIdentity := formula.2.2.1
    norm_num [FiniteQuantumCodeRateAt, namedRateWithoutPrintedFormula] at rateIdentity

def countingBoundWithoutAbstractErrorFormula :
    AsymptoticEntropyRateReadout where
  blockLengthValue := 1
  logicalQubitCountValue := 1
  weaklySelfDualDimensionValue := 0
  minimumDistanceValue := 1
  correctableQubitCountValue := 0
  finiteCodeRateValue := 1
  asymptoticCodeRateValue := 0

theorem counting_entropy_bound_does_not_supply_abstract_error_rate_formula :
    GilbertVarshamovQuantumRateBoundAt
        countingBoundWithoutAbstractErrorFormula ∧
      ¬AbstractCorrectableErrorRateFormulaAt
          countingBoundWithoutAbstractErrorFormula := by
  norm_num [GilbertVarshamovQuantumRateBoundAt,
    AbstractCorrectableErrorRateFormulaAt,
    countingBoundWithoutAbstractErrorFormula, binaryEntropyValue]

end Countermodels

end AsymptoticEntropyRateReadout

/--
Paper-local physical and coding data. Every unresolved calculation is a
proposition-valued relation; no field stores a proof of recovery, existence,
rate, fidelity, or a desired conclusion.
-/
structure QuantumCodeFramework (T : CalderbankShorTypes) where
  description : T.Description
  logicalState : T.LogicalState
  encodedState : T.EncodedState
  codeC1 : T.ClassicalCode
  codeC2 : T.ClassicalCode
  dualC2 : T.ClassicalCode
  quantumCode : T.QuantumCode
  computationalBasis : T.Basis
  rotatedBasis : T.Basis
  correctableErrorFamily : T.ErrorFamily
  selectedDecoherence : T.Error
  selectedSupport : T.Support
  bitSyndrome : T.Syndrome
  phaseSyndrome : T.Syndrome
  bitRecovery : T.Recovery
  phaseRecovery : T.Recovery
  bitAncilla : T.Ancilla
  phaseAncilla : T.Ancilla
  environment : T.Environment
  weaklySelfDualFamily : T.CodeFamily
  memorylessChannel : T.Channel
  minimumDistance : T.Distance
  asymptoticRate : T.Rate
  asymptoticEntropyRateReadout : AsymptoticEntropyRateReadout
  codeRegime : T.Regime
  decodingRegime : T.Regime
  asymptoticRegime : T.Regime
  channelRegime : T.Regime
  coherentIndices : CoherentQuantumRecovery.Indices
  coherentExperiment : CoherentQuantumRecovery.Experiment coherentIndices T.EnvironmentVector
  coherentExperimentRepresentsAt :
    CoherentQuantumRecovery.Experiment coherentIndices T.EnvironmentVector ->
      T.QuantumCode -> T.LogicalState -> T.EncodedState -> T.Error -> T.Support ->
      T.Recovery -> T.Recovery -> T.Ancilla -> T.Ancilla -> T.Environment -> T.Regime -> Prop

  descriptionValidAt : T.Description → T.Regime → Prop
  binaryLinearCodeAt : T.ClassicalCode → T.Regime → Prop
  codeContainedInAt :
    T.ClassicalCode → T.ClassicalCode → T.Regime → Prop
  dualCodeOfAt :
    T.ClassicalCode → T.ClassicalCode → T.Regime → Prop
  minimumDistanceAt :
    T.ClassicalCode → T.Distance → T.Regime → Prop
  distanceCorrectsSelectedSupportAt :
    T.Distance → T.Support → T.Regime → Prop
  quantumCodeConstructedFromAt :
    T.QuantumCode → T.ClassicalCode → T.ClassicalCode → T.Regime → Prop
  codewordsOrthogonalAt :
    T.QuantumCode → T.Regime → Prop
  codeSubspaceHasDeclaredDimensionAt :
    T.QuantumCode → T.Regime → Prop
  arbitraryLogicalStateAt :
    T.LogicalState → T.Regime → Prop
  unitaryEncodingAt :
    T.QuantumCode → T.LogicalState → T.EncodedState → T.Regime → Prop
  encodedStateInCodeSubspaceAt :
    T.EncodedState → T.QuantumCode → T.Regime → Prop

  errorBelongsToFamilyAt :
    T.Error → T.ErrorFamily → T.Regime → Prop
  decoherenceSupportedOnAt :
    T.Error → T.Support → T.Regime → Prop
  arbitraryUnitaryCouplingToEnvironmentAt :
    T.Error → T.EncodedState → T.Environment → T.Support → T.Regime → Prop
  environmentTracedAfterCouplingAt :
    T.Environment → T.Error → T.Regime → Prop

  codewordExpansionInComputationalBasisAt :
    T.QuantumCode → T.ClassicalCode → T.Basis → T.Regime → Prop
  codewordExpansionInRotatedBasisAt :
    T.QuantumCode → T.ClassicalCode → T.Basis → T.Regime → Prop
  phaseErrorsBecomeBitErrorsInRotatedBasisAt :
    T.Basis → T.Basis → T.Regime → Prop
  bitSyndromeIdentifiesSupportedErrorAt :
    T.Syndrome → T.Error → T.Support → T.ClassicalCode → T.Regime → Prop
  phaseSyndromeIdentifiesSupportedErrorAt :
    T.Syndrome → T.Error → T.Support → T.ClassicalCode → T.Regime → Prop
  syndromeRevealsEncodedLogicalStateAt :
    T.Syndrome → T.LogicalState → T.Regime → Prop
  recoveryRecordsSyndromeInAncillaAt :
    T.Recovery → T.Syndrome → T.Ancilla → T.Regime → Prop
  bitCorrectionPreservesPhaseCorrectionAt :
    T.Recovery → T.Recovery → T.EncodedState → T.Regime → Prop

  arbitraryDecoherenceExpansionCalculatedAt :
    T.Error → T.Support → T.Environment → T.Regime → Prop
  uniqueLogicalCodewordAfterCorrectionAt :
    T.QuantumCode → T.Error → T.Support → T.Regime → Prop

  weaklySelfDualCodeFamilyAt :
    T.CodeFamily → T.Regime → Prop
  uniformVectorIncidenceCountingAt :
    T.CodeFamily → T.Regime → Prop
  gilbertVarshamovExistenceCalculationAt :
    T.CodeFamily → T.Distance → T.Regime → Prop
  asymptoticRateFormulaCalculatedAt :
    T.Rate → T.Distance → T.Regime → Prop
  asymptoticEntropyRateReadoutRepresentsAt :
    AsymptoticEntropyRateReadout → T.Rate → T.Distance → T.Regime → Prop
  quantumCodesExistWithRateAt :
    T.CodeFamily → T.Rate → T.Distance → T.Regime → Prop
  existenceProofConstructiveAt :
    T.CodeFamily → T.Regime → Prop

  channelActsIndependentlyOnQubitsAt :
    T.Channel → T.Regime → Prop
  singleQubitWorstCaseFidelitySpecifiedAt :
    T.Channel → T.Regime → Prop
  correctableSubspaceProjectionCalculatedAt :
    T.Channel → T.Support → T.Regime → Prop
  encodedChannelHasHighFidelityAt :
    T.Channel → T.QuantumCode → T.Regime → Prop
  exactQuantumCapacityEstablishedAt :
    T.Channel → T.Regime → Prop
  recoveryOperationsNoiselessAt :
    T.Recovery → T.Recovery → T.Regime → Prop
  noisyRecoveryFaultToleranceEstablishedAt :
    T.QuantumCode → T.Regime → Prop

  theoryUsesSelectedRecoveryModelAt :
    CalderbankShorTheory →
      ExactQuantumErrorRecoveryModel
        T.Description T.QuantumCode T.LogicalState T.EncodedState
          T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime →
      Prop
  selectedRecoveryModelRepresentsWorldAt :
    ExactQuantumErrorRecoveryModel
        T.Description T.QuantumCode T.LogicalState T.EncodedState
          T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime →
      CalderbankShorWorld → Prop
  theoryAcceptsSharedClaimAt :
    CalderbankShorTheory →
      ExactQuantumErrorRecoveryModel
        T.Description T.QuantumCode T.LogicalState T.EncodedState
          T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime →
      ExactQuantumErrorRecoveryClaim → Prop
  worldRealizesSharedClaimAt :
    CalderbankShorWorld →
      ExactQuantumErrorRecoveryModel
        T.Description T.QuantumCode T.LogicalState T.EncodedState
          T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime →
      ExactQuantumErrorRecoveryClaim → Prop

namespace QuantumCodeFramework

variable {T : CalderbankShorTypes}

def SelectedCoherentExperimentAt (framework : QuantumCodeFramework T) : Prop :=
  framework.coherentExperimentRepresentsAt framework.coherentExperiment
    framework.quantumCode framework.logicalState framework.encodedState framework.selectedDecoherence
    framework.selectedSupport framework.bitRecovery framework.phaseRecovery
    framework.bitAncilla framework.phaseAncilla framework.environment framework.decodingRegime

/-- Section IV's component equations, with actual supported X/Z amplitudes,
local isometries, and an arbitrary (possibly nonorthogonal) environment response. -/
def CoherentSourceComponentInputAt (framework : QuantumCodeFramework T) : Prop :=
  framework.SelectedCoherentExperimentAt ∧
    framework.coherentExperiment.model.BinaryComponentsAt framework.coherentExperiment.coordinates ∧
    framework.coherentExperiment.model.PhysicalOperationsAt ∧
    CoherentQuantumRecovery.Model.NoisePreservesNormAt framework.coherentExperiment.noise ∧
    CoherentQuantumRecovery.squaredNorm framework.coherentExperiment.amplitude = 1 ∧
    framework.coherentExperiment.model.ComplementaryBasisExpansionAt

def CoherentSourceRecoveryAt (framework : QuantumCodeFramework T) : Prop :=
  framework.SelectedCoherentExperimentAt ∧ framework.coherentExperiment.EstablishedCoherentRecoveryAt

theorem source_component_inputs_derive_coherent_recovery
    (framework : QuantumCodeFramework T) (inputs : framework.CoherentSourceComponentInputAt)
    (first : framework.coherentExperiment.model.FirstBasisCorrectionAt)
    (second : framework.coherentExperiment.model.SecondBasisCorrectionAt) :
    framework.CoherentSourceRecoveryAt := by
  rcases inputs with ⟨selected, binary, physical, noiseIsometric, normalized, complementary⟩
  exact ⟨selected, framework.coherentExperiment.component_inputs_establish_coherent_recovery
    ⟨binary, physical, noiseIsometric, normalized, first, complementary, second⟩⟩

/-- Section IV's common environment factor also preserves a separately supplied
reference. This is a derived corollary, not an approximate channel-capacity claim. -/
theorem source_component_calculation_restores_every_reference_input
    (framework : QuantumCodeFramework T)
    (inputs : framework.CoherentSourceComponentInputAt)
    (first : framework.coherentExperiment.model.FirstBasisCorrectionAt)
    (second : framework.coherentExperiment.model.SecondBasisCorrectionAt)
    {Reference : Type*} [Fintype Reference]
    (amplitude : Reference × framework.coherentIndices.LogicalBasis -> Complex)
    (normalized : CoherentQuantumRecovery.squaredNorm amplitude = 1) :
    framework.SelectedCoherentExperimentAt ∧
      framework.coherentExperiment.model.NonvacuousReferenceRecoveryAt
        framework.coherentExperiment.noise framework.coherentExperiment.environment amplitude := by
  have coherent := framework.source_component_inputs_derive_coherent_recovery inputs first second
  exact ⟨coherent.1,
    framework.coherentExperiment.coherent_recovery_restores_every_reference_input
      coherent.2 amplitude normalized⟩

theorem source_component_calculation_preserves_reference_entanglement
    (framework : QuantumCodeFramework T)
    (inputs : framework.CoherentSourceComponentInputAt)
    (first : framework.coherentExperiment.model.FirstBasisCorrectionAt)
    (second : framework.coherentExperiment.model.SecondBasisCorrectionAt)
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
    inputs first second amplitude normalized
  exact ⟨reference.1,
    framework.coherentExperiment.model.reference_recovery_preserves_calibrated_entanglement
      framework.coherentExperiment.noise framework.coherentExperiment.environment
      amplitude testVector reference.2 positive⟩

theorem source_component_calculation_retains_nonseparable_reference_state
    (framework : QuantumCodeFramework T)
    (inputs : framework.CoherentSourceComponentInputAt)
    (first : framework.coherentExperiment.model.FirstBasisCorrectionAt)
    (second : framework.coherentExperiment.model.SecondBasisCorrectionAt)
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
    inputs first second amplitude normalized testVector positive
  exact framework.coherentExperiment.model.entanglement_preserving_recovery_retains_nonseparable_joint_density
    framework.coherentExperiment.noise framework.coherentExperiment.environment
    amplitude testVector composed.2

def SelectedRecoveryParametersAt (framework : QuantumCodeFramework T)
    (first second : T.Recovery) (error : T.Error) (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  first = framework.bitRecovery ∧ second = framework.phaseRecovery ∧
    error = framework.selectedDecoherence ∧ encoded = framework.encodedState ∧
    regime = framework.decodingRegime

def bitRecoveryCorrectsSupportedErrorAt (framework : QuantumCodeFramework T)
    (recovery : T.Recovery) (syndrome : T.Syndrome) (error : T.Error)
    (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  recovery = framework.bitRecovery ∧ syndrome = framework.bitSyndrome ∧
    error = framework.selectedDecoherence ∧ encoded = framework.encodedState ∧
    regime = framework.decodingRegime ∧ framework.coherentExperiment.model.FirstBasisCorrectionAt

def phaseRecoveryCorrectsSupportedErrorAt (framework : QuantumCodeFramework T)
    (recovery : T.Recovery) (syndrome : T.Syndrome) (error : T.Error)
    (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  recovery = framework.phaseRecovery ∧ syndrome = framework.phaseSyndrome ∧
    error = framework.selectedDecoherence ∧ encoded = framework.encodedState ∧
    regime = framework.decodingRegime ∧ framework.coherentExperiment.model.SecondBasisCorrectionAt

def twoStageRecoveryReducesArbitraryDecoherenceAt (framework : QuantumCodeFramework T)
    (first second : T.Recovery) (error : T.Error) (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  framework.SelectedRecoveryParametersAt first second error encoded regime ∧
    framework.CoherentSourceRecoveryAt

def recoveredEncodedStateEqualsOriginalAt (framework : QuantumCodeFramework T)
    (first second : T.Recovery) (error : T.Error) (encoded : T.EncodedState) (regime : T.Regime) : Prop :=
  framework.SelectedRecoveryParametersAt first second error encoded regime ∧
    CoherentQuantumRecovery.reducedDensity
        (framework.coherentExperiment.model.recovered framework.coherentExperiment.noise
          framework.coherentExperiment.amplitude) =
      CoherentQuantumRecovery.pureDensity
        (framework.coherentExperiment.model.encode framework.coherentExperiment.amplitude)

def residualAncillaEnvironmentStateIndependentOfLogicalStateAt (framework : QuantumCodeFramework T)
    (first second : T.Recovery) (error : T.Error) (logical : T.LogicalState)
    (environment : T.Environment) (firstAncilla secondAncilla : T.Ancilla) (regime : T.Regime) : Prop :=
  framework.SelectedRecoveryParametersAt first second error framework.encodedState regime ∧
    logical = framework.logicalState ∧ environment = framework.environment ∧
    firstAncilla = framework.bitAncilla ∧ secondAncilla = framework.phaseAncilla ∧
    CoherentQuantumRecovery.squaredNorm
      (framework.coherentExperiment.model.residualEnvironment framework.coherentExperiment.environment) = 1 ∧
    framework.coherentExperiment.model.FactorizedRecoveryAt
      framework.coherentExperiment.noise framework.coherentExperiment.environment

def originalLogicalStateFaithfullyReconstructedAt (framework : QuantumCodeFramework T)
    (logical : T.LogicalState) (encoded : T.EncodedState) (first second : T.Recovery)
    (regime : T.Regime) : Prop :=
  logical = framework.logicalState ∧
    framework.SelectedRecoveryParametersAt first second framework.selectedDecoherence encoded regime ∧
    CoherentQuantumRecovery.IsometricMatrixAt framework.coherentExperiment.model.encodingMatrix ∧
    CoherentQuantumRecovery.reducedDensity
        (framework.coherentExperiment.model.recovered framework.coherentExperiment.noise
          framework.coherentExperiment.amplitude) =
      CoherentQuantumRecovery.pureDensity
        (framework.coherentExperiment.model.encode framework.coherentExperiment.amplitude)

theorem coherent_recovery_derives_source_restoration_outputs
    (framework : QuantumCodeFramework T) (coherent : framework.CoherentSourceRecoveryAt) :
    framework.twoStageRecoveryReducesArbitraryDecoherenceAt
        framework.bitRecovery framework.phaseRecovery framework.selectedDecoherence
          framework.encodedState framework.decodingRegime ∧
      framework.recoveredEncodedStateEqualsOriginalAt
        framework.bitRecovery framework.phaseRecovery framework.selectedDecoherence
          framework.encodedState framework.decodingRegime ∧
      framework.residualAncillaEnvironmentStateIndependentOfLogicalStateAt
        framework.bitRecovery framework.phaseRecovery framework.selectedDecoherence
          framework.logicalState framework.environment framework.bitAncilla framework.phaseAncilla
            framework.decodingRegime ∧
      framework.originalLogicalStateFaithfullyReconstructedAt
        framework.logicalState framework.encodedState framework.bitRecovery framework.phaseRecovery
          framework.decodingRegime := by
  have density := framework.coherentExperiment.coherent_recovery_restores_density coherent.2
  have environment :=
    framework.coherentExperiment.coherent_recovery_has_normalized_state_independent_environment coherent.2
  have selected : framework.SelectedRecoveryParametersAt framework.bitRecovery framework.phaseRecovery
      framework.selectedDecoherence framework.encodedState framework.decodingRegime :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨selected, coherent⟩, ⟨selected, density⟩,
    ⟨selected, rfl, rfl, rfl, rfl, environment⟩,
    ⟨rfl, selected, coherent.2.2.1.1, density⟩⟩

def QuantumCodeSetup (framework : QuantumCodeFramework T) : Prop :=
  framework.descriptionValidAt framework.description framework.codeRegime ∧
    framework.binaryLinearCodeAt framework.codeC1 framework.codeRegime ∧
      framework.binaryLinearCodeAt framework.codeC2 framework.codeRegime ∧
        framework.binaryLinearCodeAt framework.dualC2 framework.codeRegime ∧
          framework.codeContainedInAt
              framework.codeC2 framework.codeC1 framework.codeRegime ∧
            framework.dualCodeOfAt
                framework.codeC2 framework.dualC2 framework.codeRegime ∧
              framework.minimumDistanceAt
                  framework.codeC1 framework.minimumDistance
                    framework.codeRegime ∧
                framework.minimumDistanceAt
                    framework.dualC2 framework.minimumDistance
                      framework.codeRegime ∧
                  framework.quantumCodeConstructedFromAt
                      framework.quantumCode framework.codeC1 framework.codeC2
                        framework.codeRegime ∧
                    framework.codewordsOrthogonalAt
                        framework.quantumCode framework.codeRegime ∧
                      framework.codeSubspaceHasDeclaredDimensionAt
                          framework.quantumCode framework.codeRegime ∧
                        framework.arbitraryLogicalStateAt
                            framework.logicalState framework.codeRegime ∧
                          framework.unitaryEncodingAt
                              framework.quantumCode framework.logicalState
                                framework.encodedState framework.codeRegime ∧
                            framework.encodedStateInCodeSubspaceAt
                              framework.encodedState framework.quantumCode
                                framework.codeRegime

def DeclaredSupportedDecoherence
    (framework : QuantumCodeFramework T) : Prop :=
  framework.errorBelongsToFamilyAt
      framework.selectedDecoherence framework.correctableErrorFamily
        framework.decodingRegime ∧
    framework.decoherenceSupportedOnAt
        framework.selectedDecoherence framework.selectedSupport
          framework.decodingRegime ∧
      framework.distanceCorrectsSelectedSupportAt
          framework.minimumDistance framework.selectedSupport
            framework.decodingRegime ∧
        framework.arbitraryUnitaryCouplingToEnvironmentAt
            framework.selectedDecoherence framework.encodedState
              framework.environment framework.selectedSupport
                framework.decodingRegime ∧
          framework.environmentTracedAfterCouplingAt
            framework.environment framework.selectedDecoherence
              framework.decodingRegime

def TwoBasisCodeCalculation
    (framework : QuantumCodeFramework T) : Prop :=
  framework.QuantumCodeSetup →
    framework.codewordExpansionInComputationalBasisAt
        framework.quantumCode framework.codeC1
          framework.computationalBasis framework.decodingRegime ∧
      framework.codewordExpansionInRotatedBasisAt
          framework.quantumCode framework.dualC2
            framework.rotatedBasis framework.decodingRegime ∧
        framework.phaseErrorsBecomeBitErrorsInRotatedBasisAt
          framework.computationalBasis framework.rotatedBasis
            framework.decodingRegime

def EstablishedTwoBasisCodeStructure
    (framework : QuantumCodeFramework T) : Prop :=
  framework.QuantumCodeSetup ∧
    framework.codewordExpansionInComputationalBasisAt
        framework.quantumCode framework.codeC1
          framework.computationalBasis framework.decodingRegime ∧
      framework.codewordExpansionInRotatedBasisAt
          framework.quantumCode framework.dualC2
            framework.rotatedBasis framework.decodingRegime ∧
        framework.phaseErrorsBecomeBitErrorsInRotatedBasisAt
          framework.computationalBasis framework.rotatedBasis
            framework.decodingRegime

theorem nested_codes_and_basis_change_establish_two_basis_code_structure
    (framework : QuantumCodeFramework T)
    (setup : framework.QuantumCodeSetup)
    (calculation : framework.TwoBasisCodeCalculation) :
    framework.EstablishedTwoBasisCodeStructure :=
  ⟨setup, calculation setup⟩

def BitSyndromeCalculation
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedTwoBasisCodeStructure →
    framework.DeclaredSupportedDecoherence →
      framework.bitSyndromeIdentifiesSupportedErrorAt
          framework.bitSyndrome framework.selectedDecoherence
            framework.selectedSupport framework.codeC1
              framework.decodingRegime ∧
        ¬framework.syndromeRevealsEncodedLogicalStateAt
            framework.bitSyndrome framework.logicalState
              framework.decodingRegime ∧
          framework.recoveryRecordsSyndromeInAncillaAt
              framework.bitRecovery framework.bitSyndrome
                framework.bitAncilla framework.decodingRegime ∧
            framework.bitRecoveryCorrectsSupportedErrorAt
              framework.bitRecovery framework.bitSyndrome
                framework.selectedDecoherence framework.encodedState
                  framework.decodingRegime

def EstablishedBitRecovery
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedTwoBasisCodeStructure ∧
    framework.DeclaredSupportedDecoherence ∧
      framework.bitSyndromeIdentifiesSupportedErrorAt
          framework.bitSyndrome framework.selectedDecoherence
            framework.selectedSupport framework.codeC1
              framework.decodingRegime ∧
        ¬framework.syndromeRevealsEncodedLogicalStateAt
            framework.bitSyndrome framework.logicalState
              framework.decodingRegime ∧
          framework.recoveryRecordsSyndromeInAncillaAt
              framework.bitRecovery framework.bitSyndrome
                framework.bitAncilla framework.decodingRegime ∧
            framework.bitRecoveryCorrectsSupportedErrorAt
              framework.bitRecovery framework.bitSyndrome
                framework.selectedDecoherence framework.encodedState
                  framework.decodingRegime

theorem computational_basis_syndrome_corrects_bit_errors_without_reading_codeword
    (framework : QuantumCodeFramework T)
    (codeStructure : framework.EstablishedTwoBasisCodeStructure)
    (decoherence : framework.DeclaredSupportedDecoherence)
    (calculation : framework.BitSyndromeCalculation) :
    framework.EstablishedBitRecovery :=
  ⟨codeStructure, decoherence, calculation codeStructure decoherence⟩

def PhaseSyndromeCalculation
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedBitRecovery →
    framework.phaseSyndromeIdentifiesSupportedErrorAt
        framework.phaseSyndrome framework.selectedDecoherence
          framework.selectedSupport framework.dualC2
            framework.decodingRegime ∧
      ¬framework.syndromeRevealsEncodedLogicalStateAt
          framework.phaseSyndrome framework.logicalState
            framework.decodingRegime ∧
        framework.recoveryRecordsSyndromeInAncillaAt
            framework.phaseRecovery framework.phaseSyndrome
              framework.phaseAncilla framework.decodingRegime ∧
          framework.phaseRecoveryCorrectsSupportedErrorAt
              framework.phaseRecovery framework.phaseSyndrome
                framework.selectedDecoherence framework.encodedState
                  framework.decodingRegime ∧
            framework.bitCorrectionPreservesPhaseCorrectionAt
              framework.bitRecovery framework.phaseRecovery
                framework.encodedState framework.decodingRegime

def EstablishedTwoBasisCorrection
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedBitRecovery ∧
    framework.phaseSyndromeIdentifiesSupportedErrorAt
        framework.phaseSyndrome framework.selectedDecoherence
          framework.selectedSupport framework.dualC2
            framework.decodingRegime ∧
      ¬framework.syndromeRevealsEncodedLogicalStateAt
          framework.phaseSyndrome framework.logicalState
            framework.decodingRegime ∧
        framework.recoveryRecordsSyndromeInAncillaAt
            framework.phaseRecovery framework.phaseSyndrome
              framework.phaseAncilla framework.decodingRegime ∧
          framework.phaseRecoveryCorrectsSupportedErrorAt
              framework.phaseRecovery framework.phaseSyndrome
                framework.selectedDecoherence framework.encodedState
                  framework.decodingRegime ∧
            framework.bitCorrectionPreservesPhaseCorrectionAt
              framework.bitRecovery framework.phaseRecovery
                framework.encodedState framework.decodingRegime

theorem rotated_basis_syndrome_adds_phase_recovery_without_spoiling_bit_recovery
    (framework : QuantumCodeFramework T)
    (bitRecovery : framework.EstablishedBitRecovery)
    (calculation : framework.PhaseSyndromeCalculation) :
    framework.EstablishedTwoBasisCorrection :=
  ⟨bitRecovery, calculation bitRecovery⟩

theorem two_basis_result_retains_coherent_corrections
    (framework : QuantumCodeFramework T) (twoBasis : framework.EstablishedTwoBasisCorrection) :
    framework.coherentExperiment.model.FirstBasisCorrectionAt ∧
      framework.coherentExperiment.model.SecondBasisCorrectionAt := by
  rcases twoBasis.1 with ⟨_, _, _, _, _, firstCorrection⟩
  rcases firstCorrection with ⟨_, _, _, _, _, first⟩
  rcases twoBasis.2.2.2.2.1 with ⟨_, _, _, _, _, second⟩
  exact ⟨first, second⟩

def ArbitraryDecoherenceRecoveryCalculation
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedTwoBasisCorrection →
    framework.arbitraryDecoherenceExpansionCalculatedAt
        framework.selectedDecoherence framework.selectedSupport
          framework.environment framework.decodingRegime ∧
      framework.uniqueLogicalCodewordAfterCorrectionAt
          framework.quantumCode framework.selectedDecoherence
            framework.selectedSupport framework.decodingRegime ∧
        framework.CoherentSourceComponentInputAt

def EstablishedExactSupportedDecoherenceRecovery
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedTwoBasisCorrection ∧
    framework.arbitraryDecoherenceExpansionCalculatedAt
        framework.selectedDecoherence framework.selectedSupport
          framework.environment framework.decodingRegime ∧
      framework.uniqueLogicalCodewordAfterCorrectionAt
          framework.quantumCode framework.selectedDecoherence
            framework.selectedSupport framework.decodingRegime ∧
        framework.twoStageRecoveryReducesArbitraryDecoherenceAt
            framework.bitRecovery framework.phaseRecovery
              framework.selectedDecoherence framework.encodedState
                framework.decodingRegime ∧
          framework.recoveredEncodedStateEqualsOriginalAt
              framework.bitRecovery framework.phaseRecovery
                framework.selectedDecoherence framework.encodedState
                  framework.decodingRegime ∧
            framework.residualAncillaEnvironmentStateIndependentOfLogicalStateAt
                framework.bitRecovery framework.phaseRecovery
                  framework.selectedDecoherence framework.logicalState
                    framework.environment framework.bitAncilla
                      framework.phaseAncilla framework.decodingRegime ∧
              framework.originalLogicalStateFaithfullyReconstructedAt
                framework.logicalState framework.encodedState
                  framework.bitRecovery framework.phaseRecovery
                    framework.decodingRegime

/--
The direct paper-local setup needed to ground the selected exact-recovery
model: an actual encoded arbitrary logical state and a declared supported
system-environment coupling. Syndrome privacy, correction, restoration, and
decoupling are not part of this setup.
-/
def SelectedExactRecoverySetup
    (framework : QuantumCodeFramework T) : Prop :=
  framework.descriptionValidAt framework.description framework.codeRegime ∧
    framework.quantumCodeConstructedFromAt
        framework.quantumCode framework.codeC1 framework.codeC2
          framework.codeRegime ∧
      framework.arbitraryLogicalStateAt
          framework.logicalState framework.codeRegime ∧
        framework.unitaryEncodingAt
            framework.quantumCode framework.logicalState framework.encodedState
              framework.codeRegime ∧
          framework.errorBelongsToFamilyAt
              framework.selectedDecoherence framework.correctableErrorFamily
                framework.decodingRegime ∧
            framework.arbitraryUnitaryCouplingToEnvironmentAt
              framework.selectedDecoherence framework.encodedState
                framework.environment framework.selectedSupport
                  framework.decodingRegime

theorem established_exact_recovery_exposes_selected_setup
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery) :
    framework.SelectedExactRecoverySetup := by
  rcases recovery with ⟨twoBasis, _outputs⟩
  rcases twoBasis with ⟨bitResult, _phaseOutputs⟩
  rcases bitResult with ⟨codeStructure, declaredError, _bitOutputs⟩
  rcases codeStructure with ⟨setup, _codeOutputs⟩
  rcases setup with
    ⟨valid, _c1Linear, _c2Linear, _dualLinear, _contained, _dual,
      _c1Distance, _dualDistance, constructed, _orthogonal, _dimension,
      arbitraryLogical, encodingFact, _inSubspace⟩
  rcases declaredError with
    ⟨errorInFamily, _supported, _correctableDistance, coupling, _traced⟩
  exact
    ⟨valid, constructed, arbitraryLogical, encodingFact, errorInFamily,
      coupling⟩

theorem two_basis_decoding_restores_arbitrary_supported_decoherence
    (framework : QuantumCodeFramework T)
    (twoBasis : framework.EstablishedTwoBasisCorrection)
    (calculation : framework.ArbitraryDecoherenceRecoveryCalculation) :
    framework.EstablishedExactSupportedDecoherenceRecovery := by
  rcases calculation twoBasis with ⟨expansion, uniqueCodeword, components⟩
  have corrections := framework.two_basis_result_retains_coherent_corrections twoBasis
  have coherent := framework.source_component_inputs_derive_coherent_recovery
    components corrections.1 corrections.2
  exact ⟨twoBasis, expansion, uniqueCodeword,
    framework.coherent_recovery_derives_source_restoration_outputs coherent⟩

theorem exact_recovery_retains_operator_level_coherent_recovery
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery) :
    framework.CoherentSourceRecoveryAt :=
  recovery.2.2.2.1.2

def WeaklySelfDualExistenceCalculation
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedExactSupportedDecoherenceRecovery →
    framework.weaklySelfDualCodeFamilyAt
        framework.weaklySelfDualFamily framework.asymptoticRegime ∧
      framework.uniformVectorIncidenceCountingAt
          framework.weaklySelfDualFamily framework.asymptoticRegime ∧
        framework.gilbertVarshamovExistenceCalculationAt
            framework.weaklySelfDualFamily framework.minimumDistance
              framework.asymptoticRegime ∧
          framework.asymptoticRateFormulaCalculatedAt
              framework.asymptoticRate framework.minimumDistance
                framework.asymptoticRegime ∧
            framework.quantumCodesExistWithRateAt
                framework.weaklySelfDualFamily framework.asymptoticRate
                  framework.minimumDistance framework.asymptoticRegime ∧
              ¬framework.existenceProofConstructiveAt
                framework.weaklySelfDualFamily framework.asymptoticRegime

def AsymptoticEntropySourceFormulaAt
    (framework : QuantumCodeFramework T) : Prop :=
  framework.asymptoticEntropyRateReadoutRepresentsAt
      framework.asymptoticEntropyRateReadout framework.asymptoticRate
        framework.minimumDistance framework.asymptoticRegime ∧
    framework.asymptoticEntropyRateReadout.SourceFormulaAt

def EstablishedAsymptoticCodeExistence
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedExactSupportedDecoherenceRecovery ∧
    framework.weaklySelfDualCodeFamilyAt
        framework.weaklySelfDualFamily framework.asymptoticRegime ∧
      framework.uniformVectorIncidenceCountingAt
          framework.weaklySelfDualFamily framework.asymptoticRegime ∧
        framework.gilbertVarshamovExistenceCalculationAt
            framework.weaklySelfDualFamily framework.minimumDistance
              framework.asymptoticRegime ∧
          framework.AsymptoticEntropySourceFormulaAt ∧
            framework.asymptoticRateFormulaCalculatedAt
                framework.asymptoticRate framework.minimumDistance
                  framework.asymptoticRegime ∧
              framework.quantumCodesExistWithRateAt
                  framework.weaklySelfDualFamily framework.asymptoticRate
                    framework.minimumDistance framework.asymptoticRegime ∧
                ¬framework.existenceProofConstructiveAt
                  framework.weaklySelfDualFamily framework.asymptoticRegime

theorem weakly_self_dual_counting_proves_nonconstructive_asymptotic_codes
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery)
    (calculation : framework.WeaklySelfDualExistenceCalculation)
    (formula : framework.AsymptoticEntropySourceFormulaAt) :
    framework.EstablishedAsymptoticCodeExistence := by
  obtain ⟨family, incidence, gilbertVarshamov, namedRate, existence,
    nonconstructive⟩ := calculation recovery
  exact ⟨recovery, family, incidence, gilbertVarshamov, formula,
    namedRate, existence, nonconstructive⟩

def MemorylessChannelCalculation
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedExactSupportedDecoherenceRecovery →
    framework.channelActsIndependentlyOnQubitsAt
        framework.memorylessChannel framework.channelRegime →
      framework.singleQubitWorstCaseFidelitySpecifiedAt
          framework.memorylessChannel framework.channelRegime →
        framework.correctableSubspaceProjectionCalculatedAt
            framework.memorylessChannel framework.selectedSupport
              framework.channelRegime ∧
          framework.encodedChannelHasHighFidelityAt
            framework.memorylessChannel framework.quantumCode
              framework.channelRegime

def EstablishedMemorylessChannelFidelity
    (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedExactSupportedDecoherenceRecovery ∧
    framework.channelActsIndependentlyOnQubitsAt
        framework.memorylessChannel framework.channelRegime ∧
      framework.singleQubitWorstCaseFidelitySpecifiedAt
          framework.memorylessChannel framework.channelRegime ∧
        framework.correctableSubspaceProjectionCalculatedAt
            framework.memorylessChannel framework.selectedSupport
              framework.channelRegime ∧
          framework.encodedChannelHasHighFidelityAt
            framework.memorylessChannel framework.quantumCode
              framework.channelRegime

theorem independent_channel_errors_give_high_fidelity_encoded_transmission
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery)
    (independent :
      framework.channelActsIndependentlyOnQubitsAt
        framework.memorylessChannel framework.channelRegime)
    (singleFidelity :
      framework.singleQubitWorstCaseFidelitySpecifiedAt
        framework.memorylessChannel framework.channelRegime)
    (calculation : framework.MemorylessChannelCalculation) :
    framework.EstablishedMemorylessChannelFidelity :=
  ⟨recovery, independent, singleFidelity,
    calculation recovery independent singleFidelity⟩

def QualifiedScope (framework : QuantumCodeFramework T) : Prop :=
  ¬framework.existenceProofConstructiveAt
      framework.weaklySelfDualFamily framework.asymptoticRegime ∧
    ¬framework.exactQuantumCapacityEstablishedAt
        framework.memorylessChannel framework.channelRegime ∧
      framework.recoveryOperationsNoiselessAt
          framework.bitRecovery framework.phaseRecovery
            framework.channelRegime ∧
        ¬framework.noisyRecoveryFaultToleranceEstablishedAt
          framework.quantumCode framework.channelRegime

def CompleteScopedResult (framework : QuantumCodeFramework T) : Prop :=
  framework.EstablishedExactSupportedDecoherenceRecovery ∧
    framework.EstablishedAsymptoticCodeExistence ∧
      framework.EstablishedMemorylessChannelFidelity ∧
        framework.QualifiedScope

theorem recovery_existence_channel_and_scope_assemble_complete_result
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery)
    (existence : framework.EstablishedAsymptoticCodeExistence)
    (channel : framework.EstablishedMemorylessChannelFidelity)
    (scope : framework.QualifiedScope) :
    framework.CompleteScopedResult :=
  ⟨recovery, existence, channel, scope⟩

def toExactQuantumErrorRecoveryContext
    (framework : QuantumCodeFramework T) :
    ExactQuantumErrorRecoveryContext
      T.Description T.QuantumCode T.LogicalState T.EncodedState
        T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime where
  selectedDescription := framework.description
  selectedCode := framework.quantumCode
  selectedLogicalState := framework.logicalState
  selectedEncodedState := framework.encodedState
  selectedErrorFamily := framework.correctableErrorFamily
  selectedError := framework.selectedDecoherence
  selectedAmplitudeSyndrome := framework.bitSyndrome
  selectedPhaseSyndrome := framework.phaseSyndrome
  selectedAmplitudeRecovery := framework.bitRecovery
  selectedPhaseRecovery := framework.phaseRecovery
  selectedEnvironment := framework.environment
  selectedRegime := framework.decodingRegime
  descriptionValidAt := fun description _ =>
    framework.descriptionValidAt description framework.codeRegime
  codeSelectedAt := fun code _ =>
    framework.quantumCodeConstructedFromAt
      code framework.codeC1 framework.codeC2 framework.codeRegime
  arbitraryLogicalStateAt := fun logicalState _ =>
    framework.arbitraryLogicalStateAt logicalState framework.codeRegime
  encodesAt := fun code logicalState encodedState _ =>
    framework.unitaryEncodingAt
      code logicalState encodedState framework.codeRegime
  errorBelongsToFamilyAt := framework.errorBelongsToFamilyAt
  errorActsWithEnvironmentAt := fun error encoded environment regime =>
    framework.arbitraryUnitaryCouplingToEnvironmentAt
      error encoded environment framework.selectedSupport regime
  amplitudeSyndromeIdentifiesCorrectablePartAt :=
    fun syndrome error _ regime =>
      framework.bitSyndromeIdentifiesSupportedErrorAt
        syndrome error framework.selectedSupport framework.codeC1 regime
  amplitudeSyndromeRevealsLogicalStateAt :=
    framework.syndromeRevealsEncodedLogicalStateAt
  amplitudeRecoveryRemovesIdentifiedPartAt :=
    framework.bitRecoveryCorrectsSupportedErrorAt
  phaseSyndromeIdentifiesCorrectablePartAt :=
    fun syndrome error _ regime =>
      framework.phaseSyndromeIdentifiesSupportedErrorAt
        syndrome error framework.selectedSupport framework.dualC2 regime
  phaseSyndromeRevealsLogicalStateAt :=
    framework.syndromeRevealsEncodedLogicalStateAt
  phaseRecoveryRemovesIdentifiedPartAt :=
    framework.phaseRecoveryCorrectsSupportedErrorAt
  twoBasisRecoveryReducesArbitraryErrorAt :=
    framework.twoStageRecoveryReducesArbitraryDecoherenceAt
  encodedStateRestoredAt := framework.recoveredEncodedStateEqualsOriginalAt
  recoveredSystemIndependentOfEnvironmentAt :=
    fun bitRecovery phaseRecovery error _ environment regime =>
      framework.residualAncillaEnvironmentStateIndependentOfLogicalStateAt
        bitRecovery phaseRecovery error framework.logicalState environment
          framework.bitAncilla framework.phaseAncilla regime

def toExactQuantumErrorRecoveryModel
    (framework : QuantumCodeFramework T) :
    ExactQuantumErrorRecoveryModel
      T.Description T.QuantumCode T.LogicalState T.EncodedState
        T.ErrorFamily T.Error T.Syndrome T.Recovery T.Environment T.Regime :=
  framework.toExactQuantumErrorRecoveryContext.selectedModel

theorem exact_recovery_model_retains_paper_semantics
    (framework : QuantumCodeFramework T) :
    framework.toExactQuantumErrorRecoveryContext
      |>.SelectedExactRecoverySemanticsAt
        framework.toExactQuantumErrorRecoveryModel :=
  rfl

/-- Map Calderbank-Shor's encoded-state and declared-error setup to the shared setup. -/
theorem paper_inputs_make_shared_selected_recovery_setup
    (framework : QuantumCodeFramework T)
    (setup : framework.SelectedExactRecoverySetup) :
    framework.toExactQuantumErrorRecoveryContext
      |>.SelectedRecoverySetupAt
        framework.toExactQuantumErrorRecoveryModel := by
  rcases setup with
    ⟨valid, constructed, arbitraryLogical, encodingFact, errorInFamily,
      coupling⟩
  exact
    ⟨framework.exact_recovery_model_retains_paper_semantics,
      ⟨valid, constructed, arbitraryLogical, encodingFact⟩,
      ⟨errorInFamily, coupling⟩⟩

def toExactQuantumErrorRecoveryInterpretation
    (framework : QuantumCodeFramework T) :
    ExactQuantumErrorRecoveryInterpretation
      CalderbankShorTheory CalderbankShorWorld T.Description T.QuantumCode
        T.LogicalState T.EncodedState T.ErrorFamily T.Error T.Syndrome
          T.Recovery T.Environment T.Regime where
  theoryUsesExactRecoveryModel :=
    framework.theoryUsesSelectedRecoveryModelAt
  exactRecoveryModelRepresentsWorld :=
    framework.selectedRecoveryModelRepresentsWorldAt
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

/--
Calderbank-Shor, original arXiv pp. 7-13, especially Theorem 1 and
Eqs. (14)-(22): execute the nested-code basis calculation, supported
decoherence, computational-basis syndrome, rotated-basis syndrome, and
arbitrary-error calculation in source order to build the complete shared
recovery route before any terminal endpoint is available.
-/
theorem calderbank_shor_source_inputs_make_shared_recovery_route_applicable
    (framework : QuantumCodeFramework T)
    (setup : framework.QuantumCodeSetup)
    (codeCalculation : framework.TwoBasisCodeCalculation)
    (decoherence : framework.DeclaredSupportedDecoherence)
    (bitCalculation : framework.BitSyndromeCalculation)
    (phaseCalculation : framework.PhaseSyndromeCalculation)
    (arbitraryCalculation : framework.ArbitraryDecoherenceRecoveryCalculation) :
    framework.toExactQuantumErrorRecoveryContext
      |>.ExactQuantumErrorRecoveryRouteApplicableAt
        framework.toExactQuantumErrorRecoveryModel := by
  have codeOutputs := codeCalculation setup
  have codeStructure : framework.EstablishedTwoBasisCodeStructure :=
    ⟨setup, codeOutputs⟩
  have bitOutputs := bitCalculation codeStructure decoherence
  have bitRecovery : framework.EstablishedBitRecovery :=
    ⟨codeStructure, decoherence, bitOutputs⟩
  have phaseOutputs := phaseCalculation bitRecovery
  have twoBasis : framework.EstablishedTwoBasisCorrection :=
    ⟨bitRecovery, phaseOutputs⟩
  have arbitraryOutputs :=
    (framework.two_basis_decoding_restores_arbitrary_supported_decoherence
      twoBasis arbitraryCalculation).2
  rcases setup with
    ⟨valid, _c1Linear, _c2Linear, _dualLinear, _contained, _dual,
      _c1Distance, _dualDistance, constructed, _orthogonal, _dimension,
      arbitraryLogical, encodingFact, _inSubspace⟩
  rcases decoherence with
    ⟨errorInFamily, _supported, _correctableDistance, coupling, _traced⟩
  rcases bitOutputs with
    ⟨bitId, bitPrivate, _bitRecorded, bitCorrected⟩
  rcases phaseOutputs with
    ⟨phaseId, phasePrivate, _phaseRecorded, phaseCorrected,
      _bitPreservesPhase⟩
  rcases arbitraryOutputs with
    ⟨_arbitraryExpansion, _uniqueCodeword, arbitraryReduction, restored,
      residualIndependent, _faithfulReconstruction⟩
  let shared := framework.toExactQuantumErrorRecoveryContext
  let model := framework.toExactQuantumErrorRecoveryModel
  have sharedEncoding : shared.SelectedEncodingAt model :=
    ⟨valid, constructed, arbitraryLogical, encodingFact⟩
  have declared : shared.DeclaredCorrectableErrorAt model :=
    ⟨errorInFamily, coupling⟩
  have amplitudeCalculation :
      shared.AmplitudeRecoveryCalculationAt model := by
    intro _ _
    exact ⟨bitId, bitPrivate, bitCorrected⟩
  have amplitude : shared.EstablishedAmplitudeRecoveryAt model :=
    shared.amplitude_calculation_establishes_nonrevealing_amplitude_recovery
      sharedEncoding declared amplitudeCalculation
  have phaseCalculation : shared.PhaseRecoveryCalculationAt model := by
    intro _
    exact ⟨phaseId, phasePrivate, phaseCorrected⟩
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
  have restorationCalculation : shared.ExactRestorationCalculationAt model := by
    intro _
    exact ⟨restored, residualIndependent⟩
  have applicable : shared.ExactQuantumErrorRecoveryRouteApplicableAt model :=
    shared.reduction_and_restoration_calculation_make_route_applicable
      framework.exact_recovery_model_retains_paper_semantics
        reduction restorationCalculation
  exact applicable

/-- The source-ordered route realizes the ordinary shared mechanism directly. -/
theorem calderbank_shor_source_inputs_realize_mechanistic_recovery_explanation
    (framework : QuantumCodeFramework T)
    (setup : framework.QuantumCodeSetup)
    (codeCalculation : framework.TwoBasisCodeCalculation)
    (decoherence : framework.DeclaredSupportedDecoherence)
    (bitCalculation : framework.BitSyndromeCalculation)
    (phaseCalculation : framework.PhaseSyndromeCalculation)
    (arbitraryCalculation : framework.ArbitraryDecoherenceRecoveryCalculation) :
    framework.toExactQuantumErrorRecoveryModel
      |>.DirectMechanisticExactRecoveryExplanationAt :=
  framework.toExactQuantumErrorRecoveryContext
    |>.applicable_route_realizes_mechanistic_exact_recovery_explanation
      (framework
        |>.calderbank_shor_source_inputs_make_shared_recovery_route_applicable
          setup codeCalculation decoherence bitCalculation phaseCalculation
            arbitraryCalculation)

/-!
The source derivation retains the nested classical codes, computational and
Fourier-rotated codeword expansions, nonrevealing bit and phase syndromes,
two ancillas, arbitrary supported decoherence expansion, exact restoration,
and factorization into a residual ancilla/environment state independent of the
logical codeword.
-/
def calderbankShorRecoveryDerivationObtains
    (framework : QuantumCodeFramework T) :
    CalderbankShorRecoveryDerivation -> Prop
  | .nestedCodesFourierBasisDecodingAndAncillaFactorization =>
      framework.QuantumCodeSetup ∧
        framework.TwoBasisCodeCalculation ∧
          framework.DeclaredSupportedDecoherence ∧
            framework.BitSyndromeCalculation ∧
              framework.PhaseSyndromeCalculation ∧
                framework.ArbitraryDecoherenceRecoveryCalculation

/-!
The raw nested-code and two-basis decoding inputs realize the source-sensitive
mechanism without consuming an established shared recovery or its ordinary
mechanistic explanation.
-/
theorem
    nested_code_fourier_decoding_realizes_source_mechanistic_exact_recovery_explanation
    (framework : QuantumCodeFramework T)
    (setup : framework.QuantumCodeSetup)
    (codeCalculation : framework.TwoBasisCodeCalculation)
    (decoherence : framework.DeclaredSupportedDecoherence)
    (bitCalculation : framework.BitSyndromeCalculation)
    (phaseCalculation : framework.PhaseSyndromeCalculation)
    (arbitraryCalculation : framework.ArbitraryDecoherenceRecoveryCalculation) :
    framework.toExactQuantumErrorRecoveryModel
      |>.DirectSourceMechanisticExactRecoveryExplanationAt
        .nestedCodesFourierBasisDecodingAndAncillaFactorization
          framework.calderbankShorRecoveryDerivationObtains := by
  have route :=
    framework.calderbank_shor_source_inputs_make_shared_recovery_route_applicable
      setup codeCalculation decoherence bitCalculation phaseCalculation
        arbitraryCalculation
  have sourceRealized :
      framework.calderbankShorRecoveryDerivationObtains
        .nestedCodesFourierBasisDecodingAndAncillaFactorization :=
    ⟨setup, codeCalculation, decoherence, bitCalculation, phaseCalculation,
      arbitraryCalculation⟩
  exact
    framework.toExactQuantumErrorRecoveryContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_exact_recovery_explanation
        .nestedCodesFourierBasisDecodingAndAncillaFactorization
          framework.calderbankShorRecoveryDerivationObtains sourceRealized route

/--
The exact nested-code model can be compared with an independently selected
no-cloning experiment without identifying either paper's physical carriers.
-/
def nestedCodeNoCloningRecoveryHandoff
    (framework : QuantumCodeFramework T)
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
The compatibility argument retains the actual nested codes, both codeword
expansions, distinct syndrome ancillas, and the two independently stated
claims that encoding and recovery do not produce a second copy.
-/
def calderbankShorEncodingCompatibilityDerivationObtains
    (framework : QuantumCodeFramework T)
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
    CalderbankShorEncodingCompatibilityDerivation -> Prop
  | .nestedDualCodeDistributedEncodingAndAncillaOnlySyndromes =>
      framework.QuantumCodeSetup /\
        framework.TwoBasisCodeCalculation /\
          framework.DeclaredSupportedDecoherence /\
            framework.BitSyndromeCalculation /\
              framework.PhaseSyndromeCalculation /\
                framework.ArbitraryDecoherenceRecoveryCalculation /\
                  framework.codewordExpansionInComputationalBasisAt
                      framework.quantumCode framework.codeC1
                        framework.computationalBasis
                          framework.decodingRegime /\
                    framework.codewordExpansionInRotatedBasisAt
                        framework.quantumCode framework.dualC2
                          framework.rotatedBasis framework.decodingRegime /\
                      framework.recoveryRecordsSyndromeInAncillaAt
                          framework.bitRecovery framework.bitSyndrome
                            framework.bitAncilla framework.decodingRegime /\
                        framework.recoveryRecordsSyndromeInAncillaAt
                            framework.phaseRecovery framework.phaseSyndrome
                              framework.phaseAncilla
                                framework.decodingRegime /\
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
                                    framework.bitRecovery framework.phaseRecovery
                                      framework.selectedDecoherence
                                        framework.encodedState
                                          handoff.replicationModel.superposedState

/--
Nested-code decoding, an independently sourced no-cloning obstruction, and
the separate ancilla-only distributed-encoding comparison coexist without
turning quantum error correction into universal state replication.
-/
theorem
    nested_code_recovery_and_independent_no_cloning_realize_source_sensitive_compatibility
    (framework : QuantumCodeFramework T)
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
    (setup : framework.QuantumCodeSetup)
    (codeCalculation : framework.TwoBasisCodeCalculation)
    (decoherence : framework.DeclaredSupportedDecoherence)
    (bitCalculation : framework.BitSyndromeCalculation)
    (phaseCalculation : framework.PhaseSyndromeCalculation)
    (arbitraryCalculation : framework.ArbitraryDecoherenceRecoveryCalculation)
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
        framework.bitRecovery framework.phaseRecovery
          framework.selectedDecoherence framework.encodedState
            replicationContext.selectedModel.superposedState) :
    (framework.nestedCodeNoCloningRecoveryHandoff
      replicationContext logicalStateMatchesReplicationStateAt
        distributedEncodingAt encodedStateContainsIndependentCopyAt
          recoveredStateContainsIndependentCopyAt)
      |>.SourceSensitiveNoCloningExactRecoveryCompositionAt
        framework.toExactQuantumErrorRecoveryContext replicationContext
          .nestedCodesFourierBasisDecodingAndAncillaFactorization
          framework.calderbankShorRecoveryDerivationObtains
          replicationSourceDerivation replicationDerivationObtains
          .nestedDualCodeDistributedEncodingAndAncillaOnlySyndromes
          (framework.calderbankShorEncodingCompatibilityDerivationObtains
            (framework.nestedCodeNoCloningRecoveryHandoff
              replicationContext logicalStateMatchesReplicationStateAt
                distributedEncodingAt encodedStateContainsIndependentCopyAt
                  recoveredStateContainsIndependentCopyAt)) := by
  let handoff :=
    framework.nestedCodeNoCloningRecoveryHandoff
      replicationContext logicalStateMatchesReplicationStateAt
        distributedEncodingAt encodedStateContainsIndependentCopyAt
          recoveredStateContainsIndependentCopyAt
  have recoveryRoute :=
    framework.calderbank_shor_source_inputs_make_shared_recovery_route_applicable
      setup codeCalculation decoherence bitCalculation phaseCalculation
        arbitraryCalculation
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
  have codeStructure :=
    framework.nested_codes_and_basis_change_establish_two_basis_code_structure
      setup codeCalculation
  have bitOutputs := bitCalculation codeStructure decoherence
  have bitRecovery : framework.EstablishedBitRecovery :=
    ⟨codeStructure, decoherence, bitOutputs⟩
  have phaseOutputs := phaseCalculation bitRecovery
  exact
    handoff
      |>.source_explanations_and_encoding_derivation_realize_source_sensitive_no_cloning_recovery_composition
        framework.toExactQuantumErrorRecoveryContext replicationContext
        CalderbankShorRecoveryDerivation.nestedCodesFourierBasisDecodingAndAncillaFactorization
        framework.calderbankShorRecoveryDerivationObtains
        replicationSourceDerivation replicationDerivationObtains
        CalderbankShorEncodingCompatibilityDerivation.nestedDualCodeDistributedEncodingAndAncillaOnlySyndromes
        (framework.calderbankShorEncodingCompatibilityDerivationObtains handoff)
        composed framework.exact_recovery_model_retains_paper_semantics rfl
        (framework
          |>.nested_code_fourier_decoding_realizes_source_mechanistic_exact_recovery_explanation
            setup codeCalculation decoherence bitCalculation phaseCalculation
              arbitraryCalculation)
        replicationExplanation
        ⟨setup, codeCalculation, decoherence, bitCalculation,
          phaseCalculation, arbitraryCalculation, (codeCalculation setup).1,
            (codeCalculation setup).2.1, bitOutputs.2.2.1,
              phaseOutputs.2.2.1, stateAlignment, distributedEncoding,
                encodedNoCopy, recoveredNoCopy⟩

theorem exact_decoding_realizes_shared_recovery_route
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery) :
    framework.toExactQuantumErrorRecoveryContext
      |>.EstablishedExactQuantumErrorRecoveryAt
        framework.toExactQuantumErrorRecoveryModel := by
  let shared := framework.toExactQuantumErrorRecoveryContext
  let model := framework.toExactQuantumErrorRecoveryModel
  rcases recovery with
    ⟨twoBasis, arbitraryExpansion, uniqueCodeword, arbitraryReduction,
      restored, residualIndependent, faithfulReconstruction⟩
  rcases twoBasis with
    ⟨bitResult, phaseId, phasePrivate, phaseRecorded, phaseCorrected,
      bitPreservesPhase⟩
  rcases bitResult with
    ⟨codeStructure, declaredError, bitId, bitPrivate, bitRecorded,
      bitCorrected⟩
  rcases codeStructure with
    ⟨setup, computationalExpansion, rotatedExpansion, phaseAsBit⟩
  rcases setup with
    ⟨valid, c1Linear, c2Linear, dualLinear, contained, dual,
      c1Distance, dualDistance, constructed, orthogonal, dimension,
      arbitraryLogical, encodingFact, inSubspace⟩
  rcases declaredError with
    ⟨errorInFamily, supported, correctableDistance, coupling, traced⟩
  have sharedEncoding : shared.SelectedEncodingAt model := by
    exact ⟨valid, constructed, arbitraryLogical, encodingFact⟩
  have declared : shared.DeclaredCorrectableErrorAt model := by
    exact ⟨errorInFamily, coupling⟩
  have amplitudeCalculation :
      shared.AmplitudeRecoveryCalculationAt model := by
    intro _ _
    exact ⟨bitId, bitPrivate, bitCorrected⟩
  have amplitude :
      shared.EstablishedAmplitudeRecoveryAt model := by
    exact
      shared.amplitude_calculation_establishes_nonrevealing_amplitude_recovery
        sharedEncoding declared amplitudeCalculation
  have phaseCalculation :
      shared.PhaseRecoveryCalculationAt model := by
    intro _
    exact ⟨phaseId, phasePrivate, phaseCorrected⟩
  have twoBasis : shared.EstablishedTwoBasisRecoveryAt model := by
    exact
      shared.phase_calculation_establishes_complementary_recovery
        amplitude phaseCalculation
  have reductionCalculation :
      shared.ArbitraryErrorReductionCalculationAt model := by
    intro _
    exact arbitraryReduction
  have sharedReduction :
      shared.EstablishedArbitraryErrorReductionAt model :=
    shared.two_basis_calculation_reduces_arbitrary_supported_error
      twoBasis reductionCalculation
  have restorationCalculation :
      shared.ExactRestorationCalculationAt model := by
    intro _
    exact ⟨restored, residualIndependent⟩
  have applicable :
      shared.ExactQuantumErrorRecoveryRouteApplicableAt model :=
    shared.reduction_and_restoration_calculation_make_route_applicable
      framework.exact_recovery_model_retains_paper_semantics
        sharedReduction restorationCalculation
  exact
    shared.applicable_route_establishes_exact_quantum_error_recovery
      applicable

/--
Original arXiv pp. 10-13, in the decoding theorem, reaches the direct shared
stopping point: the selected codeword and supported decoherence have both
nonrevealing recovery stages, reduction, restoration, and environmental
decoupling. Asymptotic existence and channel-fidelity routes remain local.
-/
theorem exact_decoding_exhibits_nonvacuous_shared_exact_recovery
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery) :
    framework.toExactQuantumErrorRecoveryModel
      |>.NonvacuousExactQuantumErrorRecoveryAt :=
  framework.toExactQuantumErrorRecoveryContext
    |>.established_recovery_exhibits_nonvacuous_exact_quantum_error_recovery
      (framework.exact_decoding_realizes_shared_recovery_route recovery)

/--
The paper's completed two-basis decoding route realizes the shared
mechanistic explanation of supported-error reduction followed by restored,
environment-independent encoded-state behavior.
-/
theorem exact_decoding_realizes_mechanistic_recovery_explanation
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery) :
    framework.toExactQuantumErrorRecoveryModel
      |>.DirectMechanisticExactRecoveryExplanationAt :=
  framework.toExactQuantumErrorRecoveryModel
    |>.nonvacuous_exact_recovery_realizes_mechanistic_explanation
      (framework.exact_decoding_exhibits_nonvacuous_shared_exact_recovery
        recovery)

/--
Construct shared theory/model/world grounding from the direct encoded-state
and declared-error setup plus paper-local semantic bridges, independently of
all syndrome, recovery, restoration, and decoupling outputs.
-/
theorem recovery_model_inputs_establish_shared_grounding
    (framework : QuantumCodeFramework T)
    (setup : framework.SelectedExactRecoverySetup)
    (theoryUse :
      framework.theoryUsesSelectedRecoveryModelAt
        .quantumErrorCorrectingCodes
          framework.toExactQuantumErrorRecoveryModel)
    (represents :
      framework.selectedRecoveryModelRepresentsWorldAt
        framework.toExactQuantumErrorRecoveryModel
          .selectedEncodedQuantumSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.theoryAcceptsSharedClaimAt
            .quantumErrorCorrectingCodes
              framework.toExactQuantumErrorRecoveryModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.worldRealizesSharedClaimAt
            .selectedEncodedQuantumSystem
              framework.toExactQuantumErrorRecoveryModel claim) :
    framework.toExactQuantumErrorRecoveryContext.TheoryModelGroundingAt
      framework.toExactQuantumErrorRecoveryInterpretation
        .quantumErrorCorrectingCodes .selectedEncodedQuantumSystem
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

theorem exact_decoding_establishes_grounded_shared_recovery
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery)
    (theoryUse :
      framework.theoryUsesSelectedRecoveryModelAt
        .quantumErrorCorrectingCodes
          framework.toExactQuantumErrorRecoveryModel)
    (represents :
      framework.selectedRecoveryModelRepresentsWorldAt
        framework.toExactQuantumErrorRecoveryModel
          .selectedEncodedQuantumSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.theoryAcceptsSharedClaimAt
            .quantumErrorCorrectingCodes
              framework.toExactQuantumErrorRecoveryModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.worldRealizesSharedClaimAt
            .selectedEncodedQuantumSystem
              framework.toExactQuantumErrorRecoveryModel claim) :
    framework.toExactQuantumErrorRecoveryContext
      |>.TheoryModelGroundedExactQuantumErrorRecoveryAt
        framework.toExactQuantumErrorRecoveryInterpretation
          .quantumErrorCorrectingCodes .selectedEncodedQuantumSystem
            framework.toExactQuantumErrorRecoveryModel := by
  have setup :=
    framework.established_exact_recovery_exposes_selected_setup recovery
  exact
    framework.toExactQuantumErrorRecoveryContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toExactQuantumErrorRecoveryInterpretation
          (framework.exact_decoding_realizes_shared_recovery_route recovery)
          (framework.recovery_model_inputs_establish_shared_grounding
            setup theoryUse represents theoryTransfer worldTransfer)

theorem grounded_calderbank_shor_recovery_transfers_every_shared_claim
    (framework : QuantumCodeFramework T)
    (recovery : framework.EstablishedExactSupportedDecoherenceRecovery)
    (theoryUse :
      framework.theoryUsesSelectedRecoveryModelAt
        .quantumErrorCorrectingCodes
          framework.toExactQuantumErrorRecoveryModel)
    (represents :
      framework.selectedRecoveryModelRepresentsWorldAt
        framework.toExactQuantumErrorRecoveryModel
          .selectedEncodedQuantumSystem)
    (theoryTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.theoryAcceptsSharedClaimAt
            .quantumErrorCorrectingCodes
              framework.toExactQuantumErrorRecoveryModel claim)
    (worldTransfer :
      ∀ claim,
        framework.toExactQuantumErrorRecoveryContext.SharedClaimHoldsAt
            framework.toExactQuantumErrorRecoveryModel claim →
          framework.worldRealizesSharedClaimAt
            .selectedEncodedQuantumSystem
              framework.toExactQuantumErrorRecoveryModel claim) :
    ∀ claim,
      (framework.toExactQuantumErrorRecoveryContext.toTheoryModelContext
          framework.toExactQuantumErrorRecoveryInterpretation).theoryEntails
        (ExactQuantumErrorRecoveryContext.recoveryTheoryAt
          CalderbankShorTheory.quantumErrorCorrectingCodes
            framework.toExactQuantumErrorRecoveryModel) claim () ∧
      (framework.toExactQuantumErrorRecoveryContext.toTheoryModelContext
          framework.toExactQuantumErrorRecoveryInterpretation).trueIn
        (ExactQuantumErrorRecoveryContext.recoveryWorldAt
          CalderbankShorWorld.selectedEncodedQuantumSystem
            framework.toExactQuantumErrorRecoveryModel) claim () :=
  framework.toExactQuantumErrorRecoveryContext
    |>.grounded_recovery_transfers_all_claims_to_theory_and_world
      framework.toExactQuantumErrorRecoveryInterpretation
        (framework.exact_decoding_establishes_grounded_shared_recovery
          recovery theoryUse represents theoryTransfer worldTransfer)

open PhysicsLogic.Framework.ExactQuantumErrorRecoveryContext.Countermodels in
theorem original_hamming_code_realizes_signed_private_bounded_recovery :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      physicalCalderbankPrintedHammingCodewords.length = 16 ∧
        physicalCalderbankPrintedHammingCodewords.Nodup ∧
          physicalCalderbankSignedLogicalOverlap .zero .one = 0 ∧
            (∀ logical index error,
              physicalCssSyndrome .calderbankShor1996NestedDualCodes
                  (physicalApplySevenQubitError
                    (physicalCssLogicalCosetWord
                      .calderbankShor1996NestedDualCodes logical index)
                    error) =
                physicalCssErrorSyndrome
                  .calderbankShor1996NestedDualCodes error) ∧
              (∀ logical index error,
                physicalCssSyndromeRecovery
                    .calderbankShor1996NestedDualCodes
                    (physicalApplySevenQubitError
                      (physicalCssLogicalCosetWord
                        .calderbankShor1996NestedDualCodes logical index)
                      error) =
                  physicalCssLogicalCosetWord
                    .calderbankShor1996NestedDualCodes logical index) := by
  obtain ⟨wordCount, noDuplicates⟩ :=
    physical_calderbank_printed_hamming_table_has_sixteen_distinct_words
  obtain ⟨_, _, orthogonal⟩ :=
    physical_calderbank_signed_logical_states_are_normalized_and_orthogonal
  exact ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    wordCount, noDuplicates, orthogonal,
    fun logical index error =>
      physical_css_syndrome_reveals_error_but_not_logical_coset
        .calderbankShor1996NestedDualCodes logical index error,
    fun logical index error =>
      physical_css_single_qubit_recovery_preserves_every_logical_coset
        .calderbankShor1996NestedDualCodes logical index error⟩

namespace Countermodels

structure ReducedCSSCodeReadout where
  codeLength : Nat
  dimensionCOne : Nat
  dimensionCTwo : Nat
  minimumDistanceCOne : Nat
  minimumDistanceDualCTwo : Nat
  errorSupportSize : Nat
  logicalCodewordCount : Nat
  computationalExpansionCount : Nat
  rotatedExpansionCount : Nat
  bitSyndromeCount : Nat
  phaseSyndromeCount : Nat

def ReducedCSSCodeReadout.HasConstructedQuantumCode
    (readout : ReducedCSSCodeReadout) : Prop :=
  0 < readout.codeLength ∧
    readout.dimensionCTwo ≤ readout.dimensionCOne ∧
      2 * readout.errorSupportSize < readout.minimumDistanceCOne ∧
        2 * readout.errorSupportSize < readout.minimumDistanceDualCTwo ∧
          readout.logicalCodewordCount =
            2 ^ (readout.dimensionCOne - readout.dimensionCTwo)

def ReducedCSSCodeReadout.HasTwoBasisDecodingCalculation
    (readout : ReducedCSSCodeReadout) : Prop :=
  0 < readout.computationalExpansionCount ∧
    0 < readout.rotatedExpansionCount ∧
      0 < readout.bitSyndromeCount ∧
        0 < readout.phaseSyndromeCount

def constructedSevenQubitCodeWithoutDecoding : ReducedCSSCodeReadout where
  codeLength := 7
  dimensionCOne := 4
  dimensionCTwo := 3
  minimumDistanceCOne := 3
  minimumDistanceDualCTwo := 3
  errorSupportSize := 1
  logicalCodewordCount := 2
  computationalExpansionCount := 0
  rotatedExpansionCount := 0
  bitSyndromeCount := 0
  phaseSyndromeCount := 0

theorem code_construction_does_not_supply_decoding_calculation :
    constructedSevenQubitCodeWithoutDecoding.HasConstructedQuantumCode ∧
      ¬constructedSevenQubitCodeWithoutDecoding.HasTwoBasisDecodingCalculation := by
  simp [ReducedCSSCodeReadout.HasConstructedQuantumCode,
    ReducedCSSCodeReadout.HasTwoBasisDecodingCalculation,
    constructedSevenQubitCodeWithoutDecoding]

structure ReducedRecoveryExistenceReadout where
  errorSupportSize : Nat
  correctableSupportSize : Nat
  bitRecoveryStages : Nat
  phaseRecoveryStages : Nat
  restoredLogicalStates : Nat
  asymptoticBlockLengths : Nat
  uniformIncidenceCounts : Nat
  establishedRateBounds : Nat

def ReducedRecoveryExistenceReadout.HasExactSupportedRecovery
    (readout : ReducedRecoveryExistenceReadout) : Prop :=
  readout.errorSupportSize ≤ readout.correctableSupportSize ∧
    0 < readout.bitRecoveryStages ∧
      0 < readout.phaseRecoveryStages ∧
        0 < readout.restoredLogicalStates

def ReducedRecoveryExistenceReadout.HasAsymptoticCodeExistence
    (readout : ReducedRecoveryExistenceReadout) : Prop :=
  0 < readout.asymptoticBlockLengths ∧
    0 < readout.uniformIncidenceCounts ∧
      0 < readout.establishedRateBounds

def exactSevenQubitRecoveryWithoutAsymptoticFamily :
    ReducedRecoveryExistenceReadout where
  errorSupportSize := 1
  correctableSupportSize := 1
  bitRecoveryStages := 1
  phaseRecoveryStages := 1
  restoredLogicalStates := 2
  asymptoticBlockLengths := 0
  uniformIncidenceCounts := 0
  establishedRateBounds := 0

theorem exact_recovery_does_not_by_itself_prove_asymptotic_existence :
    exactSevenQubitRecoveryWithoutAsymptoticFamily.HasExactSupportedRecovery ∧
      ¬exactSevenQubitRecoveryWithoutAsymptoticFamily.HasAsymptoticCodeExistence := by
  simp [ReducedRecoveryExistenceReadout.HasExactSupportedRecovery,
    ReducedRecoveryExistenceReadout.HasAsymptoticCodeExistence,
    exactSevenQubitRecoveryWithoutAsymptoticFamily]

structure ReducedFaultToleranceReadout where
  exactRecoveryStages : Nat
  noiselessRecoveryOperations : Nat
  noisyRecoveryTrials : Nat
  successfulNoisyRecoveryTrials : Nat

def ReducedFaultToleranceReadout.HasNoiselessExactRecovery
    (readout : ReducedFaultToleranceReadout) : Prop :=
  0 < readout.exactRecoveryStages ∧
    0 < readout.noiselessRecoveryOperations

def ReducedFaultToleranceReadout.HasNoisyFaultTolerance
    (readout : ReducedFaultToleranceReadout) : Prop :=
  0 < readout.noisyRecoveryTrials ∧
    readout.successfulNoisyRecoveryTrials = readout.noisyRecoveryTrials

def noiselessRecoveryWithoutFaultTolerance :
    ReducedFaultToleranceReadout where
  exactRecoveryStages := 2
  noiselessRecoveryOperations := 2
  noisyRecoveryTrials := 0
  successfulNoisyRecoveryTrials := 0

theorem exact_supported_recovery_does_not_establish_noisy_fault_tolerance :
    noiselessRecoveryWithoutFaultTolerance.HasNoiselessExactRecovery ∧
      ¬noiselessRecoveryWithoutFaultTolerance.HasNoisyFaultTolerance := by
  simp [ReducedFaultToleranceReadout.HasNoiselessExactRecovery,
    ReducedFaultToleranceReadout.HasNoisyFaultTolerance,
    noiselessRecoveryWithoutFaultTolerance]

end Countermodels

end QuantumCodeFramework

end PhysicsLogic.Papers.CalderbankShor1996
