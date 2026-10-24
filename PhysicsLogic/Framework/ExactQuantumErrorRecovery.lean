import PhysicsLogic.Framework.Entanglement
import PhysicsLogic.Framework.LinearStateReplicationObstruction
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

/-!
# Exact Quantum Error Recovery

Calderbank-Shor 1996 and Steane 1996 independently use the same narrow
inference. An arbitrary logical state is encoded into a selected code sector.
An error from a declared correctable family acts on the encoded state and an
environment. One syndrome/recovery stage removes the amplitude component of
the error, a complementary-basis stage removes the phase component, neither
syndrome reveals the logical state, and a paper-local calculation shows that
the two stages restore the encoded state while factoring it from the
environment.

The carrier-polymorphic route is refined below by actual complex code
amplitudes, local recovery matrices, supported binary error actions, and an
arbitrary Hilbert-space environment. Component correction equations imply
one state-independent environment factor for every coherent input, and
physical isometries derive its normalization and the restored reduced density.
The original seven-bit Hamming and simplex controls remain distinct from
this general state-level calculation. No noisy fault-tolerance threshold,
asymptotic rate, or channel-capacity conclusion follows from exact recovery.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uCode uLogicalState uEncodedState uErrorFamily uError
  uSyndrome uRecovery uEnvironment uRegime uTheory uWorld uDerivation
  uReplicationDescription uReplicationSystem uReplicationState
  uReplicationDevice uReplicationMachineState uReplicationOutput
  uReplicationRegime

namespace CoherentQuantumRecovery

open scoped BigOperators

universe uIndex uQuantumEnvironment

/-- Finite code and apparatus coordinates; the environment need not be finite. -/
structure Indices where
  LogicalBasis : Type uIndex
  PhysicalBasis : Type uIndex
  RestrictedWord : Type uIndex
  BitError : Type uIndex
  PhaseError : Type uIndex
  FirstRecord : Type uIndex
  SecondRecord : Type uIndex
  [logicalFinite : Fintype LogicalBasis]
  [physicalFinite : Fintype PhysicalBasis]
  [restrictedFinite : Fintype RestrictedWord]
  [bitFinite : Fintype BitError]
  [phaseFinite : Fintype PhaseError]
  [firstFinite : Fintype FirstRecord]
  [secondFinite : Fintype SecondRecord]

attribute [instance] Indices.logicalFinite Indices.physicalFinite
  Indices.restrictedFinite Indices.bitFinite Indices.phaseFinite
  Indices.firstFinite Indices.secondFinite

/-- Actual code amplitudes, the two local recovery matrices, and their
distinct syndrome records. None of the fields asserts successful recovery. -/
structure Model (T : Indices) where
  codeword : T.LogicalBasis -> T.PhysicalBasis -> Complex
  restrictedWord : T.LogicalBasis -> T.RestrictedWord -> T.PhysicalBasis -> Complex
  bitDamagedWord :
    T.LogicalBasis -> T.RestrictedWord -> T.BitError -> T.PhysicalBasis -> Complex
  phaseDamagedWord : T.LogicalBasis -> T.PhaseError -> T.PhysicalBasis -> Complex
  complementaryCoefficient : T.RestrictedWord -> T.PhaseError -> Complex
  firstRecord : T.BitError -> T.FirstRecord -> Complex
  secondRecord : T.PhaseError -> T.SecondRecord -> Complex
  firstRecovery : Matrix (T.PhysicalBasis × T.FirstRecord) T.PhysicalBasis Complex
  secondRecovery : Matrix (T.PhysicalBasis × T.SecondRecord) T.PhysicalBasis Complex

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Input Output : Type uIndex} [Fintype Input]
variable {Environment : Type uQuantumEnvironment}
  [AddCommGroup Environment] [Module Complex Environment]

/-- The recovery acts on the system and its apparatus, never on the noise
environment. This is the matrix operation tensored with the identity. -/
def liftMatrix (operator : Matrix Output Input Complex) :
    (Input -> Environment) →ₗ[Complex] (Output -> Environment) where
  toFun state output := ∑ input, operator output input • state input
  map_add' first second := by
    ext output
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' scalar state := by
    ext output
    simp [Finset.smul_sum, smul_smul, mul_comm]

def tensorVector (state : Input -> Complex) (environment : Environment) : Input -> Environment :=
  fun input => state input • environment

theorem lifted_matrix_on_tensor
    (operator : Matrix Output Input Complex) (state : Input -> Complex)
    (environment : Environment) :
    liftMatrix operator (tensorVector state environment) =
      tensorVector (operator.mulVec state) environment := by
  ext output
  simp [liftMatrix, tensorVector, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]

section Normalization

variable {Hilbert : Type uQuantumEnvironment}
  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]

def squaredNorm {Index : Type*} [Fintype Index] (state : Index -> Hilbert) : Real :=
  ∑ index, ‖state index‖ ^ 2

def IsometricMatrixAt [Fintype Output] (operator : Matrix Output Input Complex) : Prop := by
  classical
  exact operator.conjTranspose * operator = 1

theorem isometric_matrix_preserves_joint_inner [Fintype Output]
    (operator : Matrix Output Input Complex) (isometric : IsometricMatrixAt operator)
    (first second : Input -> Hilbert) :
    (∑ output, inner Complex (liftMatrix operator first output) (liftMatrix operator second output)) =
      ∑ input, inner Complex (first input) (second input) := by
  classical
  have gram (left right : Input) :
      (∑ output, (starRingEnd Complex) (operator output left) * operator output right) =
        if left = right then 1 else 0 := by
    have entry := congrArg (fun matrix => matrix left right) isometric
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using entry
  calc
    _ = ∑ output, ∑ left, ∑ right,
        ((starRingEnd Complex) (operator output left) * operator output right) *
          inner Complex (first left) (second right) := by
      simp only [liftMatrix, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro output _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro left _
      apply Finset.sum_congr rfl
      intro right _
      ring
    _ = ∑ left, ∑ right,
        (∑ output, (starRingEnd Complex) (operator output left) * operator output right) *
        inner Complex (first left) (second right) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro left _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp [gram]

theorem isometric_matrix_preserves_joint_norm [Fintype Output]
    (operator : Matrix Output Input Complex) (isometric : IsometricMatrixAt operator)
    (state : Input -> Hilbert) :
    squaredNorm (liftMatrix operator state) = squaredNorm state := by
  have innerEquality := isometric_matrix_preserves_joint_inner operator isometric state state
  simp only [inner_self_eq_norm_sq_to_K] at innerEquality
  have realEquality := congrArg Complex.re innerEquality
  simpa [squaredNorm, ← Complex.ofReal_pow] using realEquality

theorem product_state_norm {Record : Type*} [Fintype Record]
    (state : Input -> Complex) (environment : Record -> Hilbert) :
    squaredNorm (fun output : Input × Record => state output.1 • environment output.2) =
      squaredNorm state * squaredNorm environment := by
  simp [squaredNorm, Fintype.sum_prod_type, norm_smul, mul_pow,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Trace over both apparatus records and an arbitrary Hilbert-space environment. -/
def reducedDensity {Record : Type*} [Fintype Record]
    (state : (Input × Record) -> Hilbert) : Matrix Input Input Complex :=
  fun row column => ∑ record, inner Complex (state (column, record)) (state (row, record))

def pureDensity (state : Input -> Complex) : Matrix Input Input Complex :=
  fun row column => state row * star (state column)

omit [Fintype Input] in
theorem product_state_reduced_density {Record : Type*} [Fintype Record]
    (state : Input -> Complex) (environment : Record -> Hilbert) :
    reducedDensity (fun output : Input × Record => state output.1 • environment output.2) =
      (squaredNorm environment : Complex) • pureDensity state := by
  ext row column
  change (∑ record, inner Complex (state column • environment record)
    (state row • environment record)) =
      (squaredNorm environment : Complex) * (state row * star (state column))
  simp only [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
    squaredNorm, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul,
    starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro record _
  ring_nf
  rfl

theorem pure_density_is_density (state : Input -> Complex)
    (normalized : squaredNorm state = 1) :
    FiniteQuantumState.IsDensity (pureDensity state) := by
  change FiniteQuantumState.IsDensity (FiniteQuantumState.outer state)
  have normSum : (1 : Real) * (∑ index, Complex.normSq (state index)) = 1 := by
    simpa only [squaredNorm, one_mul, Complex.sq_norm] using normalized
  simpa only [one_smul] using
    FiniteQuantumState.scaled_outer_isDensity state 1 (by norm_num) normSum

end Normalization

abbrev BinaryWord (qubits : Nat) := Fin qubits -> ZMod 2

/-- A fixed tensor-factor decomposition identifies the affected qubits.
Neither its spectator coordinates nor the recovery matrices depend on the
chosen environment response. -/
structure SupportedCoordinates (T : Indices) where
  spectatorQubits : Nat
  supportedQubits : Nat
  splitPhysical : T.PhysicalBasis ≃
    (BinaryWord spectatorQubits × BinaryWord supportedQubits)
  restrictedValues : T.RestrictedWord ≃ BinaryWord supportedQubits
  bitPatterns : T.BitError ≃ BinaryWord supportedQubits
  phasePatterns : T.PhaseError ≃ BinaryWord supportedQubits

namespace SupportedCoordinates

variable {T : Indices} (coordinates : SupportedCoordinates T)

def flipPhysical (error : T.BitError) (physical : T.PhysicalBasis) : T.PhysicalBasis :=
  coordinates.splitPhysical.symm
    ((coordinates.splitPhysical physical).1,
      (coordinates.splitPhysical physical).2 + coordinates.bitPatterns error)

def projectWord (word : T.RestrictedWord) :
    (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Complex) := by
  classical
  exact
    { toFun := fun state physical =>
        if (coordinates.splitPhysical physical).2 = coordinates.restrictedValues word then
          state physical else 0
      map_add' := by intros; ext; split_ifs <;> simp_all
      map_smul' := by intros; ext; split_ifs <;> simp_all }

def bitComponent (word : T.RestrictedWord) (error : T.BitError) :
    (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Complex) where
  toFun state physical := coordinates.projectWord word state (coordinates.flipPhysical error physical)
  map_add' first second := by ext; simp
  map_smul' scalar state := by ext; simp

def character (word : BinaryWord coordinates.supportedQubits)
    (pattern : BinaryWord coordinates.supportedQubits) : Complex := by
  classical
  exact if (∑ qubit, word qubit * pattern qubit : ZMod 2) = 0 then 1 else -1

def phaseComponent (error : T.PhaseError) (state : T.PhysicalBasis -> Complex) :
    T.PhysicalBasis -> Complex :=
  fun physical =>
    coordinates.character (coordinates.splitPhysical physical).2 (coordinates.phasePatterns error) *
      state physical

/-- The normalized inverse binary Fourier coefficient. Steane explicitly
suppresses overall normalizations in the printed coset notation. -/
def inverseFourierCoefficient (word : T.RestrictedWord) (error : T.PhaseError) : Complex :=
  (1 / (2 : Complex) ^ coordinates.supportedQubits) *
    coordinates.character (coordinates.restrictedValues word) (coordinates.phasePatterns error)

/-- A fixed supported coupling, linear in the input and blind to all
spectator coordinates except the unchanged amplitude they carry. -/
def coupling (environment : T.RestrictedWord -> T.BitError -> Environment) :
    (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Environment) where
  toFun state physical :=
    ∑ word, ∑ error, coordinates.bitComponent word error state physical • environment word error
  map_add' first second := by
    ext physical
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' scalar state := by
    ext physical
    simp [Finset.smul_sum, smul_smul]

theorem projection_sum_is_original_state (state : T.PhysicalBasis -> Complex) :
    (∑ word, coordinates.projectWord word state) = state := by
  classical
  ext physical
  simp only [Finset.sum_apply, projectWord, LinearMap.coe_mk, AddHom.coe_mk]
  have condition (word : T.RestrictedWord) :
      (coordinates.splitPhysical physical).2 = coordinates.restrictedValues word ↔
        word = coordinates.restrictedValues.symm (coordinates.splitPhysical physical).2 := by
    constructor
    · intro equal
      exact coordinates.restrictedValues.injective (by simpa using equal.symm)
    · rintro rfl
      simp
  simp_rw [condition]
  simp

theorem supported_coupling_does_not_mix_spectator_coordinates
    (environment : T.RestrictedWord -> T.BitError -> Environment)
    (first second : T.PhysicalBasis -> Complex) (physical : T.PhysicalBasis)
    (sameSpectatorSector : ∀ localWord,
      first (coordinates.splitPhysical.symm ((coordinates.splitPhysical physical).1, localWord)) =
        second (coordinates.splitPhysical.symm ((coordinates.splitPhysical physical).1, localWord))) :
    coordinates.coupling environment first physical = coordinates.coupling environment second physical := by
  classical
  simp only [coupling, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro word _
  apply Finset.sum_congr rfl
  intro error _
  congr 1
  simp only [bitComponent, LinearMap.coe_mk, AddHom.coe_mk, projectWord,
    flipPhysical, Equiv.apply_symm_apply]
  split_ifs <;> simp_all

end SupportedCoordinates

namespace Model

variable {T : Indices} (model : Model T)

def encode (amplitude : T.LogicalBasis -> Complex) : T.PhysicalBasis -> Complex :=
  ∑ logical, amplitude logical • model.codeword logical

def CodewordPartitionAt : Prop :=
  ∀ logical, model.codeword logical = ∑ word, model.restrictedWord logical word

/-- This fixes a syndrome record for the error, not for the unknown logical
state or for a particular choice of environment amplitudes. -/
def FirstBasisCorrectionAt : Prop :=
  ∀ logical word error,
    model.firstRecovery.mulVec (model.bitDamagedWord logical word error) =
      fun output => model.restrictedWord logical word output.1 * model.firstRecord error output.2

def ComplementaryBasisExpansionAt : Prop :=
  ∀ logical word, model.restrictedWord logical word =
    ∑ error, model.complementaryCoefficient word error • model.phaseDamagedWord logical error

def SecondBasisCorrectionAt : Prop :=
  ∀ logical error,
    model.secondRecovery.mulVec (model.phaseDamagedWord logical error) =
      fun output => model.codeword logical output.1 * model.secondRecord error output.2

def ComponentCalculationAt : Prop :=
  model.CodewordPartitionAt ∧ model.FirstBasisCorrectionAt ∧
    model.ComplementaryBasisExpansionAt ∧ model.SecondBasisCorrectionAt

/-- Bind the component calculation to actual supported binary X/Z actions,
not to a collection of freely chosen damaged-state labels. -/
def BinaryComponentsAt (coordinates : SupportedCoordinates T) : Prop :=
  (∀ logical word, model.restrictedWord logical word =
    coordinates.projectWord word (model.codeword logical)) ∧
  (∀ logical word error, model.bitDamagedWord logical word error =
    coordinates.bitComponent word error (model.codeword logical)) ∧
  (∀ logical error, model.phaseDamagedWord logical error =
    coordinates.phaseComponent error (model.codeword logical)) ∧
  (∀ word error, model.complementaryCoefficient word error =
    coordinates.inverseFourierCoefficient word error)

theorem binary_components_give_codeword_partition
    (coordinates : SupportedCoordinates T) (binary : model.BinaryComponentsAt coordinates) :
    model.CodewordPartitionAt := by
  intro logical
  simp_rw [binary.1]
  exact (coordinates.projection_sum_is_original_state (model.codeword logical)).symm

/-- Environment vectors may be unnormalized, nonorthogonal, and correlated
between error branches. Independence from the logical index is structural. -/
def SupportedNoiseExpansionAt
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Environment))
    (environment : T.RestrictedWord -> T.BitError -> Environment) : Prop :=
  ∀ logical, noise (model.codeword logical) =
    ∑ word, ∑ error, tensorVector (model.bitDamagedWord logical word error) (environment word error)

theorem binary_components_give_supported_noise_expansion
    (coordinates : SupportedCoordinates T) (binary : model.BinaryComponentsAt coordinates)
    (environment : T.RestrictedWord -> T.BitError -> Environment) :
    model.SupportedNoiseExpansionAt (coordinates.coupling environment) environment := by
  intro logical
  ext physical
  simp [SupportedCoordinates.coupling, tensorVector, binary.2.1]

def firstStage :
    (T.PhysicalBasis -> Environment) →ₗ[Complex]
      ((T.PhysicalBasis × T.FirstRecord) -> Environment) :=
  liftMatrix model.firstRecovery

/-- The second recovery leaves the first apparatus record untouched. -/
def secondStage :
    ((T.PhysicalBasis × T.FirstRecord) -> Environment) →ₗ[Complex]
      ((T.PhysicalBasis × (T.FirstRecord × T.SecondRecord)) -> Environment) where
  toFun state output :=
    liftMatrix model.secondRecovery (fun physical => state (physical, output.2.1))
      (output.1, output.2.2)
  map_add' first second := by
    ext output
    simp [liftMatrix, smul_add, Finset.sum_add_distrib]
  map_smul' scalar state := by
    ext output
    simp [liftMatrix, Finset.smul_sum, smul_smul, mul_comm]

def recovery :
    (T.PhysicalBasis -> Environment) →ₗ[Complex]
      ((T.PhysicalBasis × (T.FirstRecord × T.SecondRecord)) -> Environment) :=
  model.secondStage.comp model.firstStage

def recovered
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Environment))
    (amplitude : T.LogicalBasis -> Complex) :=
  model.recovery (noise (model.encode amplitude))

def phaseRecordCoefficient (word : T.RestrictedWord) (record : T.SecondRecord) : Complex :=
  ∑ error, model.complementaryCoefficient word error * model.secondRecord error record

def residualEnvironment (environment : T.RestrictedWord -> T.BitError -> Environment)
    (record : T.FirstRecord × T.SecondRecord) : Environment :=
  ∑ word, ∑ error,
    (model.firstRecord error record.1 * model.phaseRecordCoefficient word record.2) •
      environment word error

def FactorizedRecoveryAt
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Environment))
    (environment : T.RestrictedWord -> T.BitError -> Environment) : Prop :=
  ∀ amplitude output,
    model.recovered noise amplitude output =
      model.encode amplitude output.1 • model.residualEnvironment environment output.2

theorem phase_recovery_on_restricted_word
    (expansion : model.ComplementaryBasisExpansionAt)
    (correction : model.SecondBasisCorrectionAt)
    (logical : T.LogicalBasis) (word : T.RestrictedWord) :
    model.secondRecovery.mulVec (model.restrictedWord logical word) =
      fun output => model.codeword logical output.1 * model.phaseRecordCoefficient word output.2 := by
  rw [expansion logical word]
  change model.secondRecovery.mulVecLin
    (∑ error, model.complementaryCoefficient word error • model.phaseDamagedWord logical error) = _
  rw [map_sum]
  simp only [map_smul]
  ext output
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
    correction logical, phaseRecordCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro error _
  ring

theorem second_stage_on_recorded_tensor
    (state : T.PhysicalBasis -> Complex) (record : T.FirstRecord -> Complex)
    (environment : Environment) :
    model.secondStage (fun input => (state input.1 * record input.2) • environment) =
      fun output =>
        (model.secondRecovery.mulVec state (output.1, output.2.2) * record output.2.1) •
          environment := by
  ext output
  simp only [secondStage, LinearMap.coe_mk, AddHom.coe_mk, liftMatrix,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.sum_smul, smul_smul]
  apply Finset.sum_congr rfl
  intro physical _
  rw [mul_assoc]

theorem recovery_on_error_component
    (first : model.FirstBasisCorrectionAt)
    (expansion : model.ComplementaryBasisExpansionAt)
    (second : model.SecondBasisCorrectionAt)
    (logical : T.LogicalBasis) (word : T.RestrictedWord) (error : T.BitError)
    (environment : Environment) :
    model.recovery (tensorVector (model.bitDamagedWord logical word error) environment) =
      fun output =>
        (model.codeword logical output.1 *
          (model.firstRecord error output.2.1 * model.phaseRecordCoefficient word output.2.2)) •
            environment := by
  change model.secondStage
    (liftMatrix model.firstRecovery (tensorVector (model.bitDamagedWord logical word error) environment)) = _
  rw [lifted_matrix_on_tensor, first logical word error]
  change model.secondStage
    (fun input => (model.restrictedWord logical word input.1 * model.firstRecord error input.2) •
      environment) = _
  rw [model.second_stage_on_recorded_tensor,
    model.phase_recovery_on_restricted_word expansion second]
  ext output
  congr 1
  ring

theorem recovered_basis_factors_with_same_environment
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Environment))
    (environment : T.RestrictedWord -> T.BitError -> Environment)
    (noiseExpansion : model.SupportedNoiseExpansionAt noise environment)
    (components : model.ComponentCalculationAt) (logical : T.LogicalBasis) :
    model.recovery (noise (model.codeword logical)) =
      fun output => model.codeword logical output.1 • model.residualEnvironment environment output.2 := by
  rw [noiseExpansion logical, map_sum]
  simp only [map_sum, model.recovery_on_error_component components.2.1 components.2.2.1 components.2.2.2]
  ext output
  simp [residualEnvironment, Finset.smul_sum, Finset.sum_apply, mul_smul]

/-- Both source proofs use the same environment factor for every logical
basis vector. Linearity then restores every complex superposition. -/
theorem component_calculations_restore_coherent_superpositions
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Environment))
    (environment : T.RestrictedWord -> T.BitError -> Environment)
    (noiseExpansion : model.SupportedNoiseExpansionAt noise environment)
    (components : model.ComponentCalculationAt) :
    model.FactorizedRecoveryAt noise environment := by
  intro amplitude output
  unfold recovered encode
  simp only [map_sum, map_smul,
    model.recovered_basis_factors_with_same_environment noise environment noiseExpansion components,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp [Finset.sum_smul, mul_smul]

/-- The same local recovery works when the logical input is entangled with
an untouched reference. It is not selected separately for each coefficient. -/
theorem factorized_recovery_preserves_reference_coherences
    {Reference : Type*}
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Environment))
    (environment : T.RestrictedWord -> T.BitError -> Environment)
    (factorized : model.FactorizedRecoveryAt noise environment)
    (amplitude : Reference -> T.LogicalBasis -> Complex) :
    ∀ reference output,
      model.recovered noise (amplitude reference) output =
        model.encode (amplitude reference) output.1 • model.residualEnvironment environment output.2 :=
  fun reference => factorized (amplitude reference)

section Normalization

variable {Hilbert : Type uQuantumEnvironment}
  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]

def encodingMatrix : Matrix T.PhysicalBasis T.LogicalBasis Complex :=
  fun physical logical => model.codeword logical physical

def PhysicalOperationsAt : Prop :=
  IsometricMatrixAt model.encodingMatrix ∧
    IsometricMatrixAt model.firstRecovery ∧ IsometricMatrixAt model.secondRecovery

def NoisePreservesNormAt
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert)) : Prop :=
  ∀ state, squaredNorm (noise state) = squaredNorm state

theorem encoding_preserves_norm (physical : model.PhysicalOperationsAt)
    (amplitude : T.LogicalBasis -> Complex) :
    squaredNorm (model.encode amplitude) = squaredNorm amplitude := by
  have encoding : model.encode amplitude = liftMatrix model.encodingMatrix amplitude := by
    ext output
    simp [encode, encodingMatrix, liftMatrix, mul_comm]
  rw [encoding]
  exact isometric_matrix_preserves_joint_norm _ physical.1 amplitude

theorem second_stage_preserves_norm (isometric : IsometricMatrixAt model.secondRecovery)
    (state : (T.PhysicalBasis × T.FirstRecord) -> Hilbert) :
    squaredNorm (model.secondStage state) = squaredNorm state := by
  have perRecord (record : T.FirstRecord) :=
    isometric_matrix_preserves_joint_norm model.secondRecovery isometric
      (fun physical => state (physical, record))
  simp only [squaredNorm, Fintype.sum_prod_type] at perRecord ⊢
  rw [Finset.sum_comm]
  calc
    _ = ∑ record, ∑ physical, ‖state (physical, record)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro record _
      exact perRecord record
    _ = _ := Finset.sum_comm

theorem recovery_preserves_joint_norm (physical : model.PhysicalOperationsAt)
    (state : T.PhysicalBasis -> Hilbert) :
    squaredNorm (model.recovery state) = squaredNorm state := by
  change squaredNorm (model.secondStage (model.firstStage state)) = _
  rw [model.second_stage_preserves_norm physical.2.2]
  exact isometric_matrix_preserves_joint_norm _ physical.2.1 state

theorem physical_recovery_preserves_input_norm
    (physical : model.PhysicalOperationsAt)
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (noiseIsometric : NoisePreservesNormAt noise)
    (amplitude : T.LogicalBasis -> Complex) :
    squaredNorm (model.recovered noise amplitude) = squaredNorm amplitude := by
  unfold recovered
  rw [model.recovery_preserves_joint_norm physical, noiseIsometric,
    model.encoding_preserves_norm physical]

/-- A normalized physical experiment and a state-independent environment
factor, not merely successful recovery of classical basis labels. -/
def NonvacuousCoherentRecoveryAt
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (amplitude : T.LogicalBasis -> Complex) : Prop :=
  model.PhysicalOperationsAt ∧ NoisePreservesNormAt noise ∧
    squaredNorm amplitude = 1 ∧ squaredNorm (model.encode amplitude) = 1 ∧
    squaredNorm (model.recovered noise amplitude) = 1 ∧
    squaredNorm (model.residualEnvironment environment) = 1 ∧
    model.FactorizedRecoveryAt noise environment ∧
    reducedDensity (model.recovered noise amplitude) = pureDensity (model.encode amplitude)

theorem physical_component_calculations_give_nonvacuous_coherent_recovery
    (physical : model.PhysicalOperationsAt)
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (noiseIsometric : NoisePreservesNormAt noise)
    (noiseExpansion : model.SupportedNoiseExpansionAt noise environment)
    (components : model.ComponentCalculationAt)
    (amplitude : T.LogicalBasis -> Complex) (normalized : squaredNorm amplitude = 1) :
    model.NonvacuousCoherentRecoveryAt noise environment amplitude := by
  have factorized := model.component_calculations_restore_coherent_superpositions
    noise environment noiseExpansion components
  have stateEquality : model.recovered noise amplitude =
      fun output => model.encode amplitude output.1 • model.residualEnvironment environment output.2 :=
    funext (factorized amplitude)
  have encodedNorm : squaredNorm (model.encode amplitude) = 1 :=
    (model.encoding_preserves_norm physical amplitude).trans normalized
  have outputNorm : squaredNorm (model.recovered noise amplitude) = 1 :=
    (model.physical_recovery_preserves_input_norm physical noise noiseIsometric amplitude).trans normalized
  have environmentNorm : squaredNorm (model.residualEnvironment environment) = 1 := by
    rw [stateEquality, product_state_norm, encodedNorm, one_mul] at outputNorm
    exact outputNorm
  refine ⟨physical, noiseIsometric, normalized, encodedNorm, outputNorm,
    environmentNorm, factorized, ?_⟩
  rw [stateEquality, product_state_reduced_density, environmentNorm]
  simp

theorem supported_binary_calculations_give_coherent_recovery
    (coordinates : SupportedCoordinates T) (binary : model.BinaryComponentsAt coordinates)
    (physical : model.PhysicalOperationsAt)
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (noiseIsometric : NoisePreservesNormAt (coordinates.coupling environment))
    (first : model.FirstBasisCorrectionAt)
    (complementary : model.ComplementaryBasisExpansionAt)
    (second : model.SecondBasisCorrectionAt)
    (amplitude : T.LogicalBasis -> Complex) (normalized : squaredNorm amplitude = 1) :
    model.NonvacuousCoherentRecoveryAt (coordinates.coupling environment) environment amplitude :=
  model.physical_component_calculations_give_nonvacuous_coherent_recovery physical
    (coordinates.coupling environment) environment noiseIsometric
    (model.binary_components_give_supported_noise_expansion coordinates binary environment)
    ⟨model.binary_components_give_codeword_partition coordinates binary,
      first, complementary, second⟩ amplitude normalized

/-- The reference is a separate tensor factor, untouched by encoding. -/
def encodeWithReference {Reference : Type*}
    (amplitude : Reference × T.LogicalBasis -> Complex) :
    Reference × T.PhysicalBasis -> Complex :=
  fun index => model.encode (fun logical => amplitude (index.1, logical)) index.2

/-- Apply the same noise and both recovery matrices to every reference component. -/
def recoverWithReference {Reference : Type*}
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (amplitude : Reference × T.LogicalBasis -> Complex) :
    ((Reference × T.PhysicalBasis) × (T.FirstRecord × T.SecondRecord)) -> Hilbert :=
  fun output => model.recovered noise (fun logical => amplitude (output.1.1, logical))
    (output.1.2, output.2)

theorem encoding_with_reference_preserves_norm
    {Reference : Type*} [Fintype Reference]
    (physical : model.PhysicalOperationsAt)
    (amplitude : Reference × T.LogicalBasis -> Complex) :
    squaredNorm (model.encodeWithReference amplitude) = squaredNorm amplitude := by
  simp only [squaredNorm, Fintype.sum_prod_type, encodeWithReference]
  apply Finset.sum_congr rfl
  intro reference _
  exact model.encoding_preserves_norm physical (fun logical => amplitude (reference, logical))

theorem recovery_with_reference_preserves_norm
    {Reference : Type*} [Fintype Reference]
    (physical : model.PhysicalOperationsAt)
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (noiseIsometric : NoisePreservesNormAt noise)
    (amplitude : Reference × T.LogicalBasis -> Complex) :
    squaredNorm (model.recoverWithReference noise amplitude) = squaredNorm amplitude := by
  simp only [squaredNorm, Fintype.sum_prod_type, recoverWithReference]
  apply Finset.sum_congr rfl
  intro reference _
  simpa only [squaredNorm, Fintype.sum_prod_type] using
    model.physical_recovery_preserves_input_norm physical noise noiseIsometric
      (fun logical => amplitude (reference, logical))

theorem recovery_with_reference_factors_same_environment
    {Reference : Type*}
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (factorized : model.FactorizedRecoveryAt noise environment)
    (amplitude : Reference × T.LogicalBasis -> Complex) :
    model.recoverWithReference noise amplitude =
      fun output => model.encodeWithReference amplitude output.1 •
        model.residualEnvironment environment output.2 := by
  funext output
  exact factorized (fun logical => amplitude (output.1.1, logical)) (output.1.2, output.2)

/-- Partial trace keeps off-diagonal reference coherences, not just each local state. -/
theorem recovery_with_reference_restores_joint_density
    {Reference : Type*}
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (factorized : model.FactorizedRecoveryAt noise environment)
    (environmentNormalized : squaredNorm (model.residualEnvironment environment) = 1)
    (amplitude : Reference × T.LogicalBasis -> Complex) :
    reducedDensity (model.recoverWithReference noise amplitude) =
      pureDensity (model.encodeWithReference amplitude) := by
  rw [model.recovery_with_reference_factors_same_environment noise environment factorized,
    product_state_reduced_density, environmentNormalized]
  simp

/-- Direct physical outputs for a normalized joint input and one fixed recovery. -/
def NonvacuousReferenceRecoveryAt
    {Reference : Type*} [Fintype Reference]
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (amplitude : Reference × T.LogicalBasis -> Complex) : Prop :=
  model.PhysicalOperationsAt ∧ NoisePreservesNormAt noise ∧
    squaredNorm amplitude = 1 ∧ squaredNorm (model.encodeWithReference amplitude) = 1 ∧
    squaredNorm (model.recoverWithReference noise amplitude) = 1 ∧
    squaredNorm (model.residualEnvironment environment) = 1 ∧
    (model.recoverWithReference noise amplitude = fun output =>
      model.encodeWithReference amplitude output.1 • model.residualEnvironment environment output.2) ∧
    reducedDensity (model.recoverWithReference noise amplitude) =
      pureDensity (model.encodeWithReference amplitude) ∧
    FiniteQuantumState.IsDensity (reducedDensity (model.recoverWithReference noise amplitude))

theorem coherent_recovery_establishes_reference_recovery
    {Reference : Type*} [Fintype Reference]
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (physical : model.PhysicalOperationsAt) (noiseIsometric : NoisePreservesNormAt noise)
    (factorized : model.FactorizedRecoveryAt noise environment)
    (environmentNormalized : squaredNorm (model.residualEnvironment environment) = 1)
    (amplitude : Reference × T.LogicalBasis -> Complex) (normalized : squaredNorm amplitude = 1) :
    model.NonvacuousReferenceRecoveryAt noise environment amplitude := by
  have encodedNorm := (model.encoding_with_reference_preserves_norm physical amplitude).trans normalized
  have recoveredNorm :=
    (model.recovery_with_reference_preserves_norm physical noise noiseIsometric amplitude).trans normalized
  have jointDensity := model.recovery_with_reference_restores_joint_density
    noise environment factorized environmentNormalized amplitude
  refine ⟨physical, noiseIsometric, normalized, encodedNorm, recoveredNorm,
    environmentNormalized,
    model.recovery_with_reference_factors_same_environment noise environment factorized amplitude,
    jointDensity, ?_⟩
  rw [jointDensity]
  exact pure_density_is_density _ encodedNorm

theorem reference_recovery_preserves_separability
    {Reference : Type*} [Fintype Reference]
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (amplitude : Reference × T.LogicalBasis -> Complex)
    (recovery : model.NonvacuousReferenceRecoveryAt noise environment amplitude) :
    FiniteQuantumState.Separable (reducedDensity (model.recoverWithReference noise amplitude)) ↔
      FiniteQuantumState.Separable (pureDensity (model.encodeWithReference amplitude)) := by
  rcases recovery with ⟨_, _, _, _, _, _, _, density, _⟩
  rw [density]

theorem reference_recovery_preserves_all_joint_expectations
    {Reference : Type*} [Fintype Reference]
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (amplitude : Reference × T.LogicalBasis -> Complex)
    (recovery : model.NonvacuousReferenceRecoveryAt noise environment amplitude)
    (observable : FiniteQuantumState.Operator (Reference × T.PhysicalBasis)) :
    FiniteQuantumState.expectation
        (reducedDensity (model.recoverWithReference noise amplitude)) observable =
      FiniteQuantumState.expectation
        (pureDensity (model.encodeWithReference amplitude)) observable := by
  rcases recovery with ⟨_, _, _, _, _, _, _, density, _⟩
  rw [density]

/-- The parent is the actual normalized recovery output, including records and
the noise environment. Its reference-code reduction is computed by partial trace. -/
def referenceEntanglementContext
    {Reference : Type*} [Fintype Reference] [DecidableEq Reference]
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (amplitude : Reference × T.LogicalBasis -> Complex)
    (testVector : Reference × T.PhysicalBasis -> Complex) :
    BipartiteEntanglementContext
      (((Reference × T.PhysicalBasis) × (T.FirstRecord × T.SecondRecord)) -> Hilbert)
      (((Reference × T.PhysicalBasis) × (T.FirstRecord × T.SecondRecord)) -> Hilbert)
      (FiniteQuantumState.Operator (Reference × T.PhysicalBasis))
      FiniteQuantumState.PairRole Unit where
  selectedDescription := model.recoverWithReference noise amplitude
  selectedParentState := model.recoverWithReference noise amplitude
  selectedJointState := reducedDensity (model.recoverWithReference noise amplitude)
  selectedFirstSubsystem := .first
  selectedSecondSubsystem := .second
  selectedRegime := ()
  validity := { validAt := fun state _ => squaredNorm state = 1 }
  parentStatePreparedAt := fun state description _ => state = description ∧ squaredNorm state = 1
  jointStateReducedFromAt := fun joint state firstRole secondRole _ =>
    firstRole = .first ∧ secondRole = .second ∧ joint = reducedDensity state
  separableAt := fun joint firstRole secondRole _ =>
    firstRole = .first ∧ secondRole = .second ∧ FiniteQuantumState.Separable joint
  classicallyCorrelatedAt := fun joint firstRole secondRole _ =>
    firstRole = .first ∧ secondRole = .second ∧ FiniteQuantumState.BasisClassicallyCorrelated joint
  jointStatePureAt := fun joint _ => FiniteQuantumState.IsPure joint
  witnessCalibrationAt := fun _ firstRole secondRole _ =>
    firstRole = .first ∧ secondRole = .second ∧
      ∀ joint, FiniteQuantumState.Separable joint ->
        FiniteQuantumState.pptWitness testVector joint ≤ 0
  witnessValue := FiniteQuantumState.pptWitness testVector
  firstMarginalEntropy := fun joint =>
    FiniteQuantumState.vonNeumannEntropy (FiniteQuantumState.partialTraceRight joint)

def NonvacuousEntanglementPreservingRecoveryAt
    {Reference : Type*} [Fintype Reference] [DecidableEq Reference]
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (amplitude : Reference × T.LogicalBasis -> Complex)
    (testVector : Reference × T.PhysicalBasis -> Complex) : Prop :=
  model.NonvacuousReferenceRecoveryAt noise environment amplitude ∧
    (model.referenceEntanglementContext noise amplitude testVector).selectedModel.NonvacuousBipartiteEntanglementAt

theorem reference_recovery_preserves_calibrated_entanglement
    {Reference : Type*} [Fintype Reference] [DecidableEq Reference]
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (amplitude : Reference × T.LogicalBasis -> Complex)
    (testVector : Reference × T.PhysicalBasis -> Complex)
    (recovery : model.NonvacuousReferenceRecoveryAt noise environment amplitude)
    (positive : 0 < FiniteQuantumState.pptWitness testVector
      (pureDensity (model.encodeWithReference amplitude))) :
    model.NonvacuousEntanglementPreservingRecoveryAt noise environment amplitude testVector := by
  refine ⟨recovery, ?_⟩
  rcases recovery with ⟨_, _, _, _, outputNorm, _, _, density, _⟩
  let context := model.referenceEntanglementContext noise amplitude testVector
  have established : context.EstablishedBipartiteEntanglementAt context.selectedModel := by
    apply BipartiteEntanglementContext.applicable_witness_route_establishes_bipartite_entanglement
    refine ⟨rfl, ⟨outputNorm, ⟨rfl, outputNorm⟩, ?_, ⟨rfl, rfl, rfl⟩⟩,
      ?_, ⟨⟨rfl, rfl, ?_⟩, ?_⟩⟩
    · change FiniteQuantumState.PairRole.first ≠ FiniteQuantumState.PairRole.second
      decide
    · change 0 < FiniteQuantumState.pptWitness testVector
        (reducedDensity (model.recoverWithReference noise amplitude))
      rw [density]
      exact positive
    · intro joint separable
      exact FiniteQuantumState.separable_pptWitness_nonpositive testVector separable
    · intro separable
      exact FiniteQuantumState.separable_pptWitness_nonpositive testVector separable.2.2
  exact context.established_entanglement_exhibits_nonvacuous_bipartite_state established

theorem entanglement_preserving_recovery_retains_child_result
    {Reference : Type*} [Fintype Reference] [DecidableEq Reference]
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (amplitude : Reference × T.LogicalBasis -> Complex)
    (testVector : Reference × T.PhysicalBasis -> Complex)
    (recovery : model.NonvacuousEntanglementPreservingRecoveryAt noise environment amplitude testVector) :
    (model.referenceEntanglementContext noise amplitude testVector).selectedModel.NonvacuousBipartiteEntanglementAt :=
  recovery.2

theorem entanglement_preserving_recovery_retains_nonseparable_joint_density
    {Reference : Type*} [Fintype Reference] [DecidableEq Reference]
    (noise : (T.PhysicalBasis -> Complex) →ₗ[Complex] (T.PhysicalBasis -> Hilbert))
    (environment : T.RestrictedWord -> T.BitError -> Hilbert)
    (amplitude : Reference × T.LogicalBasis -> Complex)
    (testVector : Reference × T.PhysicalBasis -> Complex)
    (recovery : model.NonvacuousEntanglementPreservingRecoveryAt noise environment amplitude testVector) :
    ¬FiniteQuantumState.Separable (reducedDensity (model.recoverWithReference noise amplitude)) := by
  have child := model.entanglement_preserving_recovery_retains_child_result
    noise environment amplitude testVector recovery
  intro separable
  exact child.2.2 ⟨rfl, rfl, separable⟩

end Normalization

end Model

/-- A selected physical input, with the encoding and recovery data independent
of the environment response. All fields are data, not recovery conclusions. -/
structure Experiment (T : Indices) (Hilbert : Type uQuantumEnvironment) where
  model : Model T
  coordinates : SupportedCoordinates T
  logicalQubits : Nat
  logicalWords : T.LogicalBasis ≃ BinaryWord logicalQubits
  environment : T.RestrictedWord -> T.BitError -> Hilbert
  amplitude : T.LogicalBasis -> Complex

namespace Experiment

variable {T : Indices} {Hilbert : Type uQuantumEnvironment}
  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
  (experiment : Experiment T Hilbert)

def noise := experiment.coordinates.coupling experiment.environment

/-- Primitive, source-calculated component equations plus physical
normalization. Neither final state restoration nor decoupling is an input. -/
def ComponentInputAt : Prop :=
  experiment.model.BinaryComponentsAt experiment.coordinates ∧
    experiment.model.PhysicalOperationsAt ∧ Model.NoisePreservesNormAt experiment.noise ∧
    squaredNorm experiment.amplitude = 1 ∧ experiment.model.FirstBasisCorrectionAt ∧
    experiment.model.ComplementaryBasisExpansionAt ∧ experiment.model.SecondBasisCorrectionAt

def EstablishedCoherentRecoveryAt : Prop :=
  experiment.model.BinaryComponentsAt experiment.coordinates ∧
    experiment.model.NonvacuousCoherentRecoveryAt experiment.noise
      experiment.environment experiment.amplitude

theorem component_inputs_establish_coherent_recovery
    (inputs : experiment.ComponentInputAt) : experiment.EstablishedCoherentRecoveryAt := by
  rcases inputs with ⟨binary, physical, noiseIsometric, normalized, first, complementary, second⟩
  exact ⟨binary, experiment.model.supported_binary_calculations_give_coherent_recovery
    experiment.coordinates binary physical experiment.environment noiseIsometric
      first complementary second experiment.amplitude normalized⟩

theorem coherent_recovery_restores_density
    (recovery : experiment.EstablishedCoherentRecoveryAt) :
    reducedDensity (experiment.model.recovered experiment.noise experiment.amplitude) =
      pureDensity (experiment.model.encode experiment.amplitude) :=
  recovery.2.2.2.2.2.2.2.2

theorem coherent_recovery_has_normalized_state_independent_environment
    (recovery : experiment.EstablishedCoherentRecoveryAt) :
    squaredNorm (experiment.model.residualEnvironment experiment.environment) = 1 ∧
      experiment.model.FactorizedRecoveryAt experiment.noise experiment.environment :=
  ⟨recovery.2.2.2.2.2.2.1, recovery.2.2.2.2.2.2.2.1⟩

theorem coherent_recovery_restores_every_reference_input
    {Reference : Type*} [Fintype Reference]
    (recovery : experiment.EstablishedCoherentRecoveryAt)
    (amplitude : Reference × T.LogicalBasis -> Complex)
    (normalized : squaredNorm amplitude = 1) :
    experiment.model.NonvacuousReferenceRecoveryAt experiment.noise experiment.environment amplitude := by
  rcases recovery.2 with ⟨physical, noiseIsometric, _, _, _, environmentNorm, factorized, _⟩
  exact experiment.model.coherent_recovery_establishes_reference_recovery
    experiment.noise experiment.environment physical noiseIsometric factorized environmentNorm
    amplitude normalized

theorem coherent_recovery_preserves_calibrated_reference_entanglement
    {Reference : Type*} [Fintype Reference] [DecidableEq Reference]
    (recovery : experiment.EstablishedCoherentRecoveryAt)
    (amplitude : Reference × T.LogicalBasis -> Complex)
    (normalized : squaredNorm amplitude = 1)
    (testVector : Reference × T.PhysicalBasis -> Complex)
    (positive : 0 < FiniteQuantumState.pptWitness testVector
      (pureDensity (experiment.model.encodeWithReference amplitude))) :
    experiment.model.NonvacuousEntanglementPreservingRecoveryAt
      experiment.noise experiment.environment amplitude testVector :=
  experiment.model.reference_recovery_preserves_calibrated_entanglement
    experiment.noise experiment.environment amplitude testVector
    (experiment.coherent_recovery_restores_every_reference_input recovery amplitude normalized)
    positive

end Experiment

namespace Countermodels

abbrev Qubit := Fin 2

def basisState (basis : Qubit) : Qubit -> Complex :=
  fun coordinate => if coordinate = basis then 1 else 0

def coherentState : Qubit -> Complex := ![3 / 5, 4 / 5]

/-- A reversible basis-recording interaction, followed by tracing the record. -/
def basisRecording : Matrix (Qubit × Qubit) Qubit Complex :=
  fun output input => if output.1 = input ∧ output.2 = input then 1 else 0

/-- A relative phase error with the apparatus always in the same state. -/
def phaseError : Matrix (Qubit × Qubit) Qubit Complex :=
  fun output input =>
    if output.1 = input ∧ output.2 = 0 then (if input = 0 then 1 else -1) else 0

def BasisDensitiesRestoredAt (operator : Matrix (Qubit × Qubit) Qubit Complex) : Prop :=
  ∀ basis, reducedDensity (liftMatrix operator (basisState basis)) = pureDensity (basisState basis)

def SelectedCoherenceRestoredAt (operator : Matrix (Qubit × Qubit) Qubit Complex) : Prop :=
  reducedDensity (liftMatrix operator coherentState) = pureDensity coherentState

def recordProbability (state : (Qubit × Qubit) -> Complex) (record : Qubit) : Real :=
  ∑ physical, ‖state (physical, record)‖ ^ 2

def StateIndependentRecordProbabilitiesAt
    (operator : Matrix (Qubit × Qubit) Qubit Complex) : Prop :=
  ∀ state, squaredNorm state = 1 ->
    ∀ record, recordProbability (liftMatrix operator state) record = if record = 0 then 1 else 0

def CommonEnvironmentFactorAt (operator : Matrix (Qubit × Qubit) Qubit Complex) : Prop :=
  ∃ environment : Qubit -> Complex,
    ∀ state output, liftMatrix operator state output = state output.1 * environment output.2

theorem coherent_state_normalized : squaredNorm coherentState = 1 := by
  norm_num [squaredNorm, Fin.sum_univ_two, coherentState, Complex.sq_norm, Complex.normSq_apply]

theorem basis_recording_isometric : IsometricMatrixAt basisRecording := by
  unfold IsometricMatrixAt
  ext first second
  fin_cases first <;> fin_cases second <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, basisRecording]

theorem phase_error_isometric : IsometricMatrixAt phaseError := by
  unfold IsometricMatrixAt
  ext first second
  fin_cases first <;> fin_cases second <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, phaseError]

theorem basis_recording_output (state : Qubit -> Complex) (output : Qubit × Qubit) :
    liftMatrix basisRecording state output = if output.1 = output.2 then state output.1 else 0 := by
  rcases output with ⟨physical, record⟩
  fin_cases physical <;> fin_cases record <;>
    simp [liftMatrix, basisRecording, Fin.sum_univ_two]

theorem phase_error_output (state : Qubit -> Complex) (output : Qubit × Qubit) :
    liftMatrix phaseError state output =
      if output.2 = 0 then (if output.1 = 0 then state output.1 else -state output.1) else 0 := by
  rcases output with ⟨physical, record⟩
  fin_cases physical <;> fin_cases record <;>
    simp [liftMatrix, phaseError, Fin.sum_univ_two]

theorem basis_recording_restores_basis_densities : BasisDensitiesRestoredAt basisRecording := by
  intro basis
  ext row column
  fin_cases basis <;> fin_cases row <;> fin_cases column <;>
    norm_num [reducedDensity, pureDensity, basis_recording_output, basisState, Fin.sum_univ_two]

theorem phase_error_restores_basis_densities : BasisDensitiesRestoredAt phaseError := by
  intro basis
  ext row column
  fin_cases basis <;> fin_cases row <;> fin_cases column <;>
    norm_num [reducedDensity, pureDensity, phase_error_output, basisState, Fin.sum_univ_two]

theorem phase_error_has_state_independent_record_probabilities :
    StateIndependentRecordProbabilitiesAt phaseError := by
  intro state normalized record
  fin_cases record
  · simpa [recordProbability, phase_error_output, squaredNorm, Fin.sum_univ_two] using normalized
  · simp [recordProbability, phase_error_output]

theorem basis_recording_destroys_selected_coherence : ¬ SelectedCoherenceRestoredAt basisRecording := by
  intro restored
  have entry := congrArg (fun density : Matrix Qubit Qubit Complex => density 0 1) restored
  norm_num [reducedDensity, pureDensity, basis_recording_output, coherentState,
    Fin.sum_univ_two] at entry

theorem phase_error_reverses_selected_coherence : ¬ SelectedCoherenceRestoredAt phaseError := by
  intro restored
  have entry := congrArg (fun density : Matrix Qubit Qubit Complex => density 0 1) restored
  norm_num [reducedDensity, pureDensity, phase_error_output, coherentState,
    Fin.sum_univ_two] at entry
  norm_num [map_ofNat] at entry

theorem basis_recording_has_no_common_environment_factor : ¬ CommonEnvironmentFactorAt basisRecording := by
  rintro ⟨environment, factorized⟩
  have zeroInput := factorized (basisState 0) (0, 0)
  have oneInput := factorized (basisState 1) (1, 0)
  norm_num [basis_recording_output, basisState] at zeroInput oneInput
  exact zero_ne_one (oneInput.trans zeroInput.symm)

theorem normalized_basis_recovery_does_not_restore_coherence :
    (IsometricMatrixAt basisRecording ∧ squaredNorm coherentState = 1 ∧
      squaredNorm (liftMatrix basisRecording coherentState) = 1 ∧
      BasisDensitiesRestoredAt basisRecording) ∧
      ¬ SelectedCoherenceRestoredAt basisRecording := by
  refine ⟨⟨basis_recording_isometric, coherent_state_normalized, ?_,
    basis_recording_restores_basis_densities⟩, basis_recording_destroys_selected_coherence⟩
  exact (isometric_matrix_preserves_joint_norm _ basis_recording_isometric _).trans
    coherent_state_normalized

theorem identical_record_probabilities_do_not_restore_coherence :
    (IsometricMatrixAt phaseError ∧ squaredNorm coherentState = 1 ∧
      squaredNorm (liftMatrix phaseError coherentState) = 1 ∧
      BasisDensitiesRestoredAt phaseError ∧ StateIndependentRecordProbabilitiesAt phaseError) ∧
      ¬ SelectedCoherenceRestoredAt phaseError := by
  refine ⟨⟨phase_error_isometric, coherent_state_normalized, ?_,
    phase_error_restores_basis_densities, phase_error_has_state_independent_record_probabilities⟩,
    phase_error_reverses_selected_coherence⟩
  exact (isometric_matrix_preserves_joint_norm _ phase_error_isometric _).trans
    coherent_state_normalized

def recordedReferenceVector (output : (Qubit × Qubit) × Qubit) : Complex :=
  liftMatrix basisRecording
    (fun physical => FiniteQuantumState.bellPairVector (output.1.1, physical))
    (output.1.2, output.2)

def recordedReferenceParent : FiniteQuantumState.Operator ((Qubit × Qubit) × Qubit) :=
  (1 / 2 : Real) • FiniteQuantumState.outer recordedReferenceVector

def recordedReferencePair : FiniteQuantumState.Operator (Qubit × Qubit) :=
  FiniteQuantumState.partialTraceRight recordedReferenceParent

theorem recorded_reference_parent_is_density :
    FiniteQuantumState.IsDensity recordedReferenceParent := by
  apply FiniteQuantumState.scaled_outer_isDensity _ _ (by norm_num)
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, recordedReferenceVector,
    basis_recording_output, FiniteQuantumState.bellPairVector,
    FiniteQuantumState.tensorKet, FiniteQuantumState.ketZero, FiniteQuantumState.ketOne,
    Complex.normSq_apply]

theorem recorded_reference_pair_is_classical :
    recordedReferencePair = FiniteQuantumState.classicalPair := by
  ext row column
  rcases row with ⟨first, second⟩
  rcases column with ⟨third, fourth⟩
  fin_cases first <;> fin_cases second <;> fin_cases third <;> fin_cases fourth <;>
    norm_num [recordedReferencePair, recordedReferenceParent,
      FiniteQuantumState.partialTraceRight, FiniteQuantumState.outer,
      Matrix.vecMulVec,
      recordedReferenceVector, basis_recording_output, Fin.sum_univ_two,
      FiniteQuantumState.bellPairVector, FiniteQuantumState.tensorKet,
      FiniteQuantumState.ketZero, FiniteQuantumState.ketOne,
      FiniteQuantumState.classicalPair_eq_diagonal, FiniteQuantumState.classicalPairWeights,
      Matrix.diagonal_apply, Complex.real_smul]

theorem basis_recording_keeps_both_reference_marginals :
    FiniteQuantumState.partialTraceRight recordedReferencePair =
        FiniteQuantumState.partialTraceRight FiniteQuantumState.bellPair ∧
      FiniteQuantumState.partialTraceLeft recordedReferencePair =
        FiniteQuantumState.partialTraceLeft FiniteQuantumState.bellPair := by
  rw [recorded_reference_pair_is_classical]
  exact ⟨FiniteQuantumState.classicalPair_marginals.1.trans
    FiniteQuantumState.bellPair_marginals.1.symm,
    FiniteQuantumState.classicalPair_marginals.2.trans
    FiniteQuantumState.bellPair_marginals.2.symm⟩

def BasisDensityAndLocalMarginalChecksAt : Prop :=
  IsometricMatrixAt basisRecording ∧ BasisDensitiesRestoredAt basisRecording ∧
    FiniteQuantumState.IsDensity FiniteQuantumState.bellPair ∧
    ¬FiniteQuantumState.Separable FiniteQuantumState.bellPair ∧
    FiniteQuantumState.IsDensity recordedReferenceParent ∧
    FiniteQuantumState.partialTraceRight recordedReferencePair =
      FiniteQuantumState.partialTraceRight FiniteQuantumState.bellPair ∧
    FiniteQuantumState.partialTraceLeft recordedReferencePair =
      FiniteQuantumState.partialTraceLeft FiniteQuantumState.bellPair

theorem basis_density_and_local_marginals_do_not_preserve_reference_entanglement :
    BasisDensityAndLocalMarginalChecksAt ∧
      ¬(¬FiniteQuantumState.Separable recordedReferencePair) := by
  refine ⟨⟨basis_recording_isometric, basis_recording_restores_basis_densities,
    FiniteQuantumState.bellPair_isDensity, FiniteQuantumState.bellPair_not_separable,
    recorded_reference_parent_is_density, basis_recording_keeps_both_reference_marginals⟩, ?_⟩
  intro nonseparable
  apply nonseparable
  rw [recorded_reference_pair_is_classical]
  exact FiniteQuantumState.classicalPair_separable

open scoped Kronecker in
def decoupledReferenceParent : FiniteQuantumState.Operator ((Qubit × Qubit) × Qubit) :=
  FiniteQuantumState.bellPair ⊗ₖ FiniteQuantumState.zeroState

theorem decoupled_reference_parent_has_the_entangled_pair :
    FiniteQuantumState.partialTraceRight decoupledReferenceParent =
      FiniteQuantumState.bellPair := by
  rw [decoupledReferenceParent, FiniteQuantumState.partialTraceRight_product,
    FiniteQuantumState.zeroState_isDensity.2]
  simp

open scoped Kronecker in
def NoiseEnvironmentDecoupledAt : Prop :=
  FiniteQuantumState.IsDensity decoupledReferenceParent ∧
    decoupledReferenceParent = FiniteQuantumState.bellPair ⊗ₖ FiniteQuantumState.zeroState

theorem environment_decoupling_does_not_erase_reference_entanglement :
    NoiseEnvironmentDecoupledAt ∧
      ¬FiniteQuantumState.Separable (FiniteQuantumState.partialTraceRight decoupledReferenceParent) := by
  refine ⟨⟨FiniteQuantumState.product_isDensity FiniteQuantumState.bellPair_isDensity
    FiniteQuantumState.zeroState_isDensity, rfl⟩, ?_⟩
  rw [decoupled_reference_parent_has_the_entangled_pair]
  exact FiniteQuantumState.bellPair_not_separable

end Countermodels
end
end CoherentQuantumRecovery

/--
Physical data selected by one exact-recovery calculation. Besides the twelve
selected indices, the model retains all fifteen proposition-valued relation
families used by the shared route. No field stores a proof of encoding,
syndrome extraction, recovery, restoration, or environmental decoupling.
-/
structure ExactQuantumErrorRecoveryModel
    (Description : Type uDescription)
    (Code : Type uCode)
    (LogicalState : Type uLogicalState)
    (EncodedState : Type uEncodedState)
    (ErrorFamily : Type uErrorFamily)
    (Error : Type uError)
    (Syndrome : Type uSyndrome)
    (Recovery : Type uRecovery)
    (Environment : Type uEnvironment)
    (Regime : Type uRegime) where
  description : Description
  code : Code
  logicalState : LogicalState
  encodedState : EncodedState
  errorFamily : ErrorFamily
  error : Error
  amplitudeSyndrome : Syndrome
  phaseSyndrome : Syndrome
  amplitudeRecovery : Recovery
  phaseRecovery : Recovery
  environment : Environment
  regime : Regime
  descriptionValidAt : Description → Regime → Prop
  codeSelectedAt : Code → Regime → Prop
  arbitraryLogicalStateAt : LogicalState → Regime → Prop
  encodesAt :
    Code → LogicalState → EncodedState → Regime → Prop
  errorBelongsToFamilyAt :
    Error → ErrorFamily → Regime → Prop
  errorActsWithEnvironmentAt :
    Error → EncodedState → Environment → Regime → Prop
  amplitudeSyndromeIdentifiesCorrectablePartAt :
    Syndrome → Error → Code → Regime → Prop
  amplitudeSyndromeRevealsLogicalStateAt :
    Syndrome → LogicalState → Regime → Prop
  amplitudeRecoveryRemovesIdentifiedPartAt :
    Recovery → Syndrome → Error → EncodedState → Regime → Prop
  phaseSyndromeIdentifiesCorrectablePartAt :
    Syndrome → Error → Code → Regime → Prop
  phaseSyndromeRevealsLogicalStateAt :
    Syndrome → LogicalState → Regime → Prop
  phaseRecoveryRemovesIdentifiedPartAt :
    Recovery → Syndrome → Error → EncodedState → Regime → Prop
  twoBasisRecoveryReducesArbitraryErrorAt :
    Recovery → Recovery → Error → EncodedState → Regime → Prop
  encodedStateRestoredAt :
    Recovery → Recovery → Error → EncodedState → Regime → Prop
  recoveredSystemIndependentOfEnvironmentAt :
    Recovery → Recovery → Error → EncodedState → Environment → Regime → Prop

/-- The code and complementary syndrome channels acting as one component. -/
structure TwoBasisRecoveryComponent
    (Code : Type uCode) (Syndrome : Type uSyndrome) where
  code : Code
  amplitudeSyndrome : Syndrome
  phaseSyndrome : Syndrome

/-- The two recovery operations acting on one supported error episode. -/
structure SupportedErrorRecoveryActivity
    (Recovery : Type uRecovery) (ErrorFamily : Type uErrorFamily)
    (Error : Type uError)
    (EncodedState : Type uEncodedState)
    (Environment : Type uEnvironment) where
  amplitudeRecovery : Recovery
  phaseRecovery : Recovery
  errorFamily : ErrorFamily
  error : Error
  encodedState : EncodedState
  environment : Environment

/-!
The source-sensitive activity retains the shared supported-error recovery
activity together with one typed paper-local derivation and an independent
proposition saying whether that derivation obtains. It stores no proof of
syndrome extraction, correction, restoration, or environmental decoupling.
-/
structure SupportedErrorRecoveryDerivationSourceActivity
    (Recovery : Type uRecovery) (ErrorFamily : Type uErrorFamily)
    (Error : Type uError) (EncodedState : Type uEncodedState)
    (Environment : Type uEnvironment) (Derivation : Type uDerivation) where
  recoveryActivity :
    SupportedErrorRecoveryActivity
      Recovery ErrorFamily Error EncodedState Environment
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The encoded logical-state organization retained by the recovery route. -/
structure EncodedRecoveryOrganization
    (Description : Type uDescription) (Code : Type uCode)
    (LogicalState : Type uLogicalState)
    (EncodedState : Type uEncodedState) where
  description : Description
  code : Code
  logicalState : LogicalState
  encodedState : EncodedState

/-- The restored encoded state together with its separated environment. -/
structure ExactRecoveryPhenomenon
    (Error : Type uError) (EncodedState : Type uEncodedState)
    (Environment : Type uEnvironment) where
  error : Error
  encodedState : EncodedState
  environment : Environment

namespace ExactQuantumErrorRecoveryModel

variable
  {Description : Type uDescription}
  {Code : Type uCode}
  {LogicalState : Type uLogicalState}
  {EncodedState : Type uEncodedState}
  {ErrorFamily : Type uErrorFamily}
  {Error : Type uError}
  {Syndrome : Type uSyndrome}
  {Recovery : Type uRecovery}
  {Environment : Type uEnvironment}
  {Regime : Type uRegime}

/-- Direct output of the nonrevealing amplitude-syndrome recovery stage. -/
def NonrevealingAmplitudeRecoveryAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  model.amplitudeSyndromeIdentifiesCorrectablePartAt
      model.amplitudeSyndrome model.error model.code model.regime ∧
    ¬model.amplitudeSyndromeRevealsLogicalStateAt
      model.amplitudeSyndrome model.logicalState model.regime ∧
      model.amplitudeRecoveryRemovesIdentifiedPartAt
        model.amplitudeRecovery model.amplitudeSyndrome model.error
          model.encodedState model.regime

/-- Direct output of the complementary phase-syndrome recovery stage. -/
def NonrevealingPhaseRecoveryAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  model.phaseSyndromeIdentifiesCorrectablePartAt
      model.phaseSyndrome model.error model.code model.regime ∧
    ¬model.phaseSyndromeRevealsLogicalStateAt
      model.phaseSyndrome model.logicalState model.regime ∧
      model.phaseRecoveryRemovesIdentifiedPartAt
        model.phaseRecovery model.phaseSyndrome model.error
          model.encodedState model.regime

/-- Direct output that the two recovery stages reduce the supported error. -/
def ArbitraryErrorReducedByTwoBasisAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  model.twoBasisRecoveryReducesArbitraryErrorAt
    model.amplitudeRecovery model.phaseRecovery model.error
      model.encodedState model.regime

/--
The model-native stopping point of exact recovery. It requires every physical
relation used by the selected route directly at one model, including both
nonrevealing syndrome stages, restoration, and environmental decoupling.
It does not assert rates, noisy fault tolerance, or asymptotic existence.
-/
def NonvacuousExactQuantumErrorRecoveryAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.codeSelectedAt model.code model.regime ∧
      model.arbitraryLogicalStateAt model.logicalState model.regime ∧
        model.encodesAt
            model.code model.logicalState model.encodedState model.regime ∧
          model.errorBelongsToFamilyAt
              model.error model.errorFamily model.regime ∧
            model.errorActsWithEnvironmentAt
                model.error model.encodedState model.environment model.regime ∧
              model.amplitudeSyndromeIdentifiesCorrectablePartAt
                  model.amplitudeSyndrome model.error model.code model.regime ∧
                ¬model.amplitudeSyndromeRevealsLogicalStateAt
                    model.amplitudeSyndrome model.logicalState model.regime ∧
                  model.amplitudeRecoveryRemovesIdentifiedPartAt
                      model.amplitudeRecovery model.amplitudeSyndrome
                        model.error model.encodedState model.regime ∧
                    model.phaseSyndromeIdentifiesCorrectablePartAt
                        model.phaseSyndrome model.error model.code
                          model.regime ∧
                      ¬model.phaseSyndromeRevealsLogicalStateAt
                          model.phaseSyndrome model.logicalState model.regime ∧
                        model.phaseRecoveryRemovesIdentifiedPartAt
                            model.phaseRecovery model.phaseSyndrome
                              model.error model.encodedState model.regime ∧
                          model.twoBasisRecoveryReducesArbitraryErrorAt
                              model.amplitudeRecovery model.phaseRecovery
                                model.error model.encodedState model.regime ∧
                            model.encodedStateRestoredAt
                                model.amplitudeRecovery model.phaseRecovery
                                  model.error model.encodedState model.regime ∧
                              model.recoveredSystemIndependentOfEnvironmentAt
                                model.amplitudeRecovery model.phaseRecovery
                                  model.error model.encodedState
                                    model.environment model.regime

/-- The selected code-and-syndrome component. -/
def selectedTwoBasisRecoveryComponent
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) :
    TwoBasisRecoveryComponent Code Syndrome where
  code := model.code
  amplitudeSyndrome := model.amplitudeSyndrome
  phaseSyndrome := model.phaseSyndrome

/-- The supported error activity selected by the model. -/
def selectedSupportedErrorRecoveryActivity
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) :
    SupportedErrorRecoveryActivity
      Recovery ErrorFamily Error EncodedState Environment where
  amplitudeRecovery := model.amplitudeRecovery
  phaseRecovery := model.phaseRecovery
  errorFamily := model.errorFamily
  error := model.error
  encodedState := model.encodedState
  environment := model.environment

/-- The selected recovery activity with one paper-local derivation. -/
def selectedSupportedErrorRecoveryDerivationSourceActivity
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    SupportedErrorRecoveryDerivationSourceActivity
      Recovery ErrorFamily Error EncodedState Environment Derivation where
  recoveryActivity := model.selectedSupportedErrorRecoveryActivity
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The encoded organization selected by the model. -/
def selectedEncodedRecoveryOrganization
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) :
    EncodedRecoveryOrganization
      Description Code LogicalState EncodedState where
  description := model.description
  code := model.code
  logicalState := model.logicalState
  encodedState := model.encodedState

/-- The exact recovery phenomenon selected by the model. -/
def selectedExactRecoveryPhenomenon
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) :
    ExactRecoveryPhenomenon Error EncodedState Environment where
  error := model.error
  encodedState := model.encodedState
  environment := model.environment

/-!
The mechanistic projection separates four roles that the two papers both
realize. The selected code and complementary syndrome channels are the
component. The two recovery operations acting on the supported environment-
coupled error are the activity. The encoded logical state is the organization.
The organized two-basis activity produces arbitrary-error reduction, while the
separate exact calculation predicts restoration and environmental decoupling.
-/
def toMechanisticExplanationContext
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) :
    MechanisticExplanationContext
      (TwoBasisRecoveryComponent Code Syndrome)
      (SupportedErrorRecoveryActivity
        Recovery ErrorFamily Error EncodedState Environment)
      (EncodedRecoveryOrganization
        Description Code LogicalState EncodedState)
      (ExactRecoveryPhenomenon Error EncodedState Environment)
      Regime where
  componentIn := fun component organization regime =>
    component = model.selectedTwoBasisRecoveryComponent ∧
      organization = model.selectedEncodedRecoveryOrganization ∧
        regime = model.regime ∧
          model.codeSelectedAt component.code regime ∧
            model.encodesAt component.code organization.logicalState
              organization.encodedState regime
  activityOf := fun activity component regime =>
    activity = model.selectedSupportedErrorRecoveryActivity ∧
      component = model.selectedTwoBasisRecoveryComponent ∧
        regime = model.regime ∧
          model.errorBelongsToFamilyAt
              activity.error activity.errorFamily regime ∧
            model.errorActsWithEnvironmentAt
                activity.error activity.encodedState activity.environment
                  regime ∧
              model.amplitudeSyndromeIdentifiesCorrectablePartAt
                  component.amplitudeSyndrome activity.error component.code
                    regime ∧
                ¬model.amplitudeSyndromeRevealsLogicalStateAt
                    component.amplitudeSyndrome model.logicalState regime ∧
                  model.amplitudeRecoveryRemovesIdentifiedPartAt
                      activity.amplitudeRecovery component.amplitudeSyndrome
                        activity.error activity.encodedState regime ∧
                    model.phaseSyndromeIdentifiesCorrectablePartAt
                        component.phaseSyndrome activity.error component.code
                          regime ∧
                      ¬model.phaseSyndromeRevealsLogicalStateAt
                          component.phaseSyndrome model.logicalState regime ∧
                        model.phaseRecoveryRemovesIdentifiedPartAt
                          activity.phaseRecovery component.phaseSyndrome
                            activity.error activity.encodedState regime
  organizedAs := fun organization regime =>
    organization = model.selectedEncodedRecoveryOrganization ∧
      regime = model.regime ∧
        model.descriptionValidAt organization.description regime ∧
          model.arbitraryLogicalStateAt organization.logicalState regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.selectedEncodedRecoveryOrganization ∧
      phenomenon = model.selectedExactRecoveryPhenomenon ∧
        regime = model.regime ∧
          model.twoBasisRecoveryReducesArbitraryErrorAt
            model.amplitudeRecovery model.phaseRecovery phenomenon.error
              phenomenon.encodedState regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedExactRecoveryPhenomenon ∧
      regime = model.regime ∧
        model.encodedStateRestoredAt
            model.amplitudeRecovery model.phaseRecovery phenomenon.error
              phenomenon.encodedState regime ∧
          model.recoveredSystemIndependentOfEnvironmentAt
            model.amplitudeRecovery model.phaseRecovery phenomenon.error
              phenomenon.encodedState phenomenon.environment regime

/-!
Source-sensitive mechanistic semantics. The code, syndrome channels,
supported error activity, encoded organization, and exact-recovery phenomenon
agree with the ordinary projection. Activity realization additionally
requires one independently realized paper-local derivation, so a shared
restored and decoupled endpoint does not identify Calderbank-Shor's nested-code
Fourier decoding with Steane's coset parity-check construction.
-/
def toSourceSensitiveMechanisticExplanationContext
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MechanisticExplanationContext
      (TwoBasisRecoveryComponent Code Syndrome)
      (SupportedErrorRecoveryDerivationSourceActivity
        Recovery ErrorFamily Error EncodedState Environment Derivation)
      (EncodedRecoveryOrganization
        Description Code LogicalState EncodedState)
      (ExactRecoveryPhenomenon Error EncodedState Environment)
      Regime where
  componentIn := fun component organization regime =>
    component = model.selectedTwoBasisRecoveryComponent ∧
      organization = model.selectedEncodedRecoveryOrganization ∧
        regime = model.regime ∧
          model.codeSelectedAt component.code regime ∧
            model.encodesAt component.code organization.logicalState
              organization.encodedState regime
  activityOf := fun activity component regime =>
    activity =
        model.selectedSupportedErrorRecoveryDerivationSourceActivity
          sourceDerivation derivationObtains ∧
      component = model.selectedTwoBasisRecoveryComponent ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            model.errorBelongsToFamilyAt
                activity.recoveryActivity.error
                  activity.recoveryActivity.errorFamily regime ∧
              model.errorActsWithEnvironmentAt
                  activity.recoveryActivity.error
                    activity.recoveryActivity.encodedState
                      activity.recoveryActivity.environment regime ∧
                model.amplitudeSyndromeIdentifiesCorrectablePartAt
                    component.amplitudeSyndrome
                      activity.recoveryActivity.error component.code regime ∧
                  ¬model.amplitudeSyndromeRevealsLogicalStateAt
                      component.amplitudeSyndrome model.logicalState regime ∧
                    model.amplitudeRecoveryRemovesIdentifiedPartAt
                        activity.recoveryActivity.amplitudeRecovery
                          component.amplitudeSyndrome
                            activity.recoveryActivity.error
                              activity.recoveryActivity.encodedState regime ∧
                      model.phaseSyndromeIdentifiesCorrectablePartAt
                          component.phaseSyndrome
                            activity.recoveryActivity.error component.code
                              regime ∧
                        ¬model.phaseSyndromeRevealsLogicalStateAt
                            component.phaseSyndrome model.logicalState regime ∧
                          model.phaseRecoveryRemovesIdentifiedPartAt
                            activity.recoveryActivity.phaseRecovery
                              component.phaseSyndrome
                                activity.recoveryActivity.error
                                  activity.recoveryActivity.encodedState regime
  organizedAs := fun organization regime =>
    organization = model.selectedEncodedRecoveryOrganization ∧
      regime = model.regime ∧
        model.descriptionValidAt organization.description regime ∧
          model.arbitraryLogicalStateAt organization.logicalState regime
  organizationProduces := fun organization phenomenon regime =>
    organization = model.selectedEncodedRecoveryOrganization ∧
      phenomenon = model.selectedExactRecoveryPhenomenon ∧
        regime = model.regime ∧
          model.twoBasisRecoveryReducesArbitraryErrorAt
            model.amplitudeRecovery model.phaseRecovery phenomenon.error
              phenomenon.encodedState regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon = model.selectedExactRecoveryPhenomenon ∧
      regime = model.regime ∧
        model.encodedStateRestoredAt
            model.amplitudeRecovery model.phaseRecovery phenomenon.error
              phenomenon.encodedState regime ∧
          model.recoveredSystemIndependentOfEnvironmentAt
            model.amplitudeRecovery model.phaseRecovery phenomenon.error
              phenomenon.encodedState phenomenon.environment regime

/--
The complete selected exact-recovery route realizes a mechanistic explanation
of the selected recovery phenomenon.
-/
def DirectMechanisticExactRecoveryExplanationAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  model.toMechanisticExplanationContext.MechanisticallyExplains
    model.selectedExactRecoveryPhenomenon model.regime

/-- A source-sensitive explanation of the selected exact recovery. -/
def DirectSourceMechanisticExactRecoveryExplanationAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (model.toSourceSensitiveMechanisticExplanationContext
      sourceDerivation derivationObtains).MechanisticallyExplains
    model.selectedExactRecoveryPhenomenon model.regime

theorem nonvacuous_exact_recovery_realizes_mechanistic_explanation
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    (result : model.NonvacuousExactQuantumErrorRecoveryAt) :
    model.DirectMechanisticExactRecoveryExplanationAt := by
  rcases result with
    ⟨valid, codeSelected, arbitraryState, encodes, errorInFamily,
      errorActs, amplitudeIdentifies, amplitudePrivate, amplitudeRemoves,
      phaseIdentifies, phasePrivate, phaseRemoves, reduction, restored,
      decoupled⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedTwoBasisRecoveryComponent,
        model.selectedSupportedErrorRecoveryActivity,
        model.selectedEncodedRecoveryOrganization, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, codeSelected, encodes⟩
    · exact
        ⟨rfl, rfl, rfl, errorInFamily, errorActs, amplitudeIdentifies,
          amplitudePrivate, amplitudeRemoves, phaseIdentifies, phasePrivate,
          phaseRemoves⟩
    · exact ⟨rfl, rfl, valid, arbitraryState⟩
    · exact ⟨rfl, rfl, rfl, reduction⟩
  · exact ⟨rfl, rfl, restored, decoupled⟩

/-!
A realized paper-local derivation and inhabited exact recovery realize the
source-sensitive mechanism without consuming an established shared result or
the ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_nonvacuous_exact_recovery_realize_source_mechanistic_explanation
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (result : model.NonvacuousExactQuantumErrorRecoveryAt) :
    model.DirectSourceMechanisticExactRecoveryExplanationAt
      sourceDerivation derivationObtains := by
  rcases result with
    ⟨valid, codeSelected, arbitraryState, encodes, errorInFamily,
      errorActs, amplitudeIdentifies, amplitudePrivate, amplitudeRemoves,
      phaseIdentifies, phasePrivate, phaseRemoves, reduction, restored,
      decoupled⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedTwoBasisRecoveryComponent,
        model.selectedSupportedErrorRecoveryDerivationSourceActivity
          sourceDerivation derivationObtains,
        model.selectedEncodedRecoveryOrganization, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, codeSelected, encodes⟩
    · exact
        ⟨rfl, rfl, rfl, sourceRealized, errorInFamily, errorActs,
          amplitudeIdentifies, amplitudePrivate, amplitudeRemoves,
          phaseIdentifies, phasePrivate, phaseRemoves⟩
    · exact ⟨rfl, rfl, valid, arbitraryState⟩
    · exact ⟨rfl, rfl, rfl, reduction⟩
  · exact ⟨rfl, rfl, restored, decoupled⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_mechanistic_exact_recovery_explanation_exposes_derivation
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticExactRecoveryExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with
    ⟨⟨_component, _activity, _organization, _componentIn, activity,
      _organized, _produces⟩, _prediction⟩
  exact activity.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary exact-
recovery mechanism. The code component, supported-error recovery activity,
encoded organization, recovery production, and restoration prediction remain
fixed; only the independently realized source derivation is discarded.
-/
theorem
    source_mechanistic_exact_recovery_explanation_entails_ordinary_explanation
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceMechanisticExactRecoveryExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectMechanisticExactRecoveryExplanationAt := by
  rcases explanation with
    ⟨⟨component, _sourceActivity, organization, componentIn, activityOf,
      organizedAs, produces⟩, prediction⟩
  rcases activityOf with
    ⟨rfl, componentEq, regimeEq, _sourceRealized, errorInFamily,
      errorActs, amplitudeIdentifies, amplitudePrivate, amplitudeRemoves,
      phaseIdentifies, phasePrivate, phaseRemoves⟩
  exact
    ⟨⟨component, model.selectedSupportedErrorRecoveryActivity, organization,
      componentIn,
      ⟨rfl, componentEq, regimeEq, errorInFamily, errorActs,
        amplitudeIdentifies, amplitudePrivate, amplitudeRemoves,
        phaseIdentifies, phasePrivate, phaseRemoves⟩,
      organizedAs, produces⟩, prediction⟩

end ExactQuantumErrorRecoveryModel

/-- A theory using the selected recovery model remains distinct from it. -/
structure ExactQuantumErrorRecoveryTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Code : Type uCode)
    (LogicalState : Type uLogicalState)
    (EncodedState : Type uEncodedState)
    (ErrorFamily : Type uErrorFamily)
    (Error : Type uError)
    (Syndrome : Type uSyndrome)
    (Recovery : Type uRecovery)
    (Environment : Type uEnvironment)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    ExactQuantumErrorRecoveryModel
      Description Code LogicalState EncodedState ErrorFamily Error Syndrome
        Recovery Environment Regime

/-- A represented physical system remains distinct from model and theory. -/
structure ExactQuantumErrorRecoveryWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Code : Type uCode)
    (LogicalState : Type uLogicalState)
    (EncodedState : Type uEncodedState)
    (ErrorFamily : Type uErrorFamily)
    (Error : Type uError)
    (Syndrome : Type uSyndrome)
    (Recovery : Type uRecovery)
    (Environment : Type uEnvironment)
    (Regime : Type uRegime) where
  world : World
  model :
    ExactQuantumErrorRecoveryModel
      Description Code LogicalState EncodedState ErrorFamily Error Syndrome
        Recovery Environment Regime

/-- Exact claims retained by the shared inference. -/
inductive ExactQuantumErrorRecoveryClaim where
  | selectedExactRecoverySemantics
  | descriptionValid
  | selectedEncoding
  | declaredCorrectableError
  | amplitudeSyndromeIdentifiesError
  | amplitudeSyndromeDoesNotRevealLogicalState
  | amplitudeRecoveryRemovesError
  | phaseSyndromeIdentifiesError
  | phaseSyndromeDoesNotRevealLogicalState
  | phaseRecoveryRemovesError
  | arbitraryErrorReducedByTwoBasisRecovery
  | encodedStateRestored
  | recoveredSystemDecoupledFromEnvironment
  | routeApplicable
  | nonvacuousExactRecovery
  | establishedExactRecovery
deriving DecidableEq, Repr

/-- Paper-local theory and world interpretation of the neutral route. -/
structure ExactQuantumErrorRecoveryInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Code : Type uCode)
    (LogicalState : Type uLogicalState)
    (EncodedState : Type uEncodedState)
    (ErrorFamily : Type uErrorFamily)
    (Error : Type uError)
    (Syndrome : Type uSyndrome)
    (Recovery : Type uRecovery)
    (Environment : Type uEnvironment)
    (Regime : Type uRegime) where
  theoryUsesExactRecoveryModel :
    Theory →
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime →
      Prop
  exactRecoveryModelRepresentsWorld :
    ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime →
      World → Prop
  theoryClaim :
    Theory →
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime →
      ExactQuantumErrorRecoveryClaim → Prop
  physicalClaim :
    World →
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime →
      ExactQuantumErrorRecoveryClaim → Prop

/--
Neutral proposition-valued vocabulary for the repeated recovery inference.
Each client supplies the physical and mathematical meaning of encoding,
error support, complementary bases, syndrome extraction, recovery, and
environmental factorization.
-/
structure ExactQuantumErrorRecoveryContext
    (Description : Type uDescription)
    (Code : Type uCode)
    (LogicalState : Type uLogicalState)
    (EncodedState : Type uEncodedState)
    (ErrorFamily : Type uErrorFamily)
    (Error : Type uError)
    (Syndrome : Type uSyndrome)
    (Recovery : Type uRecovery)
    (Environment : Type uEnvironment)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedCode : Code
  selectedLogicalState : LogicalState
  selectedEncodedState : EncodedState
  selectedErrorFamily : ErrorFamily
  selectedError : Error
  selectedAmplitudeSyndrome : Syndrome
  selectedPhaseSyndrome : Syndrome
  selectedAmplitudeRecovery : Recovery
  selectedPhaseRecovery : Recovery
  selectedEnvironment : Environment
  selectedRegime : Regime
  descriptionValidAt : Description → Regime → Prop
  codeSelectedAt : Code → Regime → Prop
  arbitraryLogicalStateAt : LogicalState → Regime → Prop
  encodesAt :
    Code → LogicalState → EncodedState → Regime → Prop
  errorBelongsToFamilyAt :
    Error → ErrorFamily → Regime → Prop
  errorActsWithEnvironmentAt :
    Error → EncodedState → Environment → Regime → Prop
  amplitudeSyndromeIdentifiesCorrectablePartAt :
    Syndrome → Error → Code → Regime → Prop
  amplitudeSyndromeRevealsLogicalStateAt :
    Syndrome → LogicalState → Regime → Prop
  amplitudeRecoveryRemovesIdentifiedPartAt :
    Recovery → Syndrome → Error → EncodedState → Regime → Prop
  phaseSyndromeIdentifiesCorrectablePartAt :
    Syndrome → Error → Code → Regime → Prop
  phaseSyndromeRevealsLogicalStateAt :
    Syndrome → LogicalState → Regime → Prop
  phaseRecoveryRemovesIdentifiedPartAt :
    Recovery → Syndrome → Error → EncodedState → Regime → Prop
  twoBasisRecoveryReducesArbitraryErrorAt :
    Recovery → Recovery → Error → EncodedState → Regime → Prop
  encodedStateRestoredAt :
    Recovery → Recovery → Error → EncodedState → Regime → Prop
  recoveredSystemIndependentOfEnvironmentAt :
    Recovery → Recovery → Error → EncodedState → Environment → Regime → Prop

namespace ExactQuantumErrorRecoveryContext

variable
  {Description : Type uDescription}
  {Code : Type uCode}
  {LogicalState : Type uLogicalState}
  {EncodedState : Type uEncodedState}
  {ErrorFamily : Type uErrorFamily}
  {Error : Type uError}
  {Syndrome : Type uSyndrome}
  {Recovery : Type uRecovery}
  {Environment : Type uEnvironment}
  {Regime : Type uRegime}
  (context :
    ExactQuantumErrorRecoveryContext
      Description Code LogicalState EncodedState ErrorFamily Error Syndrome
        Recovery Environment Regime)

def modelAt
    (description : Description)
    (code : Code)
    (logicalState : LogicalState)
    (encodedState : EncodedState)
    (errorFamily : ErrorFamily)
    (error : Error)
    (amplitudeSyndrome phaseSyndrome : Syndrome)
    (amplitudeRecovery phaseRecovery : Recovery)
    (environment : Environment)
    (regime : Regime) :
    ExactQuantumErrorRecoveryModel
      Description Code LogicalState EncodedState ErrorFamily Error Syndrome
        Recovery Environment Regime :=
  {
    description := description
    code := code
    logicalState := logicalState
    encodedState := encodedState
    errorFamily := errorFamily
    error := error
    amplitudeSyndrome := amplitudeSyndrome
    phaseSyndrome := phaseSyndrome
    amplitudeRecovery := amplitudeRecovery
    phaseRecovery := phaseRecovery
    environment := environment
    regime := regime
    descriptionValidAt := context.descriptionValidAt
    codeSelectedAt := context.codeSelectedAt
    arbitraryLogicalStateAt := context.arbitraryLogicalStateAt
    encodesAt := context.encodesAt
    errorBelongsToFamilyAt := context.errorBelongsToFamilyAt
    errorActsWithEnvironmentAt := context.errorActsWithEnvironmentAt
    amplitudeSyndromeIdentifiesCorrectablePartAt :=
      context.amplitudeSyndromeIdentifiesCorrectablePartAt
    amplitudeSyndromeRevealsLogicalStateAt :=
      context.amplitudeSyndromeRevealsLogicalStateAt
    amplitudeRecoveryRemovesIdentifiedPartAt :=
      context.amplitudeRecoveryRemovesIdentifiedPartAt
    phaseSyndromeIdentifiesCorrectablePartAt :=
      context.phaseSyndromeIdentifiesCorrectablePartAt
    phaseSyndromeRevealsLogicalStateAt :=
      context.phaseSyndromeRevealsLogicalStateAt
    phaseRecoveryRemovesIdentifiedPartAt :=
      context.phaseRecoveryRemovesIdentifiedPartAt
    twoBasisRecoveryReducesArbitraryErrorAt :=
      context.twoBasisRecoveryReducesArbitraryErrorAt
    encodedStateRestoredAt := context.encodedStateRestoredAt
    recoveredSystemIndependentOfEnvironmentAt :=
      context.recoveredSystemIndependentOfEnvironmentAt
  }

/--
The unique exact-recovery model fixed by the context's twelve selected
physical values and fifteen route-defining relation families.
-/
def selectedModel :
    ExactQuantumErrorRecoveryModel
      Description Code LogicalState EncodedState ErrorFamily Error Syndrome
        Recovery Environment Regime :=
  context.modelAt context.selectedDescription context.selectedCode
    context.selectedLogicalState context.selectedEncodedState
      context.selectedErrorFamily context.selectedError
        context.selectedAmplitudeSyndrome context.selectedPhaseSyndrome
          context.selectedAmplitudeRecovery context.selectedPhaseRecovery
            context.selectedEnvironment context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from the candidate's own physical indices.
-/
def SelectedExactRecoverySemanticsAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  model = context.selectedModel

def SelectedEncodingAt
    (_context :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.codeSelectedAt model.code model.regime ∧
      model.arbitraryLogicalStateAt model.logicalState model.regime ∧
        model.encodesAt
          model.code model.logicalState model.encodedState model.regime

def DeclaredCorrectableErrorAt
    (_context :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  model.errorBelongsToFamilyAt
      model.error model.errorFamily model.regime ∧
    model.errorActsWithEnvironmentAt
      model.error model.encodedState model.environment model.regime

/--
The inhabited physical setup needed to ground the selected recovery model.
It fixes the context-owned model, an actual encoded arbitrary logical state,
and a declared supported error acting jointly on that encoding and its
environment. Syndrome extraction, recovery, restoration, and environmental
decoupling remain outside this setup.
-/
def SelectedRecoverySetupAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.SelectedExactRecoverySemanticsAt model ∧
    context.SelectedEncodingAt model ∧
      context.DeclaredCorrectableErrorAt model

/--
The first syndrome/recovery stage is an explicit paper-local calculation.
It must identify the selected amplitude component without revealing the
logical state.
-/
def AmplitudeRecoveryCalculationAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.SelectedEncodingAt model →
    context.DeclaredCorrectableErrorAt model →
      model.amplitudeSyndromeIdentifiesCorrectablePartAt
          model.amplitudeSyndrome model.error model.code model.regime ∧
        ¬model.amplitudeSyndromeRevealsLogicalStateAt
          model.amplitudeSyndrome model.logicalState model.regime ∧
        model.amplitudeRecoveryRemovesIdentifiedPartAt
          model.amplitudeRecovery model.amplitudeSyndrome model.error
            model.encodedState model.regime

def AmplitudeRecoveryRouteApplicableAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.SelectedEncodingAt model ∧
    context.DeclaredCorrectableErrorAt model ∧
      context.AmplitudeRecoveryCalculationAt model

def EstablishedAmplitudeRecoveryAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.SelectedEncodingAt model ∧
    context.DeclaredCorrectableErrorAt model ∧
      model.NonrevealingAmplitudeRecoveryAt

/--
The complementary-basis stage is separate. Correcting only amplitude errors
does not establish exact recovery of arbitrary quantum errors.
-/
def PhaseRecoveryCalculationAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.EstablishedAmplitudeRecoveryAt model →
    model.phaseSyndromeIdentifiesCorrectablePartAt
        model.phaseSyndrome model.error model.code model.regime ∧
      ¬model.phaseSyndromeRevealsLogicalStateAt
        model.phaseSyndrome model.logicalState model.regime ∧
      model.phaseRecoveryRemovesIdentifiedPartAt
        model.phaseRecovery model.phaseSyndrome model.error
          model.encodedState model.regime

def TwoBasisRecoveryRouteApplicableAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.EstablishedAmplitudeRecoveryAt model ∧
    context.PhaseRecoveryCalculationAt model

def EstablishedTwoBasisRecoveryAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.EstablishedAmplitudeRecoveryAt model ∧
    model.NonrevealingPhaseRecoveryAt

/--
Reducing an arbitrary supported error to the two corrected components is an
additional paper-local calculation, not a consequence of naming two bases.
-/
def ArbitraryErrorReductionCalculationAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.EstablishedTwoBasisRecoveryAt model →
    model.twoBasisRecoveryReducesArbitraryErrorAt
      model.amplitudeRecovery model.phaseRecovery model.error
        model.encodedState model.regime

def ArbitraryErrorReductionRouteApplicableAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.EstablishedTwoBasisRecoveryAt model ∧
    context.ArbitraryErrorReductionCalculationAt model

def EstablishedArbitraryErrorReductionAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.EstablishedTwoBasisRecoveryAt model ∧
    model.ArbitraryErrorReducedByTwoBasisAt

/--
Exact restoration and environmental factorization are the final calculated
outputs. Restoration alone would not show that coherence has been recovered.
-/
def ExactRestorationCalculationAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.EstablishedArbitraryErrorReductionAt model →
    model.encodedStateRestoredAt
        model.amplitudeRecovery model.phaseRecovery model.error
          model.encodedState model.regime ∧
      model.recoveredSystemIndependentOfEnvironmentAt
        model.amplitudeRecovery model.phaseRecovery model.error
          model.encodedState model.environment model.regime

def TechnicalRouteApplicableAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.EstablishedArbitraryErrorReductionAt model ∧
    context.ExactRestorationCalculationAt model

def ExactQuantumErrorRecoveryRouteApplicableAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.SelectedExactRecoverySemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

def EstablishedExactQuantumErrorRecoveryAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.SelectedExactRecoverySemanticsAt model ∧
    model.NonvacuousExactQuantumErrorRecoveryAt

theorem established_exact_quantum_error_recovery_iff_selected_and_nonvacuous
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime} :
    context.EstablishedExactQuantumErrorRecoveryAt model ↔
      context.SelectedExactRecoverySemanticsAt model ∧
        model.NonvacuousExactQuantumErrorRecoveryAt := by
  rfl

def recoveryTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) :
    ExactQuantumErrorRecoveryTheory
      Theory Description Code LogicalState EncodedState ErrorFamily Error
        Syndrome Recovery Environment Regime :=
  ⟨theory, model⟩

def recoveryWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) :
    ExactQuantumErrorRecoveryWorld
      World Description Code LogicalState EncodedState ErrorFamily Error
        Syndrome Recovery Environment Regime :=
  ⟨world, model⟩

def SharedClaimHoldsAt
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) :
    ExactQuantumErrorRecoveryClaim → Prop
  | .selectedExactRecoverySemantics =>
      context.SelectedExactRecoverySemanticsAt model
  | .descriptionValid =>
      model.descriptionValidAt model.description model.regime
  | .selectedEncoding =>
      context.SelectedEncodingAt model
  | .declaredCorrectableError =>
      context.DeclaredCorrectableErrorAt model
  | .amplitudeSyndromeIdentifiesError =>
      model.amplitudeSyndromeIdentifiesCorrectablePartAt
        model.amplitudeSyndrome model.error model.code model.regime
  | .amplitudeSyndromeDoesNotRevealLogicalState =>
      ¬model.amplitudeSyndromeRevealsLogicalStateAt
        model.amplitudeSyndrome model.logicalState model.regime
  | .amplitudeRecoveryRemovesError =>
      model.amplitudeRecoveryRemovesIdentifiedPartAt
        model.amplitudeRecovery model.amplitudeSyndrome model.error
          model.encodedState model.regime
  | .phaseSyndromeIdentifiesError =>
      model.phaseSyndromeIdentifiesCorrectablePartAt
        model.phaseSyndrome model.error model.code model.regime
  | .phaseSyndromeDoesNotRevealLogicalState =>
      ¬model.phaseSyndromeRevealsLogicalStateAt
        model.phaseSyndrome model.logicalState model.regime
  | .phaseRecoveryRemovesError =>
      model.phaseRecoveryRemovesIdentifiedPartAt
        model.phaseRecovery model.phaseSyndrome model.error
          model.encodedState model.regime
  | .arbitraryErrorReducedByTwoBasisRecovery =>
      model.twoBasisRecoveryReducesArbitraryErrorAt
        model.amplitudeRecovery model.phaseRecovery model.error
          model.encodedState model.regime
  | .encodedStateRestored =>
      model.encodedStateRestoredAt
        model.amplitudeRecovery model.phaseRecovery model.error
          model.encodedState model.regime
  | .recoveredSystemDecoupledFromEnvironment =>
      model.recoveredSystemIndependentOfEnvironmentAt
        model.amplitudeRecovery model.phaseRecovery model.error
          model.encodedState model.environment model.regime
  | .routeApplicable =>
      context.ExactQuantumErrorRecoveryRouteApplicableAt model
  | .nonvacuousExactRecovery =>
      model.NonvacuousExactQuantumErrorRecoveryAt
  | .establishedExactRecovery =>
      context.EstablishedExactQuantumErrorRecoveryAt model

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ExactQuantumErrorRecoveryInterpretation
        Theory World Description Code LogicalState EncodedState ErrorFamily
          Error Syndrome Recovery Environment Regime) :
    TheoryModelContext
      (ExactQuantumErrorRecoveryWorld
        World Description Code LogicalState EncodedState ErrorFamily Error
          Syndrome Recovery Environment Regime)
      (ExactQuantumErrorRecoveryTheory
        Theory Description Code LogicalState EncodedState ErrorFamily Error
          Syndrome Recovery Environment Regime)
      (ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
      ExactQuantumErrorRecoveryClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedRecoverySetupAt model ∧
        interpretation.theoryUsesExactRecoveryModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedRecoverySetupAt model ∧
        interpretation.exactRecoveryModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedExactRecoverySemanticsAt model ∧
      context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesExactRecoveryModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.exactRecoveryModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ExactQuantumErrorRecoveryInterpretation
        Theory World Description Code LogicalState EncodedState ErrorFamily
          Error Syndrome Recovery Environment Regime)
    (theory : Theory) (world : World)
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  let theoryUse := recoveryTheoryAt theory model
  let representedWorld := recoveryWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedExactQuantumErrorRecoveryAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ExactQuantumErrorRecoveryInterpretation
        Theory World Description Code LogicalState EncodedState ErrorFamily
          Error Syndrome Recovery Environment Regime)
    (theory : Theory) (world : World)
    (model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime) : Prop :=
  context.EstablishedExactQuantumErrorRecoveryAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem amplitude_calculation_establishes_nonrevealing_amplitude_recovery
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (encoding : context.SelectedEncodingAt model)
    (error : context.DeclaredCorrectableErrorAt model)
    (calculation : context.AmplitudeRecoveryCalculationAt model) :
    context.EstablishedAmplitudeRecoveryAt model :=
  ⟨encoding, error, calculation encoding error⟩

/-- The amplitude-stage result stores setup and direct outputs, not a route. -/
theorem established_amplitude_recovery_iff_setup_and_direct_outputs
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime} :
    context.EstablishedAmplitudeRecoveryAt model ↔
      context.SelectedEncodingAt model ∧
        context.DeclaredCorrectableErrorAt model ∧
          model.NonrevealingAmplitudeRecoveryAt :=
  Iff.rfl

/-- Direct amplitude-stage facts reconstruct its implication-valued route. -/
theorem established_amplitude_recovery_reconstructs_route
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedAmplitudeRecoveryAt model) :
    context.AmplitudeRecoveryRouteApplicableAt model :=
  ⟨established.1, established.2.1,
    fun _encoding _error => established.2.2⟩

theorem phase_calculation_establishes_complementary_recovery
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (amplitude : context.EstablishedAmplitudeRecoveryAt model)
    (calculation : context.PhaseRecoveryCalculationAt model) :
    context.EstablishedTwoBasisRecoveryAt model :=
  ⟨amplitude, calculation amplitude⟩

/-- The two-basis result stores both direct recovery stages. -/
theorem established_two_basis_recovery_iff_amplitude_and_phase_outputs
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime} :
    context.EstablishedTwoBasisRecoveryAt model ↔
      context.EstablishedAmplitudeRecoveryAt model ∧
        model.NonrevealingPhaseRecoveryAt :=
  Iff.rfl

/-- Direct phase-stage outputs reconstruct the complementary route. -/
theorem established_two_basis_recovery_reconstructs_route
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedTwoBasisRecoveryAt model) :
    context.TwoBasisRecoveryRouteApplicableAt model :=
  ⟨established.1, fun _amplitude => established.2⟩

theorem two_basis_calculation_reduces_arbitrary_supported_error
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (twoBasis : context.EstablishedTwoBasisRecoveryAt model)
    (calculation : context.ArbitraryErrorReductionCalculationAt model) :
    context.EstablishedArbitraryErrorReductionAt model :=
  ⟨twoBasis, calculation twoBasis⟩

/-- The reduction stage stores the two-basis result and direct reduction. -/
theorem established_arbitrary_reduction_iff_two_basis_and_direct_output
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime} :
    context.EstablishedArbitraryErrorReductionAt model ↔
      context.EstablishedTwoBasisRecoveryAt model ∧
        model.ArbitraryErrorReducedByTwoBasisAt :=
  Iff.rfl

/-- Direct arbitrary-error reduction reconstructs its calculation route. -/
theorem established_arbitrary_reduction_reconstructs_route
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedArbitraryErrorReductionAt model) :
    context.ArbitraryErrorReductionRouteApplicableAt model :=
  ⟨established.1, fun _twoBasis => established.2⟩

theorem reduction_and_restoration_calculation_make_route_applicable
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (selected : context.SelectedExactRecoverySemanticsAt model)
    (reduction : context.EstablishedArbitraryErrorReductionAt model)
    (calculation : context.ExactRestorationCalculationAt model) :
    context.ExactQuantumErrorRecoveryRouteApplicableAt model :=
  ⟨selected, reduction, calculation⟩

theorem applicable_route_establishes_exact_quantum_error_recovery
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (applicable : context.ExactQuantumErrorRecoveryRouteApplicableAt model) :
    context.EstablishedExactQuantumErrorRecoveryAt model := by
  rcases applicable with
    ⟨selected, arbitrary, restorationCalculation⟩
  rcases restorationCalculation arbitrary with ⟨restored, decoupled⟩
  rcases arbitrary with ⟨twoBasis, reduction⟩
  rcases twoBasis with
    ⟨amplitude, phaseId, phasePrivate, phaseRecovery⟩
  rcases amplitude with
    ⟨encoding, declaredError, amplitudeId,
      amplitudePrivate, amplitudeRecovery⟩
  exact
    ⟨selected, encoding.1, encoding.2.1, encoding.2.2.1,
      encoding.2.2.2, declaredError.1, declaredError.2, amplitudeId,
      amplitudePrivate, amplitudeRecovery, phaseId, phasePrivate,
      phaseRecovery, reduction, restored, decoupled⟩

/-- Execute an applicable recovery route directly into its inhabited output. -/
theorem applicable_route_exhibits_nonvacuous_exact_quantum_error_recovery
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (applicable : context.ExactQuantumErrorRecoveryRouteApplicableAt model) :
    model.NonvacuousExactQuantumErrorRecoveryAt := by
  rcases applicable with
    ⟨_selected, arbitrary, restorationCalculation⟩
  rcases restorationCalculation arbitrary with ⟨restored, decoupled⟩
  rcases arbitrary with ⟨twoBasis, reduction⟩
  rcases twoBasis with
    ⟨amplitude, phaseId, phasePrivate, phaseRecovery⟩
  rcases amplitude with
    ⟨encoding, declaredError, amplitudeId,
      amplitudePrivate, amplitudeRecovery⟩
  exact
    ⟨encoding.1, encoding.2.1, encoding.2.2.1, encoding.2.2.2,
      declaredError.1, declaredError.2, amplitudeId, amplitudePrivate,
      amplitudeRecovery, phaseId, phasePrivate, phaseRecovery, reduction,
      restored, decoupled⟩

/--
The complete applicable recovery route directly realizes the mechanistic
explanation. This source-facing projection does not require callers to package
the outputs as an established shared endpoint first.
-/
theorem applicable_route_realizes_mechanistic_exact_recovery_explanation
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (applicable : context.ExactQuantumErrorRecoveryRouteApplicableAt model) :
    model.DirectMechanisticExactRecoveryExplanationAt :=
  model.nonvacuous_exact_recovery_realizes_mechanistic_explanation
    (context.applicable_route_exhibits_nonvacuous_exact_quantum_error_recovery
      applicable)

/-!
A realized source derivation and the complete applicable route yield the
source-sensitive mechanism directly, without consuming an established
recovery or the ordinary mechanistic explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_mechanistic_exact_recovery_explanation
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.ExactQuantumErrorRecoveryRouteApplicableAt model) :
    model.DirectSourceMechanisticExactRecoveryExplanationAt
      sourceDerivation derivationObtains :=
  model
    |>.source_derivation_and_nonvacuous_exact_recovery_realize_source_mechanistic_explanation
      sourceDerivation derivationObtains sourceRealized
        (context
          |>.applicable_route_exhibits_nonvacuous_exact_quantum_error_recovery
            route)

theorem established_recovery_exhibits_nonvacuous_exact_quantum_error_recovery
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedExactQuantumErrorRecoveryAt model) :
    model.NonvacuousExactQuantumErrorRecoveryAt :=
  established.2

theorem established_recovery_realizes_mechanistic_explanation
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedExactQuantumErrorRecoveryAt model) :
    model.DirectMechanisticExactRecoveryExplanationAt :=
  model.nonvacuous_exact_recovery_realizes_mechanistic_explanation
    established.2

theorem established_recovery_exposes_selected_semantics
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedExactQuantumErrorRecoveryAt model) :
    context.SelectedExactRecoverySemanticsAt model :=
  established.1

theorem established_recovery_exposes_complete_route
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedExactQuantumErrorRecoveryAt model) :
    context.ExactQuantumErrorRecoveryRouteApplicableAt model := by
  rcases established with
    ⟨selected, valid, codeSelected, arbitraryState, encodes, errorInFamily,
      errorActs, amplitudeId, amplitudePrivate, amplitudeRecovery, phaseId,
      phasePrivate, phaseRecovery, reduction, restored, decoupled⟩
  have encoding : context.SelectedEncodingAt model :=
    ⟨valid, codeSelected, arbitraryState, encodes⟩
  have declaredError : context.DeclaredCorrectableErrorAt model :=
    ⟨errorInFamily, errorActs⟩
  have amplitude : context.EstablishedAmplitudeRecoveryAt model :=
    ⟨encoding, declaredError, amplitudeId, amplitudePrivate,
      amplitudeRecovery⟩
  have twoBasis : context.EstablishedTwoBasisRecoveryAt model :=
    ⟨amplitude, phaseId, phasePrivate, phaseRecovery⟩
  have arbitrary : context.EstablishedArbitraryErrorReductionAt model :=
    ⟨twoBasis, reduction⟩
  have restorationCalculation : context.ExactRestorationCalculationAt model :=
    fun _arbitrary => ⟨restored, decoupled⟩
  exact ⟨selected, arbitrary, restorationCalculation⟩

theorem established_recovery_exposes_selected_encoding
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedExactQuantumErrorRecoveryAt model) :
    context.SelectedEncodingAt model := by
  rcases established.2 with
    ⟨valid, codeSelected, arbitraryState, encodes, _rest⟩
  exact ⟨valid, codeSelected, arbitraryState, encodes⟩

theorem established_recovery_exposes_declared_error
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedExactQuantumErrorRecoveryAt model) :
    context.DeclaredCorrectableErrorAt model := by
  rcases established.2 with
    ⟨_valid, _codeSelected, _arbitraryState, _encodes, errorInFamily,
      errorActs, _rest⟩
  exact ⟨errorInFamily, errorActs⟩

theorem established_recovery_restores_state_and_decouples_environment
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedExactQuantumErrorRecoveryAt model) :
    model.encodedStateRestoredAt
        model.amplitudeRecovery model.phaseRecovery model.error
          model.encodedState model.regime ∧
      model.recoveredSystemIndependentOfEnvironmentAt
        model.amplitudeRecovery model.phaseRecovery model.error
          model.encodedState model.environment model.regime := by
  rcases established.2 with
    ⟨_valid, _codeSelected, _arbitraryState, _encodes, _errorInFamily,
      _errorActs, _amplitudeId, _amplitudePrivate, _amplitudeRecovery,
      _phaseId, _phasePrivate, _phaseRecovery, _reduction, restored,
      decoupled⟩
  exact ⟨restored, decoupled⟩

theorem established_recovery_realizes_every_shared_claim
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedExactQuantumErrorRecoveryAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  have routeApplicable :=
    context.established_recovery_exposes_complete_route established
  rcases established with
    ⟨selected, valid, codeSelected, arbitraryState, encodes, errorInFamily,
      errorActs, amplitudeId, amplitudePrivate, amplitudeRecovery, phaseId,
      phasePrivate, phaseRecovery, reduction, restored, decoupled⟩
  have encoding : context.SelectedEncodingAt model :=
    ⟨valid, codeSelected, arbitraryState, encodes⟩
  have declaredError : context.DeclaredCorrectableErrorAt model :=
    ⟨errorInFamily, errorActs⟩
  have direct : model.NonvacuousExactQuantumErrorRecoveryAt :=
    ⟨valid, codeSelected, arbitraryState, encodes, errorInFamily, errorActs,
      amplitudeId, amplitudePrivate, amplitudeRecovery, phaseId,
      phasePrivate, phaseRecovery, reduction, restored, decoupled⟩
  have establishedResult : context.EstablishedExactQuantumErrorRecoveryAt model :=
    ⟨selected, direct⟩
  intro claim
  cases claim with
  | selectedExactRecoverySemantics => exact selected
  | descriptionValid => exact encoding.1
  | selectedEncoding => exact encoding
  | declaredCorrectableError => exact declaredError
  | amplitudeSyndromeIdentifiesError => exact amplitudeId
  | amplitudeSyndromeDoesNotRevealLogicalState => exact amplitudePrivate
  | amplitudeRecoveryRemovesError => exact amplitudeRecovery
  | phaseSyndromeIdentifiesError => exact phaseId
  | phaseSyndromeDoesNotRevealLogicalState => exact phasePrivate
  | phaseRecoveryRemovesError => exact phaseRecovery
  | arbitraryErrorReducedByTwoBasisRecovery => exact reduction
  | encodedStateRestored => exact restored
  | recoveredSystemDecoupledFromEnvironment => exact decoupled
  | routeApplicable => exact routeApplicable
  | nonvacuousExactRecovery => exact direct
  | establishedExactRecovery => exact establishedResult

/--
Ground an exactly selected recovery model through an inhabited encoding and
declared error/environment-action setup plus explicit paper-local theory and
world bridges. Syndrome extraction, recovery, arbitrary-error reduction,
restoration, and environmental decoupling remain independent of grounding.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ExactQuantumErrorRecoveryInterpretation
        Theory World Description Code LogicalState EncodedState ErrorFamily
          Error Syndrome Recovery Environment Regime)
    {theory : Theory} {world : World}
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (setup : context.SelectedRecoverySetupAt model)
    (theoryUse :
      interpretation.theoryUsesExactRecoveryModel theory model)
    (worldRepresentation :
      interpretation.exactRecoveryModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (recoveryTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (recoveryWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim conclusion
      exact ⟨theoryUse, theoryTransfer claim conclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim conclusion
      exact ⟨worldRepresentation, worldTransfer claim conclusion.2⟩

/-- Grounding exposes the exactly selected inhabited recovery setup. -/
theorem theory_model_grounding_exposes_selected_recovery_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ExactQuantumErrorRecoveryInterpretation
        Theory World Description Code LogicalState EncodedState ErrorFamily
          Error Syndrome Recovery Environment Regime}
    {theory : Theory} {world : World}
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedRecoverySetupAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ExactQuantumErrorRecoveryInterpretation
        Theory World Description Code LogicalState EncodedState ErrorFamily
          Error Syndrome Recovery Environment Regime)
    {theory : Theory} {world : World}
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (established : context.EstablishedExactQuantumErrorRecoveryAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedExactQuantumErrorRecoveryAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_recovery_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ExactQuantumErrorRecoveryInterpretation
        Theory World Description Code LogicalState EncodedState ErrorFamily
          Error Syndrome Recovery Environment Regime)
    {theory : Theory} {world : World}
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (grounded :
      context.TheoryModelGroundedExactQuantumErrorRecoveryAt
        interpretation theory world model) :
    context.ExactQuantumErrorRecoveryRouteApplicableAt model :=
  context.established_recovery_exposes_complete_route grounded.1

theorem grounded_recovery_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ExactQuantumErrorRecoveryInterpretation
        Theory World Description Code LogicalState EncodedState ErrorFamily
          Error Syndrome Recovery Environment Regime)
    {theory : Theory} {world : World}
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (grounded :
      context.TheoryModelGroundedExactQuantumErrorRecoveryAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_recovery_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ExactQuantumErrorRecoveryInterpretation
        Theory World Description Code LogicalState EncodedState ErrorFamily
          Error Syndrome Recovery Environment Regime)
    {theory : Theory} {world : World}
    {model :
      ExactQuantumErrorRecoveryModel
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    (grounded :
      context.TheoryModelGroundedExactQuantumErrorRecoveryAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (recoveryTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (recoveryWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_recovery_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim ⟨grounded.1.1, modelClaim⟩,
      grounded.2.2.2 claim ⟨grounded.1.1, modelClaim⟩⟩

namespace Countermodels

inductive TestDescription where
  | selected
deriving DecidableEq

inductive TestDatum where
  | selected
deriving DecidableEq

def encodingWithoutSyndrome :
    ExactQuantumErrorRecoveryContext
      TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum where
  selectedDescription := .selected
  selectedCode := .selected
  selectedLogicalState := .selected
  selectedEncodedState := .selected
  selectedErrorFamily := .selected
  selectedError := .selected
  selectedAmplitudeSyndrome := .selected
  selectedPhaseSyndrome := .selected
  selectedAmplitudeRecovery := .selected
  selectedPhaseRecovery := .selected
  selectedEnvironment := .selected
  selectedRegime := .selected
  descriptionValidAt := fun _ _ => True
  codeSelectedAt := fun _ _ => True
  arbitraryLogicalStateAt := fun _ _ => True
  encodesAt := fun _ _ _ _ => True
  errorBelongsToFamilyAt := fun _ _ _ => True
  errorActsWithEnvironmentAt := fun _ _ _ _ => True
  amplitudeSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => False
  amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  amplitudeRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => False
  phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => False
  phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => False
  twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => False
  encodedStateRestoredAt := fun _ _ _ _ _ => False
  recoveredSystemIndependentOfEnvironmentAt := fun _ _ _ _ _ _ => False

def testModel
    (context :
      ExactQuantumErrorRecoveryContext
        TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
          TestDatum TestDatum TestDatum TestDatum) :
    ExactQuantumErrorRecoveryModel
      TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum :=
  context.selectedModel

theorem selected_encoding_and_declared_error_do_not_supply_a_syndrome :
    encodingWithoutSyndrome.SelectedEncodingAt
        (testModel encodingWithoutSyndrome) ∧
      encodingWithoutSyndrome.DeclaredCorrectableErrorAt
          (testModel encodingWithoutSyndrome) ∧
        ¬encodingWithoutSyndrome.EstablishedAmplitudeRecoveryAt
          (testModel encodingWithoutSyndrome) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨trivial, trivial, trivial, trivial⟩
  · exact ⟨trivial, trivial⟩
  · intro recovery
    exact recovery.2.2.1

def amplitudeOnly :
    ExactQuantumErrorRecoveryContext
      TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum where
  selectedDescription := .selected
  selectedCode := .selected
  selectedLogicalState := .selected
  selectedEncodedState := .selected
  selectedErrorFamily := .selected
  selectedError := .selected
  selectedAmplitudeSyndrome := .selected
  selectedPhaseSyndrome := .selected
  selectedAmplitudeRecovery := .selected
  selectedPhaseRecovery := .selected
  selectedEnvironment := .selected
  selectedRegime := .selected
  descriptionValidAt := fun _ _ => True
  codeSelectedAt := fun _ _ => True
  arbitraryLogicalStateAt := fun _ _ => True
  encodesAt := fun _ _ _ _ => True
  errorBelongsToFamilyAt := fun _ _ _ => True
  errorActsWithEnvironmentAt := fun _ _ _ _ => True
  amplitudeSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  amplitudeRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => False
  phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => False
  twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => False
  encodedStateRestoredAt := fun _ _ _ _ _ => False
  recoveredSystemIndependentOfEnvironmentAt := fun _ _ _ _ _ _ => False

theorem amplitude_recovery_does_not_supply_phase_recovery :
    amplitudeOnly.EstablishedAmplitudeRecoveryAt
        (testModel amplitudeOnly) ∧
      ¬amplitudeOnly.EstablishedTwoBasisRecoveryAt
        (testModel amplitudeOnly) := by
  constructor
  · apply
      amplitudeOnly
        |>.amplitude_calculation_establishes_nonrevealing_amplitude_recovery
    · exact ⟨trivial, trivial, trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · intro _ _
      exact
        ⟨trivial, by simp [amplitudeOnly, testModel, selectedModel, modelAt], trivial⟩
  · intro recovery
    exact recovery.2.1

def revealingSyndromes :
    ExactQuantumErrorRecoveryContext
      TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum where
  selectedDescription := .selected
  selectedCode := .selected
  selectedLogicalState := .selected
  selectedEncodedState := .selected
  selectedErrorFamily := .selected
  selectedError := .selected
  selectedAmplitudeSyndrome := .selected
  selectedPhaseSyndrome := .selected
  selectedAmplitudeRecovery := .selected
  selectedPhaseRecovery := .selected
  selectedEnvironment := .selected
  selectedRegime := .selected
  descriptionValidAt := fun _ _ => True
  codeSelectedAt := fun _ _ => True
  arbitraryLogicalStateAt := fun _ _ => True
  encodesAt := fun _ _ _ _ => True
  errorBelongsToFamilyAt := fun _ _ _ => True
  errorActsWithEnvironmentAt := fun _ _ _ _ => True
  amplitudeSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => True
  amplitudeRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => True
  phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => True
  encodedStateRestoredAt := fun _ _ _ _ _ => True
  recoveredSystemIndependentOfEnvironmentAt := fun _ _ _ _ _ _ => True

theorem identifying_error_while_revealing_logical_state_is_not_the_route :
    revealingSyndromes.amplitudeSyndromeIdentifiesCorrectablePartAt
        .selected .selected .selected .selected ∧
      revealingSyndromes.phaseSyndromeIdentifiesCorrectablePartAt
        .selected .selected .selected .selected ∧
      ¬revealingSyndromes.EstablishedAmplitudeRecoveryAt
        (testModel revealingSyndromes) := by
  refine ⟨trivial, trivial, ?_⟩
  intro recovery
  exact recovery.2.2.2.1 trivial

def twoStagesWithoutReduction :
    ExactQuantumErrorRecoveryContext
      TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum where
  selectedDescription := .selected
  selectedCode := .selected
  selectedLogicalState := .selected
  selectedEncodedState := .selected
  selectedErrorFamily := .selected
  selectedError := .selected
  selectedAmplitudeSyndrome := .selected
  selectedPhaseSyndrome := .selected
  selectedAmplitudeRecovery := .selected
  selectedPhaseRecovery := .selected
  selectedEnvironment := .selected
  selectedRegime := .selected
  descriptionValidAt := fun _ _ => True
  codeSelectedAt := fun _ _ => True
  arbitraryLogicalStateAt := fun _ _ => True
  encodesAt := fun _ _ _ _ => True
  errorBelongsToFamilyAt := fun _ _ _ => True
  errorActsWithEnvironmentAt := fun _ _ _ _ => True
  amplitudeSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  amplitudeRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => False
  encodedStateRestoredAt := fun _ _ _ _ _ => False
  recoveredSystemIndependentOfEnvironmentAt := fun _ _ _ _ _ _ => False

theorem two_named_recovery_stages_do_not_reduce_arbitrary_error :
    twoStagesWithoutReduction.EstablishedTwoBasisRecoveryAt
        (testModel twoStagesWithoutReduction) ∧
      ¬twoStagesWithoutReduction.EstablishedArbitraryErrorReductionAt
        (testModel twoStagesWithoutReduction) := by
  constructor
  · have amplitude :
        twoStagesWithoutReduction.EstablishedAmplitudeRecoveryAt
          (testModel twoStagesWithoutReduction) := by
      apply
        twoStagesWithoutReduction
          |>.amplitude_calculation_establishes_nonrevealing_amplitude_recovery
      · exact ⟨trivial, trivial, trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · intro _ _
        exact
          ⟨trivial,
            by simp [twoStagesWithoutReduction, testModel, selectedModel, modelAt],
            trivial⟩
    apply
      twoStagesWithoutReduction
        |>.phase_calculation_establishes_complementary_recovery amplitude
    intro _
    exact
      ⟨trivial,
        by simp [twoStagesWithoutReduction, testModel, selectedModel, modelAt],
        trivial⟩
  · intro reduction
    exact reduction.2

def restorationWithoutDecoupling :
    ExactQuantumErrorRecoveryContext
      TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum where
  selectedDescription := .selected
  selectedCode := .selected
  selectedLogicalState := .selected
  selectedEncodedState := .selected
  selectedErrorFamily := .selected
  selectedError := .selected
  selectedAmplitudeSyndrome := .selected
  selectedPhaseSyndrome := .selected
  selectedAmplitudeRecovery := .selected
  selectedPhaseRecovery := .selected
  selectedEnvironment := .selected
  selectedRegime := .selected
  descriptionValidAt := fun _ _ => True
  codeSelectedAt := fun _ _ => True
  arbitraryLogicalStateAt := fun _ _ => True
  encodesAt := fun _ _ _ _ => True
  errorBelongsToFamilyAt := fun _ _ _ => True
  errorActsWithEnvironmentAt := fun _ _ _ _ => True
  amplitudeSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  amplitudeRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => True
  encodedStateRestoredAt := fun _ _ _ _ _ => True
  recoveredSystemIndependentOfEnvironmentAt := fun _ _ _ _ _ _ => False

theorem state_restoration_without_environmental_decoupling_is_incomplete :
    restorationWithoutDecoupling.encodedStateRestoredAt
        .selected .selected .selected .selected .selected ∧
      ¬restorationWithoutDecoupling.EstablishedExactQuantumErrorRecoveryAt
        (testModel restorationWithoutDecoupling) := by
  refine ⟨trivial, ?_⟩
  intro established
  exact
    (restorationWithoutDecoupling
      |>.established_recovery_restores_state_and_decouples_environment
        established).2

/-!
The two explanatory clauses are independent at the framework boundary.
Restoration and environmental decoupling can be declared without any
syndrome/recovery activity, while the complete organized reduction can be
realized without the final environmental-decoupling prediction.
-/

def recoveryOutcomeWithoutStages :
    ExactQuantumErrorRecoveryContext
      TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum :=
  { encodingWithoutSyndrome with
    encodedStateRestoredAt := fun _ _ _ _ _ => True
    recoveredSystemIndependentOfEnvironmentAt := fun _ _ _ _ _ _ => True }

def recoveryOutcomeWithoutStagesModel :
    ExactQuantumErrorRecoveryModel
      TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum :=
  testModel recoveryOutcomeWithoutStages

theorem recovery_outcome_without_recovery_activity_is_not_mechanistic_explanation :
    (recoveryOutcomeWithoutStagesModel.toMechanisticExplanationContext
        |>.predictsPhenomenon
          recoveryOutcomeWithoutStagesModel.selectedExactRecoveryPhenomenon
            recoveryOutcomeWithoutStagesModel.regime) ∧
      ¬(recoveryOutcomeWithoutStagesModel
        |>.DirectMechanisticExactRecoveryExplanationAt) := by
  constructor
  · exact ⟨rfl, rfl, trivial, trivial⟩
  · intro explanation
    rcases explanation.1 with
      ⟨_component, _activity, _organization, _componentIn, activityOf,
        _organized, _produces⟩
    exact activityOf.2.2.2.2.2.1

def restorationWithoutDecouplingModel :
    ExactQuantumErrorRecoveryModel
      TestDescription TestDatum TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum :=
  testModel restorationWithoutDecoupling

theorem organized_reduction_without_environmental_decoupling_is_not_mechanistic_explanation :
    (restorationWithoutDecouplingModel.toMechanisticExplanationContext
        |>.MechanismRealizedFor
          restorationWithoutDecouplingModel.selectedExactRecoveryPhenomenon
            restorationWithoutDecouplingModel.regime) ∧
      ¬(restorationWithoutDecouplingModel
        |>.DirectMechanisticExactRecoveryExplanationAt) := by
  constructor
  · refine
      ⟨restorationWithoutDecouplingModel.selectedTwoBasisRecoveryComponent,
        restorationWithoutDecouplingModel
          |>.selectedSupportedErrorRecoveryActivity,
        restorationWithoutDecouplingModel.selectedEncodedRecoveryOrganization,
        ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, trivial, trivial⟩
    · exact
        ⟨rfl, rfl, rfl, trivial, trivial, trivial,
          by
            intro reveals
            exact reveals,
          trivial, trivial,
          by
            intro reveals
            exact reveals,
          trivial⟩
    · exact ⟨rfl, rfl, trivial, trivial⟩
    · exact ⟨rfl, rfl, rfl, trivial⟩
  · intro explanation
    exact explanation.2.2.2.2

def allClaimsDeclaredTrue :
    ExactQuantumErrorRecoveryInterpretation
      Unit Unit TestDescription TestDatum TestDatum TestDatum TestDatum
        TestDatum TestDatum TestDatum TestDatum TestDatum where
  theoryUsesExactRecoveryModel := fun _ _ => True
  exactRecoveryModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedModelGroundingWithoutRecoveryRoute :
    encodingWithoutSyndrome.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () (testModel encodingWithoutSyndrome) := by
  apply
    encodingWithoutSyndrome.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue
  · exact
      ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _conclusion
    trivial
  · intro _claim _conclusion
    trivial

theorem theory_model_grounding_does_not_supply_recovery_route :
    encodingWithoutSyndrome.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () (testModel encodingWithoutSyndrome) ∧
      ¬encodingWithoutSyndrome.ExactQuantumErrorRecoveryRouteApplicableAt
        (testModel encodingWithoutSyndrome) := by
  refine ⟨selectedModelGroundingWithoutRecoveryRoute, ?_⟩
  intro route
  exact route.2.1.1.1.2.2.1

theorem
    setup_bounded_grounding_does_not_exhibit_nonvacuous_exact_recovery :
    encodingWithoutSyndrome.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () (testModel encodingWithoutSyndrome) ∧
      ¬((testModel encodingWithoutSyndrome)
          |>.NonvacuousExactQuantumErrorRecoveryAt) ∧
        ¬encodingWithoutSyndrome.EstablishedExactQuantumErrorRecoveryAt
          (testModel encodingWithoutSyndrome) := by
  refine ⟨selectedModelGroundingWithoutRecoveryRoute, ?_, ?_⟩
  · intro direct
    rcases direct with
      ⟨_valid, _codeSelected, _arbitraryState, _encodes, _errorInFamily,
        _errorActs, amplitudeId, _rest⟩
    exact amplitudeId
  · intro established
    rcases established.2 with
      ⟨_valid, _codeSelected, _arbitraryState, _encodes, _errorInFamily,
        _errorActs, amplitudeId, _rest⟩
    exact amplitudeId

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    let semantics :=
      encodingWithoutSyndrome.toTheoryModelContext allClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (recoveryTheoryAt () (testModel encodingWithoutSyndrome)) claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (recoveryWorldAt () (testModel encodingWithoutSyndrome)) claim ()) ∧
        ¬encodingWithoutSyndrome.ExactQuantumErrorRecoveryRouteApplicableAt
          (testModel encodingWithoutSyndrome) := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · intro route
      exact route.2.1.1.1.2.2.1

def selectedExactRecoveryContext :
    ExactQuantumErrorRecoveryContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedCode := false
  selectedLogicalState := false
  selectedEncodedState := false
  selectedErrorFamily := false
  selectedError := false
  selectedAmplitudeSyndrome := false
  selectedPhaseSyndrome := false
  selectedAmplitudeRecovery := false
  selectedPhaseRecovery := false
  selectedEnvironment := false
  selectedRegime := false
  descriptionValidAt := fun _ _ => False
  codeSelectedAt := fun _ _ => False
  arbitraryLogicalStateAt := fun _ _ => False
  encodesAt := fun _ _ _ _ => False
  errorBelongsToFamilyAt := fun _ _ _ => False
  errorActsWithEnvironmentAt := fun _ _ _ _ => False
  amplitudeSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => False
  amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  amplitudeRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => False
  phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => False
  phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => False
  twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => False
  encodedStateRestoredAt := fun _ _ _ _ _ => False
  recoveredSystemIndependentOfEnvironmentAt := fun _ _ _ _ _ _ => False

def selectedExactRecoveryModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  selectedExactRecoveryContext.selectedModel

def changedDescriptionModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with description := true }

def changedCodeModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with code := true }

def changedLogicalStateModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with logicalState := true }

def changedEncodedStateModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with encodedState := true }

def changedErrorFamilyModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with errorFamily := true }

def changedErrorModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with error := true }

def changedAmplitudeSyndromeModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with amplitudeSyndrome := true }

def changedPhaseSyndromeModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with phaseSyndrome := true }

def changedAmplitudeRecoveryModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with amplitudeRecovery := true }

def changedPhaseRecoveryModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with phaseRecovery := true }

def changedEnvironmentModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with environment := true }

def changedRegimeModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with regime := true }

def changedDescriptionValidityModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with descriptionValidAt := fun _ _ => True }

def changedCodeSelectionModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with codeSelectedAt := fun _ _ => True }

def changedArbitraryLogicalStateModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    arbitraryLogicalStateAt := fun _ _ => True
  }

def changedEncodingRelationModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedExactRecoveryModel with encodesAt := fun _ _ _ _ => True }

def changedErrorFamilyMembershipModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    errorBelongsToFamilyAt := fun _ _ _ => True
  }

def changedErrorEnvironmentActionModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    errorActsWithEnvironmentAt := fun _ _ _ _ => True
  }

def changedAmplitudeIdentificationModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    amplitudeSyndromeIdentifiesCorrectablePartAt :=
      fun _ _ _ _ => True
  }

def changedAmplitudeRevelationModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => True
  }

def changedAmplitudeRemovalModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    amplitudeRecoveryRemovesIdentifiedPartAt :=
      fun _ _ _ _ _ => True
  }

def changedPhaseIdentificationModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  }

def changedPhaseRevelationModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => True
  }

def changedPhaseRemovalModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  }

def changedTwoBasisReductionModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => True
  }

def changedStateRestorationModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    encodedStateRestoredAt := fun _ _ _ _ _ => True
  }

def changedEnvironmentalIndependenceModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedExactRecoveryModel with
    recoveredSystemIndependentOfEnvironmentAt :=
      fun _ _ _ _ _ _ => True
  }

theorem all_twelve_selected_exact_recovery_indices_are_observable :
    selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        selectedExactRecoveryModel ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedDescriptionModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedCodeModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedLogicalStateModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedEncodedStateModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedErrorFamilyModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedErrorModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeSyndromeModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseSyndromeModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeRecoveryModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseRecoveryModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedEnvironmentModel) ∧
      ¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.code) equal
    simp [changedCodeModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.logicalState) equal
    simp [changedLogicalStateModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.encodedState) equal
    simp [changedEncodedStateModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.errorFamily) equal
    simp [changedErrorFamilyModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.error) equal
    simp [changedErrorModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.amplitudeSyndrome) equal
    simp [changedAmplitudeSyndromeModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.phaseSyndrome) equal
    simp [changedPhaseSyndromeModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.amplitudeRecovery) equal
    simp [changedAmplitudeRecoveryModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.phaseRecovery) equal
    simp [changedPhaseRecoveryModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.environment) equal
    simp [changedEnvironmentModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at changed

theorem all_fifteen_exact_recovery_relation_families_are_observable :
    (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedDescriptionValidityModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedCodeSelectionModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedArbitraryLogicalStateModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedEncodingRelationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedErrorFamilyMembershipModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedErrorEnvironmentActionModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeIdentificationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeRevelationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeRemovalModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseIdentificationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseRevelationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseRemovalModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedTwoBasisReductionModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedStateRestorationModel) ∧
      ¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedEnvironmentalIndependenceModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.descriptionValidAt false false) selected
    simp [changedDescriptionValidityModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.codeSelectedAt false false) selected
    simp [changedCodeSelectionModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.arbitraryLogicalStateAt false false)
        selected
    simp [changedArbitraryLogicalStateModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.encodesAt false false false false) selected
    simp [changedEncodingRelationModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.errorBelongsToFamilyAt false false false)
        selected
    simp [changedErrorFamilyMembershipModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.errorActsWithEnvironmentAt false false false false)
        selected
    simp [changedErrorEnvironmentActionModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.amplitudeSyndromeIdentifiesCorrectablePartAt
            false false false false)
        selected
    simp [changedAmplitudeIdentificationModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.amplitudeSyndromeRevealsLogicalStateAt false false false)
        selected
    simp [changedAmplitudeRevelationModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.amplitudeRecoveryRemovesIdentifiedPartAt
            false false false false false)
        selected
    simp [changedAmplitudeRemovalModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.phaseSyndromeIdentifiesCorrectablePartAt
            false false false false)
        selected
    simp [changedPhaseIdentificationModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.phaseSyndromeRevealsLogicalStateAt false false false)
        selected
    simp [changedPhaseRevelationModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.phaseRecoveryRemovesIdentifiedPartAt
            false false false false false)
        selected
    simp [changedPhaseRemovalModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.twoBasisRecoveryReducesArbitraryErrorAt
            false false false false false)
        selected
    simp [changedTwoBasisReductionModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.encodedStateRestoredAt false false false false false)
        selected
    simp [changedStateRestorationModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.recoveredSystemIndependentOfEnvironmentAt
            false false false false false false)
        selected
    simp [changedEnvironmentalIndependenceModel, selectedExactRecoveryModel,
      selectedExactRecoveryContext, selectedModel, modelAt] at atFalse

theorem selected_exact_recovery_indices_and_relations_are_not_semantically_inert :
    (selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        selectedExactRecoveryModel ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedDescriptionModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedCodeModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedLogicalStateModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedEncodedStateModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedErrorFamilyModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedErrorModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeSyndromeModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseSyndromeModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeRecoveryModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseRecoveryModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedEnvironmentModel) ∧
      ¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedRegimeModel) ∧
    ((¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedDescriptionValidityModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedCodeSelectionModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedArbitraryLogicalStateModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedEncodingRelationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedErrorFamilyMembershipModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedErrorEnvironmentActionModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeIdentificationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeRevelationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedAmplitudeRemovalModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseIdentificationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseRevelationModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedPhaseRemovalModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedTwoBasisReductionModel) ∧
      (¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedStateRestorationModel) ∧
      ¬selectedExactRecoveryContext.SelectedExactRecoverySemanticsAt
        changedEnvironmentalIndependenceModel) :=
  ⟨all_twelve_selected_exact_recovery_indices_are_observable,
    all_fifteen_exact_recovery_relation_families_are_observable⟩

theorem implication_valued_calculations_without_encoding_are_not_directly_nonvacuous :
    selectedExactRecoveryContext.AmplitudeRecoveryCalculationAt
        selectedExactRecoveryModel ∧
      selectedExactRecoveryContext.PhaseRecoveryCalculationAt
          selectedExactRecoveryModel ∧
        selectedExactRecoveryContext.ArbitraryErrorReductionCalculationAt
            selectedExactRecoveryModel ∧
          selectedExactRecoveryContext.ExactRestorationCalculationAt
              selectedExactRecoveryModel ∧
            ¬(selectedExactRecoveryModel
              |>.NonvacuousExactQuantumErrorRecoveryAt) ∧
              ¬selectedExactRecoveryContext.EstablishedExactQuantumErrorRecoveryAt
                selectedExactRecoveryModel := by
  simp [ExactQuantumErrorRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt,
    ExactQuantumErrorRecoveryContext.AmplitudeRecoveryCalculationAt,
    ExactQuantumErrorRecoveryContext.PhaseRecoveryCalculationAt,
    ExactQuantumErrorRecoveryContext.ArbitraryErrorReductionCalculationAt,
    ExactQuantumErrorRecoveryContext.ExactRestorationCalculationAt,
    ExactQuantumErrorRecoveryContext.EstablishedAmplitudeRecoveryAt,
    ExactQuantumErrorRecoveryContext.EstablishedTwoBasisRecoveryAt,
    ExactQuantumErrorRecoveryContext.EstablishedArbitraryErrorReductionAt,
    ExactQuantumErrorRecoveryContext.EstablishedExactQuantumErrorRecoveryAt,
    ExactQuantumErrorRecoveryContext.SelectedEncodingAt,
    selectedExactRecoveryModel, selectedExactRecoveryContext, selectedModel,
    modelAt]

inductive DirectExactRecoveryIndex where
  | description
  | code
  | logicalState
  | encodedState
  | errorFamily
  | error
  | amplitudeSyndrome
  | phaseSyndrome
  | amplitudeRecovery
  | phaseRecovery
  | environment
  | regime
deriving DecidableEq, Repr

inductive DirectExactRecoveryRelation where
  | descriptionValidity
  | codeSelection
  | arbitraryLogicalState
  | encoding
  | errorFamilyMembership
  | errorEnvironmentAction
  | amplitudeIdentification
  | amplitudeRevelation
  | amplitudeRemoval
  | phaseIdentification
  | phaseRevelation
  | phaseRemoval
  | twoBasisReduction
  | stateRestoration
  | environmentalIndependence
deriving DecidableEq, Repr

def directExactRecoveryContext :
    ExactQuantumErrorRecoveryContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedCode := false
  selectedLogicalState := false
  selectedEncodedState := false
  selectedErrorFamily := false
  selectedError := false
  selectedAmplitudeSyndrome := false
  selectedPhaseSyndrome := false
  selectedAmplitudeRecovery := false
  selectedPhaseRecovery := false
  selectedEnvironment := false
  selectedRegime := false
  descriptionValidAt := fun description regime =>
    description = false ∧ regime = false
  codeSelectedAt := fun code regime =>
    code = false ∧ regime = false
  arbitraryLogicalStateAt := fun logicalState regime =>
    logicalState = false ∧ regime = false
  encodesAt := fun code logicalState encodedState regime =>
    code = false ∧ logicalState = false ∧ encodedState = false ∧
      regime = false
  errorBelongsToFamilyAt := fun error errorFamily regime =>
    error = false ∧ errorFamily = false ∧ regime = false
  errorActsWithEnvironmentAt := fun error encodedState environment regime =>
    error = false ∧ encodedState = false ∧ environment = false ∧
      regime = false
  amplitudeSyndromeIdentifiesCorrectablePartAt :=
    fun syndrome error code regime =>
      syndrome = false ∧ error = false ∧ code = false ∧ regime = false
  amplitudeSyndromeRevealsLogicalStateAt :=
    fun syndrome logicalState regime =>
      syndrome = true ∨ logicalState = true ∨ regime = true
  amplitudeRecoveryRemovesIdentifiedPartAt :=
    fun recovery syndrome error encodedState regime =>
      recovery = false ∧ syndrome = false ∧ error = false ∧
        encodedState = false ∧ regime = false
  phaseSyndromeIdentifiesCorrectablePartAt :=
    fun syndrome error code regime =>
      syndrome = false ∧ error = false ∧ code = false ∧ regime = false
  phaseSyndromeRevealsLogicalStateAt :=
    fun syndrome logicalState regime =>
      syndrome = true ∨ logicalState = true ∨ regime = true
  phaseRecoveryRemovesIdentifiedPartAt :=
    fun recovery syndrome error encodedState regime =>
      recovery = false ∧ syndrome = false ∧ error = false ∧
        encodedState = false ∧ regime = false
  twoBasisRecoveryReducesArbitraryErrorAt :=
    fun amplitudeRecovery phaseRecovery error encodedState regime =>
      amplitudeRecovery = false ∧ phaseRecovery = false ∧ error = false ∧
        encodedState = false ∧ regime = false
  encodedStateRestoredAt :=
    fun amplitudeRecovery phaseRecovery error encodedState regime =>
      amplitudeRecovery = false ∧ phaseRecovery = false ∧ error = false ∧
        encodedState = false ∧ regime = false
  recoveredSystemIndependentOfEnvironmentAt :=
    fun amplitudeRecovery phaseRecovery error encodedState environment regime =>
      amplitudeRecovery = false ∧ phaseRecovery = false ∧ error = false ∧
        encodedState = false ∧ environment = false ∧ regime = false

def directExactRecoveryModel :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  directExactRecoveryContext.selectedModel

def allBoolRecoveryClaimsDeclaredTrue :
    ExactQuantumErrorRecoveryInterpretation
      Unit Unit Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  theoryUsesExactRecoveryModel := fun _ _ => True
  exactRecoveryModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def outputsWithoutSelectedRecoveryContext :
    ExactQuantumErrorRecoveryContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedCode := false
  selectedLogicalState := false
  selectedEncodedState := false
  selectedErrorFamily := false
  selectedError := false
  selectedAmplitudeSyndrome := false
  selectedPhaseSyndrome := false
  selectedAmplitudeRecovery := false
  selectedPhaseRecovery := false
  selectedEnvironment := false
  selectedRegime := false
  descriptionValidAt := fun _ _ => True
  codeSelectedAt := fun _ _ => True
  arbitraryLogicalStateAt := fun _ _ => True
  encodesAt := fun _ _ _ _ => True
  errorBelongsToFamilyAt := fun _ _ _ => True
  errorActsWithEnvironmentAt := fun _ _ _ _ => True
  amplitudeSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  amplitudeRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => True
  phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => True
  twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => True
  encodedStateRestoredAt := fun _ _ _ _ _ => True
  recoveredSystemIndependentOfEnvironmentAt := fun _ _ _ _ _ _ => True

def outputsWithoutSelectedRecoveryModel :=
  outputsWithoutSelectedRecoveryContext.modelAt
    true false false false false false false false false false false false

theorem absent_recovery_setup_cannot_supply_theory_model_grounding :
    ¬selectedExactRecoveryContext.TheoryModelGroundingAt
      allBoolRecoveryClaimsDeclaredTrue () () selectedExactRecoveryModel := by
  intro grounding
  have setup :
      selectedExactRecoveryContext.SelectedRecoverySetupAt
        selectedExactRecoveryModel :=
    selectedExactRecoveryContext
      |>.theory_model_grounding_exposes_selected_recovery_setup grounding
  exact setup.2.1.1

theorem recovery_outputs_without_selected_setup_cannot_ground :
    outputsWithoutSelectedRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt ∧
      ¬outputsWithoutSelectedRecoveryContext.SelectedRecoverySetupAt
        outputsWithoutSelectedRecoveryModel ∧
      ¬outputsWithoutSelectedRecoveryContext.TheoryModelGroundingAt
        allBoolRecoveryClaimsDeclaredTrue () ()
          outputsWithoutSelectedRecoveryModel := by
  have direct :
      outputsWithoutSelectedRecoveryModel
        |>.NonvacuousExactQuantumErrorRecoveryAt := by
    simp [ExactQuantumErrorRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt,
      outputsWithoutSelectedRecoveryModel,
      outputsWithoutSelectedRecoveryContext, modelAt]
  have notSelectedSetup :
      ¬outputsWithoutSelectedRecoveryContext.SelectedRecoverySetupAt
        outputsWithoutSelectedRecoveryModel := by
    intro setup
    have selectedDescription := congrArg
      ExactQuantumErrorRecoveryModel.description setup.1
    simp [outputsWithoutSelectedRecoveryModel,
      outputsWithoutSelectedRecoveryContext, selectedModel, modelAt] at selectedDescription
  refine ⟨direct, notSelectedSetup, ?_⟩
  intro grounding
  exact notSelectedSetup
    (outputsWithoutSelectedRecoveryContext
      |>.theory_model_grounding_exposes_selected_recovery_setup grounding)

def modelWithChangedDirectExactRecoveryIndex
    (index : DirectExactRecoveryIndex) :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  match index with
  | .description => { directExactRecoveryModel with description := true }
  | .code => { directExactRecoveryModel with code := true }
  | .logicalState => { directExactRecoveryModel with logicalState := true }
  | .encodedState => { directExactRecoveryModel with encodedState := true }
  | .errorFamily => { directExactRecoveryModel with errorFamily := true }
  | .error => { directExactRecoveryModel with error := true }
  | .amplitudeSyndrome =>
      { directExactRecoveryModel with amplitudeSyndrome := true }
  | .phaseSyndrome =>
      { directExactRecoveryModel with phaseSyndrome := true }
  | .amplitudeRecovery =>
      { directExactRecoveryModel with amplitudeRecovery := true }
  | .phaseRecovery =>
      { directExactRecoveryModel with phaseRecovery := true }
  | .environment => { directExactRecoveryModel with environment := true }
  | .regime => { directExactRecoveryModel with regime := true }

def modelWithChangedDirectExactRecoveryRelation
    (relation : DirectExactRecoveryRelation) :
    ExactQuantumErrorRecoveryModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .descriptionValidity =>
      { directExactRecoveryModel with descriptionValidAt := fun _ _ => False }
  | .codeSelection =>
      { directExactRecoveryModel with codeSelectedAt := fun _ _ => False }
  | .arbitraryLogicalState =>
      {
        directExactRecoveryModel with
        arbitraryLogicalStateAt := fun _ _ => False
      }
  | .encoding =>
      { directExactRecoveryModel with encodesAt := fun _ _ _ _ => False }
  | .errorFamilyMembership =>
      {
        directExactRecoveryModel with
        errorBelongsToFamilyAt := fun _ _ _ => False
      }
  | .errorEnvironmentAction =>
      {
        directExactRecoveryModel with
        errorActsWithEnvironmentAt := fun _ _ _ _ => False
      }
  | .amplitudeIdentification =>
      {
        directExactRecoveryModel with
        amplitudeSyndromeIdentifiesCorrectablePartAt :=
          fun _ _ _ _ => False
      }
  | .amplitudeRevelation =>
      {
        directExactRecoveryModel with
        amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => True
      }
  | .amplitudeRemoval =>
      {
        directExactRecoveryModel with
        amplitudeRecoveryRemovesIdentifiedPartAt :=
          fun _ _ _ _ _ => False
      }
  | .phaseIdentification =>
      {
        directExactRecoveryModel with
        phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => False
      }
  | .phaseRevelation =>
      {
        directExactRecoveryModel with
        phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => True
      }
  | .phaseRemoval =>
      {
        directExactRecoveryModel with
        phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => False
      }
  | .twoBasisReduction =>
      {
        directExactRecoveryModel with
        twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => False
      }
  | .stateRestoration =>
      {
        directExactRecoveryModel with
        encodedStateRestoredAt := fun _ _ _ _ _ => False
      }
  | .environmentalIndependence =>
      {
        directExactRecoveryModel with
        recoveredSystemIndependentOfEnvironmentAt :=
          fun _ _ _ _ _ _ => False
      }

theorem direct_model_exhibits_nonvacuous_exact_quantum_error_recovery :
    directExactRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt := by
  simp [ExactQuantumErrorRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt,
    directExactRecoveryModel, directExactRecoveryContext, selectedModel,
    modelAt]

/-!
The complete common route and ordinary recovery mechanism do not determine
whether Calderbank-Shor's nested-code Fourier decoding, Steane's coset
parity-check construction, or another paper-local derivation obtained.
-/
theorem
    completed_exact_recovery_route_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation :
    directExactRecoveryContext.EstablishedExactQuantumErrorRecoveryAt
        directExactRecoveryModel ∧
      directExactRecoveryContext.ExactQuantumErrorRecoveryRouteApplicableAt
          directExactRecoveryModel ∧
        directExactRecoveryModel.DirectMechanisticExactRecoveryExplanationAt ∧
          ¬directExactRecoveryModel.DirectSourceMechanisticExactRecoveryExplanationAt
            () (fun _ : Unit => False) := by
  have established :
      directExactRecoveryContext.EstablishedExactQuantumErrorRecoveryAt
        directExactRecoveryModel :=
    ⟨rfl, direct_model_exhibits_nonvacuous_exact_quantum_error_recovery⟩
  have route :=
    directExactRecoveryContext.established_recovery_exposes_complete_route
      established
  have ordinary :=
    directExactRecoveryModel
      |>.nonvacuous_exact_recovery_realizes_mechanistic_explanation
        direct_model_exhibits_nonvacuous_exact_quantum_error_recovery
  refine ⟨established, route, ordinary, ?_⟩
  intro sourced
  exact
    directExactRecoveryModel
      |>.source_mechanistic_exact_recovery_explanation_exposes_derivation
        sourced

theorem every_selected_exact_recovery_index_directly_changes_nonvacuous_recovery :
    ∀ index : DirectExactRecoveryIndex,
      directExactRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt ∧
        ¬(modelWithChangedDirectExactRecoveryIndex index
          |>.NonvacuousExactQuantumErrorRecoveryAt) := by
  intro index
  cases index <;>
    simp [ExactQuantumErrorRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt,
      modelWithChangedDirectExactRecoveryIndex, directExactRecoveryModel,
      directExactRecoveryContext, selectedModel, modelAt]

theorem every_exact_recovery_relation_directly_changes_nonvacuous_recovery :
    ∀ relation : DirectExactRecoveryRelation,
      directExactRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt ∧
        ¬(modelWithChangedDirectExactRecoveryRelation relation
          |>.NonvacuousExactQuantumErrorRecoveryAt) := by
  intro relation
  cases relation <;>
    simp [ExactQuantumErrorRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt,
      modelWithChangedDirectExactRecoveryRelation, directExactRecoveryModel,
      directExactRecoveryContext, selectedModel, modelAt]

theorem all_twenty_seven_exact_recovery_model_components_directly_change_nonvacuous_recovery :
    directExactRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt ∧
      (∀ index : DirectExactRecoveryIndex,
        ¬(modelWithChangedDirectExactRecoveryIndex index
          |>.NonvacuousExactQuantumErrorRecoveryAt)) ∧
        ∀ relation : DirectExactRecoveryRelation,
          ¬(modelWithChangedDirectExactRecoveryRelation relation
            |>.NonvacuousExactQuantumErrorRecoveryAt) := by
  constructor
  · exact direct_model_exhibits_nonvacuous_exact_quantum_error_recovery
  constructor
  · intro index
    exact
      (every_selected_exact_recovery_index_directly_changes_nonvacuous_recovery
        index).2
  · intro relation
    exact
      (every_exact_recovery_relation_directly_changes_nonvacuous_recovery
        relation).2

inductive PhysicalRecoveryDescription where
  | nestedCss
  | cosetControl
deriving DecidableEq, Repr

inductive PhysicalRecoveryCode where
  | nestedCode
  | cosetCode
deriving DecidableEq, Repr

inductive PhysicalRecoveryLogicalState where
  | logicalProtected
  | controlLogicalProtected
deriving DecidableEq, Repr

inductive PhysicalRecoveryEncodedState where
  | nestedBlock
  | cosetBlock
deriving DecidableEq, Repr

inductive PhysicalRecoveryErrorFamily where
  | supportedPauli
  | controlSupported
deriving DecidableEq, Repr

inductive PhysicalRecoveryError where
  | combinedAmplitudePhase
  | controlError
deriving DecidableEq, Repr

inductive PhysicalRecoverySyndrome where
  | amplitude
  | phase
  | controlAmplitude
  | controlPhase
deriving DecidableEq, Repr

inductive PhysicalRecoveryOperation where
  | amplitudeRepair
  | phaseRepair
  | controlAmplitudeRepair
  | controlPhaseRepair
deriving DecidableEq, Repr

inductive PhysicalRecoveryEnvironment where
  | coupledAncilla
  | controlAncilla
deriving DecidableEq, Repr

inductive PhysicalRecoveryRegime where
  | selected
  | control
deriving DecidableEq, Repr

def physicalExactRecoveryContext :
    ExactQuantumErrorRecoveryContext
      PhysicalRecoveryDescription PhysicalRecoveryCode
        PhysicalRecoveryLogicalState PhysicalRecoveryEncodedState
          PhysicalRecoveryErrorFamily PhysicalRecoveryError
            PhysicalRecoverySyndrome PhysicalRecoveryOperation
              PhysicalRecoveryEnvironment PhysicalRecoveryRegime where
  selectedDescription := .nestedCss
  selectedCode := .nestedCode
  selectedLogicalState := .logicalProtected
  selectedEncodedState := .nestedBlock
  selectedErrorFamily := .supportedPauli
  selectedError := .combinedAmplitudePhase
  selectedAmplitudeSyndrome := .amplitude
  selectedPhaseSyndrome := .phase
  selectedAmplitudeRecovery := .amplitudeRepair
  selectedPhaseRecovery := .phaseRepair
  selectedEnvironment := .coupledAncilla
  selectedRegime := .selected
  descriptionValidAt
    | .nestedCss, .selected => True
    | .cosetControl, .control => True
    | _, _ => False
  codeSelectedAt
    | .nestedCode, .selected => True
    | .cosetCode, .control => True
    | _, _ => False
  arbitraryLogicalStateAt
    | .logicalProtected, .selected => True
    | .controlLogicalProtected, .control => True
    | _, _ => False
  encodesAt
    | .nestedCode, .logicalProtected, .nestedBlock, .selected => True
    | .cosetCode, .controlLogicalProtected, .cosetBlock, .control => True
    | _, _, _, _ => False
  errorBelongsToFamilyAt
    | .combinedAmplitudePhase, .supportedPauli, .selected => True
    | .controlError, .controlSupported, .control => True
    | _, _, _ => False
  errorActsWithEnvironmentAt
    | .combinedAmplitudePhase, .nestedBlock, .coupledAncilla, .selected => True
    | .controlError, .cosetBlock, .controlAncilla, .control => True
    | _, _, _, _ => False
  amplitudeSyndromeIdentifiesCorrectablePartAt
    | .amplitude, .combinedAmplitudePhase, .nestedCode, .selected => True
    | .controlAmplitude, .controlError, .cosetCode, .control => True
    | _, _, _, _ => False
  amplitudeSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  amplitudeRecoveryRemovesIdentifiedPartAt
    | .amplitudeRepair, .amplitude, .combinedAmplitudePhase,
        .nestedBlock, .selected => True
    | .controlAmplitudeRepair, .controlAmplitude, .controlError,
        .cosetBlock, .control => True
    | _, _, _, _, _ => False
  phaseSyndromeIdentifiesCorrectablePartAt
    | .phase, .combinedAmplitudePhase, .nestedCode, .selected => True
    | .controlPhase, .controlError, .cosetCode, .control => True
    | _, _, _, _ => False
  phaseSyndromeRevealsLogicalStateAt := fun _ _ _ => False
  phaseRecoveryRemovesIdentifiedPartAt
    | .phaseRepair, .phase, .combinedAmplitudePhase,
        .nestedBlock, .selected => True
    | .controlPhaseRepair, .controlPhase, .controlError,
        .cosetBlock, .control => True
    | _, _, _, _, _ => False
  twoBasisRecoveryReducesArbitraryErrorAt
    | .amplitudeRepair, .phaseRepair, .combinedAmplitudePhase,
        .nestedBlock, .selected => True
    | .controlAmplitudeRepair, .controlPhaseRepair, .controlError,
        .cosetBlock, .control => True
    | _, _, _, _, _ => False
  encodedStateRestoredAt
    | .amplitudeRepair, .phaseRepair, .combinedAmplitudePhase,
        .nestedBlock, .selected => True
    | .controlAmplitudeRepair, .controlPhaseRepair, .controlError,
        .cosetBlock, .control => True
    | _, _, _, _, _ => False
  recoveredSystemIndependentOfEnvironmentAt
    | .amplitudeRepair, .phaseRepair, .combinedAmplitudePhase,
        .nestedBlock, .coupledAncilla, .selected => True
    | .controlAmplitudeRepair, .controlPhaseRepair, .controlError,
        .cosetBlock, .controlAncilla, .control => True
    | _, _, _, _, _, _ => False

def physicalExactRecoveryModel := physicalExactRecoveryContext.selectedModel

def physicalAmplitudeRecoveryOnlyContext :
    ExactQuantumErrorRecoveryContext
      PhysicalRecoveryDescription PhysicalRecoveryCode
        PhysicalRecoveryLogicalState PhysicalRecoveryEncodedState
          PhysicalRecoveryErrorFamily PhysicalRecoveryError
            PhysicalRecoverySyndrome PhysicalRecoveryOperation
              PhysicalRecoveryEnvironment PhysicalRecoveryRegime :=
  { physicalExactRecoveryContext with
      phaseSyndromeIdentifiesCorrectablePartAt := fun _ _ _ _ => False
      phaseRecoveryRemovesIdentifiedPartAt := fun _ _ _ _ _ => False
      twoBasisRecoveryReducesArbitraryErrorAt := fun _ _ _ _ _ => False
      encodedStateRestoredAt := fun _ _ _ _ _ => False
      recoveredSystemIndependentOfEnvironmentAt :=
        fun _ _ _ _ _ _ => False }

def physicalAmplitudeRecoveryOnlyModel :=
  physicalAmplitudeRecoveryOnlyContext.selectedModel

def physicalLogicalStateRevealedContext :
    ExactQuantumErrorRecoveryContext
      PhysicalRecoveryDescription PhysicalRecoveryCode
        PhysicalRecoveryLogicalState PhysicalRecoveryEncodedState
          PhysicalRecoveryErrorFamily PhysicalRecoveryError
            PhysicalRecoverySyndrome PhysicalRecoveryOperation
              PhysicalRecoveryEnvironment PhysicalRecoveryRegime :=
  { physicalExactRecoveryContext with
      amplitudeSyndromeRevealsLogicalStateAt
        | .amplitude, .logicalProtected, .selected => True
        | _, _, _ => False }

def physicalLogicalStateRevealedModel :=
  physicalLogicalStateRevealedContext.selectedModel

def cosetRecoveryControlContext :
    ExactQuantumErrorRecoveryContext
      PhysicalRecoveryDescription PhysicalRecoveryCode
        PhysicalRecoveryLogicalState PhysicalRecoveryEncodedState
          PhysicalRecoveryErrorFamily PhysicalRecoveryError
            PhysicalRecoverySyndrome PhysicalRecoveryOperation
              PhysicalRecoveryEnvironment PhysicalRecoveryRegime :=
  { physicalExactRecoveryContext with
      selectedDescription := .cosetControl
      selectedCode := .cosetCode
      selectedLogicalState := .controlLogicalProtected
      selectedEncodedState := .cosetBlock
      selectedErrorFamily := .controlSupported
      selectedError := .controlError
      selectedAmplitudeSyndrome := .controlAmplitude
      selectedPhaseSyndrome := .controlPhase
      selectedAmplitudeRecovery := .controlAmplitudeRepair
      selectedPhaseRecovery := .controlPhaseRepair
      selectedEnvironment := .controlAncilla
      selectedRegime := .control }

def cosetRecoveryControlModel := cosetRecoveryControlContext.selectedModel

theorem
    exact_recovery_distinguishes_syndromes_repairs_encodings_and_nonrevealing_controls :
    physicalExactRecoveryModel.amplitudeSyndrome ≠
        physicalExactRecoveryModel.phaseSyndrome ∧
      physicalExactRecoveryModel.amplitudeRecovery ≠
          physicalExactRecoveryModel.phaseRecovery ∧
        physicalExactRecoveryModel.encodedState ≠
            cosetRecoveryControlModel.encodedState ∧
          physicalAmplitudeRecoveryOnlyContext.EstablishedAmplitudeRecoveryAt
              physicalAmplitudeRecoveryOnlyModel ∧
            ¬physicalAmplitudeRecoveryOnlyContext.EstablishedTwoBasisRecoveryAt
                physicalAmplitudeRecoveryOnlyModel ∧
              physicalLogicalStateRevealedModel.amplitudeSyndromeIdentifiesCorrectablePartAt
                  .amplitude .combinedAmplitudePhase .nestedCode .selected ∧
                physicalLogicalStateRevealedModel.amplitudeSyndromeRevealsLogicalStateAt
                    .amplitude .logicalProtected .selected ∧
                  ¬physicalLogicalStateRevealedContext.EstablishedAmplitudeRecoveryAt
                      physicalLogicalStateRevealedModel ∧
                    physicalExactRecoveryContext.EstablishedExactQuantumErrorRecoveryAt
                        physicalExactRecoveryModel ∧
                      cosetRecoveryControlContext.EstablishedExactQuantumErrorRecoveryAt
                          cosetRecoveryControlModel := by
  simp [physicalExactRecoveryModel, physicalExactRecoveryContext,
    physicalAmplitudeRecoveryOnlyContext, physicalAmplitudeRecoveryOnlyModel,
    physicalLogicalStateRevealedContext, physicalLogicalStateRevealedModel,
    cosetRecoveryControlContext, cosetRecoveryControlModel,
    EstablishedAmplitudeRecoveryAt, EstablishedTwoBasisRecoveryAt,
    EstablishedExactQuantumErrorRecoveryAt, SelectedEncodingAt,
    DeclaredCorrectableErrorAt,
    ExactQuantumErrorRecoveryModel.NonrevealingAmplitudeRecoveryAt,
    ExactQuantumErrorRecoveryModel.NonrevealingPhaseRecoveryAt,
    ExactQuantumErrorRecoveryModel.NonvacuousExactQuantumErrorRecoveryAt,
    SelectedExactRecoverySemanticsAt, selectedModel, modelAt]


open PhysicsLogic.Philosophy.EpistemicStatus

structure NoCloningCompatibleRecoveryHandoff where
  recoveryModel :
    ExactQuantumErrorRecoveryModel
      PhysicalRecoveryDescription PhysicalRecoveryCode
        PhysicalRecoveryLogicalState PhysicalRecoveryEncodedState
          PhysicalRecoveryErrorFamily PhysicalRecoveryError
            PhysicalRecoverySyndrome PhysicalRecoveryOperation
              PhysicalRecoveryEnvironment PhysicalRecoveryRegime
  replicationModel :
    LinearStateReplicationModel
      LinearStateReplicationContext.Countermodels.PhysicalReplicationDescription
        LinearStateReplicationContext.Countermodels.PhysicalReplicationSystem
          LinearStateReplicationContext.Countermodels.PhysicalReplicationState
            LinearStateReplicationContext.Countermodels.PhysicalReplicationDevice
              LinearStateReplicationContext.Countermodels.PhysicalReplicationMachine
                LinearStateReplicationContext.Countermodels.PhysicalReplicationOutput
                  LinearStateReplicationContext.Countermodels.PhysicalReplicationRegime
  encodingSpreadsUnknownState : Bool
  syndromeDisclosesUnknownState : Bool
  recoveryProducesUniversalClone : Bool

def SelectedNoCloningRecoveryEncodingHandoffAt
    (handoff : NoCloningCompatibleRecoveryHandoff) : Prop :=
  handoff.encodingSpreadsUnknownState = true ∧
    handoff.syndromeDisclosesUnknownState = false ∧
      handoff.recoveryProducesUniversalClone = false

def NonvacuousNoCloningCompatibleExactRecoveryAt
    (handoff : NoCloningCompatibleRecoveryHandoff) : Prop :=
  handoff.recoveryModel.NonvacuousExactQuantumErrorRecoveryAt ∧
    handoff.replicationModel.NonvacuousLinearStateReplicationObstructionAt ∧
      SelectedNoCloningRecoveryEncodingHandoffAt handoff

theorem no_cloning_and_exact_recovery_realize_compatible_composition
    (handoff : NoCloningCompatibleRecoveryHandoff)
    (recovery : handoff.recoveryModel.NonvacuousExactQuantumErrorRecoveryAt)
    (noCloning :
      handoff.replicationModel.NonvacuousLinearStateReplicationObstructionAt)
    (encodingHandoff : SelectedNoCloningRecoveryEncodingHandoffAt handoff) :
    NonvacuousNoCloningCompatibleExactRecoveryAt handoff :=
  ⟨recovery, noCloning, encodingHandoff⟩

theorem composed_quantum_recovery_retains_no_cloning_and_noncopying_encoding
    (handoff : NoCloningCompatibleRecoveryHandoff)
    (composed : NonvacuousNoCloningCompatibleExactRecoveryAt handoff) :
    handoff.replicationModel.NonvacuousLinearStateReplicationObstructionAt ∧
      handoff.encodingSpreadsUnknownState = true ∧
        handoff.recoveryProducesUniversalClone = false :=
  ⟨composed.2.1, composed.2.2.1, composed.2.2.2.2⟩

def physicalCalderbankNoCloningCompatibleRecoveryHandoff :
    NoCloningCompatibleRecoveryHandoff where
  recoveryModel := physicalExactRecoveryModel
  replicationModel :=
    LinearStateReplicationContext.Countermodels.physicalPolarizationReplicationModel
  encodingSpreadsUnknownState := true
  syndromeDisclosesUnknownState := false
  recoveryProducesUniversalClone := false

def physicalSteaneNoCloningCompatibleRecoveryHandoff :
    NoCloningCompatibleRecoveryHandoff where
  recoveryModel := cosetRecoveryControlModel
  replicationModel :=
    LinearStateReplicationContext.Countermodels.nonorthogonalReplicationControlModel
  encodingSpreadsUnknownState := true
  syndromeDisclosesUnknownState := false
  recoveryProducesUniversalClone := false

def physicalDuplicatingRecoveryHandoff :=
  { physicalCalderbankNoCloningCompatibleRecoveryHandoff with
    recoveryProducesUniversalClone := true }

def physicalRevealingRecoveryHandoff :=
  { physicalCalderbankNoCloningCompatibleRecoveryHandoff with
    syndromeDisclosesUnknownState := true }

theorem physical_calderbank_no_cloning_compatible_recovery_is_nonvacuous :
    NonvacuousNoCloningCompatibleExactRecoveryAt
      physicalCalderbankNoCloningCompatibleRecoveryHandoff := by
  obtain ⟨_, _, _, _, _, _, _, _, recovery, _⟩ :=
    exact_recovery_distinguishes_syndromes_repairs_encodings_and_nonrevealing_controls
  obtain ⟨_, _, _, _, _, _, _, _, _, obstruction, _⟩ :=
    LinearStateReplicationContext.Countermodels.quantum_no_cloning_distinguishes_basis_superposition_outputs_devices_and_controls
  apply no_cloning_and_exact_recovery_realize_compatible_composition
  · exact recovery.2
  · exact obstruction.2
  · simp [SelectedNoCloningRecoveryEncodingHandoffAt,
      physicalCalderbankNoCloningCompatibleRecoveryHandoff]

theorem physical_steane_no_cloning_compatible_recovery_is_nonvacuous :
    NonvacuousNoCloningCompatibleExactRecoveryAt
      physicalSteaneNoCloningCompatibleRecoveryHandoff := by
  obtain ⟨_, _, _, _, _, _, _, _, _, recovery⟩ :=
    exact_recovery_distinguishes_syndromes_repairs_encodings_and_nonrevealing_controls
  obtain ⟨_, _, _, _, _, _, _, _, _, _, obstruction⟩ :=
    LinearStateReplicationContext.Countermodels.quantum_no_cloning_distinguishes_basis_superposition_outputs_devices_and_controls
  apply no_cloning_and_exact_recovery_realize_compatible_composition
  · exact recovery.2
  · exact obstruction.2
  · simp [SelectedNoCloningRecoveryEncodingHandoffAt,
      physicalSteaneNoCloningCompatibleRecoveryHandoff]

inductive PhysicalQuantumCodeSource where
  | calderbankShor1996NestedDualCodes
  | steane1996CosetParityChecks
deriving DecidableEq, Repr

inductive PhysicalQuantumCodeConstruction where
  | nestedDualFourierDecoding
  | complementaryCosetParityDecoding
deriving DecidableEq, Repr

inductive PhysicalQuantumCodeClaim where
  | boundedExactRecoveryEstablished
  | noCloningForbidsQuantumErrorCorrection
  | encodedUnknownStateIsUniversallyCloned
  | errorSyndromeMeasuresLogicalAmplitudes
  | singleBasisCorrectsArbitraryCoherentError
  | arbitrarilyManyErrorsCorrected
  | unequalDistanceExistenceUnconditionallyProved
  | faultTolerantComputationEstablished
  | channelCapacitySaturated
deriving DecidableEq, Repr

structure PhysicalSevenBitWord where
  bit0 : Bool
  bit1 : Bool
  bit2 : Bool
  bit3 : Bool
  bit4 : Bool
  bit5 : Bool
  bit6 : Bool
deriving DecidableEq, Repr

structure PhysicalThreeBitSyndrome where
  first : Bool
  second : Bool
  third : Bool
deriving DecidableEq, Repr

inductive PhysicalParityCheckRow where
  | first
  | second
  | third
deriving DecidableEq, Repr

inductive PhysicalCssDualWordIndex where
  | zero
  | first
  | second
  | third
  | firstSecond
  | firstThird
  | secondThird
  | firstSecondThird
deriving DecidableEq, Repr

inductive PhysicalCssLogicalCoset where
  | zero
  | one
deriving DecidableEq, Repr

inductive PhysicalSevenQubitError where
  | noError
  | firstQubit
  | secondQubit
  | thirdQubit
  | fourthQubit
  | fifthQubit
  | sixthQubit
  | seventhQubit
deriving DecidableEq, Repr

inductive PhysicalCssCorrectionBasis where
  | computational
  | complementary
deriving DecidableEq, Repr

structure PhysicalRecordedCssSyndrome where
  basis : PhysicalCssCorrectionBasis
  value : PhysicalThreeBitSyndrome
deriving DecidableEq, Repr

def physicalBitXor : Bool → Bool → Bool
  | false, value => value
  | true, false => true
  | true, true => false

def physicalSevenBitXor
    (first second : PhysicalSevenBitWord) : PhysicalSevenBitWord :=
  ⟨physicalBitXor first.bit0 second.bit0,
    physicalBitXor first.bit1 second.bit1,
    physicalBitXor first.bit2 second.bit2,
    physicalBitXor first.bit3 second.bit3,
    physicalBitXor first.bit4 second.bit4,
    physicalBitXor first.bit5 second.bit5,
    physicalBitXor first.bit6 second.bit6⟩

def physicalSevenBitParity
    (bit0 bit1 bit2 bit3 bit4 bit5 bit6 : Bool) : Bool :=
  physicalBitXor bit0
    (physicalBitXor bit1
      (physicalBitXor bit2
        (physicalBitXor bit3
          (physicalBitXor bit4 (physicalBitXor bit5 bit6)))))

def physicalSevenBitDotParity
    (first second : PhysicalSevenBitWord) : Bool :=
  physicalSevenBitParity
    (first.bit0 && second.bit0)
    (first.bit1 && second.bit1)
    (first.bit2 && second.bit2)
    (first.bit3 && second.bit3)
    (first.bit4 && second.bit4)
    (first.bit5 && second.bit5)
    (first.bit6 && second.bit6)

def physicalZeroSevenBitWord : PhysicalSevenBitWord :=
  ⟨false, false, false, false, false, false, false⟩

def physicalAllOnesSevenBitWord : PhysicalSevenBitWord :=
  ⟨true, true, true, true, true, true, true⟩

def physicalZeroThreeBitSyndrome : PhysicalThreeBitSyndrome :=
  ⟨false, false, false⟩

def physicalCssParityCheckRow :
    PhysicalQuantumCodeSource → PhysicalParityCheckRow → PhysicalSevenBitWord
  | .calderbankShor1996NestedDualCodes, .first =>
      ⟨false, false, true, true, true, false, true⟩
  | .calderbankShor1996NestedDualCodes, .second =>
      ⟨false, true, false, false, true, true, true⟩
  | .calderbankShor1996NestedDualCodes, .third =>
      ⟨true, false, false, true, true, true, false⟩
  | .steane1996CosetParityChecks, .first =>
      ⟨false, true, true, true, true, false, false⟩
  | .steane1996CosetParityChecks, .second =>
      ⟨true, false, true, true, false, true, false⟩
  | .steane1996CosetParityChecks, .third =>
      ⟨true, true, false, true, false, false, true⟩

def physicalCssSimplexGeneratorRow :
    PhysicalQuantumCodeSource → PhysicalParityCheckRow → PhysicalSevenBitWord
  | .calderbankShor1996NestedDualCodes, row =>
      physicalCssParityCheckRow .calderbankShor1996NestedDualCodes row
  | .steane1996CosetParityChecks, .first =>
      ⟨false, false, false, true, true, true, true⟩
  | .steane1996CosetParityChecks, .second =>
      ⟨false, true, true, false, false, true, true⟩
  | .steane1996CosetParityChecks, .third =>
      ⟨true, false, true, false, true, false, true⟩

def physicalCssDualWord
    (source : PhysicalQuantumCodeSource) :
    PhysicalCssDualWordIndex → PhysicalSevenBitWord
  | .zero => physicalZeroSevenBitWord
  | .first => physicalCssSimplexGeneratorRow source .first
  | .second => physicalCssSimplexGeneratorRow source .second
  | .third => physicalCssSimplexGeneratorRow source .third
  | .firstSecond =>
      physicalSevenBitXor
        (physicalCssSimplexGeneratorRow source .first)
        (physicalCssSimplexGeneratorRow source .second)
  | .firstThird =>
      physicalSevenBitXor
        (physicalCssSimplexGeneratorRow source .first)
        (physicalCssSimplexGeneratorRow source .third)
  | .secondThird =>
      physicalSevenBitXor
        (physicalCssSimplexGeneratorRow source .second)
        (physicalCssSimplexGeneratorRow source .third)
  | .firstSecondThird =>
      physicalSevenBitXor
        (physicalSevenBitXor
          (physicalCssSimplexGeneratorRow source .first)
          (physicalCssSimplexGeneratorRow source .second))
        (physicalCssSimplexGeneratorRow source .third)

def physicalCssLogicalCosetWord
    (source : PhysicalQuantumCodeSource)
    (logical : PhysicalCssLogicalCoset)
    (index : PhysicalCssDualWordIndex) : PhysicalSevenBitWord :=
  match logical with
  | .zero => physicalCssDualWord source index
  | .one =>
      physicalSevenBitXor
        (physicalCssDualWord source index) physicalAllOnesSevenBitWord

def physicalCssSyndrome
    (source : PhysicalQuantumCodeSource)
    (word : PhysicalSevenBitWord) : PhysicalThreeBitSyndrome :=
  ⟨physicalSevenBitDotParity
      (physicalCssParityCheckRow source .first) word,
    physicalSevenBitDotParity
      (physicalCssParityCheckRow source .second) word,
    physicalSevenBitDotParity
      (physicalCssParityCheckRow source .third) word⟩

def physicalSevenQubitErrorWord :
    PhysicalSevenQubitError → PhysicalSevenBitWord
  | .noError => physicalZeroSevenBitWord
  | .firstQubit => ⟨true, false, false, false, false, false, false⟩
  | .secondQubit => ⟨false, true, false, false, false, false, false⟩
  | .thirdQubit => ⟨false, false, true, false, false, false, false⟩
  | .fourthQubit => ⟨false, false, false, true, false, false, false⟩
  | .fifthQubit => ⟨false, false, false, false, true, false, false⟩
  | .sixthQubit => ⟨false, false, false, false, false, true, false⟩
  | .seventhQubit => ⟨false, false, false, false, false, false, true⟩

def physicalApplySevenQubitError
    (word : PhysicalSevenBitWord)
    (error : PhysicalSevenQubitError) : PhysicalSevenBitWord :=
  physicalSevenBitXor word (physicalSevenQubitErrorWord error)

def physicalCssErrorSyndrome
    (source : PhysicalQuantumCodeSource)
    (error : PhysicalSevenQubitError) : PhysicalThreeBitSyndrome :=
  physicalCssSyndrome source (physicalSevenQubitErrorWord error)

def physicalCssSyndromeError :
    PhysicalQuantumCodeSource → PhysicalThreeBitSyndrome →
      PhysicalSevenQubitError
  | _, ⟨false, false, false⟩ => .noError
  | .calderbankShor1996NestedDualCodes, ⟨false, false, true⟩ =>
      .firstQubit
  | .calderbankShor1996NestedDualCodes, ⟨false, true, false⟩ =>
      .secondQubit
  | .calderbankShor1996NestedDualCodes, ⟨true, false, false⟩ =>
      .thirdQubit
  | .calderbankShor1996NestedDualCodes, ⟨true, false, true⟩ =>
      .fourthQubit
  | .calderbankShor1996NestedDualCodes, ⟨true, true, true⟩ =>
      .fifthQubit
  | .calderbankShor1996NestedDualCodes, ⟨false, true, true⟩ =>
      .sixthQubit
  | .calderbankShor1996NestedDualCodes, ⟨true, true, false⟩ =>
      .seventhQubit
  | .steane1996CosetParityChecks, ⟨false, true, true⟩ => .firstQubit
  | .steane1996CosetParityChecks, ⟨true, false, true⟩ => .secondQubit
  | .steane1996CosetParityChecks, ⟨true, true, false⟩ => .thirdQubit
  | .steane1996CosetParityChecks, ⟨true, true, true⟩ => .fourthQubit
  | .steane1996CosetParityChecks, ⟨true, false, false⟩ => .fifthQubit
  | .steane1996CosetParityChecks, ⟨false, true, false⟩ => .sixthQubit
  | .steane1996CosetParityChecks, ⟨false, false, true⟩ => .seventhQubit

def physicalCssSyndromeRecovery
    (source : PhysicalQuantumCodeSource)
    (word : PhysicalSevenBitWord) : PhysicalSevenBitWord :=
  physicalApplySevenQubitError word
    (physicalCssSyndromeError source (physicalCssSyndrome source word))

def physicalSevenBitWeight (word : PhysicalSevenBitWord) : Nat :=
  (if word.bit0 then 1 else 0) +
    (if word.bit1 then 1 else 0) +
    (if word.bit2 then 1 else 0) +
    (if word.bit3 then 1 else 0) +
    (if word.bit4 then 1 else 0) +
    (if word.bit5 then 1 else 0) +
    (if word.bit6 then 1 else 0)

def physicalCalderbankPrintedHammingCodewords :
    List PhysicalSevenBitWord :=
  [⟨false, false, false, false, false, false, false⟩,
   ⟨false, false, false, true, false, true, true⟩,
   ⟨false, false, true, false, true, true, false⟩,
   ⟨false, false, true, true, true, false, true⟩,
   ⟨false, true, false, false, true, true, true⟩,
   ⟨false, true, false, true, true, false, false⟩,
   ⟨false, true, true, false, false, false, true⟩,
   ⟨false, true, true, true, false, true, false⟩,
   ⟨true, false, false, false, true, false, true⟩,
   ⟨true, false, false, true, true, true, false⟩,
   ⟨true, false, true, false, false, true, true⟩,
   ⟨true, false, true, true, false, false, false⟩,
   ⟨true, true, false, false, false, true, false⟩,
   ⟨true, true, false, true, false, false, true⟩,
   ⟨true, true, true, false, true, false, false⟩,
   ⟨true, true, true, true, true, true, true⟩]

def physicalCalderbankToSteaneCoordinates
    (word : PhysicalSevenBitWord) : PhysicalSevenBitWord :=
  ⟨word.bit5, word.bit3, word.bit6, word.bit4,
    word.bit2, word.bit1, word.bit0⟩

def physicalCalderbankSignedLogicalAmplitude
    (logical coset : PhysicalCssLogicalCoset)
    (_index : PhysicalCssDualWordIndex) : ℚ :=
  match logical, coset with
  | .one, .one => -(1 / 4)
  | _, _ => 1 / 4

def physicalCalderbankSignedLogicalOverlap
    (first second : PhysicalCssLogicalCoset) : ℚ :=
  8 * physicalCalderbankSignedLogicalAmplitude first .zero .zero *
      physicalCalderbankSignedLogicalAmplitude second .zero .zero +
    8 * physicalCalderbankSignedLogicalAmplitude first .one .zero *
      physicalCalderbankSignedLogicalAmplitude second .one .zero

theorem physical_calderbank_printed_hamming_table_has_sixteen_distinct_words :
    physicalCalderbankPrintedHammingCodewords.length = 16 ∧
      physicalCalderbankPrintedHammingCodewords.Nodup := by
  decide

theorem physical_calderbank_printed_hamming_table_contains_both_logical_cosets :
    ∀ logical index,
      physicalCssLogicalCosetWord .calderbankShor1996NestedDualCodes
        logical index ∈ physicalCalderbankPrintedHammingCodewords := by
  intro logical index
  cases logical <;> cases index <;> decide

theorem physical_css_source_parity_checks_are_genuinely_distinct :
    physicalCssParityCheckRow .calderbankShor1996NestedDualCodes .first ≠
      physicalCssParityCheckRow .steane1996CosetParityChecks .first := by
  decide

set_option maxHeartbeats 800000 in
theorem physical_css_coordinate_permutation_identifies_source_syndromes :
    ∀ word,
      physicalCssSyndrome .steane1996CosetParityChecks
          (physicalCalderbankToSteaneCoordinates word) =
        physicalCssSyndrome .calderbankShor1996NestedDualCodes word := by
  rintro ⟨bit0, bit1, bit2, bit3, bit4, bit5, bit6⟩
  cases bit0 <;> cases bit1 <;> cases bit2 <;> cases bit3 <;>
    cases bit4 <;> cases bit5 <;> cases bit6 <;> decide

theorem physical_css_simplex_words_are_injective :
    ∀ source, Function.Injective (physicalCssDualWord source) := by
  intro source leftIndex rightIndex equal
  cases source <;> cases leftIndex <;> cases rightIndex <;>
    cases equal <;> rfl

theorem physical_css_simplex_words_obey_all_source_parity_checks :
    ∀ source index,
      physicalCssSyndrome source (physicalCssDualWord source index) =
        physicalZeroThreeBitSyndrome := by
  intro source index
  cases source <;> cases index <;> decide

set_option maxHeartbeats 800000 in
theorem physical_css_simplex_words_are_mutually_orthogonal :
    ∀ source leftIndex rightIndex,
      physicalSevenBitDotParity
        (physicalCssDualWord source leftIndex)
        (physicalCssDualWord source rightIndex) = false := by
  intro source leftIndex rightIndex
  cases source <;> cases leftIndex <;> cases rightIndex <;> decide

set_option maxHeartbeats 800000 in
theorem physical_css_logical_cosets_are_disjoint :
    ∀ source leftIndex rightIndex,
      physicalCssLogicalCosetWord source .zero leftIndex ≠
        physicalCssLogicalCosetWord source .one rightIndex := by
  intro source leftIndex rightIndex
  cases source <;> cases leftIndex <;> cases rightIndex <;> decide

theorem physical_css_all_single_qubit_syndromes_decode_the_error :
    ∀ source error,
      physicalCssSyndromeError source
        (physicalCssErrorSyndrome source error) = error := by
  intro source error
  cases source <;> cases error <;> decide

theorem physical_css_single_qubit_errors_have_distinct_syndromes :
    ∀ source,
      Function.Injective (physicalCssErrorSyndrome source) := by
  intro source first second equal
  cases source <;> cases first <;> cases second <;> cases equal <;> rfl

set_option maxHeartbeats 2500000 in
theorem physical_css_syndrome_reveals_error_but_not_logical_coset :
    ∀ source logical index error,
      physicalCssSyndrome source
          (physicalApplySevenQubitError
            (physicalCssLogicalCosetWord source logical index) error) =
        physicalCssErrorSyndrome source error := by
  intro source logical index error
  cases source <;> cases logical <;> cases index <;> cases error <;> decide

set_option maxHeartbeats 3500000 in
theorem physical_css_single_qubit_recovery_preserves_every_logical_coset :
    ∀ source logical index error,
      physicalCssSyndromeRecovery source
          (physicalApplySevenQubitError
            (physicalCssLogicalCosetWord source logical index) error) =
        physicalCssLogicalCosetWord source logical index := by
  intro source logical index error
  cases source <;> cases logical <;> cases index <;> cases error <;> decide

def physicalCssFirstTwoErrorAlias :
    PhysicalQuantumCodeSource → PhysicalSevenQubitError
  | .calderbankShor1996NestedDualCodes => .sixthQubit
  | .steane1996CosetParityChecks => .thirdQubit

def physicalCssFirstTwoQubitErrorWord
    (source : PhysicalQuantumCodeSource) : PhysicalSevenBitWord :=
  physicalApplySevenQubitError
    (physicalApplySevenQubitError
      (physicalCssLogicalCosetWord source .zero .zero)
      .firstQubit)
    .secondQubit

theorem physical_css_two_qubit_error_aliases_one_error_and_flips_logical_coset :
    ∀ source,
      physicalSevenBitWeight (physicalCssFirstTwoQubitErrorWord source) = 2 ∧
        physicalSevenBitWeight
            (physicalSevenQubitErrorWord
              (physicalCssFirstTwoErrorAlias source)) = 1 ∧
          physicalCssSyndrome source
              (physicalCssFirstTwoQubitErrorWord source) =
              physicalCssErrorSyndrome source
                (physicalCssFirstTwoErrorAlias source) ∧
            physicalCssSyndromeRecovery source
                (physicalCssFirstTwoQubitErrorWord source) =
              physicalCssLogicalCosetWord source .one .first := by
  intro source
  cases source <;> decide

theorem physical_css_two_qubit_error_is_not_logically_restored :
    ∀ source,
      physicalCssSyndromeRecovery source
          (physicalCssFirstTwoQubitErrorWord source) ≠
        physicalCssLogicalCosetWord source .zero .zero := by
  intro source restored
  obtain ⟨_, _, _, flipped⟩ :=
    physical_css_two_qubit_error_aliases_one_error_and_flips_logical_coset
      source
  exact
    physical_css_logical_cosets_are_disjoint source .zero .first
      (restored.symm.trans flipped)

theorem physical_calderbank_signed_logical_states_share_support_not_phase :
    physicalCalderbankSignedLogicalAmplitude .zero .zero .zero = 1 / 4 ∧
      physicalCalderbankSignedLogicalAmplitude .one .zero .zero = 1 / 4 ∧
        physicalCalderbankSignedLogicalAmplitude .zero .one .zero = 1 / 4 ∧
          physicalCalderbankSignedLogicalAmplitude .one .one .zero =
            -(1 / 4) := by
  norm_num [physicalCalderbankSignedLogicalAmplitude]

theorem physical_calderbank_signed_logical_states_are_normalized_and_orthogonal :
    physicalCalderbankSignedLogicalOverlap .zero .zero = 1 ∧
      physicalCalderbankSignedLogicalOverlap .one .one = 1 ∧
        physicalCalderbankSignedLogicalOverlap .zero .one = 0 := by
  norm_num [physicalCalderbankSignedLogicalOverlap,
    physicalCalderbankSignedLogicalAmplitude]

structure PhysicalQuantumCodeReadout where
  source : PhysicalQuantumCodeSource
  construction : PhysicalQuantumCodeConstruction
  handoff : NoCloningCompatibleRecoveryHandoff
  blockLength : Nat
  logicalQubitCount : Nat
  containingCodeDimension : Nat
  subcodeDimension : Nat
  firstClassicalCodeDimension : Nat
  secondClassicalCodeDimension : Nat
  firstMinimumDistance : Nat
  secondMinimumDistance : Nat
  correctableQubitCount : Nat
  supportedErrorWeight : Nat
  logicalCosetCount : Nat
  logicalHilbertDimension : Nat
  ambientHilbertDimension : Nat
  computationalCodewordTermCount : Nat
  amplitudeSyndromeBits : Nat
  phaseSyndromeBits : Nat
  amplitudeSyndromeCount : Nat
  phaseSyndromeCount : Nat
  firstParityCheckWord : PhysicalSevenBitWord
  secondParityCheckWord : PhysicalSevenBitWord
  thirdParityCheckWord : PhysicalSevenBitWord
  selectedAmplitudeError : PhysicalSevenQubitError
  selectedPhaseError : PhysicalSevenQubitError
  amplitudeSyndromeRecord : PhysicalRecordedCssSyndrome
  phaseSyndromeRecord : PhysicalRecordedCssSyndrome
  logicalZeroEvenSectorCoefficient : ℤ
  logicalZeroOddSectorCoefficient : ℤ
  logicalOneEvenSectorCoefficient : ℤ
  logicalOneOddSectorCoefficient : ℤ
  quantumCodeRate : ℚ
  nestedCodeInclusion : Bool
  dualCodeOrthogonality : Bool
  distinctLogicalCosets : Bool
  unknownStateSpreadAcrossBlock : Bool
  unknownStateDuplicated : Bool
  noCloningObstructionRetained : Bool
  quantumRecoveryProhibitedByNoCloning : Bool
  arbitraryLogicalSuperpositionProtected : Bool
  amplitudeSyndromeRevealsLogicalState : Bool
  phaseSyndromeRevealsLogicalState : Bool
  amplitudeErrorCorrected : Bool
  phaseErrorCorrected : Bool
  arbitrarySupportedCoherentErrorCorrected : Bool
  environmentMayInitiallyBeEntangled : Bool
  recoveredStateIndependentOfEnvironment : Bool
  recoveryIndependentOfUnknownErrorUnitary : Bool
  fourierBasisChangeUsed : Bool
  complementaryParityCheckBasesUsed : Bool
  theoremFiveCosetConstructionUsed : Bool
  theoremSixEnvironmentDisentanglementUsed : Bool
  equalDistanceExistenceProved : Bool
  unequalDistanceExistenceConjectured : Bool
  unequalDistanceExistenceProved : Bool
  finiteExactRecoveryEstablished : Bool
  asymptoticEqualDistanceRateEstablished : Bool
  faultTolerantComputationEstablished : Bool
  channelCapacitySaturated : Bool
  unboundedErrorsCorrected : Bool

def physicalCalderbankShor1996CodeReadout :
    PhysicalQuantumCodeReadout where
  source := .calderbankShor1996NestedDualCodes
  construction := .nestedDualFourierDecoding
  handoff := physicalCalderbankNoCloningCompatibleRecoveryHandoff
  blockLength := 7
  logicalQubitCount := 1
  containingCodeDimension := 4
  subcodeDimension := 3
  firstClassicalCodeDimension := 4
  secondClassicalCodeDimension := 3
  firstMinimumDistance := 3
  secondMinimumDistance := 3
  correctableQubitCount := 1
  supportedErrorWeight := 1
  logicalCosetCount := 2
  logicalHilbertDimension := 2
  ambientHilbertDimension := 128
  computationalCodewordTermCount := 16
  amplitudeSyndromeBits := 3
  phaseSyndromeBits := 3
  amplitudeSyndromeCount := 8
  phaseSyndromeCount := 8
  firstParityCheckWord :=
    physicalCssParityCheckRow .calderbankShor1996NestedDualCodes .first
  secondParityCheckWord :=
    physicalCssParityCheckRow .calderbankShor1996NestedDualCodes .second
  thirdParityCheckWord :=
    physicalCssParityCheckRow .calderbankShor1996NestedDualCodes .third
  selectedAmplitudeError := .firstQubit
  selectedPhaseError := .firstQubit
  amplitudeSyndromeRecord :=
    ⟨.computational,
      physicalCssErrorSyndrome .calderbankShor1996NestedDualCodes
        .firstQubit⟩
  phaseSyndromeRecord :=
    ⟨.complementary,
      physicalCssErrorSyndrome .calderbankShor1996NestedDualCodes
        .firstQubit⟩
  logicalZeroEvenSectorCoefficient := 1
  logicalZeroOddSectorCoefficient := 1
  logicalOneEvenSectorCoefficient := 1
  logicalOneOddSectorCoefficient := -1
  quantumCodeRate := 1 / 7
  nestedCodeInclusion := true
  dualCodeOrthogonality := true
  distinctLogicalCosets := true
  unknownStateSpreadAcrossBlock := true
  unknownStateDuplicated := false
  noCloningObstructionRetained := true
  quantumRecoveryProhibitedByNoCloning := false
  arbitraryLogicalSuperpositionProtected := true
  amplitudeSyndromeRevealsLogicalState := false
  phaseSyndromeRevealsLogicalState := false
  amplitudeErrorCorrected := true
  phaseErrorCorrected := true
  arbitrarySupportedCoherentErrorCorrected := true
  environmentMayInitiallyBeEntangled := true
  recoveredStateIndependentOfEnvironment := true
  recoveryIndependentOfUnknownErrorUnitary := true
  fourierBasisChangeUsed := true
  complementaryParityCheckBasesUsed := true
  theoremFiveCosetConstructionUsed := false
  theoremSixEnvironmentDisentanglementUsed := false
  equalDistanceExistenceProved := true
  unequalDistanceExistenceConjectured := false
  unequalDistanceExistenceProved := false
  finiteExactRecoveryEstablished := true
  asymptoticEqualDistanceRateEstablished := true
  faultTolerantComputationEstablished := false
  channelCapacitySaturated := false
  unboundedErrorsCorrected := false

def physicalSteane1996CodeReadout :=
  { physicalCalderbankShor1996CodeReadout with
    source := .steane1996CosetParityChecks
    construction := .complementaryCosetParityDecoding
    handoff := physicalSteaneNoCloningCompatibleRecoveryHandoff
    firstParityCheckWord :=
      physicalCssParityCheckRow .steane1996CosetParityChecks .first
    secondParityCheckWord :=
      physicalCssParityCheckRow .steane1996CosetParityChecks .second
    thirdParityCheckWord :=
      physicalCssParityCheckRow .steane1996CosetParityChecks .third
    amplitudeSyndromeRecord :=
      ⟨.computational,
        physicalCssErrorSyndrome .steane1996CosetParityChecks
          .firstQubit⟩
    phaseSyndromeRecord :=
      ⟨.complementary,
        physicalCssErrorSyndrome .steane1996CosetParityChecks
          .firstQubit⟩
    logicalZeroOddSectorCoefficient := 0
    logicalOneEvenSectorCoefficient := 0
    logicalOneOddSectorCoefficient := 1
    secondClassicalCodeDimension := 4
    computationalCodewordTermCount := 8
    theoremFiveCosetConstructionUsed := true
    theoremSixEnvironmentDisentanglementUsed := true
    unequalDistanceExistenceConjectured := true
    asymptoticEqualDistanceRateEstablished := false }

def physicalRecordedParitySyndrome
    (readout : PhysicalQuantumCodeReadout)
    (word : PhysicalSevenBitWord) : PhysicalThreeBitSyndrome :=
  ⟨physicalSevenBitDotParity readout.firstParityCheckWord word,
    physicalSevenBitDotParity readout.secondParityCheckWord word,
    physicalSevenBitDotParity readout.thirdParityCheckWord word⟩

def physicalRecordedSyndromeRecovery
    (source : PhysicalQuantumCodeSource)
    (record : PhysicalRecordedCssSyndrome)
    (word : PhysicalSevenBitWord) : PhysicalSevenBitWord :=
  physicalApplySevenQubitError word
    (physicalCssSyndromeError source record.value)

def PhysicalSourceParityMatrixAt
    (readout : PhysicalQuantumCodeReadout) : Prop :=
  readout.firstParityCheckWord =
      physicalCssParityCheckRow readout.source .first ∧
    readout.secondParityCheckWord =
        physicalCssParityCheckRow readout.source .second ∧
      readout.thirdParityCheckWord =
        physicalCssParityCheckRow readout.source .third

def PhysicalSourceSyndromeRecordsAt
    (readout : PhysicalQuantumCodeReadout) : Prop :=
  readout.amplitudeSyndromeRecord.basis = .computational ∧
    readout.phaseSyndromeRecord.basis = .complementary ∧
      readout.amplitudeSyndromeRecord.value =
          physicalCssErrorSyndrome readout.source
            readout.selectedAmplitudeError ∧
        readout.phaseSyndromeRecord.value =
          physicalCssErrorSyndrome readout.source
            readout.selectedPhaseError

def PhysicalSourceLogicalSyndromePrivacyAt
    (readout : PhysicalQuantumCodeReadout) : Prop :=
  ∀ logical index,
    physicalRecordedParitySyndrome readout
        (physicalApplySevenQubitError
          (physicalCssLogicalCosetWord readout.source logical index)
          readout.selectedAmplitudeError) =
        readout.amplitudeSyndromeRecord.value ∧
      physicalRecordedParitySyndrome readout
          (physicalApplySevenQubitError
            (physicalCssLogicalCosetWord readout.source logical index)
            readout.selectedPhaseError) =
          readout.phaseSyndromeRecord.value

def PhysicalSourceRecordedSyndromeRecoveryAt
    (readout : PhysicalQuantumCodeReadout) : Prop :=
  ∀ logical index,
    physicalRecordedSyndromeRecovery readout.source
        readout.amplitudeSyndromeRecord
        (physicalApplySevenQubitError
          (physicalCssLogicalCosetWord readout.source logical index)
          readout.selectedAmplitudeError) =
        physicalCssLogicalCosetWord readout.source logical index ∧
      physicalRecordedSyndromeRecovery readout.source
          readout.phaseSyndromeRecord
          (physicalApplySevenQubitError
            (physicalCssLogicalCosetWord readout.source logical index)
            readout.selectedPhaseError) =
          physicalCssLogicalCosetWord readout.source logical index

def PhysicalSourceCssCodeRealizationAt
    (readout : PhysicalQuantumCodeReadout) : Prop :=
  PhysicalSourceParityMatrixAt readout ∧
    PhysicalSourceSyndromeRecordsAt readout ∧
      PhysicalSourceLogicalSyndromePrivacyAt readout ∧
        PhysicalSourceRecordedSyndromeRecoveryAt readout

def PhysicalBoundedNoCloningCompatibleRecoveryAt
    (readout : PhysicalQuantumCodeReadout) : Prop :=
  NonvacuousNoCloningCompatibleExactRecoveryAt readout.handoff ∧
    0 < readout.logicalQubitCount ∧
      readout.logicalQubitCount < readout.blockLength ∧
        readout.logicalHilbertDimension =
            2 ^ readout.logicalQubitCount ∧
          readout.ambientHilbertDimension =
              2 ^ readout.blockLength ∧
            readout.logicalCosetCount =
                readout.logicalHilbertDimension ∧
              readout.quantumCodeRate =
                  (readout.logicalQubitCount : ℚ) /
                    (readout.blockLength : ℚ) ∧
                2 * readout.correctableQubitCount <
                    readout.firstMinimumDistance ∧
                  2 * readout.correctableQubitCount <
                      readout.secondMinimumDistance ∧
                    readout.supportedErrorWeight ≤
                        readout.correctableQubitCount ∧
                      readout.amplitudeSyndromeCount =
                          2 ^ readout.amplitudeSyndromeBits ∧
                        readout.phaseSyndromeCount =
                            2 ^ readout.phaseSyndromeBits ∧
                          readout.nestedCodeInclusion = true ∧
                            readout.dualCodeOrthogonality = true ∧
                              readout.distinctLogicalCosets = true ∧
                                readout.unknownStateSpreadAcrossBlock = true ∧
                                  readout.unknownStateDuplicated = false ∧
                                    readout.noCloningObstructionRetained = true ∧
                                      readout.quantumRecoveryProhibitedByNoCloning =
                                          false ∧
                                        readout.arbitraryLogicalSuperpositionProtected =
                                            true ∧
                                          readout.amplitudeSyndromeRevealsLogicalState =
                                              false ∧
                                            readout.phaseSyndromeRevealsLogicalState =
                                                false ∧
                                              readout.amplitudeErrorCorrected = true ∧
                                                readout.phaseErrorCorrected = true ∧
                                                  readout.arbitrarySupportedCoherentErrorCorrected =
                                                      true ∧
                                                    readout.environmentMayInitiallyBeEntangled =
                                                        true ∧
                                                      readout.recoveredStateIndependentOfEnvironment =
                                                          true ∧
                                                        readout.recoveryIndependentOfUnknownErrorUnitary =
                                                            true ∧
                                                          readout.finiteExactRecoveryEstablished =
                                                              true ∧
                                                            readout.unboundedErrorsCorrected =
                                                                false ∧
                                                              readout.faultTolerantComputationEstablished =
                                                                  false ∧
                                                                readout.channelCapacitySaturated =
                                                                  false

def PhysicalCalderbankNestedDualCodeAt
    (readout : PhysicalQuantumCodeReadout) : Prop :=
  PhysicalBoundedNoCloningCompatibleRecoveryAt readout ∧
    PhysicalSourceCssCodeRealizationAt readout ∧
      readout.source = .calderbankShor1996NestedDualCodes ∧
      readout.construction = .nestedDualFourierDecoding ∧
        readout.containingCodeDimension = 4 ∧
          readout.subcodeDimension = 3 ∧
            readout.firstClassicalCodeDimension =
                readout.containingCodeDimension ∧
              readout.secondClassicalCodeDimension =
                  readout.subcodeDimension ∧
                readout.logicalQubitCount =
                    readout.firstClassicalCodeDimension -
                      readout.secondClassicalCodeDimension ∧
                  readout.computationalCodewordTermCount =
                      2 ^ readout.firstClassicalCodeDimension ∧
                    readout.logicalZeroEvenSectorCoefficient = 1 ∧
                      readout.logicalZeroOddSectorCoefficient = 1 ∧
                        readout.logicalOneEvenSectorCoefficient = 1 ∧
                          readout.logicalOneOddSectorCoefficient = -1 ∧
                            readout.fourierBasisChangeUsed = true ∧
                              readout.asymptoticEqualDistanceRateEstablished = true ∧
                                readout.unequalDistanceExistenceProved = false

def PhysicalSteaneDualCosetCodeAt
    (readout : PhysicalQuantumCodeReadout) : Prop :=
  PhysicalBoundedNoCloningCompatibleRecoveryAt readout ∧
    PhysicalSourceCssCodeRealizationAt readout ∧
      readout.source = .steane1996CosetParityChecks ∧
      readout.construction = .complementaryCosetParityDecoding ∧
        readout.firstClassicalCodeDimension +
            readout.secondClassicalCodeDimension =
              readout.blockLength + readout.logicalQubitCount ∧
          readout.logicalQubitCount =
              readout.containingCodeDimension -
                readout.subcodeDimension ∧
            readout.computationalCodewordTermCount =
                2 ^ readout.subcodeDimension ∧
              readout.logicalZeroEvenSectorCoefficient = 1 ∧
                readout.logicalZeroOddSectorCoefficient = 0 ∧
                  readout.logicalOneEvenSectorCoefficient = 0 ∧
                    readout.logicalOneOddSectorCoefficient = 1 ∧
                      readout.complementaryParityCheckBasesUsed = true ∧
                        readout.theoremFiveCosetConstructionUsed = true ∧
                          readout.theoremSixEnvironmentDisentanglementUsed =
                              true ∧
                            readout.equalDistanceExistenceProved = true ∧
                              readout.unequalDistanceExistenceConjectured = true ∧
                                readout.unequalDistanceExistenceProved = false ∧
                                  readout.asymptoticEqualDistanceRateEstablished = false

theorem physical_calderbank_source_css_realization_is_nonvacuous :
    PhysicalSourceCssCodeRealizationAt
      physicalCalderbankShor1996CodeReadout := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro logical index
    cases logical <;> cases index <;> decide
  · intro logical index
    cases logical <;> cases index <;> decide

theorem physical_steane_source_css_realization_is_nonvacuous :
    PhysicalSourceCssCodeRealizationAt
      physicalSteane1996CodeReadout := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro logical index
    cases logical <;> cases index <;> decide
  · intro logical index
    cases logical <;> cases index <;> decide

def physicalQuantumCodePossibility :
    PossibilityStatusContext PhysicalQuantumCodeClaim PhysicalQuantumCodeSource where
  consideredPossibleAt := fun _ _ => True

def physicalQuantumCodeEstablishment :
    EstablishmentStatusContext PhysicalQuantumCodeClaim PhysicalQuantumCodeSource where
  establishedAt := fun claim _ =>
    claim = .boundedExactRecoveryEstablished

def physicalQecNestedInclusionMissingControl :=
  { physicalCalderbankShor1996CodeReadout with
    nestedCodeInclusion := false }
def physicalQecDualOrthogonalityMissingControl :=
  { physicalCalderbankShor1996CodeReadout with
    dualCodeOrthogonality := false }
def physicalQecLogicalCosetCountWrongControl :=
  { physicalCalderbankShor1996CodeReadout with
    logicalCosetCount := 1 }
def physicalQecLogicalDimensionWrongControl :=
  { physicalCalderbankShor1996CodeReadout with
    logicalHilbertDimension := 4 }
def physicalQecPhysicalDimensionWrongControl :=
  { physicalCalderbankShor1996CodeReadout with
    ambientHilbertDimension := 64 }
def physicalQecCodeRateWrongControl :=
  { physicalCalderbankShor1996CodeReadout with
    quantumCodeRate := 1 / 6 }
def physicalQecTooManyErrorsClaimedControl :=
  { physicalCalderbankShor1996CodeReadout with
    supportedErrorWeight := 2 }
def physicalQecDistanceConditionWrongControl :=
  { physicalCalderbankShor1996CodeReadout with
    firstMinimumDistance := 2 }
def physicalQecAmplitudeSyndromeRevealsStateControl :=
  { physicalCalderbankShor1996CodeReadout with
    amplitudeSyndromeRevealsLogicalState := true }
def physicalQecPhaseSyndromeRevealsStateControl :=
  { physicalCalderbankShor1996CodeReadout with
    phaseSyndromeRevealsLogicalState := true }
def physicalQecAmplitudeRecoveryMissingControl :=
  { physicalCalderbankShor1996CodeReadout with
    amplitudeErrorCorrected := false }
def physicalQecPhaseRecoveryMissingControl :=
  { physicalCalderbankShor1996CodeReadout with
    phaseErrorCorrected := false }
def physicalQecEnvironmentNotDecoupledControl :=
  { physicalCalderbankShor1996CodeReadout with
    recoveredStateIndependentOfEnvironment := false }
def physicalQecUnknownStateClonedControl :=
  { physicalCalderbankShor1996CodeReadout with
    unknownStateDuplicated := true }
def physicalQecNoCloningForbidsRecoveryControl :=
  { physicalCalderbankShor1996CodeReadout with
    quantumRecoveryProhibitedByNoCloning := true }
def physicalQecFourierBasisErasedControl :=
  { physicalCalderbankShor1996CodeReadout with
    fourierBasisChangeUsed := false }
def physicalQecNestedSubcodeDimensionWrongControl :=
  { physicalCalderbankShor1996CodeReadout with
    subcodeDimension := 4 }
def physicalQecSteaneDimensionIdentityWrongControl :=
  { physicalSteane1996CodeReadout with
    secondClassicalCodeDimension := 3 }
def physicalQecSteaneCosetTermsWrongControl :=
  { physicalSteane1996CodeReadout with
    computationalCodewordTermCount := 16 }
def physicalQecSteaneTheoremFiveErasedControl :=
  { physicalSteane1996CodeReadout with
    theoremFiveCosetConstructionUsed := false }
def physicalQecSteaneTheoremSixErasedControl :=
  { physicalSteane1996CodeReadout with
    theoremSixEnvironmentDisentanglementUsed := false }
def physicalQecSteaneUnequalDistanceClaimedProvedControl :=
  { physicalSteane1996CodeReadout with
    unequalDistanceExistenceProved := true }
def physicalQecSteaneConditionalRateClaimedEstablishedControl :=
  { physicalSteane1996CodeReadout with
    asymptoticEqualDistanceRateEstablished := true }
def physicalQecFaultToleranceClaimedControl :=
  { physicalCalderbankShor1996CodeReadout with
    faultTolerantComputationEstablished := true }
def physicalQecChannelCapacityClaimedControl :=
  { physicalCalderbankShor1996CodeReadout with
    channelCapacitySaturated := true }
def physicalQecUnboundedErrorsClaimedControl :=
  { physicalCalderbankShor1996CodeReadout with
    unboundedErrorsCorrected := true }
def physicalQecFalseParityMatrixControl :=
  { physicalCalderbankShor1996CodeReadout with
    firstParityCheckWord := physicalZeroSevenBitWord }
def physicalQecFalseAmplitudeSyndromeRecordControl :=
  { physicalCalderbankShor1996CodeReadout with
    amplitudeSyndromeRecord :=
      ⟨.computational, physicalZeroThreeBitSyndrome⟩ }
def physicalQecSteaneFalseParityMatrixControl :=
  { physicalSteane1996CodeReadout with
    firstParityCheckWord := physicalZeroSevenBitWord }
def physicalQecSteaneFalseAmplitudeSyndromeRecordControl :=
  { physicalSteane1996CodeReadout with
    amplitudeSyndromeRecord :=
      ⟨.computational, physicalZeroThreeBitSyndrome⟩ }
def physicalQecCollapsedComplementarySyndromeControl :=
  { physicalCalderbankShor1996CodeReadout with
    phaseSyndromeRecord :=
      ⟨.computational,
        physicalCssErrorSyndrome .calderbankShor1996NestedDualCodes
          .firstQubit⟩ }
def physicalQecCalderbankLogicalPhaseErasedControl :=
  { physicalCalderbankShor1996CodeReadout with
    logicalOneOddSectorCoefficient := 1 }
def physicalQecSteaneLogicalCosetsMixedControl :=
  { physicalSteane1996CodeReadout with
    logicalZeroOddSectorCoefficient := 1 }

theorem physical_calderbank_nested_dual_code_is_nonvacuous :
    PhysicalCalderbankNestedDualCodeAt
      physicalCalderbankShor1996CodeReadout := by
  have compatible :=
    physical_calderbank_no_cloning_compatible_recovery_is_nonvacuous
  norm_num [PhysicalCalderbankNestedDualCodeAt,
    PhysicalBoundedNoCloningCompatibleRecoveryAt,
    physicalCalderbankShor1996CodeReadout] at compatible ⊢
  exact ⟨compatible, physical_calderbank_source_css_realization_is_nonvacuous⟩

theorem physical_steane_dual_coset_code_is_nonvacuous :
    PhysicalSteaneDualCosetCodeAt physicalSteane1996CodeReadout := by
  have compatible :=
    physical_steane_no_cloning_compatible_recovery_is_nonvacuous
  norm_num [PhysicalSteaneDualCosetCodeAt,
    PhysicalBoundedNoCloningCompatibleRecoveryAt,
    physicalSteane1996CodeReadout,
    physicalCalderbankShor1996CodeReadout] at compatible ⊢
  exact ⟨compatible, physical_steane_source_css_realization_is_nonvacuous⟩

theorem actual_css_parity_matrix_cannot_be_replaced_by_boolean_certification :
    physicalQecFalseParityMatrixControl.nestedCodeInclusion = true ∧
      physicalQecFalseParityMatrixControl.dualCodeOrthogonality = true ∧
        ¬PhysicalSourceCssCodeRealizationAt
          physicalQecFalseParityMatrixControl := by
  refine ⟨rfl, rfl, ?_⟩
  intro realization
  have wrongRow := realization.1.1
  change
    physicalZeroSevenBitWord =
      physicalCssParityCheckRow .calderbankShor1996NestedDualCodes .first
    at wrongRow
  exact (by decide :
    physicalZeroSevenBitWord ≠
      physicalCssParityCheckRow .calderbankShor1996NestedDualCodes .first)
    wrongRow

theorem actual_css_syndrome_record_cannot_be_replaced_by_privacy_flag :
    physicalQecFalseAmplitudeSyndromeRecordControl.amplitudeSyndromeRevealsLogicalState =
        false ∧
      ¬PhysicalSourceCssCodeRealizationAt
        physicalQecFalseAmplitudeSyndromeRecordControl := by
  refine ⟨rfl, ?_⟩
  intro realization
  have wrongSyndrome := realization.2.1.2.2.1
  change
    physicalZeroThreeBitSyndrome =
      physicalCssErrorSyndrome .calderbankShor1996NestedDualCodes
        .firstQubit
    at wrongSyndrome
  exact (by decide :
    physicalZeroThreeBitSyndrome ≠
      physicalCssErrorSyndrome .calderbankShor1996NestedDualCodes
        .firstQubit)
    wrongSyndrome

theorem actual_steane_parity_matrix_cannot_be_replaced_by_boolean_certification :
    physicalQecSteaneFalseParityMatrixControl.nestedCodeInclusion = true ∧
      physicalQecSteaneFalseParityMatrixControl.dualCodeOrthogonality = true ∧
        ¬PhysicalSourceCssCodeRealizationAt
          physicalQecSteaneFalseParityMatrixControl := by
  refine ⟨rfl, rfl, ?_⟩
  intro realization
  have wrongRow := realization.1.1
  change
    physicalZeroSevenBitWord =
      physicalCssParityCheckRow .steane1996CosetParityChecks .first
    at wrongRow
  exact (by decide :
    physicalZeroSevenBitWord ≠
      physicalCssParityCheckRow .steane1996CosetParityChecks .first)
    wrongRow

theorem actual_steane_syndrome_record_cannot_be_replaced_by_privacy_flag :
    physicalQecSteaneFalseAmplitudeSyndromeRecordControl.amplitudeSyndromeRevealsLogicalState =
        false ∧
      ¬PhysicalSourceCssCodeRealizationAt
        physicalQecSteaneFalseAmplitudeSyndromeRecordControl := by
  refine ⟨rfl, ?_⟩
  intro realization
  have wrongSyndrome := realization.2.1.2.2.1
  change
    physicalZeroThreeBitSyndrome =
      physicalCssErrorSyndrome .steane1996CosetParityChecks .firstQubit
    at wrongSyndrome
  exact (by decide :
    physicalZeroThreeBitSyndrome ≠
      physicalCssErrorSyndrome .steane1996CosetParityChecks .firstQubit)
    wrongSyndrome

theorem equal_css_syndrome_values_still_require_distinct_basis_records :
    physicalCalderbankShor1996CodeReadout.amplitudeSyndromeRecord.value =
        physicalCalderbankShor1996CodeReadout.phaseSyndromeRecord.value ∧
      physicalCalderbankShor1996CodeReadout.amplitudeSyndromeRecord.basis ≠
          physicalCalderbankShor1996CodeReadout.phaseSyndromeRecord.basis ∧
        ¬PhysicalSourceCssCodeRealizationAt
          physicalQecCollapsedComplementarySyndromeControl := by
  refine ⟨rfl, by decide, ?_⟩
  intro realization
  have wrongBasis := realization.2.1.2.1
  change PhysicalCssCorrectionBasis.computational = .complementary
    at wrongBasis
  cases wrongBasis

theorem calderbank_fourier_logical_phase_cannot_be_erased :
    physicalCalderbankShor1996CodeReadout.logicalOneOddSectorCoefficient =
        -1 ∧
      ¬PhysicalCalderbankNestedDualCodeAt
        physicalQecCalderbankLogicalPhaseErasedControl := by
  refine ⟨rfl, ?_⟩
  intro incorrect
  norm_num [PhysicalCalderbankNestedDualCodeAt,
    physicalQecCalderbankLogicalPhaseErasedControl,
    physicalCalderbankShor1996CodeReadout] at incorrect

theorem steane_complementary_logical_cosets_cannot_be_mixed :
    physicalSteane1996CodeReadout.logicalZeroOddSectorCoefficient = 0 ∧
      ¬PhysicalSteaneDualCosetCodeAt
        physicalQecSteaneLogicalCosetsMixedControl := by
  refine ⟨rfl, ?_⟩
  intro incorrect
  norm_num [PhysicalSteaneDualCosetCodeAt,
    physicalQecSteaneLogicalCosetsMixedControl,
    physicalSteane1996CodeReadout,
    physicalCalderbankShor1996CodeReadout] at incorrect

theorem nested_css_inclusion_and_dual_orthogonality_are_indispensable :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      physicalCalderbankShor1996CodeReadout.nestedCodeInclusion = true ∧
        physicalCalderbankShor1996CodeReadout.dualCodeOrthogonality = true ∧
          ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
              physicalQecNestedInclusionMissingControl ∧
            ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                physicalQecDualOrthogonalityMissingControl := by
  refine ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecNestedInclusionMissingControl,
      physicalQecDualOrthogonalityMissingControl,
      physicalCalderbankShor1996CodeReadout]

theorem nested_css_dimensions_dual_cosets_and_fourier_codewords_are_distinct :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      physicalCalderbankShor1996CodeReadout.blockLength = 7 ∧
        physicalCalderbankShor1996CodeReadout.logicalQubitCount = 1 ∧
          physicalCalderbankShor1996CodeReadout.containingCodeDimension = 4 ∧
            physicalCalderbankShor1996CodeReadout.subcodeDimension = 3 ∧
              physicalCalderbankShor1996CodeReadout.computationalCodewordTermCount =
                  16 ∧
                ¬PhysicalCalderbankNestedDualCodeAt
                    physicalQecNestedSubcodeDimensionWrongControl ∧
                  ¬PhysicalCalderbankNestedDualCodeAt
                      physicalQecFourierBasisErasedControl := by
  refine ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalCalderbankNestedDualCodeAt,
      PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecNestedSubcodeDimensionWrongControl,
      physicalQecFourierBasisErasedControl,
      physicalCalderbankShor1996CodeReadout]

theorem seven_qubit_code_retains_two_logical_cosets_and_one_seventh_rate :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      physicalCalderbankShor1996CodeReadout.logicalCosetCount = 2 ∧
        physicalCalderbankShor1996CodeReadout.ambientHilbertDimension = 128 ∧
          physicalCalderbankShor1996CodeReadout.quantumCodeRate = 1 / 7 ∧
            ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                physicalQecLogicalCosetCountWrongControl ∧
              ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                  physicalQecLogicalDimensionWrongControl ∧
                ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                    physicalQecPhysicalDimensionWrongControl ∧
                  ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                      physicalQecCodeRateWrongControl := by
  refine ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecLogicalCosetCountWrongControl,
      physicalQecLogicalDimensionWrongControl,
      physicalQecPhysicalDimensionWrongControl,
      physicalQecCodeRateWrongControl,
      physicalCalderbankShor1996CodeReadout]

theorem distance_three_corrects_one_supported_coherent_qubit_not_two :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      physicalCalderbankShor1996CodeReadout.firstMinimumDistance = 3 ∧
        physicalCalderbankShor1996CodeReadout.correctableQubitCount = 1 ∧
          ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
              physicalQecTooManyErrorsClaimedControl ∧
            ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                physicalQecDistanceConditionWrongControl ∧
              ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                  physicalQecUnboundedErrorsClaimedControl := by
  refine ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecTooManyErrorsClaimedControl,
      physicalQecDistanceConditionWrongControl,
      physicalQecUnboundedErrorsClaimedControl,
      physicalCalderbankShor1996CodeReadout]

theorem complementary_syndromes_identify_errors_without_learning_logical_state :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      physicalCalderbankShor1996CodeReadout.amplitudeSyndromeBits = 3 ∧
        physicalCalderbankShor1996CodeReadout.phaseSyndromeBits = 3 ∧
          ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
              physicalQecAmplitudeSyndromeRevealsStateControl ∧
            ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                physicalQecPhaseSyndromeRevealsStateControl ∧
              ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                  physicalQecAmplitudeRecoveryMissingControl ∧
                ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                    physicalQecPhaseRecoveryMissingControl := by
  refine ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecAmplitudeSyndromeRevealsStateControl,
      physicalQecPhaseSyndromeRevealsStateControl,
      physicalQecAmplitudeRecoveryMissingControl,
      physicalQecPhaseRecoveryMissingControl,
      physicalCalderbankShor1996CodeReadout]

theorem supported_recovery_decouples_environment_without_universal_cloning :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      physicalCalderbankShor1996CodeReadout.environmentMayInitiallyBeEntangled =
          true ∧
        physicalCalderbankShor1996CodeReadout.recoveredStateIndependentOfEnvironment =
            true ∧
          physicalCalderbankShor1996CodeReadout.unknownStateDuplicated = false ∧
            ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                physicalQecEnvironmentNotDecoupledControl ∧
              ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                  physicalQecUnknownStateClonedControl ∧
                ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                    physicalQecNoCloningForbidsRecoveryControl := by
  refine ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecEnvironmentNotDecoupledControl,
      physicalQecUnknownStateClonedControl,
      physicalQecNoCloningForbidsRecoveryControl,
      physicalCalderbankShor1996CodeReadout]

theorem no_cloning_obstruction_coexists_with_exact_encoded_recovery :
    NonvacuousNoCloningCompatibleExactRecoveryAt
        physicalCalderbankNoCloningCompatibleRecoveryHandoff ∧
      NonvacuousNoCloningCompatibleExactRecoveryAt
          physicalSteaneNoCloningCompatibleRecoveryHandoff ∧
        physicalCalderbankNoCloningCompatibleRecoveryHandoff.recoveryProducesUniversalClone =
            false ∧
          physicalSteaneNoCloningCompatibleRecoveryHandoff.recoveryProducesUniversalClone =
              false ∧
            ¬NonvacuousNoCloningCompatibleExactRecoveryAt
                physicalDuplicatingRecoveryHandoff ∧
              ¬NonvacuousNoCloningCompatibleExactRecoveryAt
                  physicalRevealingRecoveryHandoff := by
  refine ⟨physical_calderbank_no_cloning_compatible_recovery_is_nonvacuous,
    physical_steane_no_cloning_compatible_recovery_is_nonvacuous,
    by simp [physicalCalderbankNoCloningCompatibleRecoveryHandoff],
    by simp [physicalSteaneNoCloningCompatibleRecoveryHandoff], ?_, ?_⟩
  all_goals
    simp [NonvacuousNoCloningCompatibleExactRecoveryAt,
      SelectedNoCloningRecoveryEncodingHandoffAt,
      physicalDuplicatingRecoveryHandoff,
      physicalRevealingRecoveryHandoff,
      physicalCalderbankNoCloningCompatibleRecoveryHandoff]

theorem steane_related_code_dimensions_and_complementary_coset_terms_are_distinct :
    PhysicalSteaneDualCosetCodeAt physicalSteane1996CodeReadout ∧
      physicalSteane1996CodeReadout.firstClassicalCodeDimension = 4 ∧
        physicalSteane1996CodeReadout.secondClassicalCodeDimension = 4 ∧
          physicalSteane1996CodeReadout.computationalCodewordTermCount = 8 ∧
            ¬PhysicalSteaneDualCosetCodeAt
                physicalQecSteaneDimensionIdentityWrongControl ∧
              ¬PhysicalSteaneDualCosetCodeAt
                  physicalQecSteaneCosetTermsWrongControl := by
  refine ⟨physical_steane_dual_coset_code_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalSteaneDualCosetCodeAt,
      PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecSteaneDimensionIdentityWrongControl,
      physicalQecSteaneCosetTermsWrongControl,
      physicalSteane1996CodeReadout,
      physicalCalderbankShor1996CodeReadout]

theorem steane_two_basis_theorems_restore_environment_coupled_logical_states :
    PhysicalSteaneDualCosetCodeAt physicalSteane1996CodeReadout ∧
      physicalSteane1996CodeReadout.theoremFiveCosetConstructionUsed = true ∧
        physicalSteane1996CodeReadout.theoremSixEnvironmentDisentanglementUsed =
            true ∧
          ¬PhysicalSteaneDualCosetCodeAt
              physicalQecSteaneTheoremFiveErasedControl ∧
            ¬PhysicalSteaneDualCosetCodeAt
                physicalQecSteaneTheoremSixErasedControl := by
  refine ⟨physical_steane_dual_coset_code_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalSteaneDualCosetCodeAt,
      PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecSteaneTheoremFiveErasedControl,
      physicalQecSteaneTheoremSixErasedControl,
      physicalSteane1996CodeReadout,
      physicalCalderbankShor1996CodeReadout]

theorem steane_unequal_distance_existence_remains_conditional :
    PhysicalSteaneDualCosetCodeAt physicalSteane1996CodeReadout ∧
      physicalSteane1996CodeReadout.unequalDistanceExistenceConjectured = true ∧
        physicalSteane1996CodeReadout.unequalDistanceExistenceProved = false ∧
          physicalSteane1996CodeReadout.asymptoticEqualDistanceRateEstablished =
              false ∧
            ¬PhysicalSteaneDualCosetCodeAt
                physicalQecSteaneUnequalDistanceClaimedProvedControl ∧
              ¬PhysicalSteaneDualCosetCodeAt
                  physicalQecSteaneConditionalRateClaimedEstablishedControl := by
  refine ⟨physical_steane_dual_coset_code_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalSteaneDualCosetCodeAt,
      PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecSteaneUnequalDistanceClaimedProvedControl,
      physicalQecSteaneConditionalRateClaimedEstablishedControl,
      physicalSteane1996CodeReadout,
      physicalCalderbankShor1996CodeReadout]

theorem finite_exact_recovery_does_not_establish_fault_tolerance_or_capacity :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      physicalCalderbankShor1996CodeReadout.faultTolerantComputationEstablished =
          false ∧
        physicalCalderbankShor1996CodeReadout.channelCapacitySaturated = false ∧
          ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
              physicalQecFaultToleranceClaimedControl ∧
            ¬PhysicalBoundedNoCloningCompatibleRecoveryAt
                physicalQecChannelCapacityClaimedControl := by
  refine ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBoundedNoCloningCompatibleRecoveryAt,
      physicalQecFaultToleranceClaimedControl,
      physicalQecChannelCapacityClaimedControl,
      physicalCalderbankShor1996CodeReadout]

theorem nested_fourier_and_steane_coset_parity_recovery_are_distinct_mechanisms :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      PhysicalSteaneDualCosetCodeAt physicalSteane1996CodeReadout ∧
        physicalCalderbankShor1996CodeReadout.construction ≠
            physicalSteane1996CodeReadout.construction ∧
          physicalCalderbankShor1996CodeReadout.computationalCodewordTermCount =
              16 ∧
            physicalSteane1996CodeReadout.computationalCodewordTermCount = 8 := by
  exact ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    physical_steane_dual_coset_code_is_nonvacuous,
    by decide, rfl, rfl⟩

theorem exact_quantum_recovery_source_overclaims_remain_epistemically_open :
    physicalQuantumCodePossibility.TentativeAt
        physicalQuantumCodeEstablishment
          .noCloningForbidsQuantumErrorCorrection
            .calderbankShor1996NestedDualCodes ∧
      physicalQuantumCodePossibility.TentativeAt
          physicalQuantumCodeEstablishment
            .encodedUnknownStateIsUniversallyCloned
              .calderbankShor1996NestedDualCodes ∧
        physicalQuantumCodePossibility.TentativeAt
            physicalQuantumCodeEstablishment
              .errorSyndromeMeasuresLogicalAmplitudes
                .calderbankShor1996NestedDualCodes ∧
          physicalQuantumCodePossibility.TentativeAt
              physicalQuantumCodeEstablishment
                .singleBasisCorrectsArbitraryCoherentError
                  .steane1996CosetParityChecks ∧
            physicalQuantumCodePossibility.TentativeAt
                physicalQuantumCodeEstablishment
                  .arbitrarilyManyErrorsCorrected
                    .steane1996CosetParityChecks ∧
              physicalQuantumCodePossibility.TentativeAt
                  physicalQuantumCodeEstablishment
                    .unequalDistanceExistenceUnconditionallyProved
                      .steane1996CosetParityChecks ∧
                physicalQuantumCodePossibility.TentativeAt
                    physicalQuantumCodeEstablishment
                      .faultTolerantComputationEstablished
                        .calderbankShor1996NestedDualCodes ∧
                  physicalQuantumCodePossibility.TentativeAt
                      physicalQuantumCodeEstablishment
                        .channelCapacitySaturated
                          .calderbankShor1996NestedDualCodes := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalQuantumCodePossibility, physicalQuantumCodeEstablishment]

theorem
    exact_recovery_distinguishes_nested_dual_codes_cosets_nocloning_syndromes_environment_and_source_scope :
    PhysicalCalderbankNestedDualCodeAt
        physicalCalderbankShor1996CodeReadout ∧
      PhysicalSteaneDualCosetCodeAt physicalSteane1996CodeReadout ∧
        NonvacuousNoCloningCompatibleExactRecoveryAt
            physicalCalderbankNoCloningCompatibleRecoveryHandoff ∧
          NonvacuousNoCloningCompatibleExactRecoveryAt
              physicalSteaneNoCloningCompatibleRecoveryHandoff ∧
            physicalCalderbankShor1996CodeReadout.computationalCodewordTermCount =
                16 ∧
              physicalSteane1996CodeReadout.computationalCodewordTermCount =
                  8 ∧
                physicalSteane1996CodeReadout.unequalDistanceExistenceProved =
                    false ∧
                  physicalCalderbankShor1996CodeReadout.faultTolerantComputationEstablished =
                      false := by
  exact ⟨physical_calderbank_nested_dual_code_is_nonvacuous,
    physical_steane_dual_coset_code_is_nonvacuous,
    physical_calderbank_no_cloning_compatible_recovery_is_nonvacuous,
    physical_steane_no_cloning_compatible_recovery_is_nonvacuous,
    rfl, rfl, rfl, rfl⟩


end Countermodels

end ExactQuantumErrorRecoveryContext

/--
The compatibility comparison uses the actual selected recovery and
replication models, even when their source papers have completely different
physical carrier types. Its relation-valued fields distinguish a distributed
encoding of one logical state from the production of an independent copy.
-/
structure NoCloningExactRecoveryHandoff
    (Description : Type uDescription)
    (Code : Type uCode)
    (LogicalState : Type uLogicalState)
    (EncodedState : Type uEncodedState)
    (ErrorFamily : Type uErrorFamily)
    (Error : Type uError)
    (Syndrome : Type uSyndrome)
    (Recovery : Type uRecovery)
    (Environment : Type uEnvironment)
    (Regime : Type uRegime)
    (ReplicationDescription : Type uReplicationDescription)
    (ReplicationSystem : Type uReplicationSystem)
    (ReplicationState : Type uReplicationState)
    (ReplicationDevice : Type uReplicationDevice)
    (ReplicationMachineState : Type uReplicationMachineState)
    (ReplicationOutput : Type uReplicationOutput)
    (ReplicationRegime : Type uReplicationRegime) where
  recoveryModel :
    ExactQuantumErrorRecoveryModel
      Description Code LogicalState EncodedState ErrorFamily Error Syndrome
        Recovery Environment Regime
  replicationModel :
    LinearStateReplicationModel
      ReplicationDescription ReplicationSystem ReplicationState
        ReplicationDevice ReplicationMachineState ReplicationOutput
          ReplicationRegime
  logicalStateMatchesReplicationStateAt :
    LogicalState -> ReplicationState -> Prop
  distributedEncodingAt : Code -> LogicalState -> EncodedState -> Prop
  encodedStateContainsIndependentCopyAt :
    EncodedState -> ReplicationState -> Prop
  recoveredStateContainsIndependentCopyAt :
    Recovery -> Recovery -> Error -> EncodedState -> ReplicationState -> Prop

namespace NoCloningExactRecoveryHandoff

variable
  {Description : Type uDescription}
  {Code : Type uCode}
  {LogicalState : Type uLogicalState}
  {EncodedState : Type uEncodedState}
  {ErrorFamily : Type uErrorFamily}
  {Error : Type uError}
  {Syndrome : Type uSyndrome}
  {Recovery : Type uRecovery}
  {Environment : Type uEnvironment}
  {Regime : Type uRegime}
  {ReplicationDescription : Type uReplicationDescription}
  {ReplicationSystem : Type uReplicationSystem}
  {ReplicationState : Type uReplicationState}
  {ReplicationDevice : Type uReplicationDevice}
  {ReplicationMachineState : Type uReplicationMachineState}
  {ReplicationOutput : Type uReplicationOutput}
  {ReplicationRegime : Type uReplicationRegime}

/--
One actual unknown state is encoded into a distributed codeword, both
syndromes remain private, and neither encoding nor recovery creates a second
independent copy of the selected no-cloning state.
-/
def SelectedNoCloningExactRecoveryCompatibilityAt
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime) : Prop :=
  handoff.logicalStateMatchesReplicationStateAt
      handoff.recoveryModel.logicalState
        handoff.replicationModel.superposedState /\
    handoff.recoveryModel.encodesAt
        handoff.recoveryModel.code handoff.recoveryModel.logicalState
          handoff.recoveryModel.encodedState handoff.recoveryModel.regime /\
      handoff.distributedEncodingAt handoff.recoveryModel.code
          handoff.recoveryModel.logicalState
            handoff.recoveryModel.encodedState /\
        ¬handoff.recoveryModel.amplitudeSyndromeRevealsLogicalStateAt
            handoff.recoveryModel.amplitudeSyndrome
              handoff.recoveryModel.logicalState
                handoff.recoveryModel.regime /\
          ¬handoff.recoveryModel.phaseSyndromeRevealsLogicalStateAt
              handoff.recoveryModel.phaseSyndrome
                handoff.recoveryModel.logicalState
                  handoff.recoveryModel.regime /\
            ¬handoff.encodedStateContainsIndependentCopyAt
                handoff.recoveryModel.encodedState
                  handoff.replicationModel.superposedState /\
              ¬handoff.recoveredStateContainsIndependentCopyAt
                  handoff.recoveryModel.amplitudeRecovery
                    handoff.recoveryModel.phaseRecovery
                      handoff.recoveryModel.error
                        handoff.recoveryModel.encodedState
                          handoff.replicationModel.superposedState

/-- Exact supported-error recovery and arbitrary-state no-cloning coexist. -/
def NonvacuousNoCloningExactRecoveryCompositionAt
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime) : Prop :=
  handoff.recoveryModel.NonvacuousExactQuantumErrorRecoveryAt /\
    handoff.replicationModel.NonvacuousLinearStateReplicationObstructionAt /\
      handoff.SelectedNoCloningExactRecoveryCompatibilityAt

/--
The exact independently selected recovery and replication contexts retain
their distinct source explanations and a third derivation establishing that
the selected distributed encoding does not create an independent copy.
-/
def SourceSensitiveNoCloningExactRecoveryHandoffAt
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    (recoveryContext :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    (replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime)
    {RecoveryDerivation ReplicationDerivation HandoffDerivation :
      Type uDerivation}
    (recoverySourceDerivation : RecoveryDerivation)
    (recoveryDerivationObtains : RecoveryDerivation -> Prop)
    (replicationSourceDerivation : ReplicationDerivation)
    (replicationDerivationObtains : ReplicationDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  recoveryContext.SelectedExactRecoverySemanticsAt handoff.recoveryModel /\
    replicationContext.SelectedLinearReplicationSemanticsAt
        handoff.replicationModel /\
      handoff.SelectedNoCloningExactRecoveryCompatibilityAt /\
        (handoff.recoveryModel
          |>.DirectSourceMechanisticExactRecoveryExplanationAt
            recoverySourceDerivation recoveryDerivationObtains) /\
          (handoff.replicationModel
            |>.DirectSourceStructuralLinearReplicationObstructionExplanationAt
              replicationSourceDerivation replicationDerivationObtains) /\
            handoffDerivationObtains handoffSourceDerivation

/-- Both physical endpoints and all three independent derivations coexist. -/
def SourceSensitiveNoCloningExactRecoveryCompositionAt
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    (recoveryContext :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    (replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime)
    {RecoveryDerivation ReplicationDerivation HandoffDerivation :
      Type uDerivation}
    (recoverySourceDerivation : RecoveryDerivation)
    (recoveryDerivationObtains : RecoveryDerivation -> Prop)
    (replicationSourceDerivation : ReplicationDerivation)
    (replicationDerivationObtains : ReplicationDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousNoCloningExactRecoveryCompositionAt /\
    handoff.SourceSensitiveNoCloningExactRecoveryHandoffAt
      recoveryContext replicationContext
        recoverySourceDerivation recoveryDerivationObtains
          replicationSourceDerivation replicationDerivationObtains
            handoffSourceDerivation handoffDerivationObtains

/--
An inhabited recovery result already supplies the actual encoding and
nonrevealing syndromes; state identification, distributed-codeword meaning,
and both no-copy judgments remain separate compatibility obligations.
-/
theorem
    selected_state_distributed_encoding_and_copy_exclusion_realize_compatibility
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    (recovery : handoff.recoveryModel.NonvacuousExactQuantumErrorRecoveryAt)
    (stateAlignment :
      handoff.logicalStateMatchesReplicationStateAt
        handoff.recoveryModel.logicalState
          handoff.replicationModel.superposedState)
    (distributedEncoding :
      handoff.distributedEncodingAt handoff.recoveryModel.code
        handoff.recoveryModel.logicalState
          handoff.recoveryModel.encodedState)
    (encodedNoCopy :
      ¬handoff.encodedStateContainsIndependentCopyAt
        handoff.recoveryModel.encodedState
          handoff.replicationModel.superposedState)
    (recoveredNoCopy :
      ¬handoff.recoveredStateContainsIndependentCopyAt
        handoff.recoveryModel.amplitudeRecovery
          handoff.recoveryModel.phaseRecovery handoff.recoveryModel.error
            handoff.recoveryModel.encodedState
              handoff.replicationModel.superposedState) :
    handoff.SelectedNoCloningExactRecoveryCompatibilityAt :=
  ⟨stateAlignment, recovery.2.2.2.1, distributedEncoding,
    recovery.2.2.2.2.2.2.2.1,
    recovery.2.2.2.2.2.2.2.2.2.2.1,
    encodedNoCopy, recoveredNoCopy⟩

/-- Two inhabited child results still require the actual encoding comparison. -/
theorem recovery_obstruction_and_encoding_compatibility_realize_no_cloning_composition
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    (recovery : handoff.recoveryModel.NonvacuousExactQuantumErrorRecoveryAt)
    (noCloning :
      handoff.replicationModel.NonvacuousLinearStateReplicationObstructionAt)
    (compatibility : handoff.SelectedNoCloningExactRecoveryCompatibilityAt) :
    handoff.NonvacuousNoCloningExactRecoveryCompositionAt :=
  ⟨recovery, noCloning, compatibility⟩

/-- The separate encoding argument joins two independently sourced children. -/
theorem
    source_explanations_and_encoding_derivation_realize_source_sensitive_no_cloning_recovery_handoff
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    (recoveryContext :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    (replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime)
    {RecoveryDerivation ReplicationDerivation HandoffDerivation :
      Type uDerivation}
    (recoverySourceDerivation : RecoveryDerivation)
    (recoveryDerivationObtains : RecoveryDerivation -> Prop)
    (replicationSourceDerivation : ReplicationDerivation)
    (replicationDerivationObtains : ReplicationDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (recoverySelected :
      recoveryContext.SelectedExactRecoverySemanticsAt
        handoff.recoveryModel)
    (replicationSelected :
      replicationContext.SelectedLinearReplicationSemanticsAt
        handoff.replicationModel)
    (compatibility : handoff.SelectedNoCloningExactRecoveryCompatibilityAt)
    (recoveryExplanation :
      handoff.recoveryModel.DirectSourceMechanisticExactRecoveryExplanationAt
        recoverySourceDerivation recoveryDerivationObtains)
    (replicationExplanation :
      handoff.replicationModel
        |>.DirectSourceStructuralLinearReplicationObstructionExplanationAt
          replicationSourceDerivation replicationDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveNoCloningExactRecoveryHandoffAt
      recoveryContext replicationContext
        recoverySourceDerivation recoveryDerivationObtains
          replicationSourceDerivation replicationDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨recoverySelected, replicationSelected, compatibility,
    recoveryExplanation, replicationExplanation, handoffSourceRealized⟩

/-- Three independent derivations retain both nonvacuous physical results. -/
theorem
    source_explanations_and_encoding_derivation_realize_source_sensitive_no_cloning_recovery_composition
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    (recoveryContext :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime)
    (replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime)
    {RecoveryDerivation ReplicationDerivation HandoffDerivation :
      Type uDerivation}
    (recoverySourceDerivation : RecoveryDerivation)
    (recoveryDerivationObtains : RecoveryDerivation -> Prop)
    (replicationSourceDerivation : ReplicationDerivation)
    (replicationDerivationObtains : ReplicationDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (composed : handoff.NonvacuousNoCloningExactRecoveryCompositionAt)
    (recoverySelected :
      recoveryContext.SelectedExactRecoverySemanticsAt
        handoff.recoveryModel)
    (replicationSelected :
      replicationContext.SelectedLinearReplicationSemanticsAt
        handoff.replicationModel)
    (recoveryExplanation :
      handoff.recoveryModel.DirectSourceMechanisticExactRecoveryExplanationAt
        recoverySourceDerivation recoveryDerivationObtains)
    (replicationExplanation :
      handoff.replicationModel
        |>.DirectSourceStructuralLinearReplicationObstructionExplanationAt
          replicationSourceDerivation replicationDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveNoCloningExactRecoveryCompositionAt
      recoveryContext replicationContext
        recoverySourceDerivation recoveryDerivationObtains
          replicationSourceDerivation replicationDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨composed,
    handoff
      |>.source_explanations_and_encoding_derivation_realize_source_sensitive_no_cloning_recovery_handoff
        recoveryContext replicationContext
          recoverySourceDerivation recoveryDerivationObtains
            replicationSourceDerivation replicationDerivationObtains
              handoffSourceDerivation handoffDerivationObtains
                recoverySelected replicationSelected composed.2.2
                  recoveryExplanation replicationExplanation
                    handoffSourceRealized⟩

/-- Forgetting source provenance preserves both actual physical results. -/
theorem source_sensitive_no_cloning_recovery_composition_entails_ordinary_composition
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    {recoveryContext :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    {replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime}
    {RecoveryDerivation ReplicationDerivation HandoffDerivation :
      Type uDerivation}
    {recoverySourceDerivation : RecoveryDerivation}
    {recoveryDerivationObtains : RecoveryDerivation -> Prop}
    {replicationSourceDerivation : ReplicationDerivation}
    {replicationDerivationObtains : ReplicationDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNoCloningExactRecoveryCompositionAt
        recoveryContext replicationContext
          recoverySourceDerivation recoveryDerivationObtains
            replicationSourceDerivation replicationDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.NonvacuousNoCloningExactRecoveryCompositionAt :=
  sourceSensitive.1

/-- The recovery source remains independent of the no-cloning argument. -/
theorem source_sensitive_no_cloning_recovery_handoff_exposes_recovery_derivation
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    {recoveryContext :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    {replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime}
    {RecoveryDerivation ReplicationDerivation HandoffDerivation :
      Type uDerivation}
    {recoverySourceDerivation : RecoveryDerivation}
    {recoveryDerivationObtains : RecoveryDerivation -> Prop}
    {replicationSourceDerivation : ReplicationDerivation}
    {replicationDerivationObtains : ReplicationDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNoCloningExactRecoveryHandoffAt
        recoveryContext replicationContext
          recoverySourceDerivation recoveryDerivationObtains
            replicationSourceDerivation replicationDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    recoveryDerivationObtains recoverySourceDerivation :=
  handoff.recoveryModel
    |>.source_mechanistic_exact_recovery_explanation_exposes_derivation
      sourceSensitive.2.2.2.1

/-- The no-cloning source remains independent of the recovery calculation. -/
theorem source_sensitive_no_cloning_recovery_handoff_exposes_replication_derivation
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    {recoveryContext :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    {replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime}
    {RecoveryDerivation ReplicationDerivation HandoffDerivation :
      Type uDerivation}
    {recoverySourceDerivation : RecoveryDerivation}
    {recoveryDerivationObtains : RecoveryDerivation -> Prop}
    {replicationSourceDerivation : ReplicationDerivation}
    {replicationDerivationObtains : ReplicationDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNoCloningExactRecoveryHandoffAt
        recoveryContext replicationContext
          recoverySourceDerivation recoveryDerivationObtains
            replicationSourceDerivation replicationDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    replicationDerivationObtains replicationSourceDerivation :=
  handoff.replicationModel
    |>.source_structural_replication_explanation_exposes_derivation
      sourceSensitive.2.2.2.2.1

/-- Neither child explanation manufactures the distributed-encoding bridge. -/
theorem source_sensitive_no_cloning_recovery_handoff_exposes_encoding_derivation
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    {recoveryContext :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    {replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime}
    {RecoveryDerivation ReplicationDerivation HandoffDerivation :
      Type uDerivation}
    {recoverySourceDerivation : RecoveryDerivation}
    {recoveryDerivationObtains : RecoveryDerivation -> Prop}
    {replicationSourceDerivation : ReplicationDerivation}
    {replicationDerivationObtains : ReplicationDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNoCloningExactRecoveryHandoffAt
        recoveryContext replicationContext
          recoverySourceDerivation recoveryDerivationObtains
            replicationSourceDerivation replicationDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourceSensitive.2.2.2.2.2

/--
The recovered encoded state is restored and decoupled while arbitrary-state
replication remains impossible and neither stage creates an independent copy.
-/
theorem source_sensitive_no_cloning_recovery_retains_restoration_without_copying
    (handoff :
      NoCloningExactRecoveryHandoff
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime ReplicationDescription ReplicationSystem
            ReplicationState ReplicationDevice ReplicationMachineState
              ReplicationOutput ReplicationRegime)
    {recoveryContext :
      ExactQuantumErrorRecoveryContext
        Description Code LogicalState EncodedState ErrorFamily Error Syndrome
          Recovery Environment Regime}
    {replicationContext :
      LinearStateReplicationContext
        ReplicationDescription ReplicationSystem ReplicationState
          ReplicationDevice ReplicationMachineState ReplicationOutput
            ReplicationRegime}
    {RecoveryDerivation ReplicationDerivation HandoffDerivation :
      Type uDerivation}
    {recoverySourceDerivation : RecoveryDerivation}
    {recoveryDerivationObtains : RecoveryDerivation -> Prop}
    {replicationSourceDerivation : ReplicationDerivation}
    {replicationDerivationObtains : ReplicationDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveNoCloningExactRecoveryCompositionAt
        recoveryContext replicationContext
          recoverySourceDerivation recoveryDerivationObtains
            replicationSourceDerivation replicationDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    ¬handoff.replicationModel.ArbitraryStateReplicator /\
      handoff.recoveryModel.encodedStateRestoredAt
          handoff.recoveryModel.amplitudeRecovery
            handoff.recoveryModel.phaseRecovery
              handoff.recoveryModel.error handoff.recoveryModel.encodedState
                handoff.recoveryModel.regime /\
        handoff.recoveryModel.recoveredSystemIndependentOfEnvironmentAt
            handoff.recoveryModel.amplitudeRecovery
              handoff.recoveryModel.phaseRecovery handoff.recoveryModel.error
                handoff.recoveryModel.encodedState
                  handoff.recoveryModel.environment
                    handoff.recoveryModel.regime /\
          ¬handoff.encodedStateContainsIndependentCopyAt
              handoff.recoveryModel.encodedState
                handoff.replicationModel.superposedState /\
            ¬handoff.recoveredStateContainsIndependentCopyAt
                handoff.recoveryModel.amplitudeRecovery
                  handoff.recoveryModel.phaseRecovery
                    handoff.recoveryModel.error
                      handoff.recoveryModel.encodedState
                        handoff.replicationModel.superposedState := by
  rcases sourceSensitive.1 with ⟨recovery, noCloning, compatibility⟩
  exact
    ⟨noCloning.2.2.2.2,
      recovery.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      recovery.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      compatibility.2.2.2.2.2.1,
      compatibility.2.2.2.2.2.2⟩

namespace Countermodels

open ExactQuantumErrorRecoveryContext.Countermodels
open LinearStateReplicationContext.Countermodels

/--
The finite witness retains different logical-state and replication-state
carriers, a genuine distributed codeword, two nonrevealing recovery stages,
and a distinct selected superposition that cannot be universally copied.
-/
def physicalNoCloningDistributedRecoveryHandoff :
    NoCloningExactRecoveryHandoff
      PhysicalRecoveryDescription PhysicalRecoveryCode
        PhysicalRecoveryLogicalState PhysicalRecoveryEncodedState
          PhysicalRecoveryErrorFamily PhysicalRecoveryError
            PhysicalRecoverySyndrome PhysicalRecoveryOperation
              PhysicalRecoveryEnvironment PhysicalRecoveryRegime
                PhysicalReplicationDescription PhysicalReplicationSystem
                  PhysicalReplicationState PhysicalReplicationDevice
                    PhysicalReplicationMachine PhysicalReplicationOutput
                      PhysicalReplicationRegime where
  recoveryModel := physicalExactRecoveryModel
  replicationModel := physicalPolarizationReplicationModel
  logicalStateMatchesReplicationStateAt
    | .logicalProtected, .polarizedSuperposition => True
    | _, _ => False
  distributedEncodingAt
    | .nestedCode, .logicalProtected, .nestedBlock => True
    | _, _, _ => False
  encodedStateContainsIndependentCopyAt := fun _ _ => False
  recoveredStateContainsIndependentCopyAt := fun _ _ _ _ _ => False

/-- Real exact recovery and real no-cloning coexist on different carriers. -/
theorem distributed_exact_recovery_and_no_cloning_have_nonvacuous_composition :
    physicalNoCloningDistributedRecoveryHandoff
      |>.NonvacuousNoCloningExactRecoveryCompositionAt := by
  obtain ⟨_, _, _, _, _, _, _, _, recovery, _⟩ :=
    exact_recovery_distinguishes_syndromes_repairs_encodings_and_nonrevealing_controls
  obtain ⟨_, _, _, _, _, _, _, _, _, obstruction, _⟩ :=
    quantum_no_cloning_distinguishes_basis_superposition_outputs_devices_and_controls
  have recovered := recovery.2
  refine ⟨recovered, obstruction.2, ?_⟩
  exact
    ⟨trivial, recovered.2.2.2.1, trivial,
      recovered.2.2.2.2.2.2.2.1,
      recovered.2.2.2.2.2.2.2.2.2.2.1,
      fun impossible => impossible, fun impossible => impossible⟩

def independentlyCopiedEncodedStateHandoff :=
  { physicalNoCloningDistributedRecoveryHandoff with
    encodedStateContainsIndependentCopyAt :=
      fun (encoded : PhysicalRecoveryEncodedState)
        (state : PhysicalReplicationState) =>
        encoded = PhysicalRecoveryEncodedState.nestedBlock /\
          state = PhysicalReplicationState.polarizedSuperposition }

/-- Correct recovery and no-cloning do not permit an independently copied state. -/
theorem exact_recovery_and_no_cloning_do_not_license_independent_encoded_copy :
    (independentlyCopiedEncodedStateHandoff.recoveryModel
        |>.NonvacuousExactQuantumErrorRecoveryAt) /\
      (independentlyCopiedEncodedStateHandoff.replicationModel
          |>.NonvacuousLinearStateReplicationObstructionAt) /\
        (independentlyCopiedEncodedStateHandoff
            |>.encodedStateContainsIndependentCopyAt .nestedBlock
              .polarizedSuperposition) /\
          ¬(independentlyCopiedEncodedStateHandoff
            |>.SelectedNoCloningExactRecoveryCompatibilityAt) := by
  have composed :=
    distributed_exact_recovery_and_no_cloning_have_nonvacuous_composition
  refine ⟨composed.1, composed.2.1, ⟨rfl, rfl⟩, ?_⟩
  exact fun compatibility => compatibility.2.2.2.2.2.1 ⟨rfl, rfl⟩

def availableNoCloningRecoveryChildDerivationObtains : Unit -> Prop :=
  fun _ => True

inductive MissingNoCloningRecoveryHandoffDerivation where
  | absent

def missingNoCloningRecoveryHandoffDerivationObtains :
    MissingNoCloningRecoveryHandoffDerivation -> Prop :=
  fun _ => False

/--
Completed distributed recovery, the actual no-cloning obstruction, and both
independently sourced child explanations do not establish the separate
encoding-compatibility argument.
-/
theorem
    completed_no_cloning_recovery_and_child_sources_without_encoding_derivation_have_no_source_sensitive_composition :
    (physicalNoCloningDistributedRecoveryHandoff
        |>.NonvacuousNoCloningExactRecoveryCompositionAt) /\
      (physicalExactRecoveryModel
        |>.DirectSourceMechanisticExactRecoveryExplanationAt
          () availableNoCloningRecoveryChildDerivationObtains) /\
        (physicalPolarizationReplicationModel
          |>.DirectSourceStructuralLinearReplicationObstructionExplanationAt
            () availableNoCloningRecoveryChildDerivationObtains) /\
          ¬(physicalNoCloningDistributedRecoveryHandoff
            |>.SourceSensitiveNoCloningExactRecoveryCompositionAt
              physicalExactRecoveryContext physicalPolarizationReplicationContext
                () availableNoCloningRecoveryChildDerivationObtains
                  () availableNoCloningRecoveryChildDerivationObtains
                    .absent
                      missingNoCloningRecoveryHandoffDerivationObtains) := by
  have composed :=
    distributed_exact_recovery_and_no_cloning_have_nonvacuous_composition
  have recoveryExplanation :=
    physicalExactRecoveryModel
      |>.source_derivation_and_nonvacuous_exact_recovery_realize_source_mechanistic_explanation
        () availableNoCloningRecoveryChildDerivationObtains
          trivial composed.1
  have replicationEstablished :
      physicalPolarizationReplicationContext
        |>.EstablishedLinearStateReplicationObstructionAt
          physicalPolarizationReplicationModel :=
    ⟨rfl, composed.2.1⟩
  have replicationRoute :=
    physicalPolarizationReplicationContext
      |>.established_obstruction_exposes_complete_route
        replicationEstablished
  have replicationExplanation :=
    physicalPolarizationReplicationModel
      |>.source_derivation_and_technical_route_realize_structural_replication_obstruction
        () availableNoCloningRecoveryChildDerivationObtains
          trivial replicationRoute.2
  refine ⟨composed, recoveryExplanation, replicationExplanation, ?_⟩
  intro sourceSensitive
  exact
    physicalNoCloningDistributedRecoveryHandoff
      |>.source_sensitive_no_cloning_recovery_handoff_exposes_encoding_derivation
        sourceSensitive.2

end Countermodels

end NoCloningExactRecoveryHandoff

end PhysicsLogic.Framework
