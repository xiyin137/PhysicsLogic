import PhysicsLogic.Framework.ExactQuantumErrorRecovery
import PhysicsLogic.Philosophy.Symmetry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic

/-!
An independent fixed-support quantum recovery test of the logic in
Calderbank-Shor 1996, section IV, and Steane 1996, Theorem 6.

The three-qubit code has logical states
  |0_L> = (|000> + |110>)/sqrt(2),
  |1_L> = (|011> + |101>)/sqrt(2).
It corrects arbitrary noise on the known first-qubit support, with distinct
amplitude and phase apparatus records. This is not either paper's seven-qubit
code and does not claim correction at every unknown single-qubit location.
All amplitudes, recovery matrices, local coupling, and density readouts are
constructed here, without paper imports or prebuilt witnesses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.QuantumInformation

open PhysicsLogic.Framework.CoherentQuantumRecovery
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Physical := Bit × (Bit × Bit)

def indices : Indices where
  LogicalBasis := Bit
  PhysicalBasis := Physical
  RestrictedWord := Bit
  BitError := Bit
  PhaseError := Bit
  FirstRecord := Bit
  SecondRecord := Bit

def oneBitWord : Bit ≃ BinaryWord 1 where
  toFun value := ![value]
  invFun word := word 0
  left_inv _ := rfl
  right_inv word := by
    funext index
    fin_cases index
    rfl

def physicalSplit : Physical ≃ (BinaryWord 2 × BinaryWord 1) where
  toFun physical := (![physical.2.1, physical.2.2], ![physical.1])
  invFun words := (words.2 0, words.1 0, words.1 1)
  left_inv _ := rfl
  right_inv words := by
    rcases words with ⟨spectator, localWord⟩
    apply Prod.ext
    · funext index
      fin_cases index <;> rfl
    · funext index
      fin_cases index
      rfl

def coordinates : SupportedCoordinates indices where
  spectatorQubits := 2
  supportedQubits := 1
  splitPhysical := physicalSplit
  restrictedValues := oneBitWord
  bitPatterns := oneBitWord
  phasePatterns := oneBitWord

def parity (physical : Physical) : Bit :=
  physical.1 + physical.2.1 + physical.2.2

def repairedWord (physical : Physical) : Physical :=
  (physical.2.1 + physical.2.2, physical.2.1, physical.2.2)

def firstOutput (physical : Physical) : Physical × Bit :=
  (repairedWord physical, parity physical)

def firstRecoveryRat : Matrix (Physical × Bit) Physical Rat :=
  fun output input => if output = firstOutput input then 1 else 0

def phaseSignRat (value : Bit) : Rat := if value = 0 then 1 else -1

def secondRecoveryRat : Matrix (Physical × Bit) Physical Rat :=
  fun output input =>
    if output.1.2.2 = input.2.2 ∧ parity output.1 = parity input then
      (1 / 2 : Rat) * phaseSignRat (input.1 * output.2)
    else 0

def firstRecovery : Matrix (Physical × Bit) Physical Complex :=
  firstRecoveryRat.map (fun value => (value : Complex))

def secondRecovery : Matrix (Physical × Bit) Physical Complex :=
  secondRecoveryRat.map (fun value => (value : Complex))

def rootHalf : Complex := (Real.sqrt 2 : Complex) / 2

theorem root_half_real : star rootHalf = rootHalf := by
  simp [rootHalf]

theorem root_half_square : rootHalf ^ 2 = (1 / 2 : Complex) := by
  have root : (Real.sqrt 2 : Complex) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)
  norm_num [rootHalf, div_pow, root]

def supportWord (logical : Bit) (physical : Physical) : Rat :=
  if physical.2.2 = logical ∧ parity physical = 0 then 1 else 0

def normalizedVector {Index : Type*} (state : Index -> Rat) : Index -> Complex :=
  fun index => rootHalf * (state index : Complex)

def codeword (logical : Bit) : Physical -> Complex := normalizedVector (supportWord logical)

def restrictedSupport (logical word : Bit) (physical : Physical) : Rat :=
  if physical.1 = word then supportWord logical physical else 0

def bitDamagedSupport (logical word error : Bit) (physical : Physical) : Rat :=
  restrictedSupport logical word (physical.1 + error, physical.2.1, physical.2.2)

def phaseDamagedSupport (logical error : Bit) (physical : Physical) : Rat :=
  phaseSignRat (physical.1 * error) * supportWord logical physical

def fourierCoefficient (word error : Bit) : Rat := (1 / 2) * phaseSignRat (word * error)

def recordSupport (error record : Bit) : Rat :=
  if record = error then 1 else 0

def model : Model indices where
  codeword := codeword
  restrictedWord logical word := normalizedVector (restrictedSupport logical word)
  bitDamagedWord logical word error := normalizedVector (bitDamagedSupport logical word error)
  phaseDamagedWord logical error := normalizedVector (phaseDamagedSupport logical error)
  complementaryCoefficient word error := (fourierCoefficient word error : Complex)
  firstRecord error record := (recordSupport error record : Complex)
  secondRecord error record := (recordSupport error record : Complex)
  firstRecovery := firstRecovery
  secondRecovery := secondRecovery

theorem project_word_formula (word : Bit) (state : Physical -> Complex) (physical : Physical) :
    coordinates.projectWord word state physical =
      if physical.1 = word then state physical else 0 := by
  change (if oneBitWord physical.1 = oneBitWord word then state physical else 0) = _
  simp only [oneBitWord.injective.eq_iff]

theorem flip_physical_formula (error : Bit) (physical : Physical) :
    coordinates.flipPhysical error physical =
      (physical.1 + error, physical.2.1, physical.2.2) := rfl

theorem phase_component_formula (error : Bit) (state : Physical -> Complex) (physical : Physical) :
    coordinates.phaseComponent error state physical =
      (phaseSignRat (physical.1 * error) : Complex) * state physical := by
  simp [SupportedCoordinates.phaseComponent, SupportedCoordinates.character,
    coordinates, physicalSplit, oneBitWord, phaseSignRat]
  split_ifs <;> norm_num

theorem fourier_coefficient_formula (word error : Bit) :
    coordinates.inverseFourierCoefficient word error = (fourierCoefficient word error : Complex) := by
  simp [SupportedCoordinates.inverseFourierCoefficient, SupportedCoordinates.character,
    coordinates, oneBitWord, fourierCoefficient, phaseSignRat]
  split_ifs <;> norm_num

theorem binary_components : model.BinaryComponentsAt coordinates := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro logical word
    ext physical
    change normalizedVector (restrictedSupport logical word) physical =
      coordinates.projectWord word (codeword logical) physical
    rw [project_word_formula]
    by_cases selected : physical.1 = word <;>
      simp [normalizedVector, restrictedSupport, codeword, selected]
  · intro logical word error
    change Bit at logical word error
    ext physical
    change normalizedVector (bitDamagedSupport logical word error) physical =
      coordinates.projectWord word (codeword logical) (coordinates.flipPhysical error physical)
    rw [flip_physical_formula, project_word_formula]
    by_cases selected : physical.1 + (error : Bit) = (word : Bit) <;>
      simp [normalizedVector, bitDamagedSupport, restrictedSupport, codeword, selected]
  · intro logical error
    ext physical
    change normalizedVector (phaseDamagedSupport logical error) physical =
      coordinates.phaseComponent error (codeword logical) physical
    rw [phase_component_formula]
    simp only [normalizedVector, phaseDamagedSupport, codeword, Rat.cast_mul]
    ring
  · intro word error
    exact (fourier_coefficient_formula word error).symm

theorem sum_bit {Value : Type*} [AddCommMonoid Value] (function : Bit -> Value) :
    (∑ bit, function bit) = function 0 + function 1 := by
  have enumeration : (Finset.univ : Finset Bit) = {0, 1} := by decide
  rw [enumeration]
  simp

theorem rational_gram_gives_complex_isometry
    {Input Output : Type} [Fintype Input] [Fintype Output] [DecidableEq Input]
    (operator : Matrix Output Input Rat) (gram : operator.transpose * operator = 1) :
    IsometricMatrixAt (operator.map (fun value => (value : Complex))) := by
  classical
  unfold IsometricMatrixAt
  ext first second
  have entry := congrArg (fun matrix => matrix first second) gram
  have complexEntry := congrArg (fun value : Rat => (value : Complex)) entry
  by_cases same : first = second <;>
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Matrix.one_apply, same] using complexEntry

theorem rational_matrix_on_normalized_vector
    {Input Output : Type} [Fintype Input]
    (operator : Matrix Output Input Rat) (state : Input -> Rat) :
    (operator.map (fun value => (value : Complex))).mulVec (normalizedVector state) =
      normalizedVector (operator.mulVec state) := by
  ext output
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, normalizedVector,
    Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro input _
  ring

theorem first_recovery_rational_gram : firstRecoveryRat.transpose * firstRecoveryRat = 1 := by
  decide +kernel

theorem second_recovery_rational_gram : secondRecoveryRat.transpose * secondRecoveryRat = 1 := by
  decide +kernel

theorem support_gram : ∀ first second : Bit,
    (∑ physical : Physical, supportWord first physical * supportWord second physical) =
      if first = second then 2 else 0 := by
  decide +kernel

theorem rational_first_correction : ∀ (logical word error : Bit) (output : Physical × Bit),
    firstRecoveryRat.mulVec (bitDamagedSupport logical word error) output =
      restrictedSupport logical word output.1 * recordSupport error output.2 := by
  decide +kernel

theorem rational_complementary_expansion : ∀ (logical word : Bit) (physical : Physical),
    restrictedSupport logical word physical =
      ∑ error : Bit, fourierCoefficient word error * phaseDamagedSupport logical error physical := by
  decide +kernel

theorem rational_second_correction : ∀ (logical error : Bit) (output : Physical × Bit),
    secondRecoveryRat.mulVec (phaseDamagedSupport logical error) output =
      supportWord logical output.1 * recordSupport error output.2 := by
  decide +kernel

theorem first_recovery_isometric : IsometricMatrixAt firstRecovery := by
  exact rational_gram_gives_complex_isometry firstRecoveryRat first_recovery_rational_gram

theorem second_recovery_isometric : IsometricMatrixAt secondRecovery := by
  exact rational_gram_gives_complex_isometry secondRecoveryRat second_recovery_rational_gram

theorem encoding_isometric : IsometricMatrixAt model.encodingMatrix := by
  classical
  unfold IsometricMatrixAt
  ext first second
  have entry (physical : Physical) :
      star (codeword first physical) * codeword second physical =
        (1 / 2 : Complex) * ((supportWord first physical * supportWord second physical : Rat) : Complex) := by
    simp only [codeword, normalizedVector, star_mul, root_half_real, star_ratCast, Rat.cast_mul]
    calc
      _ = rootHalf ^ 2 * ((supportWord first physical : Complex) * (supportWord second physical : Complex)) := by ring
      _ = _ := by rw [root_half_square]
  change (∑ physical : Physical, star (codeword first physical) * codeword second physical) = _
  simp_rw [entry]
  rw [← Finset.mul_sum, ← Rat.cast_sum, support_gram]
  by_cases same : first = second <;> simp [Matrix.one_apply, same]

theorem physical_operations : model.PhysicalOperationsAt :=
  ⟨encoding_isometric, first_recovery_isometric, second_recovery_isometric⟩

theorem first_basis_correction : model.FirstBasisCorrectionAt := by
  intro logical word error
  change firstRecovery.mulVec (normalizedVector (bitDamagedSupport logical word error)) = _
  rw [firstRecovery, rational_matrix_on_normalized_vector]
  ext output
  change rootHalf * ((firstRecoveryRat.mulVec (bitDamagedSupport logical word error) output : Rat) : Complex) =
    (rootHalf * (restrictedSupport logical word output.1 : Complex)) * (recordSupport error output.2 : Complex)
  rw [rational_first_correction, Rat.cast_mul]
  ring

theorem complementary_basis_expansion : model.ComplementaryBasisExpansionAt := by
  intro logical word
  ext physical
  change rootHalf * (restrictedSupport logical word physical : Complex) =
    (∑ error : Bit, (fourierCoefficient word error : Complex) •
      normalizedVector (phaseDamagedSupport logical error)) physical
  rw [rational_complementary_expansion]
  simp only [Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, normalizedVector]
  apply Finset.sum_congr rfl
  intro error _
  ring

theorem second_basis_correction : model.SecondBasisCorrectionAt := by
  intro logical error
  change secondRecovery.mulVec (normalizedVector (phaseDamagedSupport logical error)) = _
  rw [secondRecovery, rational_matrix_on_normalized_vector]
  ext output
  change rootHalf * ((secondRecoveryRat.mulVec (phaseDamagedSupport logical error) output : Rat) : Complex) =
    (rootHalf * (supportWord logical output.1 : Complex)) * (recordSupport error output.2 : Complex)
  rw [rational_second_correction, Rat.cast_mul]
  ring

theorem every_supported_coherent_noise_is_recovered
    {Environment : Type*} [NormedAddCommGroup Environment] [InnerProductSpace Complex Environment]
    (environment : Bit -> Bit -> Environment)
    (noiseIsometric : Model.NoisePreservesNormAt (coordinates.coupling environment))
    (amplitude : Bit -> Complex) (normalized : squaredNorm amplitude = 1) :
    model.NonvacuousCoherentRecoveryAt (coordinates.coupling environment) environment amplitude :=
  model.supported_binary_calculations_give_coherent_recovery coordinates binary_components
    physical_operations environment noiseIsometric first_basis_correction
    complementary_basis_expansion second_basis_correction amplitude normalized

abbrev Environment := EuclideanSpace Complex Bit

def environmentBasis (bit : Bit) : Environment := EuclideanSpace.basisFun Bit Complex bit

theorem environment_basis_norm (bit : Bit) : ‖environmentBasis bit‖ = 1 :=
  (EuclideanSpace.basisFun Bit Complex).orthonormal.norm_eq_one bit

theorem environment_basis_inner (first second : Bit) :
    inner Complex (environmentBasis first) (environmentBasis second) =
      if first = second then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun Bit Complex).orthonormal first second

/-- A local environment records the first qubit without flipping it. -/
def dephasingEnvironment (word error : Bit) : Environment :=
  if error = 0 then environmentBasis word else 0

theorem bit_component_formula (word error : Bit) (state : Physical -> Complex)
    (physical : Physical) :
    coordinates.bitComponent word error state physical =
      if physical.1 + error = word then
        state (physical.1 + error, physical.2.1, physical.2.2) else 0 := by
  change coordinates.projectWord word state (coordinates.flipPhysical error physical) = _
  rw [flip_physical_formula, project_word_formula]

theorem dephasing_coupling_formula (state : Physical -> Complex) (physical : Physical) :
    coordinates.coupling dephasingEnvironment state physical =
      state physical • environmentBasis physical.1 := by
  change (∑ word : Bit, ∑ error : Bit,
    coordinates.bitComponent word error state physical • dephasingEnvironment word error) = _
  rcases physical with ⟨first, second, third⟩
  fin_cases first <;>
    simp [bit_component_formula, dephasingEnvironment]

theorem dephasing_noise_preserves_norm :
    Model.NoisePreservesNormAt (coordinates.coupling dephasingEnvironment) := by
  intro state
  simp [squaredNorm, dephasing_coupling_formula, norm_smul, environment_basis_norm]

def testAmplitude (logical : Bit) : Complex :=
  if logical = 0 then 3 / 5 else (4 / 5) * Complex.I

theorem test_amplitude_normalized : squaredNorm testAmplitude = 1 := by
  norm_num [squaredNorm, sum_bit, testAmplitude, Complex.sq_norm, Complex.normSq_apply]

def dephasingExperiment : Experiment indices Environment where
  model := model
  coordinates := coordinates
  logicalQubits := 1
  logicalWords := oneBitWord
  environment := dephasingEnvironment
  amplitude := testAmplitude

theorem dephasing_recovery_is_nonvacuous :
    dephasingExperiment.EstablishedCoherentRecoveryAt :=
  ⟨binary_components, every_supported_coherent_noise_is_recovered
    dephasingEnvironment dephasing_noise_preserves_norm testAmplitude test_amplitude_normalized⟩

theorem dephasing_recovery_restores_density :
    reducedDensity (model.recovered (coordinates.coupling dephasingEnvironment) testAmplitude) =
      pureDensity (model.encode testAmplitude) :=
  dephasingExperiment.coherent_recovery_restores_density dephasing_recovery_is_nonvacuous

theorem dephasing_recovery_has_common_normalized_environment :
    squaredNorm (model.residualEnvironment dephasingEnvironment) = 1 ∧
      model.FactorizedRecoveryAt (coordinates.coupling dephasingEnvironment) dephasingEnvironment :=
  dephasingExperiment.coherent_recovery_has_normalized_state_independent_environment
    dephasing_recovery_is_nonvacuous

theorem dephasing_recovery_preserves_reference_coherences {Reference : Type*}
    (amplitude : Reference -> Bit -> Complex) :
    ∀ reference output,
      model.recovered (coordinates.coupling dephasingEnvironment) (amplitude reference) output =
        model.encode (amplitude reference) output.1 •
          model.residualEnvironment dephasingEnvironment output.2 :=
  model.factorized_recovery_preserves_reference_coherences _ _
    dephasing_recovery_has_common_normalized_environment.2 amplitude

def logicalZero (logical : Bit) : Complex := if logical = 0 then 1 else 0

theorem logical_zero_normalized : squaredNorm logicalZero = 1 := by
  simp [squaredNorm, sum_bit, logicalZero]

theorem encode_logical_zero : model.encode logicalZero = codeword 0 := by
  change (∑ logical : Bit, logicalZero logical • codeword logical) = codeword 0
  simp [logicalZero]

theorem codeword_zero_normalized : squaredNorm (codeword 0) = 1 := by
  rw [← encode_logical_zero, model.encoding_preserves_norm physical_operations,
    logical_zero_normalized]

theorem two_stage_recovers_codeword_zero :
    reducedDensity (model.recovered (coordinates.coupling dephasingEnvironment) logicalZero) =
      pureDensity (codeword 0) := by
  have recovered := every_supported_coherent_noise_is_recovered dephasingEnvironment
    dephasing_noise_preserves_norm logicalZero logical_zero_normalized
  rw [← encode_logical_zero]
  exact recovered.2.2.2.2.2.2.2

theorem first_output_injective : Function.Injective firstOutput := by
  decide +kernel

theorem first_stage_at_input (state : Physical -> Environment) (input : Physical) :
    model.firstStage state (firstOutput input) = state input := by
  change (∑ other : Physical, (firstRecoveryRat (firstOutput input) other : Complex) • state other) = _
  have coefficient (other : Physical) :
      (firstRecoveryRat (firstOutput input) other : Complex) = if other = input then 1 else 0 := by
    by_cases equal : other = input
    · subst other
      simp [firstRecoveryRat]
    · simp [firstRecoveryRat, first_output_injective.eq_iff, equal, Ne.symm equal]
  simp_rw [coefficient]
  simp

theorem first_dephasing_at_input (state : Physical -> Complex) (input : Physical) :
    model.firstStage (coordinates.coupling dephasingEnvironment state) (firstOutput input) =
      state input • environmentBasis input.1 := by
  rw [first_stage_at_input, dephasing_coupling_formula]

def firstRecoveredZero : (Physical × Bit) -> Environment :=
  model.firstStage (coordinates.coupling dephasingEnvironment (codeword 0))

theorem bit_one_add_one : (1 : Bit) + 1 = 0 := by decide

theorem first_zero_left (record : Bit) :
    firstRecoveredZero ((0, 0, 0), record) =
      if record = 0 then rootHalf • environmentBasis 0 else 0 := by
  fin_cases record
  · simpa [firstRecoveredZero, firstOutput, repairedWord, parity,
      codeword, normalizedVector, supportWord] using
      first_dephasing_at_input (codeword 0) (0, 0, 0)
  · simpa [firstRecoveredZero, firstOutput, repairedWord, parity,
      codeword, normalizedVector, supportWord] using
      first_dephasing_at_input (codeword 0) (1, 0, 0)

theorem first_zero_right (record : Bit) :
    firstRecoveredZero ((1, 1, 0), record) =
      if record = 0 then rootHalf • environmentBasis 1 else 0 := by
  fin_cases record
  · simpa [firstRecoveredZero, firstOutput, repairedWord, parity,
      codeword, normalizedVector, supportWord, bit_one_add_one] using
      first_dephasing_at_input (codeword 0) (1, 1, 0)
  · simpa [firstRecoveredZero, firstOutput, repairedWord, parity,
      codeword, normalizedVector, supportWord] using
      first_dephasing_at_input (codeword 0) (0, 1, 0)

theorem first_stage_loses_codeword_coherence :
    reducedDensity firstRecoveredZero (0, 0, 0) (1, 1, 0) = 0 := by
  norm_num [reducedDensity, sum_bit, first_zero_left, first_zero_right,
    inner_smul_left, inner_smul_right, environment_basis_inner]

theorem original_codeword_has_coherence :
    pureDensity (codeword 0) (0, 0, 0) (1, 1, 0) = 1 / 2 := by
  change codeword 0 (0, 0, 0) * star (codeword 0 (1, 1, 0)) = _
  have left : codeword 0 (0, 0, 0) = rootHalf := by
    simp [codeword, normalizedVector, supportWord, parity]
  have right : codeword 0 (1, 1, 0) = rootHalf := by
    simp [codeword, normalizedVector, supportWord, parity, bit_one_add_one]
  rw [left, right]
  simpa [pow_two, root_half_real] using root_half_square

theorem first_correction_does_not_restore_quantum_state :
    model.FirstBasisCorrectionAt ∧
      reducedDensity firstRecoveredZero ≠ pureDensity (codeword 0) := by
  refine ⟨first_basis_correction, ?_⟩
  intro equal
  have entry := congrArg (fun density => density (0, 0, 0) (1, 1, 0)) equal
  change reducedDensity firstRecoveredZero (0, 0, 0) (1, 1, 0) =
    pureDensity (codeword 0) (0, 0, 0) (1, 1, 0) at entry
  rw [first_stage_loses_codeword_coherence, original_codeword_has_coherence] at entry
  norm_num at entry

theorem first_recovered_zero_normalized : squaredNorm firstRecoveredZero = 1 := by
  change squaredNorm (liftMatrix firstRecovery
    (coordinates.coupling dephasingEnvironment (codeword 0))) = 1
  rw [isometric_matrix_preserves_joint_norm _ first_recovery_isometric,
    dephasing_noise_preserves_norm, codeword_zero_normalized]

theorem first_basis_repair_needs_the_complementary_stage :
    model.PhysicalOperationsAt ∧ squaredNorm (codeword 0) = 1 ∧
      squaredNorm firstRecoveredZero = 1 ∧ model.FirstBasisCorrectionAt ∧
      reducedDensity firstRecoveredZero ≠ pureDensity (codeword 0) ∧
      reducedDensity (model.recovered (coordinates.coupling dephasingEnvironment) logicalZero) =
        pureDensity (codeword 0) :=
  ⟨physical_operations, codeword_zero_normalized, first_recovered_zero_normalized,
    first_correction_does_not_restore_quantum_state.1,
    first_correction_does_not_restore_quantum_state.2, two_stage_recovers_codeword_zero⟩

namespace ReferenceReuse

open PhysicsLogic.Framework

def bellInput (index : Bit × Bit) : Complex :=
  if index.1 = index.2 then rootHalf else 0

theorem root_half_norm_square : ‖rootHalf‖ ^ 2 = (1 / 2 : Real) := by
  norm_num [rootHalf, Complex.sq_norm, Complex.normSq_apply, div_pow, Real.sq_sqrt]

theorem bell_reference_input_normalized : squaredNorm bellInput = 1 := by
  norm_num [squaredNorm, Fintype.sum_prod_type, sum_bit, bellInput, root_half_norm_square]

def encodedBellRat (index : Bit × Physical) : Rat :=
  (1 / 2) * supportWord index.1 index.2

theorem root_scaled_codeword_is_rational (logical : Bit) (physical : Physical) :
    rootHalf * codeword logical physical = (encodedBellRat (logical, physical) : Complex) := by
  simp only [codeword, normalizedVector]
  rw [← mul_assoc, ← pow_two, root_half_square]
  norm_num [encodedBellRat]

theorem encoded_bell_is_actual_encoded_input :
    model.encodeWithReference bellInput = fun index => (encodedBellRat index : Complex) := by
  ext index
  change (∑ logical : Bit, bellInput (index.1, logical) • codeword logical) index.2 = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = rootHalf * codeword index.1 index.2 := by simp [bellInput, ite_mul]
    _ = _ := root_scaled_codeword_is_rational _ _

def referenceWitnessRat (index : Bit × Physical) : Rat :=
  (1 / 2) * if index.1 = 0 then supportWord 1 index.2 else -supportWord 0 index.2

def referenceWitness (index : Bit × Physical) : Complex :=
  (referenceWitnessRat index : Complex)

theorem rational_reference_witness_evaluation :
    -(∑ row : Bit × Physical, referenceWitnessRat row *
      (∑ column : Bit × Physical,
        encodedBellRat (row.1, column.2) * encodedBellRat (column.1, row.2) *
          referenceWitnessRat column)) = (1 / 2 : Rat) := by
  decide +kernel

theorem encoded_reference_state_has_positive_witness :
    FiniteQuantumState.pptWitness referenceWitness
      (pureDensity (model.encodeWithReference bellInput)) = 1 / 2 := by
  have complexCalculation := congrArg (fun value : Rat => (value : Complex))
    rational_reference_witness_evaluation
  push_cast at complexCalculation
  have realCalculation := congrArg Complex.re complexCalculation
  simpa [FiniteQuantumState.pptWitness, FiniteQuantumState.partialTransposeRight,
    Matrix.mulVec, dotProduct, pureDensity, encoded_bell_is_actual_encoded_input,
    referenceWitness, star_ratCast] using realCalculation

theorem library_recovers_the_normalized_reference_input :
    model.NonvacuousReferenceRecoveryAt
      (coordinates.coupling dephasingEnvironment) dephasingEnvironment bellInput :=
  dephasingExperiment.coherent_recovery_restores_every_reference_input
    dephasing_recovery_is_nonvacuous bellInput bell_reference_input_normalized

theorem library_restores_the_whole_reference_density :
    reducedDensity (model.recoverWithReference (coordinates.coupling dephasingEnvironment) bellInput) =
      pureDensity (model.encodeWithReference bellInput) :=
  model.recovery_with_reference_restores_joint_density _ _
    dephasing_recovery_has_common_normalized_environment.2
    dephasing_recovery_has_common_normalized_environment.1 bellInput

theorem library_composes_recovery_with_reference_entanglement :
    model.NonvacuousEntanglementPreservingRecoveryAt
      (coordinates.coupling dephasingEnvironment) dephasingEnvironment bellInput referenceWitness := by
  apply dephasingExperiment.coherent_recovery_preserves_calibrated_reference_entanglement
    dephasing_recovery_is_nonvacuous bellInput bell_reference_input_normalized referenceWitness
  change 0 < FiniteQuantumState.pptWitness referenceWitness
    (pureDensity (model.encodeWithReference bellInput))
  rw [encoded_reference_state_has_positive_witness]
  norm_num

theorem recovered_reference_and_code_are_not_separable :
    ¬FiniteQuantumState.Separable
      (reducedDensity (model.recoverWithReference (coordinates.coupling dephasingEnvironment) bellInput)) :=
  model.entanglement_preserving_recovery_retains_nonseparable_joint_density _ _ _ _
    library_composes_recovery_with_reference_entanglement

theorem library_preserves_every_joint_observable
    (observable : FiniteQuantumState.Operator (Bit × Physical)) :
    FiniteQuantumState.expectation
        (reducedDensity (model.recoverWithReference (coordinates.coupling dephasingEnvironment) bellInput))
        observable =
      FiniteQuantumState.expectation (pureDensity (model.encodeWithReference bellInput)) observable :=
  model.reference_recovery_preserves_all_joint_expectations _ _ _
    library_recovers_the_normalized_reference_input observable

/-- A physical isometry that records the logical basis. It is not the
two-stage corrector and is not restricted to the correctable physical support. -/
def logicalBasisRecording : Matrix (Physical × Bit) Bit Complex :=
  fun output logical => if output.2 = logical then codeword logical output.1 else 0

def basisAmplitude (logical index : Bit) : Complex := if index = logical then 1 else 0

theorem logical_basis_recording_is_isometric : IsometricMatrixAt logicalBasisRecording := by
  have gram (logical : Bit) :
      (∑ physical : Physical, star (codeword logical physical) * codeword logical physical) = 1 := by
    have entry := congrArg (fun operator => operator logical logical) encoding_isometric
    simpa [Model.encodingMatrix, model, Matrix.mul_apply, Matrix.conjTranspose_apply] using entry
  unfold IsometricMatrixAt
  ext first second
  change (∑ output : Physical × Bit,
    star (logicalBasisRecording output first) * logicalBasisRecording output second) = _
  rw [Fintype.sum_prod_type]
  fin_cases first <;> fin_cases second <;>
    simp [logicalBasisRecording]
  · exact gram 0
  · exact gram 1

theorem logical_basis_recording_output (amplitude : Bit -> Complex) (output : Physical × Bit) :
    liftMatrix logicalBasisRecording amplitude output =
      amplitude output.2 * codeword output.2 output.1 := by
  simp [liftMatrix, logicalBasisRecording, smul_eq_mul, mul_comm]

theorem logical_basis_recording_restores_every_basis_density (logical : Bit) :
    reducedDensity (liftMatrix logicalBasisRecording (basisAmplitude logical)) =
      pureDensity (codeword logical) := by
  ext row column
  fin_cases logical <;>
    simp [reducedDensity, logical_basis_recording_output, basisAmplitude,
      pureDensity, RCLike.inner_apply]

def logicalRecordedReference : ((Bit × Physical) × Bit) -> Complex :=
  fun output => liftMatrix logicalBasisRecording
    (fun logical => bellInput (output.1.1, logical)) (output.1.2, output.2)

def logicalRecordedDensity := reducedDensity logicalRecordedReference

theorem logical_recorded_reference_output (output : (Bit × Physical) × Bit) :
    logicalRecordedReference output =
      if output.1.1 = output.2 then (encodedBellRat output.1 : Complex) else 0 := by
  rw [logicalRecordedReference, logical_basis_recording_output]
  by_cases same : output.1.1 = output.2
  · simp only [bellInput, same, if_true]
    rw [← same]
    exact root_scaled_codeword_is_rational _ _
  · simp [bellInput, same]

theorem logical_recorded_density_entry (row column : Bit × Physical) :
    logicalRecordedDensity row column =
      if row.1 = column.1 then (encodedBellRat row : Complex) * (encodedBellRat column : Complex)
      else 0 := by
  rcases row with ⟨first, physical⟩
  rcases column with ⟨second, other⟩
  fin_cases first <;> fin_cases second <;>
    simp [logicalRecordedDensity, reducedDensity, logical_recorded_reference_output,
      RCLike.inner_apply]

def separableRecordedMixture : FiniteQuantumState.ProductMixture Bit Physical 2 where
  weight := fun _ => 1 / 2
  leftState := ![pureDensity (basisAmplitude 0), pureDensity (basisAmplitude 1)]
  rightState := ![pureDensity (codeword 0), pureDensity (codeword 1)]

theorem basis_amplitude_normalized (logical : Bit) : squaredNorm (basisAmplitude logical) = 1 := by
  fin_cases logical <;> norm_num [squaredNorm, sum_bit, basisAmplitude]

theorem encoded_basis_amplitude (logical : Bit) : model.encode (basisAmplitude logical) = codeword logical := by
  simp [Model.encode, model, basisAmplitude, ite_smul]

theorem codeword_normalized (logical : Bit) : squaredNorm (codeword logical) = 1 := by
  rw [← encoded_basis_amplitude]
  exact (model.encoding_preserves_norm physical_operations _).trans (basis_amplitude_normalized logical)

theorem recorded_mixture_is_admissible : separableRecordedMixture.Admissible := by
  refine ⟨by intro index; norm_num [separableRecordedMixture],
    by norm_num [separableRecordedMixture, Fin.sum_univ_two], ?_⟩
  intro index
  fin_cases index
  · exact ⟨pure_density_is_density _ (basis_amplitude_normalized 0),
      pure_density_is_density _ (codeword_normalized 0)⟩
  · exact ⟨pure_density_is_density _ (basis_amplitude_normalized 1),
      pure_density_is_density _ (codeword_normalized 1)⟩

theorem logical_recorded_density_is_the_separable_mixture :
    logicalRecordedDensity = separableRecordedMixture.matrix := by
  ext row column
  rw [logical_recorded_density_entry]
  rcases row with ⟨first, physical⟩
  rcases column with ⟨second, other⟩
  fin_cases first <;> fin_cases second <;>
    simp [FiniteQuantumState.ProductMixture.matrix, separableRecordedMixture,
      Fin.sum_univ_two, pureDensity, basisAmplitude, codeword, normalizedVector,
      encodedBellRat, root_half_real, Complex.real_smul]
    <;> ring_nf <;> simp [root_half_square] <;> ring

theorem logical_recorded_density_is_separable : FiniteQuantumState.Separable logicalRecordedDensity :=
  ⟨2, separableRecordedMixture, recorded_mixture_is_admissible,
    logical_recorded_density_is_the_separable_mixture⟩

theorem logical_recorded_density_is_normalized : FiniteQuantumState.IsDensity logicalRecordedDensity := by
  rw [logical_recorded_density_is_the_separable_mixture]
  exact separableRecordedMixture.isDensity recorded_mixture_is_admissible

theorem rational_reference_gram : ∀ first second : Bit,
    (∑ physical : Physical, encodedBellRat (first, physical) * encodedBellRat (second, physical)) =
      if first = second then (1 / 2 : Rat) else 0 := by
  decide +kernel

theorem logical_recording_preserves_reference_marginal :
    FiniteQuantumState.partialTraceRight logicalRecordedDensity =
      FiniteQuantumState.partialTraceRight (pureDensity (model.encodeWithReference bellInput)) := by
  ext first second
  simp only [FiniteQuantumState.partialTraceRight, logical_recorded_density_entry,
    pureDensity, encoded_bell_is_actual_encoded_input, star_ratCast]
  by_cases same : first = second
  · simp [same]
    rfl
  · simp [same, ← Rat.cast_mul, ← Rat.cast_sum]
    change (0 : Complex) = ((∑ physical : Physical,
      encodedBellRat (first, physical) * encodedBellRat (second, physical) : Rat) : Complex)
    rw [rational_reference_gram, if_neg same]
    norm_num

theorem logical_recording_preserves_code_marginal :
    FiniteQuantumState.partialTraceLeft logicalRecordedDensity =
      FiniteQuantumState.partialTraceLeft (pureDensity (model.encodeWithReference bellInput)) := by
  ext first second
  simp [FiniteQuantumState.partialTraceLeft, logical_recorded_density_entry,
    pureDensity, encoded_bell_is_actual_encoded_input, star_ratCast]

theorem initial_reference_state_is_not_separable :
    ¬FiniteQuantumState.Separable (pureDensity (model.encodeWithReference bellInput)) := by
  apply FiniteQuantumState.positive_pptWitness_not_separable referenceWitness
  rw [encoded_reference_state_has_positive_witness]
  norm_num

theorem logical_recording_does_not_restore_joint_density :
    logicalRecordedDensity ≠ pureDensity (model.encodeWithReference bellInput) := by
  intro equal
  exact initial_reference_state_is_not_separable
    (equal ▸ logical_recorded_density_is_separable)

theorem normalized_local_checks_do_not_certify_reference_recovery :
    IsometricMatrixAt logicalBasisRecording ∧
      (∀ logical : Bit, reducedDensity (liftMatrix logicalBasisRecording (basisAmplitude logical)) =
        pureDensity (codeword logical)) ∧
      FiniteQuantumState.IsDensity logicalRecordedDensity ∧
      FiniteQuantumState.partialTraceRight logicalRecordedDensity =
        FiniteQuantumState.partialTraceRight (pureDensity (model.encodeWithReference bellInput)) ∧
      FiniteQuantumState.partialTraceLeft logicalRecordedDensity =
        FiniteQuantumState.partialTraceLeft (pureDensity (model.encodeWithReference bellInput)) ∧
      FiniteQuantumState.Separable logicalRecordedDensity ∧
      logicalRecordedDensity ≠ pureDensity (model.encodeWithReference bellInput) :=
  ⟨logical_basis_recording_is_isometric, logical_basis_recording_restores_every_basis_density,
    logical_recorded_density_is_normalized, logical_recording_preserves_reference_marginal,
    logical_recording_preserves_code_marginal, logical_recorded_density_is_separable,
    logical_recording_does_not_restore_joint_density⟩

end ReferenceReuse

namespace UnclassifiedOrbitReuse

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.Symmetry

/-! Independent interpretations of four representative labels in
a three-level Hilbert space. Global phase changes preserve every pure-state
density matrix; an exchange of two orthogonal ground states does not.
The labels do not enumerate the full quantum ground-state manifold, and
this diagnostic makes no claim about a thermodynamic symmetry-breaking
transition or a universal criterion based on incomplete observables. -/

abbrev Label := Fin 4
abbrev Amplitude := Fin 3 -> Complex

def flip : Label -> Label := ![1, 0, 3, 2]
def levelEnergy : Label -> Real := ![0, 0, 5, 5]
def phaseKet : Label -> Amplitude := ![![1, 0, 0], ![-1, 0, 0], ![0, 0, 1], ![0, 0, -1]]
def exchangeKet : Label -> Amplitude := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, -1]]

def hamiltonian : Matrix (Fin 3) (Fin 3) Complex := !![0, 0, 0; 0, 0, 0; 0, 0, 5]
def phaseOperator : Matrix (Fin 3) (Fin 3) Complex := !![-1, 0, 0; 0, -1, 0; 0, 0, -1]
def exchangeOperator : Matrix (Fin 3) (Fin 3) Complex := !![0, 1, 0; 1, 0, 0; 0, 0, -1]

theorem the_represented_states_are_normalized (label : Label) :
    squaredNorm (phaseKet label) = 1 ∧ squaredNorm (exchangeKet label) = 1 := by
  fin_cases label <;> norm_num [squaredNorm, phaseKet, exchangeKet, Fin.sum_univ_succ]

theorem both_operators_have_the_same_actual_label_action (label : Label) :
    phaseOperator.mulVec (phaseKet label) = phaseKet (flip label) ∧
      exchangeOperator.mulVec (exchangeKet label) = exchangeKet (flip label) := by
  constructor <;> ext index <;> fin_cases label <;> fin_cases index <;>
    norm_num [phaseOperator, exchangeOperator, phaseKet, exchangeKet, flip,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  all_goals rfl

theorem the_energy_labels_are_actual_eigenvalues (label : Label) :
    hamiltonian.mulVec (phaseKet label) = (levelEnergy label : Complex) • phaseKet label ∧
      hamiltonian.mulVec (exchangeKet label) = (levelEnergy label : Complex) • exchangeKet label := by
  constructor <;> ext index <;> fin_cases label <;> fin_cases index <;>
    norm_num [hamiltonian, phaseKet, exchangeKet, levelEnergy,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.smul_apply]

theorem both_actions_are_unitary_and_preserve_the_hamiltonian :
    phaseOperator.conjTranspose * phaseOperator = 1 ∧
      exchangeOperator.conjTranspose * exchangeOperator = 1 ∧
      phaseOperator * hamiltonian = hamiltonian * phaseOperator ∧
      exchangeOperator * hamiltonian = hamiltonian * exchangeOperator := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext first second <;> fin_cases first <;> fin_cases second <;>
    norm_num [phaseOperator, exchangeOperator, hamiltonian, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]

theorem the_phase_operator_is_global_negation (wave : Amplitude) :
    phaseOperator.mulVec wave = -wave := by
  ext index
  fin_cases index <;> simp [phaseOperator, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem global_phase_preserves_every_pure_density (wave : Amplitude) :
    pureDensity (phaseOperator.mulVec wave) = pureDensity wave := by
  rw [the_phase_operator_is_global_negation]
  ext first second
  simp [pureDensity]

theorem exchanging_orthogonal_ground_states_changes_the_density :
    pureDensity (exchangeOperator.mulVec (exchangeKet 0)) ≠ pureDensity (exchangeKet 0) := by
  rw [(both_operators_have_the_same_actual_label_action 0).2]
  intro equal
  have entry := congrArg (fun density => density 0 0) equal
  norm_num [pureDensity, exchangeKet, flip] at entry

def neutral : UnclassifiedSymmetryContext Unit Unit Label Unit where
  lawInvariantUnder := fun _ _ => ∀ label, levelEnergy (flip label) = levelEnergy label
  stateTransformsTo := fun _ initial final => final = flip initial
  physicallyAdmissible := fun label _ =>
    squaredNorm (phaseKet label) = 1 ∧ squaredNorm (exchangeKet label) = 1
  selectedStateForLaw := fun _ label _ => ∀ other, levelEnergy label ≤ levelEnergy other

/-- These completions explicitly classify the single representative flip by
its action on the chosen complete pure-state density images. -/
def interpreted (wave : Label -> Amplitude) :
    SelectedPhysicalSymmetryContext Unit Unit Label Unit (Matrix (Fin 3) (Fin 3) Complex) Unit where
  toUnclassifiedSymmetryContext := neutral
  observableValue := fun _ label => pureDensity (wave label)
  physicalTransformation := fun _ => ∃ label, pureDensity (wave (flip label)) ≠ pureDensity (wave label)

theorem both_interpretations_project_to_the_same_neutral_data :
    (interpreted phaseKet).toUnclassifiedSymmetryContext = neutral ∧
      (interpreted exchangeKet).toUnclassifiedSymmetryContext = neutral := ⟨rfl, rfl⟩

theorem the_neutral_orbit_retains_selected_ground_states :
    neutral.LawSymmetricSelectedMovedStateAt () () 0 () := by
  refine ⟨?_, ⟨the_represented_states_are_normalized 0, ?_⟩,
    1, ⟨the_represented_states_are_normalized 1, ?_⟩, rfl, by decide⟩
  · intro label
    fin_cases label <;> norm_num [levelEnergy, flip]
    all_goals rfl
  all_goals intro other; fin_cases other <;> norm_num [levelEnergy]

theorem the_library_retains_neutral_movement_without_classifying_it :
    neutral.LawSymmetricMovedStateAt () () 0 () :=
  selected_law_movement_retains_unclassified_admissible_movement
    neutral () () 0 () the_neutral_orbit_retains_selected_ground_states

theorem the_library_confirms_both_density_interpretations (label : Label) :
    FiniteQuantumState.IsDensity (pureDensity (phaseKet label)) ∧
      FiniteQuantumState.IsDensity (pureDensity (exchangeKet label)) :=
  ⟨pure_density_is_density _ (the_represented_states_are_normalized label).1,
    pure_density_is_density _ (the_represented_states_are_normalized label).2⟩

theorem the_phase_interpretation_is_redundant :
    (∀ label, pureDensity (phaseKet (flip label)) = pureDensity (phaseKet label)) ∧
      ¬(interpreted phaseKet).physicalTransformation () := by
  have invariant (label : Label) : pureDensity (phaseKet (flip label)) = pureDensity (phaseKet label) := by
    rw [← (both_operators_have_the_same_actual_label_action label).1]
    exact global_phase_preserves_every_pure_density _
  refine ⟨invariant, ?_⟩
  rintro ⟨label, changed⟩
  exact changed (invariant label)

theorem the_exchange_interpretation_has_physical_change :
    (interpreted exchangeKet).physicalTransformation () := by
  refine ⟨0, ?_⟩
  rw [← (both_operators_have_the_same_actual_label_action 0).2]
  exact exchanging_orthogonal_ground_states_changes_the_density

theorem identical_neutral_inputs_do_not_determine_physical_interpretation :
    (interpreted phaseKet).toUnclassifiedSymmetryContext =
        (interpreted exchangeKet).toUnclassifiedSymmetryContext ∧
      neutral.LawSymmetricMovedStateAt () () 0 () ∧
      FiniteQuantumState.IsDensity (pureDensity (phaseKet 0)) ∧
      FiniteQuantumState.IsDensity (pureDensity (exchangeKet 0)) ∧
      ¬(interpreted phaseKet).physicalTransformation () ∧
      (interpreted exchangeKet).physicalTransformation () :=
  ⟨rfl, the_library_retains_neutral_movement_without_classifying_it,
    (the_library_confirms_both_density_interpretations 0).1,
    (the_library_confirms_both_density_interpretations 0).2,
    the_phase_interpretation_is_redundant.2,
    the_exchange_interpretation_has_physical_change⟩

-- Interface regression only: neutral data cannot express either classification.
example (_context : UnclassifiedSymmetryContext Unit Unit Label Unit) : True := by
  fail_if_success have _ := _context.physicalTransformation ()
  fail_if_success have _ := _context.descriptiveReexpression ()
  fail_if_success have _ := _context.variationalSymmetry () ()
  fail_if_success have _ := _context.conservationLaw () ()
  trivial

end UnclassifiedOrbitReuse

end PhysicsLogicConsumer.QuantumInformation
