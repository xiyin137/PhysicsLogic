import PhysicsLogic.Paradigm.CoherenceAndDecoherence
import PhysicsLogic.Paradigm.QuantumInterpretiveCommitments
import PhysicsLogic.Framework.MacroscopicCoherenceSuppression
import PhysicsLogic.Framework.LinearRelativeStateMeasurement
import PhysicsLogic.Framework.Entanglement
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Zeh 1970

This module parses H. D. Zeh, *On the Interpretation of Measurement in
Quantum Theory*. The paper distinguishes four claims that are often run
together:

* linear measurement dynamics correlates a measured system with distinct
  pointer branches;
* phase averaging can produce a diagonal density matrix without selecting a
  preparation ensemble or a single outcome;
* unavoidable environmental interaction correlates macroscopic alternatives
  with different states of the rest of the universe;
* negligible interbranch coupling makes those components dynamically
  autonomous without deleting any component of the universal state.

Operator expansions, phase averaging, level-spacing estimates, environmental
correlation calculations, and branch-coupling estimates remain explicit
theorem hypotheses. The formalization does not identify reduced-state
diagonality with literal collapse.

The source-sensitive shared suppression adapter retains the preceding
dense-spectrum environmental-correlation argument together with equation
(9), matrix-element decay, dynamical branch autonomy, and noncommunication.
It does not replace those retained branches by a mixture or selected outcome.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zeh1970

open PhysicsLogic.Philosophy
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Paradigm.CoherenceAndDecoherence
open PhysicsLogic.Paradigm.QuantumInterpretiveCommitments

universe u

structure ZehTypes where
  Description : Type u
  State : Type u
  System : Type u
  Environment : Type u
  Interaction : Type u
  Dynamics : Type u
  Branch : Type u
  PointerPosition : Type u
  DensityMatrix : Type u
  Ensemble : Type u
  Record : Type u
  Observable : Type u
  Regime : Type u
  Symmetry : Type u
  ChargeSector : Type u

/--
Paper-local coefficient readout for Zeh's journal p. 70 equations (2)-(3).
The readout does not prove Hilbert-space evolution or reconstruct the summed
state vector. It retains the source's von Neumann block condition and the
coefficient relation for the correlated pointer superposition.
-/
structure LinearMeasurementFormulaReadout
    (State Interaction Branch : Type u) where
  interaction : Interaction
  initialSystemState : State
  correlatedMeasurementState : State
  firstPointerBranch : Branch
  secondPointerBranch : Branch
  initialApparatusIndex : Nat
  firstMeasuredIndex : Nat
  secondMeasuredIndex : Nat
  measurementCoefficientValueAt : Nat → Nat → Nat → Nat → Complex
  conditionalApparatusCoefficientValueAt : Nat → Nat → Nat → Complex
  kroneckerDeltaValueAt : Nat → Nat → Complex
  initialSystemAmplitudeValueAt : Nat → Complex
  correlatedBranchCoefficientValueAt : Nat → Nat → Complex

namespace LinearMeasurementFormulaReadout

variable {State Interaction Branch : Type u}

/-- The selected source formula is genuinely two-branch: both measured
indices and pointer branches are distinct, and both input amplitudes occur. -/
def FormulaDomainAt
    (readout :
      LinearMeasurementFormulaReadout State Interaction Branch) : Prop :=
  readout.firstPointerBranch ≠ readout.secondPointerBranch ∧
    readout.firstMeasuredIndex ≠ readout.secondMeasuredIndex ∧
      readout.initialSystemAmplitudeValueAt readout.firstMeasuredIndex ≠ 0 ∧
        readout.initialSystemAmplitudeValueAt readout.secondMeasuredIndex ≠ 0

/--
Journal p. 70, equation (2):

`U_(alpha n)^(beta m)(t) = delta_(n m) u_(alpha beta)^n(t)`.

The four natural-number arguments are the apparatus input, measured-system
input, apparatus output, and measured-system output indices respectively.
-/
def EquationTwoVonNeumannBlockAt
    (readout :
      LinearMeasurementFormulaReadout State Interaction Branch) : Prop :=
  ∀ apparatusInput systemInput apparatusOutput systemOutput,
    readout.measurementCoefficientValueAt
        apparatusInput systemInput apparatusOutput systemOutput =
      readout.kroneckerDeltaValueAt systemInput systemOutput *
        readout.conditionalApparatusCoefficientValueAt
          systemInput apparatusInput apparatusOutput

/--
Journal p. 70, equation (3), coefficientwise:

`psi(t) = sum_(n,beta) c_n u_(alpha beta)^n(t) phi_beta psi_n`.

The source's state sum remains imported mathematics; the retained equality
states how each selected branch coefficient is assembled.
-/
def EquationThreeCorrelatedSuperpositionAt
    (readout :
      LinearMeasurementFormulaReadout State Interaction Branch) : Prop :=
  ∀ systemIndex apparatusOutput,
    readout.correlatedBranchCoefficientValueAt
        systemIndex apparatusOutput =
      readout.initialSystemAmplitudeValueAt systemIndex *
        readout.conditionalApparatusCoefficientValueAt
          systemIndex readout.initialApparatusIndex apparatusOutput

/-- The complete selected equations-(2)-(3) formula package. -/
def SourceFormulaAt
    (readout :
      LinearMeasurementFormulaReadout State Interaction Branch) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationTwoVonNeumannBlockAt ∧
      readout.EquationThreeCorrelatedSuperpositionAt

end LinearMeasurementFormulaReadout

/-- Four explicit complex entries of a spin-one-half density matrix. -/
structure SpinDensityMatrixReadout where
  upperLeftValue : Complex
  upperRightValue : Complex
  lowerLeftValue : Complex
  lowerRightValue : Complex

namespace SpinDensityMatrixReadout

noncomputable def equallyWeightedAverage
    (first second : SpinDensityMatrixReadout) : SpinDensityMatrixReadout where
  upperLeftValue := (first.upperLeftValue + second.upperLeftValue) / 2
  upperRightValue := (first.upperRightValue + second.upperRightValue) / 2
  lowerLeftValue := (first.lowerLeftValue + second.lowerLeftValue) / 2
  lowerRightValue := (first.lowerRightValue + second.lowerRightValue) / 2

def projectedTrace
    (projector density : SpinDensityMatrixReadout) : Complex :=
  projector.upperLeftValue * density.upperLeftValue +
    projector.upperRightValue * density.lowerLeftValue +
      projector.lowerLeftValue * density.upperRightValue +
        projector.lowerRightValue * density.lowerRightValue

noncomputable def maximallyMixedSpinDensity : SpinDensityMatrixReadout where
  upperLeftValue := 1 / 2
  upperRightValue := 0
  lowerLeftValue := 0
  lowerRightValue := 1 / 2

noncomputable def positiveXSpinProjector : SpinDensityMatrixReadout where
  upperLeftValue := 1 / 2
  upperRightValue := 1 / 2
  lowerLeftValue := 1 / 2
  lowerRightValue := 1 / 2

noncomputable def negativeXSpinProjector : SpinDensityMatrixReadout where
  upperLeftValue := 1 / 2
  upperRightValue := -(1 / 2)
  lowerLeftValue := -(1 / 2)
  lowerRightValue := 1 / 2

noncomputable def positiveYSpinProjector : SpinDensityMatrixReadout where
  upperLeftValue := 1 / 2
  upperRightValue := -Complex.I / 2
  lowerLeftValue := Complex.I / 2
  lowerRightValue := 1 / 2

noncomputable def negativeYSpinProjector : SpinDensityMatrixReadout where
  upperLeftValue := 1 / 2
  upperRightValue := Complex.I / 2
  lowerLeftValue := -Complex.I / 2
  lowerRightValue := 1 / 2

end SpinDensityMatrixReadout

inductive SpinPreparationAxis where
  | x
  | y
deriving DecidableEq, Repr

/-- Zeh's actual p. 72 counterexample: equally weighted x- and y-polarized
neutron preparations have different complex projectors and the same I/2. -/
structure OriginalSpinEnsembleReadout where
  firstPreparationAxis : SpinPreparationAxis
  secondPreparationAxis : SpinPreparationAxis
  positiveXProjector : SpinDensityMatrixReadout
  negativeXProjector : SpinDensityMatrixReadout
  positiveYProjector : SpinDensityMatrixReadout
  negativeYProjector : SpinDensityMatrixReadout
  xEnsembleDensityMatrix : SpinDensityMatrixReadout
  yEnsembleDensityMatrix : SpinDensityMatrixReadout
  firstBornProbabilityValue : Real
  secondBornProbabilityValue : Real
  assumedMeasurementPostulateCount : Nat
  independentlyDerivedMeasurementPostulateCount : Nat
  selectedOutcomeCount : Nat

namespace OriginalSpinEnsembleReadout

open SpinDensityMatrixReadout

def HasPrintedXSpinPreparation
    (readout : OriginalSpinEnsembleReadout) : Prop :=
  readout.firstPreparationAxis = .x ∧
    readout.positiveXProjector = positiveXSpinProjector ∧
      readout.negativeXProjector = negativeXSpinProjector ∧
        readout.xEnsembleDensityMatrix =
          equallyWeightedAverage readout.positiveXProjector
            readout.negativeXProjector

def HasPrintedYSpinPreparation
    (readout : OriginalSpinEnsembleReadout) : Prop :=
  readout.secondPreparationAxis = .y ∧
    readout.positiveYProjector = positiveYSpinProjector ∧
      readout.negativeYProjector = negativeYSpinProjector ∧
        readout.yEnsembleDensityMatrix =
          equallyWeightedAverage readout.positiveYProjector
            readout.negativeYProjector

def HasSameMaximallyMixedDensity
    (readout : OriginalSpinEnsembleReadout) : Prop :=
  readout.xEnsembleDensityMatrix = maximallyMixedSpinDensity ∧
    readout.yEnsembleDensityMatrix = maximallyMixedSpinDensity

def HasPhysicallyDistinctPreparations
    (readout : OriginalSpinEnsembleReadout) : Prop :=
  readout.firstPreparationAxis ≠ readout.secondPreparationAxis ∧
    readout.positiveXProjector ≠ readout.positiveYProjector ∧
      readout.negativeXProjector ≠ readout.negativeYProjector

def HasEquationEightTraceProbabilities
    (readout : OriginalSpinEnsembleReadout) : Prop :=
  projectedTrace readout.positiveXProjector
        readout.xEnsembleDensityMatrix =
      (readout.firstBornProbabilityValue : Complex) ∧
    projectedTrace readout.positiveYProjector
          readout.yEnsembleDensityMatrix =
        (readout.secondBornProbabilityValue : Complex) ∧
      readout.firstBornProbabilityValue = 1 / 2 ∧
        readout.secondBornProbabilityValue = 1 / 2

def HasAssumedRatherThanDerivedMeasurementPostulate
    (readout : OriginalSpinEnsembleReadout) : Prop :=
  readout.assumedMeasurementPostulateCount = 1 ∧
    readout.independentlyDerivedMeasurementPostulateCount = 0

def HasOriginalDensityMatrixUnderdetermination
    (readout : OriginalSpinEnsembleReadout) : Prop :=
  readout.HasPrintedXSpinPreparation ∧
    readout.HasPrintedYSpinPreparation ∧
      readout.HasSameMaximallyMixedDensity ∧
        readout.HasPhysicallyDistinctPreparations ∧
          readout.HasEquationEightTraceProbabilities ∧
            readout.HasAssumedRatherThanDerivedMeasurementPostulate ∧
              readout.selectedOutcomeCount = 0

noncomputable def originalOrthogonalSpinPreparations :
    OriginalSpinEnsembleReadout where
  firstPreparationAxis := .x
  secondPreparationAxis := .y
  positiveXProjector := positiveXSpinProjector
  negativeXProjector := negativeXSpinProjector
  positiveYProjector := positiveYSpinProjector
  negativeYProjector := negativeYSpinProjector
  xEnsembleDensityMatrix := maximallyMixedSpinDensity
  yEnsembleDensityMatrix := maximallyMixedSpinDensity
  firstBornProbabilityValue := 1 / 2
  secondBornProbabilityValue := 1 / 2
  assumedMeasurementPostulateCount := 1
  independentlyDerivedMeasurementPostulateCount := 0
  selectedOutcomeCount := 0

theorem original_x_and_y_spin_ensembles_share_i_over_two_without_selecting_an_outcome :
    originalOrthogonalSpinPreparations.HasOriginalDensityMatrixUnderdetermination := by
  dsimp [HasOriginalDensityMatrixUnderdetermination,
    HasPrintedXSpinPreparation, HasPrintedYSpinPreparation,
    HasSameMaximallyMixedDensity, HasPhysicallyDistinctPreparations,
    HasEquationEightTraceProbabilities,
    HasAssumedRatherThanDerivedMeasurementPostulate,
    originalOrthogonalSpinPreparations,
    positiveXSpinProjector, negativeXSpinProjector, positiveYSpinProjector,
    negativeYSpinProjector, maximallyMixedSpinDensity,
    equallyWeightedAverage, projectedTrace]
  constructor
  · constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    congr 1 <;> norm_num
  constructor
  · constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    congr 1 <;> norm_num <;> ring
  constructor
  · exact ⟨rfl, rfl⟩
  constructor
  · constructor
    · decide
    constructor
    · intro equal
      have entry := congrArg SpinDensityMatrixReadout.upperRightValue equal
      have realPart := congrArg Complex.re entry
      norm_num at realPart
    · intro equal
      have entry := congrArg SpinDensityMatrixReadout.upperRightValue equal
      have realPart := congrArg Complex.re entry
      norm_num at realPart
  constructor
  · norm_num
  · exact ⟨⟨rfl, rfl⟩, rfl⟩

end OriginalSpinEnsembleReadout

/-- The actual energy scales printed on p. 73, together with their distance
dependence and the distinction between microscopic and macroscopic
correlation. -/
structure OriginalEnvironmentalScaleReadout where
  levelSpacingEnergyValue : Real
  unitDistanceDipoleInteractionValue : Real
  nearDistanceValue : Real
  nearDipoleInteractionValue : Real
  nearInteractionToSpacingRatioValue : Real
  farDistanceValue : Real
  farDipoleInteractionValue : Real
  farInteractionToSpacingRatioValue : Real
  microscopicCorrelationCount : Nat
  independentMacroscopicObservableCount : Nat

namespace OriginalEnvironmentalScaleReadout

def HasPrintedRotatorLevelSpacing
    (readout : OriginalEnvironmentalScaleReadout) : Prop :=
  readout.levelSpacingEnergyValue = 1 / (10 ^ 42 : Real) ∧
    0 < readout.levelSpacingEnergyValue

def HasPrintedDipoleDistanceLaw
    (readout : OriginalEnvironmentalScaleReadout) : Prop :=
  readout.unitDistanceDipoleInteractionValue = 1 / (10 ^ 7 : Real) ∧
    0 < readout.nearDistanceValue ∧
      readout.nearDipoleInteractionValue =
        readout.unitDistanceDipoleInteractionValue /
          readout.nearDistanceValue ^ 3 ∧
        0 < readout.farDistanceValue ∧
          readout.farDipoleInteractionValue =
            readout.unitDistanceDipoleInteractionValue /
              readout.farDistanceValue ^ 3

def HasStrongMicroscopicNearCoupling
    (readout : OriginalEnvironmentalScaleReadout) : Prop :=
  readout.nearInteractionToSpacingRatioValue =
      readout.nearDipoleInteractionValue /
        readout.levelSpacingEnergyValue ∧
    1 < readout.nearInteractionToSpacingRatioValue

def HasDistanceDependentWeakFarCoupling
    (readout : OriginalEnvironmentalScaleReadout) : Prop :=
  readout.farInteractionToSpacingRatioValue =
      readout.farDipoleInteractionValue /
        readout.levelSpacingEnergyValue ∧
    readout.farInteractionToSpacingRatioValue < 1

def HasMicroscopicCorrelationWithMacroscopicAutonomy
    (readout : OriginalEnvironmentalScaleReadout) : Prop :=
  0 < readout.microscopicCorrelationCount ∧
    0 < readout.independentMacroscopicObservableCount

def HasOriginalEnvironmentalScaleArgument
    (readout : OriginalEnvironmentalScaleReadout) : Prop :=
  readout.HasPrintedRotatorLevelSpacing ∧
    readout.HasPrintedDipoleDistanceLaw ∧
      readout.HasStrongMicroscopicNearCoupling ∧
        readout.HasDistanceDependentWeakFarCoupling ∧
          readout.HasMicroscopicCorrelationWithMacroscopicAutonomy

noncomputable def originalDipoleAndRotatorScaleComparison :
    OriginalEnvironmentalScaleReadout where
  levelSpacingEnergyValue := 1 / (10 ^ 42 : Real)
  unitDistanceDipoleInteractionValue := 1 / (10 ^ 7 : Real)
  nearDistanceValue := 1
  nearDipoleInteractionValue := 1 / (10 ^ 7 : Real)
  nearInteractionToSpacingRatioValue := 10 ^ 35
  farDistanceValue := 10 ^ 12
  farDipoleInteractionValue := 1 / (10 ^ 43 : Real)
  farInteractionToSpacingRatioValue := 1 / 10
  microscopicCorrelationCount := 1
  independentMacroscopicObservableCount := 1

theorem original_rotator_spacing_and_dipole_coupling_realize_a_distance_dependent_ratio :
    originalDipoleAndRotatorScaleComparison.HasOriginalEnvironmentalScaleArgument := by
  norm_num [HasOriginalEnvironmentalScaleArgument, HasPrintedRotatorLevelSpacing,
    HasPrintedDipoleDistanceLaw, HasStrongMicroscopicNearCoupling,
    HasDistanceDependentWeakFarCoupling,
    HasMicroscopicCorrelationWithMacroscopicAutonomy,
    originalDipoleAndRotatorScaleComparison]
  rfl

end OriginalEnvironmentalScaleReadout

/-!
## Actual Global and Reduced States

A finite diagnostic realization of the retained composite state on journal
p. 73, equation (9). The environmental records need not be orthogonal:
reduced coherence retains their actual overlap, not the interbranch Hamiltonian
matrix element. The finite amplitudes below are test choices, not numbers
printed in Zeh. These states do not construct the macroscopic evolution or
establish its dynamical decoupling estimate.
-/

open PhysicsLogic.Framework.FiniteQuantumState
open scoped BigOperators ComplexOrder

noncomputable section

abbrev EnvironmentalBranchState := TwoBranchRecordState (Fin 2)

namespace EnvironmentalBranchState

def ket (state : EnvironmentalBranchState) : Fin 2 × Fin 2 -> Complex :=
  fun index => state.amplitude index.1 * state.environmentRecord index.1 index.2

def globalDensity (state : EnvironmentalBranchState) : Operator (Fin 2 × Fin 2) :=
  outer state.ket

def reducedDensity (state : EnvironmentalBranchState) : Operator (Fin 2) :=
  partialTraceRight state.globalDensity

def weight (state : EnvironmentalBranchState) (branch : Fin 2) : Real :=
  Complex.normSq (state.amplitude branch)

def recordOverlap (state : EnvironmentalBranchState) : Complex :=
  ∑ e, state.environmentRecord 0 e * star (state.environmentRecord 1 e)

def purity {Basis : Type} [Fintype Basis] (density : Operator Basis) : Real :=
  (Matrix.trace (density * density)).re

def Normalized (state : EnvironmentalBranchState) : Prop :=
  (∑ i, state.weight i) = 1 ∧
    ∀ i, (∑ e, Complex.normSq (state.environmentRecord i e)) = 1

theorem ket_is_normalized (state : EnvironmentalBranchState)
    (normalized : state.Normalized) :
    (∑ i, Complex.normSq (state.ket i)) = 1 :=
  TwoBranchRecordState.ket_is_normalized state normalized

theorem actual_global_state_is_pure (state : EnvironmentalBranchState)
    (normalized : state.Normalized) : IsPure state.globalDensity :=
  TwoBranchRecordState.actual_global_state_is_pure state normalized

theorem actual_reduced_state_is_density (state : EnvironmentalBranchState)
    (normalized : state.Normalized) : IsDensity state.reducedDensity :=
  TwoBranchRecordState.actual_reduced_state_is_density state normalized

theorem global_purity_is_one (state : EnvironmentalBranchState)
    (normalized : state.Normalized) : purity state.globalDensity = 1 :=
  TwoBranchRecordState.global_purity_is_one state normalized

theorem reduced_entry (state : EnvironmentalBranchState) (i j : Fin 2) :
    state.reducedDensity i j = state.amplitude i * star (state.amplitude j) *
      ∑ e, state.environmentRecord i e * star (state.environmentRecord j e) :=
  TwoBranchRecordState.reduced_entry state i j

theorem reduced_diagonal (state : EnvironmentalBranchState)
    (normalized : state.Normalized) (i : Fin 2) :
    state.reducedDensity i i = (state.weight i : Complex) :=
  TwoBranchRecordState.reduced_diagonal state normalized i

theorem reduced_off_diagonal (state : EnvironmentalBranchState) :
    state.reducedDensity 0 1 =
      state.amplitude 0 * star (state.amplitude 1) * state.recordOverlap :=
  TwoBranchRecordState.reduced_off_diagonal state

theorem reduced_conjugate_entry (state : EnvironmentalBranchState) (i j : Fin 2) :
    state.reducedDensity j i = star (state.reducedDensity i j) :=
  TwoBranchRecordState.reduced_conjugate_entry state i j

theorem actual_reduced_purity (state : EnvironmentalBranchState)
    (normalized : state.Normalized) :
    purity state.reducedDensity = state.weight 0 ^ 2 + state.weight 1 ^ 2 +
      2 * state.weight 0 * state.weight 1 * Complex.normSq state.recordOverlap :=
  TwoBranchRecordState.actual_reduced_purity state normalized

def weightedRecords (a b c d : Real) : EnvironmentalBranchState where
  amplitude := ![(a : Complex), (b : Complex)]
  environmentRecord := ![![(1 : Complex), 0], ![(c : Complex), (d : Complex)]]

theorem weighted_records_normalized (a b c d : Real)
    (amplitudes : a ^ 2 + b ^ 2 = 1) (records : c ^ 2 + d ^ 2 = 1) :
    (weightedRecords a b c d).Normalized := by
  constructor
  · simpa [weight, weightedRecords, Fin.sum_univ_two, Complex.normSq_apply, pow_two]
      using amplitudes
  · intro i
    fin_cases i
    · norm_num [weightedRecords, Fin.sum_univ_two]
    · simpa [weightedRecords, Fin.sum_univ_two, Complex.normSq_apply, pow_two]
        using records

theorem reduced_purity_loss (state : EnvironmentalBranchState)
    (normalized : state.Normalized) :
    1 - purity state.reducedDensity =
      2 * state.weight 0 * state.weight 1 * (1 - Complex.normSq state.recordOverlap) :=
  TwoBranchRecordState.reduced_purity_loss state normalized

theorem distinguished_records_give_actual_mixedness (state : EnvironmentalBranchState)
    (normalized : state.Normalized)
    (populated : 0 < state.weight 0 ∧ 0 < state.weight 1)
    (distinguished : Complex.normSq state.recordOverlap < 1) :
    IsDensity state.reducedDensity ∧ purity state.reducedDensity < 1 ∧
      ¬IsPure state.reducedDensity :=
  TwoBranchRecordState.distinguished_records_give_actual_mixedness state normalized populated distinguished

def orthogonalRecords := weightedRecords (3 / 5) (4 / 5) 0 1
def partiallyOverlappingRecords := weightedRecords (3 / 5) (4 / 5) (3 / 5) (4 / 5)
def identicalRecords := weightedRecords (3 / 5) (4 / 5) 1 0
def phaseEquivalentRecords := weightedRecords (3 / 5) (4 / 5) (-1) 0

theorem orthogonal_records_are_normalized : orthogonalRecords.Normalized :=
  weighted_records_normalized _ _ _ _ (by norm_num) (by norm_num)

theorem partially_overlapping_records_are_normalized :
    partiallyOverlappingRecords.Normalized :=
  weighted_records_normalized _ _ _ _ (by norm_num) (by norm_num)

theorem actual_orthogonal_record_purities :
    IsPure orthogonalRecords.globalDensity ∧
      IsDensity orthogonalRecords.reducedDensity ∧
      purity orthogonalRecords.globalDensity = 1 ∧
      purity orthogonalRecords.reducedDensity = 337 / 625 := by
  refine ⟨actual_global_state_is_pure _ orthogonal_records_are_normalized,
    actual_reduced_state_is_density _ orthogonal_records_are_normalized,
    global_purity_is_one _ orthogonal_records_are_normalized, ?_⟩
  rw [actual_reduced_purity _ orthogonal_records_are_normalized]
  norm_num [weight, recordOverlap, orthogonalRecords, weightedRecords, Fin.sum_univ_two]

theorem actual_partial_records_are_mixed_with_coherence :
    IsPure partiallyOverlappingRecords.globalDensity ∧
      IsDensity partiallyOverlappingRecords.reducedDensity ∧
      purity partiallyOverlappingRecords.reducedDensity = 11017 / 15625 ∧
      purity partiallyOverlappingRecords.reducedDensity < 1 ∧
      partiallyOverlappingRecords.reducedDensity 0 1 = (36 / 125 : Complex) := by
  refine ⟨actual_global_state_is_pure _ partially_overlapping_records_are_normalized,
    actual_reduced_state_is_density _ partially_overlapping_records_are_normalized, ?_⟩
  rw [actual_reduced_purity _ partially_overlapping_records_are_normalized,
    reduced_off_diagonal]
  norm_num [weight, recordOverlap, partiallyOverlappingRecords, weightedRecords,
    Fin.sum_univ_two, map_ofNat]

theorem two_populated_branches_need_not_reduce_purity :
    identicalRecords.Normalized ∧
      0 < identicalRecords.weight 0 ∧ 0 < identicalRecords.weight 1 ∧
      purity identicalRecords.reducedDensity = 1 := by
  have normalized : identicalRecords.Normalized :=
    weighted_records_normalized _ _ _ _ (by norm_num) (by norm_num)
  refine ⟨normalized, ?_⟩
  rw [actual_reduced_purity _ normalized]
  norm_num [weight, recordOverlap, identicalRecords, weightedRecords, Fin.sum_univ_two]
  rfl

theorem different_record_vectors_need_not_reduce_purity :
    phaseEquivalentRecords.Normalized ∧
      phaseEquivalentRecords.environmentRecord 0 ≠ phaseEquivalentRecords.environmentRecord 1 ∧
      purity phaseEquivalentRecords.reducedDensity = 1 := by
  have normalized : phaseEquivalentRecords.Normalized :=
    weighted_records_normalized _ _ _ _ (by norm_num) (by norm_num)
  refine ⟨normalized, ?_, ?_⟩
  · intro equal
    have entry := congrFun equal 0
    norm_num [phaseEquivalentRecords, weightedRecords] at entry
  · rw [actual_reduced_purity _ normalized]
    norm_num [weight, recordOverlap, phaseEquivalentRecords, weightedRecords,
      Fin.sum_univ_two]
    rfl

end EnvironmentalBranchState
end

/-- Finite branch-state diagnostics and separate dynamical readouts for the
sugar/ammonia discussion on pp. 73-75. Numerical test choices are not
measurements or coefficients asserted by the original paper. -/
structure OriginalBranchDynamicsReadout where
  firstBranchAmplitudeValue : Real
  secondBranchAmplitudeValue : Real
  environmentOverlapCoordinateValue : Real
  environmentOrthogonalCoordinateValue : Real
  earlyInterbranchCouplingValue : Real
  lateInterbranchCouplingValue : Real
  operationalCouplingThresholdValue : Real
  universeAgeValue : Real
  sugarTunnelingTimeValue : Real
  ammoniaTunnelingTimeValue : Real
  collapsedBranchCount : Nat
  inverseBranchingEstimateCount : Nat

namespace OriginalBranchDynamicsReadout

noncomputable def toEnvironmentalBranchState
    (readout : OriginalBranchDynamicsReadout) : EnvironmentalBranchState :=
  EnvironmentalBranchState.weightedRecords
    readout.firstBranchAmplitudeValue readout.secondBranchAmplitudeValue
    readout.environmentOverlapCoordinateValue readout.environmentOrthogonalCoordinateValue

noncomputable def firstBranchWeightValue (readout : OriginalBranchDynamicsReadout) : Real :=
  readout.toEnvironmentalBranchState.weight 0

noncomputable def secondBranchWeightValue (readout : OriginalBranchDynamicsReadout) : Real :=
  readout.toEnvironmentalBranchState.weight 1

noncomputable def globalPurityValue (readout : OriginalBranchDynamicsReadout) : Real :=
  EnvironmentalBranchState.purity readout.toEnvironmentalBranchState.globalDensity

noncomputable def reducedPurityValue (readout : OriginalBranchDynamicsReadout) : Real :=
  EnvironmentalBranchState.purity readout.toEnvironmentalBranchState.reducedDensity

def HasTwoRetainedWeightedBranches
    (readout : OriginalBranchDynamicsReadout) : Prop :=
  readout.firstBranchWeightValue =
      readout.firstBranchAmplitudeValue ^ 2 ∧
    readout.secondBranchWeightValue =
        readout.secondBranchAmplitudeValue ^ 2 ∧
      0 < readout.firstBranchWeightValue ∧
        0 < readout.secondBranchWeightValue ∧
          readout.firstBranchWeightValue +
              readout.secondBranchWeightValue =
            1

def HasGloballyPureButLocallyMixedState
    (readout : OriginalBranchDynamicsReadout) : Prop :=
  IsPure readout.toEnvironmentalBranchState.globalDensity ∧
    IsDensity readout.toEnvironmentalBranchState.reducedDensity ∧
    readout.globalPurityValue = 1 ∧
    readout.reducedPurityValue =
        readout.firstBranchWeightValue ^ 2 +
          readout.secondBranchWeightValue ^ 2 +
          2 * readout.firstBranchWeightValue * readout.secondBranchWeightValue *
            Complex.normSq readout.toEnvironmentalBranchState.recordOverlap ∧
      readout.reducedPurityValue < readout.globalPurityValue

theorem normalized_branch_records_realize_shared_reduction
    (readout : OriginalBranchDynamicsReadout)
    (normalized : readout.toEnvironmentalBranchState.Normalized)
    (populated : 0 < readout.firstBranchWeightValue ∧ 0 < readout.secondBranchWeightValue) :
    readout.toEnvironmentalBranchState.NonvacuousRecordedBranchReductionAt :=
  TwoBranchRecordState.normalized_populated_records_realize_reduction
    readout.toEnvironmentalBranchState normalized populated

theorem normalized_distinguished_records_realize_purity_split
    (readout : OriginalBranchDynamicsReadout)
    (normalized : readout.toEnvironmentalBranchState.Normalized)
    (populated : 0 < readout.firstBranchWeightValue ∧ 0 < readout.secondBranchWeightValue)
    (distinguished : Complex.normSq readout.toEnvironmentalBranchState.recordOverlap < 1) :
    readout.HasGloballyPureButLocallyMixedState := by
  have mixed := readout.toEnvironmentalBranchState.distinguished_records_give_actual_mixedness
    normalized populated distinguished
  refine ⟨readout.toEnvironmentalBranchState.actual_global_state_is_pure normalized,
    mixed.1, readout.toEnvironmentalBranchState.global_purity_is_one normalized,
    readout.toEnvironmentalBranchState.actual_reduced_purity normalized, ?_⟩
  change EnvironmentalBranchState.purity readout.toEnvironmentalBranchState.reducedDensity <
    EnvironmentalBranchState.purity readout.toEnvironmentalBranchState.globalDensity
  rw [readout.toEnvironmentalBranchState.global_purity_is_one normalized]
  exact mixed.2.1

def HasDecreasingOperationalInterbranchCoupling
    (readout : OriginalBranchDynamicsReadout) : Prop :=
  0 < readout.lateInterbranchCouplingValue ∧
    readout.lateInterbranchCouplingValue <
        readout.operationalCouplingThresholdValue ∧
      readout.operationalCouplingThresholdValue <
        readout.earlyInterbranchCouplingValue

def HasDifferentChiralTunnelingRegimes
    (readout : OriginalBranchDynamicsReadout) : Prop :=
  0 < readout.universeAgeValue ∧
    readout.universeAgeValue < readout.sugarTunnelingTimeValue ∧
      readout.ammoniaTunnelingTimeValue < readout.universeAgeValue

def HasUncollapsedBranchesWithoutRecoherenceEstimate
    (readout : OriginalBranchDynamicsReadout) : Prop :=
  readout.collapsedBranchCount = 0 ∧
    readout.inverseBranchingEstimateCount = 0

def HasOriginalBranchDynamics
    (readout : OriginalBranchDynamicsReadout) : Prop :=
  readout.HasTwoRetainedWeightedBranches ∧
    readout.HasGloballyPureButLocallyMixedState ∧
      readout.HasDecreasingOperationalInterbranchCoupling ∧
        readout.HasDifferentChiralTunnelingRegimes ∧
          readout.HasUncollapsedBranchesWithoutRecoherenceEstimate

noncomputable def originalRetainedChiralBranchDynamics :
    OriginalBranchDynamicsReadout where
  firstBranchAmplitudeValue := 3 / 5
  secondBranchAmplitudeValue := 4 / 5
  environmentOverlapCoordinateValue := 0
  environmentOrthogonalCoordinateValue := 1
  earlyInterbranchCouplingValue := 1 / 10
  lateInterbranchCouplingValue := 1 / 100
  operationalCouplingThresholdValue := 1 / 20
  universeAgeValue := 1
  sugarTunnelingTimeValue := 100
  ammoniaTunnelingTimeValue := 1 / 100
  collapsedBranchCount := 0
  inverseBranchingEstimateCount := 0

theorem retained_chiral_branches_are_globally_pure_operationally_decoupled_and_uncollapsed :
    originalRetainedChiralBranchDynamics.HasOriginalBranchDynamics := by
  have actual : originalRetainedChiralBranchDynamics.HasGloballyPureButLocallyMixedState := by
    apply normalized_distinguished_records_realize_purity_split
    · exact EnvironmentalBranchState.orthogonal_records_are_normalized
    · norm_num [firstBranchWeightValue, secondBranchWeightValue,
        toEnvironmentalBranchState, originalRetainedChiralBranchDynamics,
        EnvironmentalBranchState.weight, EnvironmentalBranchState.weightedRecords]
    · norm_num [toEnvironmentalBranchState, originalRetainedChiralBranchDynamics,
        EnvironmentalBranchState.recordOverlap, EnvironmentalBranchState.weightedRecords,
        Fin.sum_univ_two]
  refine ⟨?_, actual, ?_⟩
  · norm_num [HasTwoRetainedWeightedBranches, firstBranchWeightValue, secondBranchWeightValue,
      toEnvironmentalBranchState, originalRetainedChiralBranchDynamics,
      EnvironmentalBranchState.weight, EnvironmentalBranchState.weightedRecords]
    rfl
  norm_num [
    HasDecreasingOperationalInterbranchCoupling,
    HasDifferentChiralTunnelingRegimes,
    HasUncollapsedBranchesWithoutRecoherenceEstimate,
    originalRetainedChiralBranchDynamics]

end OriginalBranchDynamicsReadout

/-- The two anticorrelated EPR branches and the symmetry-invariant sum of two
individually symmetry-breaking components described on pp. 74-75. -/
structure OriginalEprSymmetryReadout where
  firstBranchFirstSpinValue : Int
  firstBranchSecondSpinValue : Int
  secondBranchFirstSpinValue : Int
  secondBranchSecondSpinValue : Int
  firstBranchWeightValue : Real
  secondBranchWeightValue : Real
  superluminalMessageCount : Nat
  observedComponentFirstCoordinate : Real
  observedComponentSecondCoordinate : Real
  transformedComponentFirstCoordinate : Real
  transformedComponentSecondCoordinate : Real
  globalFirstCoordinate : Real
  globalSecondCoordinate : Real

namespace OriginalEprSymmetryReadout

def HasTwoAnticorrelatedEprBranches
    (readout : OriginalEprSymmetryReadout) : Prop :=
  readout.firstBranchFirstSpinValue = 1 ∧
    readout.firstBranchSecondSpinValue = -1 ∧
      readout.secondBranchFirstSpinValue = -1 ∧
        readout.secondBranchSecondSpinValue = 1 ∧
          readout.firstBranchWeightValue = 1 / 2 ∧
            readout.secondBranchWeightValue = 1 / 2 ∧
              readout.superluminalMessageCount = 0

def HasSymmetryBreakingObservedComponent
    (readout : OriginalEprSymmetryReadout) : Prop :=
  readout.observedComponentFirstCoordinate ≠
      readout.observedComponentSecondCoordinate ∧
    readout.transformedComponentFirstCoordinate =
        readout.observedComponentSecondCoordinate ∧
      readout.transformedComponentSecondCoordinate =
        readout.observedComponentFirstCoordinate

def HasSymmetryInvariantGlobalSum
    (readout : OriginalEprSymmetryReadout) : Prop :=
  readout.globalFirstCoordinate =
      readout.observedComponentFirstCoordinate +
        readout.transformedComponentFirstCoordinate ∧
    readout.globalSecondCoordinate =
        readout.observedComponentSecondCoordinate +
          readout.transformedComponentSecondCoordinate ∧
      readout.globalFirstCoordinate = readout.globalSecondCoordinate

noncomputable def originalEprBranchesAndInvariantUniversalState :
    OriginalEprSymmetryReadout where
  firstBranchFirstSpinValue := 1
  firstBranchSecondSpinValue := -1
  secondBranchFirstSpinValue := -1
  secondBranchSecondSpinValue := 1
  firstBranchWeightValue := 1 / 2
  secondBranchWeightValue := 1 / 2
  superluminalMessageCount := 0
  observedComponentFirstCoordinate := 1
  observedComponentSecondCoordinate := 0
  transformedComponentFirstCoordinate := 0
  transformedComponentSecondCoordinate := 1
  globalFirstCoordinate := 1
  globalSecondCoordinate := 1

theorem epr_anticorrelation_and_asymmetric_branches_preserve_global_symmetry :
    originalEprBranchesAndInvariantUniversalState.HasTwoAnticorrelatedEprBranches ∧
      originalEprBranchesAndInvariantUniversalState.HasSymmetryBreakingObservedComponent ∧
        originalEprBranchesAndInvariantUniversalState.HasSymmetryInvariantGlobalSum := by
  norm_num [HasTwoAnticorrelatedEprBranches,
    HasSymmetryBreakingObservedComponent, HasSymmetryInvariantGlobalSum,
    originalEprBranchesAndInvariantUniversalState]

end OriginalEprSymmetryReadout

/--
Paper-local physical vocabulary. It stores physical data and proposition-valued
relations, never proofs of the paper's calculations or conclusions.
-/
structure MeasurementFramework (T : ZehTypes) where
  universalDescription : T.Description
  orthodoxDescription : T.Description
  universalDynamics : T.Dynamics

  measuredSystem : T.System
  apparatusSystem : T.System
  environmentSystem : T.System
  observerSystem : T.System
  totalSystem : T.System

  measurementInteraction : T.Interaction
  environmentalInteraction : T.Interaction
  firstRecord : T.Record
  secondRecord : T.Record
  selectedObservable : T.Observable
  universalObservableSector : T.Observable → Prop

  firstEigenstate : T.State
  secondEigenstate : T.State
  initialSystemState : T.State
  initialApparatusState : T.State
  firstObserverRecordState : T.State
  secondObserverRecordState : T.State
  initialTotalState : T.State
  correlatedMeasurementState : T.State
  environmentallyCorrelatedState : T.State
  linearMeasurementFormulaReadout :
    LinearMeasurementFormulaReadout T.State T.Interaction T.Branch
  originalSpinEnsembleReadout : OriginalSpinEnsembleReadout
  originalEnvironmentalScaleReadout : OriginalEnvironmentalScaleReadout
  originalBranchDynamicsReadout : OriginalBranchDynamicsReadout
  originalEprSymmetryReadout : OriginalEprSymmetryReadout

  firstPointerBranch : T.Branch
  secondPointerBranch : T.Branch
  firstEnvironmentBranch : T.Branch
  secondEnvironmentBranch : T.Branch
  firstPointerPosition : T.PointerPosition
  secondPointerPosition : T.PointerPosition

  selectedDensityMatrix : T.DensityMatrix
  firstPreparationEnsemble : T.Ensemble
  secondPreparationEnsemble : T.Ensemble

  measurementRegime : T.Regime
  macroscopicRegime : T.Regime
  universalRegime : T.Regime
  eprRegime : T.Regime
  superselectionRegime : T.Regime

  selectedSymmetry : T.Symmetry
  firstChargeSector : T.ChargeSector
  secondChargeSector : T.ChargeSector

  measurementMapsEigenstateToPointerBranch :
    T.Interaction → T.State → T.Branch → T.Regime → Prop
  stateIsSuperpositionOf :
    T.State → T.State → T.State → Prop
  linearEvolutionApplies :
    T.Dynamics → T.Interaction → T.Regime → Prop
  stateContainsBranch :
    T.State → T.Branch → T.Regime → Prop
  branchesCoherentlySuperposed :
    T.State → T.Branch → T.Branch → T.Regime → Prop
  pointerBranchAtPosition :
    T.Branch → T.PointerPosition → T.Regime → Prop
  pointerPositionsMacroscopicallyDistinct :
    T.PointerPosition → T.PointerPosition → T.Regime → Prop
  singleOutcomeDerivedByLinearEvolution :
    T.State → T.Regime → Prop

  apparatusMicroscopicStateUncertain :
    T.System → T.Regime → Prop
  densityMatrixObtainedByPhaseAveraging :
    T.State → T.DensityMatrix → T.Regime → Prop
  densityMatrixDiagonalInPointerSectors :
    T.DensityMatrix → T.Branch → T.Branch → Prop
  ensembleRepresentedBy :
    T.Ensemble → T.DensityMatrix → Prop
  preparationEnsembleRecoverableFrom :
    T.DensityMatrix → T.Ensemble → Prop
  densityMatrixEstablishesSelectedOutcome :
    T.DensityMatrix → T.Regime → Prop
  densityMatrixOperationallyAdequate :
    T.DensityMatrix → T.Regime → Prop

  environmentInteractsWith :
    T.Interaction → T.System → T.System → T.Regime → Prop
  macroscopicSpectrumDense :
    T.System → T.Regime → Prop
  interactionOverLevelSpacingLarge :
    T.Interaction → T.System → T.Regime → Prop
  totalStateCorrelatesSubsystemAndEnvironment :
    T.State → T.System → T.System → T.Regime → Prop
  isolatedMicroscopicSubsystemStateExists :
    T.System → T.Regime → Prop
  onlyUniverseMicroscopicallyClosed :
    T.System → T.Regime → Prop

  environmentBranchCorrelatedWith :
    T.Branch → T.Branch → T.State → T.Regime → Prop
  interbranchMatrixElementNegligible :
    T.State → T.Branch → T.Branch → T.Regime → Prop
  interbranchCoherenceOperationallySuppressed :
    T.State → T.Branch → T.Branch → T.Regime → Prop
  branchesDynamicallyAutonomous :
    T.Branch → T.Branch → T.Regime → Prop
  branchCommunicationPossible :
    T.Branch → T.Branch → T.Regime → Prop

  branchComponent :
    T.Branch → T.Description → T.Regime → Prop
  branchRetained :
    T.Branch → T.Description → T.Regime → Prop
  systemInBranch :
    T.System → T.Branch → T.Description → T.Regime → Prop
  recordInBranch :
    T.Record → T.Branch → T.Description → T.Regime → Prop
  recordDefiniteFor :
    T.Record → T.System → T.Regime → Prop
  observerStateCarriesRecordInBranch :
    T.State → T.Record → T.Branch → T.Regime → Prop
  literalWaveFunctionCollapseOccurs :
    T.State → T.Regime → Prop
  branchMayBePragmaticallyOmitted :
    T.Branch → T.Regime → Prop

  eprCorrelatedPair :
    T.State → T.System → T.Regime → Prop
  remoteSpinRecordsAnticorrelatedInBranch :
    T.Record → T.Record → T.Branch → T.Regime → Prop
  superluminalMessageTransmitted :
    T.Branch → T.Branch → T.Regime → Prop

  interactionDistinguishesChargeSectors :
    T.Interaction → T.ChargeSector → T.ChargeSector → T.Regime → Prop
  chargeSectorSuperpositionObservable :
    T.ChargeSector → T.ChargeSector → T.Regime → Prop
  worldBreaksSymmetry :
    T.Symmetry → T.Regime → Prop
  invariantUniversalStateConstructible :
    T.Symmetry → T.Regime → Prop

  thermodynamicStatisticsDerivesReduction :
    T.Regime → Prop
  objectiveWaveFunctionInterpretationCompatibleWithProbability :
    T.Regime → Prop
  inverseBranchingProbabilityEstimated :
    T.Regime → Prop

  physicallyAdmissible :
    T.State → T.Regime → Prop
  representedBy :
    T.Description → T.State → T.Regime → Prop
  observableIn :
    T.Observable → T.Regime → Prop
  physicalSystem :
    T.System → Prop
  observerSystemPredicate :
    T.System → Prop
  consciousSystem :
    T.System → Prop
  governs :
    T.Dynamics → T.System → T.Regime → Prop
  linearEvolution :
    T.Dynamics → T.Regime → Prop
  fundamentalCollapse :
    T.Dynamics → T.Regime → Prop

inductive ZehSuppressionTheory where
  | universalLinearQuantumTheory
deriving DecidableEq, Repr

inductive ZehSuppressionWorld where
  | selectedMacroscopicMeasurement
deriving DecidableEq, Repr

/-- Zeh's paper-local source of macroscopic coherence suppression. -/
inductive ZehCoherenceSuppressionDerivation where
  | denseSpectrumEnvironmentalCorrelationMatrixElementDecayAndBranchDecoupling
deriving DecidableEq, Repr

inductive ZehRelativeMeasurementTheory where
  | universalLinearMeasurement
deriving DecidableEq, Repr

inductive ZehRelativeMeasurementWorld where
  | selectedObserverMeasurement
deriving DecidableEq, Repr

namespace MeasurementFramework

variable {T : ZehTypes}

open PhysicsLogic.Framework

/-- The equations-(2)-(3) readout is tied to the exact interaction, input
state, correlated state, and pointer branches selected by this paper model. -/
def LinearMeasurementFormulaAt
    (framework : MeasurementFramework T) : Prop :=
  framework.linearMeasurementFormulaReadout.interaction =
      framework.measurementInteraction ∧
    framework.linearMeasurementFormulaReadout.initialSystemState =
        framework.initialSystemState ∧
      framework.linearMeasurementFormulaReadout.correlatedMeasurementState =
          framework.correlatedMeasurementState ∧
        framework.linearMeasurementFormulaReadout.firstPointerBranch =
            framework.firstPointerBranch ∧
          framework.linearMeasurementFormulaReadout.secondPointerBranch =
              framework.secondPointerBranch ∧
            framework.linearMeasurementFormulaReadout.SourceFormulaAt

def toLinearRelativeStateContext
    (framework : MeasurementFramework T) :
    LinearRelativeStateContext
      T.Description T.State T.Dynamics T.System T.Branch T.Record T.Regime where
  completeness :=
    { physicallyAdmissible := framework.physicallyAdmissible
      representedBy := framework.representedBy }
  physicalSystem := framework.physicalSystem
  observerSystem := framework.observerSystemPredicate
  governs := framework.governs
  linearEvolution := framework.linearEvolution
  fundamentalCollapse := framework.fundamentalCollapse
  branchComponent := framework.branchComponent
  branchRetained := framework.branchRetained
  systemInBranch := framework.systemInBranch
  recordInBranch := framework.recordInBranch
  recordDefiniteFor := framework.recordDefiniteFor

def LinearMeasurementSetup
    (framework : MeasurementFramework T) : Prop :=
  framework.measurementMapsEigenstateToPointerBranch
      framework.measurementInteraction framework.firstEigenstate
        framework.firstPointerBranch framework.measurementRegime ∧
    framework.measurementMapsEigenstateToPointerBranch
      framework.measurementInteraction framework.secondEigenstate
        framework.secondPointerBranch framework.measurementRegime ∧
    framework.stateIsSuperpositionOf
      framework.initialSystemState framework.firstEigenstate
        framework.secondEigenstate ∧
    framework.linearEvolutionApplies
      framework.universalDynamics framework.measurementInteraction
        framework.measurementRegime

def LinearMeasurementCalculation
    (framework : MeasurementFramework T) : Prop :=
  framework.LinearMeasurementSetup →
    framework.LinearMeasurementFormulaAt ∧
      framework.stateContainsBranch
          framework.correlatedMeasurementState framework.firstPointerBranch
            framework.measurementRegime ∧
        framework.stateContainsBranch
          framework.correlatedMeasurementState framework.secondPointerBranch
            framework.measurementRegime ∧
        framework.branchesCoherentlySuperposed
          framework.correlatedMeasurementState framework.firstPointerBranch
            framework.secondPointerBranch framework.measurementRegime ∧
        ¬framework.singleOutcomeDerivedByLinearEvolution
          framework.correlatedMeasurementState framework.measurementRegime

def EstablishedLinearMeasurementResult
    (framework : MeasurementFramework T) : Prop :=
  framework.LinearMeasurementFormulaAt ∧
    framework.stateContainsBranch
        framework.correlatedMeasurementState framework.firstPointerBranch
          framework.measurementRegime ∧
      framework.stateContainsBranch
        framework.correlatedMeasurementState framework.secondPointerBranch
          framework.measurementRegime ∧
      framework.branchesCoherentlySuperposed
        framework.correlatedMeasurementState framework.firstPointerBranch
          framework.secondPointerBranch framework.measurementRegime ∧
      ¬framework.singleOutcomeDerivedByLinearEvolution
        framework.correlatedMeasurementState framework.measurementRegime

theorem linear_measurement_evolution_retains_pointer_superposition
    (framework : MeasurementFramework T)
    (setup : framework.LinearMeasurementSetup)
    (calculation : framework.LinearMeasurementCalculation) :
    framework.EstablishedLinearMeasurementResult :=
  calculation setup

/-- The completed linear-measurement result cannot silently drop Zeh's
equations (2)-(3) coefficient package. -/
theorem linear_measurement_result_retains_equations_two_and_three
    (framework : MeasurementFramework T)
    (setup : framework.LinearMeasurementSetup)
    (calculation : framework.LinearMeasurementCalculation) :
    framework.LinearMeasurementFormulaAt :=
  (calculation setup).1

def DensityMatrixSetup
    (framework : MeasurementFramework T) : Prop :=
  framework.apparatusMicroscopicStateUncertain
      framework.apparatusSystem framework.measurementRegime ∧
    framework.densityMatrixObtainedByPhaseAveraging
      framework.correlatedMeasurementState framework.selectedDensityMatrix
        framework.measurementRegime

def DensityMatrixCalculation
    (framework : MeasurementFramework T) : Prop :=
  framework.DensityMatrixSetup →
    framework.densityMatrixDiagonalInPointerSectors
        framework.selectedDensityMatrix framework.firstPointerBranch
          framework.secondPointerBranch ∧
      framework.ensembleRepresentedBy
        framework.firstPreparationEnsemble framework.selectedDensityMatrix ∧
      framework.ensembleRepresentedBy
        framework.secondPreparationEnsemble framework.selectedDensityMatrix ∧
      framework.firstPreparationEnsemble ≠ framework.secondPreparationEnsemble ∧
      ¬framework.preparationEnsembleRecoverableFrom
        framework.selectedDensityMatrix framework.firstPreparationEnsemble ∧
      ¬framework.densityMatrixEstablishesSelectedOutcome
        framework.selectedDensityMatrix framework.measurementRegime ∧
      framework.originalSpinEnsembleReadout.HasOriginalDensityMatrixUnderdetermination

theorem diagonal_density_matrix_does_not_recover_an_outcome_ensemble
    (framework : MeasurementFramework T)
    (setup : framework.DensityMatrixSetup)
    (calculation : framework.DensityMatrixCalculation) :
    framework.densityMatrixDiagonalInPointerSectors
        framework.selectedDensityMatrix framework.firstPointerBranch
          framework.secondPointerBranch ∧
      framework.ensembleRepresentedBy
        framework.firstPreparationEnsemble framework.selectedDensityMatrix ∧
      framework.ensembleRepresentedBy
        framework.secondPreparationEnsemble framework.selectedDensityMatrix ∧
      framework.firstPreparationEnsemble ≠ framework.secondPreparationEnsemble ∧
      ¬framework.preparationEnsembleRecoverableFrom
        framework.selectedDensityMatrix framework.firstPreparationEnsemble ∧
      ¬framework.densityMatrixEstablishesSelectedOutcome
        framework.selectedDensityMatrix framework.measurementRegime ∧
      framework.originalSpinEnsembleReadout.HasOriginalDensityMatrixUnderdetermination :=
  calculation setup

theorem density_matrix_route_retains_original_x_and_y_spin_projectors
    (framework : MeasurementFramework T)
    (setup : framework.DensityMatrixSetup)
    (calculation : framework.DensityMatrixCalculation) :
    framework.originalSpinEnsembleReadout.HasOriginalDensityMatrixUnderdetermination := by
  exact (calculation setup).2.2.2.2.2.2

theorem density_matrix_trace_rule_presupposes_rather_than_derives_measurement_postulate
    (framework : MeasurementFramework T)
    (setup : framework.DensityMatrixSetup)
    (calculation : framework.DensityMatrixCalculation) :
    framework.originalSpinEnsembleReadout
      |>.HasAssumedRatherThanDerivedMeasurementPostulate := by
  exact
    (framework.density_matrix_route_retains_original_x_and_y_spin_projectors
      setup calculation).2.2.2.2.2.1

/-!
## Density-matrix underdetermination adapters

Zeh's equations (7)-(8) do not identify the diagonal density matrix with a
uniquely prepared proper mixture. They show instead that one operational
description can represent inequivalent preparation ensembles, while the same
calculation fails to select an outcome. Prediction and actualization therefore
use separate exact contexts; preparation identifiability remains paper-local.
-/

def toDensityMatrixPredictionContext
    (framework : MeasurementFramework T) :
    PhysicsLogic.Paradigm.CoherenceAndDecoherence.PredictionContext
      T.DensityMatrix T.Observable Unit T.Regime where
  predicts := fun matrix observable _ regime =>
    matrix = framework.selectedDensityMatrix ∧
      framework.observableIn observable regime

def PreparationIdentifiableIn
    (framework : MeasurementFramework T)
    (regime : T.Regime) (sector : T.Observable → Prop) : Prop :=
  ∀ leftState rightState leftPreparation rightPreparation,
    framework.ensembleRepresentedBy leftPreparation leftState →
      framework.ensembleRepresentedBy rightPreparation rightState →
        framework.toDensityMatrixPredictionContext.PredictionEquivalentIn
            leftState rightState regime sector →
          leftPreparation = rightPreparation

def toDensityMatrixActualizationContext
    (framework : MeasurementFramework T) :
    OutcomeActualizationContext
      T.DensityMatrix Unit Unit Unit T.Regime where
  possibleOutcome := fun matrix _ regime =>
    matrix = framework.selectedDensityMatrix ∧
      framework.densityMatrixOperationallyAdequate matrix regime
  realizesMechanism := fun _ matrix _ regime =>
    matrix = framework.selectedDensityMatrix ∧
      regime = framework.measurementRegime
  actualOutcomeIn := fun _ _ regime =>
    framework.densityMatrixEstablishesSelectedOutcome
      framework.selectedDensityMatrix regime

theorem density_matrix_route_refutes_preparation_identifiability
    (framework : MeasurementFramework T)
    (setup : framework.DensityMatrixSetup)
    (calculation : framework.DensityMatrixCalculation) :
    ¬framework.PreparationIdentifiableIn
      framework.measurementRegime (fun _ => True) := by
  have result :=
    framework.diagonal_density_matrix_does_not_recover_an_outcome_ensemble
      setup calculation
  intro identifiable
  have samePredictions :
      framework.toDensityMatrixPredictionContext.PredictionEquivalentIn
        framework.selectedDensityMatrix framework.selectedDensityMatrix
          framework.measurementRegime (fun _ => True) := by
    intro observable _selected outcome
    rfl
  have preparationsEqual :=
    identifiable
      framework.selectedDensityMatrix framework.selectedDensityMatrix
      framework.firstPreparationEnsemble framework.secondPreparationEnsemble
      result.2.1 result.2.2.1 samePredictions
  exact result.2.2.2.1 preparationsEqual

theorem density_matrix_route_does_not_select_actual_outcome
    (framework : MeasurementFramework T)
    (setup : framework.DensityMatrixSetup)
    (calculation : framework.DensityMatrixCalculation) :
    ¬framework.toDensityMatrixActualizationContext.UniqueActualOutcomeIn
      () framework.measurementRegime := by
  have result :=
    framework.diagonal_density_matrix_does_not_recover_an_outcome_ensemble
      setup calculation
  intro unique
  obtain ⟨outcome, actual, _only⟩ := unique
  cases outcome
  exact result.2.2.2.2.2.1 actual

theorem density_matrix_route_does_not_realize_unique_outcome_selection
    (framework : MeasurementFramework T)
    (setup : framework.DensityMatrixSetup)
    (calculation : framework.DensityMatrixCalculation) :
    ¬framework.toDensityMatrixActualizationContext.SelectsUniquePossibleOutcomeIn
      framework.selectedDensityMatrix () () framework.measurementRegime := by
  intro selection
  exact framework.density_matrix_route_does_not_select_actual_outcome
    setup calculation
      (selected_realization_has_unique_actual_outcome
        framework.toDensityMatrixActualizationContext
          framework.selectedDensityMatrix () () framework.measurementRegime
            selection)

def UniversalCorrelationSetup
    (framework : MeasurementFramework T) : Prop :=
  framework.environmentInteractsWith
      framework.environmentalInteraction framework.apparatusSystem
        framework.environmentSystem framework.universalRegime ∧
    framework.macroscopicSpectrumDense
      framework.apparatusSystem framework.universalRegime ∧
    framework.interactionOverLevelSpacingLarge
      framework.environmentalInteraction framework.apparatusSystem
        framework.universalRegime

def UniversalCorrelationCalculation
    (framework : MeasurementFramework T) : Prop :=
  framework.UniversalCorrelationSetup →
    framework.totalStateCorrelatesSubsystemAndEnvironment
        framework.environmentallyCorrelatedState framework.apparatusSystem
          framework.environmentSystem framework.universalRegime ∧
      ¬framework.isolatedMicroscopicSubsystemStateExists
        framework.apparatusSystem framework.universalRegime ∧
      framework.onlyUniverseMicroscopicallyClosed
        framework.totalSystem framework.universalRegime ∧
      framework.originalEnvironmentalScaleReadout.HasOriginalEnvironmentalScaleArgument

theorem environmental_interaction_excludes_an_isolated_macroscopic_state
    (framework : MeasurementFramework T)
    (setup : framework.UniversalCorrelationSetup)
    (calculation : framework.UniversalCorrelationCalculation) :
    framework.totalStateCorrelatesSubsystemAndEnvironment
        framework.environmentallyCorrelatedState framework.apparatusSystem
          framework.environmentSystem framework.universalRegime ∧
      ¬framework.isolatedMicroscopicSubsystemStateExists
        framework.apparatusSystem framework.universalRegime ∧
      framework.onlyUniverseMicroscopicallyClosed
        framework.totalSystem framework.universalRegime ∧
      framework.originalEnvironmentalScaleReadout.HasOriginalEnvironmentalScaleArgument :=
  calculation setup

theorem environmental_correlation_route_retains_original_rotator_and_dipole_scales
    (framework : MeasurementFramework T)
    (setup : framework.UniversalCorrelationSetup)
    (calculation : framework.UniversalCorrelationCalculation) :
    framework.originalEnvironmentalScaleReadout.HasOriginalEnvironmentalScaleArgument := by
  exact (calculation setup).2.2.2

def BranchDecouplingSetup
    (framework : MeasurementFramework T) : Prop :=
  framework.firstPointerBranch ≠ framework.secondPointerBranch ∧
  framework.stateContainsBranch
      framework.environmentallyCorrelatedState framework.firstPointerBranch
        framework.universalRegime ∧
    framework.stateContainsBranch
      framework.environmentallyCorrelatedState framework.secondPointerBranch
        framework.universalRegime ∧
    framework.pointerBranchAtPosition
      framework.firstPointerBranch framework.firstPointerPosition
        framework.universalRegime ∧
    framework.pointerBranchAtPosition
      framework.secondPointerBranch framework.secondPointerPosition
        framework.universalRegime ∧
    framework.pointerPositionsMacroscopicallyDistinct
      framework.firstPointerPosition framework.secondPointerPosition
        framework.universalRegime ∧
    framework.environmentBranchCorrelatedWith
      framework.firstPointerBranch framework.firstEnvironmentBranch
        framework.environmentallyCorrelatedState framework.universalRegime ∧
    framework.environmentBranchCorrelatedWith
      framework.secondPointerBranch framework.secondEnvironmentBranch
        framework.environmentallyCorrelatedState framework.universalRegime

def BranchDecouplingCalculation
    (framework : MeasurementFramework T) : Prop :=
  framework.BranchDecouplingSetup →
    framework.interbranchMatrixElementNegligible
        framework.environmentallyCorrelatedState framework.firstPointerBranch
          framework.secondPointerBranch framework.universalRegime ∧
      framework.interbranchCoherenceOperationallySuppressed
        framework.environmentallyCorrelatedState framework.firstPointerBranch
          framework.secondPointerBranch framework.universalRegime ∧
      framework.branchesDynamicallyAutonomous
        framework.firstPointerBranch framework.secondPointerBranch
          framework.universalRegime ∧
      ¬framework.branchCommunicationPossible
        framework.firstPointerBranch framework.secondPointerBranch
          framework.universalRegime ∧
      framework.originalBranchDynamicsReadout.HasOriginalBranchDynamics

theorem environmental_correlation_yields_dynamically_decoupled_branches
    (framework : MeasurementFramework T)
    (setup : framework.BranchDecouplingSetup)
    (calculation : framework.BranchDecouplingCalculation) :
    framework.interbranchMatrixElementNegligible
        framework.environmentallyCorrelatedState framework.firstPointerBranch
          framework.secondPointerBranch framework.universalRegime ∧
      framework.interbranchCoherenceOperationallySuppressed
        framework.environmentallyCorrelatedState framework.firstPointerBranch
          framework.secondPointerBranch framework.universalRegime ∧
      framework.branchesDynamicallyAutonomous
        framework.firstPointerBranch framework.secondPointerBranch
          framework.universalRegime ∧
      ¬framework.branchCommunicationPossible
        framework.firstPointerBranch framework.secondPointerBranch
          framework.universalRegime ∧
      framework.originalBranchDynamicsReadout.HasOriginalBranchDynamics :=
  calculation setup

theorem decoupling_route_retains_pure_global_state_and_distinct_chiral_times
    (framework : MeasurementFramework T)
    (setup : framework.BranchDecouplingSetup)
    (calculation : framework.BranchDecouplingCalculation) :
    framework.originalBranchDynamicsReadout.HasOriginalBranchDynamics := by
  exact (calculation setup).2.2.2.2

def RelativeRecordSetup
    (framework : MeasurementFramework T) : Prop :=
  framework.branchesDynamicallyAutonomous
      framework.firstPointerBranch framework.secondPointerBranch
        framework.universalRegime ∧
    ¬framework.branchCommunicationPossible
      framework.firstPointerBranch framework.secondPointerBranch
        framework.universalRegime ∧
    framework.branchComponent
      framework.firstPointerBranch framework.universalDescription
        framework.universalRegime ∧
    framework.branchComponent
      framework.secondPointerBranch framework.universalDescription
        framework.universalRegime

def RelativeRecordCalculation
    (framework : MeasurementFramework T) : Prop :=
  framework.RelativeRecordSetup →
    framework.branchRetained
        framework.firstPointerBranch framework.universalDescription
          framework.universalRegime ∧
      framework.branchRetained
        framework.secondPointerBranch framework.universalDescription
          framework.universalRegime ∧
      framework.systemInBranch
        framework.observerSystem framework.firstPointerBranch
          framework.universalDescription framework.universalRegime ∧
      framework.systemInBranch
        framework.observerSystem framework.secondPointerBranch
          framework.universalDescription framework.universalRegime ∧
      framework.recordInBranch
        framework.firstRecord framework.firstPointerBranch
          framework.universalDescription framework.universalRegime ∧
      framework.recordInBranch
        framework.secondRecord framework.secondPointerBranch
          framework.universalDescription framework.universalRegime ∧
      framework.recordDefiniteFor
        framework.firstRecord framework.observerSystem
          framework.universalRegime ∧
      framework.recordDefiniteFor
        framework.secondRecord framework.observerSystem
          framework.universalRegime ∧
      framework.branchMayBePragmaticallyOmitted
        framework.secondPointerBranch framework.universalRegime ∧
      ¬framework.literalWaveFunctionCollapseOccurs
        framework.environmentallyCorrelatedState framework.universalRegime ∧
      framework.originalBranchDynamicsReadout.HasOriginalBranchDynamics

theorem decoupled_branches_give_relative_records_without_literal_collapse
    (framework : MeasurementFramework T)
    (setup : framework.RelativeRecordSetup)
    (calculation : framework.RelativeRecordCalculation) :
    framework.branchRetained
        framework.firstPointerBranch framework.universalDescription
          framework.universalRegime ∧
      framework.branchRetained
        framework.secondPointerBranch framework.universalDescription
          framework.universalRegime ∧
      framework.recordInBranch
        framework.firstRecord framework.firstPointerBranch
          framework.universalDescription framework.universalRegime ∧
      framework.recordInBranch
        framework.secondRecord framework.secondPointerBranch
          framework.universalDescription framework.universalRegime ∧
      framework.recordDefiniteFor
        framework.firstRecord framework.observerSystem
          framework.universalRegime ∧
      framework.recordDefiniteFor
        framework.secondRecord framework.observerSystem
          framework.universalRegime ∧
      ¬framework.literalWaveFunctionCollapseOccurs
        framework.environmentallyCorrelatedState framework.universalRegime ∧
      framework.originalBranchDynamicsReadout.HasOriginalBranchDynamics := by
  have result := calculation setup
  exact
    ⟨result.1, result.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2.1, result.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.2.1,
      result.2.2.2.2.2.2.2.2.2.2⟩

theorem relative_record_route_retains_both_uncollapsed_weighted_branches
    (framework : MeasurementFramework T)
    (setup : framework.RelativeRecordSetup)
    (calculation : framework.RelativeRecordCalculation) :
    framework.originalBranchDynamicsReadout.HasOriginalBranchDynamics := by
  exact (framework
    |>.decoupled_branches_give_relative_records_without_literal_collapse
      setup calculation).2.2.2.2.2.2.2

def UniversalRelativeStateRealization
    (framework : MeasurementFramework T) : Prop :=
  framework.toLinearRelativeStateContext.completeness.CompleteAt
      framework.universalDescription framework.universalRegime ∧
    framework.linearEvolution
      framework.universalDynamics framework.universalRegime ∧
    framework.toLinearRelativeStateContext.UniversalDynamicsAt
      framework.universalDynamics framework.universalRegime ∧
    ¬framework.fundamentalCollapse
      framework.universalDynamics framework.universalRegime ∧
    framework.toLinearRelativeStateContext.AllBranchesRetainedAt
      framework.universalDescription framework.universalRegime ∧
    framework.toLinearRelativeStateContext.BranchRelativeDefinitenessAt
      framework.universalDescription framework.universalRegime ∧
    framework.physicalSystem framework.apparatusSystem ∧
    framework.branchComponent
      framework.firstPointerBranch framework.universalDescription
        framework.universalRegime

theorem paper_commitments_realize_universal_linear_relative_state
    (framework : MeasurementFramework T)
    (realization : framework.UniversalRelativeStateRealization) :
    framework.toLinearRelativeStateContext.UniversalLinearRelativeStateAt
      framework.universalDescription framework.universalDynamics
        framework.universalRegime := by
  rcases realization with
    ⟨complete, linear, universal, noCollapse, retained, definite,
      physicalApparatus, branchComponent⟩
  exact
    ⟨⟨complete, linear, universal, noCollapse, retained, definite⟩,
      ⟨⟨framework.apparatusSystem, physicalApparatus⟩,
        ⟨framework.firstPointerBranch, branchComponent⟩⟩⟩

def EPRBranchSetup
    (framework : MeasurementFramework T) : Prop :=
  framework.eprCorrelatedPair
      framework.environmentallyCorrelatedState framework.measuredSystem
        framework.eprRegime ∧
    framework.branchesDynamicallyAutonomous
      framework.firstPointerBranch framework.secondPointerBranch
        framework.eprRegime

def EPRBranchCalculation
    (framework : MeasurementFramework T) : Prop :=
  framework.EPRBranchSetup →
    framework.remoteSpinRecordsAnticorrelatedInBranch
        framework.firstRecord framework.secondRecord
          framework.firstPointerBranch framework.eprRegime ∧
      framework.remoteSpinRecordsAnticorrelatedInBranch
        framework.secondRecord framework.firstRecord
          framework.secondPointerBranch framework.eprRegime ∧
      ¬framework.superluminalMessageTransmitted
        framework.firstPointerBranch framework.secondPointerBranch
          framework.eprRegime ∧
      framework.originalEprSymmetryReadout.HasTwoAnticorrelatedEprBranches

theorem epr_records_are_branch_relative_without_cross_branch_message
    (framework : MeasurementFramework T)
    (setup : framework.EPRBranchSetup)
    (calculation : framework.EPRBranchCalculation) :
    framework.remoteSpinRecordsAnticorrelatedInBranch
        framework.firstRecord framework.secondRecord
          framework.firstPointerBranch framework.eprRegime ∧
      framework.remoteSpinRecordsAnticorrelatedInBranch
        framework.secondRecord framework.firstRecord
          framework.secondPointerBranch framework.eprRegime ∧
      ¬framework.superluminalMessageTransmitted
        framework.firstPointerBranch framework.secondPointerBranch
          framework.eprRegime ∧
      framework.originalEprSymmetryReadout.HasTwoAnticorrelatedEprBranches :=
  calculation setup

theorem epr_route_retains_both_original_anticorrelated_spin_branches
    (framework : MeasurementFramework T)
    (setup : framework.EPRBranchSetup)
    (calculation : framework.EPRBranchCalculation) :
    framework.originalEprSymmetryReadout.HasTwoAnticorrelatedEprBranches := by
  exact (calculation setup).2.2.2

def EnvironmentalSuperselectionSetup
    (framework : MeasurementFramework T) : Prop :=
  framework.interactionDistinguishesChargeSectors
      framework.environmentalInteraction framework.firstChargeSector
        framework.secondChargeSector framework.superselectionRegime ∧
    framework.invariantUniversalStateConstructible
      framework.selectedSymmetry framework.superselectionRegime

def EnvironmentalSuperselectionCalculation
    (framework : MeasurementFramework T) : Prop :=
  framework.EnvironmentalSuperselectionSetup →
    ¬framework.chargeSectorSuperpositionObservable
        framework.firstChargeSector framework.secondChargeSector
          framework.superselectionRegime ∧
      ¬framework.worldBreaksSymmetry
        framework.selectedSymmetry framework.superselectionRegime ∧
      framework.originalEprSymmetryReadout.HasSymmetryBreakingObservedComponent ∧
        framework.originalEprSymmetryReadout.HasSymmetryInvariantGlobalSum

theorem environmental_superselection_does_not_establish_world_asymmetry
    (framework : MeasurementFramework T)
    (setup : framework.EnvironmentalSuperselectionSetup)
    (calculation : framework.EnvironmentalSuperselectionCalculation) :
    ¬framework.chargeSectorSuperpositionObservable
        framework.firstChargeSector framework.secondChargeSector
          framework.superselectionRegime ∧
      ¬framework.worldBreaksSymmetry
        framework.selectedSymmetry framework.superselectionRegime ∧
      framework.originalEprSymmetryReadout.HasSymmetryBreakingObservedComponent ∧
        framework.originalEprSymmetryReadout.HasSymmetryInvariantGlobalSum :=
  calculation setup

theorem superselection_route_distinguishes_asymmetric_branch_from_invariant_world
    (framework : MeasurementFramework T)
    (setup : framework.EnvironmentalSuperselectionSetup)
    (calculation : framework.EnvironmentalSuperselectionCalculation) :
    framework.originalEprSymmetryReadout.HasSymmetryBreakingObservedComponent ∧
      framework.originalEprSymmetryReadout.HasSymmetryInvariantGlobalSum := by
  exact (calculation setup).2.2

def ScopeAssessment
    (framework : MeasurementFramework T) : Prop :=
  ¬framework.thermodynamicStatisticsDerivesReduction
      framework.measurementRegime ∧
    framework.objectiveWaveFunctionInterpretationCompatibleWithProbability
      framework.universalRegime ∧
    ¬framework.inverseBranchingProbabilityEstimated framework.universalRegime ∧
    framework.originalBranchDynamicsReadout.HasUncollapsedBranchesWithoutRecoherenceEstimate

theorem paper_scope_rejects_thermodynamic_reduction_and_keeps_recoherence_open
    (framework : MeasurementFramework T)
    (scope : framework.ScopeAssessment) :
    ¬framework.thermodynamicStatisticsDerivesReduction
        framework.measurementRegime ∧
      framework.objectiveWaveFunctionInterpretationCompatibleWithProbability
        framework.universalRegime ∧
      ¬framework.inverseBranchingProbabilityEstimated
        framework.universalRegime ∧
      framework.originalBranchDynamicsReadout.HasUncollapsedBranchesWithoutRecoherenceEstimate :=
  scope

def RelativeMeasurementObserverSetup
    (framework : MeasurementFramework T) : Prop :=
  framework.firstEigenstate ≠ framework.secondEigenstate ∧
    framework.firstObserverRecordState ≠
      framework.secondObserverRecordState ∧
    framework.firstRecord ≠ framework.secondRecord ∧
    framework.firstPointerBranch ≠ framework.secondPointerBranch ∧
    framework.observerStateCarriesRecordInBranch
      framework.firstObserverRecordState framework.firstRecord
        framework.firstPointerBranch framework.measurementRegime ∧
    framework.observerStateCarriesRecordInBranch
      framework.secondObserverRecordState framework.secondRecord
        framework.secondPointerBranch framework.measurementRegime ∧
    framework.measurementRegime = framework.universalRegime

def toLinearRelativeStateMeasurementContext
    (framework : MeasurementFramework T) :
    LinearRelativeStateMeasurementContext
      T.State T.State T.State T.Record T.Branch T.Interaction T.Regime where
  selectedInputState := framework.initialSystemState
  selectedFinalState := framework.correlatedMeasurementState
  selectedFirstSystemState := framework.firstEigenstate
  selectedSecondSystemState := framework.secondEigenstate
  selectedInitialObserverState := framework.initialApparatusState
  selectedFirstObserverState := framework.firstObserverRecordState
  selectedSecondObserverState := framework.secondObserverRecordState
  selectedFirstRecord := framework.firstRecord
  selectedSecondRecord := framework.secondRecord
  selectedFirstBranch := framework.firstPointerBranch
  selectedSecondBranch := framework.secondPointerBranch
  selectedInteraction := framework.measurementInteraction
  selectedRegime := framework.measurementRegime
  calibratedOn :=
    fun interaction systemState initialObserverState observerState record
        branch regime =>
      interaction = framework.measurementInteraction ∧
        initialObserverState = framework.initialApparatusState ∧
        framework.measurementMapsEigenstateToPointerBranch
          interaction systemState branch regime ∧
        framework.observerStateCarriesRecordInBranch
          observerState record branch regime
  inputSuperposes :=
    fun state firstState secondState _regime =>
      framework.stateIsSuperpositionOf state firstState secondState
  linearEvolutionApplies :=
    fun interaction regime =>
      framework.linearEvolutionApplies
        framework.universalDynamics interaction regime
  containsBranch := framework.stateContainsBranch
  branchCorrelates :=
    fun finalState branch systemState observerState record regime =>
      framework.stateContainsBranch finalState branch regime ∧
        framework.measurementMapsEigenstateToPointerBranch
          framework.measurementInteraction systemState branch regime ∧
        framework.observerStateCarriesRecordInBranch
          observerState record branch regime
  recordDefiniteRelativeTo :=
    fun record observerState branch regime =>
      framework.observerStateCarriesRecordInBranch
          observerState record branch regime ∧
        framework.recordDefiniteFor
          record framework.observerSystem regime
  globallySelectsSingleOutcome :=
    framework.singleOutcomeDerivedByLinearEvolution

def relativeMeasurementModel
    (framework : MeasurementFramework T) :
    LinearRelativeStateMeasurementModel
      T.State T.State T.State T.Record T.Branch T.Interaction T.Regime :=
  framework.toLinearRelativeStateMeasurementContext.selectedModel

theorem linear_relative_state_measurement_model_retains_paper_semantics
    (framework : MeasurementFramework T) :
    framework.toLinearRelativeStateMeasurementContext
      |>.SelectedLinearRelativeStateMeasurementSemanticsAt
        framework.relativeMeasurementModel :=
  rfl

theorem linear_measurement_inputs_realize_shared_calibrated_setup
    (framework : MeasurementFramework T)
    (linearSetup : framework.LinearMeasurementSetup)
    (observerSetup : framework.RelativeMeasurementObserverSetup) :
    framework.toLinearRelativeStateMeasurementContext
      |>.CalibratedSuperpositionSetupAt
        framework.relativeMeasurementModel := by
  rcases linearSetup with
    ⟨firstCalibration, secondCalibration, superposition, linearity⟩
  rcases observerSetup with
    ⟨statesDistinct, observerStatesDistinct, recordsDistinct,
      branchesDistinct, firstObserverRecord, secondObserverRecord,
      _regimeAgreement⟩
  exact
    ⟨framework.linear_relative_state_measurement_model_retains_paper_semantics,
      ⟨statesDistinct, observerStatesDistinct, recordsDistinct,
        branchesDistinct⟩,
      ⟨rfl, rfl, firstCalibration, firstObserverRecord⟩,
      ⟨rfl, rfl, secondCalibration, secondObserverRecord⟩,
      (by
        simpa [toLinearRelativeStateMeasurementContext] using superposition),
      linearity⟩

theorem linear_measurement_calculation_realizes_shared_branch_correlation
    (framework : MeasurementFramework T)
    (linearCalculation : framework.LinearMeasurementCalculation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearCorrelationCalculationAt
        framework.relativeMeasurementModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨_selected, _distinct, firstCalibration, secondCalibration,
      superposition, linearity⟩
  change
    framework.stateIsSuperpositionOf framework.initialSystemState
      framework.firstEigenstate framework.secondEigenstate at superposition
  rcases firstCalibration with
    ⟨_, _, firstPointerCalibration, firstObserverRecord⟩
  rcases secondCalibration with
    ⟨_, _, secondPointerCalibration, secondObserverRecord⟩
  have result :=
    linearCalculation
      ⟨firstPointerCalibration, secondPointerCalibration, superposition,
        linearity⟩
  exact
    ⟨result.2.1, result.2.2.1,
      ⟨result.2.1, firstPointerCalibration, firstObserverRecord⟩,
      ⟨result.2.2.1, secondPointerCalibration, secondObserverRecord⟩⟩

theorem relative_record_route_realizes_shared_interpretation
    (framework : MeasurementFramework T)
    (linearCalculation : framework.LinearMeasurementCalculation)
    (observerSetup : framework.RelativeMeasurementObserverSetup)
    (relativeSetup : framework.RelativeRecordSetup)
    (relativeCalculation : framework.RelativeRecordCalculation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.RelativeRecordInterpretationAt
        framework.relativeMeasurementModel := by
  intro sharedSetup firstCorrelation secondCorrelation
  rcases sharedSetup with
    ⟨_selected, _distinct, firstCalibration, secondCalibration,
      sharedSuperposition, sharedLinearity⟩
  have superposition :
      framework.stateIsSuperpositionOf framework.initialSystemState
        framework.firstEigenstate framework.secondEigenstate := by
    change
      framework.stateIsSuperpositionOf framework.initialSystemState
        framework.firstEigenstate framework.secondEigenstate at sharedSuperposition
    exact sharedSuperposition
  rcases firstCalibration with
    ⟨_firstInteraction, _firstInitial, firstPointerCalibration,
      _firstObserverRecord⟩
  rcases secondCalibration with
    ⟨_secondInteraction, _secondInitial, secondPointerCalibration,
      _secondObserverRecord⟩
  have linearSetup : framework.LinearMeasurementSetup := by
    exact
      ⟨firstPointerCalibration, secondPointerCalibration,
        superposition, sharedLinearity⟩
  have linearResult := linearCalculation linearSetup
  have relativeResult := relativeCalculation relativeSetup
  have regimeAgreement :
      framework.measurementRegime = framework.universalRegime :=
    observerSetup.2.2.2.2.2.2
  rw [← regimeAgreement] at relativeResult
  exact
    ⟨⟨firstCorrelation.2.2, relativeResult.2.2.2.2.2.2.1⟩,
      ⟨secondCorrelation.2.2, relativeResult.2.2.2.2.2.2.2.1⟩,
      linearResult.2.2.2.2⟩

/--
Zeh's route from linear pointer superposition through environmental
decoupling to records definite within dynamically autonomous components.
-/
inductive ZehLinearRelativeStateMeasurementDerivation where
  | pointerSuperpositionEnvironmentalDecouplingAndRelativeRecords
deriving DecidableEq, Repr

/--
Raw journal pp. 70-74 source chain. Branch autonomy is produced by the
environmental calculation; it is not accepted as an unexplained shared
endpoint or as a ready-made relative-record setup.
-/
def zehLinearRelativeStateMeasurementDerivationObtains
    (framework : MeasurementFramework T) :
    ZehLinearRelativeStateMeasurementDerivation → Prop
  | .pointerSuperpositionEnvironmentalDecouplingAndRelativeRecords =>
      framework.LinearMeasurementSetup ∧
        framework.LinearMeasurementCalculation ∧
          framework.RelativeMeasurementObserverSetup ∧
            framework.BranchDecouplingSetup ∧
              framework.BranchDecouplingCalculation ∧
                framework.branchComponent
                    framework.firstPointerBranch
                      framework.universalDescription framework.universalRegime ∧
                  framework.branchComponent
                      framework.secondPointerBranch
                        framework.universalDescription
                          framework.universalRegime ∧
                    framework.RelativeRecordCalculation

theorem zeh_source_inputs_establish_relative_record_setup
    (framework : MeasurementFramework T)
    (source : framework.zehLinearRelativeStateMeasurementDerivationObtains
      .pointerSuperpositionEnvironmentalDecouplingAndRelativeRecords) :
    framework.RelativeRecordSetup := by
  rcases source with
    ⟨_linearSetup, _linearCalculation, _observerSetup, branchSetup,
      branchCalculation, firstComponent, secondComponent,
      _relativeCalculation⟩
  have decoupled :=
    framework.environmental_correlation_yields_dynamically_decoupled_branches
      branchSetup branchCalculation
  exact
    ⟨decoupled.2.2.1, decoupled.2.2.2.1,
      firstComponent, secondComponent⟩

theorem zeh_source_inputs_make_shared_relative_measurement_route_applicable
    (framework : MeasurementFramework T)
    (source : framework.zehLinearRelativeStateMeasurementDerivationObtains
      .pointerSuperpositionEnvironmentalDecouplingAndRelativeRecords) :
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearRelativeStateMeasurementRouteApplicableAt
        framework.relativeMeasurementModel := by
  have relativeSetup :=
    framework.zeh_source_inputs_establish_relative_record_setup source
  rcases source with
    ⟨linearSetup, linearCalculation, observerSetup, _branchSetup,
      _branchCalculation, _firstComponent, _secondComponent,
      relativeCalculation⟩
  apply
    framework.toLinearRelativeStateMeasurementContext
      |>.setup_calculation_and_interpretation_make_relative_measurement_applicable
  · exact
      framework.linear_measurement_inputs_realize_shared_calibrated_setup
        linearSetup observerSetup
  · exact
      framework.linear_measurement_calculation_realizes_shared_branch_correlation
        linearCalculation
  · exact
      framework.relative_record_route_realizes_shared_interpretation
        linearCalculation observerSetup relativeSetup relativeCalculation

theorem zeh_source_inputs_realize_structural_linear_relative_state_measurement_explanation
    (framework : MeasurementFramework T)
    (source : framework.zehLinearRelativeStateMeasurementDerivationObtains
      .pointerSuperpositionEnvironmentalDecouplingAndRelativeRecords) :
    framework.toLinearRelativeStateMeasurementContext
      |>.DirectStructuralLinearRelativeStateMeasurementExplanationAt
        framework.relativeMeasurementModel :=
  framework.toLinearRelativeStateMeasurementContext
    |>.applicable_route_realizes_structural_linear_relative_state_measurement_explanation
      (framework
        |>.zeh_source_inputs_make_shared_relative_measurement_route_applicable
          source)

theorem zeh_source_inputs_realize_source_structural_linear_relative_state_measurement_explanation
    (framework : MeasurementFramework T)
    (source : framework.zehLinearRelativeStateMeasurementDerivationObtains
      .pointerSuperpositionEnvironmentalDecouplingAndRelativeRecords) :
    framework.toLinearRelativeStateMeasurementContext
      |>.DirectSourceStructuralLinearRelativeStateMeasurementExplanationAt
        framework.relativeMeasurementModel
          .pointerSuperpositionEnvironmentalDecouplingAndRelativeRecords
            framework.zehLinearRelativeStateMeasurementDerivationObtains :=
  framework.toLinearRelativeStateMeasurementContext
    |>.source_derivation_and_applicable_route_realize_source_structural_linear_relative_state_measurement_explanation
      .pointerSuperpositionEnvironmentalDecouplingAndRelativeRecords
      framework.zehLinearRelativeStateMeasurementDerivationObtains source
      (framework
        |>.zeh_source_inputs_make_shared_relative_measurement_route_applicable
          source)

/--
Zeh 1970, pp. 70-74, equations (2)-(3) and the discussion of correlated
observer records: linear measurement retains the pointer superposition while
record definiteness is branch-relative rather than a linear selection rule.
-/
theorem zeh_inputs_make_shared_relative_measurement_route_applicable
    (framework : MeasurementFramework T)
    (linearSetup : framework.LinearMeasurementSetup)
    (linearCalculation : framework.LinearMeasurementCalculation)
    (observerSetup : framework.RelativeMeasurementObserverSetup)
    (relativeSetup : framework.RelativeRecordSetup)
    (relativeCalculation : framework.RelativeRecordCalculation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearRelativeStateMeasurementRouteApplicableAt
        framework.relativeMeasurementModel := by
  apply
    framework.toLinearRelativeStateMeasurementContext
      |>.setup_calculation_and_interpretation_make_relative_measurement_applicable
  · exact
      framework.linear_measurement_inputs_realize_shared_calibrated_setup
        linearSetup observerSetup
  · exact
      framework.linear_measurement_calculation_realizes_shared_branch_correlation
        linearCalculation
  · exact
      framework.relative_record_route_realizes_shared_interpretation
        linearCalculation observerSetup relativeSetup relativeCalculation

theorem zeh_linear_measurement_realizes_shared_relative_state_measurement
    (framework : MeasurementFramework T)
    (linearSetup : framework.LinearMeasurementSetup)
    (linearCalculation : framework.LinearMeasurementCalculation)
    (observerSetup : framework.RelativeMeasurementObserverSetup)
    (relativeSetup : framework.RelativeRecordSetup)
    (relativeCalculation : framework.RelativeRecordCalculation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.EstablishedLinearRelativeStateMeasurementAt
        framework.relativeMeasurementModel :=
  framework.toLinearRelativeStateMeasurementContext
    |>.applicable_route_establishes_linear_relative_state_measurement
      (framework.zeh_inputs_make_shared_relative_measurement_route_applicable
        linearSetup linearCalculation observerSetup relativeSetup
          relativeCalculation)

/--
Zeh 1970, pp. 70 and 73-74: equations (2)-(3) retain both calibrated pointer
components under linear evolution, and the later observer discussion assigns
records within the corresponding dynamically separated components rather than
deriving one globally selected result.
-/
theorem zeh_measurement_exhibits_nonvacuous_shared_two_branch_route
    (framework : MeasurementFramework T)
    (linearSetup : framework.LinearMeasurementSetup)
    (linearCalculation : framework.LinearMeasurementCalculation)
    (observerSetup : framework.RelativeMeasurementObserverSetup)
    (relativeSetup : framework.RelativeRecordSetup)
    (relativeCalculation : framework.RelativeRecordCalculation) :
    framework.relativeMeasurementModel
      |>.NonvacuousLinearRelativeStateMeasurementAt :=
  framework.toLinearRelativeStateMeasurementContext
    |>.established_measurement_exhibits_nonvacuous_two_branch_route
      (framework.zeh_linear_measurement_realizes_shared_relative_state_measurement
        linearSetup linearCalculation observerSetup relativeSetup
          relativeCalculation)

def toLinearRelativeStateMeasurementInterpretation
    (framework : MeasurementFramework T) :
    LinearRelativeStateMeasurementInterpretation
      ZehRelativeMeasurementTheory ZehRelativeMeasurementWorld
      T.State T.State T.State T.Record T.Branch T.Interaction T.Regime where
  theoryUsesMeasurementModel := fun theory model =>
    theory = .universalLinearMeasurement ∧
      model = framework.relativeMeasurementModel ∧
        (framework.toLinearRelativeStateMeasurementContext
          |>.SelectedLinearRelativeStateMeasurementSemanticsAt model)
  measurementModelRepresentsWorld := fun model world =>
    world = .selectedObserverMeasurement ∧
      model = framework.relativeMeasurementModel ∧
        (framework.toLinearRelativeStateMeasurementContext
          |>.SelectedLinearRelativeStateMeasurementSemanticsAt model)
  theoryClaim := fun _ model claim =>
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearRelativeStateMeasurementClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toLinearRelativeStateMeasurementContext
      |>.LinearRelativeStateMeasurementClaimHoldsAt model claim

theorem zeh_relative_measurement_model_inputs_establish_theory_model_grounding
    (framework : MeasurementFramework T)
    (linearSetup : framework.LinearMeasurementSetup)
    (observerSetup : framework.RelativeMeasurementObserverSetup) :
    framework.toLinearRelativeStateMeasurementContext.TheoryModelGroundingAt
      framework.toLinearRelativeStateMeasurementInterpretation
      .universalLinearMeasurement .selectedObserverMeasurement
      framework.relativeMeasurementModel := by
  apply
    framework.toLinearRelativeStateMeasurementContext
      |>.theory_model_inputs_establish_grounding
        framework.toLinearRelativeStateMeasurementInterpretation
  · exact
      framework.linear_measurement_inputs_realize_shared_calibrated_setup
        linearSetup observerSetup
  · exact
      ⟨rfl, rfl,
        framework.linear_relative_state_measurement_model_retains_paper_semantics⟩
  · exact
      ⟨rfl, rfl,
        framework.linear_relative_state_measurement_model_retains_paper_semantics⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem zeh_linear_measurement_establishes_grounded_shared_relative_measurement
    (framework : MeasurementFramework T)
    (linearSetup : framework.LinearMeasurementSetup)
    (linearCalculation : framework.LinearMeasurementCalculation)
    (observerSetup : framework.RelativeMeasurementObserverSetup)
    (relativeSetup : framework.RelativeRecordSetup)
    (relativeCalculation : framework.RelativeRecordCalculation) :
    framework.toLinearRelativeStateMeasurementContext
      |>.TheoryModelGroundedLinearRelativeStateMeasurementAt
        framework.toLinearRelativeStateMeasurementInterpretation
        .universalLinearMeasurement .selectedObserverMeasurement
        framework.relativeMeasurementModel :=
  framework.toLinearRelativeStateMeasurementContext
    |>.established_measurement_and_grounding_establish_grounded_measurement
      (framework.zeh_linear_measurement_realizes_shared_relative_state_measurement
        linearSetup linearCalculation observerSetup relativeSetup
          relativeCalculation)
      (framework
        |>.zeh_relative_measurement_model_inputs_establish_theory_model_grounding
          linearSetup observerSetup)

theorem grounded_zeh_measurement_transfers_every_shared_claim
    (framework : MeasurementFramework T)
    (grounded :
      framework.toLinearRelativeStateMeasurementContext
        |>.TheoryModelGroundedLinearRelativeStateMeasurementAt
          framework.toLinearRelativeStateMeasurementInterpretation
          .universalLinearMeasurement .selectedObserverMeasurement
          framework.relativeMeasurementModel) :
    ∀ claim : LinearRelativeStateMeasurementClaim,
      (framework.toLinearRelativeStateMeasurementContext
        |>.toTheoryModelContext
          framework.toLinearRelativeStateMeasurementInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.LinearRelativeStateMeasurementContext.measurementTheoryAt
            ZehRelativeMeasurementTheory.universalLinearMeasurement
            framework.relativeMeasurementModel)
          claim ()) ∧
        (framework.toLinearRelativeStateMeasurementContext
          |>.toTheoryModelContext
            framework.toLinearRelativeStateMeasurementInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.LinearRelativeStateMeasurementContext.measurementWorldAt
              ZehRelativeMeasurementWorld.selectedObserverMeasurement
              framework.relativeMeasurementModel)
            claim ()) :=
  framework.toLinearRelativeStateMeasurementContext
    |>.grounded_measurement_transfers_all_claims_to_theory_and_world
      grounded

def toMacroscopicCoherenceSuppressionContext
    (framework : MeasurementFramework T) :
    MacroscopicCoherenceSuppressionContext
      T.State T.Branch T.Interaction T.Regime where
  selectedState := framework.environmentallyCorrelatedState
  selectedFirstBranch := framework.firstPointerBranch
  selectedSecondBranch := framework.secondPointerBranch
  selectedMechanism := framework.environmentalInteraction
  selectedRegime := framework.universalRegime
  containsBranch := framework.stateContainsBranch
  macroscopicallyDistinct := fun firstBranch secondBranch regime =>
    firstBranch = framework.firstPointerBranch ∧
      secondBranch = framework.secondPointerBranch ∧
      framework.pointerBranchAtPosition
        firstBranch framework.firstPointerPosition regime ∧
      framework.pointerBranchAtPosition
        secondBranch framework.secondPointerPosition regime ∧
      framework.pointerPositionsMacroscopicallyDistinct
        framework.firstPointerPosition framework.secondPointerPosition regime
  mechanismActsOnPair := fun mechanism state firstBranch secondBranch regime =>
    mechanism = framework.environmentalInteraction ∧
      state = framework.environmentallyCorrelatedState ∧
      firstBranch = framework.firstPointerBranch ∧
      secondBranch = framework.secondPointerBranch ∧
      regime = framework.universalRegime ∧
      framework.environmentBranchCorrelatedWith
        firstBranch framework.firstEnvironmentBranch state regime ∧
      framework.environmentBranchCorrelatedWith
        secondBranch framework.secondEnvironmentBranch state regime
  interbranchCoherenceSuppressed :=
    framework.interbranchCoherenceOperationallySuppressed
  interferenceUnavailable := fun firstBranch secondBranch regime =>
    ¬framework.branchCommunicationPossible firstBranch secondBranch regime

def macroscopicCoherenceSuppressionModel
    (framework : MeasurementFramework T) :
    MacroscopicCoherenceSuppressionModel
      T.State T.Branch T.Interaction T.Regime :=
  framework.toMacroscopicCoherenceSuppressionContext.calculationModel

theorem macroscopic_coherence_suppression_model_retains_paper_semantics
    (framework : MeasurementFramework T) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.SelectedMacroscopicCoherenceSuppressionSemanticsAt
        framework.macroscopicCoherenceSuppressionModel :=
  rfl

/--
Grounding identifies the selected model with Zeh's universal linear theory
and represented apparatus-environment situation. It supplies no branch-pair
setup, decoupling calculation, suppression result, or interference result.
-/
def CoherenceSuppressionModelGroundingSetup
    (framework : MeasurementFramework T) : Prop :=
  framework.governs
      framework.universalDynamics framework.totalSystem
        framework.universalRegime ∧
    framework.linearEvolution
      framework.universalDynamics framework.universalRegime ∧
    framework.physicalSystem framework.apparatusSystem ∧
    framework.representedBy
      framework.universalDescription framework.environmentallyCorrelatedState
        framework.universalRegime ∧
    framework.environmentInteractsWith
      framework.environmentalInteraction framework.apparatusSystem
        framework.environmentSystem framework.universalRegime

def toMacroscopicCoherenceSuppressionInterpretation
    (framework : MeasurementFramework T) :
    MacroscopicCoherenceSuppressionInterpretation
      ZehSuppressionTheory ZehSuppressionWorld
        T.State T.Branch T.Interaction T.Regime where
  theoryUsesSuppressionModel := fun theory model =>
    theory = .universalLinearQuantumTheory ∧
      model = framework.macroscopicCoherenceSuppressionModel ∧
      framework.governs
          framework.universalDynamics framework.totalSystem
            framework.universalRegime ∧
        framework.linearEvolution
          framework.universalDynamics framework.universalRegime
  suppressionModelRepresentsWorld := fun model world =>
    world = .selectedMacroscopicMeasurement ∧
      model = framework.macroscopicCoherenceSuppressionModel ∧
      framework.physicalSystem framework.apparatusSystem ∧
        framework.representedBy
          framework.universalDescription
            framework.environmentallyCorrelatedState
              framework.universalRegime ∧
          framework.environmentInteractsWith
            framework.environmentalInteraction framework.apparatusSystem
              framework.environmentSystem framework.universalRegime
  theoryClaim := fun _ model claim =>
    framework.toMacroscopicCoherenceSuppressionContext
      |>.MacroscopicCoherenceSuppressionClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toMacroscopicCoherenceSuppressionContext
      |>.MacroscopicCoherenceSuppressionClaimHoldsAt model claim

theorem environmental_setup_realizes_shared_macroscopic_branch_pair
    (framework : MeasurementFramework T)
    (setup : framework.BranchDecouplingSetup) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.MacroscopicBranchPairSetupAt
        framework.macroscopicCoherenceSuppressionModel := by
  rcases setup with
    ⟨branchesDistinct, firstContained, secondContained, firstPosition,
      secondPosition, positionsDistinct, firstCorrelation,
      secondCorrelation⟩
  exact
    ⟨framework
        |>.macroscopic_coherence_suppression_model_retains_paper_semantics,
      branchesDistinct, firstContained, secondContained,
        ⟨rfl, rfl, firstPosition, secondPosition, positionsDistinct⟩,
        rfl, rfl, rfl, rfl, rfl, firstCorrelation, secondCorrelation⟩

theorem environmental_calculation_realizes_shared_coherence_suppression
    (framework : MeasurementFramework T)
    (calculation : framework.BranchDecouplingCalculation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.CoherenceSuppressionCalculationAt
        framework.macroscopicCoherenceSuppressionModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨branchesDistinct, firstContained, secondContained,
      ⟨_, _, firstAt, secondAt, positionsDistinct⟩,
      mechanismSetup⟩
  rcases mechanismSetup with
    ⟨_, _, _, _, _, firstCorrelation, secondCorrelation⟩
  exact
    (calculation
      ⟨branchesDistinct, firstContained, secondContained, firstAt, secondAt,
        positionsDistinct, firstCorrelation, secondCorrelation⟩).2.1

theorem environmental_calculation_realizes_shared_interference_bridge
    (framework : MeasurementFramework T)
    (calculation : framework.BranchDecouplingCalculation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.InterferenceInterpretationAt
        framework.macroscopicCoherenceSuppressionModel := by
  intro sharedSetup _suppressed
  rcases sharedSetup with
    ⟨branchesDistinct, firstContained, secondContained,
      ⟨_, _, firstAt, secondAt, positionsDistinct⟩,
      mechanismSetup⟩
  rcases mechanismSetup with
    ⟨_, _, _, _, _, firstCorrelation, secondCorrelation⟩
  exact
    (calculation
      ⟨branchesDistinct, firstContained, secondContained, firstAt, secondAt,
        positionsDistinct, firstCorrelation, secondCorrelation⟩).2.2.2.1

theorem environmental_inputs_make_shared_suppression_route_applicable
    (framework : MeasurementFramework T)
    (setup : framework.BranchDecouplingSetup)
    (calculation : framework.BranchDecouplingCalculation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.MacroscopicCoherenceSuppressionRouteApplicableAt
        framework.macroscopicCoherenceSuppressionModel := by
  apply
    framework.toMacroscopicCoherenceSuppressionContext
      |>.setup_calculation_and_bridge_make_suppression_route_applicable
  · exact
      framework.environmental_setup_realizes_shared_macroscopic_branch_pair
        setup
  · exact
      framework.environmental_calculation_realizes_shared_coherence_suppression
        calculation
  · exact
      framework.environmental_calculation_realizes_shared_interference_bridge
        calculation

/--
Zeh's source route includes the dense-spectrum environmental-correlation
argument preceding equation (9), followed by branch-dependent environmental
correlation, decay of the intercomponent matrix element, and branch
noncommunication. Both branches remain present.
-/
def zehCoherenceSuppressionDerivationObtains
    (framework : MeasurementFramework T) :
    ZehCoherenceSuppressionDerivation -> Prop
  | .denseSpectrumEnvironmentalCorrelationMatrixElementDecayAndBranchDecoupling =>
      framework.UniversalCorrelationSetup ∧
        framework.UniversalCorrelationCalculation ∧
          framework.BranchDecouplingSetup ∧
            framework.BranchDecouplingCalculation

/-!
The original environmental source premises realize a source-sensitive
mechanistic explanation without accepting an established suppression result.
This theorem stops at retained, dynamically autonomous branches and does not
infer mixture, branch deletion, collapse, or one actual outcome.
-/
theorem
    environmental_correlation_realizes_source_mechanistic_coherence_suppression_explanation
    (framework : MeasurementFramework T)
    (correlationSetup : framework.UniversalCorrelationSetup)
    (correlationCalculation : framework.UniversalCorrelationCalculation)
    (branchSetup : framework.BranchDecouplingSetup)
    (branchCalculation : framework.BranchDecouplingCalculation) :
    framework.macroscopicCoherenceSuppressionModel
      |>.DirectSourceMechanisticCoherenceSuppressionExplanationAt
        .denseSpectrumEnvironmentalCorrelationMatrixElementDecayAndBranchDecoupling
          framework.zehCoherenceSuppressionDerivationObtains := by
  have route :=
    framework.environmental_inputs_make_shared_suppression_route_applicable
      branchSetup branchCalculation
  have sourceRealized :
      framework.zehCoherenceSuppressionDerivationObtains
        .denseSpectrumEnvironmentalCorrelationMatrixElementDecayAndBranchDecoupling :=
    ⟨correlationSetup, correlationCalculation, branchSetup,
      branchCalculation⟩
  exact
    framework.toMacroscopicCoherenceSuppressionContext
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_coherence_suppression_explanation
        .denseSpectrumEnvironmentalCorrelationMatrixElementDecayAndBranchDecoupling
          framework.zehCoherenceSuppressionDerivationObtains sourceRealized
            route

theorem environmental_decoupling_realizes_shared_coherence_suppression
    (framework : MeasurementFramework T)
    (setup : framework.BranchDecouplingSetup)
    (calculation : framework.BranchDecouplingCalculation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.EstablishedMacroscopicCoherenceSuppressionAt
        framework.macroscopicCoherenceSuppressionModel :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.applicable_route_establishes_macroscopic_coherence_suppression
      (framework.environmental_inputs_make_shared_suppression_route_applicable
        setup calculation)

/--
Zeh 1970, pp. 73-74: equation (9) correlates macroscopically distinct
components with different environmental states; the intercomponent matrix
element becomes negligible, and the pointer branches become dynamically
decoupled and unable to communicate. This adapter preserves that stopping
point without turning pragmatic omission into deletion or outcome selection.
-/
theorem
    environmental_decoupling_exhibits_nonvacuous_shared_macroscopic_coherence_suppression
    (framework : MeasurementFramework T)
    (setup : framework.BranchDecouplingSetup)
    (calculation : framework.BranchDecouplingCalculation) :
    framework.macroscopicCoherenceSuppressionModel
      |>.NonvacuousMacroscopicCoherenceSuppressionAt :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.established_suppression_exhibits_nonvacuous_macroscopic_coherence_suppression
      (framework.environmental_decoupling_realizes_shared_coherence_suppression
        setup calculation)

/--
Zeh's completed environmental-decoupling result realizes the shared
mechanistic explanation of interbranch-coherence suppression. It does not
turn the retained branches into a statistical mixture or select one outcome.
-/
theorem environmental_decoupling_realizes_mechanistic_coherence_explanation
    (framework : MeasurementFramework T)
    (setup : framework.BranchDecouplingSetup)
    (calculation : framework.BranchDecouplingCalculation) :
    framework.macroscopicCoherenceSuppressionModel
      |>.DirectMechanisticCoherenceSuppressionExplanationAt :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.established_suppression_realizes_mechanistic_explanation
      (framework.environmental_decoupling_realizes_shared_coherence_suppression
        setup calculation)

theorem zeh_coherence_suppression_model_inputs_establish_theory_model_grounding
    (framework : MeasurementFramework T)
    (groundingSetup : framework.CoherenceSuppressionModelGroundingSetup)
    (branchSetup : framework.BranchDecouplingSetup) :
    framework.toMacroscopicCoherenceSuppressionContext.TheoryModelGroundingAt
      framework.toMacroscopicCoherenceSuppressionInterpretation
      .universalLinearQuantumTheory .selectedMacroscopicMeasurement
      framework.macroscopicCoherenceSuppressionModel := by
  have theoryUse :
      framework.toMacroscopicCoherenceSuppressionInterpretation
        |>.theoryUsesSuppressionModel
          .universalLinearQuantumTheory
            framework.macroscopicCoherenceSuppressionModel :=
    ⟨rfl, rfl, groundingSetup.1, groundingSetup.2.1⟩
  have represents :
      framework.toMacroscopicCoherenceSuppressionInterpretation
        |>.suppressionModelRepresentsWorld
          framework.macroscopicCoherenceSuppressionModel
            .selectedMacroscopicMeasurement :=
    ⟨rfl, rfl, groundingSetup.2.2.1, groundingSetup.2.2.2.1,
      groundingSetup.2.2.2.2⟩
  apply framework.toMacroscopicCoherenceSuppressionContext
    |>.theory_model_inputs_establish_grounding
      framework.toMacroscopicCoherenceSuppressionInterpretation
  · exact
      framework
        |>.environmental_setup_realizes_shared_macroscopic_branch_pair
          branchSetup
  · exact theoryUse
  · exact represents
  · intro _claim claimHolds
    exact claimHolds
  · intro _claim claimHolds
    exact claimHolds

theorem environmental_decoupling_establishes_grounded_shared_suppression
    (framework : MeasurementFramework T)
    (groundingSetup : framework.CoherenceSuppressionModelGroundingSetup)
    (setup : framework.BranchDecouplingSetup)
    (calculation : framework.BranchDecouplingCalculation) :
    framework.toMacroscopicCoherenceSuppressionContext
      |>.TheoryModelGroundedMacroscopicCoherenceSuppressionAt
        framework.toMacroscopicCoherenceSuppressionInterpretation
        .universalLinearQuantumTheory .selectedMacroscopicMeasurement
      framework.macroscopicCoherenceSuppressionModel :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.established_suppression_and_grounding_establish_grounded_suppression
      framework.toMacroscopicCoherenceSuppressionInterpretation
      .universalLinearQuantumTheory .selectedMacroscopicMeasurement
      framework.macroscopicCoherenceSuppressionModel
      (framework.environmental_decoupling_realizes_shared_coherence_suppression
        setup calculation)
      (framework
        |>.zeh_coherence_suppression_model_inputs_establish_theory_model_grounding
          groundingSetup setup)

theorem grounded_environmental_suppression_transfers_every_shared_claim
    (framework : MeasurementFramework T)
    (grounded :
      framework.toMacroscopicCoherenceSuppressionContext
        |>.TheoryModelGroundedMacroscopicCoherenceSuppressionAt
          framework.toMacroscopicCoherenceSuppressionInterpretation
          .universalLinearQuantumTheory .selectedMacroscopicMeasurement
          framework.macroscopicCoherenceSuppressionModel) :
    ∀ claim : MacroscopicCoherenceSuppressionClaim,
      (framework.toMacroscopicCoherenceSuppressionContext.toTheoryModelContext
        framework.toMacroscopicCoherenceSuppressionInterpretation
        |>.theoryEntails
          (MacroscopicCoherenceSuppressionContext.suppressionTheoryAt
            ZehSuppressionTheory.universalLinearQuantumTheory
            framework.macroscopicCoherenceSuppressionModel)
          claim ()) ∧
        (framework.toMacroscopicCoherenceSuppressionContext.toTheoryModelContext
          framework.toMacroscopicCoherenceSuppressionInterpretation
          |>.trueIn
            (MacroscopicCoherenceSuppressionContext.suppressionWorldAt
              ZehSuppressionWorld.selectedMacroscopicMeasurement
              framework.macroscopicCoherenceSuppressionModel)
            claim ()) :=
  framework.toMacroscopicCoherenceSuppressionContext
    |>.grounded_suppression_transfers_all_shared_claims grounded

namespace Countermodels

structure ReducedNamedMeasurementReadout where
  distinctPointerPositionCount : Nat
  declaredCorrelatedOutputCount : Nat

def ReducedNamedMeasurementReadout.HasNamedLinearMeasurementOutput
    (readout : ReducedNamedMeasurementReadout) : Prop :=
  1 < readout.distinctPointerPositionCount ∧
    readout.declaredCorrelatedOutputCount =
      readout.distinctPointerPositionCount

def twoNamedPointerOutputs : ReducedNamedMeasurementReadout where
  distinctPointerPositionCount := 2
  declaredCorrelatedOutputCount := 2

/-- A named linear-measurement output can hold while equations (2)-(3) are
not retained. Here the alleged measurement coefficient is zero while the
selected delta and conditional coefficient force equation (2) to be one. -/
def wrongNamedLinearMeasurementReadout :
    LinearMeasurementFormulaReadout Bool Bool Bool where
  interaction := false
  initialSystemState := false
  correlatedMeasurementState := true
  firstPointerBranch := false
  secondPointerBranch := true
  initialApparatusIndex := 0
  firstMeasuredIndex := 0
  secondMeasuredIndex := 1
  measurementCoefficientValueAt := fun _ _ _ _ => 0
  conditionalApparatusCoefficientValueAt := fun _ _ _ => 1
  kroneckerDeltaValueAt := fun _ _ => 1
  initialSystemAmplitudeValueAt := fun _ => 1
  correlatedBranchCoefficientValueAt := fun _ _ => 1

theorem named_linear_measurement_does_not_supply_equations_two_and_three :
    twoNamedPointerOutputs.HasNamedLinearMeasurementOutput ∧
      ¬wrongNamedLinearMeasurementReadout.SourceFormulaAt := by
  constructor
  · norm_num [ReducedNamedMeasurementReadout.HasNamedLinearMeasurementOutput,
      twoNamedPointerOutputs]
  · intro formula
    have equationTwo := formula.2.1 0 0 0 0
    norm_num [wrongNamedLinearMeasurementReadout] at equationTwo

structure ReducedDensityMatrixReadout where
  firstDiagonalWeight : Real
  secondDiagonalWeight : Real
  firstOffDiagonalValue : Real
  secondOffDiagonalValue : Real
  firstPreparationAxis : Nat
  secondPreparationAxis : Nat
  selectedOutcomeCount : Nat

def ReducedDensityMatrixReadout.HasPointerDiagonalDensityMatrix
    (readout : ReducedDensityMatrixReadout) : Prop :=
  0 < readout.firstDiagonalWeight ∧
    0 < readout.secondDiagonalWeight ∧
      readout.firstDiagonalWeight + readout.secondDiagonalWeight = 1 ∧
        readout.firstOffDiagonalValue = 0 ∧
          readout.secondOffDiagonalValue = 0

def ReducedDensityMatrixReadout.HasDistinctPreparationEnsembles
    (readout : ReducedDensityMatrixReadout) : Prop :=
  readout.firstPreparationAxis ≠ readout.secondPreparationAxis

def ReducedDensityMatrixReadout.HasSelectedOutcome
    (readout : ReducedDensityMatrixReadout) : Prop :=
  readout.selectedOutcomeCount = 1

noncomputable def halfIdentityWithTwoPreparations :
    ReducedDensityMatrixReadout where
  firstDiagonalWeight := 1 / 2
  secondDiagonalWeight := 1 / 2
  firstOffDiagonalValue := 0
  secondOffDiagonalValue := 0
  firstPreparationAxis := 0
  secondPreparationAxis := 1
  selectedOutcomeCount := 0

theorem diagonal_density_matrix_does_not_select_an_outcome :
    halfIdentityWithTwoPreparations.HasPointerDiagonalDensityMatrix ∧
      halfIdentityWithTwoPreparations.HasDistinctPreparationEnsembles ∧
        ¬halfIdentityWithTwoPreparations.HasSelectedOutcome := by
  norm_num [ReducedDensityMatrixReadout.HasPointerDiagonalDensityMatrix,
    ReducedDensityMatrixReadout.HasDistinctPreparationEnsembles,
    ReducedDensityMatrixReadout.HasSelectedOutcome,
    halfIdentityWithTwoPreparations]

structure ReducedBranchDecouplingReadout where
  firstBranchWeight : Real
  secondBranchWeight : Real
  interbranchMatrixElementMagnitude : Real
  operationalCouplingThreshold : Real
  firstEnvironmentRecordCount : Nat
  secondEnvironmentRecordCount : Nat
  literalCollapseTransitionCount : Nat

def ReducedBranchDecouplingReadout.HasDynamicallyAutonomousBranches
    (readout : ReducedBranchDecouplingReadout) : Prop :=
  0 < readout.firstBranchWeight ∧
    0 < readout.secondBranchWeight ∧
      readout.firstBranchWeight + readout.secondBranchWeight = 1 ∧
        0 ≤ readout.interbranchMatrixElementMagnitude ∧
          readout.interbranchMatrixElementMagnitude <
            readout.operationalCouplingThreshold ∧
          0 < readout.firstEnvironmentRecordCount ∧
            0 < readout.secondEnvironmentRecordCount

def ReducedBranchDecouplingReadout.RetainsFirstBranch
    (readout : ReducedBranchDecouplingReadout) : Prop :=
  0 < readout.firstBranchWeight ∧
    0 < readout.firstEnvironmentRecordCount

def ReducedBranchDecouplingReadout.RetainsSecondBranch
    (readout : ReducedBranchDecouplingReadout) : Prop :=
  0 < readout.secondBranchWeight ∧
    0 < readout.secondEnvironmentRecordCount

def ReducedBranchDecouplingReadout.HasLiteralCollapse
    (readout : ReducedBranchDecouplingReadout) : Prop :=
  0 < readout.literalCollapseTransitionCount

noncomputable def decoupledPointerBranchesWithoutDeletion :
    ReducedBranchDecouplingReadout where
  firstBranchWeight := 1 / 2
  secondBranchWeight := 1 / 2
  interbranchMatrixElementMagnitude := 0
  operationalCouplingThreshold := 1 / 1000
  firstEnvironmentRecordCount := 1
  secondEnvironmentRecordCount := 1
  literalCollapseTransitionCount := 0

theorem dynamical_decoupling_does_not_delete_either_branch :
    decoupledPointerBranchesWithoutDeletion.HasDynamicallyAutonomousBranches ∧
      decoupledPointerBranchesWithoutDeletion.RetainsFirstBranch ∧
        decoupledPointerBranchesWithoutDeletion.RetainsSecondBranch ∧
          ¬decoupledPointerBranchesWithoutDeletion.HasLiteralCollapse := by
  norm_num [ReducedBranchDecouplingReadout.HasDynamicallyAutonomousBranches,
    ReducedBranchDecouplingReadout.RetainsFirstBranch,
    ReducedBranchDecouplingReadout.RetainsSecondBranch,
    ReducedBranchDecouplingReadout.HasLiteralCollapse,
    decoupledPointerBranchesWithoutDeletion]

/-- Actual initial product and final correlated pure states for the equal-weight
boundary control. Their comparison does not construct the physical evolution. -/
noncomputable def initialBoundaryDensity : Operator (Fin 2 × Fin 2) :=
  Matrix.kronecker zeroState zeroState

noncomputable def finalBoundaryDensity : Operator (Fin 2 × Fin 2) := bellPair

theorem boundary_states_have_actual_global_and_reduced_purities :
    IsPure initialBoundaryDensity ∧ IsPure finalBoundaryDensity ∧
      IsDensity (partialTraceRight finalBoundaryDensity) ∧
      EnvironmentalBranchState.purity initialBoundaryDensity = 1 ∧
      EnvironmentalBranchState.purity finalBoundaryDensity = 1 ∧
      EnvironmentalBranchState.purity (partialTraceRight finalBoundaryDensity) = 1 / 2 := by
  have initial : IsPure initialBoundaryDensity := product_isPure zeroState_isPure zeroState_isPure
  have final : IsPure finalBoundaryDensity := bellPair_isPure
  refine ⟨initial, final, partialTraceRight_preserves_density final.1, ?_, ?_, ?_⟩
  · simp [EnvironmentalBranchState.purity, initial.2, initial.1.2]
  · simp [EnvironmentalBranchState.purity, final.2, final.1.2]
  · change EnvironmentalBranchState.purity (partialTraceRight bellPair) = 1 / 2
    rw [bellPair_marginals.1]
    norm_num [EnvironmentalBranchState.purity, maximallyMixedQubit,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def zehDecoupledPureBoundaryReadout :
    MacroscopicCoherenceBoundaryReadout Nat where
  firstBranch := 0
  secondBranch := 1
  firstBranchWeight :=
    decoupledPointerBranchesWithoutDeletion.firstBranchWeight
  secondBranchWeight :=
    decoupledPointerBranchesWithoutDeletion.secondBranchWeight
  interbranchCoherenceMagnitude :=
    decoupledPointerBranchesWithoutDeletion.interbranchMatrixElementMagnitude
  operationalInterferenceThreshold :=
    decoupledPointerBranchesWithoutDeletion.operationalCouplingThreshold
  initialSelectedStatePurity := EnvironmentalBranchState.purity initialBoundaryDensity
  finalSelectedStatePurity := EnvironmentalBranchState.purity finalBoundaryDensity
  reducedPointerPurity := EnvironmentalBranchState.purity (partialTraceRight finalBoundaryDensity)
  statisticalMixtureTransitionCount := 0
  statisticalMixtureResidual := 0
  selectedBranchCount := 0
  selectedBranch := 0
  branchSelectionResidual := 0

theorem zeh_decoupling_realizes_shared_coherence_mixture_and_outcome_boundary :
    zehDecoupledPureBoundaryReadout.HasOperationallySuppressedCoherenceAt ∧
      zehDecoupledPureBoundaryReadout.HasDiagonalReducedPointerDescriptionAt ∧
        zehDecoupledPureBoundaryReadout.HasGloballyPureSelectedStateAt ∧
          ¬zehDecoupledPureBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt ∧
            ¬zehDecoupledPureBoundaryReadout.HasOneActualizedBranchAt := by
  norm_num [MacroscopicCoherenceBoundaryReadout.HasWeightedBranchPairAt,
    MacroscopicCoherenceBoundaryReadout.HasOperationallySuppressedCoherenceAt,
    MacroscopicCoherenceBoundaryReadout.HasDiagonalReducedPointerDescriptionAt,
    MacroscopicCoherenceBoundaryReadout.HasGloballyPureSelectedStateAt,
    MacroscopicCoherenceBoundaryReadout.HasDynamicallyProducedStatisticalMixtureAt,
    MacroscopicCoherenceBoundaryReadout.HasOneActualizedBranchAt,
    zehDecoupledPureBoundaryReadout,
    decoupledPointerBranchesWithoutDeletion,
    boundary_states_have_actual_global_and_reduced_purities.2.2.2.1,
    boundary_states_have_actual_global_and_reduced_purities.2.2.2.2.1,
    boundary_states_have_actual_global_and_reduced_purities.2.2.2.2.2]

structure ReducedRelativeRecordReadout where
  firstPointerPosition : Nat
  secondPointerPosition : Nat
  firstObserverRecord : Nat
  secondObserverRecord : Nat
  firstBranchWeight : Real
  secondBranchWeight : Real
  fundamentalCollapseTransitionCount : Nat

def ReducedRelativeRecordReadout.HasBranchRelativeDefiniteness
    (readout : ReducedRelativeRecordReadout) : Prop :=
  readout.firstPointerPosition ≠ readout.secondPointerPosition ∧
    readout.firstObserverRecord = readout.firstPointerPosition ∧
      readout.secondObserverRecord = readout.secondPointerPosition ∧
        0 < readout.firstBranchWeight ∧
          0 < readout.secondBranchWeight

def ReducedRelativeRecordReadout.HasFundamentalCollapse
    (readout : ReducedRelativeRecordReadout) : Prop :=
  0 < readout.fundamentalCollapseTransitionCount

noncomputable def twoRelativeRecordsWithoutFundamentalCollapse :
    ReducedRelativeRecordReadout where
  firstPointerPosition := 0
  secondPointerPosition := 1
  firstObserverRecord := 0
  secondObserverRecord := 1
  firstBranchWeight := 1 / 2
  secondBranchWeight := 1 / 2
  fundamentalCollapseTransitionCount := 0

theorem branch_relative_definiteness_does_not_supply_fundamental_collapse :
    twoRelativeRecordsWithoutFundamentalCollapse.HasBranchRelativeDefiniteness ∧
      ¬twoRelativeRecordsWithoutFundamentalCollapse.HasFundamentalCollapse := by
  norm_num [ReducedRelativeRecordReadout.HasBranchRelativeDefiniteness,
    ReducedRelativeRecordReadout.HasFundamentalCollapse,
    twoRelativeRecordsWithoutFundamentalCollapse]

theorem the_same_maximally_mixed_density_does_not_identify_x_and_y_preparations :
    OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.HasSameMaximallyMixedDensity ∧
      ¬(OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.positiveXProjector =
        OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.positiveYProjector) := by
  have source :=
    OriginalSpinEnsembleReadout.original_x_and_y_spin_ensembles_share_i_over_two_without_selecting_an_outcome
  exact ⟨source.2.2.1, source.2.2.2.1.2.1⟩

theorem the_original_half_identity_does_not_select_a_pointer_outcome :
    OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.HasSameMaximallyMixedDensity ∧
      ¬(OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.selectedOutcomeCount = 1) := by
  refine
    ⟨OriginalSpinEnsembleReadout.original_x_and_y_spin_ensembles_share_i_over_two_without_selecting_an_outcome.2.2.1,
      ?_⟩
  norm_num [OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations]

noncomputable def identicalAxesWithTheSameDensity :
    OriginalSpinEnsembleReadout :=
  { OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations with
    secondPreparationAxis := .x }

theorem equal_mixed_density_does_not_force_distinct_preparation_axes :
    identicalAxesWithTheSameDensity.HasSameMaximallyMixedDensity ∧
      ¬identicalAxesWithTheSameDensity.HasPhysicallyDistinctPreparations := by
  constructor
  · exact ⟨rfl, rfl⟩
  · simp [OriginalSpinEnsembleReadout.HasPhysicallyDistinctPreparations,
      identicalAxesWithTheSameDensity,
      OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations]

noncomputable def diagonalDensityWithIncorrectXProjector :
    OriginalSpinEnsembleReadout :=
  { OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations with
    positiveXProjector := SpinDensityMatrixReadout.positiveYSpinProjector }

theorem a_diagonal_density_matrix_does_not_supply_the_original_x_spin_projectors :
    diagonalDensityWithIncorrectXProjector.HasSameMaximallyMixedDensity ∧
      ¬diagonalDensityWithIncorrectXProjector.HasPrintedXSpinPreparation := by
  constructor
  · exact ⟨rfl, rfl⟩
  · intro preparation
    have entry := congrArg SpinDensityMatrixReadout.upperRightValue
      preparation.2.1
    have realPart := congrArg Complex.re entry
    norm_num [diagonalDensityWithIncorrectXProjector,
      OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations,
      SpinDensityMatrixReadout.positiveYSpinProjector,
      SpinDensityMatrixReadout.positiveXSpinProjector] at realPart

theorem born_trace_probabilities_do_not_actualize_a_selected_outcome :
    OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.HasEquationEightTraceProbabilities ∧
      ¬(OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.selectedOutcomeCount = 1) := by
  have source :=
    OriginalSpinEnsembleReadout.original_x_and_y_spin_ensembles_share_i_over_two_without_selecting_an_outcome
  exact ⟨source.2.2.2.2.1,
    the_original_half_identity_does_not_select_a_pointer_outcome.2⟩

theorem the_born_trace_formula_does_not_independently_derive_the_measurement_postulate :
    OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.HasEquationEightTraceProbabilities ∧
      ¬(0 < OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations.independentlyDerivedMeasurementPostulateCount) := by
  constructor
  · exact
      OriginalSpinEnsembleReadout.original_x_and_y_spin_ensembles_share_i_over_two_without_selecting_an_outcome.2.2.2.2.1
  · norm_num [OriginalSpinEnsembleReadout.originalOrthogonalSpinPreparations]

theorem a_tiny_absolute_dipole_interaction_can_dominate_the_rotator_level_spacing :
    OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.nearDipoleInteractionValue < 1 ∧
      OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.HasStrongMicroscopicNearCoupling := by
  constructor
  · norm_num [OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison]
  · exact
      OriginalEnvironmentalScaleReadout.original_rotator_spacing_and_dipole_coupling_realize_a_distance_dependent_ratio.2.2.1

theorem strong_nearby_environmental_coupling_does_not_extend_to_every_distance :
    OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.HasStrongMicroscopicNearCoupling ∧
      ¬(1 < OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.farInteractionToSpacingRatioValue) := by
  constructor
  · exact
      OriginalEnvironmentalScaleReadout.original_rotator_spacing_and_dipole_coupling_realize_a_distance_dependent_ratio.2.2.1
  · norm_num [OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison]

theorem strong_microscopic_correlation_does_not_erase_macroscopic_autonomy :
    OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.HasStrongMicroscopicNearCoupling ∧
      ¬(OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison.independentMacroscopicObservableCount = 0) := by
  constructor
  · exact
      OriginalEnvironmentalScaleReadout.original_rotator_spacing_and_dipole_coupling_realize_a_distance_dependent_ratio.2.2.1
  · norm_num [OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison]

noncomputable def denseRotatorWithWeakNearInteraction :
    OriginalEnvironmentalScaleReadout :=
  { OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison with
    nearDistanceValue := 10 ^ 12
    nearDipoleInteractionValue := 1 / (10 ^ 43 : Real)
    nearInteractionToSpacingRatioValue := 1 / 10 }

theorem a_dense_rotator_spectrum_does_not_make_every_dipole_coupling_strong :
    denseRotatorWithWeakNearInteraction.HasPrintedRotatorLevelSpacing ∧
      ¬denseRotatorWithWeakNearInteraction.HasStrongMicroscopicNearCoupling := by
  norm_num [OriginalEnvironmentalScaleReadout.HasPrintedRotatorLevelSpacing,
    OriginalEnvironmentalScaleReadout.HasStrongMicroscopicNearCoupling,
    denseRotatorWithWeakNearInteraction,
    OriginalEnvironmentalScaleReadout.originalDipoleAndRotatorScaleComparison]

theorem global_purity_does_not_imply_purity_of_the_reduced_branch_state :
    OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.globalPurityValue = 1 ∧
      ¬(OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.reducedPurityValue = 1) := by
  have actual := EnvironmentalBranchState.actual_orthogonal_record_purities
  exact ⟨actual.2.2.1, by
    change ¬(EnvironmentalBranchState.purity
      EnvironmentalBranchState.orthogonalRecords.reducedDensity = 1)
    rw [actual.2.2.2]
    norm_num⟩

theorem a_mixed_reduced_state_need_not_be_exactly_diagonal :
    (IsPure EnvironmentalBranchState.partiallyOverlappingRecords.globalDensity ∧
      IsDensity EnvironmentalBranchState.partiallyOverlappingRecords.reducedDensity ∧
      EnvironmentalBranchState.purity
        EnvironmentalBranchState.partiallyOverlappingRecords.reducedDensity < 1) ∧
      ¬(EnvironmentalBranchState.partiallyOverlappingRecords.reducedDensity 0 1 = 0) := by
  have actual := EnvironmentalBranchState.actual_partial_records_are_mixed_with_coherence
  refine ⟨⟨actual.1, actual.2.1, actual.2.2.2.1⟩, ?_⟩
  rw [actual.2.2.2.2]
  norm_num

theorem two_populated_branches_do_not_supply_environmental_distinguishability :
    (EnvironmentalBranchState.identicalRecords.Normalized ∧
      0 < EnvironmentalBranchState.identicalRecords.weight 0 ∧
      0 < EnvironmentalBranchState.identicalRecords.weight 1) ∧
      ¬(EnvironmentalBranchState.purity
        EnvironmentalBranchState.identicalRecords.reducedDensity < 1) := by
  have actual := EnvironmentalBranchState.two_populated_branches_need_not_reduce_purity
  exact ⟨⟨actual.1, actual.2.1, actual.2.2.1⟩, by rw [actual.2.2.2]; exact lt_irrefl _⟩

theorem unequal_environment_vectors_do_not_supply_environmental_distinguishability :
    (EnvironmentalBranchState.phaseEquivalentRecords.Normalized ∧
      EnvironmentalBranchState.phaseEquivalentRecords.environmentRecord 0 ≠
        EnvironmentalBranchState.phaseEquivalentRecords.environmentRecord 1) ∧
      ¬(EnvironmentalBranchState.purity
        EnvironmentalBranchState.phaseEquivalentRecords.reducedDensity < 1) := by
  have actual := EnvironmentalBranchState.different_record_vectors_need_not_reduce_purity
  exact ⟨⟨actual.1, actual.2.1⟩, by rw [actual.2.2]; exact lt_irrefl _⟩

theorem a_locally_mixed_reduced_state_does_not_delete_a_global_branch :
    OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.HasGloballyPureButLocallyMixedState ∧
      ¬(0 < OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.collapsedBranchCount) := by
  constructor
  · exact
      OriginalBranchDynamicsReadout.retained_chiral_branches_are_globally_pure_operationally_decoupled_and_uncollapsed.2.1
  · norm_num [OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics]

theorem operational_branch_decoupling_does_not_require_zero_interbranch_coupling :
    OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.HasDecreasingOperationalInterbranchCoupling ∧
      ¬(OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.lateInterbranchCouplingValue = 0) := by
  constructor
  · exact
      OriginalBranchDynamicsReadout.retained_chiral_branches_are_globally_pure_operationally_decoupled_and_uncollapsed.2.2.1
  · norm_num [OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics]

theorem retaining_two_branches_does_not_make_their_born_weights_equal :
    OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.HasTwoRetainedWeightedBranches ∧
      ¬(OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.firstBranchWeightValue =
        OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.secondBranchWeightValue) := by
  constructor
  · exact
      OriginalBranchDynamicsReadout.retained_chiral_branches_are_globally_pure_operationally_decoupled_and_uncollapsed.1
  · norm_num [OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics,
      OriginalBranchDynamicsReadout.firstBranchWeightValue,
      OriginalBranchDynamicsReadout.secondBranchWeightValue,
      OriginalBranchDynamicsReadout.toEnvironmentalBranchState,
      EnvironmentalBranchState.weight, EnvironmentalBranchState.weightedRecords]

theorem slow_sugar_tunneling_does_not_imply_slow_ammonia_tunneling :
    OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.universeAgeValue <
        OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.sugarTunnelingTimeValue ∧
      ¬(OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.universeAgeValue <
        OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.ammoniaTunnelingTimeValue) := by
  norm_num [OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics]

theorem no_inverse_branching_estimate_does_not_make_interbranch_coupling_zero :
    OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.inverseBranchingEstimateCount = 0 ∧
      ¬(OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics.lateInterbranchCouplingValue = 0) := by
  norm_num [OriginalBranchDynamicsReadout.originalRetainedChiralBranchDynamics]

theorem epr_anticorrelation_does_not_require_a_superluminal_message :
    OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.HasTwoAnticorrelatedEprBranches ∧
      ¬(0 < OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.superluminalMessageCount) := by
  exact
    ⟨OriginalEprSymmetryReadout.epr_anticorrelation_and_asymmetric_branches_preserve_global_symmetry.1,
      by norm_num [OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState]⟩

theorem an_asymmetric_observed_component_does_not_break_global_symmetry :
    OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.HasSymmetryBreakingObservedComponent ∧
      ¬(OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.globalFirstCoordinate ≠
        OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.globalSecondCoordinate) := by
  constructor
  · exact
      OriginalEprSymmetryReadout.epr_anticorrelation_and_asymmetric_branches_preserve_global_symmetry.2.1
  · norm_num [OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState]

theorem an_invariant_global_sum_does_not_make_each_observed_component_invariant :
    OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.HasSymmetryInvariantGlobalSum ∧
      ¬(OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.observedComponentFirstCoordinate =
        OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState.observedComponentSecondCoordinate) := by
  constructor
  · exact
      OriginalEprSymmetryReadout.epr_anticorrelation_and_asymmetric_branches_preserve_global_symmetry.2.2
  · norm_num [OriginalEprSymmetryReadout.originalEprBranchesAndInvariantUniversalState]

end Countermodels

end MeasurementFramework

end PhysicsLogic.Papers.Zeh1970
