import PhysicsLogic.Framework.LinearStateReplicationObstruction
import PhysicsLogic.Paradigm.CausalLocality
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Dieks 1982

This module parses D. Dieks's *Communication by EPR Devices*. It keeps
separate the standard repeated-experiment commutativity route, Herbert's
single-run multiplier proposal, the proposal's naive distinguishable-output
prediction, the linear multiplier calculation, the actual output statistics,
and the final causal assessment.

Spin algebra, EPR preparation, operator commutativity, and linear evolution
remain explicit source hypotheses. The selected z-state amplitudes, coherent
multiplier branches, orthogonal half-split occupation sector, Born-rule
relations, and exact outcome probabilities are retained as paper-local
physical values. Lean checks how those inputs rule out the proposed signal
and realize the shared linear state-replication obstruction.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dieks1982

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uPair uParticle uState uMultiplier uMachineState uBurst
  uChoice uPattern uRegime

inductive DieksTheory where
  | linearQuantumMechanics

inductive DieksWorld where
  | selectedEPRExperiment

/-- Source-native derivation selected from the spin-multiplier argument. -/
inductive DieksReplicationDerivation where
  | multiplierLinearityAndRequiredBurstMismatch
deriving DecidableEq, Repr

/-- A joint multiplier-record and two-channel occupation basis state. -/
structure MultiplierOccupationBasisState where
  machineRecordValue : Nat
  plusOccupationValue : Nat
  minusOccupationValue : Nat
deriving DecidableEq, Repr

/-- The amplitudes, occupation sectors, and probabilities printed on p. 272. -/
structure LinearMultiplierOccupationReadout where
  burstParticleCountValue : Nat
  allPlusOccupationValue : Nat
  allPlusOppositeOccupationValue : Nat
  allMinusOppositeOccupationValue : Nat
  allMinusOccupationValue : Nat
  halfSplitOccupationValue : Nat
  halfSplitOppositeOccupationValue : Nat
  selectedZRelativeSignValue : Real
  inputPlusAmplitudeValue : Real
  inputMinusAmplitudeValue : Real
  plusBranchAmplitudeValue : Real
  minusBranchAmplitudeValue : Real
  halfSplitAmplitudeValue : Real
  allPlusProbabilityValue : Real
  allMinusProbabilityValue : Real
  halfSplitProbabilityValue : Real
  allPlusMachineRecordValue : Nat
  allMinusMachineRecordValue : Nat
  halfSplitMachineRecordValue : Nat
  actualAllPlusSectorAmplitudeValue : Real
  actualAllMinusSectorAmplitudeValue : Real
  actualHalfSplitSectorAmplitudeValue : Real
  jointBranchCoherenceValue : Real

namespace LinearMultiplierOccupationReadout

def allPlusBasisState
    (readout : LinearMultiplierOccupationReadout) :
    MultiplierOccupationBasisState where
  machineRecordValue := readout.allPlusMachineRecordValue
  plusOccupationValue := readout.allPlusOccupationValue
  minusOccupationValue := readout.allPlusOppositeOccupationValue

def allMinusBasisState
    (readout : LinearMultiplierOccupationReadout) :
    MultiplierOccupationBasisState where
  machineRecordValue := readout.allMinusMachineRecordValue
  plusOccupationValue := readout.allMinusOppositeOccupationValue
  minusOccupationValue := readout.allMinusOccupationValue

def halfSplitBasisState
    (readout : LinearMultiplierOccupationReadout) :
    MultiplierOccupationBasisState where
  machineRecordValue := readout.halfSplitMachineRecordValue
  plusOccupationValue := readout.halfSplitOccupationValue
  minusOccupationValue := readout.halfSplitOppositeOccupationValue

/-- Different occupation numbers define orthogonal Fock sectors regardless
of whether the multiplier records themselves are distinguishable. -/
def OccupationBasisOrthogonalAt
    (first second : MultiplierOccupationBasisState) : Prop :=
  first.plusOccupationValue ≠ second.plusOccupationValue ∨
    first.minusOccupationValue ≠ second.minusOccupationValue

/-- The selected pure joint state has the source branch coordinates and its
off-diagonal coherence equals their signed product. -/
def CoherentBranchSuperpositionAt
    (readout : LinearMultiplierOccupationReadout) : Prop :=
  readout.actualAllPlusSectorAmplitudeValue =
      readout.plusBranchAmplitudeValue ∧
    readout.actualAllMinusSectorAmplitudeValue =
        readout.minusBranchAmplitudeValue ∧
      readout.actualHalfSplitSectorAmplitudeValue =
          readout.halfSplitAmplitudeValue ∧
        readout.jointBranchCoherenceValue =
          readout.actualAllPlusSectorAmplitudeValue *
            readout.actualAllMinusSectorAmplitudeValue

def OccupationSectorOrthogonalityAt
    (readout : LinearMultiplierOccupationReadout) : Prop :=
  OccupationBasisOrthogonalAt
      readout.halfSplitBasisState readout.allPlusBasisState ∧
    OccupationBasisOrthogonalAt
      readout.halfSplitBasisState readout.allMinusBasisState

def OccupationDomainAt (readout : LinearMultiplierOccupationReadout) : Prop :=
  0 < readout.burstParticleCountValue ∧
    readout.burstParticleCountValue = 2 * readout.halfSplitOccupationValue ∧
      0 < readout.halfSplitOccupationValue ∧
        readout.halfSplitOccupationValue < readout.burstParticleCountValue ∧
          readout.halfSplitOppositeOccupationValue =
              readout.halfSplitOccupationValue ∧
            readout.allPlusOccupationValue = readout.burstParticleCountValue ∧
              readout.allPlusOppositeOccupationValue = 0 ∧
                readout.allMinusOppositeOccupationValue = 0 ∧
                  readout.allMinusOccupationValue =
                    readout.burstParticleCountValue

/-- The selected z eigenstate has the printed x-basis coefficients. -/
def InputZStateSuperpositionFormulaAt
    (readout : LinearMultiplierOccupationReadout) : Prop :=
  (readout.selectedZRelativeSignValue = 1 ∨
      readout.selectedZRelativeSignValue = -1) ∧
    readout.inputPlusAmplitudeValue = Real.sqrt 2 / 2 ∧
      readout.inputMinusAmplitudeValue =
        readout.selectedZRelativeSignValue * (Real.sqrt 2 / 2)

/-- Linearity preserves the two input amplitudes in the coherent output. -/
def MultiplierBranchLinearityFormulaAt
    (readout : LinearMultiplierOccupationReadout) : Prop :=
  readout.plusBranchAmplitudeValue = readout.inputPlusAmplitudeValue ∧
    readout.minusBranchAmplitudeValue = readout.inputMinusAmplitudeValue ∧
      readout.CoherentBranchSuperpositionAt

def HalfSplitOccupationOrthogonalityAt
    (readout : LinearMultiplierOccupationReadout) : Prop :=
  readout.OccupationSectorOrthogonalityAt ∧
    readout.halfSplitAmplitudeValue = 0

def BornProbabilityFromBranchAmplitudesAt
    (readout : LinearMultiplierOccupationReadout) : Prop :=
  readout.allPlusProbabilityValue = readout.plusBranchAmplitudeValue ^ 2 ∧
    readout.allMinusProbabilityValue = readout.minusBranchAmplitudeValue ^ 2 ∧
      readout.halfSplitProbabilityValue = readout.halfSplitAmplitudeValue ^ 2

def NormalizedOccupationProbabilityAssignmentAt
    (readout : LinearMultiplierOccupationReadout) : Prop :=
  0 ≤ readout.allPlusProbabilityValue ∧
    0 ≤ readout.allMinusProbabilityValue ∧
      0 ≤ readout.halfSplitProbabilityValue ∧
        readout.allPlusProbabilityValue + readout.allMinusProbabilityValue +
            readout.halfSplitProbabilityValue = 1

def OutcomeProbabilitiesAt
    (readout : LinearMultiplierOccupationReadout) : Prop :=
  readout.allPlusProbabilityValue = 1 / 2 ∧
    readout.allMinusProbabilityValue = 1 / 2 ∧
      readout.halfSplitProbabilityValue = 0 ∧
        readout.allPlusProbabilityValue + readout.allMinusProbabilityValue +
            readout.halfSplitProbabilityValue = 1

/-- The original `z`-state amplitudes, coherent linear branches,
orthogonality of the half-split occupation sector, and Born rule fix all
three actual outcome probabilities; they are not additional assumptions. -/
theorem linear_branches_orthogonality_and_born_rule_determine_outcomes
    (readout : LinearMultiplierOccupationReadout)
    (input : readout.InputZStateSuperpositionFormulaAt)
    (linearity : readout.MultiplierBranchLinearityFormulaAt)
    (orthogonality : readout.HalfSplitOccupationOrthogonalityAt)
    (bornRule : readout.BornProbabilityFromBranchAmplitudesAt) :
    readout.OutcomeProbabilitiesAt := by
  have squareRootSquare : Real.sqrt (2 : Real) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have plusProbability : readout.allPlusProbabilityValue = 1 / 2 := by
    rw [bornRule.1, linearity.1, input.2.1]
    nlinarith
  have minusProbability : readout.allMinusProbabilityValue = 1 / 2 := by
    rw [bornRule.2.1, linearity.2.1, input.2.2]
    rcases input.1 with positiveSign | negativeSign
    · rw [positiveSign]
      nlinarith
    · rw [negativeSign]
      nlinarith
  have halfSplitProbability : readout.halfSplitProbabilityValue = 0 := by
    rw [bornRule.2.2, orthogonality.2]
    norm_num
  refine ⟨plusProbability, minusProbability, halfSplitProbability, ?_⟩
  rw [plusProbability, minusProbability, halfSplitProbability]
  norm_num

def SourceFormulaAt (readout : LinearMultiplierOccupationReadout) : Prop :=
  readout.OccupationDomainAt ∧
    readout.InputZStateSuperpositionFormulaAt ∧
      readout.MultiplierBranchLinearityFormulaAt ∧
        readout.HalfSplitOccupationOrthogonalityAt ∧
          readout.BornProbabilityFromBranchAmplitudesAt ∧
            readout.OutcomeProbabilitiesAt

namespace Countermodels

noncomputable def coherentBranchesWithoutBornProbabilities :
    LinearMultiplierOccupationReadout where
  burstParticleCountValue := 2
  allPlusOccupationValue := 2
  allPlusOppositeOccupationValue := 0
  allMinusOppositeOccupationValue := 0
  allMinusOccupationValue := 2
  halfSplitOccupationValue := 1
  halfSplitOppositeOccupationValue := 1
  selectedZRelativeSignValue := 1
  inputPlusAmplitudeValue := Real.sqrt 2 / 2
  inputMinusAmplitudeValue := Real.sqrt 2 / 2
  plusBranchAmplitudeValue := Real.sqrt 2 / 2
  minusBranchAmplitudeValue := Real.sqrt 2 / 2
  halfSplitAmplitudeValue := 0
  allPlusProbabilityValue := 1
  allMinusProbabilityValue := 0
  halfSplitProbabilityValue := 0
  allPlusMachineRecordValue := 0
  allMinusMachineRecordValue := 1
  halfSplitMachineRecordValue := 2
  actualAllPlusSectorAmplitudeValue := Real.sqrt 2 / 2
  actualAllMinusSectorAmplitudeValue := Real.sqrt 2 / 2
  actualHalfSplitSectorAmplitudeValue := 0
  jointBranchCoherenceValue := 1 / 2

/-- Correct occupations, signed input amplitudes, coherent branches, and a
vanishing half-split amplitude do not fix probabilities without Born's rule. -/
theorem coherent_orthogonal_branches_do_not_determine_probabilities_without_born_rule :
    coherentBranchesWithoutBornProbabilities.OccupationDomainAt ∧
      InputZStateSuperpositionFormulaAt
          coherentBranchesWithoutBornProbabilities ∧
        MultiplierBranchLinearityFormulaAt
            coherentBranchesWithoutBornProbabilities ∧
          HalfSplitOccupationOrthogonalityAt
              coherentBranchesWithoutBornProbabilities ∧
            NormalizedOccupationProbabilityAssignmentAt
                coherentBranchesWithoutBornProbabilities ∧
              ¬BornProbabilityFromBranchAmplitudesAt
                  coherentBranchesWithoutBornProbabilities ∧
                ¬OutcomeProbabilitiesAt
                  coherentBranchesWithoutBornProbabilities := by
  have squareRootSquare : Real.sqrt (2 : Real) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  dsimp [coherentBranchesWithoutBornProbabilities,
    OccupationDomainAt, InputZStateSuperpositionFormulaAt,
    MultiplierBranchLinearityFormulaAt,
    CoherentBranchSuperpositionAt,
    HalfSplitOccupationOrthogonalityAt,
    OccupationSectorOrthogonalityAt, OccupationBasisOrthogonalAt,
    halfSplitBasisState, allPlusBasisState, allMinusBasisState,
    NormalizedOccupationProbabilityAssignmentAt,
    BornProbabilityFromBranchAmplitudesAt, OutcomeProbabilitiesAt]
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    nlinarith [squareRootSquare]
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · intro born
    nlinarith [born.1]
  · norm_num

noncomputable def namedBranchWithoutPrintedAmplitudes :
    LinearMultiplierOccupationReadout where
  burstParticleCountValue := 2
  allPlusOccupationValue := 2
  allPlusOppositeOccupationValue := 0
  allMinusOppositeOccupationValue := 0
  allMinusOccupationValue := 2
  halfSplitOccupationValue := 1
  halfSplitOppositeOccupationValue := 1
  selectedZRelativeSignValue := 1
  inputPlusAmplitudeValue := 3 / 5
  inputMinusAmplitudeValue := 4 / 5
  plusBranchAmplitudeValue := 3 / 5
  minusBranchAmplitudeValue := 4 / 5
  halfSplitAmplitudeValue := 0
  allPlusProbabilityValue := 1 / 2
  allMinusProbabilityValue := 1 / 2
  halfSplitProbabilityValue := 0
  allPlusMachineRecordValue := 0
  allMinusMachineRecordValue := 1
  halfSplitMachineRecordValue := 2
  actualAllPlusSectorAmplitudeValue := 3 / 5
  actualAllMinusSectorAmplitudeValue := 4 / 5
  actualHalfSplitSectorAmplitudeValue := 0
  jointBranchCoherenceValue := 12 / 25

def NamedCoherentLinearBurstAt
    (readout : LinearMultiplierOccupationReadout) : Prop :=
  readout.OccupationDomainAt ∧
    readout.CoherentBranchSuperpositionAt

theorem named_linear_burst_does_not_supply_printed_amplitudes :
    NamedCoherentLinearBurstAt namedBranchWithoutPrintedAmplitudes ∧
      ¬namedBranchWithoutPrintedAmplitudes.SourceFormulaAt := by
  constructor
  · norm_num [NamedCoherentLinearBurstAt, OccupationDomainAt,
      CoherentBranchSuperpositionAt, namedBranchWithoutPrintedAmplitudes]
  · intro formula
    have printed := formula.2.1.2.1
    change (3 / 5 : Real) = Real.sqrt 2 / 2 at printed
    have squareRootSquare : Real.sqrt (2 : Real) ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    nlinarith

noncomputable def probabilitiesWithoutCoherentBranch :
    LinearMultiplierOccupationReadout where
  burstParticleCountValue := 2
  allPlusOccupationValue := 2
  allPlusOppositeOccupationValue := 0
  allMinusOppositeOccupationValue := 0
  allMinusOccupationValue := 2
  halfSplitOccupationValue := 1
  halfSplitOppositeOccupationValue := 1
  selectedZRelativeSignValue := 1
  inputPlusAmplitudeValue := Real.sqrt 2 / 2
  inputMinusAmplitudeValue := Real.sqrt 2 / 2
  plusBranchAmplitudeValue := Real.sqrt 2 / 2
  minusBranchAmplitudeValue := Real.sqrt 2 / 2
  halfSplitAmplitudeValue := 0
  allPlusProbabilityValue := 1 / 2
  allMinusProbabilityValue := 1 / 2
  halfSplitProbabilityValue := 0
  allPlusMachineRecordValue := 0
  allMinusMachineRecordValue := 1
  halfSplitMachineRecordValue := 2
  actualAllPlusSectorAmplitudeValue := Real.sqrt 2 / 2
  actualAllMinusSectorAmplitudeValue := Real.sqrt 2 / 2
  actualHalfSplitSectorAmplitudeValue := 0
  jointBranchCoherenceValue := 0

theorem outcome_probabilities_do_not_reconstruct_coherent_multiplier_branch :
    probabilitiesWithoutCoherentBranch.OutcomeProbabilitiesAt ∧
      ¬probabilitiesWithoutCoherentBranch.MultiplierBranchLinearityFormulaAt := by
  constructor
  · norm_num [OutcomeProbabilitiesAt, probabilitiesWithoutCoherentBranch]
  · intro linearity
    have coherence := linearity.2.2.2.2.2
    change (0 : Real) =
      (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) at coherence
    have squareRootSquare : Real.sqrt (2 : Real) ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    nlinarith

noncomputable def physicalCoherentMultiplierReadout :
    LinearMultiplierOccupationReadout :=
  { coherentBranchesWithoutBornProbabilities with
      allPlusProbabilityValue := 1 / 2
      allMinusProbabilityValue := 1 / 2 }

noncomputable def coherentMultiplierWithEqualMachineRecords :
    LinearMultiplierOccupationReadout :=
  { physicalCoherentMultiplierReadout with
      allMinusMachineRecordValue := 0 }

noncomputable def coherentMultiplierWithNegativeRelativePhase :
    LinearMultiplierOccupationReadout :=
  { physicalCoherentMultiplierReadout with
      selectedZRelativeSignValue := -1
      inputMinusAmplitudeValue := -(Real.sqrt 2 / 2)
      minusBranchAmplitudeValue := -(Real.sqrt 2 / 2)
      actualAllMinusSectorAmplitudeValue := -(Real.sqrt 2 / 2)
      jointBranchCoherenceValue := -1 / 2 }

noncomputable def halfSplitAliasedWithAllPlusOccupation :
    LinearMultiplierOccupationReadout :=
  { physicalCoherentMultiplierReadout with
      halfSplitOccupationValue := 2
      halfSplitOppositeOccupationValue := 0 }

theorem physical_coherent_multiplier_has_nonzero_joint_branch_interference :
    physicalCoherentMultiplierReadout.SourceFormulaAt ∧
      physicalCoherentMultiplierReadout.allPlusMachineRecordValue ≠
          physicalCoherentMultiplierReadout.allMinusMachineRecordValue ∧
        physicalCoherentMultiplierReadout.OccupationSectorOrthogonalityAt ∧
          physicalCoherentMultiplierReadout.jointBranchCoherenceValue = 1 / 2 := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [rootSquare]
  norm_num [SourceFormulaAt, OccupationDomainAt,
    InputZStateSuperpositionFormulaAt, MultiplierBranchLinearityFormulaAt,
    CoherentBranchSuperpositionAt, HalfSplitOccupationOrthogonalityAt,
    OccupationSectorOrthogonalityAt, OccupationBasisOrthogonalAt,
    halfSplitBasisState, allPlusBasisState, allMinusBasisState,
    BornProbabilityFromBranchAmplitudesAt, OutcomeProbabilitiesAt,
    physicalCoherentMultiplierReadout,
    coherentBranchesWithoutBornProbabilities, rootSquare, rootProduct]

theorem occupation_orthogonality_does_not_require_distinguishable_machine_records :
    coherentMultiplierWithEqualMachineRecords.SourceFormulaAt ∧
      coherentMultiplierWithEqualMachineRecords.allPlusMachineRecordValue =
          coherentMultiplierWithEqualMachineRecords.allMinusMachineRecordValue ∧
        coherentMultiplierWithEqualMachineRecords.OccupationSectorOrthogonalityAt := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [rootSquare]
  norm_num [SourceFormulaAt, OccupationDomainAt,
    InputZStateSuperpositionFormulaAt, MultiplierBranchLinearityFormulaAt,
    CoherentBranchSuperpositionAt, HalfSplitOccupationOrthogonalityAt,
    OccupationSectorOrthogonalityAt, OccupationBasisOrthogonalAt,
    halfSplitBasisState, allPlusBasisState, allMinusBasisState,
    BornProbabilityFromBranchAmplitudesAt, OutcomeProbabilitiesAt,
    coherentMultiplierWithEqualMachineRecords,
    physicalCoherentMultiplierReadout,
    coherentBranchesWithoutBornProbabilities, rootSquare, rootProduct]

theorem opposite_signed_bursts_share_probabilities_but_not_joint_phase :
    physicalCoherentMultiplierReadout.SourceFormulaAt ∧
      coherentMultiplierWithNegativeRelativePhase.SourceFormulaAt ∧
        physicalCoherentMultiplierReadout.OutcomeProbabilitiesAt ∧
          coherentMultiplierWithNegativeRelativePhase.OutcomeProbabilitiesAt ∧
            physicalCoherentMultiplierReadout.jointBranchCoherenceValue = 1 / 2 ∧
              coherentMultiplierWithNegativeRelativePhase.jointBranchCoherenceValue =
                -1 / 2 ∧
                physicalCoherentMultiplierReadout.jointBranchCoherenceValue ≠
                  coherentMultiplierWithNegativeRelativePhase.jointBranchCoherenceValue := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [rootSquare]
  norm_num [SourceFormulaAt, OccupationDomainAt,
    InputZStateSuperpositionFormulaAt, MultiplierBranchLinearityFormulaAt,
    CoherentBranchSuperpositionAt, HalfSplitOccupationOrthogonalityAt,
    OccupationSectorOrthogonalityAt, OccupationBasisOrthogonalAt,
    halfSplitBasisState, allPlusBasisState, allMinusBasisState,
    BornProbabilityFromBranchAmplitudesAt, OutcomeProbabilitiesAt,
    coherentMultiplierWithNegativeRelativePhase,
    physicalCoherentMultiplierReadout,
    coherentBranchesWithoutBornProbabilities, rootSquare, rootProduct]

theorem normalized_statistics_do_not_supply_distinct_occupation_sectors :
    halfSplitAliasedWithAllPlusOccupation.OutcomeProbabilitiesAt ∧
      halfSplitAliasedWithAllPlusOccupation.CoherentBranchSuperpositionAt ∧
        ¬halfSplitAliasedWithAllPlusOccupation.OccupationSectorOrthogonalityAt := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [rootSquare]
  norm_num [OutcomeProbabilitiesAt, CoherentBranchSuperpositionAt,
    OccupationSectorOrthogonalityAt, OccupationBasisOrthogonalAt,
    halfSplitBasisState, allPlusBasisState, allMinusBasisState,
    halfSplitAliasedWithAllPlusOccupation, physicalCoherentMultiplierReadout,
    coherentBranchesWithoutBornProbabilities, rootProduct]

theorem identical_occupation_statistics_do_not_determine_joint_coherence :
    physicalCoherentMultiplierReadout.OutcomeProbabilitiesAt ∧
      probabilitiesWithoutCoherentBranch.OutcomeProbabilitiesAt ∧
        physicalCoherentMultiplierReadout.CoherentBranchSuperpositionAt ∧
          ¬probabilitiesWithoutCoherentBranch.CoherentBranchSuperpositionAt ∧
            physicalCoherentMultiplierReadout.jointBranchCoherenceValue = 1 / 2 ∧
              probabilitiesWithoutCoherentBranch.jointBranchCoherenceValue = 0 := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [rootSquare]
  norm_num [OutcomeProbabilitiesAt, CoherentBranchSuperpositionAt,
    physicalCoherentMultiplierReadout, coherentBranchesWithoutBornProbabilities,
    probabilitiesWithoutCoherentBranch, rootProduct]

end Countermodels

end LinearMultiplierOccupationReadout

structure DieksTypes where
  Description : Type uDescription
  Pair : Type uPair
  Particle : Type uParticle
  State : Type uState
  Multiplier : Type uMultiplier
  MachineState : Type uMachineState
  Burst : Type uBurst
  Choice : Type uChoice
  Pattern : Type uPattern
  Regime : Type uRegime

structure DieksFramework (T : DieksTypes) where
  selectedDescription : T.Description
  singletPair : T.Pair
  firstParticle : T.Particle
  secondParticle : T.Particle
  xPlusState : T.State
  xMinusState : T.State
  selectedZState : T.State
  multiplier : T.Multiplier
  readyMultiplier : T.MachineState
  linearZBurst : T.Burst
  requiredCloneBurst : T.State → T.Burst
  xMeasurementChoice : T.Choice
  zMeasurementChoice : T.Choice
  allPlusPattern : T.Pattern
  allMinusPattern : T.Pattern
  halfSplitPattern : T.Pattern
  selectedRegime : T.Regime
  linearMultiplierOccupationReadout : LinearMultiplierOccupationReadout

  validity : ValidityContext T.Description T.Regime
  pairPreparedAt : T.Pair → T.Regime → Prop
  totalSpinZeroAt : T.Pair → T.Regime → Prop
  particleOfPairAt : T.Particle → T.Pair → T.Regime → Prop
  spacelikeSeparatedAt : T.Particle → T.Particle → T.Regime → Prop
  stateOfParticleAt : T.State → T.Particle → T.Regime → Prop
  statesDistinctAt : T.State → T.State → T.Regime → Prop
  nontrivialSuperpositionAt :
    T.State → T.State → T.State → T.Regime → Prop
  measurementChoiceAvailableAt :
    T.Choice → T.Particle → T.Regime → Prop
  choicesDistinctAt : T.Choice → T.Choice → T.Regime → Prop
  choicePreparesPartnerEigenstateAt :
    T.Choice → T.Particle → T.State → T.Regime → Prop

  multiplierReadyAt :
    T.Multiplier → T.MachineState → T.Regime → Prop
  linearQuantumEvolutionAt : T.Multiplier → T.Regime → Prop
  evolvesToAt :
    T.Multiplier → T.State → T.MachineState → T.Burst →
      T.Regime → Prop
  burstContainsExactCopiesAt : T.Burst → T.State → T.Regime → Prop
  nParticleBurstAt : T.Burst → T.Regime → Prop
  branchSuperpositionBurstAt : T.Burst → T.Regime → Prop
  desiredZCloneBurstAt : T.Burst → T.State → T.Regime → Prop

  spacelikeMeasurementOperatorsCommuteAt :
    T.Choice → T.Choice → T.Regime → Prop
  remoteExpectationValuesIndependentAt :
    T.Particle → T.Choice → T.Choice → T.Regime → Prop
  repeatedExperimentChoiceReadoutAt : T.Particle → T.Regime → Prop

  burstHasPatternAt : T.Burst → T.Pattern → T.Regime → Prop
  patternProbabilityZeroAt : T.Burst → T.Pattern → T.Regime → Prop
  patternHasHalfProbabilityAt : T.Burst → T.Pattern → T.Regime → Prop
  linearMultiplierOccupationReadoutRepresentsAt :
    LinearMultiplierOccupationReadout → T.Burst → T.Pattern → T.Pattern →
      T.Pattern → T.Regime → Prop
  patternsOperationallyDistinguishableAt :
    T.Pattern → T.Pattern → T.Regime → Prop
  remoteChoiceReadoutAt : T.Particle → T.Regime → Prop
  sameRemoteDistributionForChoicesAt :
    T.Particle → T.Choice → T.Choice → T.Regime → Prop
  superluminalCommunicationAt : T.Pair → T.Regime → Prop

  commutativityAloneIncompleteForCausalityAt : T.Description → T.Regime → Prop
  linearEvolutionEssentialForCausalProtectionAt :
    T.Description → T.Regime → Prop

namespace DieksFramework

variable {T : DieksTypes}

/--
The selected operational signalling question in the paper. The relation is
limited to communication from the first member of the selected spacelike EPR
pair to the second; it does not introduce a causal-reachability semantics.
-/
def toSelectedEPRSignallingContext
    (framework : DieksFramework T) :
    PhysicsLogic.Paradigm.CausalLocality.SignallingContext T.Particle where
  spacelike := fun source target =>
    source = framework.firstParticle ∧
      target = framework.secondParticle ∧
        framework.spacelikeSeparatedAt
          framework.firstParticle framework.secondParticle
            framework.selectedRegime
  signalPossible := fun source target =>
    source = framework.firstParticle ∧
      target = framework.secondParticle ∧
        framework.superluminalCommunicationAt
          framework.singletPair framework.selectedRegime

def toLinearStateReplicationContext
    (framework : DieksFramework T) :
    LinearStateReplicationContext
      T.Description T.Particle T.State T.Multiplier T.MachineState T.Burst
        T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.secondParticle
  selectedFirstBasisState := framework.xPlusState
  selectedSecondBasisState := framework.xMinusState
  selectedSuperposedState := framework.selectedZState
  selectedDevice := framework.multiplier
  selectedReadyMachineState := framework.readyMultiplier
  selectedLinearOutput := framework.linearZBurst
  selectedRegime := framework.selectedRegime
  validity := framework.validity
  cloneOutput := framework.requiredCloneBurst
  stateOfAt := framework.stateOfParticleAt
  statesDistinctAt := framework.statesDistinctAt
  nontrivialSuperpositionAt := framework.nontrivialSuperpositionAt
  deviceReadyAt := framework.multiplierReadyAt
  linearEvolutionAt := framework.linearQuantumEvolutionAt
  evolvesToAt := framework.evolvesToAt
  copiesStateAt := framework.burstContainsExactCopiesAt

def sharedReplicationModel
    (framework : DieksFramework T) :
    LinearStateReplicationModel
      T.Description T.Particle T.State T.Multiplier T.MachineState T.Burst
        T.Regime :=
  framework.toLinearStateReplicationContext.selectedModel

theorem linear_replication_model_retains_paper_semantics
    (framework : DieksFramework T) :
    framework.toLinearStateReplicationContext
      |>.SelectedLinearReplicationSemanticsAt
        framework.sharedReplicationModel :=
  rfl

/-- The assumed multiplier copies the two x-spin eigenstates. -/
def XBasisMultiplierSetup
    (framework : DieksFramework T) : Prop :=
  framework.toLinearStateReplicationContext
    |>.SelectedReplicationSetupAt framework.sharedReplicationModel

/-- The displayed z-to-x coefficients and coherent multiplier output. -/
def LinearMultiplierBranchSourceFormulaAt
    (framework : DieksFramework T) : Prop :=
  framework.linearMultiplierOccupationReadoutRepresentsAt
      framework.linearMultiplierOccupationReadout framework.linearZBurst
        framework.allPlusPattern framework.allMinusPattern
          framework.halfSplitPattern framework.selectedRegime ∧
    framework.linearMultiplierOccupationReadout.OccupationDomainAt ∧
      LinearMultiplierOccupationReadout.InputZStateSuperpositionFormulaAt
          framework.linearMultiplierOccupationReadout ∧
        LinearMultiplierOccupationReadout.MultiplierBranchLinearityFormulaAt
          framework.linearMultiplierOccupationReadout

/-- The complete source calculation links coherent branches to occupations. -/
def LinearMultiplierOccupationSourceFormulaAt
    (framework : DieksFramework T) : Prop :=
  framework.linearMultiplierOccupationReadoutRepresentsAt
      framework.linearMultiplierOccupationReadout framework.linearZBurst
        framework.allPlusPattern framework.allMinusPattern
          framework.halfSplitPattern framework.selectedRegime ∧
    framework.linearMultiplierOccupationReadout.SourceFormulaAt

/-- The statistics calculation supplies its genuinely independent physical
inputs: half-split orthogonality and the Born-rule probability assignment. -/
def LinearMultiplierBornRulePremisesAt
    (framework : DieksFramework T) : Prop :=
  framework.linearMultiplierOccupationReadout.HalfSplitOccupationOrthogonalityAt ∧
    framework.linearMultiplierOccupationReadout.BornProbabilityFromBranchAmplitudesAt

/--
The two orthogonal x-spin states and the selected z-spin superposition are
three different state objects.

Primary-source anchor: p. 272, the x-basis multiplier transformations and
the displayed z-to-x superposition.
-/
theorem x_basis_multiplier_setup_uses_pairwise_distinct_states
    (framework : DieksFramework T)
    (setup : framework.XBasisMultiplierSetup) :
    framework.xPlusState ≠ framework.xMinusState ∧
      framework.selectedZState ≠ framework.xPlusState ∧
        framework.selectedZState ≠ framework.xMinusState :=
  setup.2.1

def UnitaryOutputUniqueness
    (framework : DieksFramework T) : Prop :=
  framework.toLinearStateReplicationContext
    |>.SelectedEvolutionOutputUniqueAt framework.sharedReplicationModel

/-- Linearity fixes the z-state output as the two-branch burst `phi`. -/
def ZStateLinearityCalculation
    (framework : DieksFramework T) : Prop :=
  framework.XBasisMultiplierSetup →
    framework.evolvesToAt framework.multiplier framework.selectedZState
        framework.readyMultiplier framework.linearZBurst
          framework.selectedRegime ∧
      framework.branchSuperpositionBurstAt
        framework.linearZBurst framework.selectedRegime ∧
        framework.LinearMultiplierBranchSourceFormulaAt

/-- The multiplier definition instead requires an all-z-copy burst. -/
def RequiredZCloneCalculation
    (framework : DieksFramework T) : Prop :=
  framework.XBasisMultiplierSetup →
    framework.burstContainsExactCopiesAt
        (framework.requiredCloneBurst framework.selectedZState)
          framework.selectedZState framework.selectedRegime ∧
      framework.desiredZCloneBurstAt
        (framework.requiredCloneBurst framework.selectedZState)
          framework.selectedZState framework.selectedRegime

/-- Dieks's explicit conclusion that `phi` is not the required z-copy state. -/
def LinearAndRequiredBurstMismatchCalculation
    (framework : DieksFramework T) : Prop :=
  framework.XBasisMultiplierSetup →
    framework.ZStateLinearityCalculation →
      framework.RequiredZCloneCalculation →
        framework.linearZBurst ≠
          framework.requiredCloneBurst framework.selectedZState

/-- Raw source premises constituting Dieks's multiplier derivation. -/
def DieksReplicationDerivationObtains (framework : DieksFramework T) :
    DieksReplicationDerivation → Prop
  | .multiplierLinearityAndRequiredBurstMismatch =>
      framework.XBasisMultiplierSetup ∧
        framework.UnitaryOutputUniqueness ∧
          framework.ZStateLinearityCalculation ∧
            framework.RequiredZCloneCalculation ∧
              framework.LinearAndRequiredBurstMismatchCalculation

theorem paper_linear_output_realizes_shared_linearity_calculation
    (framework : DieksFramework T)
    (linearCalculation : framework.ZStateLinearityCalculation) :
    framework.toLinearStateReplicationContext
      |>.SuperpositionLinearityCalculationAt
        framework.sharedReplicationModel := by
  intro setup
  exact (linearCalculation setup).1

theorem paper_output_comparison_realizes_shared_mismatch_calculation
    (framework : DieksFramework T)
    (linearCalculation : framework.ZStateLinearityCalculation)
    (requiredCalculation : framework.RequiredZCloneCalculation)
    (mismatchCalculation :
      framework.LinearAndRequiredBurstMismatchCalculation) :
    framework.toLinearStateReplicationContext
      |>.SuperpositionOutputMismatchCalculationAt
        framework.sharedReplicationModel := by
  intro setup
  exact mismatchCalculation setup linearCalculation requiredCalculation

theorem paper_inputs_make_shared_replication_route_applicable
    (framework : DieksFramework T)
    (setup : framework.XBasisMultiplierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.ZStateLinearityCalculation)
    (requiredCalculation : framework.RequiredZCloneCalculation)
    (mismatchCalculation :
      framework.LinearAndRequiredBurstMismatchCalculation) :
    framework.toLinearStateReplicationContext
      |>.LinearReplicationObstructionRouteApplicableAt
        framework.sharedReplicationModel := by
  exact
    framework.toLinearStateReplicationContext
      |>.setup_uniqueness_and_calculations_make_route_applicable
        framework.linear_replication_model_retains_paper_semantics setup unique
        (framework
          |>.paper_linear_output_realizes_shared_linearity_calculation
            linearCalculation)
        (framework
          |>.paper_output_comparison_realizes_shared_mismatch_calculation
            linearCalculation requiredCalculation mismatchCalculation)

/--
The raw multiplier calculation source-sensitively explains arbitrary-state
replication exclusion without a completed obstruction endpoint.
-/
theorem multiplier_source_inputs_realize_structural_replication_obstruction
    (framework : DieksFramework T)
    (setup : framework.XBasisMultiplierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.ZStateLinearityCalculation)
    (requiredCalculation : framework.RequiredZCloneCalculation)
    (mismatchCalculation :
      framework.LinearAndRequiredBurstMismatchCalculation) :
    framework.sharedReplicationModel
      |>.DirectSourceStructuralLinearReplicationObstructionExplanationAt
        .multiplierLinearityAndRequiredBurstMismatch
        framework.DieksReplicationDerivationObtains := by
  have route :=
    framework.paper_inputs_make_shared_replication_route_applicable
      setup unique linearCalculation requiredCalculation mismatchCalculation
  exact
    framework.sharedReplicationModel
      |>.source_derivation_and_technical_route_realize_structural_replication_obstruction
        DieksReplicationDerivation.multiplierLinearityAndRequiredBurstMismatch
        framework.DieksReplicationDerivationObtains
        ⟨setup, unique, linearCalculation, requiredCalculation,
          mismatchCalculation⟩ route.2

theorem arbitrary_spin_state_multiplier_is_excluded
    (framework : DieksFramework T)
    (setup : framework.XBasisMultiplierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.ZStateLinearityCalculation)
    (requiredCalculation : framework.RequiredZCloneCalculation)
    (mismatchCalculation :
      framework.LinearAndRequiredBurstMismatchCalculation) :
    framework.toLinearStateReplicationContext
      |>.EstablishedLinearStateReplicationObstructionAt
        framework.sharedReplicationModel := by
  have linearOutput := (linearCalculation setup).1
  have mismatch :=
    mismatchCalculation setup linearCalculation requiredCalculation
  exact
    framework.toLinearStateReplicationContext
      |>.selected_setup_uniqueness_and_outputs_establish_obstruction
        framework.linear_replication_model_retains_paper_semantics
        setup unique linearOutput mismatch

theorem multiplier_inputs_exclude_arbitrary_state_replication
    (framework : DieksFramework T)
    (setup : framework.XBasisMultiplierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.ZStateLinearityCalculation)
    (requiredCalculation : framework.RequiredZCloneCalculation)
    (mismatchCalculation :
      framework.LinearAndRequiredBurstMismatchCalculation) :
    ¬(framework.toLinearStateReplicationContext
      |>.ArbitraryStateReplicatorAt framework.sharedReplicationModel) :=
  framework.toLinearStateReplicationContext
    |>.established_obstruction_excludes_arbitrary_state_replication
      (framework.arbitrary_spin_state_multiplier_is_excluded
        setup unique linearCalculation requiredCalculation mismatchCalculation)

/--
Physics Letters A p. 272 realizes the direct shared obstruction: the selected
x-spin states are copied, linearity fixes the two-branch state `phi`, the
required all-z-copy burst differs, and the same deterministic multiplier
cannot copy every selected spin state.
-/
theorem multiplier_argument_exhibits_nonvacuous_shared_replication_obstruction
    (framework : DieksFramework T)
    (setup : framework.XBasisMultiplierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.ZStateLinearityCalculation)
    (requiredCalculation : framework.RequiredZCloneCalculation)
    (mismatchCalculation :
      framework.LinearAndRequiredBurstMismatchCalculation) :
    framework.sharedReplicationModel
      |>.NonvacuousLinearStateReplicationObstructionAt :=
  framework.toLinearStateReplicationContext
    |>.established_obstruction_exhibits_nonvacuous_linear_state_replication_obstruction
      (framework.arbitrary_spin_state_multiplier_is_excluded
        setup unique linearCalculation requiredCalculation
          mismatchCalculation)

theorem multiplier_argument_realizes_structural_replication_obstruction
    (framework : DieksFramework T)
    (setup : framework.XBasisMultiplierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.ZStateLinearityCalculation)
    (requiredCalculation : framework.RequiredZCloneCalculation)
    (mismatchCalculation :
      framework.LinearAndRequiredBurstMismatchCalculation) :
    framework.sharedReplicationModel
      |>.DirectStructuralLinearReplicationObstructionExplanationAt :=
  framework.sharedReplicationModel
    |>.nonvacuous_linear_replication_obstruction_realizes_structural_explanation
      (framework
        |>.multiplier_argument_exhibits_nonvacuous_shared_replication_obstruction
          setup unique linearCalculation requiredCalculation
            mismatchCalculation)

theorem established_multiplier_obstruction_realizes_every_shared_claim
    (framework : DieksFramework T)
    (established :
      framework.toLinearStateReplicationContext
        |>.EstablishedLinearStateReplicationObstructionAt
          framework.sharedReplicationModel) :
    ∀ claim,
      framework.toLinearStateReplicationContext.SharedClaimHoldsAt
        framework.sharedReplicationModel claim :=
  framework.toLinearStateReplicationContext
    |>.established_obstruction_realizes_every_shared_claim established

def toLinearStateReplicationInterpretation
    (framework : DieksFramework T) :
    LinearStateReplicationInterpretation
      DieksTheory DieksWorld T.Description T.Particle T.State T.Multiplier
        T.MachineState T.Burst T.Regime where
  theoryUsesLinearReplicationModel := fun theory model =>
    theory = .linearQuantumMechanics ∧
      model = framework.sharedReplicationModel
  linearReplicationModelRepresentsWorld := fun model world =>
    world = .selectedEPRExperiment ∧
      model = framework.sharedReplicationModel
  theoryClaim := fun _ model claim =>
    framework.toLinearStateReplicationContext.SharedClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toLinearStateReplicationContext.SharedClaimHoldsAt model claim

theorem replication_model_inputs_establish_theory_model_grounding
    (framework : DieksFramework T)
    (setup : framework.XBasisMultiplierSetup)
    (unique : framework.UnitaryOutputUniqueness) :
    framework.toLinearStateReplicationContext
      |>.TheoryModelGroundingAt
        framework.toLinearStateReplicationInterpretation
        .linearQuantumMechanics .selectedEPRExperiment
        framework.sharedReplicationModel := by
  let context := framework.toLinearStateReplicationContext
  let interpretation := framework.toLinearStateReplicationInterpretation
  apply
    context.theory_model_inputs_establish_grounding interpretation
  · exact
      ⟨framework.linear_replication_model_retains_paper_semantics,
        setup, unique⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem paper_calculations_establish_grounded_replication_obstruction
    (framework : DieksFramework T)
    (setup : framework.XBasisMultiplierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.ZStateLinearityCalculation)
    (requiredCalculation : framework.RequiredZCloneCalculation)
    (mismatchCalculation :
      framework.LinearAndRequiredBurstMismatchCalculation) :
    framework.toLinearStateReplicationContext
      |>.TheoryModelGroundedLinearStateReplicationObstructionAt
        framework.toLinearStateReplicationInterpretation
        .linearQuantumMechanics .selectedEPRExperiment
        framework.sharedReplicationModel := by
  exact
    framework.toLinearStateReplicationContext
      |>.established_obstruction_and_grounding_establish_grounded_obstruction
        framework.toLinearStateReplicationInterpretation
        (framework.arbitrary_spin_state_multiplier_is_excluded
          setup unique linearCalculation requiredCalculation
            mismatchCalculation)
        (framework.replication_model_inputs_establish_theory_model_grounding
          setup unique)

theorem grounded_replication_obstruction_transfers_every_shared_claim
    (framework : DieksFramework T)
    (grounded :
      framework.toLinearStateReplicationContext
        |>.TheoryModelGroundedLinearStateReplicationObstructionAt
          framework.toLinearStateReplicationInterpretation
          .linearQuantumMechanics .selectedEPRExperiment
          framework.sharedReplicationModel) :
    ∀ claim,
      (framework.toLinearStateReplicationContext
        |>.toTheoryModelContext
          framework.toLinearStateReplicationInterpretation
        |>.theoryEntails
          (LinearStateReplicationContext.replicationTheoryAt
            DieksTheory.linearQuantumMechanics framework.sharedReplicationModel)
          claim ()) ∧
      (framework.toLinearStateReplicationContext
        |>.toTheoryModelContext
          framework.toLinearStateReplicationInterpretation
        |>.trueIn
          (LinearStateReplicationContext.replicationWorldAt
            DieksWorld.selectedEPRExperiment framework.sharedReplicationModel)
          claim ()) :=
  framework.toLinearStateReplicationContext
    |>.grounded_obstruction_transfers_all_claims_to_theory_and_world
      framework.toLinearStateReplicationInterpretation grounded

def RepeatedExperimentSetup
    (framework : DieksFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.selectedRegime ∧
    framework.pairPreparedAt framework.singletPair framework.selectedRegime ∧
      framework.totalSpinZeroAt framework.singletPair framework.selectedRegime ∧
        framework.particleOfPairAt
            framework.firstParticle framework.singletPair
              framework.selectedRegime ∧
          framework.particleOfPairAt
              framework.secondParticle framework.singletPair
                framework.selectedRegime ∧
            framework.spacelikeSeparatedAt
                framework.firstParticle framework.secondParticle
                  framework.selectedRegime ∧
              framework.measurementChoiceAvailableAt
                  framework.xMeasurementChoice framework.firstParticle
                    framework.selectedRegime ∧
                framework.measurementChoiceAvailableAt
                    framework.zMeasurementChoice framework.firstParticle
                      framework.selectedRegime ∧
                  framework.choicesDistinctAt
                    framework.xMeasurementChoice framework.zMeasurementChoice
                      framework.selectedRegime

def SpacelikeCommutativityCalculation
    (framework : DieksFramework T) : Prop :=
  framework.RepeatedExperimentSetup →
    framework.spacelikeMeasurementOperatorsCommuteAt
        framework.xMeasurementChoice framework.zMeasurementChoice
          framework.selectedRegime ∧
      framework.remoteExpectationValuesIndependentAt
        framework.secondParticle framework.xMeasurementChoice
          framework.zMeasurementChoice framework.selectedRegime

def ExpectationIndependencePrecludesRepeatedReadout
    (framework : DieksFramework T) : Prop :=
  framework.remoteExpectationValuesIndependentAt
      framework.secondParticle framework.xMeasurementChoice
        framework.zMeasurementChoice framework.selectedRegime →
    ¬framework.repeatedExperimentChoiceReadoutAt
      framework.secondParticle framework.selectedRegime

def RepeatedSignallingRequiresReadout
    (framework : DieksFramework T) : Prop :=
  framework.superluminalCommunicationAt
      framework.singletPair framework.selectedRegime →
    framework.repeatedExperimentChoiceReadoutAt
      framework.secondParticle framework.selectedRegime

def EstablishedRepeatedExperimentNoSignal
    (framework : DieksFramework T) : Prop :=
  framework.RepeatedExperimentSetup ∧
    framework.spacelikeMeasurementOperatorsCommuteAt
        framework.xMeasurementChoice framework.zMeasurementChoice
          framework.selectedRegime ∧
      framework.remoteExpectationValuesIndependentAt
          framework.secondParticle framework.xMeasurementChoice
            framework.zMeasurementChoice framework.selectedRegime ∧
        ¬framework.repeatedExperimentChoiceReadoutAt
            framework.secondParticle framework.selectedRegime ∧
          ¬framework.superluminalCommunicationAt
            framework.singletPair framework.selectedRegime

private theorem selected_epr_no_signal_realizes_shared_signal_exclusion
    (framework : DieksFramework T)
    (setup : framework.RepeatedExperimentSetup)
    (noSignal :
      ¬framework.superluminalCommunicationAt
        framework.singletPair framework.selectedRegime) :
    framework.toSelectedEPRSignallingContext
      |>.NonvacuousNoSuperluminalSignalling := by
  constructor
  · intro source target _spacelike signal
    rcases signal with ⟨rfl, rfl, communication⟩
    exact noSignal communication
  · exact
      ⟨framework.firstParticle, framework.secondParticle, rfl, rfl,
        setup.2.2.2.2.2.1⟩

theorem commuting_spacelike_observables_block_repeated_experiment_signal
    (framework : DieksFramework T)
    (setup : framework.RepeatedExperimentSetup)
    (calculation : framework.SpacelikeCommutativityCalculation)
    (noReadout : framework.ExpectationIndependencePrecludesRepeatedReadout)
    (signalNeedsReadout : framework.RepeatedSignallingRequiresReadout) :
    framework.EstablishedRepeatedExperimentNoSignal := by
  rcases calculation setup with ⟨commute, independent⟩
  have readoutExcluded := noReadout independent
  have signalExcluded :
      ¬framework.superluminalCommunicationAt
        framework.singletPair framework.selectedRegime := by
    intro signal
    exact readoutExcluded (signalNeedsReadout signal)
  exact
    ⟨setup, commute, independent, readoutExcluded, signalExcluded⟩

theorem repeated_experiment_route_realizes_shared_signal_exclusion
    (framework : DieksFramework T)
    (result : framework.EstablishedRepeatedExperimentNoSignal) :
    framework.toSelectedEPRSignallingContext
      |>.NonvacuousNoSuperluminalSignalling :=
  framework.selected_epr_no_signal_realizes_shared_signal_exclusion
    result.1 result.2.2.2.2

def HerbertMultiplierLocalSetup
    (framework : DieksFramework T) : Prop :=
  framework.XBasisMultiplierSetup ∧
    framework.nParticleBurstAt
        (framework.requiredCloneBurst framework.xPlusState)
          framework.selectedRegime ∧
      framework.nParticleBurstAt
        (framework.requiredCloneBurst framework.xMinusState)
          framework.selectedRegime

def HerbertMultiplierSetup
    (framework : DieksFramework T) : Prop :=
  framework.RepeatedExperimentSetup ∧
    framework.HerbertMultiplierLocalSetup

theorem repeated_setup_and_multiplier_local_setup_yield_multiplier_setup
    (framework : DieksFramework T)
    (repeated : framework.RepeatedExperimentSetup)
    (localSetup : framework.HerbertMultiplierLocalSetup) :
    framework.HerbertMultiplierSetup :=
  ⟨repeated, localSetup⟩

def NaiveXChoicePrediction
    (framework : DieksFramework T) : Prop :=
  framework.HerbertMultiplierSetup →
    framework.burstHasPatternAt
        (framework.requiredCloneBurst framework.xPlusState)
          framework.allPlusPattern framework.selectedRegime ∧
      framework.burstHasPatternAt
        (framework.requiredCloneBurst framework.xMinusState)
          framework.allMinusPattern framework.selectedRegime

/-- The proposal's invalid all-z-copy assumption predicts a half split. -/
def NaiveZChoicePrediction
    (framework : DieksFramework T) : Prop :=
  framework.HerbertMultiplierSetup →
    framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
        framework.sharedReplicationModel →
      framework.burstHasPatternAt
        (framework.requiredCloneBurst framework.selectedZState)
          framework.halfSplitPattern framework.selectedRegime

def NaivePatternsWouldBeDistinguishable
    (framework : DieksFramework T) : Prop :=
  framework.HerbertMultiplierSetup →
    framework.patternsOperationallyDistinguishableAt
        framework.allPlusPattern framework.halfSplitPattern
          framework.selectedRegime ∧
      framework.patternsOperationallyDistinguishableAt
        framework.allMinusPattern framework.halfSplitPattern
          framework.selectedRegime

def ConditionalHerbertSignallingPrediction
    (framework : DieksFramework T) : Prop :=
  framework.HerbertMultiplierSetup →
    framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
        framework.sharedReplicationModel →
      framework.remoteChoiceReadoutAt
          framework.secondParticle framework.selectedRegime ∧
        framework.superluminalCommunicationAt
          framework.singletPair framework.selectedRegime

def EstablishedConditionalHerbertPrediction
    (framework : DieksFramework T) : Prop :=
  framework.HerbertMultiplierSetup ∧
    framework.NaiveXChoicePrediction ∧
      framework.NaiveZChoicePrediction ∧
        framework.NaivePatternsWouldBeDistinguishable ∧
          framework.ConditionalHerbertSignallingPrediction

theorem naive_multiplier_assumptions_retain_conditional_signalling_prediction
    (framework : DieksFramework T)
    (setup : framework.HerbertMultiplierSetup)
    (xPrediction : framework.NaiveXChoicePrediction)
    (zPrediction : framework.NaiveZChoicePrediction)
    (distinguishable : framework.NaivePatternsWouldBeDistinguishable)
    (conditionalSignal : framework.ConditionalHerbertSignallingPrediction) :
    framework.EstablishedConditionalHerbertPrediction :=
  ⟨setup, xPrediction, zPrediction, distinguishable, conditionalSignal⟩

/-- Orthogonality makes the naive half-split sector have probability zero. -/
def LinearBurstStatisticsCalculation
    (framework : DieksFramework T) : Prop :=
  framework.HerbertMultiplierSetup →
    framework.ZStateLinearityCalculation →
      framework.branchSuperpositionBurstAt
          framework.linearZBurst framework.selectedRegime ∧
        framework.patternProbabilityZeroAt
            framework.linearZBurst framework.halfSplitPattern
              framework.selectedRegime ∧
          framework.patternHasHalfProbabilityAt
              framework.linearZBurst framework.allPlusPattern
                framework.selectedRegime ∧
            framework.patternHasHalfProbabilityAt
              framework.linearZBurst framework.allMinusPattern
                framework.selectedRegime ∧
              framework.LinearMultiplierBornRulePremisesAt

theorem linear_statistics_derive_exact_born_outcome_probabilities
    (framework : DieksFramework T)
    (setup : framework.HerbertMultiplierSetup)
    (linearity : framework.ZStateLinearityCalculation)
    (statistics : framework.LinearBurstStatisticsCalculation) :
    framework.linearMultiplierOccupationReadout.OutcomeProbabilitiesAt := by
  obtain ⟨_evolution, _burst, _representation, _occupation,
    inputAmplitudes, linearBranches⟩ := linearity setup.2.1
  obtain ⟨_branch, _zeroSplit, _halfPlus, _halfMinus,
    orthogonality, bornRule⟩ := statistics setup linearity
  exact
    framework.linearMultiplierOccupationReadout
      |>.linear_branches_orthogonality_and_born_rule_determine_outcomes
        inputAmplitudes linearBranches orthogonality bornRule

theorem linear_statistics_and_born_outcomes_retain_printed_multiplier_source_formula
    (framework : DieksFramework T)
    (setup : framework.HerbertMultiplierSetup)
    (linearity : framework.ZStateLinearityCalculation)
    (statistics : framework.LinearBurstStatisticsCalculation)
    (outcomes :
      framework.linearMultiplierOccupationReadout.OutcomeProbabilitiesAt) :
    framework.LinearMultiplierOccupationSourceFormulaAt := by
  obtain ⟨_evolution, _burst, representation, occupation,
    inputAmplitudes, linearBranches⟩ := linearity setup.2.1
  obtain ⟨_branch, _zeroSplit, _halfPlus, _halfMinus,
    orthogonality, bornRule⟩ := statistics setup linearity
  exact
    ⟨representation, occupation, inputAmplitudes, linearBranches,
      orthogonality, bornRule, outcomes⟩

theorem actual_linear_statistics_retain_printed_multiplier_source_formula
    (framework : DieksFramework T)
    (setup : framework.HerbertMultiplierSetup)
    (linearity : framework.ZStateLinearityCalculation)
    (statistics : framework.LinearBurstStatisticsCalculation) :
    framework.LinearMultiplierOccupationSourceFormulaAt := by
  exact
    framework.linear_statistics_and_born_outcomes_retain_printed_multiplier_source_formula
      setup linearity statistics
        (framework.linear_statistics_derive_exact_born_outcome_probabilities
          setup linearity statistics)

def LinearStatisticsGiveSameChoiceDistribution
    (framework : DieksFramework T) : Prop :=
  framework.HerbertMultiplierSetup →
    framework.LinearBurstStatisticsCalculation →
      framework.LinearMultiplierOccupationSourceFormulaAt →
        framework.sameRemoteDistributionForChoicesAt
          framework.secondParticle framework.xMeasurementChoice
            framework.zMeasurementChoice framework.selectedRegime

theorem statistics_and_distribution_rule_yield_same_distribution
    (framework : DieksFramework T)
    (setup : framework.HerbertMultiplierSetup)
    (statistics : framework.LinearBurstStatisticsCalculation)
    (sourceFormula : framework.LinearMultiplierOccupationSourceFormulaAt)
    (sameDistribution :
      framework.LinearStatisticsGiveSameChoiceDistribution) :
    framework.sameRemoteDistributionForChoicesAt
      framework.secondParticle framework.xMeasurementChoice
        framework.zMeasurementChoice framework.selectedRegime :=
  sameDistribution setup statistics sourceFormula

def SameDistributionPrecludesSingleRunReadout
    (framework : DieksFramework T) : Prop :=
  framework.sameRemoteDistributionForChoicesAt
      framework.secondParticle framework.xMeasurementChoice
        framework.zMeasurementChoice framework.selectedRegime →
    ¬framework.remoteChoiceReadoutAt
      framework.secondParticle framework.selectedRegime

def SingleRunSignallingRequiresReadout
    (framework : DieksFramework T) : Prop :=
  framework.superluminalCommunicationAt
      framework.singletPair framework.selectedRegime →
    framework.remoteChoiceReadoutAt
      framework.secondParticle framework.selectedRegime

def EstablishedLinearMultiplierNoSignal
    (framework : DieksFramework T) : Prop :=
  framework.HerbertMultiplierSetup ∧
    framework.branchSuperpositionBurstAt
        framework.linearZBurst framework.selectedRegime ∧
      framework.patternProbabilityZeroAt
          framework.linearZBurst framework.halfSplitPattern
            framework.selectedRegime ∧
        framework.patternHasHalfProbabilityAt
            framework.linearZBurst framework.allPlusPattern
              framework.selectedRegime ∧
          framework.patternHasHalfProbabilityAt
              framework.linearZBurst framework.allMinusPattern
                framework.selectedRegime ∧
            framework.sameRemoteDistributionForChoicesAt
                framework.secondParticle framework.xMeasurementChoice
                  framework.zMeasurementChoice framework.selectedRegime ∧
              ¬framework.remoteChoiceReadoutAt
                  framework.secondParticle framework.selectedRegime ∧
                ¬framework.superluminalCommunicationAt
                  framework.singletPair framework.selectedRegime ∧
                  framework.LinearMultiplierOccupationSourceFormulaAt

theorem linear_statistics_and_same_distribution_yield_single_run_no_signal
    (framework : DieksFramework T)
    (setup : framework.HerbertMultiplierSetup)
    (linearity : framework.ZStateLinearityCalculation)
    (statistics : framework.LinearBurstStatisticsCalculation)
    (sourceFormula : framework.LinearMultiplierOccupationSourceFormulaAt)
    (same :
      framework.sameRemoteDistributionForChoicesAt
        framework.secondParticle framework.xMeasurementChoice
          framework.zMeasurementChoice framework.selectedRegime)
    (noReadout : framework.SameDistributionPrecludesSingleRunReadout)
    (signalNeedsReadout : framework.SingleRunSignallingRequiresReadout) :
    framework.EstablishedLinearMultiplierNoSignal := by
  rcases statistics setup linearity with
    ⟨branchOutput, zeroSplit, halfPlus, halfMinus, _⟩
  have readoutExcluded := noReadout same
  have signalExcluded :
      ¬framework.superluminalCommunicationAt
        framework.singletPair framework.selectedRegime := by
    intro signal
    exact readoutExcluded (signalNeedsReadout signal)
  exact
    ⟨setup, branchOutput, zeroSplit, halfPlus, halfMinus, same,
      readoutExcluded, signalExcluded, sourceFormula⟩

theorem linear_multiplier_statistics_block_single_run_signal
    (framework : DieksFramework T)
    (setup : framework.HerbertMultiplierSetup)
    (linearity : framework.ZStateLinearityCalculation)
    (statistics : framework.LinearBurstStatisticsCalculation)
    (sameDistribution : framework.LinearStatisticsGiveSameChoiceDistribution)
    (noReadout : framework.SameDistributionPrecludesSingleRunReadout)
    (signalNeedsReadout : framework.SingleRunSignallingRequiresReadout) :
    framework.EstablishedLinearMultiplierNoSignal :=
  framework.linear_statistics_and_same_distribution_yield_single_run_no_signal
    setup linearity statistics
      (framework.actual_linear_statistics_retain_printed_multiplier_source_formula
        setup linearity statistics)
      (framework.statistics_and_distribution_rule_yield_same_distribution
        setup statistics
        (framework.actual_linear_statistics_retain_printed_multiplier_source_formula
          setup linearity statistics)
        sameDistribution)
      noReadout signalNeedsReadout

theorem single_run_linearity_route_realizes_shared_signal_exclusion
    (framework : DieksFramework T)
    (result : framework.EstablishedLinearMultiplierNoSignal) :
    framework.toSelectedEPRSignallingContext
      |>.NonvacuousNoSuperluminalSignalling :=
  framework.selected_epr_no_signal_realizes_shared_signal_exclusion
    result.1.1 result.2.2.2.2.2.2.2.1

def CausalRoleAssessment
    (framework : DieksFramework T) : Prop :=
  framework.EstablishedRepeatedExperimentNoSignal →
    framework.EstablishedLinearMultiplierNoSignal →
      framework.commutativityAloneIncompleteForCausalityAt
          framework.selectedDescription framework.selectedRegime ∧
        framework.linearEvolutionEssentialForCausalProtectionAt
          framework.selectedDescription framework.selectedRegime

def EstablishedCausalRoleAssessment
    (framework : DieksFramework T) : Prop :=
  framework.commutativityAloneIncompleteForCausalityAt
      framework.selectedDescription framework.selectedRegime ∧
    framework.linearEvolutionEssentialForCausalProtectionAt
      framework.selectedDescription framework.selectedRegime

theorem repeated_and_single_run_routes_establish_linearitys_causal_role
    (framework : DieksFramework T)
    (repeated : framework.EstablishedRepeatedExperimentNoSignal)
    (singleRun : framework.EstablishedLinearMultiplierNoSignal)
    (assessment : framework.CausalRoleAssessment) :
    framework.EstablishedCausalRoleAssessment :=
  assessment repeated singleRun

def CompletePaperResult
    (framework : DieksFramework T) : Prop :=
  framework.EstablishedRepeatedExperimentNoSignal ∧
    framework.EstablishedConditionalHerbertPrediction ∧
      (framework.toLinearStateReplicationContext
        |>.EstablishedLinearStateReplicationObstructionAt
          framework.sharedReplicationModel) ∧
        framework.EstablishedLinearMultiplierNoSignal ∧
          framework.EstablishedCausalRoleAssessment

theorem complete_logic_from_distinct_commutativity_linearity_and_statistics_routes
    (framework : DieksFramework T)
    (repeated : framework.EstablishedRepeatedExperimentNoSignal)
    (conditionalProposal : framework.EstablishedConditionalHerbertPrediction)
    (replicationObstruction :
      framework.toLinearStateReplicationContext
        |>.EstablishedLinearStateReplicationObstructionAt
          framework.sharedReplicationModel)
    (singleRun : framework.EstablishedLinearMultiplierNoSignal)
    (causalRole : framework.EstablishedCausalRoleAssessment) :
    framework.CompletePaperResult :=
  ⟨repeated, conditionalProposal, replicationObstruction, singleRun,
    causalRole⟩

namespace Countermodels

structure ReducedLinearBurstStatisticsReadout where
  allPlusPatternNumerator : Nat
  allMinusPatternNumerator : Nat
  halfSplitPatternNumerator : Nat
  commonProbabilityDenominator : Nat

def ReducedLinearBurstStatisticsReadout.HasNormalizedLinearBurstStatistics
    (readout : ReducedLinearBurstStatisticsReadout) : Prop :=
  readout.allPlusPatternNumerator = 1 ∧
    readout.allMinusPatternNumerator = 1 ∧
      readout.commonProbabilityDenominator = 2 ∧
        readout.allPlusPatternNumerator +
          readout.allMinusPatternNumerator +
            readout.halfSplitPatternNumerator =
              readout.commonProbabilityDenominator

def ReducedLinearBurstStatisticsReadout.HasNonzeroHalfSplitProbability
    (readout : ReducedLinearBurstStatisticsReadout) : Prop :=
  0 < readout.halfSplitPatternNumerator

def linearBurstWithoutHalfSplit :
    ReducedLinearBurstStatisticsReadout where
  allPlusPatternNumerator := 1
  allMinusPatternNumerator := 1
  halfSplitPatternNumerator := 0
  commonProbabilityDenominator := 2

theorem naive_half_split_is_excluded_by_the_actual_linear_statistics :
    linearBurstWithoutHalfSplit.HasNormalizedLinearBurstStatistics ∧
      ¬linearBurstWithoutHalfSplit.HasNonzeroHalfSplitProbability := by
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.not_lt_zero 0⟩

structure ReducedLinearMultiplierReadout where
  plusBasisReplicationResidual : Nat
  minusBasisReplicationResidual : Nat
  linearSuperpositionCrossAmplitude : Nat
  desiredSuperpositionCrossAmplitude : Nat

def ReducedLinearMultiplierReadout.ReplicatesSelectedBasisStates
    (readout : ReducedLinearMultiplierReadout) : Prop :=
  readout.plusBasisReplicationResidual = 0 ∧
    readout.minusBasisReplicationResidual = 0

def ReducedLinearMultiplierReadout.ReplicatesArbitrarySuperposition
    (readout : ReducedLinearMultiplierReadout) : Prop :=
  readout.linearSuperpositionCrossAmplitude =
    readout.desiredSuperpositionCrossAmplitude

def basisReplicationWithoutSuperpositionCrossTerm :
    ReducedLinearMultiplierReadout where
  plusBasisReplicationResidual := 0
  minusBasisReplicationResidual := 0
  linearSuperpositionCrossAmplitude := 0
  desiredSuperpositionCrossAmplitude := 1

theorem x_basis_copying_is_retained_while_arbitrary_copying_is_excluded :
    basisReplicationWithoutSuperpositionCrossTerm.ReplicatesSelectedBasisStates ∧
      ¬basisReplicationWithoutSuperpositionCrossTerm.ReplicatesArbitrarySuperposition := by
  exact ⟨⟨rfl, rfl⟩, Nat.zero_ne_add_one 0⟩

end Countermodels

end DieksFramework

end PhysicsLogic.Papers.Dieks1982
