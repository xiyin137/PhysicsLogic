import PhysicsLogic.Framework.LinearStateReplicationObstruction
import PhysicsLogic.Framework.Entanglement
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Wootters and Zurek 1982

This module parses W. K. Wootters and W. H. Zurek's *A Single Quantum
Cannot Be Cloned*. It separates the proposed perfect amplifier, the
linearity calculation for a superposed polarization, the required two-copy
output, the EPR signalling motivation, the limited scope left for selected
orthogonal states, and the independent stimulated-emission noise argument.

Finite record-state reduction, the symmetric photon-pair embedding, and
the pure-versus-mixed comparison are checked through the shared state API.
The selected output and clone density representations, general dynamical
evolution, EPR correlations, and stimulated-emission probabilities remain
explicit inputs. Lean checks the paper's logical deductions and its
realization of the shared linear state-replication obstruction.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WoottersZurek1982

open scoped BigOperators
open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uState uDevice uMachineState uOutput uProtocol
  uChoice uEmissionProcess uRegime

inductive WoottersZurekTheory where
  | linearQuantumMechanics

inductive WoottersZurekWorld where
  | selectedPhotonExperiment

/-- Source-native derivation selected from the polarization argument. -/
inductive WoottersZurekReplicationDerivation where
  | polarizationLinearityAndCloneMismatch
deriving DecidableEq, Repr

structure WoottersZurekTypes where
  Description : Type uDescription
  System : Type uSystem
  State : Type uState
  Device : Type uDevice
  MachineState : Type uMachineState
  Output : Type uOutput
  Protocol : Type uProtocol
  Choice : Type uChoice
  EmissionProcess : Type uEmissionProcess
  Regime : Type uRegime

/-- The two apparatus-record vectors and their reduced two-photon state. -/
structure ApparatusRecordDensityReadout where
  verticalAmplitude : Real
  horizontalAmplitude : Real
  verticalRecordComponent : Fin 2 → Complex
  horizontalRecordComponent : Fin 2 → Complex
  recordOverlap : Complex
  reducedPhotonDensity : Matrix (Fin 2) (Fin 2) Complex
  reducedPhotonPurity : Real

namespace ApparatusRecordDensityReadout

/-- Two nonzero normalized branches and two normalized apparatus records. -/
def SourceDomainAt (readout : ApparatusRecordDensityReadout) : Prop :=
  readout.verticalAmplitude ≠ 0 ∧
    readout.horizontalAmplitude ≠ 0 ∧
      readout.verticalAmplitude ^ 2 + readout.horizontalAmplitude ^ 2 = 1 ∧
        (∑ component : Fin 2,
          Complex.normSq (readout.verticalRecordComponent component)) = 1 ∧
          (∑ component : Fin 2,
            Complex.normSq (readout.horizontalRecordComponent component)) = 1 ∧
            Complex.normSq readout.recordOverlap ≤ 1

/-- The physical coherence factor is the inner product of the record states. -/
def SourceRecordOverlapAt (readout : ApparatusRecordDensityReadout) : Prop :=
  readout.recordOverlap =
    ∑ component : Fin 2,
      star (readout.horizontalRecordComponent component) *
        readout.verticalRecordComponent component

/-- Partial trace of alpha |vv,A_v> + beta |hh,A_h>. -/
def SourceReducedPhotonDensityAt
    (readout : ApparatusRecordDensityReadout) : Prop :=
  readout.reducedPhotonDensity 0 0 =
      (readout.verticalAmplitude ^ 2 : Real) ∧
    readout.reducedPhotonDensity 0 1 =
        (readout.verticalAmplitude * readout.horizontalAmplitude : Real) *
          readout.recordOverlap ∧
      readout.reducedPhotonDensity 1 0 =
          (readout.verticalAmplitude * readout.horizontalAmplitude : Real) *
            star readout.recordOverlap ∧
        readout.reducedPhotonDensity 1 1 =
          (readout.horizontalAmplitude ^ 2 : Real)

/-- Both the actual trace rho^2 and its source-level overlap expression. -/
def SourceReducedPhotonPurityAt
    (readout : ApparatusRecordDensityReadout) : Prop :=
  readout.reducedPhotonPurity =
      ((readout.reducedPhotonDensity * readout.reducedPhotonDensity) 0 0 +
        (readout.reducedPhotonDensity * readout.reducedPhotonDensity) 1 1).re ∧
    readout.reducedPhotonPurity =
      readout.verticalAmplitude ^ 4 + readout.horizontalAmplitude ^ 4 +
        2 * readout.verticalAmplitude ^ 2 *
          readout.horizontalAmplitude ^ 2 *
            Complex.normSq readout.recordOverlap

/-- Unequal vectors need not represent physically different apparatus rays. -/
def RawRecordVectorsUnequalAt
    (readout : ApparatusRecordDensityReadout) : Prop :=
  ∃ component,
    readout.verticalRecordComponent component ≠
      readout.horizontalRecordComponent component

def RecordVectorsPhaseEquivalentAt
    (readout : ApparatusRecordDensityReadout) : Prop :=
  ∃ phase : Complex,
    Complex.normSq phase = 1 ∧
      ∀ component,
        readout.horizontalRecordComponent component =
          phase * readout.verticalRecordComponent component

/-- Actual loss of coherence requires records distinguishable as quantum rays. -/
def PhysicallyDistinctRecordRaysAt
    (readout : ApparatusRecordDensityReadout) : Prop :=
  Complex.normSq readout.recordOverlap < 1

def OrthogonalRecordRaysAt
    (readout : ApparatusRecordDensityReadout) : Prop :=
  readout.recordOverlap = 0

theorem reduced_photon_source_density_has_unit_trace
    (readout : ApparatusRecordDensityReadout)
    (domain : readout.SourceDomainAt)
    (density : readout.SourceReducedPhotonDensityAt) :
    (readout.reducedPhotonDensity 0 0 +
      readout.reducedPhotonDensity 1 1).re = 1 := by
  rw [density.1, density.2.2.2]
  simpa [Complex.add_re, Complex.mul_re, pow_two] using domain.2.2.1

theorem physically_distinct_records_give_strictly_mixed_photon_state
    (readout : ApparatusRecordDensityReadout)
    (domain : readout.SourceDomainAt)
    (purity : readout.SourceReducedPhotonPurityAt)
    (distinct : readout.PhysicallyDistinctRecordRaysAt) :
    readout.reducedPhotonPurity < 1 := by
  have firstPositive : 0 < readout.verticalAmplitude ^ 2 :=
    sq_pos_of_ne_zero domain.1
  have secondPositive : 0 < readout.horizontalAmplitude ^ 2 :=
    sq_pos_of_ne_zero domain.2.1
  have crossPositive :
      0 < readout.verticalAmplitude ^ 2 * readout.horizontalAmplitude ^ 2 :=
    mul_pos firstPositive secondPositive
  have coherenceLoss : 0 < 1 - Complex.normSq readout.recordOverlap :=
    sub_pos.mpr distinct
  have lossPositive :
      0 < 2 * (readout.verticalAmplitude ^ 2 *
        readout.horizontalAmplitude ^ 2) *
          (1 - Complex.normSq readout.recordOverlap) :=
    mul_pos (mul_pos (by norm_num) crossPositive) coherenceLoss
  have normalizationSquared :
      (readout.verticalAmplitude ^ 2 +
        readout.horizontalAmplitude ^ 2) ^ 2 = 1 := by
    rw [domain.2.2.1]
    norm_num
  have decomposition :
      readout.verticalAmplitude ^ 4 + readout.horizontalAmplitude ^ 4 +
            2 * readout.verticalAmplitude ^ 2 *
              readout.horizontalAmplitude ^ 2 *
                Complex.normSq readout.recordOverlap =
        (readout.verticalAmplitude ^ 2 +
            readout.horizontalAmplitude ^ 2) ^ 2 -
          2 * (readout.verticalAmplitude ^ 2 *
              readout.horizontalAmplitude ^ 2) *
            (1 - Complex.normSq readout.recordOverlap) := by
    ring
  rw [purity.2, decomposition, normalizationSquared]
  linarith

theorem unit_record_overlap_preserves_pure_photon_state
    (readout : ApparatusRecordDensityReadout)
    (domain : readout.SourceDomainAt)
    (purity : readout.SourceReducedPhotonPurityAt)
    (unitOverlap : Complex.normSq readout.recordOverlap = 1) :
    readout.reducedPhotonPurity = 1 := by
  have normalizationSquared :
      (readout.verticalAmplitude ^ 2 +
        readout.horizontalAmplitude ^ 2) ^ 2 = 1 := by
    rw [domain.2.2.1]
    norm_num
  rw [purity.2, unitOverlap]
  nlinarith

theorem orthogonal_records_remove_reduced_photon_coherence
    (readout : ApparatusRecordDensityReadout)
    (density : readout.SourceReducedPhotonDensityAt)
    (orthogonal : readout.OrthogonalRecordRaysAt) :
    readout.reducedPhotonDensity 0 1 = 0 ∧
      readout.reducedPhotonDensity 1 0 = 0 := by
  rw [density.2.1, density.2.2.1, orthogonal]
  simp

end ApparatusRecordDensityReadout

/-!
## Actual Photon Pair and Apparatus

The source equation (4) occupies the symmetric same-polarization subspace.
The reduced two-coordinate readout is embedded into the full ordered pair
basis before any photon is traced out. Density positivity and mixedness
are derived using the common finite-record reduction shared with Zeh.
-/

open PhysicsLogic.Framework.FiniteQuantumState
open scoped BigOperators ComplexOrder

noncomputable section

namespace ApparatusRecordDensityReadout

def toRecordState (readout : ApparatusRecordDensityReadout) : TwoBranchRecordState (Fin 2) where
  amplitude := ![(readout.verticalAmplitude : Complex), (readout.horizontalAmplitude : Complex)]
  environmentRecord := ![readout.verticalRecordComponent, readout.horizontalRecordComponent]

theorem source_domain_normalizes_actual_records (readout : ApparatusRecordDensityReadout)
    (domain : readout.SourceDomainAt) : readout.toRecordState.Normalized := by
  constructor
  · simpa [TwoBranchRecordState.weight, toRecordState, Fin.sum_univ_two,
      Complex.normSq_apply, pow_two] using domain.2.2.1
  · intro i
    fin_cases i
    · exact domain.2.2.2.1
    · exact domain.2.2.2.2.1

theorem source_record_overlap_is_actual (readout : ApparatusRecordDensityReadout)
    (overlap : readout.SourceRecordOverlapAt) :
    readout.recordOverlap = readout.toRecordState.recordOverlap := by
  rw [overlap]
  simp only [TwoBranchRecordState.recordOverlap, toRecordState, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem normalized_apparatus_records_realize_shared_reduction
    (readout : ApparatusRecordDensityReadout) (domain : readout.SourceDomainAt) :
    readout.toRecordState.NonvacuousRecordedBranchReductionAt := by
  apply TwoBranchRecordState.normalized_populated_records_realize_reduction
  · exact readout.source_domain_normalizes_actual_records domain
  · constructor
    · change 0 < Complex.normSq (readout.verticalAmplitude : Complex)
      apply Complex.normSq_pos.mpr
      exact_mod_cast domain.1
    · change 0 < Complex.normSq (readout.horizontalAmplitude : Complex)
      apply Complex.normSq_pos.mpr
      exact_mod_cast domain.2.1

/-- Ordered tensor coordinates for the symmetric photon-pair sector of eq. (4).
The first two coordinates are photons; the last is the apparatus. -/
def pairedKet (readout : ApparatusRecordDensityReadout) : (Fin 2 × Fin 2) × Fin 2 -> Complex :=
  fun index => if index.1.1 = index.1.2 then readout.toRecordState.ket (index.1.1, index.2) else 0

def pairApparatusDensity (readout : ApparatusRecordDensityReadout) :
    Operator ((Fin 2 × Fin 2) × Fin 2) := outer readout.pairedKet

def actualPhotonPairDensity (readout : ApparatusRecordDensityReadout) : Operator (Fin 2 × Fin 2) :=
  partialTraceRight readout.pairApparatusDensity

theorem actual_photon_pair_ket_is_symmetric (readout : ApparatusRecordDensityReadout)
    (i j e : Fin 2) : readout.pairedKet ((i, j), e) = readout.pairedKet ((j, i), e) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem actual_pair_apparatus_state_is_pure (readout : ApparatusRecordDensityReadout)
    (domain : readout.SourceDomainAt) : IsPure readout.pairApparatusDensity := by
  apply normalized_outer_isPure
  have normalized := readout.toRecordState.ket_is_normalized
    (readout.source_domain_normalizes_actual_records domain)
  simpa [pairedKet, Fintype.sum_prod_type, Fin.sum_univ_two] using normalized

theorem actual_photon_pair_is_density (readout : ApparatusRecordDensityReadout)
    (domain : readout.SourceDomainAt) : IsDensity readout.actualPhotonPairDensity :=
  partialTraceRight_preserves_density (readout.actual_pair_apparatus_state_is_pure domain).1

theorem actual_photon_pair_entry (readout : ApparatusRecordDensityReadout)
    (i j : Fin 2 × Fin 2) :
    readout.actualPhotonPairDensity i j =
      if i.1 = i.2 ∧ j.1 = j.2 then readout.toRecordState.reducedDensity i.1 j.1 else 0 := by
  by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;>
    simp [actualPhotonPairDensity, pairApparatusDensity, pairedKet, partialTraceRight,
      outer, Matrix.vecMulVec_apply, hi, hj, TwoBranchRecordState.reducedDensity,
      TwoBranchRecordState.globalDensity]

theorem pair_purity_preserves_the_same_polarization_embedding
    (readout : ApparatusRecordDensityReadout) :
    TwoBranchRecordState.purity readout.actualPhotonPairDensity =
      TwoBranchRecordState.purity readout.toRecordState.reducedDensity := by
  simp [TwoBranchRecordState.purity, Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, readout.actual_photon_pair_entry]

theorem actual_distinguished_apparatus_records_mix_the_pair
    (readout : ApparatusRecordDensityReadout) (domain : readout.SourceDomainAt)
    (overlap : readout.SourceRecordOverlapAt)
    (distinguished : readout.PhysicallyDistinctRecordRaysAt) :
    IsDensity readout.actualPhotonPairDensity ∧
      TwoBranchRecordState.purity readout.actualPhotonPairDensity < 1 := by
  have retained := readout.normalized_apparatus_records_realize_shared_reduction domain
  have actualOverlap : Complex.normSq readout.toRecordState.recordOverlap < 1 := by
    rw [← readout.source_record_overlap_is_actual overlap]
    exact distinguished
  have mixed := readout.toRecordState.distinguished_records_give_actual_mixedness
    retained.1 ⟨retained.2.1, retained.2.2.1⟩ actualOverlap
  exact ⟨readout.actual_photon_pair_is_density domain,
    by rw [readout.pair_purity_preserves_the_same_polarization_embedding]; exact mixed.2.1⟩

theorem source_density_is_actual_reduced_block (readout : ApparatusRecordDensityReadout)
    (domain : readout.SourceDomainAt) (overlap : readout.SourceRecordOverlapAt)
    (density : readout.SourceReducedPhotonDensityAt) :
    readout.reducedPhotonDensity = readout.toRecordState.reducedDensity := by
  have normalized := readout.source_domain_normalizes_actual_records domain
  have actualOverlap := readout.source_record_overlap_is_actual overlap
  ext i j
  fin_cases i <;> fin_cases j
  · change readout.reducedPhotonDensity 0 0 = readout.toRecordState.reducedDensity 0 0
    rw [density.1, readout.toRecordState.reduced_diagonal normalized 0]
    simp [TwoBranchRecordState.weight, toRecordState, Complex.normSq_apply, pow_two]
  · change readout.reducedPhotonDensity 0 1 = readout.toRecordState.reducedDensity 0 1
    rw [density.2.1, readout.toRecordState.reduced_off_diagonal, ← actualOverlap]
    simp [toRecordState, Complex.ofReal_mul]
  · change readout.reducedPhotonDensity 1 0 = readout.toRecordState.reducedDensity 1 0
    rw [density.2.2.1, readout.toRecordState.reduced_conjugate_entry 0 1,
      readout.toRecordState.reduced_off_diagonal, ← actualOverlap]
    simp [toRecordState, StarMul.star_mul, Complex.ofReal_mul, mul_comm]
  · change readout.reducedPhotonDensity 1 1 = readout.toRecordState.reducedDensity 1 1
    rw [density.2.2.2, readout.toRecordState.reduced_diagonal normalized 1]
    simp [TwoBranchRecordState.weight, toRecordState, Complex.normSq_apply, pow_two]

end ApparatusRecordDensityReadout

namespace ApparatusRecordDensityReadout

theorem actual_photon_pair_square_entry (readout : ApparatusRecordDensityReadout)
    (i j : Fin 2 × Fin 2) :
    (readout.actualPhotonPairDensity * readout.actualPhotonPairDensity) i j =
      if i.1 = i.2 ∧ j.1 = j.2 then
        (readout.toRecordState.reducedDensity * readout.toRecordState.reducedDensity) i.1 j.1
      else 0 := by
  by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      readout.actual_photon_pair_entry, hi, hj]

theorem pure_compressed_state_gives_a_pure_pair (readout : ApparatusRecordDensityReadout)
    (domain : readout.SourceDomainAt) (pure : IsPure readout.toRecordState.reducedDensity) :
    IsPure readout.actualPhotonPairDensity := by
  refine ⟨readout.actual_photon_pair_is_density domain, ?_⟩
  ext i j
  rw [readout.actual_photon_pair_square_entry, pure.2, readout.actual_photon_pair_entry]

theorem identical_apparatus_records_leave_the_pair_pure (readout : ApparatusRecordDensityReadout)
    (domain : readout.SourceDomainAt)
    (equal : readout.verticalRecordComponent = readout.horizontalRecordComponent) :
    IsPure readout.actualPhotonPairDensity := by
  apply readout.pure_compressed_state_gives_a_pure_pair domain
  exact readout.toRecordState.equal_records_leave_the_reduced_state_pure
    (readout.source_domain_normalizes_actual_records domain) equal

theorem one_photon_marginal_has_only_branch_populations
    (readout : ApparatusRecordDensityReadout) (domain : readout.SourceDomainAt) :
    partialTraceRight readout.actualPhotonPairDensity =
      Matrix.diagonal (fun i => (readout.toRecordState.weight i : Complex)) := by
  have normalized := readout.source_domain_normalizes_actual_records domain
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceRight, Fin.sum_univ_two, readout.actual_photon_pair_entry,
      readout.toRecordState.reduced_diagonal normalized]

end ApparatusRecordDensityReadout

def perfectCloneKet (a b : Real) : Fin 2 × Fin 2 -> Complex :=
  tensorKet ![(a : Complex), (b : Complex)] ![(a : Complex), (b : Complex)]

def perfectCloneDensity (a b : Real) : Operator (Fin 2 × Fin 2) := outer (perfectCloneKet a b)

theorem normalized_perfect_clone_is_pure (a b : Real) (normalized : a ^ 2 + b ^ 2 = 1) :
    IsPure (perfectCloneDensity a b) := by
  apply normalized_outer_isPure
  calc
    (∑ i, Complex.normSq (perfectCloneKet a b i)) = (a ^ 2 + b ^ 2) ^ 2 := by
      simp [perfectCloneKet, tensorKet, Fintype.sum_prod_type, Fin.sum_univ_two,
        Complex.normSq_apply, pow_two]
      ring
    _ = 1 := by rw [normalized]; norm_num

theorem perfect_clone_retains_nonzero_mixed_polarization_weight
    (a b : Real) (ha : a ≠ 0) (hb : b ≠ 0) :
    perfectCloneDensity a b (0, 1) (0, 1) ≠ 0 := by
  have entry : perfectCloneDensity a b (0, 1) (0, 1) = ((a * b) ^ 2 : Real) := by
    simp [perfectCloneDensity, perfectCloneKet, tensorKet, outer, Matrix.vecMulVec_apply,
      pow_two, Complex.ofReal_mul]
  rw [entry]
  exact_mod_cast pow_ne_zero 2 (mul_ne_zero ha hb)

theorem actual_linear_pair_and_perfect_clone_are_distinct
    (readout : ApparatusRecordDensityReadout) (domain : readout.SourceDomainAt) :
    readout.actualPhotonPairDensity ≠ perfectCloneDensity readout.verticalAmplitude readout.horizontalAmplitude := by
  intro equal
  have entry := congrArg (fun density : Operator (Fin 2 × Fin 2) => density (0, 1) (0, 1)) equal
  dsimp only at entry
  have zero : readout.actualPhotonPairDensity (0, 1) (0, 1) = 0 := by
    rw [readout.actual_photon_pair_entry]
    simp
  rw [zero] at entry
  exact perfect_clone_retains_nonzero_mixed_polarization_weight _ _ domain.1 domain.2.1 entry.symm

end

structure WoottersZurekFramework (T : WoottersZurekTypes) where
  selectedDescription : T.Description
  photonSystem : T.System
  arbitraryQuantumSystem : T.System
  verticalPolarization : T.State
  horizontalPolarization : T.State
  superposedPolarization : T.State
  amplifier : T.Device
  readyApparatus : T.MachineState
  verticalApparatusRecord : T.MachineState
  horizontalApparatusRecord : T.MachineState
  apparatusRecordDensity : ApparatusRecordDensityReadout
  linearSuperpositionOutput : T.Output
  requiredCloneOutput : T.State → T.Output
  eprProtocol : T.Protocol
  linearMeasurementChoice : T.Choice
  circularMeasurementChoice : T.Choice
  stimulatedEmissionProcess : T.EmissionProcess
  selectedRegime : T.Regime

  superpositionVerticalAmplitudeValue : Real
  superpositionHorizontalAmplitudeValue : Real
  verticalVerticalCoefficientAt : T.Output → Real
  verticalHorizontalCoefficientAt : T.Output → Real
  horizontalVerticalCoefficientAt : T.Output → Real
  horizontalHorizontalCoefficientAt : T.Output → Real
  photonPairDensityAt : T.Output → Operator (Fin 2 × Fin 2)
  incomingPhotonCountAt : T.EmissionProcess → T.Regime → Nat
  stimulatedEmissionProbabilityValueAt :
    T.EmissionProcess → T.Regime → Real
  spontaneousEmissionProbabilityValueAt :
    T.EmissionProcess → T.Regime → Real
  spontaneousPolarizationProbabilityValueAt :
    T.EmissionProcess → T.State → T.State → T.Regime → Real
  stimulatedCloneCountAt : T.EmissionProcess → T.Regime → Nat
  randomSpontaneousPhotonCountAt : T.EmissionProcess → T.Regime → Nat

  validity : ValidityContext T.Description T.Regime
  superpositionHasRealAmplitudesAt :
    T.State → Real → Real → T.Regime → Prop
  stateOfAt : T.State → T.System → T.Regime → Prop
  statesDistinctAt : T.State → T.State → T.Regime → Prop
  nontrivialSuperpositionAt :
    T.State → T.State → T.State → T.Regime → Prop
  apparatusReadyAt : T.Device → T.MachineState → T.Regime → Prop
  linearQuantumEvolutionAt : T.Device → T.Regime → Prop
  evolvesToAt :
    T.Device → T.State → T.MachineState → T.Output →
      T.Regime → Prop
  outputContainsExactCopiesAt : T.Output → T.State → T.Regime → Prop
  outputCarriesApparatusRecordAt :
    T.Output → T.MachineState → T.Regime → Prop
  apparatusRecordsEqualAt :
    T.MachineState → T.MachineState → T.Regime → Prop

  nonseparableEPRCorrelationAt : T.Protocol → T.Regime → Prop
  remoteChoiceAvailableAt : T.Choice → T.Protocol → T.Regime → Prop
  choicesDistinctAt : T.Choice → T.Choice → T.Regime → Prop
  exactRemoteChoiceReadoutByCloningAt :
    T.Protocol → T.Device → T.Regime → Prop
  superluminalCommunicationByProtocolAt : T.Protocol → T.Regime → Prop
  exactStateAscertainedByAmplificationAt :
    T.Device → T.System → T.Regime → Prop

  specialPairAmplificationNotExcludedAt :
    T.Device → T.State → T.State → T.Regime → Prop
  distinguishingMeasurementCanTriggerAmplificationAt :
    T.State → T.State → T.Regime → Prop
  sameLinearityArgumentAppliesToAllQuantumSystemsAt :
    T.Description → T.Regime → Prop

  stimulatedEmissionCanCopyInputPolarizationAt :
    T.EmissionProcess → T.State → T.Regime → Prop
  perfectQuantumAmplifierAt : T.EmissionProcess → T.Regime → Prop
  replicationExperimentUnderwayAt : T.EmissionProcess → T.Regime → Prop

namespace WoottersZurekFramework

variable {T : WoottersZurekTypes}

def reducedPhotonOutputMixedAt (framework : WoottersZurekFramework T)
    (output : T.Output) (regime : T.Regime) : Prop :=
  regime = framework.selectedRegime ∧
    IsDensity (framework.photonPairDensityAt output) ∧
      TwoBranchRecordState.purity (framework.photonPairDensityAt output) < 1

def CalculatedPhotonPairRepresentationAt (framework : WoottersZurekFramework T) : Prop :=
  framework.photonPairDensityAt framework.linearSuperpositionOutput =
    framework.apparatusRecordDensity.actualPhotonPairDensity

def RequiredCloneDensityRepresentationAt (framework : WoottersZurekFramework T) : Prop :=
  framework.photonPairDensityAt (framework.requiredCloneOutput framework.superposedPolarization) =
    perfectCloneDensity framework.superpositionVerticalAmplitudeValue
      framework.superpositionHorizontalAmplitudeValue

/--
Page 803 states equality only in the one-incoming-photon sector. The actual
stimulated and spontaneous probabilities are positive and bounded, but the
paper does not assert that their common value is one half.
-/
def equalSpontaneousEmissionProbabilityAt
    (framework : WoottersZurekFramework T)
    (process : T.EmissionProcess) (regime : T.Regime) : Prop :=
  framework.incomingPhotonCountAt process regime = 1 ∧
    0 < framework.stimulatedEmissionProbabilityValueAt process regime ∧
      framework.stimulatedEmissionProbabilityValueAt process regime ≤ 1 ∧
        framework.spontaneousEmissionProbabilityValueAt process regime =
          framework.stimulatedEmissionProbabilityValueAt process regime

/--
The spontaneous output has positive probability for either selected basis
polarization, and its distribution is independent of every represented input
polarization. This is the source's physical randomness, not an opaque label.
-/
def spontaneousPhotonRandomPolarizationAt
    (framework : WoottersZurekFramework T)
    (process : T.EmissionProcess) (regime : T.Regime) : Prop :=
  framework.stateOfAt framework.verticalPolarization
      framework.photonSystem regime ∧
    framework.stateOfAt framework.horizontalPolarization
        framework.photonSystem regime ∧
      framework.verticalPolarization ≠ framework.horizontalPolarization ∧
        0 < framework.spontaneousPolarizationProbabilityValueAt
            process framework.verticalPolarization
              framework.verticalPolarization regime ∧
          0 < framework.spontaneousPolarizationProbabilityValueAt
              process framework.verticalPolarization
                framework.horizontalPolarization regime ∧
            framework.spontaneousPolarizationProbabilityValueAt
                process framework.verticalPolarization
                  framework.verticalPolarization regime +
              framework.spontaneousPolarizationProbabilityValueAt
                  process framework.verticalPolarization
                    framework.horizontalPolarization regime = 1 ∧
              ∀ input output,
                framework.stateOfAt input framework.photonSystem regime →
                  framework.stateOfAt output framework.photonSystem regime →
                    framework.spontaneousPolarizationProbabilityValueAt
                        process input output regime =
                      framework.spontaneousPolarizationProbabilityValueAt
                        process framework.verticalPolarization output regime

/-- Every actual perfect clone has one genuinely random spontaneous companion. -/
def eachPerfectCloneHasRandomCompanionAt
    (framework : WoottersZurekFramework T)
    (process : T.EmissionProcess) (regime : T.Regime) : Prop :=
  0 < framework.stimulatedCloneCountAt process regime ∧
    framework.randomSpontaneousPhotonCountAt process regime =
        framework.stimulatedCloneCountAt process regime ∧
      framework.spontaneousPhotonRandomPolarizationAt process regime

/--
The selected real-amplitude witness used for the p. 802 polarization
calculation.  The paper allows general amplitudes and gives the 45-degree
case as an example; this local value layer retains a normalized nontrivial
real sector without claiming to formalize complex Hilbert-space algebra.
-/
def RealSuperpositionAmplitudeDomain
    (framework : WoottersZurekFramework T) : Prop :=
  framework.superpositionHasRealAmplitudesAt
      framework.superposedPolarization
        framework.superpositionVerticalAmplitudeValue
          framework.superpositionHorizontalAmplitudeValue
            framework.selectedRegime ∧
    framework.superpositionVerticalAmplitudeValue ≠ 0 ∧
      framework.superpositionHorizontalAmplitudeValue ≠ 0 ∧
        framework.superpositionVerticalAmplitudeValue ^ 2 +
            framework.superpositionHorizontalAmplitudeValue ^ 2 = 1

/-- The actual p. 802 apparatus overlap and partial-trace density calculation. -/
def SourceApparatusRecordDensityCalculationAt
    (framework : WoottersZurekFramework T) : Prop :=
  let readout := framework.apparatusRecordDensity
  readout.verticalAmplitude = framework.superpositionVerticalAmplitudeValue ∧
    readout.horizontalAmplitude =
        framework.superpositionHorizontalAmplitudeValue ∧
      readout.SourceDomainAt ∧
        readout.SourceRecordOverlapAt ∧
          readout.SourceReducedPhotonDensityAt ∧
            readout.SourceReducedPhotonPurityAt

/-- Equation (4)'s missing mixed-polarization population excludes a clone
for every represented apparatus record, including unequal phase equivalents. -/
theorem actual_pair_representations_force_mismatch_without_record_cases
    (framework : WoottersZurekFramework T)
    (source : framework.SourceApparatusRecordDensityCalculationAt)
    (actual : framework.CalculatedPhotonPairRepresentationAt)
    (target : framework.RequiredCloneDensityRepresentationAt) :
    framework.linearSuperpositionOutput ≠
      framework.requiredCloneOutput framework.superposedPolarization := by
  have distinct := actual_linear_pair_and_perfect_clone_are_distinct
    framework.apparatusRecordDensity source.2.2.1
  intro equal
  apply distinct
  calc
    framework.apparatusRecordDensity.actualPhotonPairDensity =
        framework.photonPairDensityAt framework.linearSuperpositionOutput := actual.symm
    _ = framework.photonPairDensityAt
        (framework.requiredCloneOutput framework.superposedPolarization) :=
      congrArg framework.photonPairDensityAt equal
    _ = perfectCloneDensity framework.superpositionVerticalAmplitudeValue
        framework.superpositionHorizontalAmplitudeValue := target
    _ = perfectCloneDensity framework.apparatusRecordDensity.verticalAmplitude
        framework.apparatusRecordDensity.horizontalAmplitude := by rw [source.1, source.2.1]

/--
Equation (5) in the equal-apparatus-record case: linearity leaves only the
two same-polarization branches, with no mixed-polarization coefficients.
-/
def LinearBranchCoefficientExpansionAt
    (framework : WoottersZurekFramework T) (output : T.Output) : Prop :=
  framework.verticalVerticalCoefficientAt output =
      framework.superpositionVerticalAmplitudeValue ∧
    framework.verticalHorizontalCoefficientAt output = 0 ∧
      framework.horizontalVerticalCoefficientAt output = 0 ∧
        framework.horizontalHorizontalCoefficientAt output =
          framework.superpositionHorizontalAmplitudeValue

def branchSuperpositionOutputAt
    (framework : WoottersZurekFramework T) (output : T.Output)
    (regime : T.Regime) : Prop :=
  regime = framework.selectedRegime ∧
    framework.RealSuperpositionAmplitudeDomain ∧
      framework.LinearBranchCoefficientExpansionAt output

/--
The ordered two-copy expansion of the state required by a perfect amplifier.
Its two mixed coefficients are the paper's symmetrized cross term written in
an ordered tensor basis, so each is `alpha * beta`.
-/
def RequiredCloneCoefficientExpansionAt
    (framework : WoottersZurekFramework T) (output : T.Output) : Prop :=
  framework.verticalVerticalCoefficientAt output =
      framework.superpositionVerticalAmplitudeValue ^ 2 ∧
    framework.verticalHorizontalCoefficientAt output =
        framework.superpositionVerticalAmplitudeValue *
          framework.superpositionHorizontalAmplitudeValue ∧
      framework.horizontalVerticalCoefficientAt output =
        framework.superpositionVerticalAmplitudeValue *
          framework.superpositionHorizontalAmplitudeValue ∧
        framework.horizontalHorizontalCoefficientAt output =
          framework.superpositionHorizontalAmplitudeValue ^ 2

def requiredCloneExpansionHasCrossTermsAt
    (framework : WoottersZurekFramework T) (output : T.Output)
    (regime : T.Regime) : Prop :=
  regime = framework.selectedRegime ∧
    framework.RealSuperpositionAmplitudeDomain ∧
      framework.RequiredCloneCoefficientExpansionAt output

def toLinearStateReplicationContext
    (framework : WoottersZurekFramework T) :
    LinearStateReplicationContext
      T.Description T.System T.State T.Device T.MachineState T.Output
        T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.photonSystem
  selectedFirstBasisState := framework.verticalPolarization
  selectedSecondBasisState := framework.horizontalPolarization
  selectedSuperposedState := framework.superposedPolarization
  selectedDevice := framework.amplifier
  selectedReadyMachineState := framework.readyApparatus
  selectedLinearOutput := framework.linearSuperpositionOutput
  selectedRegime := framework.selectedRegime
  validity := framework.validity
  cloneOutput := framework.requiredCloneOutput
  stateOfAt := framework.stateOfAt
  statesDistinctAt := framework.statesDistinctAt
  nontrivialSuperpositionAt := framework.nontrivialSuperpositionAt
  deviceReadyAt := framework.apparatusReadyAt
  linearEvolutionAt := framework.linearQuantumEvolutionAt
  evolvesToAt := framework.evolvesToAt
  copiesStateAt := framework.outputContainsExactCopiesAt

def sharedReplicationModel
    (framework : WoottersZurekFramework T) :
    LinearStateReplicationModel
      T.Description T.System T.State T.Device T.MachineState T.Output
        T.Regime :=
  framework.toLinearStateReplicationContext.selectedModel

theorem linear_replication_model_retains_paper_semantics
    (framework : WoottersZurekFramework T) :
    framework.toLinearStateReplicationContext
      |>.SelectedLinearReplicationSemanticsAt
        framework.sharedReplicationModel :=
  rfl

/-- The exact two-polarization amplifier setup in equations (1)-(3). -/
def PolarizationAmplifierSetup
    (framework : WoottersZurekFramework T) : Prop :=
  framework.toLinearStateReplicationContext
    |>.SelectedReplicationSetupAt framework.sharedReplicationModel

/--
The vertical, horizontal, and selected nontrivial superposition
polarizations are three different state objects.

Primary-source anchor: p. 802, equations (2)-(4) and the 45-degree example.
-/
theorem polarization_amplifier_setup_uses_pairwise_distinct_states
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup) :
    framework.verticalPolarization ≠ framework.horizontalPolarization ∧
      framework.superposedPolarization ≠ framework.verticalPolarization ∧
        framework.superposedPolarization ≠
          framework.horizontalPolarization :=
  setup.2.1

/-- Unitarity supplies uniqueness of the complete selected output. -/
def UnitaryOutputUniqueness
    (framework : WoottersZurekFramework T) : Prop :=
  framework.toLinearStateReplicationContext
    |>.SelectedEvolutionOutputUniqueAt framework.sharedReplicationModel

/-- Exact output of linear superposition in equation (4). -/
def LinearSuperpositionOutputCalculation
    (framework : WoottersZurekFramework T) : Prop :=
  framework.PolarizationAmplifierSetup →
    framework.evolvesToAt framework.amplifier
      framework.superposedPolarization framework.readyApparatus
        framework.linearSuperpositionOutput framework.selectedRegime

/--
The source contract retains the equal-representative expansion and identifies
the pair density in both cases. Unequal representatives need not be distinct
physical rays; mixedness requires its separate overlap condition.
-/
def ApparatusRecordCaseCalculation
    (framework : WoottersZurekFramework T) : Prop :=
  framework.PolarizationAmplifierSetup →
    framework.CalculatedPhotonPairRepresentationAt ∧
    (framework.apparatusRecordsEqualAt
        framework.verticalApparatusRecord
          framework.horizontalApparatusRecord framework.selectedRegime →
      framework.branchSuperpositionOutputAt
          framework.linearSuperpositionOutput framework.selectedRegime ∧
        framework.SourceApparatusRecordDensityCalculationAt ∧
          (∀ component,
            framework.apparatusRecordDensity.verticalRecordComponent component =
              framework.apparatusRecordDensity.horizontalRecordComponent
                component) ∧
            Complex.normSq
              framework.apparatusRecordDensity.recordOverlap = 1) ∧
    (¬framework.apparatusRecordsEqualAt
        framework.verticalApparatusRecord
          framework.horizontalApparatusRecord framework.selectedRegime →
      framework.SourceApparatusRecordDensityCalculationAt)

theorem apparatus_cases_retain_source_density_calculation
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (cases : framework.ApparatusRecordCaseCalculation) :
    framework.SourceApparatusRecordDensityCalculationAt := by
  classical
  by_cases equalRecords : framework.apparatusRecordsEqualAt framework.verticalApparatusRecord
      framework.horizontalApparatusRecord framework.selectedRegime
  · exact ((cases setup).2.1 equalRecords).2.1
  · exact (cases setup).2.2 equalRecords

theorem equal_record_case_derives_actual_pair_purity
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (cases : framework.ApparatusRecordCaseCalculation)
    (equalRecords : framework.apparatusRecordsEqualAt framework.verticalApparatusRecord
      framework.horizontalApparatusRecord framework.selectedRegime) :
    IsPure (framework.photonPairDensityAt framework.linearSuperpositionOutput) := by
  obtain ⟨_branch, source, sameVectors, _overlap⟩ := (cases setup).2.1 equalRecords
  rw [(cases setup).1]
  exact framework.apparatusRecordDensity.identical_apparatus_records_leave_the_pair_pure
    source.2.2.1 (funext sameVectors)

theorem distinguished_record_case_derives_actual_pair_mixedness
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (cases : framework.ApparatusRecordCaseCalculation)
    (distinctRecords : framework.apparatusRecordDensity.PhysicallyDistinctRecordRaysAt) :
    framework.reducedPhotonOutputMixedAt framework.linearSuperpositionOutput framework.selectedRegime := by
  have source := framework.apparatus_cases_retain_source_density_calculation setup cases
  have mixed := framework.apparatusRecordDensity.actual_distinguished_apparatus_records_mix_the_pair
    source.2.2.1 source.2.2.2.1 distinctRecords
  refine ⟨rfl, ?_⟩
  change IsDensity (framework.photonPairDensityAt framework.linearSuperpositionOutput) ∧
    TwoBranchRecordState.purity (framework.photonPairDensityAt framework.linearSuperpositionOutput) < 1
  rw [(cases setup).1]
  exact mixed

/-- Exact-copy output and cross-term expansion required by perfect cloning. -/
def RequiredCloneOutputCalculation
    (framework : WoottersZurekFramework T) : Prop :=
  framework.PolarizationAmplifierSetup →
    framework.outputContainsExactCopiesAt
        (framework.requiredCloneOutput framework.superposedPolarization)
          framework.superposedPolarization framework.selectedRegime ∧
      framework.requiredCloneExpansionHasCrossTermsAt
        (framework.requiredCloneOutput framework.superposedPolarization)
          framework.selectedRegime

/--
The p. 802 nontrivial superposition has a nonzero ordered mixed coefficient
in the required tensor-square output.
-/
theorem nontrivial_real_amplitudes_have_nonzero_clone_cross_coefficient
    (framework : WoottersZurekFramework T)
    (domain : framework.RealSuperpositionAmplitudeDomain) :
  framework.superpositionVerticalAmplitudeValue *
        framework.superpositionHorizontalAmplitudeValue ≠ 0 :=
  mul_ne_zero domain.2.1 domain.2.2.1

/--
In the equal-record branch, equations (4)-(5) and the required two-copy
expansion already force different outputs: the linear branch has zero
vertical-horizontal coefficient, while the clone target has nonzero
`alpha * beta`. The physically distinguishable-record mixed-state branch
remains a separate case rather than being hidden in this coefficient proof.
-/
theorem equal_record_branch_and_clone_expansion_force_coefficient_mismatch
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (apparatusCases : framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : framework.RequiredCloneOutputCalculation)
    (equalRecords :
      framework.apparatusRecordsEqualAt framework.verticalApparatusRecord
        framework.horizontalApparatusRecord framework.selectedRegime) :
    framework.linearSuperpositionOutput ≠
      framework.requiredCloneOutput framework.superposedPolarization := by
  have linearBranch := ((apparatusCases setup).2.1 equalRecords).1
  have requiredExpansion := (requiredCalculation setup).2
  have crossNonzero :=
    framework.nontrivial_real_amplitudes_have_nonzero_clone_cross_coefficient
      requiredExpansion.2.1
  intro outputEquality
  have mixedCoefficientEquality :=
    congrArg framework.verticalHorizontalCoefficientAt outputEquality
  rw [linearBranch.2.2.2.1, requiredExpansion.2.2.2.1] at mixedCoefficientEquality
  exact crossNonzero mixedCoefficientEquality.symm

/--
The physically distinguishable-record branch is mixed, whereas the required
perfect clone is pure. This implication does not classify every pair of
unequal vector representatives as physically distinguishable.
-/
def MixedReducedPhotonOutputExcludesCloneAt
    (framework : WoottersZurekFramework T) : Prop :=
  framework.reducedPhotonOutputMixedAt framework.linearSuperpositionOutput
      framework.selectedRegime →
    framework.linearSuperpositionOutput ≠
      framework.requiredCloneOutput framework.superposedPolarization

/--
The source-facing contract identifies the required clone with its actual
normalized tensor-square density. It assumes no output inequality or
mixed-state exclusion; those follow from the density representation below.
-/
def OutputMismatchCalculation
    (framework : WoottersZurekFramework T) : Prop :=
  framework.RequiredCloneDensityRepresentationAt

theorem represented_pure_clone_excludes_an_actual_mixed_output
    (framework : WoottersZurekFramework T)
    (domain : framework.RealSuperpositionAmplitudeDomain)
    (representation : framework.RequiredCloneDensityRepresentationAt) :
    framework.MixedReducedPhotonOutputExcludesCloneAt := by
  intro mixed equality
  have pure : IsPure (framework.photonPairDensityAt
      (framework.requiredCloneOutput framework.superposedPolarization)) := by
    rw [representation]
    exact normalized_perfect_clone_is_pure _ _ domain.2.2.2
  have purity : TwoBranchRecordState.purity
      (framework.photonPairDensityAt framework.linearSuperpositionOutput) = 1 := by
    rw [equality]
    simp [TwoBranchRecordState.purity, pure.2, pure.1.2]
  exact (ne_of_lt mixed.2.2) purity

theorem apparatus_cases_and_clone_expansion_force_output_mismatch
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (apparatusCases : framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : framework.RequiredCloneOutputCalculation)
    (mixedExclusion : framework.OutputMismatchCalculation) :
    framework.linearSuperpositionOutput ≠
      framework.requiredCloneOutput framework.superposedPolarization := by
  by_cases equalRecords :
      framework.apparatusRecordsEqualAt framework.verticalApparatusRecord
        framework.horizontalApparatusRecord framework.selectedRegime
  · exact
      framework.equal_record_branch_and_clone_expansion_force_coefficient_mismatch
        setup apparatusCases requiredCalculation equalRecords
  · by_cases distinguishable : framework.apparatusRecordDensity.PhysicallyDistinctRecordRaysAt
    · exact framework.represented_pure_clone_excludes_an_actual_mixed_output
        (requiredCalculation setup).2.2.1 mixedExclusion
        (framework.distinguished_record_case_derives_actual_pair_mixedness
          setup apparatusCases distinguishable)
    · exact framework.actual_pair_representations_force_mismatch_without_record_cases
        ((apparatusCases setup).2.2 equalRecords) (apparatusCases setup).1 mixedExclusion

/-- The equal-record source branch retains the actual coherent density matrix. -/
theorem equal_apparatus_records_retain_coherent_pure_reduced_photon_state
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (cases : framework.ApparatusRecordCaseCalculation)
    (equalRecords :
      framework.apparatusRecordsEqualAt framework.verticalApparatusRecord
        framework.horizontalApparatusRecord framework.selectedRegime) :
    framework.SourceApparatusRecordDensityCalculationAt ∧
      Complex.normSq framework.apparatusRecordDensity.recordOverlap = 1 ∧
        framework.apparatusRecordDensity.reducedPhotonPurity = 1 := by
  obtain ⟨_branch, source, _sameVectors, unitOverlap⟩ :=
    (cases setup).2.1 equalRecords
  exact ⟨source, unitOverlap,
    framework.apparatusRecordDensity
      |>.unit_record_overlap_preserves_pure_photon_state
        source.2.2.1 source.2.2.2.2.2 unitOverlap⟩

/-- Physically distinguishable apparatus rays imply genuine reduced-state mixing. -/
theorem distinct_apparatus_records_retain_actual_mixed_reduced_photon_state
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (cases : framework.ApparatusRecordCaseCalculation)
    (distinctRecords : framework.apparatusRecordDensity.PhysicallyDistinctRecordRaysAt) :
    framework.reducedPhotonOutputMixedAt
          framework.linearSuperpositionOutput framework.selectedRegime ∧
      framework.SourceApparatusRecordDensityCalculationAt ∧
        framework.apparatusRecordDensity.PhysicallyDistinctRecordRaysAt ∧
          framework.apparatusRecordDensity.reducedPhotonPurity < 1 := by
  have source := framework.apparatus_cases_retain_source_density_calculation setup cases
  exact ⟨framework.distinguished_record_case_derives_actual_pair_mixedness setup cases distinctRecords,
    source, distinctRecords,
    framework.apparatusRecordDensity
      |>.physically_distinct_records_give_strictly_mixed_photon_state
        source.2.2.1 source.2.2.2.2.2 distinctRecords⟩

/-- Raw source premises constituting the 1982 polarization derivation. -/
def WoottersZurekReplicationDerivationObtains
    (framework : WoottersZurekFramework T) :
    WoottersZurekReplicationDerivation → Prop
  | .polarizationLinearityAndCloneMismatch =>
      framework.PolarizationAmplifierSetup ∧
        framework.UnitaryOutputUniqueness ∧
          framework.LinearSuperpositionOutputCalculation ∧
            framework.ApparatusRecordCaseCalculation ∧
              framework.RequiredCloneOutputCalculation ∧
                framework.OutputMismatchCalculation

theorem paper_linear_output_realizes_shared_linearity_calculation
    (framework : WoottersZurekFramework T)
    (linearCalculation : framework.LinearSuperpositionOutputCalculation) :
    framework.toLinearStateReplicationContext
      |>.SuperpositionLinearityCalculationAt
        framework.sharedReplicationModel := by
  intro setup
  exact linearCalculation setup

theorem paper_output_comparison_realizes_shared_mismatch_calculation
    (framework : WoottersZurekFramework T)
    (apparatusCases : framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : framework.OutputMismatchCalculation) :
    framework.toLinearStateReplicationContext
      |>.SuperpositionOutputMismatchCalculationAt
        framework.sharedReplicationModel := by
  intro setup
  exact
    framework.apparatus_cases_and_clone_expansion_force_output_mismatch
      setup apparatusCases requiredCalculation mismatchCalculation

theorem paper_inputs_make_shared_replication_route_applicable
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.LinearSuperpositionOutputCalculation)
    (apparatusCases : framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : framework.OutputMismatchCalculation) :
    framework.toLinearStateReplicationContext
      |>.LinearReplicationObstructionRouteApplicableAt
        framework.sharedReplicationModel := by
  exact
    framework.toLinearStateReplicationContext
      |>.setup_uniqueness_and_calculations_make_route_applicable
        framework.linear_replication_model_retains_paper_semantics
        setup unique
        (framework
          |>.paper_linear_output_realizes_shared_linearity_calculation
            linearCalculation)
        (framework
          |>.paper_output_comparison_realizes_shared_mismatch_calculation
            apparatusCases requiredCalculation mismatchCalculation)

/--
The raw polarization calculation source-sensitively explains arbitrary-state
replication exclusion without a completed obstruction endpoint.
-/
theorem polarization_source_inputs_realize_structural_replication_obstruction
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.LinearSuperpositionOutputCalculation)
    (apparatusCases : framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : framework.OutputMismatchCalculation) :
    framework.sharedReplicationModel
      |>.DirectSourceStructuralLinearReplicationObstructionExplanationAt
        .polarizationLinearityAndCloneMismatch
        framework.WoottersZurekReplicationDerivationObtains := by
  have route :=
    framework.paper_inputs_make_shared_replication_route_applicable
      setup unique linearCalculation apparatusCases requiredCalculation
        mismatchCalculation
  exact
    framework.sharedReplicationModel
      |>.source_derivation_and_technical_route_realize_structural_replication_obstruction
        WoottersZurekReplicationDerivation.polarizationLinearityAndCloneMismatch
        framework.WoottersZurekReplicationDerivationObtains
        ⟨setup, unique, linearCalculation, apparatusCases,
          requiredCalculation, mismatchCalculation⟩ route.2

theorem arbitrary_polarization_amplifier_is_excluded
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.LinearSuperpositionOutputCalculation)
    (apparatusCases : framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : framework.OutputMismatchCalculation) :
    framework.toLinearStateReplicationContext
      |>.EstablishedLinearStateReplicationObstructionAt
        framework.sharedReplicationModel := by
  have linearOutput := linearCalculation setup
  have mismatch :=
    framework.apparatus_cases_and_clone_expansion_force_output_mismatch
      setup apparatusCases requiredCalculation mismatchCalculation
  exact
    framework.toLinearStateReplicationContext
      |>.selected_setup_uniqueness_and_outputs_establish_obstruction
        framework.linear_replication_model_retains_paper_semantics
        setup unique linearOutput mismatch

/--
Nature p. 802, equations (1)-(5) and the displayed required two-copy state,
realize the direct shared obstruction: the selected basis states are copied,
linearity fixes the superposition output, the required clone output differs,
and the same deterministic amplifier cannot copy every polarization.
-/
theorem polarization_argument_exhibits_nonvacuous_shared_replication_obstruction
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.LinearSuperpositionOutputCalculation)
    (apparatusCases : framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : framework.OutputMismatchCalculation) :
    framework.sharedReplicationModel
      |>.NonvacuousLinearStateReplicationObstructionAt :=
  framework.toLinearStateReplicationContext
    |>.established_obstruction_exhibits_nonvacuous_linear_state_replication_obstruction
      (framework.arbitrary_polarization_amplifier_is_excluded
        setup unique linearCalculation apparatusCases requiredCalculation
          mismatchCalculation)

theorem polarization_argument_realizes_structural_replication_obstruction
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.LinearSuperpositionOutputCalculation)
    (apparatusCases : framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : framework.OutputMismatchCalculation) :
    framework.sharedReplicationModel
      |>.DirectStructuralLinearReplicationObstructionExplanationAt :=
  framework.sharedReplicationModel
    |>.nonvacuous_linear_replication_obstruction_realizes_structural_explanation
      (framework
        |>.polarization_argument_exhibits_nonvacuous_shared_replication_obstruction
          setup unique linearCalculation apparatusCases requiredCalculation
            mismatchCalculation)

theorem established_polarization_obstruction_realizes_every_shared_claim
    (framework : WoottersZurekFramework T)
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
    (framework : WoottersZurekFramework T) :
    LinearStateReplicationInterpretation
      WoottersZurekTheory WoottersZurekWorld
      T.Description T.System T.State T.Device T.MachineState T.Output
        T.Regime where
  theoryUsesLinearReplicationModel := fun theory model =>
    theory = .linearQuantumMechanics ∧
      model = framework.sharedReplicationModel
  linearReplicationModelRepresentsWorld := fun model world =>
    world = .selectedPhotonExperiment ∧
      model = framework.sharedReplicationModel
  theoryClaim := fun _ model claim =>
    framework.toLinearStateReplicationContext.SharedClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toLinearStateReplicationContext.SharedClaimHoldsAt model claim

theorem replication_model_inputs_establish_theory_model_grounding
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (unique : framework.UnitaryOutputUniqueness) :
    framework.toLinearStateReplicationContext
      |>.TheoryModelGroundingAt
        framework.toLinearStateReplicationInterpretation
        .linearQuantumMechanics .selectedPhotonExperiment
        framework.sharedReplicationModel := by
  let context := framework.toLinearStateReplicationContext
  let interpretation := framework.toLinearStateReplicationInterpretation
  apply
    context.theory_model_inputs_establish_grounding
      interpretation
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
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (unique : framework.UnitaryOutputUniqueness)
    (linearCalculation : framework.LinearSuperpositionOutputCalculation)
    (apparatusCases : framework.ApparatusRecordCaseCalculation)
    (requiredCalculation : framework.RequiredCloneOutputCalculation)
    (mismatchCalculation : framework.OutputMismatchCalculation) :
    framework.toLinearStateReplicationContext
      |>.TheoryModelGroundedLinearStateReplicationObstructionAt
        framework.toLinearStateReplicationInterpretation
        .linearQuantumMechanics .selectedPhotonExperiment
        framework.sharedReplicationModel := by
  exact
    framework.toLinearStateReplicationContext
      |>.established_obstruction_and_grounding_establish_grounded_obstruction
        framework.toLinearStateReplicationInterpretation
        (framework.arbitrary_polarization_amplifier_is_excluded
          setup unique linearCalculation apparatusCases requiredCalculation
            mismatchCalculation)
        (framework.replication_model_inputs_establish_theory_model_grounding
          setup unique)

theorem grounded_replication_obstruction_transfers_every_shared_claim
    (framework : WoottersZurekFramework T)
    (grounded :
      framework.toLinearStateReplicationContext
        |>.TheoryModelGroundedLinearStateReplicationObstructionAt
          framework.toLinearStateReplicationInterpretation
          .linearQuantumMechanics .selectedPhotonExperiment
          framework.sharedReplicationModel) :
    ∀ claim,
      (framework.toLinearStateReplicationContext
        |>.toTheoryModelContext
          framework.toLinearStateReplicationInterpretation
        |>.theoryEntails
          (LinearStateReplicationContext.replicationTheoryAt
            WoottersZurekTheory.linearQuantumMechanics
              framework.sharedReplicationModel) claim ()) ∧
      (framework.toLinearStateReplicationContext
        |>.toTheoryModelContext
          framework.toLinearStateReplicationInterpretation
        |>.trueIn
          (LinearStateReplicationContext.replicationWorldAt
            WoottersZurekWorld.selectedPhotonExperiment
              framework.sharedReplicationModel) claim ()) :=
  framework.toLinearStateReplicationContext
    |>.grounded_obstruction_transfers_all_claims_to_theory_and_world
      framework.toLinearStateReplicationInterpretation grounded

/-- Producing many copies would make the input state exactly ascertainable. -/
def StokesReadoutCalculation
    (framework : WoottersZurekFramework T) : Prop :=
  framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
      framework.sharedReplicationModel →
    framework.exactStateAscertainedByAmplificationAt
      framework.amplifier framework.photonSystem framework.selectedRegime

def EstablishedAmplificationReadoutConsequence
    (framework : WoottersZurekFramework T) : Prop :=
  framework.StokesReadoutCalculation ∧
    (framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
        framework.sharedReplicationModel →
      framework.exactStateAscertainedByAmplificationAt
        framework.amplifier framework.photonSystem framework.selectedRegime)

theorem stokes_calculation_establishes_readout_consequence
    (framework : WoottersZurekFramework T)
    (calculation : framework.StokesReadoutCalculation) :
    framework.EstablishedAmplificationReadoutConsequence :=
  ⟨calculation, calculation⟩

def EPRCloningProtocolSetup
    (framework : WoottersZurekFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.selectedRegime ∧
    framework.nonseparableEPRCorrelationAt
        framework.eprProtocol framework.selectedRegime ∧
      framework.remoteChoiceAvailableAt
          framework.linearMeasurementChoice framework.eprProtocol
            framework.selectedRegime ∧
        framework.remoteChoiceAvailableAt
            framework.circularMeasurementChoice framework.eprProtocol
              framework.selectedRegime ∧
          framework.choicesDistinctAt
            framework.linearMeasurementChoice
              framework.circularMeasurementChoice framework.selectedRegime

/-- Conditional signalling threat stated before the no-cloning result. -/
def CloningWouldEnableRemoteChoiceReadout
    (framework : WoottersZurekFramework T) : Prop :=
  framework.EPRCloningProtocolSetup →
    framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
        framework.sharedReplicationModel →
      framework.exactRemoteChoiceReadoutByCloningAt
        framework.eprProtocol framework.amplifier framework.selectedRegime

def RemoteChoiceReadoutWouldEnableSignalling
    (framework : WoottersZurekFramework T) : Prop :=
  framework.EPRCloningProtocolSetup →
    framework.exactRemoteChoiceReadoutByCloningAt
        framework.eprProtocol framework.amplifier framework.selectedRegime →
      framework.superluminalCommunicationByProtocolAt
        framework.eprProtocol framework.selectedRegime

/-- The selected protocol has no independent readout mechanism. -/
def ProtocolReadoutRequiresArbitraryReplication
    (framework : WoottersZurekFramework T) : Prop :=
  framework.EPRCloningProtocolSetup →
    framework.exactRemoteChoiceReadoutByCloningAt
        framework.eprProtocol framework.amplifier framework.selectedRegime →
      framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
        framework.sharedReplicationModel

def ProtocolSignallingRequiresRemoteReadout
    (framework : WoottersZurekFramework T) : Prop :=
  framework.EPRCloningProtocolSetup →
    framework.superluminalCommunicationByProtocolAt
        framework.eprProtocol framework.selectedRegime →
      framework.exactRemoteChoiceReadoutByCloningAt
        framework.eprProtocol framework.amplifier framework.selectedRegime

def EstablishedEPRCloningSchemeFailure
    (framework : WoottersZurekFramework T) : Prop :=
  framework.EPRCloningProtocolSetup ∧
    framework.CloningWouldEnableRemoteChoiceReadout ∧
      framework.RemoteChoiceReadoutWouldEnableSignalling ∧
        ¬framework.exactRemoteChoiceReadoutByCloningAt
          framework.eprProtocol framework.amplifier framework.selectedRegime ∧
        ¬framework.superluminalCommunicationByProtocolAt
          framework.eprProtocol framework.selectedRegime

theorem no_cloning_blocks_the_selected_epr_signalling_scheme
    (framework : WoottersZurekFramework T)
    (setup : framework.EPRCloningProtocolSetup)
    (conditionalReadout : framework.CloningWouldEnableRemoteChoiceReadout)
    (conditionalSignal : framework.RemoteChoiceReadoutWouldEnableSignalling)
    (readoutRequiresCloning : framework.ProtocolReadoutRequiresArbitraryReplication)
    (signalRequiresReadout : framework.ProtocolSignallingRequiresRemoteReadout)
    (noArbitraryReplication :
      ¬framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
        framework.sharedReplicationModel) :
    framework.EstablishedEPRCloningSchemeFailure := by
  have noReadout :
      ¬framework.exactRemoteChoiceReadoutByCloningAt
        framework.eprProtocol framework.amplifier
          framework.selectedRegime := by
    intro readout
    exact noArbitraryReplication (readoutRequiresCloning setup readout)
  have noSignal :
      ¬framework.superluminalCommunicationByProtocolAt
        framework.eprProtocol framework.selectedRegime := by
    intro signal
    exact noReadout (signalRequiresReadout setup signal)
  exact
    ⟨setup, conditionalReadout, conditionalSignal, noReadout, noSignal⟩

def SpecialStateScope
    (framework : WoottersZurekFramework T) : Prop :=
  framework.specialPairAmplificationNotExcludedAt
      framework.amplifier framework.verticalPolarization
        framework.horizontalPolarization framework.selectedRegime ∧
    framework.distinguishingMeasurementCanTriggerAmplificationAt
      framework.verticalPolarization framework.horizontalPolarization
        framework.selectedRegime

def AllQuantumSystemsGeneralization
    (framework : WoottersZurekFramework T) : Prop :=
  ¬framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
      framework.sharedReplicationModel →
    framework.sameLinearityArgumentAppliesToAllQuantumSystemsAt
      framework.selectedDescription framework.selectedRegime

def EstablishedScopeAssessment
    (framework : WoottersZurekFramework T) : Prop :=
  framework.SpecialStateScope ∧
    framework.sameLinearityArgumentAppliesToAllQuantumSystemsAt
      framework.selectedDescription framework.selectedRegime

theorem photon_obstruction_preserves_special_scope_and_generalizes
    (framework : WoottersZurekFramework T)
    (specialScope : framework.SpecialStateScope)
    (generalization : framework.AllQuantumSystemsGeneralization)
    (noArbitraryReplication :
      ¬framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
        framework.sharedReplicationModel) :
    framework.EstablishedScopeAssessment :=
  ⟨specialScope, generalization noArbitraryReplication⟩

def StimulatedEmissionSetup
    (framework : WoottersZurekFramework T) : Prop :=
  framework.stimulatedEmissionCanCopyInputPolarizationAt
    framework.stimulatedEmissionProcess framework.verticalPolarization
      framework.selectedRegime

/-- Milonni's unpublished calculation quoted by the paper. -/
def StimulatedEmissionNoiseCalculation
    (framework : WoottersZurekFramework T) : Prop :=
  framework.StimulatedEmissionSetup →
    framework.equalSpontaneousEmissionProbabilityAt
        framework.stimulatedEmissionProcess framework.selectedRegime ∧
      framework.spontaneousPhotonRandomPolarizationAt
        framework.stimulatedEmissionProcess framework.selectedRegime

/-- The imported source calculation retains actual one-photon probabilities. -/
theorem quoted_noise_calculation_retains_one_photon_equal_probabilities
    (framework : WoottersZurekFramework T)
    (setup : framework.StimulatedEmissionSetup)
    (noise : framework.StimulatedEmissionNoiseCalculation) :
    framework.incomingPhotonCountAt
        framework.stimulatedEmissionProcess framework.selectedRegime = 1 ∧
      0 < framework.stimulatedEmissionProbabilityValueAt
          framework.stimulatedEmissionProcess framework.selectedRegime ∧
        framework.stimulatedEmissionProbabilityValueAt
            framework.stimulatedEmissionProcess framework.selectedRegime ≤ 1 ∧
          framework.spontaneousEmissionProbabilityValueAt
              framework.stimulatedEmissionProcess framework.selectedRegime =
            framework.stimulatedEmissionProbabilityValueAt
              framework.stimulatedEmissionProcess framework.selectedRegime :=
  (noise setup).1

/-- Page 803 keeps both nontrivial randomness and input independence. -/
theorem quoted_noise_calculation_retains_input_independent_polarization
    (framework : WoottersZurekFramework T)
    (setup : framework.StimulatedEmissionSetup)
    (noise : framework.StimulatedEmissionNoiseCalculation) :
    0 < framework.spontaneousPolarizationProbabilityValueAt
          framework.stimulatedEmissionProcess framework.verticalPolarization
            framework.verticalPolarization framework.selectedRegime ∧
      0 < framework.spontaneousPolarizationProbabilityValueAt
          framework.stimulatedEmissionProcess framework.verticalPolarization
            framework.horizontalPolarization framework.selectedRegime ∧
        framework.spontaneousPolarizationProbabilityValueAt
              framework.stimulatedEmissionProcess
                framework.verticalPolarization framework.verticalPolarization
                  framework.selectedRegime +
            framework.spontaneousPolarizationProbabilityValueAt
              framework.stimulatedEmissionProcess
                framework.verticalPolarization framework.horizontalPolarization
                  framework.selectedRegime = 1 ∧
          ∀ input output,
            framework.stateOfAt input framework.photonSystem
                framework.selectedRegime →
              framework.stateOfAt output framework.photonSystem
                  framework.selectedRegime →
                framework.spontaneousPolarizationProbabilityValueAt
                    framework.stimulatedEmissionProcess input output
                      framework.selectedRegime =
                  framework.spontaneousPolarizationProbabilityValueAt
                    framework.stimulatedEmissionProcess
                      framework.verticalPolarization output
                        framework.selectedRegime :=
  (noise setup).2.2.2.2

def RandomEmissionPrecludesPerfectAmplification
    (framework : WoottersZurekFramework T) : Prop :=
  framework.equalSpontaneousEmissionProbabilityAt
      framework.stimulatedEmissionProcess framework.selectedRegime →
    framework.spontaneousPhotonRandomPolarizationAt
        framework.stimulatedEmissionProcess framework.selectedRegime →
      ¬framework.perfectQuantumAmplifierAt
        framework.stimulatedEmissionProcess framework.selectedRegime

def RandomCompanionPrediction
    (framework : WoottersZurekFramework T) : Prop :=
  framework.equalSpontaneousEmissionProbabilityAt
      framework.stimulatedEmissionProcess framework.selectedRegime →
    framework.spontaneousPhotonRandomPolarizationAt
        framework.stimulatedEmissionProcess framework.selectedRegime →
      framework.eachPerfectCloneHasRandomCompanionAt
        framework.stimulatedEmissionProcess framework.selectedRegime

def EstablishedStimulatedEmissionAssessment
    (framework : WoottersZurekFramework T) : Prop :=
  framework.StimulatedEmissionSetup ∧
    framework.equalSpontaneousEmissionProbabilityAt
        framework.stimulatedEmissionProcess framework.selectedRegime ∧
      framework.spontaneousPhotonRandomPolarizationAt
          framework.stimulatedEmissionProcess framework.selectedRegime ∧
        ¬framework.perfectQuantumAmplifierAt
            framework.stimulatedEmissionProcess framework.selectedRegime ∧
          framework.eachPerfectCloneHasRandomCompanionAt
              framework.stimulatedEmissionProcess framework.selectedRegime ∧
            framework.replicationExperimentUnderwayAt
              framework.stimulatedEmissionProcess framework.selectedRegime

theorem stimulated_emission_noise_precludes_perfect_amplification
    (framework : WoottersZurekFramework T)
    (setup : framework.StimulatedEmissionSetup)
    (noise : framework.StimulatedEmissionNoiseCalculation)
    (preclusion : framework.RandomEmissionPrecludesPerfectAmplification)
    (prediction : framework.RandomCompanionPrediction)
    (experiment :
      framework.replicationExperimentUnderwayAt
        framework.stimulatedEmissionProcess framework.selectedRegime) :
    framework.EstablishedStimulatedEmissionAssessment := by
  rcases noise setup with ⟨equalProbability, randomPolarization⟩
  exact
    ⟨setup, equalProbability, randomPolarization,
      preclusion equalProbability randomPolarization,
      prediction equalProbability randomPolarization, experiment⟩

/-- The final paper-local prediction counts actual clones and random photons. -/
theorem established_emission_assessment_retains_one_for_one_photon_counts
    (framework : WoottersZurekFramework T)
    (assessment : framework.EstablishedStimulatedEmissionAssessment) :
    framework.incomingPhotonCountAt
        framework.stimulatedEmissionProcess framework.selectedRegime = 1 ∧
      0 < framework.stimulatedEmissionProbabilityValueAt
          framework.stimulatedEmissionProcess framework.selectedRegime ∧
        framework.spontaneousEmissionProbabilityValueAt
            framework.stimulatedEmissionProcess framework.selectedRegime =
          framework.stimulatedEmissionProbabilityValueAt
            framework.stimulatedEmissionProcess framework.selectedRegime ∧
          0 < framework.stimulatedCloneCountAt
              framework.stimulatedEmissionProcess framework.selectedRegime ∧
            framework.randomSpontaneousPhotonCountAt
                framework.stimulatedEmissionProcess framework.selectedRegime =
              framework.stimulatedCloneCountAt
                framework.stimulatedEmissionProcess framework.selectedRegime := by
  obtain ⟨_, equalProbability, _, _, companion, _⟩ := assessment
  exact ⟨equalProbability.1, equalProbability.2.1,
    equalProbability.2.2.2, companion.1, companion.2.1⟩

def CompletePaperResult
    (framework : WoottersZurekFramework T) : Prop :=
  (framework.toLinearStateReplicationContext
      |>.EstablishedLinearStateReplicationObstructionAt
        framework.sharedReplicationModel) ∧
    framework.EstablishedEPRCloningSchemeFailure ∧
      framework.EstablishedScopeAssessment ∧
        framework.EstablishedStimulatedEmissionAssessment

theorem complete_logic_from_independent_routes
    (framework : WoottersZurekFramework T)
    (replicationObstruction :
      framework.toLinearStateReplicationContext
        |>.EstablishedLinearStateReplicationObstructionAt
          framework.sharedReplicationModel)
    (eprFailure : framework.EstablishedEPRCloningSchemeFailure)
    (scope : framework.EstablishedScopeAssessment)
    (emission : framework.EstablishedStimulatedEmissionAssessment) :
    framework.CompletePaperResult :=
  ⟨replicationObstruction, eprFailure, scope, emission⟩

namespace Countermodels

/-- Two actual complex photon branches, with coherence set by record overlap. -/
noncomputable def sourceReducedPhotonDensityMatrix
    (vertical horizontal : Real) (overlap : Complex) :
    Matrix (Fin 2) (Fin 2) Complex :=
  !![((vertical ^ 2 : Real) : Complex),
      ((vertical * horizontal : Real) : Complex) * overlap;
    ((vertical * horizontal : Real) : Complex) * star overlap,
      ((horizontal ^ 2 : Real) : Complex)]

noncomputable def coherentIdenticalRecordReadout :
    ApparatusRecordDensityReadout where
  verticalAmplitude := 3 / 5
  horizontalAmplitude := 4 / 5
  verticalRecordComponent := fun component => if component = 0 then 1 else 0
  horizontalRecordComponent := fun component => if component = 0 then 1 else 0
  recordOverlap := 1
  reducedPhotonDensity :=
    sourceReducedPhotonDensityMatrix (3 / 5) (4 / 5) 1
  reducedPhotonPurity := 1

noncomputable def phaseEquivalentUnequalRecordReadout :
    ApparatusRecordDensityReadout where
  verticalAmplitude := 3 / 5
  horizontalAmplitude := 4 / 5
  verticalRecordComponent := fun component => if component = 0 then 1 else 0
  horizontalRecordComponent := fun component => if component = 0 then -1 else 0
  recordOverlap := -1
  reducedPhotonDensity :=
    sourceReducedPhotonDensityMatrix (3 / 5) (4 / 5) (-1)
  reducedPhotonPurity := 1

noncomputable def orthogonalRecordReadout :
    ApparatusRecordDensityReadout where
  verticalAmplitude := 3 / 5
  horizontalAmplitude := 4 / 5
  verticalRecordComponent := fun component => if component = 0 then 1 else 0
  horizontalRecordComponent := fun component => if component = 1 then 1 else 0
  recordOverlap := 0
  reducedPhotonDensity :=
    sourceReducedPhotonDensityMatrix (3 / 5) (4 / 5) 0
  reducedPhotonPurity := 337 / 625

noncomputable def partiallyCoherentRecordReadout :
    ApparatusRecordDensityReadout where
  verticalAmplitude := 3 / 5
  horizontalAmplitude := 4 / 5
  verticalRecordComponent := fun component => if component = 0 then 1 else 0
  horizontalRecordComponent := fun component =>
    if component = 0 then ((3 / 5 : Real) : Complex)
    else ((4 / 5 : Real) : Complex)
  recordOverlap := ((3 / 5 : Real) : Complex)
  reducedPhotonDensity :=
    sourceReducedPhotonDensityMatrix (3 / 5) (4 / 5)
      ((3 / 5 : Real) : Complex)
  reducedPhotonPurity := 11017 / 15625

theorem identical_apparatus_records_realize_a_pure_reduced_photon_state :
    coherentIdenticalRecordReadout.SourceDomainAt ∧
      coherentIdenticalRecordReadout.SourceRecordOverlapAt ∧
        coherentIdenticalRecordReadout.SourceReducedPhotonDensityAt ∧
          coherentIdenticalRecordReadout.SourceReducedPhotonPurityAt ∧
            coherentIdenticalRecordReadout.reducedPhotonPurity = 1 := by
  norm_num [ApparatusRecordDensityReadout.SourceDomainAt,
    ApparatusRecordDensityReadout.SourceRecordOverlapAt,
    ApparatusRecordDensityReadout.SourceReducedPhotonDensityAt,
    ApparatusRecordDensityReadout.SourceReducedPhotonPurityAt,
    coherentIdenticalRecordReadout, sourceReducedPhotonDensityMatrix,
    Matrix.mul_apply, Fin.sum_univ_succ, Complex.normSq_apply,
    Complex.mul_re]; aesop

theorem orthogonal_apparatus_records_realize_a_genuinely_mixed_photon_state :
    orthogonalRecordReadout.SourceDomainAt ∧
      orthogonalRecordReadout.SourceRecordOverlapAt ∧
        orthogonalRecordReadout.SourceReducedPhotonDensityAt ∧
          orthogonalRecordReadout.SourceReducedPhotonPurityAt ∧
            orthogonalRecordReadout.OrthogonalRecordRaysAt ∧
              orthogonalRecordReadout.reducedPhotonPurity = 337 / 625 := by
  norm_num [ApparatusRecordDensityReadout.SourceDomainAt,
    ApparatusRecordDensityReadout.SourceRecordOverlapAt,
    ApparatusRecordDensityReadout.SourceReducedPhotonDensityAt,
    ApparatusRecordDensityReadout.SourceReducedPhotonPurityAt,
    ApparatusRecordDensityReadout.OrthogonalRecordRaysAt,
    orthogonalRecordReadout, sourceReducedPhotonDensityMatrix,
    Matrix.mul_apply, Fin.sum_univ_succ, Complex.normSq_apply,
    Complex.mul_re]; rfl

/-- Different record vectors can differ by a global phase and retain purity. -/
theorem unequal_phase_equivalent_records_do_not_imply_physical_decoherence :
    (phaseEquivalentUnequalRecordReadout.SourceDomainAt ∧
      phaseEquivalentUnequalRecordReadout.SourceRecordOverlapAt ∧
        phaseEquivalentUnequalRecordReadout.SourceReducedPhotonDensityAt ∧
          phaseEquivalentUnequalRecordReadout.SourceReducedPhotonPurityAt ∧
            phaseEquivalentUnequalRecordReadout.RawRecordVectorsUnequalAt ∧
              phaseEquivalentUnequalRecordReadout.RecordVectorsPhaseEquivalentAt ∧
                phaseEquivalentUnequalRecordReadout.reducedPhotonPurity = 1) ∧
      ¬phaseEquivalentUnequalRecordReadout.PhysicallyDistinctRecordRaysAt := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · norm_num [ApparatusRecordDensityReadout.SourceDomainAt,
        phaseEquivalentUnequalRecordReadout, Fin.sum_univ_succ,
        Complex.normSq_apply]; aesop
    · norm_num [ApparatusRecordDensityReadout.SourceRecordOverlapAt,
        phaseEquivalentUnequalRecordReadout, Fin.sum_univ_succ]
    · norm_num [ApparatusRecordDensityReadout.SourceReducedPhotonDensityAt,
        phaseEquivalentUnequalRecordReadout, sourceReducedPhotonDensityMatrix]
    · constructor
      · norm_num [phaseEquivalentUnequalRecordReadout,
          sourceReducedPhotonDensityMatrix, Matrix.mul_apply,
          Fin.sum_univ_succ, Complex.mul_re]; rfl
      · change
          (1 : Real) =
            (3 / 5 : Real) ^ 4 + (4 / 5 : Real) ^ 4 +
              2 * (3 / 5 : Real) ^ 2 * (4 / 5 : Real) ^ 2 *
                Complex.normSq (-1 : Complex)
        have phaseNorm : Complex.normSq (-1 : Complex) = 1 := by
          norm_num [Complex.normSq_apply]
          rfl
        rw [phaseNorm]
        norm_num
    · refine ⟨0, ?_⟩
      norm_num [phaseEquivalentUnequalRecordReadout]
    · refine ⟨-1, ?_, ?_⟩
      · norm_num [Complex.normSq_apply]
        rfl
      · intro component
        fin_cases component <;>
          norm_num [phaseEquivalentUnequalRecordReadout]
  · norm_num [ApparatusRecordDensityReadout.PhysicallyDistinctRecordRaysAt,
      phaseEquivalentUnequalRecordReadout, Complex.normSq_apply]; rfl

/-- Distinguishable but nonorthogonal records preserve measurable coherence. -/
theorem nonorthogonal_distinct_records_retain_off_diagonal_photon_coherence :
    (partiallyCoherentRecordReadout.SourceDomainAt ∧
      partiallyCoherentRecordReadout.SourceRecordOverlapAt ∧
        partiallyCoherentRecordReadout.SourceReducedPhotonDensityAt ∧
          partiallyCoherentRecordReadout.SourceReducedPhotonPurityAt ∧
            partiallyCoherentRecordReadout.PhysicallyDistinctRecordRaysAt) ∧
      ¬(partiallyCoherentRecordReadout.reducedPhotonDensity 0 1 = 0) := by
  constructor
  · norm_num [ApparatusRecordDensityReadout.SourceDomainAt,
      ApparatusRecordDensityReadout.SourceRecordOverlapAt,
      ApparatusRecordDensityReadout.SourceReducedPhotonDensityAt,
      ApparatusRecordDensityReadout.SourceReducedPhotonPurityAt,
      ApparatusRecordDensityReadout.PhysicallyDistinctRecordRaysAt,
      partiallyCoherentRecordReadout, sourceReducedPhotonDensityMatrix,
      Matrix.mul_apply, Fin.sum_univ_succ, Complex.normSq_apply,
      Complex.mul_re, Complex.conj_ofReal, Complex.conj_ofNat]; rfl
  · norm_num [partiallyCoherentRecordReadout,
      sourceReducedPhotonDensityMatrix]

/-- A mixed reduced state does not require perfectly orthogonal records. -/
theorem physically_distinct_record_rays_need_not_be_orthogonal :
    (partiallyCoherentRecordReadout.SourceDomainAt ∧
      partiallyCoherentRecordReadout.SourceRecordOverlapAt ∧
        partiallyCoherentRecordReadout.SourceReducedPhotonDensityAt ∧
          partiallyCoherentRecordReadout.PhysicallyDistinctRecordRaysAt) ∧
      ¬partiallyCoherentRecordReadout.OrthogonalRecordRaysAt := by
  have source :=
    nonorthogonal_distinct_records_retain_off_diagonal_photon_coherence.1
  constructor
  · exact ⟨source.1, source.2.1, source.2.2.1, source.2.2.2.2⟩
  · norm_num [ApparatusRecordDensityReadout.OrthogonalRecordRaysAt,
      partiallyCoherentRecordReadout]

noncomputable def incorrectRecordOverlapReadout :
    ApparatusRecordDensityReadout :=
  { coherentIdenticalRecordReadout with
    recordOverlap := 0
    reducedPhotonDensity :=
      sourceReducedPhotonDensityMatrix (3 / 5) (4 / 5) 0 }

/-- Normalized record vectors and a density formula do not fix a fake overlap. -/
theorem normalized_records_do_not_supply_their_actual_inner_product :
    (incorrectRecordOverlapReadout.SourceDomainAt ∧
      incorrectRecordOverlapReadout.SourceReducedPhotonDensityAt) ∧
        ¬incorrectRecordOverlapReadout.SourceRecordOverlapAt := by
  constructor
  · norm_num [ApparatusRecordDensityReadout.SourceDomainAt,
      ApparatusRecordDensityReadout.SourceReducedPhotonDensityAt,
      incorrectRecordOverlapReadout, coherentIdenticalRecordReadout,
      sourceReducedPhotonDensityMatrix, Fin.sum_univ_succ,
      Complex.normSq_apply]; rfl
  · norm_num [ApparatusRecordDensityReadout.SourceRecordOverlapAt,
      incorrectRecordOverlapReadout, coherentIdenticalRecordReadout,
      Fin.sum_univ_succ]

noncomputable def incorrectReducedDensityReadout :
    ApparatusRecordDensityReadout :=
  { coherentIdenticalRecordReadout with reducedPhotonDensity := 0 }

/-- An actual record overlap still does not supply the partial-trace matrix. -/
theorem record_inner_product_does_not_supply_reduced_photon_density_matrix :
    (incorrectReducedDensityReadout.SourceDomainAt ∧
      incorrectReducedDensityReadout.SourceRecordOverlapAt) ∧
        ¬incorrectReducedDensityReadout.SourceReducedPhotonDensityAt := by
  constructor
  · norm_num [ApparatusRecordDensityReadout.SourceDomainAt,
      ApparatusRecordDensityReadout.SourceRecordOverlapAt,
      incorrectReducedDensityReadout, coherentIdenticalRecordReadout,
      Fin.sum_univ_succ, Complex.normSq_apply]; rfl
  · intro density
    have diagonal := density.1
    norm_num [incorrectReducedDensityReadout, coherentIdenticalRecordReadout]
      at diagonal

noncomputable def incorrectReducedPurityReadout :
    ApparatusRecordDensityReadout :=
  { coherentIdenticalRecordReadout with reducedPhotonPurity := 337 / 625 }

/-- Even the correct reduced density matrix does not supply a false purity. -/
theorem reduced_density_matrix_does_not_supply_its_reported_purity :
    (incorrectReducedPurityReadout.SourceDomainAt ∧
      incorrectReducedPurityReadout.SourceRecordOverlapAt ∧
        incorrectReducedPurityReadout.SourceReducedPhotonDensityAt) ∧
      ¬incorrectReducedPurityReadout.SourceReducedPhotonPurityAt := by
  constructor
  · exact
      ⟨identical_apparatus_records_realize_a_pure_reduced_photon_state.1,
        identical_apparatus_records_realize_a_pure_reduced_photon_state.2.1,
        identical_apparatus_records_realize_a_pure_reduced_photon_state.2.2.1⟩
  · intro purity
    have analytic := purity.2
    norm_num [incorrectReducedPurityReadout, coherentIdenticalRecordReadout,
      Complex.normSq_apply] at analytic
    have contradiction : (337 / 625 : Real) ≠ 1 := by norm_num
    exact contradiction analytic

/-- Equal polarization populations do not distinguish a pure state from a mix. -/
theorem identical_photon_populations_do_not_determine_apparatus_coherence :
    (coherentIdenticalRecordReadout.SourceReducedPhotonDensityAt ∧
      orthogonalRecordReadout.SourceReducedPhotonDensityAt ∧
        coherentIdenticalRecordReadout.reducedPhotonDensity 0 0 =
          orthogonalRecordReadout.reducedPhotonDensity 0 0 ∧
        coherentIdenticalRecordReadout.reducedPhotonDensity 1 1 =
          orthogonalRecordReadout.reducedPhotonDensity 1 1) ∧
      ¬(coherentIdenticalRecordReadout.reducedPhotonPurity =
        orthogonalRecordReadout.reducedPhotonPurity) := by
  constructor
  · exact
      ⟨identical_apparatus_records_realize_a_pure_reduced_photon_state.2.2.1,
        orthogonal_apparatus_records_realize_a_genuinely_mixed_photon_state.2.2.1,
        rfl, rfl⟩
  · norm_num [coherentIdenticalRecordReadout, orthogonalRecordReadout]

/-- Two polarization outcomes and actual photon counts retain p. 803's data. -/
structure ReducedEmissionReadout where
  incomingPhotonCount : Nat
  stimulatedProbability : Real
  spontaneousProbability : Real
  verticalInputVerticalOutputProbability : Real
  verticalInputHorizontalOutputProbability : Real
  horizontalInputVerticalOutputProbability : Real
  horizontalInputHorizontalOutputProbability : Real
  stimulatedCloneCount : Nat
  randomSpontaneousPhotonCount : Nat

def ReducedEmissionReadout.EqualNonzeroEmissionProbabilities
    (readout : ReducedEmissionReadout) : Prop :=
  0 < readout.stimulatedProbability ∧
    readout.stimulatedProbability ≤ 1 ∧
      readout.spontaneousProbability = readout.stimulatedProbability

def ReducedEmissionReadout.OnePhotonEqualEmissionProbabilities
    (readout : ReducedEmissionReadout) : Prop :=
  readout.incomingPhotonCount = 1 ∧
    readout.EqualNonzeroEmissionProbabilities

def ReducedEmissionReadout.InputIndependentRandomPolarization
    (readout : ReducedEmissionReadout) : Prop :=
  0 < readout.verticalInputVerticalOutputProbability ∧
    0 < readout.verticalInputHorizontalOutputProbability ∧
      readout.verticalInputVerticalOutputProbability +
          readout.verticalInputHorizontalOutputProbability = 1 ∧
        readout.horizontalInputVerticalOutputProbability =
            readout.verticalInputVerticalOutputProbability ∧
          readout.horizontalInputHorizontalOutputProbability =
            readout.verticalInputHorizontalOutputProbability

def ReducedEmissionReadout.OneRandomCompanionPerActualClone
    (readout : ReducedEmissionReadout) : Prop :=
  0 < readout.stimulatedCloneCount ∧
    readout.randomSpontaneousPhotonCount = readout.stimulatedCloneCount ∧
      readout.InputIndependentRandomPolarization

noncomputable def equalEmissionWithTwoIncomingPhotons :
    ReducedEmissionReadout where
  incomingPhotonCount := 2
  stimulatedProbability := 1 / 4
  spontaneousProbability := 1 / 4
  verticalInputVerticalOutputProbability := 1 / 2
  verticalInputHorizontalOutputProbability := 1 / 2
  horizontalInputVerticalOutputProbability := 1 / 2
  horizontalInputHorizontalOutputProbability := 1 / 2
  stimulatedCloneCount := 1
  randomSpontaneousPhotonCount := 1

theorem equal_probabilities_do_not_supply_one_incoming_photon :
    equalEmissionWithTwoIncomingPhotons.EqualNonzeroEmissionProbabilities ∧
      ¬equalEmissionWithTwoIncomingPhotons.OnePhotonEqualEmissionProbabilities := by
  norm_num [ReducedEmissionReadout.EqualNonzeroEmissionProbabilities,
    ReducedEmissionReadout.OnePhotonEqualEmissionProbabilities,
    equalEmissionWithTwoIncomingPhotons]

noncomputable def equalQuarterEmissionWithMissingCompanion :
    ReducedEmissionReadout where
  incomingPhotonCount := 1
  stimulatedProbability := 1 / 4
  spontaneousProbability := 1 / 4
  verticalInputVerticalOutputProbability := 1 / 2
  verticalInputHorizontalOutputProbability := 1 / 2
  horizontalInputVerticalOutputProbability := 1 / 2
  horizontalInputHorizontalOutputProbability := 1 / 2
  stimulatedCloneCount := 1
  randomSpontaneousPhotonCount := 0

theorem equal_one_photon_probabilities_need_not_be_one_half :
    equalQuarterEmissionWithMissingCompanion.OnePhotonEqualEmissionProbabilities ∧
      ¬(equalQuarterEmissionWithMissingCompanion.stimulatedProbability =
        (1 / 2 : Real)) := by
  norm_num [ReducedEmissionReadout.OnePhotonEqualEmissionProbabilities,
    ReducedEmissionReadout.EqualNonzeroEmissionProbabilities,
    equalQuarterEmissionWithMissingCompanion]

noncomputable def inputDependentEqualEmission : ReducedEmissionReadout where
  incomingPhotonCount := 1
  stimulatedProbability := 1 / 4
  spontaneousProbability := 1 / 4
  verticalInputVerticalOutputProbability := 1
  verticalInputHorizontalOutputProbability := 0
  horizontalInputVerticalOutputProbability := 0
  horizontalInputHorizontalOutputProbability := 1
  stimulatedCloneCount := 1
  randomSpontaneousPhotonCount := 1

theorem equal_probabilities_do_not_make_spontaneous_polarization_random :
    inputDependentEqualEmission.OnePhotonEqualEmissionProbabilities ∧
      ¬inputDependentEqualEmission.InputIndependentRandomPolarization := by
  norm_num [ReducedEmissionReadout.OnePhotonEqualEmissionProbabilities,
    ReducedEmissionReadout.EqualNonzeroEmissionProbabilities,
    ReducedEmissionReadout.InputIndependentRandomPolarization,
    inputDependentEqualEmission]

theorem equal_random_emission_does_not_supply_one_for_one_companions :
    equalQuarterEmissionWithMissingCompanion.OnePhotonEqualEmissionProbabilities ∧
      equalQuarterEmissionWithMissingCompanion.InputIndependentRandomPolarization ∧
        ¬equalQuarterEmissionWithMissingCompanion.OneRandomCompanionPerActualClone := by
  norm_num [ReducedEmissionReadout.OnePhotonEqualEmissionProbabilities,
    ReducedEmissionReadout.EqualNonzeroEmissionProbabilities,
    ReducedEmissionReadout.InputIndependentRandomPolarization,
    ReducedEmissionReadout.OneRandomCompanionPerActualClone,
    equalQuarterEmissionWithMissingCompanion]

noncomputable def equalRandomEmissionWithoutActualClones :
    ReducedEmissionReadout where
  incomingPhotonCount := 1
  stimulatedProbability := 1 / 4
  spontaneousProbability := 1 / 4
  verticalInputVerticalOutputProbability := 1 / 2
  verticalInputHorizontalOutputProbability := 1 / 2
  horizontalInputVerticalOutputProbability := 1 / 2
  horizontalInputHorizontalOutputProbability := 1 / 2
  stimulatedCloneCount := 0
  randomSpontaneousPhotonCount := 0

theorem matching_zero_counts_do_not_realize_random_companions :
    equalRandomEmissionWithoutActualClones.OnePhotonEqualEmissionProbabilities ∧
      equalRandomEmissionWithoutActualClones.InputIndependentRandomPolarization ∧
        equalRandomEmissionWithoutActualClones.randomSpontaneousPhotonCount =
            equalRandomEmissionWithoutActualClones.stimulatedCloneCount ∧
          ¬equalRandomEmissionWithoutActualClones.OneRandomCompanionPerActualClone := by
  norm_num [ReducedEmissionReadout.OnePhotonEqualEmissionProbabilities,
    ReducedEmissionReadout.EqualNonzeroEmissionProbabilities,
    ReducedEmissionReadout.InputIndependentRandomPolarization,
    ReducedEmissionReadout.OneRandomCompanionPerActualClone,
    equalRandomEmissionWithoutActualClones]

theorem copying_selected_polarizations_is_not_arbitrary_replication
    (framework : WoottersZurekFramework T)
    (setup : framework.PolarizationAmplifierSetup)
    (established :
      framework.toLinearStateReplicationContext
        |>.EstablishedLinearStateReplicationObstructionAt
          framework.sharedReplicationModel) :
    framework.sharedReplicationModel.ReplicatesSelectedStateAt
        framework.verticalPolarization ∧
      framework.sharedReplicationModel.ReplicatesSelectedStateAt
          framework.horizontalPolarization ∧
        ¬(framework.toLinearStateReplicationContext.ArbitraryStateReplicatorAt
          framework.sharedReplicationModel) :=
  ⟨setup.2.2.2.2.2.2.2.1, setup.2.2.2.2.2.2.2.2,
    framework.toLinearStateReplicationContext
      |>.established_obstruction_excludes_arbitrary_state_replication
        established⟩

theorem the_coherent_pair_is_pure_but_its_photon_marginal_is_mixed :
    IsPure coherentIdenticalRecordReadout.actualPhotonPairDensity ∧
      IsDensity (partialTraceRight coherentIdenticalRecordReadout.actualPhotonPairDensity) ∧
      TwoBranchRecordState.purity (partialTraceRight coherentIdenticalRecordReadout.actualPhotonPairDensity) =
        337 / 625 ∧
      ¬IsPure (partialTraceRight coherentIdenticalRecordReadout.actualPhotonPairDensity) := by
  have domain := identical_apparatus_records_realize_a_pure_reduced_photon_state.1
  have pure := coherentIdenticalRecordReadout.identical_apparatus_records_leave_the_pair_pure domain rfl
  have purity : TwoBranchRecordState.purity
      (partialTraceRight coherentIdenticalRecordReadout.actualPhotonPairDensity) = 337 / 625 := by
    rw [coherentIdenticalRecordReadout.one_photon_marginal_has_only_branch_populations domain]
    norm_num [TwoBranchRecordState.purity, Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, ApparatusRecordDensityReadout.toRecordState,
      TwoBranchRecordState.weight, coherentIdenticalRecordReadout]
  refine ⟨pure, partialTraceRight_preserves_density pure.1, purity, ?_⟩
  intro marginalPure
  have one : TwoBranchRecordState.purity
      (partialTraceRight coherentIdenticalRecordReadout.actualPhotonPairDensity) = 1 := by
    simp [TwoBranchRecordState.purity, marginalPure.2, marginalPure.1.2]
  linarith

theorem a_pure_symmetric_photon_pair_need_not_be_a_perfect_clone :
    IsPure coherentIdenticalRecordReadout.actualPhotonPairDensity ∧
      ¬coherentIdenticalRecordReadout.actualPhotonPairDensity = perfectCloneDensity (3 / 5) (4 / 5) :=
  ⟨the_coherent_pair_is_pure_but_its_photon_marginal_is_mixed.1,
    actual_linear_pair_and_perfect_clone_are_distinct _
      identical_apparatus_records_realize_a_pure_reduced_photon_state.1⟩

theorem one_photon_diagonality_does_not_erase_pair_coherence :
    (partialTraceRight coherentIdenticalRecordReadout.actualPhotonPairDensity) 0 1 = 0 ∧
      ¬coherentIdenticalRecordReadout.actualPhotonPairDensity (0, 0) (1, 1) = 0 := by
  have domain := identical_apparatus_records_realize_a_pure_reduced_photon_state.1
  constructor
  · rw [coherentIdenticalRecordReadout.one_photon_marginal_has_only_branch_populations domain]
    simp
  · rw [coherentIdenticalRecordReadout.actual_photon_pair_entry]
    norm_num [TwoBranchRecordState.reduced_entry, ApparatusRecordDensityReadout.toRecordState,
      coherentIdenticalRecordReadout, Fin.sum_univ_two, map_ofNat]

/-- The paper's two verbal cases require a distinction between vectors and rays. -/
theorem the_two_record_cases_are_not_exhaustive :
    phaseEquivalentUnequalRecordReadout.SourceDomainAt ∧
      ¬((phaseEquivalentUnequalRecordReadout.verticalRecordComponent =
          phaseEquivalentUnequalRecordReadout.horizontalRecordComponent) ∨
        phaseEquivalentUnequalRecordReadout.PhysicallyDistinctRecordRaysAt) := by
  have retained := unequal_phase_equivalent_records_do_not_imply_physical_decoherence
  refine ⟨retained.1.1, ?_⟩
  intro cases
  rcases cases with equal | different
  · obtain ⟨component, unequal⟩ := retained.1.2.2.2.2.1
    exact unequal (congrFun equal component)
  · exact retained.2 different

theorem phase_equivalent_unequal_records_give_an_actual_pure_nonclone_pair :
    (phaseEquivalentUnequalRecordReadout.SourceDomainAt ∧
      IsPure phaseEquivalentUnequalRecordReadout.actualPhotonPairDensity) ∧
      phaseEquivalentUnequalRecordReadout.actualPhotonPairDensity ≠
        perfectCloneDensity phaseEquivalentUnequalRecordReadout.verticalAmplitude
          phaseEquivalentUnequalRecordReadout.horizontalAmplitude := by
  have retained := unequal_phase_equivalent_records_do_not_imply_physical_decoherence
  have domain := retained.1.1
  have block := phaseEquivalentUnequalRecordReadout.source_density_is_actual_reduced_block
    domain retained.1.2.1 retained.1.2.2.1
  refine ⟨⟨domain, ?_⟩, actual_linear_pair_and_perfect_clone_are_distinct _ domain⟩
  apply phaseEquivalentUnequalRecordReadout.pure_compressed_state_gives_a_pure_pair domain
  refine ⟨phaseEquivalentUnequalRecordReadout.toRecordState.actual_reduced_state_is_density
    (phaseEquivalentUnequalRecordReadout.source_domain_normalizes_actual_records domain), ?_⟩
  rw [← block]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseEquivalentUnequalRecordReadout, sourceReducedPhotonDensityMatrix,
      Matrix.mul_apply, Fin.sum_univ_two]

end Countermodels

end WoottersZurekFramework

end PhysicsLogic.Papers.WoottersZurek1982
