import PhysicsLogic.Framework.EntropyProductionFluctuationSymmetry
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Gallavotti and Cohen 1995

This module parses the original four-page Letter on dynamical ensembles in
nonequilibrium statistical mechanics.  It separates the thermostatted-fluid
model, the unproved chaotic-hypothesis application, imported Anosov/SRB and
Markov-partition mathematics, the time-reversal fluctuation calculation, the
comparison with the earlier simulation, and the proposed fluid extension.

The many-particle fluid is not proved hyperbolic in the paper.  The resulting
probability ratio is leading order at long observation time, with a bounded
correction, rather than an exact finite-time identity.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GallavottiCohen1995

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uDynamics uPhaseSpace uPhasePoint uAttractor uManifold uPartition
  uTile uWeight uProduction uProbability uTime uCorrection uExperiment

inductive Regime where
  | dissipativeSteadyState
  | chaoticHypothesis
  | longObservation
  | fluidExtension
deriving DecidableEq, Repr

inductive Theory where
  | chaoticNonequilibriumStatistics
deriving DecidableEq, Repr

inductive World where
  | selectedShearingFluid
deriving DecidableEq, Repr

/-- GC's typed source for the shared leading probability-ratio inference. -/
inductive GCLeadingProbabilityRatioDerivation where
  | srbMarkovPartitionTimeReversalWeightRatio
deriving DecidableEq, Repr

/--
Physical Review Letters p. 2695, equations (2)-(3), as a finite
Markov-partition readout. The interval is the selected even window from
-tau/2 through tau/2 - 1; the actual Markov refinement, unstable Jacobians,
and limiting SRB theorem remain imported mathematics.
-/
structure SRBFinitePartitionFormulaReadout where
  halfObservationWindow : Nat
  tileCount : Nat
  tileWeightValueAt : Nat -> Real
  inverseUnstableExpansionValueAt : Nat -> Int -> Real
  observableValueAt : Nat -> Real
  finiteSrbAverageValue : Real

namespace SRBFinitePartitionFormulaReadout

/-- The integer indices in GC's equation (2) for the selected even window. -/
def WindowIndices (readout : SRBFinitePartitionFormulaReadout) : Finset Int :=
  Finset.Icc (-(readout.halfObservationWindow : Int))
    ((readout.halfObservationWindow : Int) - 1)

/--
The finite partition is nonempty, and every retained unstable factor and
normalized tile weight is positive on its declared index domain.
-/
def FormulaDomainAt
    (readout : SRBFinitePartitionFormulaReadout) : Prop :=
  0 < readout.halfObservationWindow /\
    0 < readout.tileCount /\
      (forall j, j < readout.tileCount -> 0 < readout.tileWeightValueAt j) /\
        forall j k,
          j < readout.tileCount ->
            k ∈ readout.WindowIndices ->
              0 < readout.inverseUnstableExpansionValueAt j k

/--
Journal p. 2695, equation (2):
the weight of every refined tile is the product of inverse unstable
expansion factors along the selected finite orbit segment.
-/
def EquationTwoInverseUnstableWeightAt
    (readout : SRBFinitePartitionFormulaReadout) : Prop :=
  forall j,
    j < readout.tileCount ->
      readout.tileWeightValueAt j =
        Finset.prod readout.WindowIndices
          (fun k => readout.inverseUnstableExpansionValueAt j k)

/--
Journal p. 2695, equation (3):
the finite SRB expectation is the weight-normalized tile sum.
-/
def EquationThreeFiniteSrbAverageAt
    (readout : SRBFinitePartitionFormulaReadout) : Prop :=
  readout.finiteSrbAverageValue =
    Finset.sum (Finset.range readout.tileCount)
        (fun j => readout.tileWeightValueAt j * readout.observableValueAt j) /
      Finset.sum (Finset.range readout.tileCount)
        (fun j => readout.tileWeightValueAt j)

def SourceFormulaAt
    (readout : SRBFinitePartitionFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwoInverseUnstableWeightAt /\
      readout.EquationThreeFiniteSrbAverageAt

/--
For a one-tile refinement, the normalized equation-(3) average reduces to
that tile's observable value; the positive weight prevents a vacuous zero
denominator.
-/
theorem equation_three_one_tile_returns_its_observable
    (readout : SRBFinitePartitionFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (oneTile : readout.tileCount = 1) :
    readout.finiteSrbAverageValue = readout.observableValueAt 0 := by
  rcases formula with ⟨domain, _equationTwo, equationThree⟩
  rcases domain with ⟨_window, _tiles, positiveWeights, _factors⟩
  have weightPositive : 0 < readout.tileWeightValueAt 0 := by
    apply positiveWeights 0
    simp [oneTile]
  have weightNonzero : readout.tileWeightValueAt 0 ≠ 0 :=
    ne_of_gt weightPositive
  simpa [EquationThreeFiniteSrbAverageAt, oneTile, weightNonzero]
    using equationThree

namespace Countermodels

def NamedSRBConstructionAt
    (readout : SRBFinitePartitionFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedSRBConstruction : SRBFinitePartitionFormulaReadout where
  halfObservationWindow := 1
  tileCount := 1
  tileWeightValueAt := fun _ => 1
  inverseUnstableExpansionValueAt := fun _ _ => 1
  observableValueAt := fun _ => 1
  finiteSrbAverageValue := 0

/--
A named SRB construction can satisfy the finite positive domain while failing
the printed normalized average; the label does not supply equations (2)-(3).
-/
theorem named_srb_construction_does_not_supply_equations_two_and_three :
    NamedSRBConstructionAt wrongNamedSRBConstruction /\
      wrongNamedSRBConstruction.FormulaDomainAt /\
        Not wrongNamedSRBConstruction.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedSRBConstructionAt, FormulaDomainAt,
      wrongNamedSRBConstruction]
  · norm_num [FormulaDomainAt, wrongNamedSRBConstruction]
  · intro formula
    have equationThree := formula.2.2
    norm_num [EquationThreeFiniteSrbAverageAt, wrongNamedSRBConstruction]
      at equationThree

end Countermodels

end SRBFinitePartitionFormulaReadout

/-- Finite refined-tile data for p. 2696. The SRB tile probabilities are
separate from the inverse-unstable-Jacobian weights; the two comparisons in
the source are not identified. Transverse volume factors convert the
stable/unstable surface Jacobians to the full phase-volume Jacobian. -/
structure FiniteFluctuationWeights (partition : SRBFinitePartitionFormulaReadout) where
  reverseIndex : Fin partition.tileCount -> Fin partition.tileCount
  selectedEvent : Finset (Fin partition.tileCount)
  normalizedFluctuationValueAt : Fin partition.tileCount -> Real
  stableExpansionProductValueAt : Fin partition.tileCount -> Real
  initialTransverseVolumeFactorValueAt : Fin partition.tileCount -> Real
  finalTransverseVolumeFactorValueAt : Fin partition.tileCount -> Real
  srbTileProbabilityValueAt : Fin partition.tileCount -> Real
  angularLowerBound : Real
  angularUpperBound : Real
  measureLowerBound : Real
  measureUpperBound : Real

namespace FiniteFluctuationWeights

noncomputable section

variable {partition : SRBFinitePartitionFormulaReadout}

def finiteModel (data : FiniteFluctuationWeights partition) :
    WeightedReversalEvents.Model (Fin partition.tileCount) where
  weight := fun index => partition.tileWeightValueAt index.val
  reverse := data.reverseIndex

def srbModel (data : FiniteFluctuationWeights partition) :
    WeightedReversalEvents.Model (Fin partition.tileCount) :=
  data.finiteModel.reweight data.srbTileProbabilityValueAt

def angularFactor (data : FiniteFluctuationWeights partition) (index : Fin partition.tileCount) : Real :=
  data.finalTransverseVolumeFactorValueAt index / data.initialTransverseVolumeFactorValueAt index

def correctionLower (data : FiniteFluctuationWeights partition) : Real :=
  data.measureLowerBound / data.measureUpperBound * data.angularLowerBound

def correctionUpper (data : FiniteFluctuationWeights partition) : Real :=
  data.measureUpperBound / data.measureLowerBound * data.angularUpperBound

def computedCorrection (data : FiniteFluctuationWeights partition) (fluctuation scale : Real) : Real :=
  data.srbModel.correctionFactor data.selectedEvent (fluctuation * scale)

def logCorrectionBound (data : FiniteFluctuationWeights partition) : Real :=
  WeightedReversalEvents.correctionLogRadius data.correctionLower data.correctionUpper

def finiteResolutionError (data : FiniteFluctuationWeights partition)
    (reference lower upper scale : Real) : Real :=
  data.logCorrectionBound + |scale| * WeightedReversalEvents.windowReferenceRadius lower upper reference

/-- The exact-value class is the finite representative idealization in
equations (4)-(5). A finite experimental bin does not satisfy this condition
merely by having center p; its resolution error needs separate control. -/
def PairingAndSelectionAt (data : FiniteFluctuationWeights partition) (fluctuation : Real) : Prop :=
  Function.Involutive data.reverseIndex ∧ data.selectedEvent.Nonempty ∧
    (∀ index, data.normalizedFluctuationValueAt (data.reverseIndex index) =
      -data.normalizedFluctuationValueAt index) ∧
      ∀ index, index ∈ data.selectedEvent ↔ data.normalizedFluctuationValueAt index = fluctuation

/-- The determinant calculation and time-reversed stable/unstable identity
remain explicit. The final/initial transverse factor is bounded, not set
to one. These are selected-window inputs, not uniform-in-time conclusions. -/
def JacobianAndAngleInputsAt (data : FiniteFluctuationWeights partition) (scale : Real) : Prop :=
  0 < data.angularLowerBound ∧ 0 < data.angularUpperBound ∧
    ∀ index ∈ data.selectedEvent,
      0 < data.initialTransverseVolumeFactorValueAt index ∧
        0 < data.finalTransverseVolumeFactorValueAt index ∧
          data.finiteModel.weight (data.reverseIndex index) = data.stableExpansionProductValueAt index ∧
            (data.finiteModel.weight index)⁻¹ * data.stableExpansionProductValueAt index *
                data.angularFactor index = Real.exp (-(data.normalizedFluctuationValueAt index * scale)) ∧
              data.angularLowerBound ≤ data.angularFactor index ∧ data.angularFactor index ≤ data.angularUpperBound

/-- The first correction on p. 2696 compares true SRB tile probabilities
with normalized finite-partition weights. Weak convergence of averages is
not used to supply this estimate for the time-dependent observable. -/
def SRBProbabilityComparisonAt (data : FiniteFluctuationWeights partition) : Prop :=
  0 < data.measureLowerBound ∧ 0 < data.measureUpperBound ∧
    (∑ index, data.srbTileProbabilityValueAt index) = 1 ∧
      ∀ index,
        data.measureLowerBound * (data.finiteModel.weight index / data.finiteModel.totalWeight) ≤
            data.srbTileProbabilityValueAt index ∧
          data.srbTileProbabilityValueAt index ≤
            data.measureUpperBound * (data.finiteModel.weight index / data.finiteModel.totalWeight)

def PhysicalInputsAt (data : FiniteFluctuationWeights partition) (fluctuation scale : Real) : Prop :=
  partition.SourceFormulaAt ∧ data.PairingAndSelectionAt fluctuation ∧
    data.JacobianAndAngleInputsAt scale ∧ data.SRBProbabilityComparisonAt

/-- A genuine finite interval, distinct from the exact-value representatives
used in the printed sums. Its reflected interval has endpoints -upper,-lower. -/
def BinPairingAndSelectionAt (data : FiniteFluctuationWeights partition) (lower upper : Real) : Prop :=
  lower ≤ upper ∧ Function.Involutive data.reverseIndex ∧ data.selectedEvent.Nonempty ∧
    (∀ index, data.normalizedFluctuationValueAt (data.reverseIndex index) =
      -data.normalizedFluctuationValueAt index) ∧
      data.selectedEvent = WeightedReversalEvents.observationWindow data.normalizedFluctuationValueAt lower upper

def FiniteBinPhysicalInputsAt (data : FiniteFluctuationWeights partition) (lower upper scale : Real) : Prop :=
  partition.SourceFormulaAt ∧ data.BinPairingAndSelectionAt lower upper ∧
    data.JacobianAndAngleInputsAt scale ∧ data.SRBProbabilityComparisonAt

/-- The p. 2696 interval notation is preserved literally. For nonzero width
this is not in general the reflection of [p,p+width]; a density or boundary
comparison is an additional step, not an equality of these finite events. -/
def printedNegativeInterval (data : FiniteFluctuationWeights partition) (fluctuation width : Real) :
    Finset (Fin partition.tileCount) :=
  WeightedReversalEvents.observationWindow data.normalizedFluctuationValueAt (-fluctuation) (-fluctuation + width)

def NonvacuousProbabilityRatioAt (data : FiniteFluctuationWeights partition)
    (fluctuation scale : Real) : Prop :=
  data.srbModel.NonvacuousRatioBoundsAt data.selectedEvent
      (data.correctionLower * Real.exp (fluctuation * scale))
      (data.correctionUpper * Real.exp (fluctuation * scale)) ∧
    data.correctionLower ≤ data.computedCorrection fluctuation scale ∧
      data.computedCorrection fluctuation scale ≤ data.correctionUpper ∧
        data.srbModel.ratio data.selectedEvent =
          data.computedCorrection fluctuation scale * Real.exp (fluctuation * scale) ∧
            data.srbModel.NonvacuousLogarithmicEstimateAt data.selectedEvent (fluctuation * scale)
              data.logCorrectionBound

theorem finite_partition_weights_are_positive
    (data : FiniteFluctuationWeights partition) (formula : partition.SourceFormulaAt) :
    data.finiteModel.PositiveWeights := fun index => formula.1.2.2.1 index.val index.isLt

theorem the_full_volume_jacobian_derives_the_pair_ratio
    (data : FiniteFluctuationWeights partition) (formula : partition.SourceFormulaAt)
    (scale : Real) (geometry : data.JacobianAndAngleInputsAt scale)
    (index : Fin partition.tileCount) (inside : index ∈ data.selectedEvent) :
    data.finiteModel.weight index / data.finiteModel.weight (data.reverseIndex index) =
      data.angularFactor index * Real.exp (data.normalizedFluctuationValueAt index * scale) := by
  have positive := data.finite_partition_weights_are_positive formula
  have nonzero := ne_of_gt (positive index)
  have reverseNonzero := ne_of_gt (positive (data.reverseIndex index))
  rcases geometry.2.2 index inside with ⟨_initial, _final, reversedWeight, volume, _angleBounds⟩
  rw [← reversedWeight] at volume
  have phase : data.finiteModel.weight (data.reverseIndex index) * data.angularFactor index =
      data.finiteModel.weight index * Real.exp (-(data.normalizedFluctuationValueAt index * scale)) := by
    calc
      _ = data.finiteModel.weight index *
          ((data.finiteModel.weight index)⁻¹ * data.finiteModel.weight (data.reverseIndex index) *
            data.angularFactor index) := by field_simp
      _ = _ := by rw [volume]
  have exponentialCancel : Real.exp (-(data.normalizedFluctuationValueAt index * scale)) *
      Real.exp (data.normalizedFluctuationValueAt index * scale) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  apply (div_eq_iff reverseNonzero).2
  calc
    data.finiteModel.weight index = data.finiteModel.weight index *
        (Real.exp (-(data.normalizedFluctuationValueAt index * scale)) *
          Real.exp (data.normalizedFluctuationValueAt index * scale)) := by rw [exponentialCancel, mul_one]
    _ = (data.finiteModel.weight index * Real.exp (-(data.normalizedFluctuationValueAt index * scale))) *
        Real.exp (data.normalizedFluctuationValueAt index * scale) := (mul_assoc _ _ _).symm
    _ = _ := by rw [← phase]; ring

theorem angular_bounds_control_the_finite_partition_pair_weights
    (data : FiniteFluctuationWeights partition) (fluctuation scale : Real)
    (inputs : data.PhysicalInputsAt fluctuation scale) :
    data.finiteModel.PointwiseRatioBoundsAt data.selectedEvent
      (data.angularLowerBound * Real.exp (fluctuation * scale))
      (data.angularUpperBound * Real.exp (fluctuation * scale)) := by
  have positive := data.finite_partition_weights_are_positive inputs.1
  intro index inside
  have pair := data.the_full_volume_jacobian_derives_the_pair_ratio inputs.1 scale inputs.2.2.1 index inside
  rw [(inputs.2.1.2.2.2 index).mp inside] at pair
  have angleBounds := (inputs.2.2.1.2.2 index inside).2.2.2.2
  constructor
  · apply (le_div_iff₀ (positive (data.reverseIndex index))).1
    rw [pair]
    exact mul_le_mul_of_nonneg_right angleBounds.1 (Real.exp_pos _).le
  · apply (div_le_iff₀ (positive (data.reverseIndex index))).1
    rw [pair]
    exact mul_le_mul_of_nonneg_right angleBounds.2 (Real.exp_pos _).le

theorem normalized_srb_comparison_controls_unnormalized_weights
    (data : FiniteFluctuationWeights partition) (comparison : data.SRBProbabilityComparisonAt) :
    data.finiteModel.RelativeWeightBoundsAt data.srbTileProbabilityValueAt
      (data.measureLowerBound / data.finiteModel.totalWeight)
      (data.measureUpperBound / data.finiteModel.totalWeight) := by
  intro index
  constructor
  · calc
      _ = data.measureLowerBound * (data.finiteModel.weight index / data.finiteModel.totalWeight) := by ring
      _ ≤ _ := (comparison.2.2.2 index).1
  · calc
      _ ≤ data.measureUpperBound * (data.finiteModel.weight index / data.finiteModel.totalWeight) :=
        (comparison.2.2.2 index).2
      _ = _ := by ring

theorem srb_comparison_transfers_actual_pair_bounds
    (data : FiniteFluctuationWeights partition) (formula : partition.SourceFormulaAt)
    (involution : Function.Involutive data.reverseIndex) (inhabited : data.selectedEvent.Nonempty)
    (comparison : data.SRBProbabilityComparisonAt) (lower upper : Real)
    (lowerNonnegative : 0 ≤ lower) (upperNonnegative : 0 ≤ upper)
    (pairs : data.finiteModel.PointwiseRatioBoundsAt data.selectedEvent lower upper) :
    data.srbModel.NonvacuousRatioBoundsAt data.selectedEvent
      (data.measureLowerBound / data.measureUpperBound * lower)
      (data.measureUpperBound / data.measureLowerBound * upper) := by
  have positive := data.finite_partition_weights_are_positive formula
  have totalPositive := data.finiteModel.an_inhabited_event_gives_positive_total_weight
    positive data.selectedEvent inhabited
  have bounds := data.finiteModel.bounded_reweighting_controls_actual_event_probabilities positive
    involution data.srbTileProbabilityValueAt data.selectedEvent inhabited lower upper
      (data.measureLowerBound / data.finiteModel.totalWeight)
      (data.measureUpperBound / data.finiteModel.totalWeight)
      lowerNonnegative upperNonnegative (div_pos comparison.1 totalPositive)
      (div_pos comparison.2.1 totalPositive) pairs
      (data.normalized_srb_comparison_controls_unnormalized_weights comparison)
  have lowerIdentity : (data.measureLowerBound / data.finiteModel.totalWeight) /
      (data.measureUpperBound / data.finiteModel.totalWeight) * lower =
        data.measureLowerBound / data.measureUpperBound * lower := by field_simp
  have upperIdentity : (data.measureUpperBound / data.finiteModel.totalWeight) /
      (data.measureLowerBound / data.finiteModel.totalWeight) * upper =
        data.measureUpperBound / data.measureLowerBound * upper := by field_simp
  simpa only [lowerIdentity, upperIdentity] using bounds

theorem two_separate_corrections_bound_the_actual_srb_event_ratio
    (data : FiniteFluctuationWeights partition) (fluctuation scale : Real)
    (inputs : data.PhysicalInputsAt fluctuation scale) :
    data.srbModel.NonvacuousRatioBoundsAt data.selectedEvent
      (data.correctionLower * Real.exp (fluctuation * scale))
      (data.correctionUpper * Real.exp (fluctuation * scale)) := by
  have bounds := data.srb_comparison_transfers_actual_pair_bounds inputs.1 inputs.2.1.1
    inputs.2.1.2.1 inputs.2.2.2
      (data.angularLowerBound * Real.exp (fluctuation * scale))
      (data.angularUpperBound * Real.exp (fluctuation * scale))
      (mul_pos inputs.2.2.1.1 (Real.exp_pos _)).le
      (mul_pos inputs.2.2.1.2.1 (Real.exp_pos _)).le
      (data.angular_bounds_control_the_finite_partition_pair_weights fluctuation scale inputs)
  simpa only [correctionLower, correctionUpper, mul_assoc] using bounds

theorem physical_weights_derive_the_computed_correction
    (data : FiniteFluctuationWeights partition) (fluctuation scale : Real)
    (inputs : data.PhysicalInputsAt fluctuation scale) :
    data.NonvacuousProbabilityRatioAt fluctuation scale := by
  have bounds := data.two_separate_corrections_bound_the_actual_srb_event_ratio fluctuation scale inputs
  have estimate := data.srbModel.exponential_ratio_bounds_give_nonvacuous_logarithmic_estimate
    data.selectedEvent (fluctuation * scale) 0 data.correctionLower data.correctionUpper (by norm_num)
    (mul_pos (div_pos inputs.2.2.2.1 inputs.2.2.2.2.1) inputs.2.2.1.1)
    (mul_pos (div_pos inputs.2.2.2.2.1 inputs.2.2.2.1) inputs.2.2.1.2.1) (by simpa using bounds)
  exact ⟨bounds, (le_div_iff₀ (Real.exp_pos _)).2 bounds.2.1,
    (div_le_iff₀ (Real.exp_pos _)).2 bounds.2.2,
    (div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos (fluctuation * scale)))).symm,
    by simpa only [add_zero, logCorrectionBound] using estimate⟩

theorem finite_bin_reversal_has_the_reflected_endpoints
    (data : FiniteFluctuationWeights partition) (lower upper : Real)
    (selection : data.BinPairingAndSelectionAt lower upper) :
    data.srbModel.reverseEvent data.selectedEvent =
      WeightedReversalEvents.observationWindow data.normalizedFluctuationValueAt (-upper) (-lower) := by
  rw [selection.2.2.2.2]
  exact data.srbModel.reversal_reflects_both_observation_window_endpoints selection.2.1
    data.normalizedFluctuationValueAt selection.2.2.2.1 lower upper

theorem finite_bin_geometry_controls_the_pair_weights
    (data : FiniteFluctuationWeights partition) (reference lower upper scale : Real)
    (inputs : data.FiniteBinPhysicalInputsAt lower upper scale) :
    data.finiteModel.PointwiseRatioBoundsAt data.selectedEvent
      (data.angularLowerBound * Real.exp
        (reference * scale - |scale| * WeightedReversalEvents.windowReferenceRadius lower upper reference))
      (data.angularUpperBound * Real.exp
        (reference * scale + |scale| * WeightedReversalEvents.windowReferenceRadius lower upper reference)) := by
  apply data.finiteModel.exponent_variation_gives_pointwise_weight_bounds
    (data.finite_partition_weights_are_positive inputs.1) data.selectedEvent
    (fun index => data.normalizedFluctuationValueAt index * scale)
    (reference * scale) (|scale| * WeightedReversalEvents.windowReferenceRadius lower upper reference)
    data.angularLowerBound data.angularUpperBound inputs.2.2.1.1.le inputs.2.2.1.2.1.le
  · intro index inside
    have selected := inside
    rw [inputs.2.1.2.2.2.2] at selected
    have observed := WeightedReversalEvents.membership_in_a_window_bounds_the_reference_error
      data.normalizedFluctuationValueAt lower upper reference index selected
    calc
      |data.normalizedFluctuationValueAt index * scale - reference * scale| =
          |scale| * |data.normalizedFluctuationValueAt index - reference| := by
        rw [← sub_mul, abs_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left observed (abs_nonneg _)
  · intro index inside
    change data.angularLowerBound * Real.exp (data.normalizedFluctuationValueAt index * scale) ≤
        data.finiteModel.weight index / data.finiteModel.weight (data.reverseIndex index) ∧
      data.finiteModel.weight index / data.finiteModel.weight (data.reverseIndex index) ≤
        data.angularUpperBound * Real.exp (data.normalizedFluctuationValueAt index * scale)
    rw [data.the_full_volume_jacobian_derives_the_pair_ratio inputs.1 scale inputs.2.2.1 index inside]
    have angle := (inputs.2.2.1.2.2 index inside).2.2.2.2
    exact ⟨mul_le_mul_of_nonneg_right angle.1 (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right angle.2 (Real.exp_pos _).le⟩

theorem finite_bin_weights_derive_the_actual_logarithmic_error
    (data : FiniteFluctuationWeights partition) (reference lower upper scale : Real)
    (inputs : data.FiniteBinPhysicalInputsAt lower upper scale) :
    data.srbModel.NonvacuousLogarithmicEstimateAt data.selectedEvent (reference * scale)
      (data.finiteResolutionError reference lower upper scale) := by
  have bounds := data.srb_comparison_transfers_actual_pair_bounds inputs.1 inputs.2.1.2.1
    inputs.2.1.2.2.1 inputs.2.2.2 _ _
    (mul_pos inputs.2.2.1.1 (Real.exp_pos _)).le
    (mul_pos inputs.2.2.1.2.1 (Real.exp_pos _)).le
    (data.finite_bin_geometry_controls_the_pair_weights reference lower upper scale inputs)
  have estimate := data.srbModel.exponential_ratio_bounds_give_nonvacuous_logarithmic_estimate
    data.selectedEvent (reference * scale)
    (|scale| * WeightedReversalEvents.windowReferenceRadius lower upper reference)
    data.correctionLower data.correctionUpper
    (mul_nonneg (abs_nonneg _) (WeightedReversalEvents.window_reference_radius_is_nonnegative _ _ _))
    (mul_pos (div_pos inputs.2.2.2.1 inputs.2.2.2.2.1) inputs.2.2.1.1)
    (mul_pos (div_pos inputs.2.2.2.2.1 inputs.2.2.2.1) inputs.2.2.1.2.1)
    (by simpa only [correctionLower, correctionUpper, mul_assoc] using bounds)
  exact estimate

theorem finite_bin_inputs_realize_a_controlled_log_ratio_approximation
    (data : FiniteFluctuationWeights partition) (reference lower upper scale : Real)
    (inputs : data.FiniteBinPhysicalInputsAt lower upper scale) :
    (data.srbModel.logRatioApproximationContext (reference * scale)).ControlledApproximation
      false true () (fun event => event = data.selectedEvent)
      (data.finiteResolutionError reference lower upper scale) := by
  have positive := data.finite_partition_weights_are_positive inputs.1
  have totalPositive := data.finiteModel.an_inhabited_event_gives_positive_total_weight
    positive data.selectedEvent inputs.2.1.2.2.1
  have srbPositive : data.srbModel.PositiveWeights := by
    intro index
    exact (mul_pos inputs.2.2.2.1 (div_pos (positive index) totalPositive)).trans_le
      (inputs.2.2.2.2.2.2 index).1
  exact data.srbModel.logarithmic_estimate_realizes_controlled_approximation srbPositive
    inputs.2.1.2.1 data.selectedEvent (reference * scale)
    (data.finiteResolutionError reference lower upper scale)
    (data.finite_bin_weights_derive_the_actual_logarithmic_error reference lower upper scale inputs)

theorem an_exact_class_is_a_zero_width_selected_window
    (data : FiniteFluctuationWeights partition) (fluctuation : Real)
    (selection : data.PairingAndSelectionAt fluctuation) :
    data.BinPairingAndSelectionAt fluctuation fluctuation := by
  classical
  refine ⟨le_rfl, selection.1, selection.2.1, selection.2.2.1, ?_⟩
  ext index
  simp only [WeightedReversalEvents.observationWindow, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [selection.2.2.2 index]
  constructor
  · intro same
    simp [same]
  · intro bounds
    exact le_antisymm bounds.2 bounds.1

theorem exact_class_inputs_realize_a_controlled_log_ratio_approximation
    (data : FiniteFluctuationWeights partition) (fluctuation scale : Real)
    (inputs : data.PhysicalInputsAt fluctuation scale) :
    (data.srbModel.logRatioApproximationContext (fluctuation * scale)).ControlledApproximation
      false true () (fun event => event = data.selectedEvent) data.logCorrectionBound := by
  have finiteInputs : data.FiniteBinPhysicalInputsAt fluctuation fluctuation scale :=
    ⟨inputs.1, data.an_exact_class_is_a_zero_width_selected_window fluctuation inputs.2.1,
      inputs.2.2.1, inputs.2.2.2⟩
  simpa [finiteResolutionError, WeightedReversalEvents.windowReferenceRadius] using
    data.finite_bin_inputs_realize_a_controlled_log_ratio_approximation
      fluctuation fluctuation fluctuation scale finiteInputs

theorem normalized_srb_event_probability_is_the_actual_tile_sum
    (data : FiniteFluctuationWeights partition) (comparison : data.SRBProbabilityComparisonAt)
    (event : Finset (Fin partition.tileCount)) :
    data.srbModel.probability event = ∑ index ∈ event, data.srbTileProbabilityValueAt index := by
  simp only [srbModel, WeightedReversalEvents.Model.probability, WeightedReversalEvents.Model.totalWeight,
    WeightedReversalEvents.Model.eventWeight, WeightedReversalEvents.Model.reweight, comparison.2.2.1, div_one]

theorem the_corrected_lower_bound_gives_actual_statistical_preference
    (data : FiniteFluctuationWeights partition) (fluctuation scale : Real)
    (inputs : data.PhysicalInputsAt fluctuation scale)
    (preferred : 1 < data.correctionLower * Real.exp (fluctuation * scale)) :
    data.srbModel.probability (data.srbModel.reverseEvent data.selectedEvent) < data.srbModel.probability data.selectedEvent ∧
      data.srbModel.toWeightedReversalContext.StatisticalAsymmetryAt data.selectedEvent :=
  data.srbModel.a_ratio_bound_above_one_gives_statistical_asymmetry data.selectedEvent _ _
    (data.physical_weights_derive_the_computed_correction fluctuation scale inputs).1 preferred

/-- The same four component bounds apply throughout the selected family,
including any changing supported fluctuation values. The observation index
is the half-window, so the full interval count is twice this index. -/
def UniformPhysicalFamilyInputsAt
    (partitionAt : Nat -> SRBFinitePartitionFormulaReadout)
    (dataAt : ∀ time, FiniteFluctuationWeights (partitionAt time))
    (fluctuationAt scaleAt : Nat -> Real)
    (angularLower angularUpper measureLower measureUpper : Real) : Prop :=
  0 < angularLower ∧ 0 < angularUpper ∧ 0 < measureLower ∧ 0 < measureUpper ∧
    ∀ time, 0 < time -> (partitionAt time).halfObservationWindow = time ∧
      (dataAt time).PhysicalInputsAt (fluctuationAt time) (scaleAt time) ∧
        (dataAt time).angularLowerBound = angularLower ∧ (dataAt time).angularUpperBound = angularUpper ∧
          (dataAt time).measureLowerBound = measureLower ∧ (dataAt time).measureUpperBound = measureUpper

theorem uniform_component_bounds_control_the_whole_selected_family
    (partitionAt : Nat -> SRBFinitePartitionFormulaReadout)
    (dataAt : ∀ time, FiniteFluctuationWeights (partitionAt time))
    (fluctuationAt scaleAt : Nat -> Real)
    (angularLower angularUpper measureLower measureUpper : Real)
    (inputs : UniformPhysicalFamilyInputsAt partitionAt dataAt fluctuationAt scaleAt
      angularLower angularUpper measureLower measureUpper) :
    WeightedReversalEvents.UniformCorrectionBoundsAt
      (fun time => (dataAt time).srbModel.ratio (dataAt time).selectedEvent)
      (fun time => fluctuationAt time * scaleAt time)
      (measureLower / measureUpper * angularLower) (measureUpper / measureLower * angularUpper) := by
  refine ⟨mul_pos (div_pos inputs.2.2.1 inputs.2.2.2.1) inputs.1,
    mul_pos (div_pos inputs.2.2.2.1 inputs.2.2.1) inputs.2.1, ?_⟩
  intro time positiveTime
  rcases inputs.2.2.2.2 time positiveTime with ⟨_window, physical, angularLowerEq, angularUpperEq,
    measureLowerEq, measureUpperEq⟩
  have actual := (dataAt time).physical_weights_derive_the_computed_correction _ _ physical
  have lower := actual.2.1
  have upper := actual.2.2.1
  simp only [computedCorrection, correctionLower, correctionUpper,
    angularLowerEq, angularUpperEq, measureLowerEq, measureUpperEq] at lower upper
  exact ⟨lower, upper⟩

theorem uniform_component_bounds_give_the_long_window_logarithmic_remainder
    (partitionAt : Nat -> SRBFinitePartitionFormulaReadout)
    (dataAt : ∀ time, FiniteFluctuationWeights (partitionAt time))
    (fluctuationAt scaleAt : Nat -> Real)
    (angularLower angularUpper measureLower measureUpper : Real)
    (inputs : UniformPhysicalFamilyInputsAt partitionAt dataAt fluctuationAt scaleAt
      angularLower angularUpper measureLower measureUpper) :
    Filter.Tendsto (fun time =>
      (Real.log ((dataAt time).srbModel.ratio (dataAt time).selectedEvent) - fluctuationAt time * scaleAt time) /
        (2 * (partitionAt time).halfObservationWindow : Real)) Filter.atTop (nhds 0) := by
  have uniform := uniform_component_bounds_control_the_whole_selected_family partitionAt dataAt
    fluctuationAt scaleAt angularLower angularUpper measureLower measureUpper inputs
  have halfWindowLimit := WeightedReversalEvents.uniform_corrections_vanish_in_the_time_normalized_log_ratio
    _ _ _ _ uniform
  have fullWindowLimit := halfWindowLimit.div_const 2
  simp only [zero_div] at fullWindowLimit
  apply fullWindowLimit.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
  rw [(inputs.2.2.2.2 time positiveTime).1]
  rw [div_div, mul_comm (time : Real) 2]

/-- Uniform geometric and measure comparisons still leave a finite-bin
error. The same coefficient and bounds apply to every positive full window;
nonempty bin support is required at each time, not inferred by taking limits. -/
def UniformFiniteBinFamilyInputsAt
    (partitionAt : Nat -> SRBFinitePartitionFormulaReadout)
    (dataAt : ∀ time, FiniteFluctuationWeights (partitionAt time))
    (lowerAt upperAt : Nat -> Real)
    (coefficient angularLower angularUpper measureLower measureUpper : Real) : Prop :=
  0 < coefficient ∧ 0 < angularLower ∧ 0 < angularUpper ∧ 0 < measureLower ∧ 0 < measureUpper ∧
    ∀ time, 0 < time -> (partitionAt time).halfObservationWindow = time ∧
      (dataAt time).FiniteBinPhysicalInputsAt (lowerAt time) (upperAt time)
        ((2 * (partitionAt time).halfObservationWindow : Real) * coefficient) ∧
      (dataAt time).angularLowerBound = angularLower ∧ (dataAt time).angularUpperBound = angularUpper ∧
      (dataAt time).measureLowerBound = measureLower ∧ (dataAt time).measureUpperBound = measureUpper

theorem shrinking_finite_bins_give_the_reference_logarithmic_rate
    (partitionAt : Nat -> SRBFinitePartitionFormulaReadout)
    (dataAt : ∀ time, FiniteFluctuationWeights (partitionAt time))
    (lowerAt upperAt : Nat -> Real)
    (reference coefficient angularLower angularUpper measureLower measureUpper : Real)
    (inputs : UniformFiniteBinFamilyInputsAt partitionAt dataAt lowerAt upperAt
      coefficient angularLower angularUpper measureLower measureUpper)
    (resolutionLimit : Filter.Tendsto
      (fun time => WeightedReversalEvents.windowReferenceRadius (lowerAt time) (upperAt time) reference)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun time => Real.log ((dataAt time).srbModel.ratio (dataAt time).selectedEvent) /
        (2 * (partitionAt time).halfObservationWindow : Real))
      Filter.atTop (nhds (reference * coefficient)) := by
  rcases inputs with ⟨coefficientPositive, _angularLowerPositive, _angularUpperPositive,
    _measureLowerPositive, _measureUpperPositive, family⟩
  let duration : Nat -> Real := fun time => 2 * (partitionAt time).halfObservationWindow
  let resolution : Nat -> Real := fun time =>
    WeightedReversalEvents.windowReferenceRadius (lowerAt time) (upperAt time) reference
  let error : Nat -> Real := fun time =>
    (dataAt time).finiteResolutionError reference (lowerAt time) (upperAt time) (duration time * coefficient)
  let constant := WeightedReversalEvents.correctionLogRadius
    (measureLower / measureUpper * angularLower) (measureUpper / measureLower * angularUpper)
  have durationPositive : ∀ time, 0 < time -> 0 < duration time := by
    intro time positiveTime
    dsimp [duration]
    rw [(family time positiveTime).1]
    exact mul_pos (by norm_num) (by exact_mod_cast positiveTime)
  have durationLimit : Filter.Tendsto duration Filter.atTop Filter.atTop := by
    have doubled : Filter.Tendsto (fun time : Nat => (2 : Real) * (time : Real))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    apply doubled.congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
    dsimp [duration]
    rw [(family time positiveTime).1]
  have errorLimit : Filter.Tendsto (fun time => error time / duration time) Filter.atTop (nhds 0) := by
    have controlled := WeightedReversalEvents.fixed_correction_and_vanishing_resolution_give_sublinear_error
      duration resolution constant coefficient durationPositive durationLimit resolutionLimit
    apply controlled.congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
    rcases family time positiveTime with ⟨_window, _physical, angularLowerEq, angularUpperEq,
      measureLowerEq, measureUpperEq⟩
    simp only [error, finiteResolutionError, logCorrectionBound, correctionLower, correctionUpper,
      angularLowerEq, angularUpperEq, measureLowerEq, measureUpperEq,
      abs_of_pos (mul_pos (durationPositive time positiveTime) coefficientPositive)]
    rfl
  have exponentLimit : Filter.Tendsto
      (fun time => reference * (duration time * coefficient) / duration time)
      Filter.atTop (nhds (reference * coefficient)) := by
    apply (tendsto_const_nhds (x := reference * coefficient)).congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
    have nonzero := ne_of_gt (durationPositive time positiveTime)
    field_simp
  apply WeightedReversalEvents.sublinear_logarithmic_error_preserves_the_leading_rate
    (fun time => (dataAt time).srbModel.ratio (dataAt time).selectedEvent)
    (fun time => reference * (duration time * coefficient)) error duration (reference * coefficient)
    durationPositive ?_ errorLimit exponentLimit
  intro time positiveTime
  exact ((dataAt time).finite_bin_weights_derive_the_actual_logarithmic_error
    reference (lowerAt time) (upperAt time) (duration time * coefficient) (family time positiveTime).2.1).2.2

namespace Countermodels

def fourTileWeightAt (index : Nat) : Real :=
  if index = 0 then 1 / 32 else if index = 1 then 1 / 64 else if index = 2 then 1 / 2 else 1 / 64

/-- Finite positive-weight controls, not asserted realizations of an Anosov
fluid. All weights are inverse expanding products; true probabilities and
the two correction sources are independently specified and checked. -/
abbrev fourTilePartition : SRBFinitePartitionFormulaReadout where
  halfObservationWindow := 1
  tileCount := 4
  tileWeightValueAt := fourTileWeightAt
  inverseUnstableExpansionValueAt := fun index k => if k = -1 then fourTileWeightAt index else 1
  observableValueAt := fun _ => 0
  finiteSrbAverageValue := 0

def measureCorrectionWeights : FiniteFluctuationWeights fourTilePartition where
  reverseIndex := ![1, 0, 3, 2]
  selectedEvent := {0}
  normalizedFluctuationValueAt := ![1, -1, 5, -5]
  stableExpansionProductValueAt := ![1 / 64, 1 / 32, 1 / 64, 1 / 2]
  initialTransverseVolumeFactorValueAt := fun _ => 1
  finalTransverseVolumeFactorValueAt := fun _ => 1
  srbTileProbabilityValueAt := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
  angularLowerBound := 1
  angularUpperBound := 1
  measureLowerBound := 1 / 4
  measureUpperBound := 14

def angularCorrectionWeights : FiniteFluctuationWeights fourTilePartition where
  reverseIndex := ![1, 0, 3, 2]
  selectedEvent := {0}
  normalizedFluctuationValueAt := ![1, -1, 35 / 31, -(35 / 31)]
  stableExpansionProductValueAt := ![1 / 64, 1 / 32, 1 / 64, 1 / 2]
  initialTransverseVolumeFactorValueAt := ![2, 1, 1, 1]
  finalTransverseVolumeFactorValueAt := ![1, 2, 1, 1]
  srbTileProbabilityValueAt := ![1 / 18, 1 / 36, 8 / 9, 1 / 36]
  angularLowerBound := 1 / 2
  angularUpperBound := 1 / 2
  measureLowerBound := 1
  measureUpperBound := 1

theorem four_tile_partition_retains_the_original_weight_formulas : fourTilePartition.SourceFormulaAt := by
  have window : fourTilePartition.WindowIndices = {-1, 0} := by decide
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, ?_, ?_⟩
  · intro index inside
    interval_cases index <;> norm_num [fourTilePartition, fourTileWeightAt]
  · intro index k inside _window
    interval_cases index <;> by_cases atFirst : k = -1 <;>
      norm_num [fourTilePartition, fourTileWeightAt, atFirst]
  · intro index _inside
    change fourTileWeightAt index = ∏ k ∈ fourTilePartition.WindowIndices,
      if k = -1 then fourTileWeightAt index else 1
    rw [window]
    simp
  · simp [SRBFinitePartitionFormulaReadout.EquationThreeFiniteSrbAverageAt]

theorem measure_correction_control_has_actual_physical_inputs :
    measureCorrectionWeights.PhysicalInputsAt 1 (Real.log 2) := by
  refine ⟨four_tile_partition_retains_the_original_weight_formulas, ?_, ?_, ?_⟩
  · refine ⟨(by intro index; fin_cases index <;> rfl), by simp [measureCorrectionWeights], ?_, ?_⟩
    · intro index
      fin_cases index <;> norm_num [measureCorrectionWeights] <;> rfl
    · intro index
      fin_cases index <;> norm_num [measureCorrectionWeights]
  · refine ⟨by norm_num [measureCorrectionWeights], by norm_num [measureCorrectionWeights], ?_⟩
    intro index inside
    have indexZero : index = 0 := by simpa [measureCorrectionWeights] using inside
    subst index
    norm_num [measureCorrectionWeights, finiteModel, fourTilePartition, fourTileWeightAt, angularFactor,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 2)]
    change (32 : Real) * (1 / 64) = 1 / 2
    norm_num
  · refine ⟨by norm_num [measureCorrectionWeights], by norm_num [measureCorrectionWeights], ?_, ?_⟩
    · norm_num [measureCorrectionWeights, Fin.sum_univ_succ]
      rfl
    · intro index
      fin_cases index <;> norm_num [measureCorrectionWeights, finiteModel, fourTilePartition, fourTileWeightAt,
        WeightedReversalEvents.Model.totalWeight, WeightedReversalEvents.Model.eventWeight, Fin.sum_univ_succ]

theorem angular_correction_control_has_actual_physical_inputs :
    angularCorrectionWeights.PhysicalInputsAt 1 (Real.log 4) := by
  refine ⟨four_tile_partition_retains_the_original_weight_formulas, ?_, ?_, ?_⟩
  · refine ⟨(by intro index; fin_cases index <;> rfl), by simp [angularCorrectionWeights], ?_, ?_⟩
    · intro index
      fin_cases index <;> norm_num [angularCorrectionWeights] <;> rfl
    · intro index
      fin_cases index <;> norm_num [angularCorrectionWeights]
  · refine ⟨by norm_num [angularCorrectionWeights], by norm_num [angularCorrectionWeights], ?_⟩
    intro index inside
    have indexZero : index = 0 := by simpa [angularCorrectionWeights] using inside
    subst index
    norm_num [angularCorrectionWeights, finiteModel, fourTilePartition, fourTileWeightAt, angularFactor,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 4)]
    change (32 : Real) * (1 / 64) * (1 / 2) = 1 / 4
    norm_num
  · refine ⟨by norm_num [angularCorrectionWeights], by norm_num [angularCorrectionWeights], ?_, ?_⟩
    · norm_num [angularCorrectionWeights, Fin.sum_univ_succ]
      rfl
    · intro index
      fin_cases index <;> norm_num [angularCorrectionWeights, finiteModel, fourTilePartition, fourTileWeightAt,
        WeightedReversalEvents.Model.totalWeight, WeightedReversalEvents.Model.eventWeight, Fin.sum_univ_succ]

theorem both_controls_retain_unit_mean_normalized_production :
    (∑ index, measureCorrectionWeights.srbTileProbabilityValueAt index *
      measureCorrectionWeights.normalizedFluctuationValueAt index) = 1 ∧
    (∑ index, angularCorrectionWeights.srbTileProbabilityValueAt index *
      angularCorrectionWeights.normalizedFluctuationValueAt index) = 1 := by
  norm_num [measureCorrectionWeights, angularCorrectionWeights, Fin.sum_univ_succ]
  rfl

theorem actual_measure_corrected_ratio_is_one_third :
    measureCorrectionWeights.srbModel.ratio measureCorrectionWeights.selectedEvent = 1 / 3 := by
  norm_num [WeightedReversalEvents.Model.ratio, WeightedReversalEvents.Model.probability,
    WeightedReversalEvents.Model.totalWeight, WeightedReversalEvents.Model.eventWeight,
    WeightedReversalEvents.Model.reverseEvent, WeightedReversalEvents.Model.reweight,
    srbModel, finiteModel, measureCorrectionWeights, Fin.sum_univ_succ]
  change ((1 : Real) / 8) / 1 / ((3 / 8) / 1) = 1 / 3
  norm_num

theorem actual_angular_corrected_ratio_is_two :
    angularCorrectionWeights.srbModel.ratio angularCorrectionWeights.selectedEvent = 2 := by
  norm_num [WeightedReversalEvents.Model.ratio, WeightedReversalEvents.Model.probability,
    WeightedReversalEvents.Model.totalWeight, WeightedReversalEvents.Model.eventWeight,
    WeightedReversalEvents.Model.reverseEvent, WeightedReversalEvents.Model.reweight,
    srbModel, finiteModel, angularCorrectionWeights, Fin.sum_univ_succ]
  change ((1 : Real) / 18) / 1 / ((1 / 36) / 1) = 2
  norm_num

theorem a_positive_leading_exponent_does_not_force_finite_time_preference :
    (measureCorrectionWeights.NonvacuousProbabilityRatioAt 1 (Real.log 2) ∧ 0 < Real.log 2 ∧
      (∑ index, measureCorrectionWeights.srbTileProbabilityValueAt index *
        measureCorrectionWeights.normalizedFluctuationValueAt index) = 1) ∧
      ¬(1 < measureCorrectionWeights.srbModel.ratio measureCorrectionWeights.selectedEvent) := by
  refine ⟨⟨measureCorrectionWeights.physical_weights_derive_the_computed_correction 1 (Real.log 2)
    measure_correction_control_has_actual_physical_inputs, Real.log_pos (by norm_num),
    both_controls_retain_unit_mean_normalized_production.1⟩, ?_⟩
  rw [actual_measure_corrected_ratio_is_one_third]
  norm_num

theorem bounded_transverse_geometry_does_not_give_an_exact_finite_time_exponential :
    angularCorrectionWeights.NonvacuousProbabilityRatioAt 1 (Real.log 4) ∧
      ¬(angularCorrectionWeights.srbModel.ratio angularCorrectionWeights.selectedEvent = Real.exp (1 * Real.log 4)) := by
  refine ⟨angularCorrectionWeights.physical_weights_derive_the_computed_correction 1 (Real.log 4)
    angular_correction_control_has_actual_physical_inputs, ?_⟩
  rw [actual_angular_corrected_ratio_is_two, one_mul, Real.exp_log (by norm_num : (0 : Real) < 4)]
  norm_num

theorem a_finite_fluctuation_bin_does_not_supply_its_center_as_an_exact_value :
    (measureCorrectionWeights.NonvacuousProbabilityRatioAt 1 (Real.log 2) ∧
      ∀ index ∈ measureCorrectionWeights.selectedEvent,
        2 - 1 ≤ measureCorrectionWeights.normalizedFluctuationValueAt index ∧
          measureCorrectionWeights.normalizedFluctuationValueAt index ≤ 2 + 1) ∧
      ¬measureCorrectionWeights.PairingAndSelectionAt 2 := by
  refine ⟨⟨measureCorrectionWeights.physical_weights_derive_the_computed_correction 1 (Real.log 2)
    measure_correction_control_has_actual_physical_inputs, ?_⟩, ?_⟩
  · intro index inside
    have indexZero : index = 0 := by simpa [measureCorrectionWeights] using inside
    subst index
    norm_num [measureCorrectionWeights]
    exact le_rfl
  · intro center
    have impossible := (center.2.2.2 0).mp (by simp [measureCorrectionWeights])
    norm_num [measureCorrectionWeights] at impossible

/-- Finite interval controls with actual normalized mean production one.
They test the probability inference, not an Anosov-fluid realization. -/
def finiteBinWeightAt (index : Nat) : Real :=
  if index = 0 then 3 / 10 else if index = 1 then 1 / 10 else if index = 2 then 2 / 5 else 1 / 5

abbrev finiteBinPartition : SRBFinitePartitionFormulaReadout :=
  { fourTilePartition with
    tileWeightValueAt := finiteBinWeightAt
    inverseUnstableExpansionValueAt := fun index k => if k = -1 then finiteBinWeightAt index else 1 }

def finiteBinWeights : FiniteFluctuationWeights finiteBinPartition where
  reverseIndex := ![1, 0, 3, 2]
  selectedEvent := {0, 2}
  normalizedFluctuationValueAt := ![3, -3, 2, -2]
  stableExpansionProductValueAt := ![1 / 10, 3 / 10, 1 / 5, 2 / 5]
  initialTransverseVolumeFactorValueAt := ![8, 3, 2, 1]
  finalTransverseVolumeFactorValueAt := ![3, 8, 1, 2]
  srbTileProbabilityValueAt := fun index => finiteBinWeightAt index.val
  angularLowerBound := 3 / 8
  angularUpperBound := 1 / 2
  measureLowerBound := 1
  measureUpperBound := 1

theorem finite_bin_partition_retains_the_original_weight_formulas : finiteBinPartition.SourceFormulaAt := by
  have window : finiteBinPartition.WindowIndices = {-1, 0} := by decide
  refine ⟨⟨by decide, by decide, ?_, ?_⟩, ?_, ?_⟩
  · intro index inside
    interval_cases index <;> norm_num [finiteBinPartition, finiteBinWeightAt]
  · intro index k inside _window
    interval_cases index <;> by_cases atFirst : k = -1 <;>
      norm_num [finiteBinPartition, finiteBinWeightAt, atFirst]
  · intro index _inside
    change finiteBinWeightAt index = ∏ k ∈ finiteBinPartition.WindowIndices,
      if k = -1 then finiteBinWeightAt index else 1
    rw [window]
    simp
  · simp [SRBFinitePartitionFormulaReadout.EquationThreeFiniteSrbAverageAt]

theorem finite_bin_control_has_actual_physical_inputs :
    finiteBinWeights.FiniteBinPhysicalInputsAt 2 3 (Real.log 2) := by
  have logFour := Real.log_pow (2 : Real) 2
  have logEight := Real.log_pow (2 : Real) 3
  norm_num at logFour logEight
  refine ⟨finite_bin_partition_retains_the_original_weight_formulas, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, (by intro index; fin_cases index <;> rfl), by simp [finiteBinWeights], ?_, ?_⟩
    · intro index
      fin_cases index <;> norm_num [finiteBinWeights] <;> rfl
    · ext index
      fin_cases index <;> norm_num [finiteBinWeights, WeightedReversalEvents.observationWindow, Fin.ext_iff]
  · refine ⟨by norm_num [finiteBinWeights], by norm_num [finiteBinWeights], ?_⟩
    intro index inside
    fin_cases index
    · norm_num [finiteBinWeights, finiteModel, finiteBinPartition, finiteBinWeightAt, angularFactor,
        ← logEight, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 8)]
    · norm_num [finiteBinWeights, Fin.ext_iff] at inside
    · norm_num [finiteBinWeights, finiteModel, finiteBinPartition, finiteBinWeightAt, angularFactor,
        ← logFour, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 4)]
      decide
    · norm_num [finiteBinWeights, Fin.ext_iff] at inside
  · refine ⟨by norm_num [finiteBinWeights], by norm_num [finiteBinWeights], ?_, ?_⟩
    · norm_num [finiteBinWeights, finiteBinWeightAt, Fin.sum_univ_succ]
      rfl
    · have total : finiteBinWeights.finiteModel.totalWeight = 1 := by
        norm_num [finiteBinWeights, finiteBinWeightAt, finiteModel, finiteBinPartition,
          WeightedReversalEvents.Model.totalWeight, WeightedReversalEvents.Model.eventWeight, Fin.sum_univ_succ]
        rfl
      intro index
      change 1 * (finiteBinWeightAt index.val / finiteBinWeights.finiteModel.totalWeight) ≤
          finiteBinWeightAt index.val ∧
        finiteBinWeightAt index.val ≤ 1 * (finiteBinWeightAt index.val / finiteBinWeights.finiteModel.totalWeight)
      rw [total]
      simp

theorem finite_bin_control_has_unit_mean_normalized_production :
    (∑ index, finiteBinWeights.srbTileProbabilityValueAt index *
      finiteBinWeights.normalizedFluctuationValueAt index) = 1 := by
  norm_num [finiteBinWeights, finiteBinWeightAt, Fin.sum_univ_succ]
  rfl

theorem finite_bin_control_has_distinct_reflected_and_literal_negative_events :
    finiteBinWeights.srbModel.reverseEvent finiteBinWeights.selectedEvent = ({1, 3} : Finset (Fin 4)) ∧
      finiteBinWeights.printedNegativeInterval 2 1 = ({3} : Finset (Fin 4)) := by
  constructor
  · decide
  · ext index
    fin_cases index <;> norm_num [printedNegativeInterval, WeightedReversalEvents.observationWindow,
      finiteBinWeights, Fin.ext_iff]

theorem finite_bin_control_has_actual_event_probabilities :
    finiteBinWeights.srbModel.probability finiteBinWeights.selectedEvent = 7 / 10 ∧
      finiteBinWeights.srbModel.probability
        (finiteBinWeights.srbModel.reverseEvent finiteBinWeights.selectedEvent) = 3 / 10 ∧
      finiteBinWeights.srbModel.probability (finiteBinWeights.printedNegativeInterval 2 1) = 1 / 5 := by
  have comparison := finite_bin_control_has_actual_physical_inputs.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [finiteBinWeights.normalized_srb_event_probability_is_the_actual_tile_sum comparison]
    change (∑ index ∈ ({0, 2} : Finset (Fin 4)), finiteBinWeightAt index.val) = 7 / 10
    rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({(2 : Fin 4)} : Finset (Fin 4))),
      Finset.sum_singleton]
    change (3 : Real) / 10 + 2 / 5 = 7 / 10
    norm_num
  · rw [finite_bin_control_has_distinct_reflected_and_literal_negative_events.1,
      finiteBinWeights.normalized_srb_event_probability_is_the_actual_tile_sum comparison]
    change (∑ index ∈ ({1, 3} : Finset (Fin 4)), finiteBinWeightAt index.val) = 3 / 10
    rw [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({(3 : Fin 4)} : Finset (Fin 4))),
      Finset.sum_singleton]
    change (1 : Real) / 10 + 1 / 5 = 3 / 10
    norm_num
  · rw [finite_bin_control_has_distinct_reflected_and_literal_negative_events.2,
      finiteBinWeights.normalized_srb_event_probability_is_the_actual_tile_sum comparison]
    rw [Finset.sum_singleton]
    rfl

theorem using_the_literal_negative_bin_changes_the_actual_ratio :
    finiteBinWeights.srbModel.ratio finiteBinWeights.selectedEvent = 7 / 3 ∧
      finiteBinWeights.srbModel.probability finiteBinWeights.selectedEvent /
        finiteBinWeights.srbModel.probability (finiteBinWeights.printedNegativeInterval 2 1) = 7 / 2 := by
  have probabilities := finite_bin_control_has_actual_event_probabilities
  rw [WeightedReversalEvents.Model.ratio, probabilities.1, probabilities.2.1, probabilities.2.2]
  norm_num

theorem finite_bin_control_retains_the_derived_logarithmic_estimate :
    finiteBinWeights.srbModel.NonvacuousLogarithmicEstimateAt finiteBinWeights.selectedEvent (2 * Real.log 2)
      (finiteBinWeights.finiteResolutionError 2 2 3 (Real.log 2)) :=
  finiteBinWeights.finite_bin_weights_derive_the_actual_logarithmic_error 2 2 3 (Real.log 2)
    finite_bin_control_has_actual_physical_inputs

theorem finite_bin_physics_does_not_make_the_literal_negative_interval_a_reflection :
    (finiteBinWeights.FiniteBinPhysicalInputsAt 2 3 (Real.log 2) ∧
      (∑ index, finiteBinWeights.srbTileProbabilityValueAt index *
        finiteBinWeights.normalizedFluctuationValueAt index) = 1 ∧
      finiteBinWeights.srbModel.NonvacuousLogarithmicEstimateAt finiteBinWeights.selectedEvent (2 * Real.log 2)
        (finiteBinWeights.finiteResolutionError 2 2 3 (Real.log 2))) ∧
    ¬(finiteBinWeights.srbModel.reverseEvent finiteBinWeights.selectedEvent =
      finiteBinWeights.printedNegativeInterval 2 1) := by
  refine ⟨⟨finite_bin_control_has_actual_physical_inputs, finite_bin_control_has_unit_mean_normalized_production,
    finite_bin_control_retains_the_derived_logarithmic_estimate⟩, ?_⟩
  rw [finite_bin_control_has_distinct_reflected_and_literal_negative_events.1,
    finite_bin_control_has_distinct_reflected_and_literal_negative_events.2]
  decide

theorem actual_finite_bin_selection_does_not_supply_an_exact_reference_class :
    finiteBinWeights.FiniteBinPhysicalInputsAt 2 3 (Real.log 2) ∧
      ¬finiteBinWeights.PairingAndSelectionAt 2 := by
  refine ⟨finite_bin_control_has_actual_physical_inputs, ?_⟩
  intro exactSelection
  have same := (exactSelection.2.2.2 (0 : Fin 4)).mp (by simp [finiteBinWeights])
  norm_num [finiteBinWeights] at same

theorem an_inhabited_finite_bin_does_not_supply_positive_probability_for_its_center :
    (finiteBinWeights.FiniteBinPhysicalInputsAt 2 3 (Real.log 2) ∧
      finiteBinWeights.srbModel.NonvacuousLogarithmicEstimateAt finiteBinWeights.selectedEvent
        ((5 / 2) * Real.log 2) (finiteBinWeights.finiteResolutionError (5 / 2) 2 3 (Real.log 2))) ∧
    ¬(0 < finiteBinWeights.srbModel.probability
      (WeightedReversalEvents.observationWindow finiteBinWeights.normalizedFluctuationValueAt (5 / 2) (5 / 2))) := by
  have emptyCenter : WeightedReversalEvents.observationWindow
      finiteBinWeights.normalizedFluctuationValueAt (5 / 2) (5 / 2) = ∅ := by
    ext index
    fin_cases index <;> norm_num [WeightedReversalEvents.observationWindow, finiteBinWeights]
  refine ⟨⟨finite_bin_control_has_actual_physical_inputs,
    finiteBinWeights.finite_bin_weights_derive_the_actual_logarithmic_error
      (5 / 2) 2 3 (Real.log 2) finite_bin_control_has_actual_physical_inputs⟩, ?_⟩
  rw [emptyCenter]
  simp [WeightedReversalEvents.Model.probability, WeightedReversalEvents.Model.eventWeight]

/-- Every time has a positive, normalized reversal-pair law, but the
correction to exp(time) decays as exp(-2 time). It is not uniformly bounded
away from zero. This isolates the quantifier needed in the long-time step. -/
def timeDependentCorrectionModel (time : Nat) : WeightedReversalEvents.Model Bool where
  weight := fun direction => if direction then Real.exp (-(time : Real)) else 1
  reverse := Bool.not

theorem time_dependent_model_has_positive_weights (time : Nat) :
    (timeDependentCorrectionModel time).PositiveWeights := by
  intro direction
  cases direction <;> simp [timeDependentCorrectionModel, Real.exp_pos]

theorem time_dependent_model_has_the_actual_exponential_ratio (time : Nat) :
    (timeDependentCorrectionModel time).ratio {true} = Real.exp (-(time : Real)) := by
  rw [(timeDependentCorrectionModel time).event_ratio_cancels_the_common_normalizer
    (time_dependent_model_has_positive_weights time) {true} (by simp)]
  simp [WeightedReversalEvents.Model.eventWeight, WeightedReversalEvents.Model.reverseEvent, timeDependentCorrectionModel]

theorem the_time_dependent_correction_is_exponentially_small (time : Nat) :
    (timeDependentCorrectionModel time).ratio {true} / Real.exp (time : Real) = Real.exp (-2 * (time : Real)) := by
  rw [time_dependent_model_has_the_actual_exponential_ratio, ← Real.exp_sub]
  congr 1
  ring

theorem pointwise_positive_corrections_do_not_supply_uniform_bounds :
    (∀ time : Nat, (timeDependentCorrectionModel time).NonvacuousWeightedAggregationAt {true} ∧
      0 < (timeDependentCorrectionModel time).ratio {true} / Real.exp (time : Real)) ∧
    ¬∃ lower upper, WeightedReversalEvents.UniformCorrectionBoundsAt
      (fun time => (timeDependentCorrectionModel time).ratio {true}) (fun time => (time : Real)) lower upper := by
  constructor
  · intro time
    refine ⟨(timeDependentCorrectionModel time).physical_weight_inputs_derive_nonvacuous_aggregation
      (time_dependent_model_has_positive_weights time) (by intro direction; cases direction <;> rfl)
      {true} (by simp), ?_⟩
    rw [the_time_dependent_correction_is_exponentially_small]
    exact Real.exp_pos _
  · rintro ⟨lower, upper, uniform⟩
    obtain ⟨time, above⟩ := exists_nat_gt (max (0 : Real) (-Real.log lower))
    have timePositiveReal : 0 < (time : Real) := (le_max_left _ _).trans_lt above
    have timePositive : 0 < time := by exact_mod_cast timePositiveReal
    have bounds := uniform.2.2 time timePositive
    dsimp only at bounds
    rw [the_time_dependent_correction_is_exponentially_small] at bounds
    have logarithm := (Real.log_le_log_iff uniform.1 (Real.exp_pos (-2 * (time : Real)))).2 bounds.1
    rw [Real.log_exp] at logarithm
    have threshold := (le_max_right (0 : Real) (-Real.log lower)).trans_lt above
    linarith

/-- Finite probability controls for the limit inference, not additional
Anosov-fluid realizations. The fixed interval includes current 2 but uses
reference 1; its resolution error is proportional to observation time. -/
def fixedResolutionCurrent (direction : Bool) : Real := if direction then 2 else -2

def fixedResolutionWindow : Finset Bool :=
  WeightedReversalEvents.observationWindow fixedResolutionCurrent 1 2

def fixedResolutionModel (time : Nat) : WeightedReversalEvents.Model Bool where
  weight := fun direction => if direction then Real.exp (2 * (time : Real)) else 1
  reverse := Bool.not

theorem fixed_resolution_selects_the_actual_nonempty_interval : fixedResolutionWindow = {true} := by
  ext direction
  cases direction <;> norm_num [fixedResolutionWindow, WeightedReversalEvents.observationWindow,
    fixedResolutionCurrent]

theorem fixed_resolution_weights_are_positive (time : Nat) :
    (fixedResolutionModel time).PositiveWeights := by
  intro direction
  cases direction <;> simp [fixedResolutionModel, Real.exp_pos]

theorem fixed_resolution_weights_give_the_actual_ratio (time : Nat) :
    (fixedResolutionModel time).ratio fixedResolutionWindow = Real.exp (2 * (time : Real)) := by
  rw [fixed_resolution_selects_the_actual_nonempty_interval,
    (fixedResolutionModel time).event_ratio_cancels_the_common_normalizer
      (fixed_resolution_weights_are_positive time) {true} (by simp)]
  simp [WeightedReversalEvents.Model.eventWeight, WeightedReversalEvents.Model.reverseEvent,
    fixedResolutionModel]

theorem fixed_resolution_has_a_time_proportional_logarithmic_error (time : Nat) :
    (fixedResolutionModel time).NonvacuousLogarithmicEstimateAt fixedResolutionWindow
      (time : Real) (time : Real) := by
  have estimate := (fixedResolutionModel time).finite_resolution_inputs_derive_nonvacuous_logarithmic_estimate
    (fixed_resolution_weights_are_positive time) (by intro direction; cases direction <;> rfl)
    fixedResolutionWindow (by rw [fixed_resolution_selects_the_actual_nonempty_interval]; simp)
    (fun direction => fixedResolutionCurrent direction * (time : Real))
    (time : Real) (time : Real) 1 1 (Nat.cast_nonneg time) (by norm_num) (by norm_num)
    (by
      intro direction inside
      rw [fixed_resolution_selects_the_actual_nonempty_interval] at inside
      have selected := Finset.mem_singleton.mp inside
      subst direction
      simp [fixedResolutionCurrent, show 2 * (time : Real) - time = time by ring,
        abs_of_nonneg (show (0 : Real) ≤ time from Nat.cast_nonneg time)])
    (by
      intro direction inside
      rw [fixed_resolution_selects_the_actual_nonempty_interval] at inside
      have selected := Finset.mem_singleton.mp inside
      subst direction
      simp [fixedResolutionModel, fixedResolutionCurrent])
  simpa [WeightedReversalEvents.correctionLogRadius] using estimate

theorem fixed_resolution_has_the_endpoint_logarithmic_rate :
    Filter.Tendsto (fun time : Nat => Real.log ((fixedResolutionModel time).ratio fixedResolutionWindow) /
      (time : Real)) Filter.atTop (nhds (2 : Real)) := by
  apply WeightedReversalEvents.a_linear_exponent_and_uniform_correction_give_the_logarithmic_rate _ 2 1 1
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro time _positive
  dsimp only
  rw [fixed_resolution_weights_give_the_actual_ratio, div_self (ne_of_gt (Real.exp_pos _))]
  exact ⟨le_rfl, le_rfl⟩

theorem fixed_resolution_does_not_supply_the_reference_logarithmic_rate :
    (∀ time : Nat, 0 < time ->
      (fixedResolutionModel time).NonvacuousLogarithmicEstimateAt fixedResolutionWindow
        (time : Real) (time : Real)) ∧
    ¬Filter.Tendsto (fun time : Nat => Real.log ((fixedResolutionModel time).ratio fixedResolutionWindow) /
      (time : Real)) Filter.atTop (nhds (1 : Real)) := by
  refine ⟨fun time _positive => fixed_resolution_has_a_time_proportional_logarithmic_error time, ?_⟩
  intro centralRate
  have impossible := tendsto_nhds_unique fixed_resolution_has_the_endpoint_logarithmic_rate centralRate
  norm_num at impossible

/-- Polynomial reweighting gives an unbounded multiplicative correction
while leaving the leading logarithmic rate unchanged. -/
def sublinearCorrectionModel (time : Nat) : WeightedReversalEvents.Model Bool where
  weight := fun direction => if direction then ((time : Real) + 1) * Real.exp ((time : Real) + 1) else 1
  reverse := Bool.not

theorem sublinear_correction_weights_are_positive (time : Nat) :
    (sublinearCorrectionModel time).PositiveWeights := by
  intro direction
  cases direction
  · norm_num [sublinearCorrectionModel]
  · exact mul_pos (by positivity) (Real.exp_pos _)

theorem sublinear_correction_weights_give_the_actual_ratio (time : Nat) :
    (sublinearCorrectionModel time).ratio {true} = ((time : Real) + 1) * Real.exp ((time : Real) + 1) := by
  rw [(sublinearCorrectionModel time).event_ratio_cancels_the_common_normalizer
    (sublinear_correction_weights_are_positive time) {true} (by simp)]
  simp [WeightedReversalEvents.Model.eventWeight, WeightedReversalEvents.Model.reverseEvent,
    sublinearCorrectionModel]

theorem sublinear_correction_has_a_logarithmic_error_bound (time : Nat) :
    (sublinearCorrectionModel time).NonvacuousLogarithmicEstimateAt {true}
      ((time : Real) + 1) (Real.log ((time : Real) + 1)) := by
  have positive : 0 < (time : Real) + 1 := by positivity
  have nonnegative : 0 ≤ Real.log ((time : Real) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg time))
  refine ⟨(sublinearCorrectionModel time).physical_weight_inputs_derive_nonvacuous_aggregation
    (sublinear_correction_weights_are_positive time) (by intro direction; cases direction <;> rfl)
    {true} (by simp), nonnegative, ?_⟩
  rw [sublinear_correction_weights_give_the_actual_ratio,
    Real.log_mul (ne_of_gt positive) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  simpa only [add_sub_cancel_right, abs_of_nonneg nonnegative] using le_refl (Real.log ((time : Real) + 1))

theorem sublinear_correction_preserves_the_leading_logarithmic_rate :
    Filter.Tendsto (fun time : Nat => Real.log ((sublinearCorrectionModel time).ratio {true}) /
      ((time : Real) + 1)) Filter.atTop (nhds (1 : Real)) := by
  apply WeightedReversalEvents.sublinear_logarithmic_error_preserves_the_leading_rate _
    (fun time => (time : Real) + 1) (fun time => Real.log ((time : Real) + 1))
    (fun time => (time : Real) + 1) 1 (fun time _positive => by positivity)
    (fun time _positive => (sublinear_correction_has_a_logarithmic_error_bound time).2.2)
  · have base : Filter.Tendsto (fun time : Nat => Real.log (time : Real) / (time : Real))
        Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun time : Nat => (time : Real)) Filter.atTop Filter.atTop)
    simpa only [Nat.cast_add, Nat.cast_one] using (Filter.tendsto_add_atTop_iff_nat 1).2 base
  · have identical : (fun time : Nat => ((time : Real) + 1) / ((time : Real) + 1)) =
        (fun _ : Nat => (1 : Real)) := by
      funext time
      exact div_self (ne_of_gt (show 0 < (time : Real) + 1 by positivity))
    rw [identical]
    exact tendsto_const_nhds

theorem the_leading_rate_does_not_require_a_uniform_multiplicative_bound :
    ((∀ time : Nat, (sublinearCorrectionModel time).NonvacuousLogarithmicEstimateAt {true}
        ((time : Real) + 1) (Real.log ((time : Real) + 1))) ∧
      Filter.Tendsto (fun time : Nat => Real.log ((sublinearCorrectionModel time).ratio {true}) /
        ((time : Real) + 1)) Filter.atTop (nhds (1 : Real))) ∧
    ¬∃ lower upper, WeightedReversalEvents.UniformCorrectionBoundsAt
      (fun time => (sublinearCorrectionModel time).ratio {true}) (fun time => (time : Real) + 1) lower upper := by
  refine ⟨⟨sublinear_correction_has_a_logarithmic_error_bound,
    sublinear_correction_preserves_the_leading_logarithmic_rate⟩, ?_⟩
  rintro ⟨lower, upper, uniform⟩
  obtain ⟨time, above⟩ := exists_nat_gt (max (0 : Real) upper)
  have positiveReal : 0 < (time : Real) := (le_max_left _ _).trans_lt above
  have positiveTime : 0 < time := by exact_mod_cast positiveReal
  have bounds := uniform.2.2 time positiveTime
  dsimp only at bounds
  rw [sublinear_correction_weights_give_the_actual_ratio,
    mul_div_cancel_right₀ _ (ne_of_gt (Real.exp_pos _))] at bounds
  have aboveUpper := (le_max_right (0 : Real) upper).trans_lt above
  linarith [bounds.2]

end Countermodels

end

end FiniteFluctuationWeights

structure GallavottiCohenTypes where
  System : Type uSystem
  Dynamics : Type uDynamics
  PhaseSpace : Type uPhaseSpace
  PhasePoint : Type uPhasePoint
  Attractor : Type uAttractor
  Manifold : Type uManifold
  Partition : Type uPartition
  Tile : Type uTile
  Weight : Type uWeight
  Production : Type uProduction
  Probability : Type uProbability
  Time : Type uTime
  Correction : Type uCorrection
  Experiment : Type uExperiment

structure Framework (T : GallavottiCohenTypes) where
  system : T.System
  dynamics : T.Dynamics
  phaseSpace : T.PhaseSpace
  attractor : T.Attractor
  stableManifold : T.Manifold
  unstableManifold : T.Manifold
  basePartition : T.Partition
  refinedPartition : T.Partition
  positiveTile : T.Tile
  negativeTile : T.Tile
  srbWeight : T.Weight
  positiveProduction : T.Production
  negativeProduction : T.Production
  meanProduction : T.Production
  positiveProbability : T.Probability
  negativeProbability : T.Probability
  observationTime : T.Time
  correctionBound : T.Correction
  comparisonExperiment : T.Experiment

  particleCountValue : Nat
  collisionTimeValue : Real
  observationIntervalCountValueAt : T.Time -> Nat
  normalizedFluctuationValueAt : T.Production -> Real
  meanEntropyProductionRateValueAt : T.Production -> Real
  probabilityValueAt : T.Probability -> Real
  selectedSrbFinitePartitionFormulaReadout :
    SRBFinitePartitionFormulaReadout
  fluctuationWeights : FiniteFluctuationWeights selectedSrbFinitePartitionFormulaReadout
  phaseContractionRateValueAt : T.PhasePoint -> Real
  timeReversalPhasePointAt : T.PhasePoint -> T.PhasePoint
  srbFinitePartitionFormulaRepresentsAt :
    SRBFinitePartitionFormulaReadout -> T.Weight -> T.Partition ->
      T.Attractor -> T.System -> Prop
  refinedTileAt : Nat -> T.Tile
  selectedPhasePointAt : Nat -> T.PhasePoint
  dynamicsIterateAt : T.Dynamics -> Int -> T.PhasePoint -> T.PhasePoint
  inverseUnstableExpansionValueAt :
    T.Manifold -> T.Dynamics -> T.PhasePoint -> Real
  srbWeightValueAt : T.Weight -> T.Tile -> Real
  selectedObservableValueAt : T.PhasePoint -> Real
  finiteSrbAverageValueAt :
    T.Weight -> T.Partition -> (T.PhasePoint -> Real) -> Real

  validity : ValidityContext T.System Regime

  manyParticleFluidAt : T.System -> Regime -> Prop
  nonequilibriumStationaryStateAt :
    T.System -> T.Dynamics -> Regime -> Prop
  externallyShearedAt : T.System -> T.Dynamics -> Regime -> Prop
  thermostattedAt : T.System -> T.Dynamics -> Regime -> Prop
  phaseSpaceRepresentsDynamicsAt :
    T.PhaseSpace -> T.Dynamics -> T.System -> Regime -> Prop
  phaseSpaceContractsAt :
    T.PhaseSpace -> T.Dynamics -> T.System -> Regime -> Prop
  meanContractionPositiveAt : T.Production -> T.System -> Regime -> Prop
  meanContractionPositivityNumericallySupportedAt :
    T.Production -> T.System -> Regime -> Prop
  meanContractionPositivityMathematicallyEstablishedAt :
    T.Production -> T.System -> Regime -> Prop
  timeReversalInvariantAt : T.Dynamics -> T.System -> Regime -> Prop
  attractorCarriesAsymptoticStatisticsAt :
    T.Attractor -> T.PhaseSpace -> T.System -> Regime -> Prop

  chaoticHypothesisAppliedAt :
    T.Attractor -> T.Dynamics -> T.System -> Regime -> Prop
  hyperbolicBehaviorAssumedAt :
    T.Attractor -> T.Dynamics -> T.System -> Regime -> Prop
  stableUnstableManifoldsSelectedAt :
    T.Manifold -> T.Manifold -> T.Attractor -> T.System -> Regime -> Prop
  manifoldTransversalityAssumedAt :
    T.Manifold -> T.Manifold -> T.System -> Regime -> Prop
  correctionsExpectedNegligibleAtLargeSystemAt :
    T.System -> Regime -> Prop

  anosovSrbTheoremImportedAt : T.Attractor -> T.System -> Regime -> Prop
  markovPartitionExistsAt :
    T.Partition -> T.Attractor -> T.System -> Regime -> Prop
  markovPartitionRefinedAt :
    T.Partition -> T.Partition -> T.Dynamics -> T.System -> Regime -> Prop
  inverseUnstableExpansionWeightCalculatedAt :
    T.Weight -> T.Tile -> T.Manifold -> T.Dynamics -> T.System -> Regime ->
      Prop
  srbStatisticsRepresentedByWeightsAt :
    T.Weight -> T.Partition -> T.Attractor -> T.System -> Regime -> Prop

  observationTileSelectedAt :
    T.Tile -> T.Time -> T.System -> Regime -> Prop
  timeReversalPairsTilesAt :
    T.Tile -> T.Tile -> T.Partition -> T.Dynamics -> T.System -> Regime -> Prop
  entropyProductionRepresentedByContractionAt :
    T.Production -> T.Tile -> T.PhaseSpace -> T.System -> Regime -> Prop
  productionValuesAreOppositeAt :
    T.Production -> T.Production -> T.System -> Regime -> Prop
  srbWeightAssignsProbabilityAt :
    T.Weight -> T.Tile -> T.Probability -> T.System -> Regime -> Prop
  stableUnstableJacobianRatioCalculatedAt :
    T.Tile -> T.Tile -> T.Manifold -> T.Manifold -> T.System -> Regime -> Prop
  angularCorrectionBoundedAt :
    T.Correction -> T.Manifold -> T.Manifold -> T.System -> Regime -> Prop
  leadingLinearProbabilityRatioCalculatedAt :
    T.Probability -> T.Probability -> T.Production -> T.Time -> T.Correction ->
      T.System -> Regime -> Prop
  negativeProductionFiniteTimeAdmissibleAt :
    T.Production -> T.Tile -> T.System -> Regime -> Prop
  negativeFluctuationSuppressedAtLongTimeAt :
    T.Probability -> T.Time -> T.System -> Regime -> Prop

  priorShearExperimentAt : T.Experiment -> T.System -> Regime -> Prop
  observedLogRatioLinearAt :
    T.Experiment -> T.Production -> T.Time -> T.System -> Regime -> Prop
  predictionAgreesWithExperimentAt :
    T.Experiment -> T.Weight -> T.System -> Regime -> Prop
  linearOddPartIsKeyTestAt : T.Experiment -> T.System -> Regime -> Prop

  chaoticHypothesisUnprovedForFluidAt : T.System -> Regime -> Prop
  ratioValidOnlyToLeadingLongTimeOrderAt : T.System -> Regime -> Prop
  finiteTimeCorrectionsRemainAt : T.Correction -> T.System -> Regime -> Prop
  extensionToReversibleFluidDynamicsProposedAt :
    T.Dynamics -> T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace Framework

variable {T : GallavottiCohenTypes}

/-! ## Dissipative reversible steady state, journal pp. 2694-2695 -/

def DynamicalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .dissipativeSteadyState ∧
    framework.manyParticleFluidAt
        framework.system .dissipativeSteadyState ∧
      framework.nonequilibriumStationaryStateAt
          framework.system framework.dynamics .dissipativeSteadyState ∧
        framework.externallyShearedAt
            framework.system framework.dynamics .dissipativeSteadyState ∧
          framework.thermostattedAt
              framework.system framework.dynamics .dissipativeSteadyState ∧
            framework.phaseSpaceRepresentsDynamicsAt
                framework.phaseSpace framework.dynamics framework.system
                  .dissipativeSteadyState ∧
              framework.phaseSpaceContractsAt
                  framework.phaseSpace framework.dynamics framework.system
                    .dissipativeSteadyState ∧
                framework.meanContractionPositiveAt
                    framework.meanProduction framework.system
                      .dissipativeSteadyState ∧
                  framework.timeReversalInvariantAt
                    framework.dynamics framework.system
                      .dissipativeSteadyState

def MeanContractionPositivityStatus (framework : Framework T) : Prop :=
  framework.meanContractionPositivityNumericallySupportedAt
      framework.meanProduction framework.system .dissipativeSteadyState ∧
    ¬framework.meanContractionPositivityMathematicallyEstablishedAt
      framework.meanProduction framework.system .dissipativeSteadyState

def AttractorCalculation (framework : Framework T) : Prop :=
  framework.DynamicalSetup ->
    framework.attractorCarriesAsymptoticStatisticsAt
      framework.attractor framework.phaseSpace framework.system
        .dissipativeSteadyState

def EstablishedDissipativeReversibleSetup (framework : Framework T) : Prop :=
  framework.DynamicalSetup ∧
    framework.MeanContractionPositivityStatus ∧
      framework.AttractorCalculation ∧
        framework.attractorCarriesAsymptoticStatisticsAt
          framework.attractor framework.phaseSpace framework.system
            .dissipativeSteadyState

theorem contraction_and_reversal_establish_selected_steady_state
    (framework : Framework T)
    (setup : framework.DynamicalSetup)
    (positivityStatus : framework.MeanContractionPositivityStatus)
    (calculation : framework.AttractorCalculation) :
    framework.EstablishedDissipativeReversibleSetup :=
  ⟨setup, positivityStatus, calculation, calculation setup⟩

theorem selected_dissipative_setup_retains_numerical_positivity_status
    (framework : Framework T)
    (dynamics : framework.EstablishedDissipativeReversibleSetup) :
    framework.MeanContractionPositivityStatus :=
  dynamics.2.1

/-! ## Chaotic hypothesis, journal p. 2695 -/

def ChaoticHypothesisSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .chaoticHypothesis

def ChaoticHypothesisAssessment (framework : Framework T) : Prop :=
  framework.EstablishedDissipativeReversibleSetup ->
    framework.ChaoticHypothesisSetup ->
      framework.chaoticHypothesisAppliedAt
          framework.attractor framework.dynamics framework.system
            .chaoticHypothesis ∧
        framework.hyperbolicBehaviorAssumedAt
            framework.attractor framework.dynamics framework.system
              .chaoticHypothesis ∧
          framework.stableUnstableManifoldsSelectedAt
              framework.stableManifold framework.unstableManifold
                framework.attractor framework.system .chaoticHypothesis ∧
            framework.manifoldTransversalityAssumedAt
                framework.stableManifold framework.unstableManifold
                  framework.system .chaoticHypothesis ∧
              framework.correctionsExpectedNegligibleAtLargeSystemAt
                framework.system .chaoticHypothesis

def EstablishedChaoticHypothesis (framework : Framework T) : Prop :=
  framework.EstablishedDissipativeReversibleSetup ∧
    framework.ChaoticHypothesisSetup ∧
      framework.ChaoticHypothesisAssessment ∧
        framework.chaoticHypothesisAppliedAt
            framework.attractor framework.dynamics framework.system
              .chaoticHypothesis ∧
          framework.hyperbolicBehaviorAssumedAt
              framework.attractor framework.dynamics framework.system
                .chaoticHypothesis ∧
            framework.stableUnstableManifoldsSelectedAt
                framework.stableManifold framework.unstableManifold
                  framework.attractor framework.system .chaoticHypothesis ∧
              framework.manifoldTransversalityAssumedAt
                  framework.stableManifold framework.unstableManifold
                    framework.system .chaoticHypothesis ∧
                framework.correctionsExpectedNegligibleAtLargeSystemAt
                  framework.system .chaoticHypothesis

theorem ruelle_principle_is_applied_through_explicit_chaotic_hypothesis
    (framework : Framework T)
    (dynamics : framework.EstablishedDissipativeReversibleSetup)
    (setup : framework.ChaoticHypothesisSetup)
    (assessment : framework.ChaoticHypothesisAssessment) :
    framework.EstablishedChaoticHypothesis := by
  rcases assessment dynamics setup with
    ⟨applied, hyperbolic, manifolds, transverse, negligible⟩
  exact
    ⟨dynamics, setup, assessment, applied, hyperbolic, manifolds,
      transverse, negligible⟩

/-! ## SRB dynamical ensemble, journal pp. 2695-2696 -/

/--
The finite equations-(2)-(3) readout is bound to the selected SRB weight,
refined Markov partition, attractor, and many-particle system. Each finite
index is tied to a selected refined tile and phase point; the equation-(2)
factor is tied to the unstable expansion at the explicit iterate S^k x_j,
and equation (3) is tied to the selected observable and finite SRB average.
-/
def SelectedSRBFinitePartitionFormulaAt (framework : Framework T) : Prop :=
  framework.srbFinitePartitionFormulaRepresentsAt
      framework.selectedSrbFinitePartitionFormulaReadout framework.srbWeight
        framework.refinedPartition framework.attractor framework.system /\
    framework.selectedSrbFinitePartitionFormulaReadout.finiteSrbAverageValue =
      framework.finiteSrbAverageValueAt framework.srbWeight
        framework.refinedPartition framework.selectedObservableValueAt /\
      (forall j,
        j < framework.selectedSrbFinitePartitionFormulaReadout.tileCount ->
          framework.selectedSrbFinitePartitionFormulaReadout.tileWeightValueAt
              j =
            framework.srbWeightValueAt framework.srbWeight
              (framework.refinedTileAt j) /\
            framework.selectedSrbFinitePartitionFormulaReadout.observableValueAt
                j =
              framework.selectedObservableValueAt
                (framework.selectedPhasePointAt j) /\
              forall k,
                k ∈ SRBFinitePartitionFormulaReadout.WindowIndices
                    framework.selectedSrbFinitePartitionFormulaReadout ->
                  framework.selectedSrbFinitePartitionFormulaReadout.inverseUnstableExpansionValueAt
                      j k =
                    framework.inverseUnstableExpansionValueAt
                      framework.unstableManifold framework.dynamics
                        (framework.dynamicsIterateAt framework.dynamics k
                          (framework.selectedPhasePointAt j))) /\
        framework.selectedSrbFinitePartitionFormulaReadout.SourceFormulaAt

def SRBConstructionSetup (framework : Framework T) : Prop :=
  framework.anosovSrbTheoremImportedAt
    framework.attractor framework.system .chaoticHypothesis

def MarkovPartitionCalculation (framework : Framework T) : Prop :=
  framework.EstablishedChaoticHypothesis ->
    framework.SRBConstructionSetup ->
      framework.markovPartitionExistsAt
          framework.basePartition framework.attractor framework.system
            .chaoticHypothesis ∧
        framework.markovPartitionRefinedAt
            framework.basePartition framework.refinedPartition
              framework.dynamics framework.system .chaoticHypothesis ∧
          framework.inverseUnstableExpansionWeightCalculatedAt
              framework.srbWeight framework.positiveTile
                framework.unstableManifold framework.dynamics framework.system
                  .chaoticHypothesis ∧
            framework.srbStatisticsRepresentedByWeightsAt
              framework.srbWeight framework.refinedPartition
                framework.attractor framework.system .chaoticHypothesis ∧
              framework.SelectedSRBFinitePartitionFormulaAt

def EstablishedSRBConstruction (framework : Framework T) : Prop :=
  framework.EstablishedChaoticHypothesis ∧
    framework.SRBConstructionSetup ∧
      framework.MarkovPartitionCalculation ∧
        framework.markovPartitionExistsAt
            framework.basePartition framework.attractor framework.system
              .chaoticHypothesis ∧
          framework.markovPartitionRefinedAt
              framework.basePartition framework.refinedPartition
                framework.dynamics framework.system .chaoticHypothesis ∧
            framework.inverseUnstableExpansionWeightCalculatedAt
                framework.srbWeight framework.positiveTile
                  framework.unstableManifold framework.dynamics
                    framework.system .chaoticHypothesis ∧
              framework.srbStatisticsRepresentedByWeightsAt
                framework.srbWeight framework.refinedPartition
                  framework.attractor framework.system .chaoticHypothesis ∧
                framework.SelectedSRBFinitePartitionFormulaAt

theorem imported_srb_theorem_and_partition_calculation_define_ensemble
    (framework : Framework T)
    (chaotic : framework.EstablishedChaoticHypothesis)
    (setup : framework.SRBConstructionSetup)
    (calculation : framework.MarkovPartitionCalculation) :
    framework.EstablishedSRBConstruction := by
  rcases calculation chaotic setup with
    ⟨partitionExists, refined, weight, statistics, formulas⟩
  exact
    ⟨chaotic, setup, calculation, partitionExists, refined, weight,
      statistics, formulas⟩

/--
The established SRB route retains GC's printed finite equations (2)-(3)
instead of replacing them by the named Markov-partition calculation.
-/
theorem srb_construction_retains_printed_equations_two_and_three
    (framework : Framework T)
    (srb : framework.EstablishedSRBConstruction) :
    framework.SelectedSRBFinitePartitionFormulaAt := by
  rcases srb with
    ⟨_chaotic, _setup, _calculation, _partitionExists, _refined, _weight,
      _statistics, formulas⟩
  exact formulas

/-! ## Long-time fluctuation symmetry, journal p. 2696 -/

noncomputable def selectedFluctuationScale (framework : Framework T) : Real :=
  ((2 : Real) * (framework.particleCountValue : Real) - 2) *
    framework.meanEntropyProductionRateValueAt framework.meanProduction *
      (framework.observationIntervalCountValueAt framework.observationTime : Real) * framework.collisionTimeValue

noncomputable def selectedComputedCorrection (framework : Framework T) : Real :=
  framework.fluctuationWeights.computedCorrection
    (framework.normalizedFluctuationValueAt framework.positiveProduction) framework.selectedFluctuationScale

def SelectedFluctuationNumericalDomainAt (framework : Framework T) : Prop :=
  2 ≤ framework.particleCountValue ∧
    0 < framework.observationIntervalCountValueAt framework.observationTime ∧
      0 < framework.collisionTimeValue ∧
        0 < framework.normalizedFluctuationValueAt framework.positiveProduction ∧
          framework.normalizedFluctuationValueAt framework.negativeProduction =
            -framework.normalizedFluctuationValueAt framework.positiveProduction ∧
            0 < framework.meanEntropyProductionRateValueAt framework.meanProduction ∧
              framework.observationIntervalCountValueAt framework.observationTime =
                2 * framework.selectedSrbFinitePartitionFormulaReadout.halfObservationWindow

/-- The same refined representatives and integer observation window supply
the normalized fluctuation. The collision-time replacement is the source's
fixed-t0 convention; fluctuating collision times require an additional input. -/
def SelectedFluctuationReadoutsAt (framework : Framework T) : Prop :=
  (∀ index : Fin framework.selectedSrbFinitePartitionFormulaReadout.tileCount,
    framework.fluctuationWeights.normalizedFluctuationValueAt index =
        (∑ k ∈ framework.selectedSrbFinitePartitionFormulaReadout.WindowIndices,
          framework.phaseContractionRateValueAt
            (framework.dynamicsIterateAt framework.dynamics k (framework.selectedPhasePointAt index.val))) /
          ((framework.observationIntervalCountValueAt framework.observationTime : Real) *
            framework.meanEntropyProductionRateValueAt framework.meanProduction) ∧
      framework.selectedPhasePointAt (framework.fluctuationWeights.reverseIndex index).val =
        framework.timeReversalPhasePointAt (framework.selectedPhasePointAt index.val)) ∧
    framework.probabilityValueAt framework.positiveProbability =
      framework.fluctuationWeights.srbModel.probability framework.fluctuationWeights.selectedEvent ∧
      framework.probabilityValueAt framework.negativeProbability =
        framework.fluctuationWeights.srbModel.probability
          (framework.fluctuationWeights.srbModel.reverseEvent framework.fluctuationWeights.selectedEvent)

def SelectedWeightCalculationInputsAt (framework : Framework T) : Prop :=
  framework.SelectedFluctuationNumericalDomainAt ∧ framework.SelectedFluctuationReadoutsAt ∧
    framework.fluctuationWeights.PairingAndSelectionAt
      (framework.normalizedFluctuationValueAt framework.positiveProduction) ∧
      framework.fluctuationWeights.JacobianAndAngleInputsAt framework.selectedFluctuationScale ∧
        framework.fluctuationWeights.SRBProbabilityComparisonAt

def SelectedFiniteBinCalculationInputsAt (framework : Framework T) (lower upper : Real) : Prop :=
  framework.SelectedFluctuationNumericalDomainAt ∧ framework.SelectedFluctuationReadoutsAt ∧
    0 < lower ∧ lower ≤ framework.normalizedFluctuationValueAt framework.positiveProduction ∧
      framework.normalizedFluctuationValueAt framework.positiveProduction ≤ upper ∧
        framework.fluctuationWeights.BinPairingAndSelectionAt lower upper ∧
          framework.fluctuationWeights.JacobianAndAngleInputsAt framework.selectedFluctuationScale ∧
            framework.fluctuationWeights.SRBProbabilityComparisonAt

/-- A finite-resolution consequence, not the source's correction-free or
uniform-in-time claim. Both probabilities use the actual reflected event. -/
def FiniteResolutionFluctuationEstimateAt (framework : Framework T) (lower upper : Real) : Prop :=
  let reference := framework.normalizedFluctuationValueAt framework.positiveProduction
  let data := framework.fluctuationWeights
  framework.SelectedFluctuationNumericalDomainAt ∧ lower ≤ reference ∧ reference ≤ upper ∧
    data.srbModel.NonvacuousLogarithmicEstimateAt data.selectedEvent
      (reference * framework.selectedFluctuationScale)
      (data.finiteResolutionError reference lower upper framework.selectedFluctuationScale) ∧
    data.srbModel.reverseEvent data.selectedEvent =
      WeightedReversalEvents.observationWindow data.normalizedFluctuationValueAt (-upper) (-lower) ∧
    (∀ index ∈ data.selectedEvent, 0 < data.normalizedFluctuationValueAt index ∧
      data.normalizedFluctuationValueAt (data.reverseIndex index) < 0) ∧
    |Real.log (framework.probabilityValueAt framework.positiveProbability /
      framework.probabilityValueAt framework.negativeProbability) - reference * framework.selectedFluctuationScale| ≤
      data.finiteResolutionError reference lower upper framework.selectedFluctuationScale

theorem selected_finite_bin_inputs_derive_the_physical_resolution_estimate
    (framework : Framework T) (srb : framework.EstablishedSRBConstruction) (lower upper : Real)
    (inputs : framework.SelectedFiniteBinCalculationInputsAt lower upper) :
    framework.FiniteResolutionFluctuationEstimateAt lower upper := by
  rcases inputs with ⟨domain, readouts, lowerPositive, referenceLower, referenceUpper,
    selection, geometry, comparison⟩
  have source := framework.srb_construction_retains_printed_equations_two_and_three srb
  have physical : framework.fluctuationWeights.FiniteBinPhysicalInputsAt
      lower upper framework.selectedFluctuationScale := ⟨source.2.2.2, selection, geometry, comparison⟩
  have estimate := framework.fluctuationWeights.finite_bin_weights_derive_the_actual_logarithmic_error
    (framework.normalizedFluctuationValueAt framework.positiveProduction) lower upper
    framework.selectedFluctuationScale physical
  refine ⟨domain, referenceLower, referenceUpper, estimate,
    framework.fluctuationWeights.finite_bin_reversal_has_the_reflected_endpoints lower upper selection, ?_, ?_⟩
  · intro index inside
    have selected := inside
    rw [selection.2.2.2.2] at selected
    simp only [WeightedReversalEvents.observationWindow, Finset.mem_filter, Finset.mem_univ, true_and] at selected
    have positive := lowerPositive.trans_le selected.1
    exact ⟨positive, by rw [selection.2.2.2.1]; exact neg_neg_of_pos positive⟩
  · rw [readouts.2.1, readouts.2.2]
    exact estimate.2.2

/--
Original journal p. 2696: for the selected positive fluctuation p and its
time-reversed -p, the probability ratio is

P(p) / P(-p) = C(tau,p) exp[p (2N - 2) <sigma> tau t0],

where the source requires C(tau,p) to be bounded above and below uniformly.
This selected-window proposition alone does not establish that uniformity.
The factor is computed from the actual event ratio, with separate measure
and angular bounds. It retains the particle count, collision time,
observation-interval count, normalized fluctuation, mean entropy production
rate, represented probabilities, and bounded multiplicative correction. It
does not turn the leading long-time relation into an exact finite-time
identity.
-/
def PrintedLeadingProbabilityRatioFormulaAt
    (framework : Framework T) : Prop :=
  let particleCount := framework.particleCountValue
  let intervalCount :=
    framework.observationIntervalCountValueAt framework.observationTime
  let collisionTime := framework.collisionTimeValue
  let fluctuation :=
    framework.normalizedFluctuationValueAt framework.positiveProduction
  let reversedFluctuation :=
    framework.normalizedFluctuationValueAt framework.negativeProduction
  let meanRate :=
    framework.meanEntropyProductionRateValueAt framework.meanProduction
  let positiveProbability :=
    framework.probabilityValueAt framework.positiveProbability
  let negativeProbability :=
    framework.probabilityValueAt framework.negativeProbability
  let correctionFactor :=
    framework.selectedComputedCorrection
  let lowerBound :=
    framework.fluctuationWeights.correctionLower
  let upperBound :=
    framework.fluctuationWeights.correctionUpper
  2 <= particleCount ∧
    0 < intervalCount ∧
      0 < collisionTime ∧
        0 < fluctuation ∧
          reversedFluctuation = -fluctuation ∧
            0 < meanRate ∧
              0 < positiveProbability ∧
                0 < negativeProbability ∧
                  0 < lowerBound ∧
                    0 < upperBound ∧
                      lowerBound <= correctionFactor ∧
                        correctionFactor <= upperBound ∧
                          positiveProbability / negativeProbability =
                            correctionFactor *
                              Real.exp
                                (fluctuation *
                                  ((2 : Real) * (particleCount : Real) - 2) *
                                    meanRate * (intervalCount : Real) *
                                      collisionTime)

theorem selected_weight_inputs_derive_the_printed_probability_ratio
    (framework : Framework T) (srb : framework.EstablishedSRBConstruction)
    (inputs : framework.SelectedWeightCalculationInputsAt) :
    framework.PrintedLeadingProbabilityRatioFormulaAt ∧
      framework.fluctuationWeights.NonvacuousProbabilityRatioAt
        (framework.normalizedFluctuationValueAt framework.positiveProduction) framework.selectedFluctuationScale := by
  have source := framework.srb_construction_retains_printed_equations_two_and_three srb
  have physical : framework.fluctuationWeights.PhysicalInputsAt
      (framework.normalizedFluctuationValueAt framework.positiveProduction) framework.selectedFluctuationScale :=
    ⟨source.2.2.2, inputs.2.2.1, inputs.2.2.2.1, inputs.2.2.2.2⟩
  have actual := framework.fluctuationWeights.physical_weights_derive_the_computed_correction _ _ physical
  have lowerPositive : 0 < framework.fluctuationWeights.correctionLower :=
    mul_pos (div_pos physical.2.2.2.1 physical.2.2.2.2.1) physical.2.2.1.1
  have upperPositive : 0 < framework.fluctuationWeights.correctionUpper :=
    mul_pos (div_pos physical.2.2.2.2.1 physical.2.2.2.1) physical.2.2.1.2.1
  rcases inputs.1 with ⟨particles, intervals, collisionTime, fluctuation, opposite, meanRate, _window⟩
  refine ⟨⟨particles, intervals, collisionTime, fluctuation, opposite, meanRate, ?_, ?_,
    lowerPositive, upperPositive, actual.2.1, actual.2.2.1, ?_⟩, actual⟩
  · rw [inputs.2.1.2.1]
    exact actual.1.1.2.2.1
  · rw [inputs.2.1.2.2]
    exact actual.1.1.2.2.2.2.1
  · have exponentIdentity :
        framework.normalizedFluctuationValueAt framework.positiveProduction *
            ((2 : Real) * (framework.particleCountValue : Real) - 2) *
            framework.meanEntropyProductionRateValueAt framework.meanProduction *
            (framework.observationIntervalCountValueAt framework.observationTime : Real) *
            framework.collisionTimeValue =
          framework.normalizedFluctuationValueAt framework.positiveProduction * framework.selectedFluctuationScale := by
      unfold selectedFluctuationScale
      ring
    change framework.probabilityValueAt framework.positiveProbability /
        framework.probabilityValueAt framework.negativeProbability = _
    rw [inputs.2.1.2.1, inputs.2.1.2.2, exponentIdentity]
    exact actual.2.2.2.1

def FluctuationSymmetrySetup (framework : Framework T) : Prop :=
  framework.observationTileSelectedAt
      framework.positiveTile framework.observationTime framework.system
        .longObservation ∧
    framework.observationTileSelectedAt
        framework.negativeTile framework.observationTime framework.system
          .longObservation ∧
      framework.entropyProductionRepresentedByContractionAt
          framework.positiveProduction framework.positiveTile
            framework.phaseSpace framework.system .longObservation ∧
        framework.entropyProductionRepresentedByContractionAt
            framework.negativeProduction framework.negativeTile
              framework.phaseSpace framework.system .longObservation ∧
          framework.productionValuesAreOppositeAt
              framework.positiveProduction framework.negativeProduction
                framework.system .longObservation ∧
            framework.srbWeightAssignsProbabilityAt
                framework.srbWeight framework.positiveTile
                  framework.positiveProbability framework.system
                    .longObservation ∧
              framework.srbWeightAssignsProbabilityAt
                framework.srbWeight framework.negativeTile
                  framework.negativeProbability framework.system
                    .longObservation

def TimeReversalRatioCalculation (framework : Framework T) : Prop :=
  framework.EstablishedSRBConstruction ->
    framework.FluctuationSymmetrySetup ->
      framework.timeReversalPairsTilesAt
          framework.positiveTile framework.negativeTile
            framework.refinedPartition framework.dynamics framework.system
              .longObservation ∧
        framework.stableUnstableJacobianRatioCalculatedAt
            framework.positiveTile framework.negativeTile
              framework.stableManifold framework.unstableManifold
                framework.system .longObservation ∧
          framework.angularCorrectionBoundedAt
              framework.correctionBound framework.stableManifold
                framework.unstableManifold framework.system .longObservation ∧
            framework.SelectedWeightCalculationInputsAt ∧
              (framework.PrintedLeadingProbabilityRatioFormulaAt ->
                framework.leadingLinearProbabilityRatioCalculatedAt
                  framework.positiveProbability framework.negativeProbability
                    framework.positiveProduction framework.observationTime
                      framework.correctionBound framework.system
                        .longObservation)

def FiniteAndLongTimeBridge (framework : Framework T) : Prop :=
  framework.FluctuationSymmetrySetup ->
    framework.leadingLinearProbabilityRatioCalculatedAt
        framework.positiveProbability framework.negativeProbability
          framework.positiveProduction framework.observationTime
            framework.correctionBound framework.system .longObservation ->
      framework.negativeProductionFiniteTimeAdmissibleAt
          framework.negativeProduction framework.negativeTile framework.system
            .longObservation ∧
        framework.negativeFluctuationSuppressedAtLongTimeAt
          framework.negativeProbability framework.observationTime
            framework.system .longObservation

def EstablishedFluctuationSymmetry (framework : Framework T) : Prop :=
  framework.EstablishedSRBConstruction ∧
    framework.FluctuationSymmetrySetup ∧
      framework.TimeReversalRatioCalculation ∧
        framework.FiniteAndLongTimeBridge ∧
          framework.timeReversalPairsTilesAt
              framework.positiveTile framework.negativeTile
                framework.refinedPartition framework.dynamics framework.system
                  .longObservation ∧
            framework.stableUnstableJacobianRatioCalculatedAt
                framework.positiveTile framework.negativeTile
                  framework.stableManifold framework.unstableManifold
                    framework.system .longObservation ∧
              framework.angularCorrectionBoundedAt
                  framework.correctionBound framework.stableManifold
                    framework.unstableManifold framework.system
                      .longObservation ∧
                framework.PrintedLeadingProbabilityRatioFormulaAt ∧
                  framework.leadingLinearProbabilityRatioCalculatedAt
                      framework.positiveProbability framework.negativeProbability
                        framework.positiveProduction framework.observationTime
                          framework.correctionBound framework.system
                            .longObservation ∧
                    framework.negativeProductionFiniteTimeAdmissibleAt
                        framework.negativeProduction framework.negativeTile
                          framework.system .longObservation ∧
                      framework.negativeFluctuationSuppressedAtLongTimeAt
                        framework.negativeProbability framework.observationTime
                          framework.system .longObservation ∧
                        framework.fluctuationWeights.NonvacuousProbabilityRatioAt
                          (framework.normalizedFluctuationValueAt framework.positiveProduction)
                            framework.selectedFluctuationScale

theorem time_reversal_and_srb_weights_yield_long_time_symmetry
    (framework : Framework T)
    (srb : framework.EstablishedSRBConstruction)
    (setup : framework.FluctuationSymmetrySetup)
    (calculation : framework.TimeReversalRatioCalculation)
    (bridge : framework.FiniteAndLongTimeBridge) :
    framework.EstablishedFluctuationSymmetry := by
  rcases calculation srb setup with
    ⟨pair, jacobian, bounded, weightInputs, ratioFromFormula⟩
  rcases framework.selected_weight_inputs_derive_the_printed_probability_ratio srb weightInputs with
    ⟨formula, aggregation⟩
  have ratio := ratioFromFormula formula
  rcases bridge setup ratio with ⟨finite, suppressed⟩
  exact
    ⟨srb, setup, calculation, bridge, pair, jacobian, bounded, formula, ratio,
      finite, suppressed, aggregation⟩

/-- The checked SRB/time-reversal branch retains the printed leading ratio
rather than only a named linear-ratio predicate. -/
theorem time_reversal_ratio_calculation_retains_printed_leading_formula
    (framework : Framework T)
    (srb : framework.EstablishedSRBConstruction)
    (setup : framework.FluctuationSymmetrySetup)
    (calculation : framework.TimeReversalRatioCalculation) :
    framework.PrintedLeadingProbabilityRatioFormulaAt := by
  rcases calculation srb setup with
    ⟨_pair, _jacobian, _bounded, weightInputs, _ratioFromFormula⟩
  exact (framework.selected_weight_inputs_derive_the_printed_probability_ratio srb weightInputs).1

theorem established_fluctuation_symmetry_retains_actual_weighted_aggregation
    (framework : Framework T) (result : framework.EstablishedFluctuationSymmetry) :
    framework.fluctuationWeights.srbModel.NonvacuousWeightedAggregationAt
      framework.fluctuationWeights.selectedEvent := by
  rcases result with ⟨_srb, _setup, _calculation, _bridge, _pair, _jacobian, _bounded,
    _formula, _ratio, _finite, _suppressed, aggregation⟩
  exact aggregation.1.1

theorem selected_weight_inputs_derive_shared_nonvacuous_aggregation
    (framework : Framework T) (srb : framework.EstablishedSRBConstruction)
    (inputs : framework.SelectedWeightCalculationInputsAt) :
    framework.fluctuationWeights.srbModel.NonvacuousWeightedAggregationAt
      framework.fluctuationWeights.selectedEvent :=
  (framework.selected_weight_inputs_derive_the_printed_probability_ratio srb inputs).2.1.1

theorem selected_weight_inputs_derive_shared_logarithmic_estimate
    (framework : Framework T) (srb : framework.EstablishedSRBConstruction)
    (inputs : framework.SelectedWeightCalculationInputsAt) :
    framework.fluctuationWeights.srbModel.NonvacuousLogarithmicEstimateAt
      framework.fluctuationWeights.selectedEvent
      (framework.normalizedFluctuationValueAt framework.positiveProduction * framework.selectedFluctuationScale)
      framework.fluctuationWeights.logCorrectionBound := by
  have actual := (framework.selected_weight_inputs_derive_the_printed_probability_ratio srb inputs).2
  exact actual.2.2.2.2

theorem established_fluctuation_symmetry_retains_the_logarithmic_error_bound
    (framework : Framework T) (result : framework.EstablishedFluctuationSymmetry) :
    framework.fluctuationWeights.srbModel.NonvacuousLogarithmicEstimateAt
      framework.fluctuationWeights.selectedEvent
      (framework.normalizedFluctuationValueAt framework.positiveProduction * framework.selectedFluctuationScale)
      framework.fluctuationWeights.logCorrectionBound := by
  rcases result with ⟨_srb, _setup, _calculation, _bridge, _pair, _jacobian, _bounded,
    _formula, _ratio, _finite, _suppressed, aggregation⟩
  exact aggregation.2.2.2.2

/-! ## Comparison and scope, journal pp. 2696-2697 -/

def NumericalComparisonSetup (framework : Framework T) : Prop :=
  framework.priorShearExperimentAt
    framework.comparisonExperiment framework.system .longObservation

def NumericalComparisonCalculation (framework : Framework T) : Prop :=
  framework.EstablishedFluctuationSymmetry ->
    framework.NumericalComparisonSetup ->
      framework.observedLogRatioLinearAt
          framework.comparisonExperiment framework.positiveProduction
            framework.observationTime framework.system .longObservation ∧
        framework.predictionAgreesWithExperimentAt
            framework.comparisonExperiment framework.srbWeight
              framework.system .longObservation ∧
          framework.linearOddPartIsKeyTestAt
            framework.comparisonExperiment framework.system .longObservation

def EstablishedNumericalComparison (framework : Framework T) : Prop :=
  framework.EstablishedFluctuationSymmetry ∧
    framework.NumericalComparisonSetup ∧
      framework.NumericalComparisonCalculation ∧
        framework.observedLogRatioLinearAt
            framework.comparisonExperiment framework.positiveProduction
              framework.observationTime framework.system .longObservation ∧
          framework.predictionAgreesWithExperimentAt
              framework.comparisonExperiment framework.srbWeight
                framework.system .longObservation ∧
            framework.linearOddPartIsKeyTestAt
              framework.comparisonExperiment framework.system .longObservation

theorem predicted_linear_odd_ratio_matches_selected_experiment
    (framework : Framework T)
    (fluctuation : framework.EstablishedFluctuationSymmetry)
    (setup : framework.NumericalComparisonSetup)
    (calculation : framework.NumericalComparisonCalculation) :
    framework.EstablishedNumericalComparison := by
  rcases calculation fluctuation setup with ⟨linear, agrees, keyTest⟩
  exact ⟨fluctuation, setup, calculation, linear, agrees, keyTest⟩

def ScopeAssessmentCalculation (framework : Framework T) : Prop :=
  framework.EstablishedChaoticHypothesis ->
    framework.EstablishedFluctuationSymmetry ->
      framework.EstablishedNumericalComparison ->
        framework.chaoticHypothesisUnprovedForFluidAt
            framework.system .chaoticHypothesis ∧
          framework.ratioValidOnlyToLeadingLongTimeOrderAt
              framework.system .longObservation ∧
            framework.finiteTimeCorrectionsRemainAt
                framework.correctionBound framework.system .longObservation ∧
              framework.extensionToReversibleFluidDynamicsProposedAt
                framework.dynamics framework.system .fluidExtension

def EstablishedScopeAssessment (framework : Framework T) : Prop :=
  framework.EstablishedChaoticHypothesis ∧
    framework.EstablishedFluctuationSymmetry ∧
      framework.EstablishedNumericalComparison ∧
        framework.ScopeAssessmentCalculation ∧
          framework.chaoticHypothesisUnprovedForFluidAt
              framework.system .chaoticHypothesis ∧
            framework.ratioValidOnlyToLeadingLongTimeOrderAt
                framework.system .longObservation ∧
              framework.finiteTimeCorrectionsRemainAt
                  framework.correctionBound framework.system
                    .longObservation ∧
                framework.extensionToReversibleFluidDynamicsProposedAt
                  framework.dynamics framework.system .fluidExtension

theorem unproved_hyperbolicity_and_bounded_corrections_limit_scope
    (framework : Framework T)
    (chaotic : framework.EstablishedChaoticHypothesis)
    (fluctuation : framework.EstablishedFluctuationSymmetry)
    (comparison : framework.EstablishedNumericalComparison)
    (calculation : framework.ScopeAssessmentCalculation) :
    framework.EstablishedScopeAssessment := by
  rcases calculation chaotic fluctuation comparison with
    ⟨unproved, leading, correction, proposed⟩
  exact
    ⟨chaotic, fluctuation, comparison, calculation, unproved, leading,
      correction, proposed⟩

def CompleteResult (framework : Framework T) : Prop :=
  framework.EstablishedDissipativeReversibleSetup ∧
    framework.EstablishedChaoticHypothesis ∧
      framework.EstablishedSRBConstruction ∧
        framework.EstablishedFluctuationSymmetry ∧
          framework.EstablishedNumericalComparison ∧
            framework.EstablishedScopeAssessment

theorem complete_gallavotti_cohen_1995_logic
    (framework : Framework T)
    (dynamics : framework.EstablishedDissipativeReversibleSetup)
    (chaotic : framework.EstablishedChaoticHypothesis)
    (srb : framework.EstablishedSRBConstruction)
    (symmetry : framework.EstablishedFluctuationSymmetry)
    (comparison : framework.EstablishedNumericalComparison)
    (scope : framework.EstablishedScopeAssessment) :
    framework.CompleteResult :=
  ⟨dynamics, chaotic, srb, symmetry, comparison, scope⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesSystem .chaoticNonequilibriumStatistics
      framework.system ∧
    framework.systemRepresentsWorld framework.system .selectedShearingFluid

def GroundedCompleteResult (framework : Framework T) : Prop :=
  framework.CompleteResult ∧ framework.TheoryModelGrounding

theorem complete_logic_and_grounding_establish_grounded_result
    (framework : Framework T)
    (result : framework.CompleteResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteResult :=
  ⟨result, grounding⟩

/--
The paper-local setup boundary for grounding the chaotic fluctuation model.
It records the dissipative reversible steady state, the explicitly assumed
chaotic/SRB construction, selected reversal-paired tiles with assigned
opposite contraction values, and numerically supported positive mean
contraction. Represented tile probabilities, the leading ratio, finite
negative production, and asymptotic suppression remain outputs.
-/
def SelectedChaoticFluctuationSetup
    (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .dissipativeSteadyState ∧
    framework.validity.validAt framework.system .chaoticHypothesis ∧
      framework.manyParticleFluidAt
          framework.system .dissipativeSteadyState ∧
        framework.chaoticHypothesisAppliedAt
            framework.attractor framework.dynamics framework.system
              .chaoticHypothesis ∧
          framework.srbStatisticsRepresentedByWeightsAt
              framework.srbWeight framework.refinedPartition
                framework.attractor framework.system .chaoticHypothesis ∧
            framework.nonequilibriumStationaryStateAt
                framework.system framework.dynamics
                  .dissipativeSteadyState ∧
              framework.thermostattedAt
                  framework.system framework.dynamics
                    .dissipativeSteadyState ∧
                framework.phaseSpaceContractsAt
                    framework.phaseSpace framework.dynamics framework.system
                      .dissipativeSteadyState ∧
                  framework.timeReversalInvariantAt
                      framework.dynamics framework.system
                        .dissipativeSteadyState ∧
                    framework.observationTileSelectedAt
                        framework.positiveTile framework.observationTime
                          framework.system .longObservation ∧
                      framework.observationTileSelectedAt
                          framework.negativeTile framework.observationTime
                            framework.system .longObservation ∧
                        framework.timeReversalPairsTilesAt
                            framework.positiveTile framework.negativeTile
                              framework.refinedPartition framework.dynamics
                                framework.system .longObservation ∧
                          framework.entropyProductionRepresentedByContractionAt
                              framework.positiveProduction
                                framework.positiveTile framework.phaseSpace
                                  framework.system .longObservation ∧
                            framework.entropyProductionRepresentedByContractionAt
                                framework.negativeProduction
                                  framework.negativeTile framework.phaseSpace
                                    framework.system .longObservation ∧
                              framework.productionValuesAreOppositeAt
                                  framework.positiveProduction
                                    framework.negativeProduction
                                      framework.system .longObservation ∧
                                framework.meanContractionPositiveAt
                                    framework.meanProduction framework.system
                                      .dissipativeSteadyState ∧
                                  framework.meanContractionPositivityNumericallySupportedAt
                                      framework.meanProduction framework.system
                                        .dissipativeSteadyState ∧
                                    ¬framework.meanContractionPositivityMathematicallyEstablishedAt
                                      framework.meanProduction framework.system
                                        .dissipativeSteadyState

/--
The direct source setup for the Gallavotti-Cohen leading ratio. It retains the
selected chaotic fluctuation setup, imported SRB applicability, the actual
Markov-partition and unstable-weight outputs, and the represented positive and
negative fluctuation tiles. It contains no Jacobian ratio or final leading
probability ratio.
-/
def SRBWeightRatioSourceSetup (framework : Framework T) : Prop :=
  framework.SelectedChaoticFluctuationSetup ∧
    framework.SRBConstructionSetup ∧
      framework.markovPartitionExistsAt
          framework.basePartition framework.attractor framework.system
            .chaoticHypothesis ∧
        framework.markovPartitionRefinedAt
            framework.basePartition framework.refinedPartition
              framework.dynamics framework.system .chaoticHypothesis ∧
          framework.inverseUnstableExpansionWeightCalculatedAt
              framework.srbWeight framework.positiveTile
                framework.unstableManifold framework.dynamics framework.system
                  .chaoticHypothesis ∧
            framework.FluctuationSymmetrySetup

/-- The direct stable/unstable Jacobian calculation of the leading ratio. -/
def SRBWeightRatioSourceCalculation (framework : Framework T) : Prop :=
  framework.SRBWeightRatioSourceSetup →
    framework.stableUnstableJacobianRatioCalculatedAt
        framework.positiveTile framework.negativeTile
          framework.stableManifold framework.unstableManifold framework.system
            .longObservation ∧
      framework.angularCorrectionBoundedAt
          framework.correctionBound framework.stableManifold
            framework.unstableManifold framework.system .longObservation ∧
        framework.PrintedLeadingProbabilityRatioFormulaAt ∧
          (framework.PrintedLeadingProbabilityRatioFormulaAt ->
            framework.leadingLinearProbabilityRatioCalculatedAt
              framework.positiveProbability framework.negativeProbability
                framework.positiveProduction framework.observationTime
                  framework.correctionBound framework.system
                    .longObservation)

/-- Extract GC's direct source contract from the paper-local SRB inputs. -/
theorem srb_inputs_realize_srb_weight_ratio_source
    (framework : Framework T)
    (setup : framework.SelectedChaoticFluctuationSetup)
    (srb : framework.EstablishedSRBConstruction)
    (fluctuationSetup : framework.FluctuationSymmetrySetup)
    (ratioCalculation : framework.TimeReversalRatioCalculation) :
    framework.SRBWeightRatioSourceSetup ∧
      framework.SRBWeightRatioSourceCalculation := by
  have srbForCalculation := srb
  have fluctuationSetupForCalculation := fluctuationSetup
  rcases srb with
    ⟨_chaotic, srbSetup, _partitionCalculation, partitionExists, refined,
      weight, _statistics, _formulas⟩
  have sourceSetup : framework.SRBWeightRatioSourceSetup :=
    ⟨setup, srbSetup, partitionExists, refined, weight, fluctuationSetup⟩
  have sourceCalculation : framework.SRBWeightRatioSourceCalculation := by
    intro _sourceSetup
    rcases ratioCalculation srbForCalculation
        fluctuationSetupForCalculation with
      ⟨_pairedTiles, jacobianRatio, boundedCorrection, weightInputs,
        ratioFromFormula⟩
    have formula := (framework.selected_weight_inputs_derive_the_printed_probability_ratio srbForCalculation weightInputs).1
    exact ⟨jacobianRatio, boundedCorrection, formula, ratioFromFormula⟩
  exact ⟨sourceSetup, sourceCalculation⟩

/-- Exact paper-local realization relation for GC's typed ratio source. -/
def GCLeadingProbabilityRatioDerivationObtains
    (framework : Framework T) :
    GCLeadingProbabilityRatioDerivation → Prop
  | .srbMarkovPartitionTimeReversalWeightRatio =>
      framework.SRBWeightRatioSourceSetup ∧
        framework.SRBWeightRatioSourceCalculation ∧
          framework.chaoticHypothesisUnprovedForFluidAt
              framework.system .chaoticHypothesis ∧
            framework.ratioValidOnlyToLeadingLongTimeOrderAt
                framework.system .longObservation ∧
              framework.finiteTimeCorrectionsRemainAt
                  framework.correctionBound framework.system
                    .longObservation ∧
                framework.extensionToReversibleFluidDynamicsProposedAt
                  framework.dynamics framework.system .fluidExtension

theorem established_routes_expose_selected_chaotic_fluctuation_setup
    (framework : Framework T)
    (dynamics : framework.EstablishedDissipativeReversibleSetup)
    (chaotic : framework.EstablishedChaoticHypothesis)
    (srb : framework.EstablishedSRBConstruction)
    (symmetry : framework.EstablishedFluctuationSymmetry) :
    framework.SelectedChaoticFluctuationSetup := by
  rcases dynamics with
    ⟨dynamicalSetup, positivityStatus, _attractorCalculation, _attractor⟩
  rcases dynamicalSetup with
    ⟨validDissipative, fluid, stationary, _sheared, thermostat,
      _phaseSpaceRepresentation, contraction, positiveMean, reversible⟩
  rcases positivityStatus with ⟨positiveSupported, positiveNotEstablished⟩
  rcases chaotic with
    ⟨_dynamicsAgain, validChaotic, _chaoticAssessment, applied,
      _hyperbolic, _manifolds, _transverse, _negligible⟩
  rcases srb with
    ⟨_chaoticAgain, _srbSetup, _partitionCalculation, _partitionExists,
      _refined, _weight, statistics, _formulas⟩
  rcases symmetry with
    ⟨_srbAgain, symmetrySetup, _ratioCalculation, _finiteBridge, paired,
      _jacobian, _boundedCorrection, _printedFormula, _calculatedRatio,
      _finiteNegative, _suppressed⟩
  rcases symmetrySetup with
    ⟨positiveSelected, negativeSelected, positiveEntropy, negativeEntropy,
      oppositeProduction, _positiveProbability, _negativeProbability⟩
  exact
    ⟨validDissipative, validChaotic, fluid, applied, statistics, stationary,
      thermostat, contraction, reversible, positiveSelected, negativeSelected,
      paired, positiveEntropy, negativeEntropy,
      oppositeProduction, positiveMean, positiveSupported,
      positiveNotEstablished⟩

/-! ## Shared entropy-production fluctuation-symmetry realization -/

/--
Interpret the selected SRB tiles and long-observation ratio in the shared
fluctuation-symmetry vocabulary. Hyperbolicity remains an applied hypothesis,
and the bounded correction remains part of the ratio and scope relations.
-/
def selectedEntropyProductionFluctuationContext
    (framework : Framework T) :
    EntropyProductionFluctuationContext
      T.System T.Dynamics T.Tile T.Production T.Probability T.Weight T.Time
        Regime where
  selectedSystem := framework.system
  selectedDynamics := framework.dynamics
  selectedPositiveWindow := framework.positiveTile
  selectedNegativeWindow := framework.negativeTile
  selectedPositiveProduction := framework.positiveProduction
  selectedNegativeProduction := framework.negativeProduction
  selectedMeanProduction := framework.meanProduction
  selectedPositiveProbability := framework.positiveProbability
  selectedNegativeProbability := framework.negativeProbability
  selectedProbabilityConstruction := framework.srbWeight
  selectedObservationTime := framework.observationTime
  selectedLongTime := framework.observationTime
  selectedRegime := .longObservation
  validAt := fun system regime =>
    system = framework.system ∧ regime = .longObservation ∧
      framework.validity.validAt system .dissipativeSteadyState ∧
        framework.validity.validAt system .chaoticHypothesis
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .longObservation ∧
      framework.manyParticleFluidAt system .dissipativeSteadyState
  probabilityConstructionQualifiedAt := fun weight system regime =>
    weight = framework.srbWeight ∧ system = framework.system ∧
      regime = .longObservation ∧
        framework.chaoticHypothesisAppliedAt
            framework.attractor framework.dynamics system
              .chaoticHypothesis ∧
          framework.srbStatisticsRepresentedByWeightsAt
            framework.srbWeight framework.refinedPartition
              framework.attractor system .chaoticHypothesis
  nonequilibriumStationaryAt := fun system dynamics regime =>
    system = framework.system ∧ dynamics = framework.dynamics ∧
      regime = .longObservation ∧
        framework.nonequilibriumStationaryStateAt
          system dynamics .dissipativeSteadyState
  dissipativeAt := fun system dynamics regime =>
    system = framework.system ∧ dynamics = framework.dynamics ∧
      regime = .longObservation ∧
        framework.thermostattedAt
            system dynamics .dissipativeSteadyState ∧
          framework.phaseSpaceContractsAt
            framework.phaseSpace dynamics system .dissipativeSteadyState
  reversingSymmetryAt := fun dynamics system regime =>
    dynamics = framework.dynamics ∧ system = framework.system ∧
      regime = .longObservation ∧
        framework.timeReversalInvariantAt
          dynamics system .dissipativeSteadyState
  windowSelectedAt := fun tile time system regime =>
    time = framework.observationTime ∧ system = framework.system ∧
      regime = .longObservation ∧
        framework.observationTileSelectedAt tile time system regime
  windowsReversalPairedAt :=
    fun positiveTile negativeTile dynamics system regime =>
      positiveTile = framework.positiveTile ∧
        negativeTile = framework.negativeTile ∧
          dynamics = framework.dynamics ∧ system = framework.system ∧
            regime = .longObservation ∧
              framework.timeReversalPairsTilesAt
                positiveTile negativeTile framework.refinedPartition dynamics
                  system regime
  productionsAssignedToWindowsAt :=
    fun positiveProduction negativeProduction positiveTile negativeTile
        system regime =>
      positiveProduction = framework.positiveProduction ∧
        negativeProduction = framework.negativeProduction ∧
          positiveTile = framework.positiveTile ∧
            negativeTile = framework.negativeTile ∧
              system = framework.system ∧ regime = .longObservation ∧
                framework.entropyProductionRepresentedByContractionAt
                    positiveProduction positiveTile framework.phaseSpace
                      system regime ∧
                  framework.entropyProductionRepresentedByContractionAt
                    negativeProduction negativeTile framework.phaseSpace
                      system regime
  productionValuesOppositeAt :=
    fun positiveProduction negativeProduction system regime =>
      system = framework.system ∧ regime = .longObservation ∧
        framework.productionValuesAreOppositeAt
          positiveProduction negativeProduction system regime
  meanProductionPositiveAt := fun production system regime =>
    production = framework.meanProduction ∧ system = framework.system ∧
      regime = .longObservation ∧
        framework.meanContractionPositiveAt
          production system .dissipativeSteadyState ∧
        framework.meanContractionPositivityNumericallySupportedAt
          production system .dissipativeSteadyState ∧
          ¬framework.meanContractionPositivityMathematicallyEstablishedAt
            production system .dissipativeSteadyState
  probabilityConstructionRepresentsWindowAt :=
    fun weight probability tile system regime =>
      weight = framework.srbWeight ∧ system = framework.system ∧
        regime = .longObservation ∧
          framework.srbWeightAssignsProbabilityAt
            weight tile probability system regime
  leadingLinearRatioCalculatedAt :=
    fun positiveProbability negativeProbability positiveProduction time system
        regime =>
      system = framework.system ∧ regime = .longObservation ∧
        framework.leadingLinearProbabilityRatioCalculatedAt
          positiveProbability negativeProbability positiveProduction time
            framework.correctionBound system regime
  finiteNegativeProductionAdmissibleAt :=
    fun negativeProduction negativeTile system regime =>
      system = framework.system ∧ regime = .longObservation ∧
        framework.negativeProductionFiniteTimeAdmissibleAt
          negativeProduction negativeTile system regime
  negativeWindowHasNegativeEntropyProductionAt :=
    fun negativeProduction negativeTile system regime =>
      system = framework.system ∧ regime = .longObservation ∧
        framework.negativeProductionFiniteTimeAdmissibleAt
            negativeProduction negativeTile system regime ∧
          framework.entropyProductionRepresentedByContractionAt
            negativeProduction negativeTile framework.phaseSpace system regime
  negativeProbabilitySuppressedAtLongTimeAt :=
    fun negativeProbability time system regime =>
      system = framework.system ∧ regime = .longObservation ∧
        framework.negativeFluctuationSuppressedAtLongTimeAt
          negativeProbability time system regime
  longTimePositiveProductionDominatesAt := fun system regime =>
    system = framework.system ∧ regime = .longObservation ∧
      framework.meanContractionPositiveAt
          framework.meanProduction system .dissipativeSteadyState ∧
        framework.negativeFluctuationSuppressedAtLongTimeAt
          framework.negativeProbability framework.observationTime system
            .longObservation
  ratioScopeQualifiedAt := fun system regime =>
    system = framework.system ∧ regime = .longObservation ∧
      framework.chaoticHypothesisUnprovedForFluidAt
          system .chaoticHypothesis ∧
        framework.ratioValidOnlyToLeadingLongTimeOrderAt
            system .longObservation ∧
          framework.finiteTimeCorrectionsRemainAt
              framework.correctionBound system .longObservation ∧
            framework.extensionToReversibleFluidDynamicsProposedAt
              framework.dynamics system .fluidExtension

def selectedEntropyProductionFluctuationModel
    (framework : Framework T) :
    EntropyProductionFluctuationModel
      T.System T.Dynamics T.Tile T.Production T.Probability T.Weight T.Time
        Regime :=
  framework.selectedEntropyProductionFluctuationContext.selectedModel

theorem entropy_production_fluctuation_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedEntropyProductionFluctuationContext
      |>.SelectedFluctuationSemanticsAt
        framework.selectedEntropyProductionFluctuationModel :=
  rfl

theorem paper_inputs_make_shared_selected_fluctuation_setup
    (framework : Framework T)
    (setup : framework.SelectedChaoticFluctuationSetup) :
    framework.selectedEntropyProductionFluctuationContext
      |>.SelectedFluctuationSetupAt
        framework.selectedEntropyProductionFluctuationModel := by
  rcases setup with
    ⟨validDissipative, validChaotic, fluid, applied, statistics, stationary,
      thermostat, contraction, reversible, positiveSelected, negativeSelected,
      paired, positiveEntropy, negativeEntropy, oppositeProduction,
      positiveMean, positiveSupported, positiveNotEstablished⟩
  exact
    ⟨framework.entropy_production_fluctuation_model_retains_paper_semantics,
      ⟨⟨rfl, rfl, validDissipative, validChaotic⟩,
        ⟨rfl, rfl, fluid⟩,
        ⟨rfl, rfl, rfl, applied, statistics⟩,
        ⟨rfl, rfl, rfl, stationary⟩,
        ⟨rfl, rfl, rfl, thermostat, contraction⟩,
        ⟨rfl, rfl, rfl, reversible⟩,
        ⟨rfl, rfl, rfl, positiveSelected⟩,
        ⟨rfl, rfl, rfl, negativeSelected⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, paired⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, positiveEntropy,
          negativeEntropy⟩,
        ⟨rfl, rfl, oppositeProduction⟩,
        ⟨rfl, rfl, rfl, positiveMean, positiveSupported,
          positiveNotEstablished⟩⟩⟩

def selectedEntropyProductionFluctuationInterpretation
    (framework : Framework T) :
    EntropyProductionFluctuationInterpretation
      Theory World T.System T.Dynamics T.Tile T.Production T.Probability
        T.Weight T.Time Regime where
  theoryUsesFluctuationModel := fun theory model =>
    theory = .chaoticNonequilibriumStatistics ∧
      framework.theoryUsesSystem theory model.system
  fluctuationModelRepresentsWorld := fun model world =>
    world = .selectedShearingFluid ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .chaoticNonequilibriumStatistics ∧
      (framework.selectedEntropyProductionFluctuationContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedShearingFluid ∧
      (framework.selectedEntropyProductionFluctuationContext
        |>.SharedClaimHoldsAt model claim)

theorem gc_routes_make_shared_fluctuation_route_applicable
    (framework : Framework T)
    (dynamics : framework.EstablishedDissipativeReversibleSetup)
    (chaotic : framework.EstablishedChaoticHypothesis)
    (srb : framework.EstablishedSRBConstruction)
    (symmetry : framework.EstablishedFluctuationSymmetry)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedEntropyProductionFluctuationContext
      |>.FluctuationSymmetryRouteApplicableAt
        framework.selectedEntropyProductionFluctuationModel := by
  have selectedSetup :=
    framework.paper_inputs_make_shared_selected_fluctuation_setup
      (framework
        |>.established_routes_expose_selected_chaotic_fluctuation_setup
          dynamics chaotic srb symmetry)
  rcases dynamics with
    ⟨dynamicalSetup, positivityStatus, _attractorCalculation, _attractor⟩
  rcases dynamicalSetup with
    ⟨validDissipative, fluid, stationary, _sheared, thermostat,
      _phaseSpaceRepresentation, contraction, positiveMean, reversible⟩
  rcases positivityStatus with ⟨positiveSupported, positiveNotEstablished⟩
  rcases chaotic with
    ⟨_dynamicsAgain, validChaotic, _chaoticAssessment, applied,
      _hyperbolic, _manifolds, _transverse, _negligible⟩
  rcases srb with
    ⟨_chaoticAgain, _srbSetup, _partitionCalculation, _partitionExists,
      _refined, _weight, statistics, _formulas⟩
  rcases symmetry with
    ⟨_srbAgain, symmetrySetup, _ratioCalculation, _finiteBridge, paired,
      _jacobian, _boundedCorrection, _printedFormula, calculatedRatio,
      finiteNegative, suppressed, _aggregation⟩
  rcases symmetrySetup with
    ⟨positiveSelected, negativeSelected, positiveEntropy, negativeEntropy,
      oppositeProduction, positiveProbability, negativeProbability⟩
  rcases scope with
    ⟨_chaoticScope, _symmetryScope, _comparisonScope, _scopeCalculation,
      unproved, leadingOnly, finiteCorrections, proposedExtension⟩
  have probabilityCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.ProbabilityRepresentationCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, positiveProbability⟩,
        ⟨rfl, rfl, rfl, negativeProbability⟩⟩
  have ratioCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.LeadingRatioCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup _positiveProbability _negativeProbability
    exact
      ⟨⟨rfl, rfl, calculatedRatio⟩,
        ⟨rfl, rfl, unproved, leadingOnly, finiteCorrections,
          proposedExtension⟩⟩
  have finiteBridge :
      framework.selectedEntropyProductionFluctuationContext
        |>.FiniteNegativeProductionBridgeAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup _ratio
    exact
      ⟨⟨rfl, rfl, finiteNegative⟩,
        ⟨rfl, rfl, finiteNegative, negativeEntropy⟩⟩
  have asymptoticCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.AsymptoticSuppressionCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup _ratio
    exact
      ⟨⟨rfl, rfl, suppressed⟩,
        ⟨rfl, rfl, positiveMean, suppressed⟩⟩
  exact
    framework.selectedEntropyProductionFluctuationContext
      |>.setup_and_calculations_make_fluctuation_route_applicable
        selectedSetup.1 selectedSetup.2 probabilityCalculation
          ratioCalculation finiteBridge asymptoticCalculation

/--
The source-shaped SRB weight calculation supplies the ratio without assuming
an established fluctuation-symmetry result or either later finite/asymptotic
output. The unproved chaotic hypothesis and bounded-correction scope remain
explicit inputs rather than being inferred from time reversal.
-/
theorem gc_source_inputs_make_shared_qualified_ratio_route_applicable
    (framework : Framework T)
    (sourceSetup : framework.SRBWeightRatioSourceSetup)
    (sourceCalculation : framework.SRBWeightRatioSourceCalculation)
    (unproved :
      framework.chaoticHypothesisUnprovedForFluidAt
        framework.system .chaoticHypothesis)
    (leadingOnly :
      framework.ratioValidOnlyToLeadingLongTimeOrderAt
        framework.system .longObservation)
    (finiteCorrections :
      framework.finiteTimeCorrectionsRemainAt
        framework.correctionBound framework.system .longObservation)
    (proposedExtension :
      framework.extensionToReversibleFluidDynamicsProposedAt
        framework.dynamics framework.system .fluidExtension) :
    framework.selectedEntropyProductionFluctuationContext
      |>.QualifiedFluctuationRatioRouteApplicableAt
        framework.selectedEntropyProductionFluctuationModel := by
  have sourceSetupForCalculation := sourceSetup
  rcases sourceSetup with
    ⟨selectedSourceSetup, _srbSetup, _partitionExists, _refined, _weight,
      fluctuationSetup⟩
  have selectedSetup :=
    framework.paper_inputs_make_shared_selected_fluctuation_setup
      selectedSourceSetup
  rcases fluctuationSetup with
    ⟨_positiveSelected, _negativeSelected, _positiveEntropy,
      _negativeEntropy, _oppositeProduction, positiveProbability,
      negativeProbability⟩
  have probabilityCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.ProbabilityRepresentationCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, positiveProbability⟩,
        ⟨rfl, rfl, rfl, negativeProbability⟩⟩
  have sharedRatioCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.LeadingProbabilityRatioCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup _positiveProbability _negativeProbability
    rcases sourceCalculation sourceSetupForCalculation with
      ⟨_jacobian, _bounded, formula, ratioFromFormula⟩
    exact ⟨rfl, rfl, ratioFromFormula formula⟩
  have qualifiedScope :
      framework.selectedEntropyProductionFluctuationModel
        |>.ratioScopeQualifiedAt
          framework.selectedEntropyProductionFluctuationModel.system
            framework.selectedEntropyProductionFluctuationModel.regime :=
    ⟨rfl, rfl, unproved, leadingOnly, finiteCorrections,
      proposedExtension⟩
  exact
    ⟨selectedSetup.1, selectedSetup.2, probabilityCalculation,
      sharedRatioCalculation, qualifiedScope⟩

theorem gc_srb_weight_calculation_realizes_structural_ratio_explanation
    (framework : Framework T)
    (setup : framework.SelectedChaoticFluctuationSetup)
    (srb : framework.EstablishedSRBConstruction)
    (fluctuationSetup : framework.FluctuationSymmetrySetup)
    (ratioCalculation : framework.TimeReversalRatioCalculation)
    (unproved :
      framework.chaoticHypothesisUnprovedForFluidAt
        framework.system .chaoticHypothesis)
    (leadingOnly :
      framework.ratioValidOnlyToLeadingLongTimeOrderAt
        framework.system .longObservation)
    (finiteCorrections :
      framework.finiteTimeCorrectionsRemainAt
        framework.correctionBound framework.system .longObservation)
    (proposedExtension :
      framework.extensionToReversibleFluidDynamicsProposedAt
        framework.dynamics framework.system .fluidExtension) :
    framework.selectedEntropyProductionFluctuationContext
      |>.RouteStructuralLeadingProbabilityRatioExplanationAt
        framework.selectedEntropyProductionFluctuationModel := by
  have selectedSetup :=
    framework.paper_inputs_make_shared_selected_fluctuation_setup setup
  have fluctuationSetupForCalculation := fluctuationSetup
  rcases fluctuationSetup with
    ⟨_positiveSelected, _negativeSelected, _positiveEntropy,
      _negativeEntropy, _oppositeProduction, positiveProbability,
      negativeProbability⟩
  have probabilityCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.ProbabilityRepresentationCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, positiveProbability⟩,
        ⟨rfl, rfl, rfl, negativeProbability⟩⟩
  have sharedRatioCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.LeadingProbabilityRatioCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup _positiveProbability _negativeProbability
    rcases ratioCalculation srb fluctuationSetupForCalculation with
      ⟨_pairedTiles, _jacobianRatio, _boundedCorrection, weightInputs,
        ratioFromFormula⟩
    have formula := (framework.selected_weight_inputs_derive_the_printed_probability_ratio srb weightInputs).1
    have calculatedRatio := ratioFromFormula formula
    exact ⟨rfl, rfl, calculatedRatio⟩
  have qualifiedScope :
      framework.selectedEntropyProductionFluctuationModel
        |>.ratioScopeQualifiedAt
          framework.selectedEntropyProductionFluctuationModel.system
            framework.selectedEntropyProductionFluctuationModel.regime :=
    ⟨rfl, rfl, unproved, leadingOnly, finiteCorrections,
      proposedExtension⟩
  apply
    framework.selectedEntropyProductionFluctuationContext
      |>.qualified_fluctuation_ratio_route_realizes_structural_probability_ratio_explanation
  exact
    ⟨selectedSetup.1, selectedSetup.2, probabilityCalculation,
      sharedRatioCalculation, qualifiedScope⟩

/--
GC's direct SRB/Markov-partition, time-reversal Jacobian, bounded-correction,
and leading-order premises realize a source-sensitive explanation distinct
from ECM's finite-segment aggregation.
-/
theorem gc_srb_weight_calculation_realizes_source_structural_ratio_explanation
    (framework : Framework T)
    (setup : framework.SelectedChaoticFluctuationSetup)
    (srb : framework.EstablishedSRBConstruction)
    (fluctuationSetup : framework.FluctuationSymmetrySetup)
    (ratioCalculation : framework.TimeReversalRatioCalculation)
    (unproved :
      framework.chaoticHypothesisUnprovedForFluidAt
        framework.system .chaoticHypothesis)
    (leadingOnly :
      framework.ratioValidOnlyToLeadingLongTimeOrderAt
        framework.system .longObservation)
    (finiteCorrections :
      framework.finiteTimeCorrectionsRemainAt
        framework.correctionBound framework.system .longObservation)
    (proposedExtension :
      framework.extensionToReversibleFluidDynamicsProposedAt
        framework.dynamics framework.system .fluidExtension) :
    framework.selectedEntropyProductionFluctuationContext
      |>.RouteSourceStructuralLeadingProbabilityRatioExplanationAt
        framework.selectedEntropyProductionFluctuationModel
          .srbMarkovPartitionTimeReversalWeightRatio
            framework.GCLeadingProbabilityRatioDerivationObtains := by
  have source :=
    framework.srb_inputs_realize_srb_weight_ratio_source
      setup srb fluctuationSetup ratioCalculation
  have route :=
    framework.gc_source_inputs_make_shared_qualified_ratio_route_applicable
      source.1 source.2 unproved leadingOnly finiteCorrections
        proposedExtension
  exact
    framework.selectedEntropyProductionFluctuationContext
      |>.source_derivation_and_qualified_route_realize_source_structural_probability_ratio_explanation
        .srbMarkovPartitionTimeReversalWeightRatio
          framework.GCLeadingProbabilityRatioDerivationObtains
            ⟨source.1, source.2, unproved, leadingOnly, finiteCorrections,
              proposedExtension⟩ route

theorem gc_routes_establish_shared_entropy_production_fluctuation_symmetry
    (framework : Framework T)
    (dynamics : framework.EstablishedDissipativeReversibleSetup)
    (chaotic : framework.EstablishedChaoticHypothesis)
    (srb : framework.EstablishedSRBConstruction)
    (symmetry : framework.EstablishedFluctuationSymmetry)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedEntropyProductionFluctuationContext
      |>.EstablishedEntropyProductionFluctuationSymmetryAt
        framework.selectedEntropyProductionFluctuationModel :=
  framework.selectedEntropyProductionFluctuationContext
    |>.applicable_route_establishes_entropy_production_fluctuation_symmetry
      (framework.gc_routes_make_shared_fluctuation_route_applicable
        dynamics chaotic srb symmetry scope)

/--
The assumed chaotic/SRB construction supplies its own selected reversible
nonequilibrium state, paired probability-bearing windows, and leading-order
long-time direction. This is not an exact finite-time arrow or a proof of the
chaotic hypothesis for the fluid.
-/
theorem gc_routes_establish_selected_reversible_temporal_asymmetry
    (framework : Framework T)
    (dynamics : framework.EstablishedDissipativeReversibleSetup)
    (chaotic : framework.EstablishedChaoticHypothesis)
    (srb : framework.EstablishedSRBConstruction)
    (symmetry : framework.EstablishedFluctuationSymmetry)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedEntropyProductionFluctuationModel
      |>.selectedTemporalAsymmetryContext.DirectedTemporalAsymmetryAt
        framework.selectedEntropyProductionFluctuationModel.system
          framework.selectedEntropyProductionFluctuationModel.dynamics
          framework.selectedEntropyProductionFluctuationModel.probabilityConstruction
          framework.selectedEntropyProductionFluctuationModel.positiveWindow
          framework.selectedEntropyProductionFluctuationModel.negativeWindow
          framework.selectedEntropyProductionFluctuationModel.positiveProbability
          framework.selectedEntropyProductionFluctuationModel.negativeProbability
          framework.selectedEntropyProductionFluctuationModel.regime :=
  framework.selectedEntropyProductionFluctuationContext
    |>.established_fluctuation_symmetry_establishes_temporal_asymmetry
      (framework.gc_routes_establish_shared_entropy_production_fluctuation_symmetry
        dynamics chaotic srb symmetry scope)

/--
Journal pp. 2694-2697 supply one inhabited shared route: dissipative
reversible dynamics, the explicitly assumed chaotic/SRB construction,
time-reversed tiles, the leading long-time ratio, finite negative production,
and asymptotic suppression remain tied to one selected shearing fluid. This
projection keeps the bounded-correction and unproved-hypothesis scope.
-/
theorem
    gc_routes_exhibit_nonvacuous_shared_entropy_production_fluctuation_symmetry
    (framework : Framework T)
    (dynamics : framework.EstablishedDissipativeReversibleSetup)
    (chaotic : framework.EstablishedChaoticHypothesis)
    (srb : framework.EstablishedSRBConstruction)
    (symmetry : framework.EstablishedFluctuationSymmetry)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedEntropyProductionFluctuationModel
      |>.NonvacuousEntropyProductionFluctuationSymmetryAt :=
  framework.selectedEntropyProductionFluctuationContext
    |>.established_fluctuation_exhibits_nonvacuous_entropy_production_fluctuation_symmetry
      (framework.gc_routes_establish_shared_entropy_production_fluctuation_symmetry
        dynamics chaotic srb symmetry scope)

theorem fluctuation_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup : framework.SelectedChaoticFluctuationSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedEntropyProductionFluctuationContext
      |>.TheoryModelGroundingAt
        framework.selectedEntropyProductionFluctuationInterpretation
          .chaoticNonequilibriumStatistics .selectedShearingFluid
            framework.selectedEntropyProductionFluctuationModel := by
  apply
    framework.selectedEntropyProductionFluctuationContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedEntropyProductionFluctuationInterpretation
  · exact framework.entropy_production_fluctuation_model_retains_paper_semantics
  · exact
      framework.paper_inputs_make_shared_selected_fluctuation_setup setup
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem gc_routes_establish_grounded_shared_fluctuation_symmetry
    (framework : Framework T)
    (dynamics : framework.EstablishedDissipativeReversibleSetup)
    (chaotic : framework.EstablishedChaoticHypothesis)
    (srb : framework.EstablishedSRBConstruction)
    (symmetry : framework.EstablishedFluctuationSymmetry)
    (scope : framework.EstablishedScopeAssessment)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedEntropyProductionFluctuationContext
      |>.TheoryModelGroundedEntropyProductionFluctuationSymmetryAt
        framework.selectedEntropyProductionFluctuationInterpretation
          .chaoticNonequilibriumStatistics .selectedShearingFluid
            framework.selectedEntropyProductionFluctuationModel := by
  apply
    framework.selectedEntropyProductionFluctuationContext
      |>.established_symmetry_and_grounding_establish_grounded_result
        framework.selectedEntropyProductionFluctuationInterpretation
  · exact
      framework.gc_routes_establish_shared_entropy_production_fluctuation_symmetry
        dynamics chaotic srb symmetry scope
  · exact
      framework.fluctuation_model_inputs_establish_theory_model_grounding
        (framework
          |>.established_routes_expose_selected_chaotic_fluctuation_setup
            dynamics chaotic srb symmetry)
          grounding

theorem grounded_gc_fluctuation_symmetry_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedEntropyProductionFluctuationContext
        |>.TheoryModelGroundedEntropyProductionFluctuationSymmetryAt
          framework.selectedEntropyProductionFluctuationInterpretation
            .chaoticNonequilibriumStatistics .selectedShearingFluid
              framework.selectedEntropyProductionFluctuationModel) :
    forall claim : EntropyProductionFluctuationClaim,
      ((framework.selectedEntropyProductionFluctuationContext
        |>.toTheoryModelContext
          framework.selectedEntropyProductionFluctuationInterpretation)
        |>.theoryEntails
          (EntropyProductionFluctuationContext.fluctuationTheoryAt
            Theory.chaoticNonequilibriumStatistics
              framework.selectedEntropyProductionFluctuationModel) claim ()) ∧
        ((framework.selectedEntropyProductionFluctuationContext
          |>.toTheoryModelContext
            framework.selectedEntropyProductionFluctuationInterpretation)
          |>.trueIn
            (EntropyProductionFluctuationContext.fluctuationWorldAt
              World.selectedShearingFluid
                framework.selectedEntropyProductionFluctuationModel) claim ()) :=
  framework.selectedEntropyProductionFluctuationContext
    |>.grounded_fluctuation_symmetry_transfers_all_claims_to_theory_and_world
      framework.selectedEntropyProductionFluctuationInterpretation grounded

namespace Countermodels

inductive HyperbolicityPoint where
  | first
  | second
deriving DecidableEq

structure ReducedDissipativeReversibleModel where
  meanContraction : Real
  forwardStep : HyperbolicityPoint -> HyperbolicityPoint
  inverseStep : HyperbolicityPoint -> HyperbolicityPoint
  timeReversal : HyperbolicityPoint -> HyperbolicityPoint
  stableDirectionPresentAt : HyperbolicityPoint -> Bool
  unstableDirectionPresentAt : HyperbolicityPoint -> Bool
  transverseDirectionsAt : HyperbolicityPoint -> Bool

def realizesDissipativeReversibleDynamics
    (model : ReducedDissipativeReversibleModel) : Prop :=
  0 < model.meanContraction ∧
    ∀ point : HyperbolicityPoint,
      model.inverseStep (model.forwardStep point) = point ∧
        model.forwardStep (model.inverseStep point) = point ∧
          model.timeReversal (model.timeReversal point) = point ∧
            model.timeReversal (model.forwardStep point) =
              model.inverseStep (model.timeReversal point)

def realizesUniformHyperbolicityData
    (model : ReducedDissipativeReversibleModel) : Prop :=
  ∀ point : HyperbolicityPoint,
    model.stableDirectionPresentAt point = true ∧
      model.unstableDirectionPresentAt point = true ∧
        model.transverseDirectionsAt point = true

def dissipativeReversibleWithoutHyperbolicity :
    ReducedDissipativeReversibleModel where
  meanContraction := 1
  forwardStep
    | .first => .second
    | .second => .first
  inverseStep
    | .first => .second
    | .second => .first
  timeReversal := fun point => point
  stableDirectionPresentAt := fun _point => false
  unstableDirectionPresentAt := fun _point => false
  transverseDirectionsAt := fun _point => false

theorem dissipation_and_reversal_do_not_verify_hyperbolicity :
    realizesDissipativeReversibleDynamics
        dissipativeReversibleWithoutHyperbolicity ∧
      ¬realizesUniformHyperbolicityData
        dissipativeReversibleWithoutHyperbolicity := by
  constructor
  · constructor
    · norm_num [dissipativeReversibleWithoutHyperbolicity]
    · intro point
      cases point <;> decide
  · intro hyperbolic
    have stable := (hyperbolic .first).1
    cases stable

structure ReducedMeanContractionEvidenceModel where
  estimatedMeanContraction : Real
  uncertainty : Real
  sampledPhaseContractionAt : Fin 2 → Real
  invariantMeanContraction : Real

def supportsPositiveMeanContraction
    (model : ReducedMeanContractionEvidenceModel) : Prop :=
  0 <= model.uncertainty ∧
    model.uncertainty < model.estimatedMeanContraction ∧
      (model.sampledPhaseContractionAt 0 +
        model.sampledPhaseContractionAt 1) / 2 =
          model.estimatedMeanContraction

def establishesPositiveInvariantContraction
    (model : ReducedMeanContractionEvidenceModel) : Prop :=
  0 < model.invariantMeanContraction

def positiveMeanContractionEvidenceWithoutProof :
    ReducedMeanContractionEvidenceModel where
  estimatedMeanContraction := 2
  uncertainty := 1
  sampledPhaseContractionAt := fun _sample => 2
  invariantMeanContraction := -1

theorem numerical_mean_contraction_support_does_not_become_mathematical_proof :
    supportsPositiveMeanContraction
        positiveMeanContractionEvidenceWithoutProof ∧
      ¬establishesPositiveInvariantContraction
        positiveMeanContractionEvidenceWithoutProof := by
  constructor
  · norm_num [supportsPositiveMeanContraction,
      positiveMeanContractionEvidenceWithoutProof]
    rfl
  · norm_num [establishesPositiveInvariantContraction,
      positiveMeanContractionEvidenceWithoutProof]

def importedHyperbolicModel : ReducedDissipativeReversibleModel :=
  {
    dissipativeReversibleWithoutHyperbolicity with
    stableDirectionPresentAt := fun _point => true
    unstableDirectionPresentAt := fun _point => true
    transverseDirectionsAt := fun _point => true
  }

structure ReducedMarkovPartitionApplication where
  tileCount : Nat
  refinementDepth : Nat
  sourceDynamics : ReducedDissipativeReversibleModel

def realizesImportedMarkovPartition
    (application : ReducedMarkovPartitionApplication) : Prop :=
  0 < application.tileCount ∧
    0 < application.refinementDepth ∧
      realizesUniformHyperbolicityData application.sourceDynamics

def importedAnosovMarkovApplication :
    ReducedMarkovPartitionApplication where
  tileCount := 2
  refinementDepth := 1
  sourceDynamics := importedHyperbolicModel

theorem imported_markov_partition_theory_does_not_make_fluid_anosov :
    realizesImportedMarkovPartition importedAnosovMarkovApplication ∧
      ¬realizesUniformHyperbolicityData
        dissipativeReversibleWithoutHyperbolicity := by
  constructor
  · constructor
    · norm_num [importedAnosovMarkovApplication]
    · constructor
      · norm_num [importedAnosovMarkovApplication]
      · intro point
        cases point <;> decide
  · exact dissipation_and_reversal_do_not_verify_hyperbolicity.2

structure ReducedPrintedLeadingRatioModel where
  particleCount : Nat
  intervalCount : Nat
  collisionTime : Real
  fluctuation : Real
  reversedFluctuation : Real
  meanRate : Real
  positiveProbability : Real
  negativeProbability : Real
  correctionFactor : Real
  lowerBound : Real
  upperBound : Real

def hasNamedLeadingRatioCalculation
    (model : ReducedPrintedLeadingRatioModel) : Prop :=
  2 <= model.particleCount ∧
    0 < model.intervalCount ∧
      0 < model.collisionTime ∧
        0 < model.fluctuation ∧
          0 < model.meanRate ∧
            0 < model.positiveProbability ∧
              0 < model.negativeProbability ∧
                0 < model.lowerBound ∧
                  model.lowerBound <= model.correctionFactor ∧
                    model.correctionFactor <= model.upperBound

def realizesPrintedLeadingProbabilityRatio
    (model : ReducedPrintedLeadingRatioModel) : Prop :=
  2 <= model.particleCount ∧
    0 < model.intervalCount ∧
      0 < model.collisionTime ∧
        0 < model.fluctuation ∧
          model.reversedFluctuation = -model.fluctuation ∧
            0 < model.meanRate ∧
              0 < model.positiveProbability ∧
                0 < model.negativeProbability ∧
                  0 < model.lowerBound ∧
                    0 < model.upperBound ∧
                      model.lowerBound <= model.correctionFactor ∧
                        model.correctionFactor <= model.upperBound ∧
                          model.positiveProbability /
                              model.negativeProbability =
                            model.correctionFactor *
                              Real.exp
                                (model.fluctuation *
                                  ((2 : Real) *
                                      (model.particleCount : Real) - 2) *
                                    model.meanRate *
                                      (model.intervalCount : Real) *
                                        model.collisionTime)

def wrongPrintedLeadingRatioModel :
    ReducedPrintedLeadingRatioModel :=
  {
    particleCount := 2
    intervalCount := 1
    collisionTime := 1
    fluctuation := 1
    reversedFluctuation := 0
    meanRate := 1
    positiveProbability := 1
    negativeProbability := 1
    correctionFactor := 1
    lowerBound := 1
    upperBound := 1
  }

theorem named_leading_ratio_does_not_supply_printed_probability_ratio :
    hasNamedLeadingRatioCalculation wrongPrintedLeadingRatioModel ∧
      ¬realizesPrintedLeadingProbabilityRatio
        wrongPrintedLeadingRatioModel := by
  constructor
  · norm_num [hasNamedLeadingRatioCalculation,
      wrongPrintedLeadingRatioModel]
  · intro formula
    norm_num [realizesPrintedLeadingProbabilityRatio,
      wrongPrintedLeadingRatioModel] at formula

def realizesTimeReversalTilePair
    (model : ReducedPrintedLeadingRatioModel) : Prop :=
  0 < model.fluctuation ∧
    model.reversedFluctuation = -model.fluctuation ∧
      0 < model.positiveProbability ∧
        0 < model.negativeProbability

def realizesPrintedLeadingRatioDomain
    (model : ReducedPrintedLeadingRatioModel) : Prop :=
  2 <= model.particleCount ∧
    0 < model.intervalCount ∧
      0 < model.collisionTime ∧
        0 < model.fluctuation ∧
          model.reversedFluctuation = -model.fluctuation ∧
            0 < model.meanRate ∧
              0 < model.positiveProbability ∧
                0 < model.negativeProbability ∧
                  0 < model.lowerBound ∧
                    0 < model.upperBound ∧
                      model.lowerBound <= model.correctionFactor ∧
                        model.correctionFactor <= model.upperBound

def reversalPairWithoutPrintedRatioModel :
    ReducedPrintedLeadingRatioModel :=
  {
    particleCount := 2
    intervalCount := 1
    collisionTime := 1
    fluctuation := 1
    reversedFluctuation := -1
    meanRate := 1
    positiveProbability := 1
    negativeProbability := 1
    correctionFactor := 1
    lowerBound := 1
    upperBound := 1
  }

theorem time_reversal_pair_does_not_supply_probability_ratio :
    realizesTimeReversalTilePair reversalPairWithoutPrintedRatioModel ∧
      realizesPrintedLeadingRatioDomain reversalPairWithoutPrintedRatioModel ∧
        ¬realizesPrintedLeadingProbabilityRatio
          reversalPairWithoutPrintedRatioModel := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [realizesTimeReversalTilePair,
      reversalPairWithoutPrintedRatioModel]
  · norm_num [realizesPrintedLeadingRatioDomain,
      reversalPairWithoutPrintedRatioModel]
  · intro formula
    norm_num [realizesPrintedLeadingProbabilityRatio,
      reversalPairWithoutPrintedRatioModel] at formula
    have impossible : (2 : Real) = 0 :=
      (Real.exp_eq_one_iff 2).mp formula.symm
    norm_num at impossible

structure ReducedLeadingRatioAdmissibilityModel where
  ratio : ReducedPrintedLeadingRatioModel
  observationTime : Real
  negativeTileProduction : Real
  realizedNegativeTileWeight : Real

def realizesDynamicallyAdmissibleNegativeTile
    (model : ReducedLeadingRatioAdmissibilityModel) : Prop :=
  0 < model.observationTime ∧
    model.negativeTileProduction < 0 ∧
      0 < model.realizedNegativeTileWeight ∧
        model.realizedNegativeTileWeight =
          model.ratio.negativeProbability

noncomputable def formalLeadingRatioWithoutAdmissibleNegative :
    ReducedLeadingRatioAdmissibilityModel where
  ratio := {
    particleCount := 2
    intervalCount := 1
    collisionTime := 1
    fluctuation := 1
    reversedFluctuation := -1
    meanRate := 1
    positiveProbability := Real.exp 2
    negativeProbability := 1
    correctionFactor := 1
    lowerBound := 1
    upperBound := 1
  }
  observationTime := 1
  negativeTileProduction := -1
  realizedNegativeTileWeight := 0

theorem leading_ratio_does_not_supply_finite_negative_branch :
    realizesPrintedLeadingProbabilityRatio
        formalLeadingRatioWithoutAdmissibleNegative.ratio ∧
      0 < formalLeadingRatioWithoutAdmissibleNegative.observationTime ∧
        formalLeadingRatioWithoutAdmissibleNegative.negativeTileProduction < 0 ∧
          formalLeadingRatioWithoutAdmissibleNegative.realizedNegativeTileWeight =
              0 ∧
            ¬realizesDynamicallyAdmissibleNegativeTile
              formalLeadingRatioWithoutAdmissibleNegative := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [realizesPrintedLeadingProbabilityRatio,
      formalLeadingRatioWithoutAdmissibleNegative, Real.exp_pos]
    rfl
  · norm_num [formalLeadingRatioWithoutAdmissibleNegative]
  · norm_num [formalLeadingRatioWithoutAdmissibleNegative]
  · norm_num [formalLeadingRatioWithoutAdmissibleNegative]
  · norm_num [realizesDynamicallyAdmissibleNegativeTile,
      formalLeadingRatioWithoutAdmissibleNegative]

def realizesExactFiniteTimeRatio
    (model : ReducedPrintedLeadingRatioModel) : Prop :=
  model.positiveProbability / model.negativeProbability =
    Real.exp
      (model.fluctuation *
        ((2 : Real) * (model.particleCount : Real) - 2) *
          model.meanRate * (model.intervalCount : Real) *
            model.collisionTime)

noncomputable def boundedCorrectionLeadingRatioModel :
    ReducedPrintedLeadingRatioModel :=
  {
    particleCount := 2
    intervalCount := 1
    collisionTime := 1
    fluctuation := 1
    reversedFluctuation := -1
    meanRate := 1
    positiveProbability := 2 * Real.exp 2
    negativeProbability := 1
    correctionFactor := 2
    lowerBound := 1
    upperBound := 2
  }

theorem leading_long_time_ratio_does_not_become_exact_finite_time_identity :
    realizesPrintedLeadingProbabilityRatio
        boundedCorrectionLeadingRatioModel ∧
      boundedCorrectionLeadingRatioModel.correctionFactor ≠ 1 ∧
        ¬realizesExactFiniteTimeRatio
          boundedCorrectionLeadingRatioModel := by
  constructor
  · norm_num [realizesPrintedLeadingProbabilityRatio,
      boundedCorrectionLeadingRatioModel, Real.exp_pos]
    rfl
  · constructor
    · norm_num [boundedCorrectionLeadingRatioModel]
    · intro exactRatio
      have positive := Real.exp_pos (2 : Real)
      norm_num [realizesExactFiniteTimeRatio,
        boundedCorrectionLeadingRatioModel] at exactRatio
      have impossible : (2 : Real) = 1 :=
        mul_right_cancel₀ (ne_of_gt positive) (by
          rw [one_mul]
          exact exactRatio)
      norm_num at impossible

structure ReducedNumericalComparisonModel where
  predictedSlope : Real
  observedSlope : Real
  tolerance : Real
  comparedDynamics : ReducedDissipativeReversibleModel

def realizesNumericalSlopeAgreement
    (model : ReducedNumericalComparisonModel) : Prop :=
  0 <= model.tolerance ∧
    |model.observedSlope - model.predictedSlope| <= model.tolerance

def numericalAgreementWithUnprovedChaoticHypothesis :
    ReducedNumericalComparisonModel where
  predictedSlope := 1
  observedSlope := 1
  tolerance := 0
  comparedDynamics := dissipativeReversibleWithoutHyperbolicity

theorem numerical_agreement_does_not_prove_chaotic_hypothesis :
    realizesNumericalSlopeAgreement
        numericalAgreementWithUnprovedChaoticHypothesis ∧
      realizesDissipativeReversibleDynamics
        numericalAgreementWithUnprovedChaoticHypothesis.comparedDynamics ∧
        ¬realizesUniformHyperbolicityData
          numericalAgreementWithUnprovedChaoticHypothesis.comparedDynamics := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [realizesNumericalSlopeAgreement,
      numericalAgreementWithUnprovedChaoticHypothesis]
  · exact dissipation_and_reversal_do_not_verify_hyperbolicity.1
  · exact dissipation_and_reversal_do_not_verify_hyperbolicity.2

theorem technical_completion_does_not_supply_theory_world_grounding :
    PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.completedContext.EstablishedEntropyProductionFluctuationSymmetryAt
        PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.completedModel ∧
      ¬PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.completedContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.rejectingInterpretation
          () ()
            PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.completedModel :=
  PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.completed_technical_route_does_not_supply_grounding

theorem theory_world_grounding_does_not_reconstruct_technical_route :
    PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.groundingWithoutRouteContext.TheoryModelGroundingAt
        PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.allClaimsDeclaredTrue
          () ()
            PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.groundingWithoutRouteModel ∧
      ¬PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.groundingWithoutRouteContext.FluctuationSymmetryRouteApplicableAt
        PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.groundingWithoutRouteModel :=
  PhysicsLogic.Framework.EntropyProductionFluctuationContext.Countermodels.theory_model_grounding_does_not_supply_fluctuation_route

end Countermodels

end Framework

end PhysicsLogic.Papers.GallavottiCohen1995
