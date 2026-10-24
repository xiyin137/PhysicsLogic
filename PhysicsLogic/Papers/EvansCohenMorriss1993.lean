import PhysicsLogic.Framework.EntropyProductionFluctuationSymmetry
import PhysicsLogic.Paradigm.FluctuationsAndArrow

/-!
# Formal Logic of Evans, Cohen, and Morriss 1993

This module parses the original four-page Letter on finite-time second-law
violations in a thermostatted shearing steady state.  The proposed natural
measure, the ordinary-versus-fixed-shear combined reversal calculation, the
aggregated stress-window probability-ratio formula, the molecular-dynamics
comparison, and the long-time entropy interpretation are kept as separate
proposition-valued routes.

The paper calls the proposed many-particle measure not yet well founded and
tests the probability-ratio consequence rather than the measure directly.
Those qualifications remain explicit hypotheses and conclusions here.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EvansCohenMorriss1993

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.FluctuationsAndArrow
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uDynamics uSegment uMeasure uStabilityData uShearRate uStress
  uStressWindow uProduction uProbability uTime uSlope uSimulation

inductive Regime where
  | finiteSegment
  | longSegment
  | linearResponseLimit
deriving DecidableEq, Repr

inductive Theory where
  | thermostattedShearStatistics
deriving DecidableEq, Repr

inductive World where
  | selectedShearingFluid
deriving DecidableEq, Repr

/-- ECM's typed source for the shared leading probability-ratio inference. -/
inductive ECMLeadingProbabilityRatioDerivation where
  | finiteSegmentNaturalWeightFixedShearAggregation
deriving DecidableEq, Repr

/--
Journal p. 2401, equation (1), as a selected finite family of trajectory
segments. The finite sums and exponential stability identity are imported
mathematics; the readout keeps the printed normalized weight from collapsing
into a named measure predicate.
-/
structure FiniteSegmentMeasureFormulaReadout where
  segmentCount : Nat
  selectedSegmentIndex : Fin segmentCount
  segmentDurationValue : Real
  expandingEigenvalueProductValueAt : Fin segmentCount -> Real
  positiveLocalLyapunovSumValueAt : Fin segmentCount -> Real
  selectedSegmentWeightValue : Real

namespace FiniteSegmentMeasureFormulaReadout

/--
The source's finite-duration segment family has positive duration and
positive expanding stability products. Nonnegative positive-exponent sums
record the intended branch of the local Lyapunov spectrum.
-/
def FormulaDomainAt
    (readout : FiniteSegmentMeasureFormulaReadout) : Prop :=
  0 < readout.segmentCount /\
    0 < readout.segmentDurationValue /\
      (forall index : Fin readout.segmentCount,
        0 < readout.expandingEigenvalueProductValueAt index) /\
        forall index : Fin readout.segmentCount,
          0 <= readout.positiveLocalLyapunovSumValueAt index

/--
Journal p. 2401, equation (1), second equality: the inverse expanding
stability product is the exponential of minus the positive local Lyapunov
sum times the segment duration.
-/
def StabilityExponentialIdentityAt
    (readout : FiniteSegmentMeasureFormulaReadout) : Prop :=
  forall index : Fin readout.segmentCount,
    (readout.expandingEigenvalueProductValueAt index)⁻¹ =
      Real.exp
        (-(readout.positiveLocalLyapunovSumValueAt index *
          readout.segmentDurationValue))

/--
Journal p. 2401, equation (1):
`mu_i(tau) = Lambda_i^-1 / sum_j Lambda_j^-1
           = exp[-sum_{n|+} lambda_{i,n} tau] /
             sum_j exp[-sum_{n|+} lambda_{j,n} tau]`.
-/
def EquationOneAt
    (readout : FiniteSegmentMeasureFormulaReadout) : Prop :=
  readout.selectedSegmentWeightValue =
      (readout.expandingEigenvalueProductValueAt
          readout.selectedSegmentIndex)⁻¹ /
        (∑ index : Fin readout.segmentCount,
          (readout.expandingEigenvalueProductValueAt index)⁻¹) /\
    readout.selectedSegmentWeightValue =
      Real.exp
          (-(readout.positiveLocalLyapunovSumValueAt
              readout.selectedSegmentIndex *
            readout.segmentDurationValue)) /
        (∑ index : Fin readout.segmentCount,
          Real.exp
            (-(readout.positiveLocalLyapunovSumValueAt index *
              readout.segmentDurationValue)))

def SourceFormulaAt
    (readout : FiniteSegmentMeasureFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.StabilityExponentialIdentityAt /\
      readout.EquationOneAt

/--
The two equation-(1) normalizing denominators agree because the source keeps
the stability-product/exponential identity for every selected segment, not
only for the numerator segment.
-/
theorem equation_one_denominators_agree
    (readout : FiniteSegmentMeasureFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    (∑ index : Fin readout.segmentCount,
        (readout.expandingEigenvalueProductValueAt index)⁻¹) =
      ∑ index : Fin readout.segmentCount,
        Real.exp
          (-(readout.positiveLocalLyapunovSumValueAt index *
            readout.segmentDurationValue)) := by
  rcases formula with ⟨_domain, stabilityIdentity, _equationOne⟩
  apply Finset.sum_congr rfl
  intro index _membership
  exact stabilityIdentity index

namespace Countermodels

def NamedNaturalSegmentMeasureAt
    (readout : FiniteSegmentMeasureFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedNaturalSegmentMeasure :
    FiniteSegmentMeasureFormulaReadout where
  segmentCount := 1
  selectedSegmentIndex := ⟨0, by decide⟩
  segmentDurationValue := 1
  expandingEigenvalueProductValueAt := fun _index => 1
  positiveLocalLyapunovSumValueAt := fun _index => 0
  selectedSegmentWeightValue := 0

/--
A relation can be called a natural segment measure while assigning zero to
the sole segment; the name does not supply equation (1)'s normalized weight.
-/
theorem named_natural_segment_measure_does_not_supply_equation_one :
    NamedNaturalSegmentMeasureAt wrongNamedNaturalSegmentMeasure /\
      Not wrongNamedNaturalSegmentMeasure.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · simp [NamedNaturalSegmentMeasureAt, FormulaDomainAt,
      wrongNamedNaturalSegmentMeasure]
  intro formula
  have equationOne := formula.2.2.1
  simp [wrongNamedNaturalSegmentMeasure] at equationOne

end Countermodels

end FiniteSegmentMeasureFormulaReadout

/--
Journal p. 2402, equation (8), as the finite class of trajectory segments
selected by one segment-averaged shear-stress value. The starred finite sum
is the paper's conditional aggregation over that class; its evaluation
remains imported mathematics.
-/
structure StressWindowRatioFormulaReadout where
  selectedWindowSegmentCount : Nat
  particleCount : Nat
  spatialDimension : Nat
  segmentDurationValue : Real
  selectedStressValue : Real
  oppositeStressValue : Real
  selectedSegmentMeanThermostatMultiplierValueAt :
    Fin selectedWindowSegmentCount -> Real
  selectedStressWindowProbabilityValue : Real
  oppositeStressWindowProbabilityValue : Real

namespace StressWindowRatioFormulaReadout

/--
The selected starred class is nonempty, `N`, `d`, and `tau` are positive,
the denominator probability is nonzero, and the two stress values are the
opposite pair used by equation (8). The equation itself does not require a
sign choice; the paper specializes to positive stress only when discussing
the negative-production tail.
-/
def FormulaDomainAt
    (readout : StressWindowRatioFormulaReadout) : Prop :=
  0 < readout.selectedWindowSegmentCount /\
    0 < readout.particleCount /\
      0 < readout.spatialDimension /\
        0 < readout.segmentDurationValue /\
          readout.oppositeStressValue = -readout.selectedStressValue /\
            0 < readout.selectedStressWindowProbabilityValue /\
              0 < readout.oppositeStressWindowProbabilityValue

/--
Journal p. 2402, equation (8):
`p(P_xy tau) / p(-P_xy tau) =
 exp { [sum_i* (N d <alpha_i>_tau tau)] / [sum_i* 1] }`.
The finite index type is exactly the source's starred stress-selected class.
-/
def EquationEightAt
    (readout : StressWindowRatioFormulaReadout) : Prop :=
  readout.selectedStressWindowProbabilityValue /
      readout.oppositeStressWindowProbabilityValue =
    Real.exp
      ((∑ index : Fin readout.selectedWindowSegmentCount,
          (readout.particleCount : Real) *
            (readout.spatialDimension : Real) *
              readout.selectedSegmentMeanThermostatMultiplierValueAt index *
                readout.segmentDurationValue) /
        (∑ _index : Fin readout.selectedWindowSegmentCount, (1 : Real)))

def SourceFormulaAt
    (readout : StressWindowRatioFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\ readout.EquationEightAt

/--
Equation (8) retains the starred conditional average itself, rather than an
untyped statement that the ratio is merely exponential in production.
-/
theorem equation_eight_retains_starred_conditional_average
    (readout : StressWindowRatioFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.selectedStressWindowProbabilityValue /
        readout.oppositeStressWindowProbabilityValue =
      Real.exp
        ((∑ index : Fin readout.selectedWindowSegmentCount,
            (readout.particleCount : Real) *
              (readout.spatialDimension : Real) *
                readout.selectedSegmentMeanThermostatMultiplierValueAt
                    index *
                  readout.segmentDurationValue) /
          (∑ _index : Fin readout.selectedWindowSegmentCount,
            (1 : Real))) :=
  formula.2

namespace Countermodels

def NamedFiniteTimeProbabilityRatioAt
    (readout : StressWindowRatioFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedFiniteTimeProbabilityRatio :
    StressWindowRatioFormulaReadout where
  selectedWindowSegmentCount := 1
  particleCount := 1
  spatialDimension := 1
  segmentDurationValue := 1
  selectedStressValue := 1
  oppositeStressValue := -1
  selectedSegmentMeanThermostatMultiplierValueAt := fun _index => 0
  selectedStressWindowProbabilityValue := 1
  oppositeStressWindowProbabilityValue := 2

/--
A named finite-time ratio can satisfy the physical domain while failing the
printed starred-average exponential relation.
-/
theorem named_probability_ratio_does_not_supply_equation_eight :
    NamedFiniteTimeProbabilityRatioAt wrongNamedFiniteTimeProbabilityRatio /\
      wrongNamedFiniteTimeProbabilityRatio.FormulaDomainAt /\
        Not wrongNamedFiniteTimeProbabilityRatio.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedFiniteTimeProbabilityRatioAt, FormulaDomainAt,
      wrongNamedFiniteTimeProbabilityRatio]
  · norm_num [FormulaDomainAt, wrongNamedFiniteTimeProbabilityRatio]
  · intro formula
    have equationEight := formula.2
    simp [EquationEightAt, wrongNamedFiniteTimeProbabilityRatio]
      at equationEight

end Countermodels

end StressWindowRatioFormulaReadout

/--
The finite segment family of equation (1) and the starred class of equation
(8) share actual indices. The reversal here is the fixed-shear combined
operation, not ordinary time reversal. This record contains data only.
-/
structure StressWindowWeights (measure : FiniteSegmentMeasureFormulaReadout)
    (window : StressWindowRatioFormulaReadout) where
  reverseIndex : Fin measure.segmentCount -> Fin measure.segmentCount
  starredIndex : Fin window.selectedWindowSegmentCount -> Fin measure.segmentCount
  meanStressValueAt : Fin measure.segmentCount -> Real

namespace StressWindowWeights

noncomputable section

variable {measure : FiniteSegmentMeasureFormulaReadout}
  {window : StressWindowRatioFormulaReadout}

def model (data : StressWindowWeights measure window) :
    WeightedReversalEvents.Model (Fin measure.segmentCount) where
  weight := fun index => (measure.expandingEigenvalueProductValueAt index)⁻¹
  reverse := data.reverseIndex

def selectedEvent (data : StressWindowWeights measure window) :
    Finset (Fin measure.segmentCount) := Finset.univ.image data.starredIndex

def pairExponent (data : StressWindowWeights measure window)
    (index : Fin measure.segmentCount) : Real :=
  (measure.positiveLocalLyapunovSumValueAt (data.reverseIndex index) -
    measure.positiveLocalLyapunovSumValueAt index) * measure.segmentDurationValue

def starredExponent (_data : StressWindowWeights measure window)
    (index : Fin window.selectedWindowSegmentCount) : Real :=
  (window.particleCount : Real) * (window.spatialDimension : Real) *
    window.selectedSegmentMeanThermostatMultiplierValueAt index * window.segmentDurationValue

def printedMeanExponent (data : StressWindowWeights measure window) : Real :=
  (∑ index, data.starredExponent index) /
    (∑ _index : Fin window.selectedWindowSegmentCount, (1 : Real))

def contractionExponentSpread (data : StressWindowWeights measure window) : Real :=
  WeightedReversalEvents.exponentSpread data.selectedEvent data.pairExponent data.printedMeanExponent

def PairingAndSelectionAt (data : StressWindowWeights measure window) : Prop :=
  Function.Involutive data.reverseIndex ∧
    Function.Injective data.starredIndex ∧
      0 < window.selectedWindowSegmentCount ∧
        window.segmentDurationValue = measure.segmentDurationValue ∧
          0 < window.particleCount ∧ 0 < window.spatialDimension ∧
            window.oppositeStressValue = -window.selectedStressValue ∧
              (∀ index, data.meanStressValueAt (data.reverseIndex index) = -data.meanStressValueAt index) ∧
                ∀ index, index ∈ data.selectedEvent ↔ data.meanStressValueAt index = window.selectedStressValue

/-- Equations (4)-(5): reversal of the local spectrum relates its positive
parts to the full contraction. This is a physical calculation input, not a
consequence of positive segment weights or fixed mean stress alone. -/
def LyapunovContractionAt (data : StressWindowWeights measure window) : Prop :=
  ∀ index,
    measure.positiveLocalLyapunovSumValueAt (data.reverseIndex (data.starredIndex index)) -
        measure.positiveLocalLyapunovSumValueAt (data.starredIndex index) =
      (window.particleCount : Real) * (window.spatialDimension : Real) *
        window.selectedSegmentMeanThermostatMultiplierValueAt index

def ProbabilityReadoutsAt (data : StressWindowWeights measure window) : Prop :=
  window.selectedStressWindowProbabilityValue = data.model.probability data.selectedEvent ∧
    window.oppositeStressWindowProbabilityValue =
      data.model.probability (data.model.reverseEvent data.selectedEvent)

def PhysicalInputsAt (data : StressWindowWeights measure window) : Prop :=
  measure.FormulaDomainAt ∧ measure.StabilityExponentialIdentityAt ∧
    data.PairingAndSelectionAt ∧ data.LyapunovContractionAt ∧ data.ProbabilityReadoutsAt

/-- The printed equation-(8) aggregation step is retained as an additional
claim. In general a reverse-weighted average of exponentials is not the
exponential of the unweighted starred mean. The isoenergetic constraint
does not by itself make the kinetic denominator in equation (7) constant. -/
def PrintedStarredAggregationClaimAt (data : StressWindowWeights measure window) : Prop :=
  data.model.reverseWeightedAverage data.selectedEvent (fun index => Real.exp (data.pairExponent index)) =
    Real.exp data.printedMeanExponent

def NonvacuousStressWindowAggregationAt (data : StressWindowWeights measure window) : Prop :=
  data.model.NonvacuousWeightedAggregationAt data.selectedEvent ∧
    (∀ index, data.model.weight (data.starredIndex index) /
        data.model.weight (data.reverseIndex (data.starredIndex index)) = Real.exp (data.starredExponent index)) ∧
      window.selectedStressWindowProbabilityValue / window.oppositeStressWindowProbabilityValue =
        data.model.reverseWeightedAverage data.selectedEvent (fun index => Real.exp (data.pairExponent index)) ∧
          data.model.NonvacuousLogarithmicEstimateAt data.selectedEvent data.printedMeanExponent
            data.contractionExponentSpread

theorem positive_stability_products_give_positive_segment_weights
    (data : StressWindowWeights measure window) (domain : measure.FormulaDomainAt) :
    data.model.PositiveWeights := fun index => inv_pos.mpr (domain.2.2.1 index)

theorem the_starred_class_is_an_inhabited_event
    (data : StressWindowWeights measure window) (selection : data.PairingAndSelectionAt) :
    data.selectedEvent.Nonempty := by
  exact ⟨data.starredIndex ⟨0, selection.2.2.1⟩,
    Finset.mem_image.mpr ⟨⟨0, selection.2.2.1⟩, Finset.mem_univ _, rfl⟩⟩

theorem combined_reversal_selects_the_opposite_stress_class
    (data : StressWindowWeights measure window) (selection : data.PairingAndSelectionAt)
    (index : Fin measure.segmentCount) :
    index ∈ data.model.reverseEvent data.selectedEvent ↔
      data.meanStressValueAt index = window.oppositeStressValue := by
  rcases selection with ⟨involution, _injective, _inhabited, _duration, _particles,
    _dimension, opposite, odd, selected⟩
  change index ∈ data.selectedEvent.image data.reverseIndex ↔ _
  constructor
  · intro member
    rcases Finset.mem_image.mp member with ⟨original, inside, reversed⟩
    rw [← reversed, odd, (selected original).mp inside, opposite]
  · intro oppositeMember
    apply Finset.mem_image.mpr
    refine ⟨data.reverseIndex index, (selected _).mpr ?_, involution index⟩
    rw [odd, oppositeMember, opposite, neg_neg]

theorem stability_exponentials_derive_each_pair_ratio
    (data : StressWindowWeights measure window) (stability : measure.StabilityExponentialIdentityAt)
    (index : Fin measure.segmentCount) :
    data.model.weight index / data.model.weight (data.reverseIndex index) =
      Real.exp (data.pairExponent index) := by
  change (measure.expandingEigenvalueProductValueAt index)⁻¹ /
    (measure.expandingEigenvalueProductValueAt (data.reverseIndex index))⁻¹ = _
  rw [stability index, stability (data.reverseIndex index), ← Real.exp_sub]
  congr 1
  unfold pairExponent
  ring

theorem the_same_duration_attaches_contraction_to_each_starred_pair
    (data : StressWindowWeights measure window) (selection : data.PairingAndSelectionAt)
    (contraction : data.LyapunovContractionAt) (index : Fin window.selectedWindowSegmentCount) :
    data.pairExponent (data.starredIndex index) = data.starredExponent index := by
  unfold pairExponent starredExponent
  rw [contraction index, selection.2.2.2.1]

theorem segment_weights_derive_the_reverse_weighted_exponential_average
    (data : StressWindowWeights measure window) (inputs : data.PhysicalInputsAt) :
    data.model.ratio data.selectedEvent =
      data.model.reverseWeightedAverage data.selectedEvent (fun index => Real.exp (data.pairExponent index)) := by
  have positive := data.positive_stability_products_give_positive_segment_weights inputs.1
  have inhabited := data.the_starred_class_is_an_inhabited_event inputs.2.2.1
  rw [data.model.event_ratio_is_a_reverse_weighted_average_of_pair_ratios positive data.selectedEvent inhabited]
  congr 1
  funext index
  exact data.stability_exponentials_derive_each_pair_ratio inputs.2.1 index

theorem physical_inputs_derive_the_actual_contraction_spread_estimate
    (data : StressWindowWeights measure window) (inputs : data.PhysicalInputsAt) :
    data.model.NonvacuousLogarithmicEstimateAt data.selectedEvent data.printedMeanExponent
      data.contractionExponentSpread := by
  have positive := data.positive_stability_products_give_positive_segment_weights inputs.1
  have inhabited := data.the_starred_class_is_an_inhabited_event inputs.2.2.1
  have estimate := data.model.finite_resolution_inputs_derive_nonvacuous_logarithmic_estimate
    positive inputs.2.2.1.1 data.selectedEvent inhabited data.pairExponent data.printedMeanExponent
    data.contractionExponentSpread 1 1
    (WeightedReversalEvents.actual_exponent_spread_is_nonnegative _ _ _) (by norm_num) (by norm_num)
    (fun sample inside => WeightedReversalEvents.every_selected_deviation_is_bounded_by_the_actual_spread
      _ _ _ sample inside) (fun sample _ => by
        have pair := data.stability_exponentials_derive_each_pair_ratio inputs.2.1 sample
        exact ⟨by simpa using pair.ge, by simpa using pair.le⟩)
  simpa [WeightedReversalEvents.correctionLogRadius] using estimate

theorem physical_inputs_realize_a_controlled_log_ratio_approximation
    (data : StressWindowWeights measure window) (inputs : data.PhysicalInputsAt) :
    (data.model.logRatioApproximationContext data.printedMeanExponent).ControlledApproximation
      false true () (fun event => event = data.selectedEvent) data.contractionExponentSpread :=
  data.model.logarithmic_estimate_realizes_controlled_approximation
    (data.positive_stability_products_give_positive_segment_weights inputs.1) inputs.2.2.1.1
    data.selectedEvent data.printedMeanExponent data.contractionExponentSpread
    (data.physical_inputs_derive_the_actual_contraction_spread_estimate inputs)

theorem physical_inputs_derive_actual_stress_window_aggregation
    (data : StressWindowWeights measure window) (inputs : data.PhysicalInputsAt) :
    data.NonvacuousStressWindowAggregationAt := by
  have positive := data.positive_stability_products_give_positive_segment_weights inputs.1
  have inhabited := data.the_starred_class_is_an_inhabited_event inputs.2.2.1
  refine ⟨data.model.physical_weight_inputs_derive_nonvacuous_aggregation positive
    inputs.2.2.1.1 data.selectedEvent inhabited, ?_, ?_,
      data.physical_inputs_derive_the_actual_contraction_spread_estimate inputs⟩
  · intro index
    rw [data.stability_exponentials_derive_each_pair_ratio inputs.2.1,
      data.the_same_duration_attaches_contraction_to_each_starred_pair inputs.2.2.1 inputs.2.2.2.1]
  · rw [inputs.2.2.2.2.1, inputs.2.2.2.2.2]
    exact data.segment_weights_derive_the_reverse_weighted_exponential_average inputs

theorem the_additional_printed_aggregation_claim_gives_equation_eight
    (data : StressWindowWeights measure window) (inputs : data.PhysicalInputsAt)
    (printedClaim : data.PrintedStarredAggregationClaimAt) : window.SourceFormulaAt := by
  have actual := data.physical_inputs_derive_actual_stress_window_aggregation inputs
  rcases inputs.2.2.1 with ⟨_involution, _injective, inhabited, duration, particles,
    dimension, opposite, _odd, _selected⟩
  refine ⟨⟨inhabited, particles, dimension, ?_, opposite, ?_, ?_⟩, ?_⟩
  · rw [duration]
    exact inputs.1.2.1
  · rw [inputs.2.2.2.2.1]
    exact actual.1.2.2.1
  · rw [inputs.2.2.2.2.2]
    exact actual.1.2.2.2.2.1
  · exact actual.2.2.1.trans printedClaim

theorem zero_contraction_spread_supplies_the_printed_aggregation_claim
    (data : StressWindowWeights measure window) (inputs : data.PhysicalInputsAt)
    (zeroSpread : data.contractionExponentSpread = 0) : data.PrintedStarredAggregationClaimAt := by
  have estimate := data.physical_inputs_derive_the_actual_contraction_spread_estimate inputs
  rw [zeroSpread] at estimate
  have exactRatio := data.model.zero_logarithmic_error_recovers_the_exact_exponential
    data.selectedEvent data.printedMeanExponent estimate
  exact (data.segment_weights_derive_the_reverse_weighted_exponential_average inputs).symm.trans exactRatio

theorem a_family_with_the_printed_claim_has_unit_aggregate_correction
    (measureAt : Nat -> FiniteSegmentMeasureFormulaReadout)
    (windowAt : Nat -> StressWindowRatioFormulaReadout)
    (dataAt : ∀ time, StressWindowWeights (measureAt time) (windowAt time))
    (inputs : ∀ time, 0 < time -> (dataAt time).PhysicalInputsAt)
    (printed : ∀ time, 0 < time -> (dataAt time).PrintedStarredAggregationClaimAt) :
    WeightedReversalEvents.UniformCorrectionBoundsAt
      (fun time => (dataAt time).model.ratio (dataAt time).selectedEvent)
      (fun time => (dataAt time).printedMeanExponent) 1 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro time positiveTime
  dsimp only
  have exactRatio := ((dataAt time).segment_weights_derive_the_reverse_weighted_exponential_average
    (inputs time positiveTime)).trans (printed time positiveTime)
  rw [exactRatio, div_self (ne_of_gt (Real.exp_pos _))]
  exact ⟨le_rfl, le_rfl⟩

/-- A conditional family consequence: neither a selected finite equation
nor the conjectural measure's name supplies the hypotheses for all times. -/
theorem the_printed_family_has_zero_duration_normalized_log_remainder
    (measureAt : Nat -> FiniteSegmentMeasureFormulaReadout)
    (windowAt : Nat -> StressWindowRatioFormulaReadout)
    (dataAt : ∀ time, StressWindowWeights (measureAt time) (windowAt time))
    (inputs : ∀ time, 0 < time -> (dataAt time).PhysicalInputsAt)
    (printed : ∀ time, 0 < time -> (dataAt time).PrintedStarredAggregationClaimAt)
    (duration : ∀ time, 0 < time -> (measureAt time).segmentDurationValue = (time : Real)) :
    Filter.Tendsto (fun time =>
      (Real.log ((dataAt time).model.ratio (dataAt time).selectedEvent) - (dataAt time).printedMeanExponent) /
        (measureAt time).segmentDurationValue) Filter.atTop (nhds 0) := by
  have uniform := a_family_with_the_printed_claim_has_unit_aggregate_correction measureAt windowAt dataAt inputs printed
  apply (WeightedReversalEvents.uniform_corrections_vanish_in_the_time_normalized_log_ratio _ _ 1 1 uniform).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : Nat)] with time positiveTime
  rw [duration time positiveTime]

theorem a_positive_printed_exponent_gives_actual_statistical_preference
    (data : StressWindowWeights measure window) (inputs : data.PhysicalInputsAt)
    (printed : data.PrintedStarredAggregationClaimAt) (positive : 0 < data.printedMeanExponent) :
    data.model.probability (data.model.reverseEvent data.selectedEvent) < data.model.probability data.selectedEvent ∧
      data.model.toWeightedReversalContext.StatisticalAsymmetryAt data.selectedEvent := by
  have actual := data.physical_inputs_derive_actual_stress_window_aggregation inputs
  have exactRatio := (data.segment_weights_derive_the_reverse_weighted_exponential_average inputs).trans printed
  exact data.model.a_ratio_bound_above_one_gives_statistical_asymmetry data.selectedEvent _ _
    ⟨actual.1, exactRatio.ge, exactRatio.le⟩ (Real.one_lt_exp_iff.mpr positive)

/-- The actual spread, rather than the printed aggregation claim, controls
this approximate family. Sublinearity is not inferred from one window. -/
theorem sublinear_contraction_spread_preserves_the_mean_exponent_rate
    (measureAt : Nat -> FiniteSegmentMeasureFormulaReadout)
    (windowAt : Nat -> StressWindowRatioFormulaReadout)
    (dataAt : ∀ time, StressWindowWeights (measureAt time) (windowAt time))
    (inputs : ∀ time, 0 < time -> (dataAt time).PhysicalInputsAt)
    (growingDuration : Filter.Tendsto (fun time => (measureAt time).segmentDurationValue)
      Filter.atTop Filter.atTop)
    (rate : Real)
    (spreadLimit : Filter.Tendsto
      (fun time => (dataAt time).contractionExponentSpread / (measureAt time).segmentDurationValue)
      Filter.atTop (nhds 0))
    (meanLimit : Filter.Tendsto
      (fun time => (dataAt time).printedMeanExponent / (measureAt time).segmentDurationValue)
      Filter.atTop (nhds rate)) :
    Filter.Tendsto (fun time => (measureAt time).segmentDurationValue) Filter.atTop Filter.atTop ∧
    Filter.Tendsto
      (fun time => Real.log ((dataAt time).model.ratio (dataAt time).selectedEvent) /
        (measureAt time).segmentDurationValue) Filter.atTop (nhds rate) :=
  ⟨growingDuration, WeightedReversalEvents.sublinear_logarithmic_error_preserves_the_leading_rate _ _ _ _ rate
    (fun time positiveTime => (inputs time positiveTime).1.2.1)
    (fun time positiveTime =>
      ((dataAt time).physical_inputs_derive_the_actual_contraction_spread_estimate
        (inputs time positiveTime)).2.2) spreadLimit meanLimit⟩

namespace Countermodels

/-- A finite-weight diagnostic for the aggregation step, not a realized
SLLOD fluid or a counterexample to its microscopic dynamical assumptions. -/
abbrev unequalContractionMeasure : FiniteSegmentMeasureFormulaReadout where
  segmentCount := 4
  selectedSegmentIndex := 0
  segmentDurationValue := 1
  expandingEigenvalueProductValueAt := ![4, 1, 8, 8]
  positiveLocalLyapunovSumValueAt := ![Real.log 4, 0, Real.log 8, Real.log 8]
  selectedSegmentWeightValue := 1 / 6

abbrev unequalContractionWindow : StressWindowRatioFormulaReadout where
  selectedWindowSegmentCount := 2
  particleCount := 1
  spatialDimension := 1
  segmentDurationValue := 1
  selectedStressValue := -1
  oppositeStressValue := 1
  selectedSegmentMeanThermostatMultiplierValueAt := ![Real.log 2, Real.log 8]
  selectedStressWindowProbabilityValue := 5 / 6
  oppositeStressWindowProbabilityValue := 1 / 6

def unequalContractionWeights : StressWindowWeights unequalContractionMeasure unequalContractionWindow where
  reverseIndex := fun index : Fin 4 => (index + (2 : Fin 4) : Fin 4)
  starredIndex := fun index : Fin 2 => (⟨index.val, lt_trans index.isLt (by decide)⟩ : Fin 4)
  meanStressValueAt := ![-1, -1, 1, 1]

theorem unequal_contraction_measure_retains_equation_one : unequalContractionMeasure.SourceFormulaAt := by
  refine ⟨⟨by decide, by norm_num [unequalContractionMeasure], ?_, ?_⟩, ?_, ?_⟩
  · intro index
    fin_cases index <;> norm_num [unequalContractionMeasure]
  · intro index
    fin_cases index
    · exact Real.log_nonneg (by norm_num)
    · exact le_rfl
    · exact Real.log_nonneg (by norm_num)
    · exact Real.log_nonneg (by norm_num)
  · intro index
    fin_cases index <;> norm_num [unequalContractionMeasure, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : Real) < 4), Real.exp_log (by norm_num : (0 : Real) < 8)]
  · norm_num [FiniteSegmentMeasureFormulaReadout.EquationOneAt, unequalContractionMeasure,
      Fin.sum_univ_succ, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 4),
      Real.exp_log (by norm_num : (0 : Real) < 8)]

theorem unequal_contraction_weights_have_actual_physical_inputs : unequalContractionWeights.PhysicalInputsAt := by
  have firstEvent : unequalContractionWeights.selectedEvent = ({0, 1} : Finset (Fin 4)) := by decide
  have reverseEvent : unequalContractionWeights.model.reverseEvent unequalContractionWeights.selectedEvent = ({2, 3} : Finset (Fin 4)) := by decide
  have logRatio : Real.log 8 - Real.log 4 = Real.log 2 := by
    have ratio := Real.log_div (by norm_num : (8 : Real) ≠ 0) (by norm_num : (4 : Real) ≠ 0)
    norm_num at ratio
    exact ratio.symm
  refine ⟨unequal_contraction_measure_retains_equation_one.1,
    unequal_contraction_measure_retains_equation_one.2.1, ?_, ?_, ?_⟩
  · refine ⟨(by intro index; fin_cases index <;> rfl), by decide, by decide, rfl,
      by decide, by decide, by norm_num [unequalContractionWindow], ?_, ?_⟩
    · intro index
      fin_cases index <;> norm_num [unequalContractionWeights] <;> rfl
    · intro index
      rw [firstEvent]
      fin_cases index <;> norm_num [unequalContractionWeights, unequalContractionWindow]
  · intro index
    fin_cases index
    · norm_num [unequalContractionWeights, unequalContractionMeasure, unequalContractionWindow]
      change Real.log 8 - Real.log 4 = Real.log 2
      exact logRatio
    · norm_num [unequalContractionWeights, unequalContractionMeasure, unequalContractionWindow]
      rfl
  · unfold ProbabilityReadoutsAt
    rw [reverseEvent, firstEvent]
    norm_num [WeightedReversalEvents.Model.probability,
      WeightedReversalEvents.Model.eventWeight, WeightedReversalEvents.Model.totalWeight,
      model, unequalContractionMeasure, unequalContractionWindow, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.cons_val_three]
    rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    change (1 : Real) / 6 = (8⁻¹ + 8⁻¹) / (3 / 2)
    norm_num

theorem unequal_contraction_event_ratio_is_five : unequalContractionWeights.model.ratio unequalContractionWeights.selectedEvent = 5 := by
  rw [WeightedReversalEvents.Model.ratio,
    ← unequal_contraction_weights_have_actual_physical_inputs.2.2.2.2.1,
    ← unequal_contraction_weights_have_actual_physical_inputs.2.2.2.2.2]
  norm_num [unequalContractionWindow]

theorem the_printed_unweighted_mean_exponentiates_to_four : Real.exp unequalContractionWeights.printedMeanExponent = 4 := by
  have productLog := Real.log_mul (by norm_num : (2 : Real) ≠ 0) (by norm_num : (8 : Real) ≠ 0)
  have squareLog := Real.log_pow (4 : Real) 2
  norm_num at productLog squareLog
  have meanIdentity : unequalContractionWeights.printedMeanExponent = Real.log 4 := by
    norm_num [printedMeanExponent, starredExponent, Fin.sum_univ_succ]
    linarith
  rw [meanIdentity, Real.exp_log (by norm_num : (0 : Real) < 4)]

theorem paired_segment_weights_do_not_supply_the_printed_starred_average :
    unequalContractionWeights.NonvacuousStressWindowAggregationAt ∧
      ¬unequalContractionWeights.PrintedStarredAggregationClaimAt := by
  have inputs := unequal_contraction_weights_have_actual_physical_inputs
  refine ⟨unequalContractionWeights.physical_inputs_derive_actual_stress_window_aggregation inputs, ?_⟩
  intro printedClaim
  have actual := unequalContractionWeights.segment_weights_derive_the_reverse_weighted_exponential_average inputs
  have mismatch := actual.trans printedClaim
  rw [unequal_contraction_event_ratio_is_five, the_printed_unweighted_mean_exponentiates_to_four] at mismatch
  norm_num at mismatch

theorem the_actual_diagnostic_retains_positive_contraction_on_both_starred_segments :
    ∀ index, 0 < unequalContractionWindow.selectedSegmentMeanThermostatMultiplierValueAt index := by
  intro index
  fin_cases index
  · exact Real.log_pos (by norm_num)
  · exact Real.log_pos (by norm_num)

theorem the_diagnostic_mean_exponent_is_log_four :
    unequalContractionWeights.printedMeanExponent = Real.log 4 := by
  simpa using congrArg Real.log the_printed_unweighted_mean_exponentiates_to_four

theorem the_diagnostic_actual_contraction_spread_is_log_two :
    unequalContractionWeights.contractionExponentSpread = Real.log 2 := by
  have inputs := unequal_contraction_weights_have_actual_physical_inputs
  have mean := the_diagnostic_mean_exponent_is_log_four
  have firstEvent : unequalContractionWeights.selectedEvent = ({0, 1} : Finset (Fin 4)) := by decide
  have logFour := Real.log_pow (2 : Real) 2
  have logEight := Real.log_pow (2 : Real) 3
  norm_num at logFour logEight
  have logPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have zeroExponent : unequalContractionWeights.pairExponent 0 = Real.log 2 := by
    have relation := unequalContractionWeights.the_same_duration_attaches_contraction_to_each_starred_pair
      inputs.2.2.1 inputs.2.2.2.1 (0 : Fin 2)
    simpa [starredExponent, unequalContractionWeights, unequalContractionWindow] using relation
  have oneExponent : unequalContractionWeights.pairExponent 1 = Real.log 8 := by
    have relation := unequalContractionWeights.the_same_duration_attaches_contraction_to_each_starred_pair
      inputs.2.2.1 inputs.2.2.2.1 (1 : Fin 2)
    simpa [starredExponent, unequalContractionWeights, unequalContractionWindow] using relation
  apply le_antisymm
  · apply WeightedReversalEvents.a_pointwise_error_bound_controls_the_actual_spread
      unequalContractionWeights.selectedEvent unequalContractionWeights.pairExponent
      unequalContractionWeights.printedMeanExponent (Real.log 2) logPositive.le
    intro index inside
    rw [firstEvent] at inside
    simp only [Finset.mem_insert, Finset.mem_singleton] at inside
    rcases inside with rfl | rfl
    · rw [zeroExponent, mean, logFour]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [oneExponent, mean, logEight, logFour]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have lower := WeightedReversalEvents.every_selected_deviation_is_bounded_by_the_actual_spread
      unequalContractionWeights.selectedEvent unequalContractionWeights.pairExponent
      unequalContractionWeights.printedMeanExponent (0 : Fin 4) (by decide)
    rw [zeroExponent, mean, logFour, abs_of_nonpos (by linarith : Real.log 2 - 2 * Real.log 2 ≤ 0)] at lower
    change Real.log 2 ≤ WeightedReversalEvents.exponentSpread _ _ _
    rw [mean, logFour]
    linarith

theorem actual_spread_gives_controlled_approximation_without_exact_aggregation :
    (unequalContractionWeights.model.NonvacuousLogarithmicEstimateAt
      unequalContractionWeights.selectedEvent (Real.log 4) (Real.log 2) ∧
      (unequalContractionWeights.model.logRatioApproximationContext (Real.log 4)).ControlledApproximation
        false true () (fun event => event = unequalContractionWeights.selectedEvent) (Real.log 2)) ∧
    ¬(unequalContractionWeights.model.ratio unequalContractionWeights.selectedEvent = Real.exp (Real.log 4)) := by
  have inputs := unequal_contraction_weights_have_actual_physical_inputs
  have estimate := unequalContractionWeights.physical_inputs_derive_the_actual_contraction_spread_estimate inputs
  have controlled := unequalContractionWeights.physical_inputs_realize_a_controlled_log_ratio_approximation inputs
  rw [the_diagnostic_mean_exponent_is_log_four, the_diagnostic_actual_contraction_spread_is_log_two] at estimate controlled
  refine ⟨⟨estimate, controlled⟩, ?_⟩
  rw [unequal_contraction_event_ratio_is_five, Real.exp_log (by norm_num : (0 : Real) < 4)]
  norm_num

theorem the_actual_spread_resolves_statistical_preference_without_the_printed_claim :
    unequalContractionWeights.model.probability
        (unequalContractionWeights.model.reverseEvent unequalContractionWeights.selectedEvent) <
      unequalContractionWeights.model.probability unequalContractionWeights.selectedEvent := by
  exact (unequalContractionWeights.model.a_positive_lower_logarithmic_estimate_gives_statistical_preference
    unequalContractionWeights.selectedEvent (Real.log 4) (Real.log 2)
    actual_spread_gives_controlled_approximation_without_exact_aggregation.1.1
    ((Real.log_lt_log_iff (by norm_num) (by norm_num)).2 (by norm_num))).1

abbrev constantContractionMeasure : FiniteSegmentMeasureFormulaReadout :=
  { unequalContractionMeasure with
    expandingEigenvalueProductValueAt := ![4, 4, 8, 8]
    positiveLocalLyapunovSumValueAt := ![Real.log 4, Real.log 4, Real.log 8, Real.log 8]
    selectedSegmentWeightValue := 1 / 3 }

abbrev constantContractionWindow : StressWindowRatioFormulaReadout :=
  { unequalContractionWindow with
    selectedSegmentMeanThermostatMultiplierValueAt := fun _ => Real.log 2
    selectedStressWindowProbabilityValue := 2 / 3
    oppositeStressWindowProbabilityValue := 1 / 3 }

def constantContractionWeights : StressWindowWeights constantContractionMeasure constantContractionWindow where
  reverseIndex := unequalContractionWeights.reverseIndex
  starredIndex := unequalContractionWeights.starredIndex
  meanStressValueAt := unequalContractionWeights.meanStressValueAt

theorem constant_contraction_measure_retains_equation_one : constantContractionMeasure.SourceFormulaAt := by
  refine ⟨⟨by decide, by norm_num, ?_, ?_⟩, ?_, ?_⟩
  · intro index
    fin_cases index <;> norm_num [constantContractionMeasure]
  · intro index
    fin_cases index <;> exact Real.log_nonneg (by norm_num)
  · intro index
    fin_cases index <;> norm_num [constantContractionMeasure, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : Real) < 4), Real.exp_log (by norm_num : (0 : Real) < 8)]
  · norm_num [FiniteSegmentMeasureFormulaReadout.EquationOneAt, constantContractionMeasure,
      Fin.sum_univ_succ, Real.exp_neg, Real.exp_log (by norm_num : (0 : Real) < 4),
      Real.exp_log (by norm_num : (0 : Real) < 8)]

theorem constant_contraction_weights_have_actual_physical_inputs : constantContractionWeights.PhysicalInputsAt := by
  have firstEvent : constantContractionWeights.selectedEvent = ({0, 1} : Finset (Fin 4)) := by decide
  have reverseEvent : constantContractionWeights.model.reverseEvent constantContractionWeights.selectedEvent =
      ({2, 3} : Finset (Fin 4)) := by decide
  have logRatio : Real.log 8 - Real.log 4 = Real.log 2 := by
    have ratio := Real.log_div (by norm_num : (8 : Real) ≠ 0) (by norm_num : (4 : Real) ≠ 0)
    norm_num at ratio
    exact ratio.symm
  refine ⟨constant_contraction_measure_retains_equation_one.1,
    constant_contraction_measure_retains_equation_one.2.1,
    unequal_contraction_weights_have_actual_physical_inputs.2.2.1, ?_, ?_⟩
  · intro index
    fin_cases index <;> norm_num [constantContractionWeights, constantContractionMeasure,
      constantContractionWindow, unequalContractionWeights]
    all_goals
      change Real.log 8 - Real.log 4 = Real.log 2
      exact logRatio
  · unfold ProbabilityReadoutsAt
    rw [reverseEvent, firstEvent]
    norm_num [WeightedReversalEvents.Model.probability, WeightedReversalEvents.Model.eventWeight,
      WeightedReversalEvents.Model.totalWeight, model, constantContractionMeasure,
      constantContractionWindow, Fin.sum_univ_succ]
    rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    change (1 : Real) / 3 = (8⁻¹ + 8⁻¹) / (3 / 4)
    norm_num

theorem constant_contraction_supports_the_printed_starred_average :
    constantContractionWeights.NonvacuousStressWindowAggregationAt ∧
      constantContractionWeights.PrintedStarredAggregationClaimAt ∧ constantContractionWindow.SourceFormulaAt := by
  have inputs := constant_contraction_weights_have_actual_physical_inputs
  have ratio : constantContractionWeights.model.ratio constantContractionWeights.selectedEvent = 2 := by
    rw [WeightedReversalEvents.Model.ratio, ← inputs.2.2.2.2.1, ← inputs.2.2.2.2.2]
    norm_num
  have exponent : constantContractionWeights.printedMeanExponent = Real.log 2 := by
    norm_num [printedMeanExponent, starredExponent, Fin.sum_univ_succ]
  have printed : constantContractionWeights.PrintedStarredAggregationClaimAt := by
    unfold PrintedStarredAggregationClaimAt
    rw [← constantContractionWeights.segment_weights_derive_the_reverse_weighted_exponential_average inputs,
      ratio, exponent, Real.exp_log (by norm_num : (0 : Real) < 2)]
  exact ⟨constantContractionWeights.physical_inputs_derive_actual_stress_window_aggregation inputs,
    printed, constantContractionWeights.the_additional_printed_aggregation_claim_gives_equation_eight inputs printed⟩

theorem constant_contraction_has_zero_computed_spread :
    constantContractionWeights.contractionExponentSpread = 0 := by
  have inputs := constant_contraction_weights_have_actual_physical_inputs
  have mean : constantContractionWeights.printedMeanExponent = Real.log 2 := by
    norm_num [printedMeanExponent, starredExponent, Fin.sum_univ_succ]
  apply le_antisymm
  · apply WeightedReversalEvents.a_pointwise_error_bound_controls_the_actual_spread
      constantContractionWeights.selectedEvent constantContractionWeights.pairExponent
      constantContractionWeights.printedMeanExponent 0 le_rfl
    intro index inside
    obtain ⟨starred, _selected, rfl⟩ := Finset.mem_image.mp inside
    rw [constantContractionWeights.the_same_duration_attaches_contraction_to_each_starred_pair
      inputs.2.2.1 inputs.2.2.2.1 starred, mean]
    norm_num [starredExponent, constantContractionWindow]
  · exact WeightedReversalEvents.actual_exponent_spread_is_nonnegative _ _ _

theorem zero_spread_control_derives_the_printed_claim_from_the_physical_weights :
    constantContractionWeights.PrintedStarredAggregationClaimAt :=
  constantContractionWeights.zero_contraction_spread_supplies_the_printed_aggregation_claim
    constant_contraction_weights_have_actual_physical_inputs constant_contraction_has_zero_computed_spread

end Countermodels

end

end StressWindowWeights

structure EvansCohenMorrissTypes where
  System : Type uSystem
  Dynamics : Type uDynamics
  Segment : Type uSegment
  Measure : Type uMeasure
  StabilityData : Type uStabilityData
  ShearRate : Type uShearRate
  Stress : Type uStress
  StressWindow : Type uStressWindow
  Production : Type uProduction
  Probability : Type uProbability
  Time : Type uTime
  Slope : Type uSlope
  Simulation : Type uSimulation

/-!
Only physical data and proposition-valued relation families are stored.
Calculations, proposals, and conclusions are supplied separately below.
-/
structure Framework (T : EvansCohenMorrissTypes) where
  system : T.System
  dynamics : T.Dynamics
  positiveSegment : T.Segment
  negativeSegment : T.Segment
  ordinaryTimeReverseSegment : T.Segment
  proposedMeasure : T.Measure
  stabilityData : T.StabilityData
  shearRate : T.ShearRate
  reversedShearRate : T.ShearRate
  positiveStress : T.Stress
  negativeStress : T.Stress
  positiveStressWindow : T.StressWindow
  negativeStressWindow : T.StressWindow
  positiveProduction : T.Production
  negativeProduction : T.Production
  meanProduction : T.Production
  positiveProbability : T.Probability
  negativeProbability : T.Probability
  finiteTime : T.Time
  longTime : T.Time
  predictedSlope : T.Slope
  fittedSlope : T.Slope
  simulation : T.Simulation
  finiteSegmentMeasureFormulaReadout : FiniteSegmentMeasureFormulaReadout
  stressWindowRatioFormulaReadout : StressWindowRatioFormulaReadout
  stressWindowWeights :
    StressWindowWeights finiteSegmentMeasureFormulaReadout stressWindowRatioFormulaReadout

  validity : ValidityContext T.System Regime

  manyParticleSystemAt : T.System -> Regime -> Prop
  trajectorySegmentSelectedAt :
    T.Segment -> T.Time -> T.System -> Regime -> Prop
  localStabilityDataCalculatedAt :
    T.StabilityData -> T.Segment -> T.Dynamics -> T.System -> Regime -> Prop
  proposedMeasureWeightsSegmentsAt :
    T.Measure -> T.StabilityData -> T.Dynamics -> T.System -> Regime -> Prop
  proposedMeasureNormalizedAt : T.Measure -> T.System -> Regime -> Prop
  proposedMeasureApplicabilityConjecturedAt :
    T.Measure -> T.System -> Regime -> Prop
  finiteSegmentMeasureFormulaRepresentsAt :
    FiniteSegmentMeasureFormulaReadout -> T.Segment -> T.Measure ->
      T.StabilityData -> T.Time -> T.System -> Regime -> Prop

  nonequilibriumStationaryStateAt :
    T.System -> T.Dynamics -> Regime -> Prop
  externallyShearedAt :
    T.System -> T.ShearRate -> T.Dynamics -> Regime -> Prop
  thermostatHoldsInternalEnergyFixedAt :
    T.System -> T.Dynamics -> Regime -> Prop
  sllodEquationsUsedAt : T.Dynamics -> T.System -> Regime -> Prop
  ordinaryTimeReversalPairsSegmentsAt :
    T.Segment -> T.Segment -> T.Dynamics -> T.System -> Regime -> Prop
  ordinaryTimeReversalMapsShearRateAt :
    T.ShearRate -> T.ShearRate -> T.Dynamics -> T.System -> Regime -> Prop
  shearRatesAreOppositeAt : T.ShearRate -> T.ShearRate -> Prop
  ordinaryTimeReversalPreservesStressAt :
    T.Stress -> T.Segment -> T.Segment -> T.System -> Regime -> Prop
  ordinaryTimeReverseIsNotSampledOppositeStressAt :
    T.Segment -> T.Segment -> T.System -> Regime -> Prop
  fixedShearCombinedReversalPreservesDynamicsAt :
    T.Dynamics -> T.ShearRate -> T.System -> Regime -> Prop
  fixedShearCombinedReversalPairsSegmentsAt :
    T.Segment -> T.Segment -> T.Dynamics -> T.System -> Regime -> Prop
  stressesAreOppositeAt :
    T.Stress -> T.Stress -> T.Segment -> T.Segment -> T.System -> Regime ->
      Prop
  localLyapunovSignsReverseAt :
    T.StabilityData -> T.Segment -> T.Segment -> T.Dynamics -> T.System ->
      Regime -> Prop
  phaseContractionRepresentsProductionAt :
    T.StabilityData -> T.Production -> T.Segment -> T.System -> Regime -> Prop

  stressWindowSelectsStressAt :
    T.StressWindow -> T.Stress -> T.Time -> T.System -> Regime -> Prop
  proposedMeasureAggregatesStressWindowProbabilityAt :
    T.Measure -> T.StressWindow -> T.Probability -> T.System -> Regime -> Prop
  conditionalMeanProductionOnStressWindowAt :
    T.Production -> T.StressWindow -> T.Time -> T.System -> Regime -> Prop
  fixedShearCombinedReversalPairsStressWindowsAt :
    T.StressWindow -> T.StressWindow -> T.Dynamics -> T.System -> Regime ->
      Prop
  productionValuesAreOppositeAt :
    T.Production -> T.Production -> T.System -> Regime -> Prop
  probabilityRatioCalculatedAt :
    T.Probability -> T.Probability -> T.Production -> T.Time -> T.System ->
      Regime -> Prop
  stressWindowRatioFormulaRepresentsAt :
    StressWindowRatioFormulaReadout -> T.StressWindow -> T.StressWindow ->
      T.Stress -> T.Stress -> T.Probability -> T.Probability -> T.Production ->
        T.Time -> T.System -> Regime -> Prop

  wcaFluidSimulationAt :
    T.Simulation -> T.System -> T.Dynamics -> Regime -> Prop
  segmentDistributionSampledAt :
    T.Simulation -> T.Stress -> T.Time -> T.System -> Regime -> Prop
  logarithmicRatioSlopeFittedAt :
    T.Slope -> T.Simulation -> T.Time -> T.System -> Regime -> Prop
  predictedRatioSlopeAt :
    T.Slope -> T.Production -> T.ShearRate -> T.System -> Regime -> Prop
  fittedSlopeApproachesPredictionAt :
    T.Slope -> T.Slope -> T.Time -> T.System -> Regime -> Prop
  simulationSupportsProbabilityRatioAt :
    T.Simulation -> T.Measure -> T.System -> Regime -> Prop

  meanProductionPositiveAt : T.Production -> T.System -> Regime -> Prop
  negativeProductionObservedAt :
    T.Production -> T.Segment -> T.System -> Regime -> Prop
  longTimeContractionIsGeneralizedEntropyProductionAt :
    T.Production -> T.System -> Regime -> Prop
  finiteNegativeProductionIsSecondLawViolationAt :
    T.Production -> T.Segment -> T.System -> Regime -> Prop
  negativeViolationProbabilitySuppressedWithTimeAt :
    T.Probability -> T.Time -> T.System -> Regime -> Prop
  asymptoticSecondLawRecoveredAt : T.System -> Regime -> Prop

  directMeasureTestDifficultAt : T.Measure -> T.System -> Regime -> Prop
  probabilityRatioIsIndirectMeasureTestAt :
    T.Measure -> T.Simulation -> T.System -> Regime -> Prop
  finiteSegmentsRequireSamplingCompromiseAt : T.System -> Regime -> Prop
  extensionToOtherStatisticalSystemsExpectedAt :
    T.Measure -> T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace Framework

variable {T : EvansCohenMorrissTypes}

/-!
The printed scalar formulas remain paper-local readouts. Their representation
relations bind the value-level formulas to the selected abstract segment,
measure, stress windows, probabilities, production, and observation time.
-/

def EquationOneFiniteSegmentMeasureFormulaAt
    (framework : Framework T) : Prop :=
  framework.finiteSegmentMeasureFormulaRepresentsAt
      framework.finiteSegmentMeasureFormulaReadout
        framework.positiveSegment framework.proposedMeasure
          framework.stabilityData framework.finiteTime framework.system
            .finiteSegment /\
    framework.finiteSegmentMeasureFormulaReadout.SourceFormulaAt

def EquationEightStressWindowRatioFormulaAt
    (framework : Framework T) : Prop :=
  framework.stressWindowRatioFormulaRepresentsAt
      framework.stressWindowRatioFormulaReadout
        framework.positiveStressWindow framework.negativeStressWindow
          framework.positiveStress framework.negativeStress
            framework.positiveProbability framework.negativeProbability
              framework.positiveProduction framework.finiteTime
                framework.system .finiteSegment /\
    framework.stressWindowRatioFormulaReadout.SourceFormulaAt

/-! ## Proposed finite-segment natural measure, journal p. 2401 -/

def SegmentMeasureSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .finiteSegment ∧
    framework.manyParticleSystemAt framework.system .finiteSegment ∧
      framework.trajectorySegmentSelectedAt
          framework.positiveSegment framework.finiteTime framework.system
            .finiteSegment ∧
        framework.localStabilityDataCalculatedAt
          framework.stabilityData framework.positiveSegment
            framework.dynamics framework.system .finiteSegment

def SegmentMeasureProposal (framework : Framework T) : Prop :=
  framework.SegmentMeasureSetup ->
    framework.proposedMeasureWeightsSegmentsAt
        framework.proposedMeasure framework.stabilityData framework.dynamics
          framework.system .finiteSegment ∧
      framework.proposedMeasureNormalizedAt
          framework.proposedMeasure framework.system .finiteSegment ∧
        framework.proposedMeasureApplicabilityConjecturedAt
          framework.proposedMeasure framework.system .finiteSegment ∧
          framework.EquationOneFiniteSegmentMeasureFormulaAt

def EstablishedSegmentMeasureProposal (framework : Framework T) : Prop :=
  framework.SegmentMeasureSetup ∧
    framework.SegmentMeasureProposal ∧
      framework.proposedMeasureWeightsSegmentsAt
          framework.proposedMeasure framework.stabilityData framework.dynamics
            framework.system .finiteSegment ∧
        framework.proposedMeasureNormalizedAt
            framework.proposedMeasure framework.system .finiteSegment ∧
          framework.proposedMeasureApplicabilityConjecturedAt
            framework.proposedMeasure framework.system .finiteSegment ∧
            framework.EquationOneFiniteSegmentMeasureFormulaAt

theorem proposed_stability_weight_defines_conjectural_segment_measure
    (framework : Framework T)
    (setup : framework.SegmentMeasureSetup)
    (proposal : framework.SegmentMeasureProposal) :
    framework.EstablishedSegmentMeasureProposal := by
  rcases proposal setup with
    ⟨weights, normalized, conjectural, equationOneFormula⟩
  exact
    ⟨setup, proposal, weights, normalized, conjectural, equationOneFormula⟩

/--
The established conjectural measure retains the displayed normalized
stability weight, rather than only the named weighting and normalization
relations.
-/
theorem established_segment_measure_retains_equation_one_formula
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal) :
    framework.EquationOneFiniteSegmentMeasureFormulaAt := by
  rcases measure with
    ⟨_setup, _proposal, _weights, _normalized, _conjectural,
      equationOneFormula⟩
  exact equationOneFormula

/-!
## Fixed-shear conjugate pairing, journal pp. 2401-2402

The Letter explicitly rejects the ordinary time reverse as the sampled
opposite-stress partner: ordinary time reversal preserves the shear stress
but changes the imposed shear rate.  The relevant partner is obtained by a
combined transformation that restores the selected shear rate, reverses the
stress, and reverses the local Lyapunov signs.  Both facts are retained
below rather than calling the sampled partner an ordinary time reverse.
-/

def FixedShearReversalAssessment (framework : Framework T) : Prop :=
  framework.ordinaryTimeReversalPairsSegmentsAt
      framework.positiveSegment framework.ordinaryTimeReverseSegment
        framework.dynamics framework.system .finiteSegment ∧
    framework.ordinaryTimeReversalMapsShearRateAt
        framework.shearRate framework.reversedShearRate framework.dynamics
          framework.system .finiteSegment ∧
      framework.shearRatesAreOppositeAt
          framework.shearRate framework.reversedShearRate ∧
        framework.ordinaryTimeReversalPreservesStressAt
            framework.positiveStress framework.positiveSegment
              framework.ordinaryTimeReverseSegment framework.system
                .finiteSegment ∧
          framework.ordinaryTimeReverseIsNotSampledOppositeStressAt
              framework.ordinaryTimeReverseSegment framework.negativeSegment
                framework.system .finiteSegment ∧
            framework.fixedShearCombinedReversalPreservesDynamicsAt
              framework.dynamics framework.shearRate framework.system
                .finiteSegment

def FixedShearPairSetup (framework : Framework T) : Prop :=
  framework.EstablishedSegmentMeasureProposal ∧
    framework.nonequilibriumStationaryStateAt
        framework.system framework.dynamics .finiteSegment ∧
      framework.externallyShearedAt
          framework.system framework.shearRate framework.dynamics
            .finiteSegment ∧
        framework.thermostatHoldsInternalEnergyFixedAt
            framework.system framework.dynamics .finiteSegment ∧
          framework.sllodEquationsUsedAt
              framework.dynamics framework.system .finiteSegment ∧
            framework.FixedShearReversalAssessment ∧
              framework.trajectorySegmentSelectedAt
                framework.negativeSegment framework.finiteTime framework.system
                  .finiteSegment

def FixedShearPairLocalSetup (framework : Framework T) : Prop :=
  framework.nonequilibriumStationaryStateAt
      framework.system framework.dynamics .finiteSegment ∧
    framework.externallyShearedAt
        framework.system framework.shearRate framework.dynamics
          .finiteSegment ∧
      framework.thermostatHoldsInternalEnergyFixedAt
          framework.system framework.dynamics .finiteSegment ∧
        framework.sllodEquationsUsedAt
            framework.dynamics framework.system .finiteSegment ∧
          framework.FixedShearReversalAssessment ∧
            framework.trajectorySegmentSelectedAt
              framework.negativeSegment framework.finiteTime framework.system
                .finiteSegment

theorem fixed_shear_pair_setup_of_measure_and_local
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (localSetup : framework.FixedShearPairLocalSetup) :
    framework.FixedShearPairSetup := by
  rcases localSetup with
    ⟨stationary, sheared, thermostatted, sllod, reversal, negative⟩
  exact
    ⟨measure, stationary, sheared, thermostatted, sllod, reversal,
      negative⟩

def FixedShearPairCalculation (framework : Framework T) : Prop :=
  framework.FixedShearPairSetup ->
    framework.fixedShearCombinedReversalPairsSegmentsAt
        framework.positiveSegment framework.negativeSegment framework.dynamics
          framework.system .finiteSegment ∧
      framework.stressesAreOppositeAt
          framework.positiveStress framework.negativeStress
            framework.positiveSegment framework.negativeSegment
              framework.system .finiteSegment ∧
        framework.localLyapunovSignsReverseAt
            framework.stabilityData framework.positiveSegment
              framework.negativeSegment framework.dynamics framework.system
                .finiteSegment ∧
          framework.phaseContractionRepresentsProductionAt
            framework.stabilityData framework.positiveProduction
              framework.positiveSegment framework.system .finiteSegment ∧
            framework.phaseContractionRepresentsProductionAt
              framework.stabilityData framework.negativeProduction
                framework.negativeSegment framework.system .finiteSegment

def EstablishedFixedShearPair (framework : Framework T) : Prop :=
  framework.FixedShearPairSetup ∧
    framework.FixedShearPairCalculation ∧
      framework.fixedShearCombinedReversalPairsSegmentsAt
          framework.positiveSegment framework.negativeSegment
            framework.dynamics framework.system .finiteSegment ∧
        framework.stressesAreOppositeAt
            framework.positiveStress framework.negativeStress
              framework.positiveSegment framework.negativeSegment
                framework.system .finiteSegment ∧
          framework.localLyapunovSignsReverseAt
              framework.stabilityData framework.positiveSegment
                framework.negativeSegment framework.dynamics framework.system
                  .finiteSegment ∧
            framework.phaseContractionRepresentsProductionAt
                framework.stabilityData framework.positiveProduction
                  framework.positiveSegment framework.system .finiteSegment ∧
              framework.phaseContractionRepresentsProductionAt
                framework.stabilityData framework.negativeProduction
                  framework.negativeSegment framework.system .finiteSegment

theorem fixed_shear_combined_symmetry_pairs_opposite_stress_segments
    (framework : Framework T)
    (setup : framework.FixedShearPairSetup)
    (calculation : framework.FixedShearPairCalculation) :
    framework.EstablishedFixedShearPair := by
  rcases calculation setup with
    ⟨pairing, stress, lyapunov, positiveProduction, negativeProduction⟩
  exact
    ⟨setup, calculation, pairing, stress, lyapunov, positiveProduction,
      negativeProduction⟩

theorem sampled_opposite_stress_pair_is_not_ordinary_time_reverse
    (framework : Framework T)
    (pairing : framework.EstablishedFixedShearPair) :
    framework.FixedShearReversalAssessment := by
  rcases pairing with
    ⟨setup, _calculation, _paired, _oppositeStress, _reversedLyapunov,
      _positiveContraction, _negativeContraction⟩
  rcases setup with
    ⟨_measure, _stationary, _sheared, _thermostatted, _sllod,
      fixedShearAssessment, _negativeSelected⟩
  exact fixedShearAssessment

/-!
## Stress-window probability-ratio calculation, journal p. 2402, equation (8)

Equation (8) is not merely the weight ratio of one selected segment and its
partner.  The paper sums the proposed weights over all segments with a fixed
segment-averaged stress and uses the conditional mean contraction on that
stress window.  The window selection, aggregation, conditional means, and
ratio are therefore separate propositions.
-/

def ProbabilityRatioSetup (framework : Framework T) : Prop :=
  framework.EstablishedFixedShearPair ∧
    framework.stressWindowSelectsStressAt
        framework.positiveStressWindow framework.positiveStress
          framework.finiteTime framework.system .finiteSegment ∧
      framework.stressWindowSelectsStressAt
          framework.negativeStressWindow framework.negativeStress
            framework.finiteTime framework.system .finiteSegment ∧
        framework.proposedMeasureAggregatesStressWindowProbabilityAt
            framework.proposedMeasure framework.positiveStressWindow
              framework.positiveProbability framework.system .finiteSegment ∧
          framework.proposedMeasureAggregatesStressWindowProbabilityAt
              framework.proposedMeasure framework.negativeStressWindow
                framework.negativeProbability framework.system
                  .finiteSegment ∧
            framework.productionValuesAreOppositeAt
              framework.positiveProduction framework.negativeProduction
                framework.system .finiteSegment

def ProbabilityRatioLocalSetup (framework : Framework T) : Prop :=
  framework.stressWindowSelectsStressAt
      framework.positiveStressWindow framework.positiveStress
        framework.finiteTime framework.system .finiteSegment ∧
    framework.stressWindowSelectsStressAt
        framework.negativeStressWindow framework.negativeStress
          framework.finiteTime framework.system .finiteSegment ∧
      framework.proposedMeasureAggregatesStressWindowProbabilityAt
          framework.proposedMeasure framework.positiveStressWindow
            framework.positiveProbability framework.system .finiteSegment ∧
        framework.proposedMeasureAggregatesStressWindowProbabilityAt
            framework.proposedMeasure framework.negativeStressWindow
              framework.negativeProbability framework.system
                .finiteSegment ∧
          framework.productionValuesAreOppositeAt
            framework.positiveProduction framework.negativeProduction
              framework.system .finiteSegment

theorem probability_ratio_setup_of_pair_and_local
    (framework : Framework T)
    (pairing : framework.EstablishedFixedShearPair)
    (localSetup : framework.ProbabilityRatioLocalSetup) :
    framework.ProbabilityRatioSetup := by
  rcases localSetup with
    ⟨positiveWindow, negativeWindow, positiveProbability,
      negativeProbability, oppositeProduction⟩
  exact
    ⟨pairing, positiveWindow, negativeWindow, positiveProbability,
      negativeProbability, oppositeProduction⟩

def SelectedWeightAggregationInputsAt (framework : Framework T) : Prop :=
  framework.stressWindowWeights.PairingAndSelectionAt ∧
    framework.stressWindowWeights.LyapunovContractionAt ∧
      framework.stressWindowWeights.ProbabilityReadoutsAt ∧
        framework.stressWindowRatioFormulaRepresentsAt
          framework.stressWindowRatioFormulaReadout framework.positiveStressWindow
            framework.negativeStressWindow framework.positiveStress framework.negativeStress
              framework.positiveProbability framework.negativeProbability framework.positiveProduction
                framework.finiteTime framework.system .finiteSegment

def ProbabilityRatioCalculation (framework : Framework T) : Prop :=
  framework.ProbabilityRatioSetup ->
    framework.fixedShearCombinedReversalPairsStressWindowsAt
        framework.positiveStressWindow framework.negativeStressWindow
          framework.dynamics framework.system .finiteSegment ∧
      framework.conditionalMeanProductionOnStressWindowAt
          framework.positiveProduction framework.positiveStressWindow
            framework.finiteTime framework.system .finiteSegment ∧
        framework.conditionalMeanProductionOnStressWindowAt
            framework.negativeProduction framework.negativeStressWindow
              framework.finiteTime framework.system .finiteSegment ∧
          framework.SelectedWeightAggregationInputsAt ∧
            framework.stressWindowWeights.PrintedStarredAggregationClaimAt ∧
              (framework.EquationEightStressWindowRatioFormulaAt ->
                framework.probabilityRatioCalculatedAt
                  framework.positiveProbability framework.negativeProbability
                    framework.positiveProduction framework.finiteTime framework.system .finiteSegment)

def EstablishedProbabilityRatio (framework : Framework T) : Prop :=
  framework.ProbabilityRatioSetup ∧
    framework.ProbabilityRatioCalculation ∧
      framework.fixedShearCombinedReversalPairsStressWindowsAt
          framework.positiveStressWindow framework.negativeStressWindow
            framework.dynamics framework.system .finiteSegment ∧
        framework.conditionalMeanProductionOnStressWindowAt
            framework.positiveProduction framework.positiveStressWindow
              framework.finiteTime framework.system .finiteSegment ∧
          framework.conditionalMeanProductionOnStressWindowAt
              framework.negativeProduction framework.negativeStressWindow
                framework.finiteTime framework.system .finiteSegment ∧
          framework.probabilityRatioCalculatedAt
              framework.positiveProbability framework.negativeProbability
                framework.positiveProduction framework.finiteTime
                  framework.system .finiteSegment ∧
              framework.EquationEightStressWindowRatioFormulaAt ∧
                framework.stressWindowWeights.NonvacuousStressWindowAggregationAt

theorem proposed_measure_and_reversal_pair_yield_probability_ratio
    (framework : Framework T)
    (setup : framework.ProbabilityRatioSetup)
    (calculation : framework.ProbabilityRatioCalculation) :
    framework.EstablishedProbabilityRatio := by
  rcases calculation setup with
    ⟨pairedWindows, positiveConditionalMean, negativeConditionalMean, weightInputs,
      printedClaim, ratioFromFormula⟩
  have measureFormula := framework.established_segment_measure_retains_equation_one_formula setup.1.1.1
  have physicalInputs : framework.stressWindowWeights.PhysicalInputsAt :=
    ⟨measureFormula.2.1, measureFormula.2.2.1, weightInputs.1, weightInputs.2.1, weightInputs.2.2.1⟩
  have aggregation := framework.stressWindowWeights.physical_inputs_derive_actual_stress_window_aggregation physicalInputs
  have equationEightFormula : framework.EquationEightStressWindowRatioFormulaAt :=
    ⟨weightInputs.2.2.2,
      framework.stressWindowWeights.the_additional_printed_aggregation_claim_gives_equation_eight physicalInputs printedClaim⟩
  have ratio := ratioFromFormula equationEightFormula
  exact
    ⟨setup, calculation, pairedWindows, positiveConditionalMean,
      negativeConditionalMean, ratio, equationEightFormula, aggregation⟩

/--
The established probability-ratio result retains equation (8)'s exact
starred-window exponential average, not merely a named calculated ratio.
-/
theorem established_probability_ratio_retains_equation_eight_formula
    (framework : Framework T)
    (ratio : framework.EstablishedProbabilityRatio) :
    framework.EquationEightStressWindowRatioFormulaAt := by
  rcases ratio with
    ⟨_setup, _calculation, _pairedWindows, _positiveConditionalMean,
      _negativeConditionalMean, _calculatedRatio, equationEightFormula, _aggregation⟩
  exact equationEightFormula

theorem established_probability_ratio_retains_actual_weighted_aggregation
    (framework : Framework T) (ratio : framework.EstablishedProbabilityRatio) :
    framework.stressWindowWeights.model.NonvacuousWeightedAggregationAt
      framework.stressWindowWeights.selectedEvent := by
  rcases ratio with ⟨_setup, _calculation, _pairing, _positiveMean, _negativeMean,
    _namedRatio, _printedFormula, aggregation⟩
  exact aggregation.1

theorem selected_weight_inputs_derive_shared_nonvacuous_aggregation
    (framework : Framework T) (setup : framework.ProbabilityRatioSetup)
    (inputs : framework.SelectedWeightAggregationInputsAt) :
    framework.stressWindowWeights.model.NonvacuousWeightedAggregationAt
      framework.stressWindowWeights.selectedEvent := by
  have measureFormula := framework.established_segment_measure_retains_equation_one_formula setup.1.1.1
  have physical : framework.stressWindowWeights.PhysicalInputsAt :=
    ⟨measureFormula.2.1, measureFormula.2.2.1, inputs.1, inputs.2.1, inputs.2.2.1⟩
  exact (framework.stressWindowWeights.physical_inputs_derive_actual_stress_window_aggregation physical).1

theorem selected_weight_inputs_derive_shared_logarithmic_estimate
    (framework : Framework T) (setup : framework.ProbabilityRatioSetup)
    (inputs : framework.SelectedWeightAggregationInputsAt) :
    framework.stressWindowWeights.model.NonvacuousLogarithmicEstimateAt
      framework.stressWindowWeights.selectedEvent framework.stressWindowWeights.printedMeanExponent
      framework.stressWindowWeights.contractionExponentSpread := by
  have measureFormula := framework.established_segment_measure_retains_equation_one_formula setup.1.1.1
  exact framework.stressWindowWeights.physical_inputs_derive_the_actual_contraction_spread_estimate
    ⟨measureFormula.2.1, measureFormula.2.2.1, inputs.1, inputs.2.1, inputs.2.2.1⟩

theorem established_probability_ratio_retains_the_actual_contraction_spread_estimate
    (framework : Framework T) (ratio : framework.EstablishedProbabilityRatio) :
    framework.stressWindowWeights.model.NonvacuousLogarithmicEstimateAt
      framework.stressWindowWeights.selectedEvent framework.stressWindowWeights.printedMeanExponent
      framework.stressWindowWeights.contractionExponentSpread := by
  rcases ratio with ⟨_setup, _calculation, _pairing, _positiveMean, _negativeMean,
    _namedRatio, _printedFormula, aggregation⟩
  exact aggregation.2.2.2

/-! ## Molecular-dynamics comparison, journal pp. 2402-2404 -/

def SimulationAssessmentSetup (framework : Framework T) : Prop :=
  framework.EstablishedProbabilityRatio ∧
    framework.wcaFluidSimulationAt
        framework.simulation framework.system framework.dynamics
          .finiteSegment ∧
      framework.segmentDistributionSampledAt
        framework.simulation framework.positiveStress framework.finiteTime
          framework.system .finiteSegment

def SimulationAssessmentLocalSetup (framework : Framework T) : Prop :=
  framework.wcaFluidSimulationAt
      framework.simulation framework.system framework.dynamics
        .finiteSegment ∧
    framework.segmentDistributionSampledAt
      framework.simulation framework.positiveStress framework.finiteTime
        framework.system .finiteSegment

theorem simulation_assessment_setup_of_ratio_and_local
    (framework : Framework T)
    (ratio : framework.EstablishedProbabilityRatio)
    (localSetup : framework.SimulationAssessmentLocalSetup) :
    framework.SimulationAssessmentSetup := by
  exact ⟨ratio, localSetup.1, localSetup.2⟩

def SimulationSlopeCalculation (framework : Framework T) : Prop :=
  framework.SimulationAssessmentSetup ->
    framework.logarithmicRatioSlopeFittedAt
        framework.fittedSlope framework.simulation framework.finiteTime
          framework.system .finiteSegment ∧
      framework.predictedRatioSlopeAt
        framework.predictedSlope framework.meanProduction framework.shearRate
          framework.system .longSegment ∧
        framework.fittedSlopeApproachesPredictionAt
          framework.fittedSlope framework.predictedSlope framework.longTime
            framework.system .longSegment

def IndirectSupportBridge (framework : Framework T) : Prop :=
  framework.SimulationAssessmentSetup ->
    framework.fittedSlopeApproachesPredictionAt
        framework.fittedSlope framework.predictedSlope framework.longTime
          framework.system .longSegment ->
      framework.simulationSupportsProbabilityRatioAt
          framework.simulation framework.proposedMeasure framework.system
            .longSegment

def EstablishedNumericalAssessment (framework : Framework T) : Prop :=
  framework.SimulationAssessmentSetup ∧
    framework.SimulationSlopeCalculation ∧
      framework.IndirectSupportBridge ∧
        framework.logarithmicRatioSlopeFittedAt
            framework.fittedSlope framework.simulation framework.finiteTime
              framework.system .finiteSegment ∧
          framework.predictedRatioSlopeAt
              framework.predictedSlope framework.meanProduction
                framework.shearRate framework.system .longSegment ∧
            framework.fittedSlopeApproachesPredictionAt
                framework.fittedSlope framework.predictedSlope
                  framework.longTime framework.system .longSegment ∧
              framework.simulationSupportsProbabilityRatioAt
                framework.simulation framework.proposedMeasure
                  framework.system .longSegment

theorem molecular_dynamics_supports_ratio_only_indirectly
    (framework : Framework T)
    (setup : framework.SimulationAssessmentSetup)
    (calculation : framework.SimulationSlopeCalculation)
    (bridge : framework.IndirectSupportBridge) :
    framework.EstablishedNumericalAssessment := by
  rcases calculation setup with ⟨fitted, predicted, approaches⟩
  exact
    ⟨setup, calculation, bridge, fitted, predicted, approaches,
      bridge setup approaches⟩

/-! ## Finite violations and asymptotic second law, pp. 2402-2403 -/

def SecondLawAssessmentSetup (framework : Framework T) : Prop :=
  framework.EstablishedProbabilityRatio ∧
    framework.EstablishedNumericalAssessment ∧
      framework.meanProductionPositiveAt
          framework.meanProduction framework.system .longSegment ∧
      framework.negativeProductionObservedAt
        framework.negativeProduction framework.negativeSegment
          framework.system .finiteSegment

def SecondLawAssessmentLocalSetup (framework : Framework T) : Prop :=
  framework.meanProductionPositiveAt
      framework.meanProduction framework.system .longSegment ∧
    framework.negativeProductionObservedAt
      framework.negativeProduction framework.negativeSegment
        framework.system .finiteSegment

theorem second_law_assessment_setup_of_results_and_local
    (framework : Framework T)
    (ratio : framework.EstablishedProbabilityRatio)
    (numerical : framework.EstablishedNumericalAssessment)
    (localSetup : framework.SecondLawAssessmentLocalSetup) :
    framework.SecondLawAssessmentSetup := by
  exact ⟨ratio, numerical, localSetup.1, localSetup.2⟩

def EntropyProductionInterpretation (framework : Framework T) : Prop :=
  framework.SecondLawAssessmentSetup ->
    framework.longTimeContractionIsGeneralizedEntropyProductionAt
      framework.meanProduction framework.system .longSegment

def SecondLawBridge (framework : Framework T) : Prop :=
  framework.SecondLawAssessmentSetup ->
    framework.longTimeContractionIsGeneralizedEntropyProductionAt
        framework.meanProduction framework.system .longSegment ->
      framework.finiteNegativeProductionIsSecondLawViolationAt
          framework.negativeProduction framework.negativeSegment
            framework.system .finiteSegment ∧
        framework.negativeViolationProbabilitySuppressedWithTimeAt
            framework.negativeProbability framework.longTime framework.system
              .longSegment ∧
          framework.asymptoticSecondLawRecoveredAt
            framework.system .longSegment

def EstablishedSecondLawAssessment (framework : Framework T) : Prop :=
  framework.SecondLawAssessmentSetup ∧
    framework.EntropyProductionInterpretation ∧
      framework.SecondLawBridge ∧
        framework.longTimeContractionIsGeneralizedEntropyProductionAt
            framework.meanProduction framework.system .longSegment ∧
          framework.finiteNegativeProductionIsSecondLawViolationAt
              framework.negativeProduction framework.negativeSegment
                framework.system .finiteSegment ∧
            framework.negativeViolationProbabilitySuppressedWithTimeAt
                framework.negativeProbability framework.longTime
                  framework.system .longSegment ∧
              framework.asymptoticSecondLawRecoveredAt
                framework.system .longSegment

theorem finite_violations_and_ratio_preserve_asymptotic_second_law
    (framework : Framework T)
    (setup : framework.SecondLawAssessmentSetup)
    (interpretation : framework.EntropyProductionInterpretation)
    (bridge : framework.SecondLawBridge) :
    framework.EstablishedSecondLawAssessment := by
  have entropy := interpretation setup
  rcases bridge setup entropy with ⟨finiteViolation, suppressed, recovered⟩
  exact
    ⟨setup, interpretation, bridge, entropy, finiteViolation, suppressed,
      recovered⟩

/-!
## Ensemble law versus finite pathwise violations

Source anchor: journal pp. 2402-2403. The sampled finite positive-stress tail
has negative entropy production and is called a temporary second-law
violation. Its probability decreases with segment duration, while the paper
recovers the second-law statement only in the infinite-time limit. This is an
ensemble/asymptotic claim, not a prohibition on every finite segment.
-/

inductive SelectedProductionWindow where
  | positive
  | negative
deriving DecidableEq, Repr

def toProductionFluctuationContext
    (framework : Framework T) :
    ProductionFluctuationContext
      SelectedProductionWindow T.Production T.System T.Simulation where
  reverseTrajectory
    | .positive => .negative
    | .negative => .positive
  forwardAdmissible := fun system window =>
    system = framework.system ∧
      window = .positive ∧
        framework.trajectorySegmentSelectedAt
          framework.positiveSegment framework.finiteTime framework.system
            .finiteSegment
  reverseAdmissible := fun system window =>
    system = framework.system ∧
      window = .negative ∧
        framework.trajectorySegmentSelectedAt
          framework.negativeSegment framework.finiteTime framework.system
            .finiteSegment
  production
    | .positive => framework.positiveProduction
    | .negative => framework.negativeProduction
  oppositeProduction := fun positive negative =>
    positive = framework.positiveProduction ∧
      negative = framework.negativeProduction ∧
        framework.productionValuesAreOppositeAt
          framework.positiveProduction framework.negativeProduction
            framework.system .finiteSegment
  nonnegativeProduction := fun production =>
    ¬framework.finiteNegativeProductionIsSecondLawViolationAt
      production framework.negativeSegment framework.system .finiteSegment
  negativeProduction := fun production =>
    framework.finiteNegativeProductionIsSecondLawViolationAt
      production framework.negativeSegment framework.system .finiteSegment
  forwardReverseRelated := fun system forward reverse =>
    system = framework.system ∧
      forward = .positive ∧
        reverse = .negative ∧
          framework.fixedShearCombinedReversalPairsSegmentsAt
            framework.positiveSegment framework.negativeSegment
              framework.dynamics framework.system .finiteSegment
  forwardEnsemble := fun _system => framework.simulation
  member := fun window simulation =>
    simulation = framework.simulation ∧
      match window with
      | .positive =>
          framework.segmentDistributionSampledAt
            framework.simulation framework.positiveStress framework.finiteTime
              framework.system .finiteSegment
      | .negative =>
          framework.negativeProductionObservedAt
            framework.negativeProduction framework.negativeSegment
              framework.system .finiteSegment
  ensembleProductionNonnegative := fun simulation =>
    simulation = framework.simulation ∧
      framework.asymptoticSecondLawRecoveredAt
        framework.system .longSegment

theorem probability_ratio_pair_realizes_forward_reverse_production_pairing
    (framework : Framework T)
    (ratio : framework.EstablishedProbabilityRatio) :
    framework.toProductionFluctuationContext
      |>.ForwardReverseProductionPairing framework.system := by
  rcases ratio.1 with
    ⟨pairing, _positiveWindow, _negativeWindow, _positiveProbability,
      _negativeProbability, oppositeProduction⟩
  rcases pairing with
    ⟨pairSetup, _pairCalculation, paired, _oppositeStress,
      _reversedLyapunov, _positiveContraction, _negativeContraction⟩
  rcases pairSetup with
    ⟨_measure, _stationary, _sheared, _thermostatted, _sllod,
      _fixedShearAssessment, negativeSelected⟩
  intro window admissible
  rcases admissible with ⟨_system, windowEquality, _selected⟩
  subst window
  exact
    ⟨⟨rfl, rfl, negativeSelected⟩,
      ⟨rfl, rfl, rfl, paired⟩,
      ⟨rfl, rfl, oppositeProduction⟩⟩

def EstablishedEnsemblePathwiseSecondLawSeparation
    (framework : Framework T) : Prop :=
  (framework.toProductionFluctuationContext
      |>.ForwardReverseProductionPairing framework.system) ∧
    (framework.toProductionFluctuationContext
        |>.EnsembleSecondLaw framework.system) ∧
      (framework.toProductionFluctuationContext
          |>.ContainsNegativeFluctuation framework.system) ∧
        ¬(framework.toProductionFluctuationContext
          |>.PathwiseSecondLaw framework.system)

theorem finite_sampled_violation_separates_ensemble_from_pathwise_second_law
    (framework : Framework T)
    (secondLaw : framework.EstablishedSecondLawAssessment) :
    framework.EstablishedEnsemblePathwiseSecondLawSeparation := by
  rcases secondLaw with
    ⟨setup, _interpretation, _bridge, _entropyInterpretation, finiteViolation,
      _suppressed, recovered⟩
  rcases setup with
    ⟨ratio, _numerical, _positiveMean, negativeObserved⟩
  have pairing :=
    framework.probability_ratio_pair_realizes_forward_reverse_production_pairing
      ratio
  have ensembleLaw :
      framework.toProductionFluctuationContext
        |>.EnsembleSecondLaw framework.system :=
    ⟨rfl, recovered⟩
  have fluctuation :
      framework.toProductionFluctuationContext
        |>.ContainsNegativeFluctuation framework.system :=
    ⟨.negative, ⟨rfl, negativeObserved⟩, finiteViolation⟩
  have separated :
      framework.toProductionFluctuationContext.ProductionSignsSeparated := by
    intro production negative nonnegative
    exact nonnegative negative
  have lawSeparation :=
    framework.toProductionFluctuationContext
      |>.ensemble_second_law_with_negative_fluctuation_is_not_pathwise
        framework.system separated ensembleLaw fluctuation
  exact
    ⟨pairing, lawSeparation.1, lawSeparation.2.1, lawSeparation.2.2⟩

/-! ## Scope and complete assessment, journal pp. 2401, 2403-2404 -/

def ScopeAssessmentSetup (framework : Framework T) : Prop :=
  framework.EstablishedSegmentMeasureProposal ∧
    framework.EstablishedNumericalAssessment ∧
      framework.EstablishedSecondLawAssessment

theorem scope_assessment_setup_of_results
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (numerical : framework.EstablishedNumericalAssessment)
    (secondLaw : framework.EstablishedSecondLawAssessment) :
    framework.ScopeAssessmentSetup :=
  ⟨measure, numerical, secondLaw⟩

def ScopeAssessmentCalculation (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ->
    framework.directMeasureTestDifficultAt
        framework.proposedMeasure framework.system .finiteSegment ∧
      framework.probabilityRatioIsIndirectMeasureTestAt
          framework.proposedMeasure framework.simulation framework.system
            .longSegment ∧
        framework.finiteSegmentsRequireSamplingCompromiseAt
            framework.system .finiteSegment ∧
          framework.extensionToOtherStatisticalSystemsExpectedAt
            framework.proposedMeasure framework.system .longSegment

def EstablishedScopeAssessment (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ∧
    framework.ScopeAssessmentCalculation ∧
      framework.directMeasureTestDifficultAt
          framework.proposedMeasure framework.system .finiteSegment ∧
        framework.probabilityRatioIsIndirectMeasureTestAt
            framework.proposedMeasure framework.simulation framework.system
              .longSegment ∧
          framework.finiteSegmentsRequireSamplingCompromiseAt
              framework.system .finiteSegment ∧
            framework.extensionToOtherStatisticalSystemsExpectedAt
              framework.proposedMeasure framework.system .longSegment

theorem indirect_test_and_sampling_limits_bound_the_claim
    (framework : Framework T)
    (setup : framework.ScopeAssessmentSetup)
    (calculation : framework.ScopeAssessmentCalculation) :
    framework.EstablishedScopeAssessment := by
  rcases calculation setup with ⟨direct, indirect, sampling, expected⟩
  exact ⟨setup, calculation, direct, indirect, sampling, expected⟩

def CompleteResult (framework : Framework T) : Prop :=
  framework.EstablishedSegmentMeasureProposal ∧
    framework.EstablishedFixedShearPair ∧
      framework.EstablishedProbabilityRatio ∧
        framework.EstablishedNumericalAssessment ∧
          framework.EstablishedSecondLawAssessment ∧
            framework.EstablishedEnsemblePathwiseSecondLawSeparation ∧
              framework.EstablishedScopeAssessment

theorem complete_evans_cohen_morriss_1993_logic
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (pairing : framework.EstablishedFixedShearPair)
    (ratio : framework.EstablishedProbabilityRatio)
    (numerical : framework.EstablishedNumericalAssessment)
    (secondLaw : framework.EstablishedSecondLawAssessment)
    (scope : framework.EstablishedScopeAssessment) :
    framework.CompleteResult := by
  exact
    ⟨measure, pairing, ratio, numerical, secondLaw,
      framework.finite_sampled_violation_separates_ensemble_from_pathwise_second_law
        secondLaw,
      scope⟩

theorem complete_logic_from_selected_route_results
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (pairing : framework.EstablishedFixedShearPair)
    (ratio : framework.EstablishedProbabilityRatio)
    (numerical : framework.EstablishedNumericalAssessment)
    (secondLaw :
      framework.EstablishedSecondLawAssessment ∧
        framework.EstablishedEnsemblePathwiseSecondLawSeparation)
    (scope : framework.EstablishedScopeAssessment) :
    framework.CompleteResult :=
  ⟨measure, pairing, ratio, numerical, secondLaw.1, secondLaw.2, scope⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesSystem .thermostattedShearStatistics framework.system ∧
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
The paper-local setup boundary for grounding the finite-segment fluctuation
model. It records the conjecturally qualified measure, thermostatted shearing
steady state, fixed-shear reversal pair, selected opposite-stress windows and
their assigned production values, and positive long-time mean production.
Window probabilities, equation (8), finite negative production, and
long-time suppression are not part of this setup.
-/
def SelectedFiniteSegmentFluctuationSetup
    (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .finiteSegment ∧
    framework.manyParticleSystemAt framework.system .finiteSegment ∧
      framework.proposedMeasureApplicabilityConjecturedAt
          framework.proposedMeasure framework.system .finiteSegment ∧
        framework.EquationOneFiniteSegmentMeasureFormulaAt ∧
          framework.nonequilibriumStationaryStateAt
              framework.system framework.dynamics .finiteSegment ∧
            framework.externallyShearedAt
                framework.system framework.shearRate framework.dynamics
                  .finiteSegment ∧
              framework.thermostatHoldsInternalEnergyFixedAt
                  framework.system framework.dynamics .finiteSegment ∧
                framework.phaseContractionRepresentsProductionAt
                    framework.stabilityData framework.positiveProduction
                      framework.positiveSegment framework.system
                        .finiteSegment ∧
                  framework.fixedShearCombinedReversalPreservesDynamicsAt
                      framework.dynamics framework.shearRate framework.system
                        .finiteSegment ∧
                    framework.stressWindowSelectsStressAt
                        framework.positiveStressWindow framework.positiveStress
                          framework.finiteTime framework.system
                            .finiteSegment ∧
                      framework.stressWindowSelectsStressAt
                          framework.negativeStressWindow
                            framework.negativeStress framework.finiteTime
                              framework.system .finiteSegment ∧
                        framework.fixedShearCombinedReversalPairsStressWindowsAt
                            framework.positiveStressWindow
                              framework.negativeStressWindow framework.dynamics
                                framework.system .finiteSegment ∧
                          framework.conditionalMeanProductionOnStressWindowAt
                              framework.positiveProduction
                                framework.positiveStressWindow
                                  framework.finiteTime framework.system
                                    .finiteSegment ∧
                            framework.conditionalMeanProductionOnStressWindowAt
                                framework.negativeProduction
                                  framework.negativeStressWindow
                                    framework.finiteTime framework.system
                                      .finiteSegment ∧
                              framework.productionValuesAreOppositeAt
                                  framework.positiveProduction
                                    framework.negativeProduction
                                      framework.system .finiteSegment ∧
                                framework.meanProductionPositiveAt
                                  framework.meanProduction framework.system
                                    .longSegment

/--
The direct source setup for ECM's equation-(8) ratio. The selected physical
setup already retains fixed-shear pairing and conditional means; these two
additional facts represent the proposed measure on the positive and negative
stress windows. No calculated ratio is included.
-/
def FiniteSegmentWeightRatioSourceSetup
    (framework : Framework T) : Prop :=
  framework.SelectedFiniteSegmentFluctuationSetup ∧
    framework.proposedMeasureAggregatesStressWindowProbabilityAt
        framework.proposedMeasure framework.positiveStressWindow
          framework.positiveProbability framework.system .finiteSegment ∧
      framework.proposedMeasureAggregatesStressWindowProbabilityAt
        framework.proposedMeasure framework.negativeStressWindow
          framework.negativeProbability framework.system .finiteSegment

/-- The direct conditional-aggregation calculation yielding equation (8). -/
def FiniteSegmentWeightRatioSourceCalculation
    (framework : Framework T) : Prop :=
  framework.FiniteSegmentWeightRatioSourceSetup →
    framework.probabilityRatioCalculatedAt
        framework.positiveProbability framework.negativeProbability
          framework.positiveProduction framework.finiteTime framework.system
            .finiteSegment ∧
      framework.EquationEightStressWindowRatioFormulaAt

/-- Extract the direct source contract from ECM's source-local ratio inputs. -/
theorem probability_ratio_inputs_realize_finite_segment_weight_ratio_source
    (framework : Framework T)
    (setup : framework.SelectedFiniteSegmentFluctuationSetup)
    (ratioSetup : framework.ProbabilityRatioSetup)
    (ratioCalculation : framework.ProbabilityRatioCalculation) :
    framework.FiniteSegmentWeightRatioSourceSetup ∧
      framework.FiniteSegmentWeightRatioSourceCalculation := by
  have ratioSetupForCalculation := ratioSetup
  rcases ratioSetup with
    ⟨_pairing, _positiveWindowSelected, _negativeWindowSelected,
      positiveProbability, negativeProbability, _oppositeProduction⟩
  have sourceSetup : framework.FiniteSegmentWeightRatioSourceSetup :=
    ⟨setup, positiveProbability, negativeProbability⟩
  have sourceCalculation :
      framework.FiniteSegmentWeightRatioSourceCalculation := by
    have established := framework.proposed_measure_and_reversal_pair_yield_probability_ratio
      ratioSetupForCalculation ratioCalculation
    rcases established with ⟨_setup, _calculation, _pairing, _positiveMean,
      _negativeMean, ratio, equationEight, _aggregation⟩
    intro _sourceSetup
    exact ⟨ratio, equationEight⟩
  exact ⟨sourceSetup, sourceCalculation⟩

/-- Exact paper-local realization relation for ECM's typed ratio source. -/
def ECMLeadingProbabilityRatioDerivationObtains
    (framework : Framework T) :
    ECMLeadingProbabilityRatioDerivation → Prop
  | .finiteSegmentNaturalWeightFixedShearAggregation =>
      framework.FiniteSegmentWeightRatioSourceSetup ∧
        framework.FiniteSegmentWeightRatioSourceCalculation ∧
          framework.directMeasureTestDifficultAt
              framework.proposedMeasure framework.system .finiteSegment ∧
            framework.probabilityRatioIsIndirectMeasureTestAt
                framework.proposedMeasure framework.simulation
                  framework.system .longSegment ∧
              framework.finiteSegmentsRequireSamplingCompromiseAt
                  framework.system .finiteSegment ∧
                framework.extensionToOtherStatisticalSystemsExpectedAt
                  framework.proposedMeasure framework.system .longSegment

theorem established_routes_expose_selected_finite_segment_fluctuation_setup
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (pairing : framework.EstablishedFixedShearPair)
    (ratio : framework.EstablishedProbabilityRatio)
    (secondLaw : framework.EstablishedSecondLawAssessment) :
    framework.SelectedFiniteSegmentFluctuationSetup := by
  rcases measure with
    ⟨measureSetup, _measureProposal, _weights, _normalized, conjectural,
      equationOneFormula⟩
  rcases measureSetup with
    ⟨valid, manyParticle, _positiveSelected, _stability⟩
  rcases pairing with
    ⟨pairSetup, _pairCalculation, _paired, _oppositeStress,
      _reversedLyapunov, positiveContraction, _negativeContraction⟩
  rcases pairSetup with
    ⟨_measureAgain, stationary, sheared, thermostat, _sllod,
      fixedShearAssessment, _negativeSelected⟩
  rcases fixedShearAssessment with
    ⟨_ordinaryPair, _mapsShear, _oppositeShear, _sameStress, _notSampled,
      fixedShearSymmetry⟩
  rcases ratio with
    ⟨ratioSetup, _ratioCalculation, pairedWindows, positiveConditionalMean,
      negativeConditionalMean, _calculatedRatio, _equationEightFormula⟩
  rcases ratioSetup with
    ⟨_pairAgain, positiveWindowSelected, negativeWindowSelected,
      _positiveProbability, _negativeProbability, oppositeProduction⟩
  rcases secondLaw.1 with
    ⟨_ratioAgain, _numerical, positiveMean, _negativeObserved⟩
  exact
    ⟨valid, manyParticle, conjectural, equationOneFormula, stationary,
      sheared, thermostat, positiveContraction, fixedShearSymmetry,
      positiveWindowSelected, negativeWindowSelected, pairedWindows,
      positiveConditionalMean, negativeConditionalMean, oppositeProduction,
      positiveMean⟩

/-! ## Shared entropy-production fluctuation-symmetry realization -/

/--
Interpret the selected finite stress windows in the narrow shared
fluctuation-symmetry vocabulary. The shared reversal slot is instantiated by
the paper's fixed-shear combined reversal, not by the rejected ordinary time
reverse. Long-time conclusions remain paper-local relations even though the
selected observation regime is finite-segment.
-/
def selectedEntropyProductionFluctuationContext
    (framework : Framework T) :
    EntropyProductionFluctuationContext
      T.System T.Dynamics T.StressWindow T.Production T.Probability T.Measure
        T.Time Regime where
  selectedSystem := framework.system
  selectedDynamics := framework.dynamics
  selectedPositiveWindow := framework.positiveStressWindow
  selectedNegativeWindow := framework.negativeStressWindow
  selectedPositiveProduction := framework.positiveProduction
  selectedNegativeProduction := framework.negativeProduction
  selectedMeanProduction := framework.meanProduction
  selectedPositiveProbability := framework.positiveProbability
  selectedNegativeProbability := framework.negativeProbability
  selectedProbabilityConstruction := framework.proposedMeasure
  selectedObservationTime := framework.finiteTime
  selectedLongTime := framework.longTime
  selectedRegime := .finiteSegment
  validAt := fun system regime =>
    system = framework.system ∧ regime = .finiteSegment ∧
      framework.validity.validAt system regime
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .finiteSegment ∧
      framework.manyParticleSystemAt system regime
  probabilityConstructionQualifiedAt := fun measure system regime =>
    measure = framework.proposedMeasure ∧ system = framework.system ∧
      regime = .finiteSegment ∧
        framework.proposedMeasureApplicabilityConjecturedAt
          framework.proposedMeasure system regime
  nonequilibriumStationaryAt := fun system dynamics regime =>
    system = framework.system ∧ dynamics = framework.dynamics ∧
      regime = .finiteSegment ∧
        framework.nonequilibriumStationaryStateAt system dynamics regime
  dissipativeAt := fun system dynamics regime =>
    system = framework.system ∧ dynamics = framework.dynamics ∧
      regime = .finiteSegment ∧
        framework.externallyShearedAt
            system framework.shearRate dynamics regime ∧
          framework.thermostatHoldsInternalEnergyFixedAt
              system dynamics regime ∧
            framework.phaseContractionRepresentsProductionAt
              framework.stabilityData framework.positiveProduction
                framework.positiveSegment system regime
  reversingSymmetryAt := fun dynamics system regime =>
    dynamics = framework.dynamics ∧ system = framework.system ∧
      regime = .finiteSegment ∧
        framework.fixedShearCombinedReversalPreservesDynamicsAt
          dynamics framework.shearRate system regime
  windowSelectedAt := fun window time system regime =>
    time = framework.finiteTime ∧ system = framework.system ∧
      regime = .finiteSegment ∧
        ((window = framework.positiveStressWindow ∧
            framework.stressWindowSelectsStressAt
              window framework.positiveStress time system regime) ∨
          (window = framework.negativeStressWindow ∧
            framework.stressWindowSelectsStressAt
              window framework.negativeStress time system regime))
  windowsReversalPairedAt :=
    fun positiveWindow negativeWindow dynamics system regime =>
      positiveWindow = framework.positiveStressWindow ∧
        negativeWindow = framework.negativeStressWindow ∧
          dynamics = framework.dynamics ∧ system = framework.system ∧
            regime = .finiteSegment ∧
              framework.fixedShearCombinedReversalPairsStressWindowsAt
                positiveWindow negativeWindow dynamics system regime
  productionsAssignedToWindowsAt :=
    fun positiveProduction negativeProduction positiveWindow negativeWindow
        system regime =>
      positiveProduction = framework.positiveProduction ∧
        negativeProduction = framework.negativeProduction ∧
          positiveWindow = framework.positiveStressWindow ∧
            negativeWindow = framework.negativeStressWindow ∧
              system = framework.system ∧ regime = .finiteSegment ∧
                framework.conditionalMeanProductionOnStressWindowAt
                    positiveProduction positiveWindow framework.finiteTime
                      system regime ∧
                  framework.conditionalMeanProductionOnStressWindowAt
                    negativeProduction negativeWindow framework.finiteTime
                      system regime
  productionValuesOppositeAt :=
    fun positiveProduction negativeProduction system regime =>
      system = framework.system ∧ regime = .finiteSegment ∧
        framework.productionValuesAreOppositeAt
          positiveProduction negativeProduction system regime
  meanProductionPositiveAt := fun production system regime =>
    production = framework.meanProduction ∧ system = framework.system ∧
      regime = .finiteSegment ∧
        framework.meanProductionPositiveAt
          production system .longSegment
  probabilityConstructionRepresentsWindowAt :=
    fun measure probability window system regime =>
      measure = framework.proposedMeasure ∧ system = framework.system ∧
        regime = .finiteSegment ∧
          framework.proposedMeasureAggregatesStressWindowProbabilityAt
            measure window probability system regime
  leadingLinearRatioCalculatedAt :=
    fun positiveProbability negativeProbability positiveProduction time system
        regime =>
      system = framework.system ∧ regime = .finiteSegment ∧
        framework.probabilityRatioCalculatedAt
          positiveProbability negativeProbability positiveProduction time
            system regime
  finiteNegativeProductionAdmissibleAt :=
    fun negativeProduction negativeWindow system regime =>
      negativeProduction = framework.negativeProduction ∧
        negativeWindow = framework.negativeStressWindow ∧
          system = framework.system ∧ regime = .finiteSegment ∧
        framework.negativeProductionObservedAt
          negativeProduction framework.negativeSegment system regime
  negativeWindowHasNegativeEntropyProductionAt :=
    fun negativeProduction negativeWindow system regime =>
      negativeProduction = framework.negativeProduction ∧
        negativeWindow = framework.negativeStressWindow ∧
          system = framework.system ∧ regime = .finiteSegment ∧
        framework.negativeProductionObservedAt
            negativeProduction framework.negativeSegment system regime ∧
          framework.conditionalMeanProductionOnStressWindowAt
            negativeProduction negativeWindow framework.finiteTime system
              regime
  negativeProbabilitySuppressedAtLongTimeAt :=
    fun negativeProbability time system regime =>
      system = framework.system ∧ regime = .finiteSegment ∧
        framework.negativeViolationProbabilitySuppressedWithTimeAt
          negativeProbability time system .longSegment
  longTimePositiveProductionDominatesAt := fun system regime =>
    system = framework.system ∧ regime = .finiteSegment ∧
      framework.asymptoticSecondLawRecoveredAt system .longSegment
  ratioScopeQualifiedAt := fun system regime =>
    system = framework.system ∧ regime = .finiteSegment ∧
      framework.directMeasureTestDifficultAt
          framework.proposedMeasure system .finiteSegment ∧
        framework.probabilityRatioIsIndirectMeasureTestAt
            framework.proposedMeasure framework.simulation system
              .longSegment ∧
          framework.finiteSegmentsRequireSamplingCompromiseAt
              system .finiteSegment ∧
            framework.extensionToOtherStatisticalSystemsExpectedAt
              framework.proposedMeasure system .longSegment

def selectedEntropyProductionFluctuationModel
    (framework : Framework T) :
    EntropyProductionFluctuationModel
      T.System T.Dynamics T.StressWindow T.Production T.Probability T.Measure
        T.Time Regime :=
  framework.selectedEntropyProductionFluctuationContext.selectedModel

theorem entropy_production_fluctuation_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedEntropyProductionFluctuationContext
      |>.SelectedFluctuationSemanticsAt
        framework.selectedEntropyProductionFluctuationModel :=
  rfl

theorem paper_inputs_make_shared_selected_fluctuation_setup
    (framework : Framework T)
    (setup : framework.SelectedFiniteSegmentFluctuationSetup) :
    framework.selectedEntropyProductionFluctuationContext
      |>.SelectedFluctuationSetupAt
        framework.selectedEntropyProductionFluctuationModel := by
  rcases setup with
    ⟨valid, manyParticle, conjectural, _equationOneFormula, stationary,
      sheared, thermostat, positiveContraction, fixedShearSymmetry,
      positiveWindowSelected, negativeWindowSelected, pairedWindows,
      positiveConditionalMean, negativeConditionalMean, oppositeProduction,
      positiveMean⟩
  exact
    ⟨framework.entropy_production_fluctuation_model_retains_paper_semantics,
      ⟨⟨rfl, rfl, valid⟩,
        ⟨rfl, rfl, manyParticle⟩,
        ⟨rfl, rfl, rfl, conjectural⟩,
        ⟨rfl, rfl, rfl, stationary⟩,
        ⟨rfl, rfl, rfl, sheared, thermostat, positiveContraction⟩,
        ⟨rfl, rfl, rfl, fixedShearSymmetry⟩,
        ⟨rfl, rfl, rfl, Or.inl ⟨rfl, positiveWindowSelected⟩⟩,
        ⟨rfl, rfl, rfl, Or.inr ⟨rfl, negativeWindowSelected⟩⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, pairedWindows⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, positiveConditionalMean,
          negativeConditionalMean⟩,
        ⟨rfl, rfl, oppositeProduction⟩,
        ⟨rfl, rfl, rfl, positiveMean⟩⟩⟩

/--
Theory/world interpretation is supplied only by the paper's explicit system
grounding. It does not assume the probability-ratio calculation.
-/
def selectedEntropyProductionFluctuationInterpretation
    (framework : Framework T) :
    EntropyProductionFluctuationInterpretation
      Theory World T.System T.Dynamics T.StressWindow T.Production T.Probability
        T.Measure T.Time Regime where
  theoryUsesFluctuationModel := fun theory model =>
    theory = .thermostattedShearStatistics ∧
      framework.theoryUsesSystem theory model.system
  fluctuationModelRepresentsWorld := fun model world =>
    world = .selectedShearingFluid ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .thermostattedShearStatistics ∧
      (framework.selectedEntropyProductionFluctuationContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedShearingFluid ∧
      (framework.selectedEntropyProductionFluctuationContext
        |>.SharedClaimHoldsAt model claim)

theorem ecm_routes_make_shared_fluctuation_route_applicable
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (pairing : framework.EstablishedFixedShearPair)
    (ratio : framework.EstablishedProbabilityRatio)
    (secondLaw : framework.EstablishedSecondLawAssessment)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedEntropyProductionFluctuationContext
      |>.FluctuationSymmetryRouteApplicableAt
        framework.selectedEntropyProductionFluctuationModel := by
  have selectedSetup :=
    framework.paper_inputs_make_shared_selected_fluctuation_setup
      (framework
        |>.established_routes_expose_selected_finite_segment_fluctuation_setup
          measure pairing ratio secondLaw)
  rcases measure with
    ⟨measureSetup, _measureProposal, _weights, _normalized, conjectural,
      _equationOneFormula⟩
  rcases measureSetup with
    ⟨valid, manyParticle, _positiveSelected, _stability⟩
  rcases pairing with
    ⟨pairSetup, _pairCalculation, _paired, _oppositeStress,
      _reversedLyapunov, positiveContraction, _negativeContraction⟩
  rcases pairSetup with
    ⟨_measureAgain, stationary, sheared, thermostat, _sllod,
      fixedShearAssessment, _negativeSelected⟩
  rcases fixedShearAssessment with
    ⟨_ordinaryPair, _mapsShear, _oppositeShear, _sameStress, _notSampled,
      fixedShearSymmetry⟩
  rcases ratio with
    ⟨ratioSetup, _ratioCalculation, pairedWindows, positiveConditionalMean,
      negativeConditionalMean, calculatedRatio, _equationEightFormula⟩
  rcases ratioSetup with
    ⟨_pairAgain, positiveWindowSelected, negativeWindowSelected,
      positiveProbability, negativeProbability, oppositeProduction⟩
  rcases secondLaw with
    ⟨secondLawSetup, _entropyInterpretation, _secondLawBridge,
      _longTimeEntropy, _finiteViolation, suppressed, recovered⟩
  rcases secondLawSetup with
    ⟨_ratioAgain, _numerical, positiveMean, negativeObserved⟩
  rcases scope with
    ⟨_scopeSetup, _scopeCalculation, directDifficult, indirectTest,
      samplingCompromise, expectedExtension⟩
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
        ⟨rfl, rfl, directDifficult, indirectTest, samplingCompromise,
          expectedExtension⟩⟩
  have finiteBridge :
      framework.selectedEntropyProductionFluctuationContext
        |>.FiniteNegativeProductionBridgeAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup _ratio
    exact
      ⟨⟨rfl, rfl, rfl, rfl, negativeObserved⟩,
        ⟨rfl, rfl, rfl, rfl, negativeObserved, negativeConditionalMean⟩⟩
  have asymptoticCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.AsymptoticSuppressionCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup _ratio
    exact
      ⟨⟨rfl, rfl, suppressed⟩,
        ⟨rfl, rfl, recovered⟩⟩
  exact
    framework.selectedEntropyProductionFluctuationContext
      |>.setup_and_calculations_make_fluctuation_route_applicable
        selectedSetup.1 selectedSetup.2 probabilityCalculation
          ratioCalculation finiteBridge asymptoticCalculation

/--
The source-shaped finite-segment weight calculation supplies the ratio without
assuming an established ratio, second-law assessment, or later asymptotic
output. Fixed-shear reversal alone remains insufficient for equation (8).
-/
theorem ecm_source_inputs_make_shared_qualified_ratio_route_applicable
    (framework : Framework T)
    (sourceSetup : framework.FiniteSegmentWeightRatioSourceSetup)
    (sourceCalculation : framework.FiniteSegmentWeightRatioSourceCalculation)
    (directDifficult :
      framework.directMeasureTestDifficultAt
        framework.proposedMeasure framework.system .finiteSegment)
    (indirectTest :
      framework.probabilityRatioIsIndirectMeasureTestAt
        framework.proposedMeasure framework.simulation framework.system
          .longSegment)
    (samplingCompromise :
      framework.finiteSegmentsRequireSamplingCompromiseAt
        framework.system .finiteSegment)
    (expectedExtension :
      framework.extensionToOtherStatisticalSystemsExpectedAt
        framework.proposedMeasure framework.system .longSegment) :
    framework.selectedEntropyProductionFluctuationContext
      |>.QualifiedFluctuationRatioRouteApplicableAt
        framework.selectedEntropyProductionFluctuationModel := by
  have selectedSetup :=
    framework.paper_inputs_make_shared_selected_fluctuation_setup
      sourceSetup.1
  have probabilityCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.ProbabilityRepresentationCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, sourceSetup.2.1⟩,
        ⟨rfl, rfl, rfl, sourceSetup.2.2⟩⟩
  have sharedRatioCalculation :
      framework.selectedEntropyProductionFluctuationContext
        |>.LeadingProbabilityRatioCalculationAt
          framework.selectedEntropyProductionFluctuationModel := by
    intro _setup _positiveProbability _negativeProbability
    exact ⟨rfl, rfl, (sourceCalculation sourceSetup).1⟩
  have qualifiedScope :
      framework.selectedEntropyProductionFluctuationModel
        |>.ratioScopeQualifiedAt
          framework.selectedEntropyProductionFluctuationModel.system
            framework.selectedEntropyProductionFluctuationModel.regime :=
    ⟨rfl, rfl, directDifficult, indirectTest, samplingCompromise,
      expectedExtension⟩
  exact
    ⟨selectedSetup.1, selectedSetup.2, probabilityCalculation,
      sharedRatioCalculation, qualifiedScope⟩

theorem ecm_probability_weight_calculation_realizes_structural_ratio_explanation
    (framework : Framework T)
    (setup : framework.SelectedFiniteSegmentFluctuationSetup)
    (ratioSetup : framework.ProbabilityRatioSetup)
    (ratioCalculation : framework.ProbabilityRatioCalculation)
    (directDifficult :
      framework.directMeasureTestDifficultAt
        framework.proposedMeasure framework.system .finiteSegment)
    (indirectTest :
      framework.probabilityRatioIsIndirectMeasureTestAt
        framework.proposedMeasure framework.simulation framework.system
          .longSegment)
    (samplingCompromise :
      framework.finiteSegmentsRequireSamplingCompromiseAt
        framework.system .finiteSegment)
    (expectedExtension :
      framework.extensionToOtherStatisticalSystemsExpectedAt
        framework.proposedMeasure framework.system .longSegment) :
    framework.selectedEntropyProductionFluctuationContext
      |>.RouteStructuralLeadingProbabilityRatioExplanationAt
        framework.selectedEntropyProductionFluctuationModel := by
  have selectedSetup :=
    framework.paper_inputs_make_shared_selected_fluctuation_setup setup
  have ratioSetupForCalculation := ratioSetup
  rcases ratioSetup with
    ⟨_pairing, _positiveWindowSelected, _negativeWindowSelected,
      positiveProbability, negativeProbability, _oppositeProduction⟩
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
    rcases framework.proposed_measure_and_reversal_pair_yield_probability_ratio
        ratioSetupForCalculation ratioCalculation with
      ⟨_ratioSetup, _calculation, _pairedWindows, _positiveConditionalMean, _negativeConditionalMean,
        calculatedRatio, _equationEightFormula, _aggregation⟩
    exact ⟨rfl, rfl, calculatedRatio⟩
  have qualifiedScope :
      framework.selectedEntropyProductionFluctuationModel
        |>.ratioScopeQualifiedAt
          framework.selectedEntropyProductionFluctuationModel.system
            framework.selectedEntropyProductionFluctuationModel.regime :=
    ⟨rfl, rfl, directDifficult, indirectTest, samplingCompromise,
      expectedExtension⟩
  apply
    framework.selectedEntropyProductionFluctuationContext
      |>.qualified_fluctuation_ratio_route_realizes_structural_probability_ratio_explanation
  exact
    ⟨selectedSetup.1, selectedSetup.2, probabilityCalculation,
      sharedRatioCalculation, qualifiedScope⟩

/--
ECM's proposed finite-segment measure, fixed-shear aggregation, equation-(8)
calculation, and explicit scope qualifications realize a source-sensitive
explanation distinct from Gallavotti-Cohen's SRB derivation.
-/
theorem
    ecm_probability_weight_calculation_realizes_source_structural_ratio_explanation
    (framework : Framework T)
    (setup : framework.SelectedFiniteSegmentFluctuationSetup)
    (ratioSetup : framework.ProbabilityRatioSetup)
    (ratioCalculation : framework.ProbabilityRatioCalculation)
    (directDifficult :
      framework.directMeasureTestDifficultAt
        framework.proposedMeasure framework.system .finiteSegment)
    (indirectTest :
      framework.probabilityRatioIsIndirectMeasureTestAt
        framework.proposedMeasure framework.simulation framework.system
          .longSegment)
    (samplingCompromise :
      framework.finiteSegmentsRequireSamplingCompromiseAt
        framework.system .finiteSegment)
    (expectedExtension :
      framework.extensionToOtherStatisticalSystemsExpectedAt
        framework.proposedMeasure framework.system .longSegment) :
    framework.selectedEntropyProductionFluctuationContext
      |>.RouteSourceStructuralLeadingProbabilityRatioExplanationAt
        framework.selectedEntropyProductionFluctuationModel
          .finiteSegmentNaturalWeightFixedShearAggregation
            framework.ECMLeadingProbabilityRatioDerivationObtains := by
  have source :=
    framework
      |>.probability_ratio_inputs_realize_finite_segment_weight_ratio_source
        setup ratioSetup ratioCalculation
  have route :=
    framework.ecm_source_inputs_make_shared_qualified_ratio_route_applicable
      source.1 source.2 directDifficult indirectTest samplingCompromise
        expectedExtension
  exact
    framework.selectedEntropyProductionFluctuationContext
      |>.source_derivation_and_qualified_route_realize_source_structural_probability_ratio_explanation
        .finiteSegmentNaturalWeightFixedShearAggregation
          framework.ECMLeadingProbabilityRatioDerivationObtains
            ⟨source.1, source.2, directDifficult, indirectTest,
              samplingCompromise, expectedExtension⟩ route

theorem ecm_routes_establish_shared_entropy_production_fluctuation_symmetry
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (pairing : framework.EstablishedFixedShearPair)
    (ratio : framework.EstablishedProbabilityRatio)
    (secondLaw : framework.EstablishedSecondLawAssessment)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedEntropyProductionFluctuationContext
      |>.EstablishedEntropyProductionFluctuationSymmetryAt
        framework.selectedEntropyProductionFluctuationModel :=
  framework.selectedEntropyProductionFluctuationContext
    |>.applicable_route_establishes_entropy_production_fluctuation_symmetry
      (framework.ecm_routes_make_shared_fluctuation_route_applicable
        measure pairing ratio secondLaw scope)

/--
The paper's proposed finite-segment measure selects a dissipative shearing
state with a represented fixed-shear reversal pair and qualified long-time
positive-production preference. The ordinary reversal changes the shear, so
this result does not identify the fixed-shear partner with bare time reversal.
-/
theorem ecm_routes_establish_selected_reversible_temporal_asymmetry
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (pairing : framework.EstablishedFixedShearPair)
    (ratio : framework.EstablishedProbabilityRatio)
    (secondLaw : framework.EstablishedSecondLawAssessment)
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
      (framework.ecm_routes_establish_shared_entropy_production_fluctuation_symmetry
        measure pairing ratio secondLaw scope)

/--
Journal pp. 2401-2403 supply one inhabited shared route: the proposed
finite-segment construction, fixed-shear paired stress windows, equation (8) ratio,
finite negative-production tail, and asymptotic suppression all occur at the
same selected shearing system. This projection does not promote the proposed
measure or the indirect numerical comparison to an exact finite-time theorem.
-/
theorem
    ecm_routes_exhibit_nonvacuous_shared_entropy_production_fluctuation_symmetry
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (pairing : framework.EstablishedFixedShearPair)
    (ratio : framework.EstablishedProbabilityRatio)
    (secondLaw : framework.EstablishedSecondLawAssessment)
    (scope : framework.EstablishedScopeAssessment) :
    framework.selectedEntropyProductionFluctuationModel
      |>.NonvacuousEntropyProductionFluctuationSymmetryAt :=
  framework.selectedEntropyProductionFluctuationContext
    |>.established_fluctuation_exhibits_nonvacuous_entropy_production_fluctuation_symmetry
      (framework.ecm_routes_establish_shared_entropy_production_fluctuation_symmetry
        measure pairing ratio secondLaw scope)

theorem fluctuation_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup : framework.SelectedFiniteSegmentFluctuationSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedEntropyProductionFluctuationContext
      |>.TheoryModelGroundingAt
        framework.selectedEntropyProductionFluctuationInterpretation
          .thermostattedShearStatistics .selectedShearingFluid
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

theorem ecm_routes_establish_grounded_shared_fluctuation_symmetry
    (framework : Framework T)
    (measure : framework.EstablishedSegmentMeasureProposal)
    (pairing : framework.EstablishedFixedShearPair)
    (ratio : framework.EstablishedProbabilityRatio)
    (secondLaw : framework.EstablishedSecondLawAssessment)
    (scope : framework.EstablishedScopeAssessment)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedEntropyProductionFluctuationContext
      |>.TheoryModelGroundedEntropyProductionFluctuationSymmetryAt
        framework.selectedEntropyProductionFluctuationInterpretation
          .thermostattedShearStatistics .selectedShearingFluid
            framework.selectedEntropyProductionFluctuationModel := by
  apply
    framework.selectedEntropyProductionFluctuationContext
      |>.established_symmetry_and_grounding_establish_grounded_result
        framework.selectedEntropyProductionFluctuationInterpretation
  · exact
      framework.ecm_routes_establish_shared_entropy_production_fluctuation_symmetry
        measure pairing ratio secondLaw scope
  · exact
      framework.fluctuation_model_inputs_establish_theory_model_grounding
        (framework
          |>.established_routes_expose_selected_finite_segment_fluctuation_setup
            measure pairing ratio secondLaw)
          grounding

theorem grounded_ecm_fluctuation_symmetry_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedEntropyProductionFluctuationContext
        |>.TheoryModelGroundedEntropyProductionFluctuationSymmetryAt
          framework.selectedEntropyProductionFluctuationInterpretation
            .thermostattedShearStatistics .selectedShearingFluid
              framework.selectedEntropyProductionFluctuationModel) :
    forall claim : EntropyProductionFluctuationClaim,
      ((framework.selectedEntropyProductionFluctuationContext
        |>.toTheoryModelContext
          framework.selectedEntropyProductionFluctuationInterpretation)
        |>.theoryEntails
          (EntropyProductionFluctuationContext.fluctuationTheoryAt
            Theory.thermostattedShearStatistics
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

inductive CandidateSegment where
  | forward
  | reversed
deriving DecidableEq

def normalizedOneSegmentMeasure : FiniteSegmentMeasureFormulaReadout where
  segmentCount := 1
  selectedSegmentIndex := ⟨0, by decide⟩
  segmentDurationValue := 1
  expandingEigenvalueProductValueAt := fun _segment => 1
  positiveLocalLyapunovSumValueAt := fun _segment => 0
  selectedSegmentWeightValue := 1

def unpairedCandidateShearRate : CandidateSegment -> Real :=
  fun _segment => 1

def unpairedCandidateStress : CandidateSegment -> Real :=
  fun _segment => 1

def FixedShearOppositeStressCandidateExists : Prop :=
  ∃ candidate : CandidateSegment,
    unpairedCandidateShearRate candidate =
        unpairedCandidateShearRate .forward ∧
      unpairedCandidateStress candidate =
        -unpairedCandidateStress .forward

theorem proposed_measure_does_not_supply_reversal_pair :
    normalizedOneSegmentMeasure.SourceFormulaAt ∧
      ¬FixedShearOppositeStressCandidateExists := by
  constructor
  · simp [FiniteSegmentMeasureFormulaReadout.SourceFormulaAt,
      FiniteSegmentMeasureFormulaReadout.FormulaDomainAt,
      FiniteSegmentMeasureFormulaReadout.StabilityExponentialIdentityAt,
      FiniteSegmentMeasureFormulaReadout.EquationOneAt,
      normalizedOneSegmentMeasure]
  · rintro ⟨candidate, _sameShear, oppositeStress⟩
    cases candidate <;>
      norm_num [unpairedCandidateStress] at oppositeStress

structure ReducedFixedShearReversalModel where
  shearRate : Real
  ordinaryReversedShearRate : Real
  combinedReversedShearRate : Real
  forwardStress : Real
  ordinaryReversedStress : Real
  combinedReversedStress : Real

def realizesOrdinaryTimeReverse
    (model : ReducedFixedShearReversalModel) : Prop :=
  model.shearRate ≠ 0 ∧
    model.ordinaryReversedShearRate = -model.shearRate ∧
      model.forwardStress ≠ 0 ∧
        model.ordinaryReversedStress = model.forwardStress

def realizesFixedShearOppositeStressPartner
    (model : ReducedFixedShearReversalModel)
    (partnerShearRate partnerStress : Real) : Prop :=
  partnerShearRate = model.shearRate ∧
    partnerStress = -model.forwardStress

def finiteFixedShearReversalModel : ReducedFixedShearReversalModel :=
  {
    shearRate := 1
    ordinaryReversedShearRate := -1
    combinedReversedShearRate := 1
    forwardStress := 1
    ordinaryReversedStress := 1
    combinedReversedStress := -1
  }

theorem ordinary_time_reverse_does_not_supply_fixed_shear_opposite_stress_pair :
    realizesOrdinaryTimeReverse finiteFixedShearReversalModel ∧
      realizesFixedShearOppositeStressPartner finiteFixedShearReversalModel
        finiteFixedShearReversalModel.combinedReversedShearRate
          finiteFixedShearReversalModel.combinedReversedStress ∧
        ¬realizesFixedShearOppositeStressPartner finiteFixedShearReversalModel
          finiteFixedShearReversalModel.ordinaryReversedShearRate
            finiteFixedShearReversalModel.ordinaryReversedStress := by
  norm_num [realizesOrdinaryTimeReverse,
    realizesFixedShearOppositeStressPartner, finiteFixedShearReversalModel]

structure ReducedStressEntropyModel where
  shearRate : Real
  volume : Real
  kineticDenominator : Real
  forwardStress : Real
  reversedStress : Real
  forwardThermostatMultiplier : Real
  reversedThermostatMultiplier : Real

def realizesOppositeStressPair (model : ReducedStressEntropyModel) : Prop :=
  model.shearRate ≠ 0 ∧
    0 < model.volume ∧
      0 < model.kineticDenominator ∧
        model.forwardStress ≠ 0 ∧
          model.reversedStress = -model.forwardStress

def realizesThermostatEntropyRelation
    (model : ReducedStressEntropyModel) : Prop :=
  model.forwardThermostatMultiplier =
      -model.forwardStress * model.volume * model.shearRate /
        model.kineticDenominator ∧
    model.reversedThermostatMultiplier =
      -model.reversedStress * model.volume * model.shearRate /
        model.kineticDenominator

def oppositeStressWithoutEntropyRelation : ReducedStressEntropyModel where
  shearRate := 1
  volume := 1
  kineticDenominator := 1
  forwardStress := 1
  reversedStress := -1
  forwardThermostatMultiplier := 0
  reversedThermostatMultiplier := 0

theorem opposite_stress_pair_does_not_supply_entropy_interpretation :
    realizesOppositeStressPair oppositeStressWithoutEntropyRelation ∧
      ¬realizesThermostatEntropyRelation
        oppositeStressWithoutEntropyRelation := by
  norm_num [realizesOppositeStressPair, realizesThermostatEntropyRelation,
    oppositeStressWithoutEntropyRelation]

def finiteProductionFluctuationModel :
    ProductionFluctuationContext CandidateSegment Real Unit Unit where
  reverseTrajectory
    | .forward => .reversed
    | .reversed => .forward
  forwardAdmissible := fun _segmentFamily segment => segment = .forward
  reverseAdmissible := fun _segmentFamily segment => segment = .reversed
  production
    | .forward => 1
    | .reversed => -1
  oppositeProduction := fun forward reverse => reverse = -forward
  nonnegativeProduction := fun production => 0 <= production
  negativeProduction := fun production => production < 0
  forwardReverseRelated := fun _segmentFamily positive negative =>
    positive = .forward ∧ negative = .reversed
  forwardEnsemble := fun _segmentFamily => ()
  member := fun _segment _ensemble => True
  ensembleProductionNonnegative := fun _ensemble => (0 : Real) ≤ 1

theorem finite_negative_production_does_not_refute_asymptotic_second_law :
    finiteProductionFluctuationModel.ForwardReverseProductionPairing () ∧
      finiteProductionFluctuationModel.ContainsNegativeFluctuation () ∧
        finiteProductionFluctuationModel.EnsembleSecondLaw () ∧
          ¬finiteProductionFluctuationModel.PathwiseSecondLaw () := by
  refine ⟨?_, ?_, by
    norm_num [ProductionFluctuationContext.EnsembleSecondLaw,
      finiteProductionFluctuationModel], ?_⟩
  · intro segment admissible
    cases segment <;>
      simp_all [finiteProductionFluctuationModel]
  · exact ⟨.reversed, trivial, by norm_num [finiteProductionFluctuationModel]⟩
  · intro pathwise
    have impossible := pathwise .reversed trivial
    norm_num [finiteProductionFluctuationModel] at impossible

structure ReducedSlopeEvidenceModel where
  fittedSlope : Real
  predictedSlope : Real
  tolerance : Real
  proposedSegmentMeasure : FiniteSegmentMeasureFormulaReadout
  directlyObservedSelectedWeight : Real
  directObservationTolerance : Real

def realizesFittedSlopeAgreement (model : ReducedSlopeEvidenceModel) : Prop :=
  0 <= model.tolerance ∧
    |model.fittedSlope - model.predictedSlope| <= model.tolerance

def realizesAdmissibleDirectWeightObservation
    (model : ReducedSlopeEvidenceModel) : Prop :=
  0 < model.directlyObservedSelectedWeight ∧
    model.directlyObservedSelectedWeight < 1 ∧
      0 ≤ model.directObservationTolerance

def directlyEstablishesProposedMeasure
    (model : ReducedSlopeEvidenceModel) : Prop :=
  model.proposedSegmentMeasure.SourceFormulaAt ∧
    realizesAdmissibleDirectWeightObservation model ∧
      |model.directlyObservedSelectedWeight -
        model.proposedSegmentMeasure.selectedSegmentWeightValue| ≤
          model.directObservationTolerance

noncomputable def normalizedTwoSegmentMeasure :
    FiniteSegmentMeasureFormulaReadout where
  segmentCount := 2
  selectedSegmentIndex := ⟨0, by decide⟩
  segmentDurationValue := 1
  expandingEigenvalueProductValueAt := fun _segment => 1
  positiveLocalLyapunovSumValueAt := fun _segment => 0
  selectedSegmentWeightValue := 1 / 2

noncomputable def indirectSlopeAgreementModel : ReducedSlopeEvidenceModel where
  fittedSlope := 1
  predictedSlope := 1
  tolerance := 0
  proposedSegmentMeasure := normalizedTwoSegmentMeasure
  directlyObservedSelectedWeight := 1 / 3
  directObservationTolerance := 0

theorem fitted_slope_agreement_does_not_prove_proposed_measure :
    realizesFittedSlopeAgreement indirectSlopeAgreementModel ∧
      indirectSlopeAgreementModel.proposedSegmentMeasure.SourceFormulaAt ∧
        realizesAdmissibleDirectWeightObservation indirectSlopeAgreementModel ∧
          ¬directlyEstablishesProposedMeasure indirectSlopeAgreementModel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [realizesFittedSlopeAgreement, indirectSlopeAgreementModel]
  · change normalizedTwoSegmentMeasure.SourceFormulaAt
    refine ⟨?_, ?_, ?_⟩
    · simp [FiniteSegmentMeasureFormulaReadout.FormulaDomainAt,
        normalizedTwoSegmentMeasure]
    · simp [FiniteSegmentMeasureFormulaReadout.StabilityExponentialIdentityAt,
        normalizedTwoSegmentMeasure]
    · constructor
      · have expected :
            (1 / 2 : Real) =
              (1 : Real)⁻¹ / (∑ _index : Fin 2, (1 : Real)⁻¹) := by
          simp
        simpa only [normalizedTwoSegmentMeasure] using expected
      · have expected :
            (1 / 2 : Real) =
              Real.exp 0 / (∑ _index : Fin 2, Real.exp 0) := by
          simp
        simpa only [normalizedTwoSegmentMeasure, zero_mul, neg_zero] using
          expected
  · norm_num [realizesAdmissibleDirectWeightObservation,
      indirectSlopeAgreementModel]
  · intro direct
    have weightAgreement := direct.2.2
    norm_num [indirectSlopeAgreementModel, normalizedTwoSegmentMeasure]
      at weightAgreement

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

end PhysicsLogic.Papers.EvansCohenMorriss1993
