import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Paradigm.ResponseCausality
import PhysicsLogic.Framework.ResonantTransitionSpectroscopy
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Ramsey 1950

This module parses Norman Ramsey's *A Molecular Beam Resonance Method with
Separated Oscillating Fields*. It keeps the two pulse regions, fixed-field
phase evolution, two-state calculation, velocity averaging, approximation
regimes, spin-one-half and higher-spin magnetic specialization, potassium
comparison, and qualified advantages logically distinct.

The closed two-state source Hamiltonian and its rotating-frame solution are
explicit complex matrices. Lean checks the three-stage amplitude composition,
the all-speed probability, the normalized continuous beam integral, and both
harmonic reductions. Physical identification, numerical integral evaluations,
approximation error estimates, width calculations, and experimental comparisons
remain explicit proposition-valued paper-local inputs. The final harmonic
literally printed in equation (18) is not silently identified with the one
derived from equation (15).

The source-sensitive shared adapter retains the pulse/free/pulse evolution,
velocity-dependent interference, beam average, interpolation, line-shape
selection, no-drive-region application, and implemented access as Ramsey's
distinct derivation. It does not consume the complete paper conclusion.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Ramsey1950

-- Keep closed numeral proofs independent of diagnostic declaration ordering.
private theorem sourceNumeralThree : Nat.AtLeastTwo 3 := inferInstance
private theorem sourceNumeralFour : Nat.AtLeastTwo 4 := inferInstance
private theorem sourceNumeralFive : Nat.AtLeastTwo 5 := inferInstance
private theorem sourceNumeralSeven : Nat.AtLeastTwo 7 := inferInstance
private theorem sourceNumeralTen : Nat.AtLeastTwo 10 := inferInstance
private theorem sourceNumeralTwelve : Nat.AtLeastTwo 12 := inferInstance
private theorem sourceNumeralHundred : Nat.AtLeastTwo 100 := inferInstance
attribute [local instance] sourceNumeralThree sourceNumeralFour sourceNumeralFive
  sourceNumeralSeven sourceNumeralTen sourceNumeralTwelve sourceNumeralHundred

open PhysicsLogic.Philosophy.Observability
open PhysicsLogic.Paradigm.ResponseCausality
open PhysicsLogic.Framework

universe
  uSystem uState uSpin uRegion uField uDuration uFrequency uVelocity uDistribution
  uLength uProbability uCurve uWidth uStrength uObservation uQuantity uProcedure
  uApparatus uAgent uRegime

structure RamseyTypes where
  System : Type uSystem
  State : Type uState
  Spin : Type uSpin
  Region : Type uRegion
  Field : Type uField
  Duration : Type uDuration
  Frequency : Type uFrequency
  Velocity : Type uVelocity
  Distribution : Type uDistribution
  Length : Type uLength
  Probability : Type uProbability
  Curve : Type uCurve
  Width : Type uWidth
  Strength : Type uStrength
  Observation : Type uObservation
  Quantity : Type uQuantity
  Procedure : Type uProcedure
  Apparatus : Type uApparatus
  Agent : Type uAgent
  Regime : Type uRegime

inductive RamseySpectroscopyTheory where
  | separatedOscillatingFieldTheory
deriving DecidableEq, Repr

inductive RamseySpectroscopyWorld where
  | potassiumSeparatedFieldApparatus
deriving DecidableEq, Repr

/-- The paper-local source of Ramsey's selected spectroscopy extraction. -/
inductive RamseyResonantSpectroscopyDerivation where
  | separatedPulseFreePulseInterferenceAndVelocityAveragedFringe
deriving DecidableEq, Repr

/-- Ramsey's positive-speed molecular-beam distribution and selected
velocity-resolved transition probability; integration remains imported. -/
structure MolecularBeamVelocityAverageReadout where
  mostProbableSpeedValue : Real
  selectedVelocityValue : Real
  pulseRegionLengthValue : Real
  freeRegionLengthValue : Real
  selectedPulseDurationValue : Real
  selectedFreeDurationValue : Real
  selectedTransitionProbabilityValue : Real
  velocityResolvedTransitionProbabilityAt : Real -> Real
  weightedIntegralValueAt : (Real -> Real) -> Real
  averagedTransitionProbabilityValue : Real

namespace MolecularBeamVelocityAverageReadout

/-- Original equation (14): the normalized molecular-beam speed weight
`2 y^3 exp(-y^2)` on dimensionless speeds `y > 0`. -/
noncomputable def molecularBeamWeightAt (dimensionlessSpeed : Real) : Real :=
  2 * dimensionlessSpeed ^ 3 * Real.exp (-(dimensionlessSpeed ^ 2))

theorem positive_speed_has_positive_molecular_beam_weight
    (dimensionlessSpeed : Real) (positive : 0 < dimensionlessSpeed) :
    0 < molecularBeamWeightAt dimensionlessSpeed := by
  unfold molecularBeamWeightAt
  exact
    mul_pos
      (mul_pos (by norm_num) (pow_pos positive 3))
      (Real.exp_pos _)

open MeasureTheory Set Filter
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The original molecular-beam integrals have positive dimensionless speed. -/
abbrev speedMeasure : Measure Real := volume.restrict (Ioi 0)

/-- The ordinary real integral, including Lean's explicit totalization for
nonintegrable functions. Order and additivity are only used with integrability. -/
def sourceIntegral (integrand : Real -> Real) : Real :=
  ∫ y in Ioi (0 : Real), integrand y

def sourceAverage (response : Real -> Real) : Real :=
  sourceIntegral (fun y => molecularBeamWeightAt y * response y)

theorem beam_weight_is_integrable : Integrable molecularBeamWeightAt speedMeasure := by
  have gaussian := integrableOn_rpow_mul_exp_neg_rpow
    (p := (2 : Real)) (s := (3 : Real)) (by norm_num) (by norm_num)
  have scaled := gaussian.const_mul 2
  change Integrable (fun y : Real => 2 * y ^ 3 * Real.exp (-(y ^ 2)))
    (volume.restrict (Ioi 0))
  simpa [Real.rpow_natCast, mul_assoc] using scaled

theorem beam_weight_has_integral_one : sourceIntegral molecularBeamWeightAt = 1 := by
  have gaussian := integral_rpow_mul_exp_neg_rpow
    (p := (2 : Real)) (q := (3 : Real)) (by norm_num) (by norm_num)
  have gammaTwo : Real.Gamma 2 = 1 := by
    norm_num
  have value : (∫ y in Ioi (0 : Real), y ^ 3 * Real.exp (-(y ^ 2))) = 1 / 2 := by
    norm_num [Real.rpow_natCast, gammaTwo] at gaussian
    exact gaussian
  unfold sourceIntegral
  simp only [MolecularBeamVelocityAverageReadout.molecularBeamWeightAt, mul_assoc,
    integral_const_mul, value]
  norm_num

theorem beam_weight_measurable : Measurable molecularBeamWeightAt := by
  unfold molecularBeamWeightAt
  fun_prop

theorem integrable_weighted_bounded_response
    (response : Real -> Real) (measurable : Measurable response)
    (bound : Real) (bounded : ∀ y : Real, 0 < y -> |response y| ≤ bound) :
    Integrable (fun y => molecularBeamWeightAt y * response y) speedMeasure := by
  apply (beam_weight_is_integrable.mul_const bound).mono'
    (beam_weight_measurable.mul measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
  have weightPositive :=
    MolecularBeamVelocityAverageReadout.positive_speed_has_positive_molecular_beam_weight y positive
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos weightPositive]
  exact mul_le_mul_of_nonneg_left (bounded y positive) (le_of_lt weightPositive)

theorem integral_eq_on_positive_support
    (first second : Real -> Real) (equal : ∀ y : Real, 0 < y -> first y = second y) :
    sourceIntegral first = sourceIntegral second :=
  setIntegral_congr_fun measurableSet_Ioi equal

theorem source_average_of_constant (value : Real) : sourceAverage (fun _ => value) = value := by
  unfold sourceAverage sourceIntegral
  rw [integral_mul_const]
  change sourceIntegral molecularBeamWeightAt * value = value
  rw [beam_weight_has_integral_one, one_mul]

theorem source_average_admissible_of_integrable
    (response : Real -> Real)
    (integrable : Integrable (fun y => molecularBeamWeightAt y * response y) speedMeasure)
    (probability : ∀ y : Real, 0 < y -> 0 ≤ response y ∧ response y ≤ 1) :
    0 ≤ sourceAverage response ∧ sourceAverage response ≤ 1 := by
  have pointwiseLower : ∀ᵐ y ∂speedMeasure, 0 ≤ molecularBeamWeightAt y * response y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
    exact mul_nonneg (le_of_lt
      (MolecularBeamVelocityAverageReadout.positive_speed_has_positive_molecular_beam_weight
        y positive)) (probability y positive).1
  have pointwiseUpper : ∀ᵐ y ∂speedMeasure, molecularBeamWeightAt y * response y ≤ molecularBeamWeightAt y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
    exact mul_le_of_le_one_right (le_of_lt
      (MolecularBeamVelocityAverageReadout.positive_speed_has_positive_molecular_beam_weight
        y positive)) (probability y positive).2
  refine ⟨integral_nonneg_of_ae pointwiseLower, ?_⟩
  change (∫ y, molecularBeamWeightAt y * response y ∂speedMeasure) ≤ 1
  rw [← beam_weight_has_integral_one]
  exact integral_mono_ae integrable beam_weight_is_integrable pointwiseUpper

theorem source_average_admissible
    (response : Real -> Real) (measurable : Measurable response)
    (probability : ∀ y : Real, 0 < y -> 0 ≤ response y ∧ response y ≤ 1) :
    0 ≤ sourceAverage response ∧ sourceAverage response ≤ 1 :=
  source_average_admissible_of_integrable response
    (integrable_weighted_bounded_response response measurable 1
      (fun y positive => by
        rw [abs_of_nonneg (probability y positive).1]
        exact (probability y positive).2)) probability

theorem source_average_add (first second : Real -> Real)
    (firstIntegrable : Integrable (fun y => molecularBeamWeightAt y * first y) speedMeasure)
    (secondIntegrable : Integrable (fun y => molecularBeamWeightAt y * second y) speedMeasure) :
    sourceAverage (fun y => first y + second y) = sourceAverage first + sourceAverage second := by
  simp only [sourceAverage, sourceIntegral, mul_add]
  exact integral_add firstIntegrable secondIntegrable

theorem source_average_const_mul (value : Real) (response : Real -> Real) :
    sourceAverage (fun y => value * response y) = value * sourceAverage response := by
  simp only [sourceAverage, sourceIntegral, mul_left_comm (molecularBeamWeightAt _) value,
    integral_const_mul]

theorem source_average_sub (first second : Real -> Real)
    (firstIntegrable : Integrable (fun y => molecularBeamWeightAt y * first y) speedMeasure)
    (secondIntegrable : Integrable (fun y => molecularBeamWeightAt y * second y) speedMeasure) :
    sourceAverage (fun y => first y - second y) = sourceAverage first - sourceAverage second := by
  simp only [sourceAverage, sourceIntegral, mul_sub]
  exact integral_sub firstIntegrable secondIntegrable

theorem source_average_congr_on_positive_support
    (first second : Real -> Real) (equal : ∀ y : Real, 0 < y -> first y = second y) :
    sourceAverage first = sourceAverage second := by
  apply integral_eq_on_positive_support
  intro y positive
  rw [equal y positive]

theorem source_average_abs_le_average_envelope
    (response envelope : Real -> Real)
    (integrable : Integrable (fun y => molecularBeamWeightAt y * response y) speedMeasure)
    (envelopeIntegrable : Integrable
      (fun y => molecularBeamWeightAt y * envelope y) speedMeasure)
    (bounded : ∀ y : Real, 0 < y -> |response y| ≤ envelope y) :
    |sourceAverage response| ≤ sourceAverage envelope := by
  have normBound : ∀ᵐ y ∂speedMeasure,
      ‖molecularBeamWeightAt y * response y‖ ≤ molecularBeamWeightAt y * envelope y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
    have positiveWeight := positive_speed_has_positive_molecular_beam_weight y positive
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos positiveWeight]
    exact mul_le_mul_of_nonneg_left (bounded y positive) (le_of_lt positiveWeight)
  calc
    _ = ‖∫ y, molecularBeamWeightAt y * response y ∂speedMeasure‖ := Real.norm_eq_abs _ |>.symm
    _ ≤ ∫ y, ‖molecularBeamWeightAt y * response y‖ ∂speedMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae integrable.norm envelopeIntegrable normBound

theorem source_average_difference_le_integrated_error
    (first second envelope : Real -> Real) (error : Real)
    (firstIntegrable : Integrable (fun y => molecularBeamWeightAt y * first y) speedMeasure)
    (secondIntegrable : Integrable (fun y => molecularBeamWeightAt y * second y) speedMeasure)
    (envelopeIntegrable : Integrable
      (fun y => molecularBeamWeightAt y * envelope y) speedMeasure)
    (pointwise : ∀ y : Real, 0 < y -> |first y - second y| ≤ envelope y)
    (integrated : sourceAverage envelope ≤ error) :
    |sourceAverage first - sourceAverage second| ≤ error := by
  rw [← source_average_sub _ _ firstIntegrable secondIntegrable]
  apply (source_average_abs_le_average_envelope _ envelope ?_ envelopeIntegrable pointwise).trans
    integrated
  simpa only [mul_sub] using firstIntegrable.sub secondIntegrable

/-- Ramsey's equation (16), with its unnormalized weight and hence `I(0)=1/2`. -/
def cosineIntegral (phaseScale : Real) : Real :=
  sourceAverage (fun y => Real.cos (phaseScale / y)) / 2

theorem cosine_integral_is_equation_sixteen (phaseScale : Real) :
    cosineIntegral phaseScale =
      sourceIntegral (fun y => Real.exp (-(y ^ 2)) * y ^ 3 * Real.cos (phaseScale / y)) := by
  have integrand : (fun y : Real => molecularBeamWeightAt y * Real.cos (phaseScale / y)) =
      fun y => 2 * (Real.exp (-(y ^ 2)) * y ^ 3 * Real.cos (phaseScale / y)) := by
    funext y
    unfold molecularBeamWeightAt
    ring
  unfold cosineIntegral sourceAverage sourceIntegral
  rw [integrand, integral_const_mul]
  ring

theorem cosine_integral_zero : cosineIntegral 0 = 1 / 2 := by
  simp only [cosineIntegral, zero_div, Real.cos_zero, source_average_of_constant]

theorem cosine_integral_even (phaseScale : Real) :
    cosineIntegral (-phaseScale) = cosineIntegral phaseScale := by
  simp only [cosineIntegral, neg_div, Real.cos_neg]

theorem weighted_cosine_integrable (phaseScale : Real) :
    Integrable (fun y => molecularBeamWeightAt y * Real.cos (phaseScale / y)) speedMeasure :=
  integrable_weighted_bounded_response _ (by fun_prop) 1
    (fun y _ => Real.abs_cos_le_one _)

theorem source_average_cosine (phaseScale : Real) :
    sourceAverage (fun y => Real.cos (phaseScale / y)) = 2 * cosineIntegral phaseScale := by
  unfold cosineIntegral
  ring

theorem source_average_finite_sum {Index : Type*} [Fintype Index]
    (responses : Index -> Real -> Real)
    (integrable : ∀ index, Integrable
      (fun y => molecularBeamWeightAt y * responses index y) speedMeasure) :
    sourceAverage (fun y => ∑ index, responses index y) =
      ∑ index, sourceAverage (responses index) := by
  simp only [sourceAverage, sourceIntegral, Finset.mul_sum]
  exact integral_finset_sum Finset.univ (fun index _ => integrable index)

theorem source_average_cosine_sum {Index : Type*} [Fintype Index]
    (coefficient phaseScale : Index -> Real) :
    sourceAverage (fun y => ∑ index, coefficient index * Real.cos (phaseScale index / y)) =
      ∑ index, coefficient index * (2 * cosineIntegral (phaseScale index)) := by
  rw [source_average_finite_sum]
  · apply Finset.sum_congr rfl
    intro index _
    rw [source_average_const_mul, source_average_cosine]
  · intro index
    simpa only [mul_left_comm (molecularBeamWeightAt _) (coefficient index)] using
      (weighted_cosine_integrable (phaseScale index)).const_mul (coefficient index)

theorem cosine_integral_continuous : Continuous cosineIntegral := by
  have continuousAverage : Continuous (fun phaseScale : Real =>
      ∫ y, molecularBeamWeightAt y * Real.cos (phaseScale / y) ∂speedMeasure) := by
    apply continuous_of_dominated
      (bound := molecularBeamWeightAt)
      (fun phaseScale => (beam_weight_measurable.mul (by fun_prop)).aestronglyMeasurable)
    · intro phaseScale
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
      have weightPositive := positive_speed_has_positive_molecular_beam_weight y positive
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos weightPositive]
      exact mul_le_of_le_one_right (le_of_lt weightPositive) (Real.abs_cos_le_one _)
    · exact beam_weight_is_integrable
    · exact Filter.Eventually.of_forall (fun y => by fun_prop)
  exact continuousAverage.div_const 2

theorem cosine_integral_at_pi_is_strictly_less_than_at_zero :
    cosineIntegral Real.pi < cosineIntegral 0 := by
  let deficit : Real -> Real := fun y => molecularBeamWeightAt y * (1 - Real.cos (Real.pi / y))
  have integrable : Integrable deficit speedMeasure := by
    simpa only [deficit, mul_sub, mul_one] using
      beam_weight_is_integrable.sub (weighted_cosine_integrable Real.pi)
  have nonnegative : 0 ≤ᵐ[speedMeasure] deficit := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
    exact mul_nonneg (le_of_lt (positive_speed_has_positive_molecular_beam_weight y positive))
      (sub_nonneg.mpr (Real.cos_le_one _))
  have intervalInSupport : Ioo (1 : Real) 2 ⊆ Function.support deficit := by
    intro y member
    have positive : 0 < y := lt_trans (by norm_num) member.1
    have anglePositive : 0 < Real.pi / y := div_pos Real.pi_pos positive
    have angleAtMostPi : Real.pi / y ≤ Real.pi := by
      apply (div_le_iff₀ positive).2
      nlinarith [Real.pi_pos, member.1]
    have cosineLess : Real.cos (Real.pi / y) < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) angleAtMostPi anglePositive
    exact ne_of_gt (mul_pos (positive_speed_has_positive_molecular_beam_weight y positive)
      (sub_pos.mpr cosineLess))
  have intervalSubset : Ioo (1 : Real) 2 ⊆ Ioi 0 := by
    intro y member
    exact lt_trans (by norm_num) member.1
  have positiveMeasure : 0 < speedMeasure (Ioo (1 : Real) 2) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr intervalSubset]
    norm_num
  have positiveIntegral : 0 < ∫ y, deficit y ∂speedMeasure :=
    (integral_pos_iff_support_of_nonneg_ae nonnegative integrable).2
      (lt_of_lt_of_le positiveMeasure (measure_mono intervalInSupport))
  have formula : (∫ y, deficit y ∂speedMeasure) = 1 - 2 * cosineIntegral Real.pi := by
    change sourceAverage (fun y => 1 - Real.cos (Real.pi / y)) = _
    rw [source_average_sub _ _ (by simpa using beam_weight_is_integrable)
      (weighted_cosine_integrable Real.pi), source_average_of_constant, source_average_cosine]
  rw [formula] at positiveIntegral
  rw [cosine_integral_zero]
  linarith

theorem actual_source_cosine_integral_has_distinct_half_and_double_harmonics :
    ∃ scale : Real, 0 < scale ∧ cosineIntegral (2 * scale) ≠ cosineIntegral (scale / 2) := by
  by_contra absent
  push_neg at absent
  have quarter (x : Real) (positive : 0 < x) :
      cosineIntegral x = cosineIntegral (x / 4) := by
    have equality := absent (x / 2) (by positivity)
    convert equality using 1 <;> congr 1 <;> ring
  have values (n : Nat) :
      cosineIntegral (Real.pi * (1 / 4 : Real) ^ n) = cosineIntegral Real.pi := by
    induction n with
    | zero => simp
    | succ n ih =>
      have positive : 0 < Real.pi * (1 / 4 : Real) ^ n :=
        mul_pos Real.pi_pos (pow_pos (by norm_num) _)
      rw [pow_succ]
      have argument : Real.pi * ((1 / 4 : Real) ^ n * (1 / 4)) =
          (Real.pi * (1 / 4 : Real) ^ n) / 4 := by ring
      rw [argument, ← quarter _ positive, ih]
  have scales : Tendsto (fun n : Nat => Real.pi * (1 / 4 : Real) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : Real) ≤ 1 / 4) (by norm_num : (1 / 4 : Real) < 1)).const_mul Real.pi
  have limit := cosine_integral_continuous.continuousAt.tendsto.comp scales
  have constant : Tendsto (fun n : Nat => cosineIntegral (Real.pi * (1 / 4 : Real) ^ n))
      atTop (𝓝 (cosineIntegral Real.pi)) := by
    simpa only [values] using tendsto_const_nhds (x := cosineIntegral Real.pi)
  have equal := tendsto_nhds_unique constant limit
  exact (ne_of_lt cosine_integral_at_pi_is_strictly_less_than_at_zero) equal

theorem positive_speed_order_does_not_make_totalized_integrals_monotone :
    (∀ y : Real, 0 < y -> Real.exp (-y) ≤ 1) ∧
      sourceIntegral (fun y => Real.exp (-y)) = 1 ∧
      sourceIntegral (fun _ => 1) = 0 ∧
      ¬(sourceIntegral (fun y => Real.exp (-y)) ≤ sourceIntegral (fun _ => 1)) := by
  have decaying : sourceIntegral (fun y => Real.exp (-y)) = 1 := by
    have value := integral_rpow_mul_exp_neg_rpow
      (p := (1 : Real)) (q := (0 : Real)) (by norm_num) (by norm_num)
    simpa [sourceIntegral, Real.Gamma_one] using value
  have constant : sourceIntegral (fun _ => 1) = 0 := by
    simp [sourceIntegral, measureReal_def]
  refine ⟨?_, decaying, constant, ?_⟩
  · intro y positive
    exact (Real.exp_le_one_iff).2 (by linarith)
  · rw [decaying, constant]
    norm_num


end

/-- Actual transit times require positive selected velocity and region lengths. -/
def PhysicalVelocityDomainAt
    (readout : MolecularBeamVelocityAverageReadout) : Prop :=
  0 < readout.mostProbableSpeedValue ∧
    0 < readout.selectedVelocityValue ∧
      0 < readout.pulseRegionLengthValue ∧
        0 < readout.freeRegionLengthValue ∧
          readout.selectedPulseDurationValue =
              readout.pulseRegionLengthValue / readout.selectedVelocityValue ∧
            readout.selectedFreeDurationValue =
              readout.freeRegionLengthValue / readout.selectedVelocityValue

/-- The numerical integration readout represents the actual positive-speed
integral. Its order laws require integrability; unrestricted monotonicity of
Lean's totalized integral would be false. -/
def NormalizedMolecularBeamWeightAt
    (readout : MolecularBeamVelocityAverageReadout) : Prop :=
  readout.weightedIntegralValueAt (fun _speed => 0) = 0 ∧
    readout.weightedIntegralValueAt molecularBeamWeightAt = 1 ∧
      ∀ integrand : Real -> Real,
        readout.weightedIntegralValueAt integrand = sourceIntegral integrand

theorem actual_integral_semantics_normalize_the_source_weight
    (readout : MolecularBeamVelocityAverageReadout)
    (actual : ∀ integrand : Real -> Real,
      readout.weightedIntegralValueAt integrand = sourceIntegral integrand) :
    readout.NormalizedMolecularBeamWeightAt := by
  refine ⟨?_, ?_, actual⟩
  · rw [actual]
    simp [sourceIntegral]
  · rw [actual]
    exact beam_weight_has_integral_one

/-- Equation (12) represents a probability at every supported positive speed
and agrees with the selected single-velocity transition. -/
def VelocityResolvedProbabilitiesAt
    (readout : MolecularBeamVelocityAverageReadout) : Prop :=
  (∀ speed, 0 < speed ->
      0 ≤ readout.velocityResolvedTransitionProbabilityAt speed ∧
        readout.velocityResolvedTransitionProbabilityAt speed ≤ 1) ∧
    readout.velocityResolvedTransitionProbabilityAt
        (readout.selectedVelocityValue / readout.mostProbableSpeedValue) =
      readout.selectedTransitionProbabilityValue

/-- Equations (14)-(18): average the velocity-resolved transition against
the normalized positive-speed molecular-beam density. -/
def SourceVelocityAverageFormulaAt
    (readout : MolecularBeamVelocityAverageReadout) : Prop :=
  readout.PhysicalVelocityDomainAt ∧
    readout.NormalizedMolecularBeamWeightAt ∧
      Integrable (fun speed => molecularBeamWeightAt speed *
        readout.velocityResolvedTransitionProbabilityAt speed) speedMeasure ∧
      readout.VelocityResolvedProbabilitiesAt ∧
        readout.averagedTransitionProbabilityValue =
          readout.weightedIntegralValueAt
            (fun speed => molecularBeamWeightAt speed *
              readout.velocityResolvedTransitionProbabilityAt speed)

theorem source_velocity_average_is_an_admissible_probability
    (readout : MolecularBeamVelocityAverageReadout)
    (formula : readout.SourceVelocityAverageFormulaAt) :
    0 ≤ readout.averagedTransitionProbabilityValue ∧
      readout.averagedTransitionProbabilityValue ≤ 1 := by
  obtain ⟨_domain, ⟨_zero, _normalized, actual⟩, integrable,
    ⟨probabilities, _selected⟩, averaged⟩ := formula
  rw [averaged, actual]
  exact source_average_admissible_of_integrable _ integrable probabilities

namespace Countermodels

noncomputable def unnormalizedMolecularBeamAverage :
    MolecularBeamVelocityAverageReadout where
  mostProbableSpeedValue := 1
  selectedVelocityValue := 1
  pulseRegionLengthValue := 1
  freeRegionLengthValue := 2
  selectedPulseDurationValue := 1
  selectedFreeDurationValue := 2
  selectedTransitionProbabilityValue := 1 / 2
  velocityResolvedTransitionProbabilityAt := fun _speed => 1 / 2
  weightedIntegralValueAt := fun _integrand => 0
  averagedTransitionProbabilityValue := 0

theorem bounded_velocity_resolved_probabilities_do_not_normalize_beam_weight :
    unnormalizedMolecularBeamAverage.PhysicalVelocityDomainAt ∧
      unnormalizedMolecularBeamAverage.VelocityResolvedProbabilitiesAt ∧
        unnormalizedMolecularBeamAverage.averagedTransitionProbabilityValue =
            unnormalizedMolecularBeamAverage.weightedIntegralValueAt
              (fun speed => molecularBeamWeightAt speed *
                unnormalizedMolecularBeamAverage.velocityResolvedTransitionProbabilityAt
                  speed) ∧
          ¬unnormalizedMolecularBeamAverage.NormalizedMolecularBeamWeightAt := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · norm_num [unnormalizedMolecularBeamAverage, PhysicalVelocityDomainAt]
  · constructor
    · intro speed _positive
      norm_num [unnormalizedMolecularBeamAverage]
    · norm_num [unnormalizedMolecularBeamAverage]
  · intro normalized
    have weight := normalized.2.1
    norm_num [unnormalizedMolecularBeamAverage] at weight

noncomputable def namedAverageWithoutPositiveSelectedVelocity :
    MolecularBeamVelocityAverageReadout :=
  { unnormalizedMolecularBeamAverage with selectedVelocityValue := 0 }

theorem named_beam_average_does_not_supply_positive_velocity_support :
    (0 ≤ namedAverageWithoutPositiveSelectedVelocity.selectedTransitionProbabilityValue ∧
      namedAverageWithoutPositiveSelectedVelocity.selectedTransitionProbabilityValue ≤ 1) ∧
      (0 ≤ namedAverageWithoutPositiveSelectedVelocity.averagedTransitionProbabilityValue ∧
        namedAverageWithoutPositiveSelectedVelocity.averagedTransitionProbabilityValue ≤ 1) ∧
        ¬namedAverageWithoutPositiveSelectedVelocity.PhysicalVelocityDomainAt := by
  norm_num [namedAverageWithoutPositiveSelectedVelocity,
    unnormalizedMolecularBeamAverage, PhysicalVelocityDomainAt]

end Countermodels

end MolecularBeamVelocityAverageReadout

/-- The actual three complex endpoint vectors in equations (8a-f), with
the common energy phase and the drive-frame phases removed. -/
structure CoherentPulseSequenceReadout where
  afterFirstPulse : CoherentTwoState.StateVector
  afterFreeInterval : CoherentTwoState.StateVector
  afterSecondPulse : CoherentTwoState.StateVector

namespace CoherentPulseSequenceReadout

noncomputable section

/-- The successive applications of the two-state pulse and free solutions,
not an assumed final interference formula. -/
def SourceSegmentEquationsAt (readout : CoherentPulseSequenceReadout)
    (sineMixing cosineMixing pulsePhase freePhase : Real) : Prop :=
  readout.afterFirstPulse =
      (CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase).mulVec
        CoherentTwoState.lowerState ∧
    readout.afterFreeInterval =
      (CoherentTwoState.freeMatrix freePhase).mulVec readout.afterFirstPulse ∧
    readout.afterSecondPulse =
      (CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase).mulVec
        readout.afterFreeInterval

theorem source_segments_compose_in_physical_order
    (readout : CoherentPulseSequenceReadout) (s c x y : Real)
    (segments : readout.SourceSegmentEquationsAt s c x y) :
    readout.afterSecondPulse =
      (CoherentTwoState.pulseFreePulseMatrix s c x y).mulVec
        CoherentTwoState.lowerState := by
  rw [segments.2.2, segments.2.1, segments.1,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

theorem source_segments_derive_complex_interference_amplitude
    (readout : CoherentPulseSequenceReadout) (s c x y : Real)
    (segments : readout.SourceSegmentEquationsAt s c x y) :
    readout.afterSecondPulse 1 =
      -2 * Complex.I *
        (s * Real.sin x *
          (Real.cos y * Real.cos x - c * Real.sin y * Real.sin x) : Real) := by
  rw [readout.source_segments_compose_in_physical_order s c x y segments]
  exact CoherentTwoState.pulse_free_pulse_amplitude s c x y

theorem source_segments_and_born_readout_derive_probability
    (readout : CoherentPulseSequenceReadout) (s c x y probability : Real)
    (segments : readout.SourceSegmentEquationsAt s c x y)
    (bornReadout : probability =
      CoherentTwoState.transitionProbability readout.afterSecondPulse) :
    probability = 4 * s ^ 2 * Real.sin x ^ 2 *
      (Real.cos y * Real.cos x - c * Real.sin y * Real.sin x) ^ 2 := by
  rw [bornReadout, readout.source_segments_compose_in_physical_order s c x y segments]
  exact CoherentTwoState.pulse_free_pulse_transition_probability s c x y

theorem source_segments_realize_nonvacuous_coherent_transition
    (readout : CoherentPulseSequenceReadout) (s c x y probability : Real)
    (normalized : s ^ 2 + c ^ 2 = 1)
    (segments : readout.SourceSegmentEquationsAt s c x y)
    (bornReadout : probability =
      CoherentTwoState.transitionProbability readout.afterSecondPulse) :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseFreePulseMatrix s c x y)
      CoherentTwoState.lowerState readout.afterSecondPulse probability :=
  ⟨CoherentTwoState.pulse_free_pulse_is_unitary s c x y normalized,
    CoherentTwoState.lower_state_is_normalized,
    readout.source_segments_compose_in_physical_order s c x y segments,
    bornReadout⟩

/-- A concrete three-stage source realization, useful independently of the
large apparatus interface. -/
def fromPulseParameters (s c x y : Real) : CoherentPulseSequenceReadout where
  afterFirstPulse :=
    (CoherentTwoState.pulseMatrix s c x).mulVec CoherentTwoState.lowerState
  afterFreeInterval := (CoherentTwoState.freeMatrix y).mulVec
    ((CoherentTwoState.pulseMatrix s c x).mulVec CoherentTwoState.lowerState)
  afterSecondPulse := (CoherentTwoState.pulseMatrix s c x).mulVec
    ((CoherentTwoState.freeMatrix y).mulVec
      ((CoherentTwoState.pulseMatrix s c x).mulVec CoherentTwoState.lowerState))

theorem constructed_pulse_sequence_satisfies_each_source_segment
    (s c x y : Real) :
    (fromPulseParameters s c x y).SourceSegmentEquationsAt s c x y :=
  ⟨rfl, rfl, rfl⟩

namespace Countermodels

def balancedSequence (freePhase : Real) : CoherentPulseSequenceReadout :=
  fromPulseParameters 1 0 (Real.pi / 4) freePhase

theorem balanced_sequence_realizes_constructive_and_destructive_interference :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseFreePulseMatrix 1 0 (Real.pi / 4) 0)
      CoherentTwoState.lowerState (balancedSequence 0).afterSecondPulse 1 ∧
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseFreePulseMatrix 1 0 (Real.pi / 4) (Real.pi / 2))
      CoherentTwoState.lowerState
      (balancedSequence (Real.pi / 2)).afterSecondPulse 0 := by
  have probabilities :=
    CoherentTwoState.Countermodels.balanced_pulses_retain_phase_sensitive_interference
  have first := constructed_pulse_sequence_satisfies_each_source_segment
    1 0 (Real.pi / 4) 0
  have second := constructed_pulse_sequence_satisfies_each_source_segment
    1 0 (Real.pi / 4) (Real.pi / 2)
  constructor
  · apply (balancedSequence 0).source_segments_realize_nonvacuous_coherent_transition
      1 0 (Real.pi / 4) 0 1 (by norm_num) first
    rw [(balancedSequence 0).source_segments_compose_in_physical_order _ _ _ _ first]
    exact probabilities.1.symm
  · apply (balancedSequence (Real.pi / 2))
      |>.source_segments_realize_nonvacuous_coherent_transition
        1 0 (Real.pi / 4) (Real.pi / 2) 0 (by norm_num) second
    rw [(balancedSequence (Real.pi / 2))
      |>.source_segments_compose_in_physical_order _ _ _ _ second]
    exact probabilities.2.1.symm

theorem coherent_reinforcement_is_not_an_incoherent_probability_sum :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseFreePulseMatrix 1 0 (Real.pi / 4) 0)
      CoherentTwoState.lowerState (balancedSequence 0).afterSecondPulse 1 ∧
    ¬(CoherentTwoState.transitionProbability (balancedSequence 0).afterSecondPulse =
      CoherentTwoState.Countermodels.incoherentDoublePulseProbability (1 / 2)) := by
  have coherent := balanced_sequence_realizes_constructive_and_destructive_interference.1
  refine ⟨coherent, ?_⟩
  rw [← coherent.2.2.2]
  norm_num [CoherentTwoState.Countermodels.incoherentDoublePulseProbability]

theorem a_drive_free_interval_can_reverse_the_final_transition :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseFreePulseMatrix 1 0 (Real.pi / 4) (Real.pi / 2))
      CoherentTwoState.lowerState
      (balancedSequence (Real.pi / 2)).afterSecondPulse 0 ∧
    ¬(CoherentTwoState.transitionProbability
        (balancedSequence (Real.pi / 2)).afterSecondPulse =
      CoherentTwoState.transitionProbability (balancedSequence 0).afterSecondPulse) := by
  obtain ⟨constructive, destructive⟩ :=
    balanced_sequence_realizes_constructive_and_destructive_interference
  refine ⟨destructive, ?_⟩
  rw [← destructive.2.2.2, ← constructive.2.2.2]
  norm_num

end Countermodels

end
end CoherentPulseSequenceReadout

/-- Energy-valued data in the original laboratory equations (1)-(5).
No equation of motion or source interpretation is stored as a proof. -/
structure SourceHamiltonianReadout where
  reducedPlanckConstant : Real
  lowerEnergy : Real
  upperEnergy : Real
  oscillatorAngularFrequency : Real
  oscillatingCoupling : Real

namespace SourceHamiltonianReadout

noncomputable section

def transitionAngularFrequency (readout : SourceHamiltonianReadout) : Real :=
  (readout.upperEnergy - readout.lowerEnergy) / readout.reducedPlanckConstant

/-- Equation (3), divided by hbar; its off-diagonal entries have the
opposite rotating phases printed in equation (1). -/
def laboratoryAngularGeneratorAt (readout : SourceHamiltonianReadout)
    (time : Real) : CoherentTwoState.Operator :=
  let angle := readout.oscillatorAngularFrequency * time
  Matrix.of
    ![![(readout.lowerEnergy / readout.reducedPlanckConstant : Real),
        (readout.oscillatingCoupling : Complex) * CoherentTwoState.phase angle],
      ![(readout.oscillatingCoupling : Complex) * CoherentTwoState.phase (-angle),
        (readout.upperEnergy / readout.reducedPlanckConstant : Real)]]

/-- The actual time-dependent two-component equation, with physical
identification of a molecular history left as an explicit source obligation. -/
def LaboratorySchrodingerAt (readout : SourceHamiltonianReadout)
    (history : Real -> CoherentTwoState.StateVector) : Prop :=
  0 < readout.reducedPlanckConstant ∧
    ∀ time index, HasDerivAt (fun t => history t index)
      (-Complex.I *
        ((readout.laboratoryAngularGeneratorAt time).mulVec (history time)) index)
      time

/-- Equation (4) after removing the common energy phase and passing to
the frame rotating at the applied frequency. -/
def rotatingAngularGenerator (readout : SourceHamiltonianReadout) :
    CoherentTwoState.Operator :=
  let detuning := readout.transitionAngularFrequency -
    readout.oscillatorAngularFrequency
  Matrix.of ![![((-detuning / 2 : Real) : Complex), readout.oscillatingCoupling],
    ![readout.oscillatingCoupling, ((detuning / 2 : Real) : Complex)]]

end
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The common energy phase removed from the two-state equations. -/
def angularMeanEnergy (readout : SourceHamiltonianReadout) : Real :=
  (readout.lowerEnergy / readout.reducedPlanckConstant +
    readout.upperEnergy / readout.reducedPlanckConstant) / 2

/-- Common energy plus the opposite angular-frequency shifts of the rotating frame. -/
def rotatingFrameCorrection (readout : SourceHamiltonianReadout) :
    CoherentTwoState.Operator :=
  Matrix.of
    ![![((readout.angularMeanEnergy - readout.oscillatorAngularFrequency / 2 : Real) : Complex), 0],
      ![0, ((readout.angularMeanEnergy + readout.oscillatorAngularFrequency / 2 : Real) : Complex)]]

theorem laboratory_generator_is_reconstructed_from_rotating_frame
    (readout : SourceHamiltonianReadout) (time : Real) :
    readout.laboratoryAngularGeneratorAt time =
      CoherentTwoState.freeMatrix (readout.oscillatorAngularFrequency * time / 2) *
        readout.rotatingAngularGenerator *
        (CoherentTwoState.freeMatrix
          (readout.oscillatorAngularFrequency * time / 2)).conjTranspose +
        readout.rotatingFrameCorrection := by
  let angle := readout.oscillatorAngularFrequency * time / 2
  have phaseNorm : CoherentTwoState.phase angle * star (CoherentTwoState.phase angle) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, CoherentTwoState.phase_norm_squared]
    norm_num
  have twice : CoherentTwoState.phase angle * CoherentTwoState.phase angle =
      CoherentTwoState.phase (readout.oscillatorAngularFrequency * time) := by
    rw [← CoherentTwoState.phase_add]
    congr 1
    dsimp [angle]
    ring
  have negative : star (CoherentTwoState.phase angle) *
      star (CoherentTwoState.phase angle) =
      CoherentTwoState.phase (-(readout.oscillatorAngularFrequency * time)) := by
    rw [← star_mul, twice]
    apply Complex.ext <;> simp [CoherentTwoState.phase,
      -Complex.ofReal_sin, -Complex.ofReal_cos]
  change readout.laboratoryAngularGeneratorAt time =
    CoherentTwoState.freeMatrix angle * readout.rotatingAngularGenerator *
      (CoherentTwoState.freeMatrix angle).conjTranspose + readout.rotatingFrameCorrection
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    dsimp [laboratoryAngularGeneratorAt, rotatingAngularGenerator,
      rotatingFrameCorrection, angularMeanEnergy, transitionAngularFrequency,
      CoherentTwoState.freeMatrix, CoherentTwoState.su2Matrix,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simp only [Fin.sum_univ_two]
    dsimp
    simp only [starRingEnd_apply, star_zero, neg_zero, mul_zero, zero_mul,
      zero_add, add_zero, star_star]
  · have factor :
        CoherentTwoState.phase angle *
          (-((readout.upperEnergy - readout.lowerEnergy) /
            readout.reducedPlanckConstant - readout.oscillatorAngularFrequency) / 2 : Real) *
          star (CoherentTwoState.phase angle) =
          (-((readout.upperEnergy - readout.lowerEnergy) /
            readout.reducedPlanckConstant - readout.oscillatorAngularFrequency) / 2 : Real) := by
      calc
        _ = ((-((readout.upperEnergy - readout.lowerEnergy) /
            readout.reducedPlanckConstant - readout.oscillatorAngularFrequency) / 2 : Real) : Complex) *
          (CoherentTwoState.phase angle * star (CoherentTwoState.phase angle)) := by ring
        _ = _ := by rw [phaseNorm, mul_one]
    rw [factor]
    push_cast
    ring
  · calc
      _ = (readout.oscillatingCoupling : Complex) *
          (CoherentTwoState.phase angle * CoherentTwoState.phase angle) := by rw [twice]
      _ = _ := by ring
  · calc
      _ = (readout.oscillatingCoupling : Complex) *
          (star (CoherentTwoState.phase angle) * star (CoherentTwoState.phase angle)) := by rw [negative]
      _ = _ := by ring
  · have factor :
        star (CoherentTwoState.phase angle) *
          (((readout.upperEnergy - readout.lowerEnergy) /
            readout.reducedPlanckConstant - readout.oscillatorAngularFrequency) / 2 : Real) *
          CoherentTwoState.phase angle =
          (((readout.upperEnergy - readout.lowerEnergy) /
            readout.reducedPlanckConstant - readout.oscillatorAngularFrequency) / 2 : Real) := by
      calc
        _ = ((((readout.upperEnergy - readout.lowerEnergy) /
            readout.reducedPlanckConstant - readout.oscillatorAngularFrequency) / 2 : Real) : Complex) *
          (CoherentTwoState.phase angle * star (CoherentTwoState.phase angle)) := by ring
        _ = _ := by rw [phaseNorm, mul_one]
    rw [factor]
    push_cast
    ring


end
/-
Original p. 696, equations (3)-(5). The laboratory vector is obtained with
both the common-energy phase and the opposite drive-frame phases. A
pointwise conjugation of the Hamiltonian omits their time derivatives.
-/
noncomputable def linearPhaseFrame (readout : SourceHamiltonianReadout) :
    CoherentTwoState.LinearPhaseFrame where
  angularRate := ![readout.angularMeanEnergy - readout.oscillatorAngularFrequency / 2,
    readout.angularMeanEnergy + readout.oscillatorAngularFrequency / 2]

set_option backward.isDefEq.respectTransparency false in
theorem linear_phase_frame_restores_source_laboratory_generator
    (readout : SourceHamiltonianReadout) (time : Real) :
    readout.linearPhaseFrame.generatorAt (fun _ => readout.rotatingAngularGenerator) time =
      readout.laboratoryAngularGeneratorAt time := by
  ext i j
  rw [CoherentTwoState.LinearPhaseFrame.transformed_generator_entry]
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  all_goals
    simp [rotatingAngularGenerator, laboratoryAngularGeneratorAt,
      linearPhaseFrame, angularMeanEnergy, transitionAngularFrequency, CoherentTwoState.phase,
      Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin, -Complex.ofReal_cos]
    <;> ring_nf <;> simp

theorem transformed_source_history_solves_laboratory_equations
    (readout : SourceHamiltonianReadout) (positiveHbar : 0 < readout.reducedPlanckConstant)
    (history : Real -> CoherentTwoState.StateVector)
    (rotating : CoherentTwoState.SolvesSchrodingerAt readout.rotatingAngularGenerator history) :
    readout.LaboratorySchrodingerAt (readout.linearPhaseFrame.transformHistory history) := by
  refine ⟨positiveHbar, ?_⟩
  have transported := readout.linearPhaseFrame.actual_phase_transformation_transports_schrodinger_dynamics
    (fun _ => readout.rotatingAngularGenerator) history rotating
  intro time index
  simpa only [readout.linear_phase_frame_restores_source_laboratory_generator] using
    transported time index

namespace Countermodels
noncomputable section

/-- Equation (6)'s free two-level case in a rotating description whose
constant generator vanishes. The laboratory excited-state energy is not zero. -/
def phaseOnlySource : SourceHamiltonianReadout where
  reducedPlanckConstant := 1
  lowerEnergy := 0
  upperEnergy := 1
  oscillatorAngularFrequency := 1
  oscillatingCoupling := 0

def stationaryRotatingUpper : Real -> CoherentTwoState.StateVector := fun _ => ![0, 1]

def phaseOnlyLaboratoryHistory : Real -> CoherentTwoState.StateVector :=
  phaseOnlySource.linearPhaseFrame.transformHistory stationaryRotatingUpper

theorem stationary_rotating_upper_solves_its_source_generator :
    CoherentTwoState.SolvesSchrodingerAt phaseOnlySource.rotatingAngularGenerator stationaryRotatingUpper := by
  intro time index
  convert hasDerivAt_const time ((![0, 1] : CoherentTwoState.StateVector) index) using 1
  fin_cases index <;> norm_num [phaseOnlySource, rotatingAngularGenerator, transitionAngularFrequency,
    stationaryRotatingUpper, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem source_phase_history_has_nonvacuous_frame_dynamics :
    phaseOnlySource.linearPhaseFrame.NonvacuousFrameDynamicsAt
      (fun _ => phaseOnlySource.rotatingAngularGenerator) stationaryRotatingUpper := by
  apply phaseOnlySource.linearPhaseFrame.normalized_dynamics_realize_nonvacuous_frame_transport
  · intro time
    norm_num [stationaryRotatingUpper, CoherentTwoState.NormalizedAt, CoherentTwoState.normSquared]
  · exact stationary_rotating_upper_solves_its_source_generator

theorem source_phase_history_solves_the_laboratory_equation :
    phaseOnlySource.LaboratorySchrodingerAt phaseOnlyLaboratoryHistory :=
  phaseOnlySource.transformed_source_history_solves_laboratory_equations (by norm_num [phaseOnlySource])
    stationaryRotatingUpper stationary_rotating_upper_solves_its_source_generator

theorem instantaneous_conjugation_does_not_transport_source_dynamics :
    (phaseOnlySource.linearPhaseFrame.NonvacuousFrameDynamicsAt
        (fun _ => phaseOnlySource.rotatingAngularGenerator) stationaryRotatingUpper ∧
      phaseOnlySource.LaboratorySchrodingerAt phaseOnlyLaboratoryHistory) ∧
    ¬CoherentTwoState.SolvesTimeDependentSchrodingerAt
      (phaseOnlySource.linearPhaseFrame.conjugatedGeneratorAt
        (fun _ => phaseOnlySource.rotatingAngularGenerator)) phaseOnlyLaboratoryHistory := by
  refine ⟨⟨source_phase_history_has_nonvacuous_frame_dynamics,
    source_phase_history_solves_the_laboratory_equation⟩, ?_⟩
  intro alleged
  have incompatible := (source_phase_history_solves_the_laboratory_equation.2 0 1).unique (alleged 0 1)
  have imaginary := congrArg Complex.im incompatible
  norm_num [phaseOnlySource, laboratoryAngularGeneratorAt, rotatingAngularGenerator,
    transitionAngularFrequency, angularMeanEnergy, linearPhaseFrame, phaseOnlyLaboratoryHistory,
    stationaryRotatingUpper, CoherentTwoState.LinearPhaseFrame.conjugatedGeneratorAt,
    CoherentTwoState.LinearPhaseFrame.matrixAt, CoherentTwoState.LinearPhaseFrame.transformHistory,
    CoherentTwoState.LinearPhaseFrame.transformState, CoherentTwoState.LinearPhaseFrame.phaseAt,
    CoherentTwoState.phase, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Fin.sum_univ_two] at imaginary

end
end Countermodels

end SourceHamiltonianReadout

/-- A source subregion has actual energy levels and an independently supplied
Hamiltonian in the fixed two-component basis. -/
structure FreeRegionSegment where
  spatialLength : Real
  energy : Fin 2 -> Real
  angularGenerator : CoherentTwoState.Operator

/-- The spatial profile in Ramsey's equations (8c-d) and (9). Molecular speed
is an argument so the same apparatus can be used throughout the beam average. -/
structure SourceFreeRegionProfile where
  reducedPlanckConstant : Real
  segments : List FreeRegionSegment

namespace SourceFreeRegionProfile

set_option backward.isDefEq.respectTransparency false

noncomputable section

def diagonalPhaseMatrix (angles : Fin 2 -> Real) : CoherentTwoState.Operator :=
  Matrix.diagonal (fun i => CoherentTwoState.phase (angles i))

def diagonalAngularGenerator (frequencies : Fin 2 -> Real) :
    CoherentTwoState.Operator :=
  Matrix.diagonal (fun i => (frequencies i : Complex))

def diagonalEvolution (frequencies : Fin 2 -> Real) (time : Real) :
    CoherentTwoState.Operator :=
  diagonalPhaseMatrix (fun i => -frequencies i * time)

theorem phase_zero : CoherentTwoState.phase 0 = 1 := by
  simp [CoherentTwoState.phase]

theorem phase_neg (angle : Real) :
    CoherentTwoState.phase (-angle) = star (CoherentTwoState.phase angle) := by
  apply Complex.ext <;> simp [CoherentTwoState.phase,
    -Complex.ofReal_sin, -Complex.ofReal_cos]

theorem diagonal_phase_zero : diagonalPhaseMatrix (fun _ => 0) = 1 := by
  simp [diagonalPhaseMatrix, phase_zero]

theorem diagonal_phase_add (first second : Fin 2 -> Real) :
    diagonalPhaseMatrix (fun i => first i + second i) =
      diagonalPhaseMatrix first * diagonalPhaseMatrix second := by
  simp [diagonalPhaseMatrix, Matrix.diagonal_mul_diagonal, CoherentTwoState.phase_add]

theorem free_matrix_is_diagonal_phase (angle : Real) :
    CoherentTwoState.freeMatrix angle = diagonalPhaseMatrix ![angle, -angle] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CoherentTwoState.freeMatrix, CoherentTwoState.su2Matrix,
      diagonalPhaseMatrix, phase_neg]

theorem scalar_phase_times_diagonal (angle : Real) (angles : Fin 2 -> Real) :
    CoherentTwoState.phase angle • diagonalPhaseMatrix angles =
      diagonalPhaseMatrix (fun i => angle + angles i) := by
  ext i j
  by_cases same : i = j
  · subst j
    simp [diagonalPhaseMatrix, CoherentTwoState.phase_add]
  · simp [diagonalPhaseMatrix, same]

theorem phase_has_derivative (frequency time : Real) :
    HasDerivAt (fun t : Real => CoherentTwoState.phase (frequency * t))
      (Complex.I * (frequency : Complex) *
        CoherentTwoState.phase (frequency * time)) time := by
  have linear := (hasDerivAt_id time).const_mul frequency
  have cosine := ((Real.hasDerivAt_cos (frequency * time)).comp time linear).ofReal_comp
  have sine := ((Real.hasDerivAt_sin (frequency * time)).comp time linear).ofReal_comp
  convert cosine.add (sine.const_mul Complex.I) using 1
  apply Complex.ext <;>
    simp [CoherentTwoState.phase, Complex.mul_re, Complex.mul_im,
      -Complex.ofReal_sin, -Complex.ofReal_cos] <;> ring

theorem diagonal_evolution_solves_schrodinger
    (frequencies : Fin 2 -> Real) (initial : CoherentTwoState.StateVector) :
    CoherentTwoState.SolvesSchrodingerAt (diagonalAngularGenerator frequencies)
      (fun time => (diagonalEvolution frequencies time).mulVec initial) := by
  intro time i
  have derivative := (phase_has_derivative (-frequencies i) time).mul_const (initial i)
  convert derivative using 1
  · funext t
    simp [diagonalEvolution, diagonalPhaseMatrix, Matrix.mulVec_diagonal]
  · simp [diagonalAngularGenerator, diagonalEvolution, diagonalPhaseMatrix,
      Matrix.mulVec_diagonal]
    ring

def segmentDuration (speed : Real) (segment : FreeRegionSegment) : Real :=
  segment.spatialLength / speed

def totalLength (profile : SourceFreeRegionProfile) : Real :=
  (profile.segments.map FreeRegionSegment.spatialLength).sum

def transitTime (profile : SourceFreeRegionProfile) (speed : Real) : Real :=
  (profile.segments.map (segmentDuration speed)).sum

def spaceEnergyNumerator (profile : SourceFreeRegionProfile) (i : Fin 2) : Real :=
  (profile.segments.map (fun segment => segment.energy i * segment.spatialLength)).sum

def timeEnergyNumerator (profile : SourceFreeRegionProfile) (speed : Real)
    (i : Fin 2) : Real :=
  (profile.segments.map (fun segment => segment.energy i * segmentDuration speed segment)).sum

def spaceMeanEnergy (profile : SourceFreeRegionProfile) (i : Fin 2) : Real :=
  profile.spaceEnergyNumerator i / profile.totalLength

def timeMeanEnergy (profile : SourceFreeRegionProfile) (speed : Real)
    (i : Fin 2) : Real :=
  profile.timeEnergyNumerator speed i / profile.transitTime speed

def meanTransitionAngularFrequency (profile : SourceFreeRegionProfile) : Real :=
  (profile.spaceMeanEnergy 1 - profile.spaceMeanEnergy 0) /
    profile.reducedPlanckConstant

/-- The source's no-transition free evolution requires these same two basis
vectors to diagonalize every segment, not just the absence of an RF drive. -/
def CommonEnergyBasisAt (profile : SourceFreeRegionProfile) : Prop :=
  0 < profile.reducedPlanckConstant /\ profile.segments ≠ [] /\
    ∀ segment ∈ profile.segments, 0 < segment.spatialLength /\
      segment.angularGenerator = diagonalAngularGenerator
        (fun i => segment.energy i / profile.reducedPlanckConstant)

def accumulatedPhase (profile : SourceFreeRegionProfile) (speed : Real)
    (i : Fin 2) : Real :=
  -profile.timeEnergyNumerator speed i / profile.reducedPlanckConstant

/-- Earlier regions act first, hence appear on the right of the product. -/
def chronologicalEvolution (hbar speed : Real) : List FreeRegionSegment ->
    CoherentTwoState.Operator
  | [] => 1
  | segment :: rest => chronologicalEvolution hbar speed rest *
      diagonalEvolution (fun i => segment.energy i / hbar) (segmentDuration speed segment)

def laboratoryPropagator (profile : SourceFreeRegionProfile) (speed : Real) :
    CoherentTwoState.Operator :=
  chronologicalEvolution profile.reducedPlanckConstant speed profile.segments

def reducedDetuningPhase (profile : SourceFreeRegionProfile) (drive speed : Real) : Real :=
  (profile.accumulatedPhase speed 0 - profile.accumulatedPhase speed 1 -
    drive * profile.transitTime speed) / 2

/-- Remove the common energy phase and the applied drive's frame rotation
from the actual chronological laboratory propagator. -/
def reducedPropagator (profile : SourceFreeRegionProfile) (drive speed : Real) :
    CoherentTwoState.Operator :=
  CoherentTwoState.phase
      (-(profile.accumulatedPhase speed 0 + profile.accumulatedPhase speed 1) / 2) •
    (CoherentTwoState.freeMatrix (-drive * profile.transitTime speed / 2) *
      profile.laboratoryPropagator speed)

theorem transit_time_is_length_over_constant_speed
    (profile : SourceFreeRegionProfile) (speed : Real) :
    profile.transitTime speed = profile.totalLength / speed := by
  change (profile.segments.map (fun segment => segment.spatialLength / speed)).sum = _
  simp only [totalLength, div_eq_mul_inv,
    List.sum_map_mul_right]

theorem time_energy_numerator_is_space_numerator_over_speed
    (profile : SourceFreeRegionProfile) (speed : Real) (i : Fin 2) :
    profile.timeEnergyNumerator speed i = profile.spaceEnergyNumerator i / speed := by
  simp only [timeEnergyNumerator, spaceEnergyNumerator, segmentDuration,
    div_eq_mul_inv, ← mul_assoc, List.sum_map_mul_right]

theorem common_basis_has_positive_total_length
    (profile : SourceFreeRegionProfile) (source : profile.CommonEnergyBasisAt) :
    0 < profile.totalLength := by
  apply List.sum_pos
  · intro length member
    obtain ⟨segment, inSegments, rfl⟩ := List.mem_map.mp member
    exact (source.2.2 segment inSegments).1
  · simpa using source.2.1

theorem time_mean_equals_space_mean_at_constant_speed
    (profile : SourceFreeRegionProfile) (speed : Real)
    (source : profile.CommonEnergyBasisAt) (positiveSpeed : 0 < speed)
    (i : Fin 2) :
    profile.timeMeanEnergy speed i = profile.spaceMeanEnergy i := by
  have lengthNonzero := ne_of_gt (profile.common_basis_has_positive_total_length source)
  have speedNonzero := ne_of_gt positiveSpeed
  rw [timeMeanEnergy, time_energy_numerator_is_space_numerator_over_speed,
    transit_time_is_length_over_constant_speed, spaceMeanEnergy]
  field_simp

theorem every_source_segment_solves_its_actual_schrodinger_equation
    (profile : SourceFreeRegionProfile) (source : profile.CommonEnergyBasisAt)
    (segment : FreeRegionSegment) (member : segment ∈ profile.segments)
    (initial : CoherentTwoState.StateVector) :
    CoherentTwoState.SolvesSchrodingerAt segment.angularGenerator
      (fun time => (diagonalEvolution
        (fun i => segment.energy i / profile.reducedPlanckConstant) time).mulVec initial) := by
  rw [(source.2.2 segment member).2]
  exact diagonal_evolution_solves_schrodinger _ initial

theorem chronological_evolution_accumulates_energy_phases
    (hbar speed : Real) (segments : List FreeRegionSegment) :
    chronologicalEvolution hbar speed segments = diagonalPhaseMatrix
      (fun i => -(segments.map
        (fun segment => segment.energy i * segmentDuration speed segment)).sum / hbar) := by
  induction segments with
  | nil => simpa [chronologicalEvolution] using diagonal_phase_zero.symm
  | cons segment rest ih =>
    rw [chronologicalEvolution, ih]
    change diagonalPhaseMatrix _ * diagonalPhaseMatrix _ = _
    rw [← diagonal_phase_add]
    congr 1
    funext i
    simp only [List.map_cons, List.sum_cons]
    ring

theorem laboratory_propagator_is_accumulated_phase
    (profile : SourceFreeRegionProfile) (speed : Real) :
    profile.laboratoryPropagator speed =
      diagonalPhaseMatrix (profile.accumulatedPhase speed) :=
  chronological_evolution_accumulates_energy_phases _ _ _

theorem remove_common_and_drive_phases (angles : Fin 2 -> Real) (drivePhase : Real) :
    CoherentTwoState.phase (-(angles 0 + angles 1) / 2) •
        (CoherentTwoState.freeMatrix (-drivePhase / 2) * diagonalPhaseMatrix angles) =
      CoherentTwoState.freeMatrix ((angles 0 - angles 1 - drivePhase) / 2) := by
  rw [free_matrix_is_diagonal_phase, ← diagonal_phase_add,
    scalar_phase_times_diagonal, free_matrix_is_diagonal_phase]
  congr 1
  funext i
  fin_cases i <;> simp <;> ring

theorem reduced_propagator_is_source_free_matrix
    (profile : SourceFreeRegionProfile) (drive speed : Real) :
    profile.reducedPropagator drive speed =
      CoherentTwoState.freeMatrix (profile.reducedDetuningPhase drive speed) := by
  rw [reducedPropagator, laboratory_propagator_is_accumulated_phase]
  simpa [reducedDetuningPhase, neg_mul] using
    remove_common_and_drive_phases (profile.accumulatedPhase speed)
      (drive * profile.transitTime speed)

theorem accumulated_phase_uses_space_mean_energy
    (profile : SourceFreeRegionProfile) (speed : Real)
    (source : profile.CommonEnergyBasisAt) (positiveSpeed : 0 < speed)
    (i : Fin 2) :
    profile.accumulatedPhase speed i =
      -profile.spaceMeanEnergy i * profile.transitTime speed /
        profile.reducedPlanckConstant := by
  have lengthNonzero := ne_of_gt (profile.common_basis_has_positive_total_length source)
  rw [accumulatedPhase, time_energy_numerator_is_space_numerator_over_speed,
    spaceMeanEnergy, transit_time_is_length_over_constant_speed]
  field_simp

theorem reduced_phase_is_mean_detuning_times_half_transit
    (profile : SourceFreeRegionProfile) (drive speed : Real)
    (source : profile.CommonEnergyBasisAt) (positiveSpeed : 0 < speed) :
    profile.reducedDetuningPhase drive speed =
      (profile.meanTransitionAngularFrequency - drive) *
        profile.transitTime speed / 2 := by
  rw [reducedDetuningPhase,
    accumulated_phase_uses_space_mean_energy _ _ source positiveSpeed,
    accumulated_phase_uses_space_mean_energy _ _ source positiveSpeed]
  unfold meanTransitionAngularFrequency
  ring

/-- Longitudinal profiles may differ pointwise while preserving the length,
Planck constant, and both space-mean energies. -/
def SameSpaceMeansAt (first second : SourceFreeRegionProfile) : Prop :=
  first.CommonEnergyBasisAt /\ second.CommonEnergyBasisAt /\
    first.reducedPlanckConstant = second.reducedPlanckConstant /\
    first.totalLength = second.totalLength /\
    ∀ i, first.spaceMeanEnergy i = second.spaceMeanEnergy i

/-- The observable interference only retains the mean energy difference;
the common energy phase can change without changing a transition probability. -/
def SameMeanSplittingAt (first second : SourceFreeRegionProfile) : Prop :=
  first.CommonEnergyBasisAt ∧ second.CommonEnergyBasisAt ∧
    first.reducedPlanckConstant = second.reducedPlanckConstant ∧
    first.totalLength = second.totalLength ∧
    first.meanTransitionAngularFrequency = second.meanTransitionAngularFrequency

theorem same_space_means_have_the_same_mean_splitting
    (first second : SourceFreeRegionProfile) (same : first.SameSpaceMeansAt second) :
    first.SameMeanSplittingAt second := by
  refine ⟨same.1, same.2.1, same.2.2.1, same.2.2.2.1, ?_⟩
  simp only [meanTransitionAngularFrequency, same.2.2.2.2, same.2.2.1]

def coherentTransitionProbability (profile : SourceFreeRegionProfile)
    (drive speed sineMixing cosineMixing pulsePhase : Real) : Real :=
  CoherentTwoState.transitionProbability
    ((CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase *
        profile.reducedPropagator drive speed *
        CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase).mulVec
      CoherentTwoState.lowerState)

/-- The physical source input uses the chronological profile evolution, not
an independently assigned final free phase or transition probability. -/
def SourcePulseFreePulseEquationsAt (profile : SourceFreeRegionProfile)
    (readout : CoherentPulseSequenceReadout)
    (drive speed sineMixing cosineMixing pulsePhase : Real) : Prop :=
  readout.afterFirstPulse =
      (CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase).mulVec
        CoherentTwoState.lowerState /\
    readout.afterFreeInterval =
      (profile.reducedPropagator drive speed).mulVec readout.afterFirstPulse /\
    readout.afterSecondPulse =
      (CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase).mulVec
        readout.afterFreeInterval

theorem source_profile_gives_reduced_segment_equations
    (profile : SourceFreeRegionProfile) (readout : CoherentPulseSequenceReadout)
    (drive speed sineMixing cosineMixing pulsePhase : Real)
    (segments : profile.SourcePulseFreePulseEquationsAt readout
      drive speed sineMixing cosineMixing pulsePhase) :
    readout.SourceSegmentEquationsAt sineMixing cosineMixing pulsePhase
      (profile.reducedDetuningPhase drive speed) := by
  refine ⟨segments.1, ?_, segments.2.2⟩
  rw [← reduced_propagator_is_source_free_matrix]
  exact segments.2.1

theorem source_profile_response_is_a_nonvacuous_coherent_transition
    (profile : SourceFreeRegionProfile) (drive speed sineMixing cosineMixing pulsePhase : Real)
    (normalized : sineMixing ^ 2 + cosineMixing ^ 2 = 1) :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase *
        profile.reducedPropagator drive speed *
        CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase)
      CoherentTwoState.lowerState
      ((CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase *
        profile.reducedPropagator drive speed *
        CoherentTwoState.pulseMatrix sineMixing cosineMixing pulsePhase).mulVec
        CoherentTwoState.lowerState)
      (profile.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase) := by
  refine ⟨?_, CoherentTwoState.lower_state_is_normalized, rfl, rfl⟩
  rw [reduced_propagator_is_source_free_matrix]
  exact CoherentTwoState.pulse_free_pulse_is_unitary _ _ _ _ normalized

/-- The tempting transverse analogue of longitudinal invariance. It is false:
averaging distinct beam paths' probabilities is not evaluating the probability
at their average energy splitting. -/
def TransverseMeanDeterminesCoherentResponse : Prop :=
  ∀ first second centered : SourceFreeRegionProfile,
    first.CommonEnergyBasisAt -> second.CommonEnergyBasisAt -> centered.CommonEnergyBasisAt ->
    first.reducedPlanckConstant = centered.reducedPlanckConstant ->
    second.reducedPlanckConstant = centered.reducedPlanckConstant ->
    first.totalLength = centered.totalLength -> second.totalLength = centered.totalLength ->
    (∀ i, (first.spaceMeanEnergy i + second.spaceMeanEnergy i) / 2 =
      centered.spaceMeanEnergy i) ->
    ∀ drive speed sineMixing cosineMixing pulsePhase : Real, 0 < speed ->
    sineMixing ^ 2 + cosineMixing ^ 2 = 1 ->
    (first.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase +
      second.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase) / 2 =
      centered.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase

theorem same_space_means_preserve_transit_time
    (first second : SourceFreeRegionProfile) (same : first.SameSpaceMeansAt second)
    (speed : Real) : first.transitTime speed = second.transitTime speed := by
  rw [transit_time_is_length_over_constant_speed,
    transit_time_is_length_over_constant_speed, same.2.2.2.1]

theorem same_space_means_preserve_laboratory_propagator
    (first second : SourceFreeRegionProfile) (same : first.SameSpaceMeansAt second)
    (speed : Real) (positiveSpeed : 0 < speed) :
    first.laboratoryPropagator speed = second.laboratoryPropagator speed := by
  rw [laboratory_propagator_is_accumulated_phase,
    laboratory_propagator_is_accumulated_phase]
  congr 1
  funext i
  rw [accumulated_phase_uses_space_mean_energy _ _ same.1 positiveSpeed,
    accumulated_phase_uses_space_mean_energy _ _ same.2.1 positiveSpeed,
    same.2.2.2.2 i, same.2.2.1,
    same_space_means_preserve_transit_time _ _ same speed]

theorem same_mean_splitting_preserves_reduced_phase
    (first second : SourceFreeRegionProfile) (same : first.SameMeanSplittingAt second)
    (drive speed : Real) (positiveSpeed : 0 < speed) :
    first.reducedDetuningPhase drive speed = second.reducedDetuningPhase drive speed := by
  rw [reduced_phase_is_mean_detuning_times_half_transit _ _ _ same.1 positiveSpeed,
    reduced_phase_is_mean_detuning_times_half_transit _ _ _ same.2.1 positiveSpeed,
    transit_time_is_length_over_constant_speed,
    transit_time_is_length_over_constant_speed, same.2.2.2.1, same.2.2.2.2]

theorem same_space_means_preserve_reduced_phase
    (first second : SourceFreeRegionProfile) (same : first.SameSpaceMeansAt second)
    (drive speed : Real) (positiveSpeed : 0 < speed) :
    first.reducedDetuningPhase drive speed = second.reducedDetuningPhase drive speed :=
  same_mean_splitting_preserves_reduced_phase _ _
    (same_space_means_have_the_same_mean_splitting _ _ same) drive speed positiveSpeed

theorem same_mean_splitting_preserves_full_coherent_response
    (first second : SourceFreeRegionProfile) (same : first.SameMeanSplittingAt second)
    (drive speed sineMixing cosineMixing pulsePhase : Real)
    (positiveSpeed : 0 < speed) :
    first.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase =
      second.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase := by
  unfold coherentTransitionProbability
  rw [reduced_propagator_is_source_free_matrix,
    reduced_propagator_is_source_free_matrix,
    same_mean_splitting_preserves_reduced_phase _ _ same drive speed positiveSpeed]

theorem same_space_means_preserve_full_coherent_response
    (first second : SourceFreeRegionProfile) (same : first.SameSpaceMeansAt second)
    (drive speed sineMixing cosineMixing pulsePhase : Real)
    (positiveSpeed : 0 < speed) :
    first.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase =
      second.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase :=
  same_mean_splitting_preserves_full_coherent_response _ _
    (same_space_means_have_the_same_mean_splitting _ _ same) _ _ _ _ _ positiveSpeed

theorem same_mean_splitting_preserves_positive_velocity_average
    (first second : SourceFreeRegionProfile) (same : first.SameMeanSplittingAt second)
    (readout : MolecularBeamVelocityAverageReadout)
    (weight : readout.NormalizedMolecularBeamWeightAt)
    (positiveSpeedScale : 0 < readout.mostProbableSpeedValue)
    (drive : Real) (sineMixing cosineMixing pulsePhase : Real -> Real) :
    readout.weightedIntegralValueAt (fun y =>
      MolecularBeamVelocityAverageReadout.molecularBeamWeightAt y *
        first.coherentTransitionProbability drive (readout.mostProbableSpeedValue * y)
          (sineMixing y) (cosineMixing y) (pulsePhase y)) =
    readout.weightedIntegralValueAt (fun y =>
      MolecularBeamVelocityAverageReadout.molecularBeamWeightAt y *
        second.coherentTransitionProbability drive (readout.mostProbableSpeedValue * y)
          (sineMixing y) (cosineMixing y) (pulsePhase y)) := by
  have equalOnSupport : ∀ y : Real, 0 < y ->
      first.coherentTransitionProbability drive (readout.mostProbableSpeedValue * y)
          (sineMixing y) (cosineMixing y) (pulsePhase y) =
        second.coherentTransitionProbability drive (readout.mostProbableSpeedValue * y)
          (sineMixing y) (cosineMixing y) (pulsePhase y) := by
    intro y positive
    exact same_mean_splitting_preserves_full_coherent_response _ _ same _ _ _ _ _
      (mul_pos positiveSpeedScale positive)
  rw [weight.2.2 _, weight.2.2 _]
  apply MolecularBeamVelocityAverageReadout.integral_eq_on_positive_support
  intro y positive
  rw [equalOnSupport y positive]

theorem same_space_means_preserve_positive_velocity_average
    (first second : SourceFreeRegionProfile) (same : first.SameSpaceMeansAt second)
    (readout : MolecularBeamVelocityAverageReadout)
    (weight : readout.NormalizedMolecularBeamWeightAt)
    (positiveSpeedScale : 0 < readout.mostProbableSpeedValue)
    (drive : Real) (sineMixing cosineMixing pulsePhase : Real -> Real) :
    readout.weightedIntegralValueAt (fun y =>
      MolecularBeamVelocityAverageReadout.molecularBeamWeightAt y *
        first.coherentTransitionProbability drive (readout.mostProbableSpeedValue * y)
          (sineMixing y) (cosineMixing y) (pulsePhase y)) =
    readout.weightedIntegralValueAt (fun y =>
      MolecularBeamVelocityAverageReadout.molecularBeamWeightAt y *
        second.coherentTransitionProbability drive (readout.mostProbableSpeedValue * y)
          (sineMixing y) (cosineMixing y) (pulsePhase y)) :=
  same_mean_splitting_preserves_positive_velocity_average _ _
    (same_space_means_have_the_same_mean_splitting _ _ same)
    readout weight positiveSpeedScale drive sineMixing cosineMixing pulsePhase

/-- Equations (8c-d), (9), and (11), with the source basis and speed domain
retained rather than hidden in an asserted mean-frequency calculation. -/
def LongitudinalSpaceMeanReductionAt (profile : SourceFreeRegionProfile) : Prop :=
  profile.CommonEnergyBasisAt ∧
    ∀ speed : Real, 0 < speed ->
      (∀ i, profile.timeMeanEnergy speed i = profile.spaceMeanEnergy i) ∧
      profile.laboratoryPropagator speed = diagonalPhaseMatrix
        (fun i => -profile.spaceMeanEnergy i * profile.transitTime speed /
          profile.reducedPlanckConstant) ∧
      ∀ drive : Real, profile.reducedDetuningPhase drive speed =
        (profile.meanTransitionAngularFrequency - drive) * profile.transitTime speed / 2

theorem source_profile_has_longitudinal_space_mean_reduction
    (profile : SourceFreeRegionProfile) (source : profile.CommonEnergyBasisAt) :
    profile.LongitudinalSpaceMeanReductionAt := by
  refine ⟨source, ?_⟩
  intro speed positive
  refine ⟨fun i => time_mean_equals_space_mean_at_constant_speed _ _ source positive i,
    ?_, fun drive => reduced_phase_is_mean_detuning_times_half_transit _ _ _ source positive⟩
  rw [laboratory_propagator_is_accumulated_phase]
  congr 1
  funext i
  exact accumulated_phase_uses_space_mean_energy _ _ source positive i

/-- Equality of the complete frequency-resolved coherent response also gives
equality after the same positive-speed beam average. It does not quantify over
changed pulse regions or transverse mixtures of different mean splittings. -/
def LongitudinalResponseInvariantAt (profile : SourceFreeRegionProfile) : Prop :=
  profile.CommonEnergyBasisAt ∧
    ∀ comparison : SourceFreeRegionProfile, profile.SameMeanSplittingAt comparison ->
      (∀ drive speed sineMixing cosineMixing pulsePhase : Real, 0 < speed ->
        profile.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase =
          comparison.coherentTransitionProbability drive speed sineMixing cosineMixing pulsePhase) ∧
      (∀ readout : MolecularBeamVelocityAverageReadout,
        readout.NormalizedMolecularBeamWeightAt -> 0 < readout.mostProbableSpeedValue ->
        ∀ (drive : Real) (sineMixing cosineMixing pulsePhase : Real -> Real),
          readout.weightedIntegralValueAt (fun y =>
            MolecularBeamVelocityAverageReadout.molecularBeamWeightAt y *
              profile.coherentTransitionProbability drive (readout.mostProbableSpeedValue * y)
                (sineMixing y) (cosineMixing y) (pulsePhase y)) =
          readout.weightedIntegralValueAt (fun y =>
            MolecularBeamVelocityAverageReadout.molecularBeamWeightAt y *
              comparison.coherentTransitionProbability drive (readout.mostProbableSpeedValue * y)
                (sineMixing y) (cosineMixing y) (pulsePhase y)))

theorem source_profile_has_longitudinal_response_invariance
    (profile : SourceFreeRegionProfile) (source : profile.CommonEnergyBasisAt) :
    profile.LongitudinalResponseInvariantAt := by
  refine ⟨source, ?_⟩
  intro comparison same
  exact ⟨same_mean_splitting_preserves_full_coherent_response _ _ same,
    fun readout weight positive drive sine cosine pulse =>
      same_mean_splitting_preserves_positive_velocity_average _ _ same
        readout weight positive drive sine cosine pulse⟩

def variableSpeedTimeMean (profile : SourceFreeRegionProfile)
    (speedAt : FreeRegionSegment -> Real) (i : Fin 2) : Real :=
  (profile.segments.map
      (fun segment => segment.energy i * segment.spatialLength / speedAt segment)).sum /
    (profile.segments.map (fun segment => segment.spatialLength / speedAt segment)).sum

def diagonalSegment (hbar length lower upper : Real) : FreeRegionSegment where
  spatialLength := length
  energy := ![lower, upper]
  angularGenerator := diagonalAngularGenerator (fun i => (![lower, upper] i) / hbar)

namespace Countermodels

def unequalSpeedProfile : SourceFreeRegionProfile where
  reducedPlanckConstant := 1
  segments := [diagonalSegment 1 1 0 1, diagonalSegment 1 1 0 3]

theorem variable_speed_changes_time_mean_even_with_common_energy_basis :
    unequalSpeedProfile.CommonEnergyBasisAt /\
      (∀ segment ∈ unequalSpeedProfile.segments, 0 < segment.energy 1) /\
      unequalSpeedProfile.variableSpeedTimeMean (fun segment => segment.energy 1) 1 = 3 / 2 /\
      unequalSpeedProfile.spaceMeanEnergy 1 = 2 /\
      ¬(unequalSpeedProfile.variableSpeedTimeMean (fun segment => segment.energy 1) 1 =
        unequalSpeedProfile.spaceMeanEnergy 1) := by
  norm_num [unequalSpeedProfile, CommonEnergyBasisAt, diagonalSegment,
    variableSpeedTimeMean, spaceMeanEnergy, spaceEnergyNumerator, totalLength]
  exact List.cons_ne_nil _ _

def uniformComparisonProfile : SourceFreeRegionProfile where
  reducedPlanckConstant := 1
  segments := [diagonalSegment 1 2 0 2]

theorem genuinely_different_longitudinal_profiles_have_the_same_space_means :
    unequalSpeedProfile.SameSpaceMeansAt uniformComparisonProfile ∧
      unequalSpeedProfile.segments ≠ uniformComparisonProfile.segments := by
  refine ⟨⟨variable_speed_changes_time_mean_even_with_common_energy_basis.1,
    ?_, rfl, ?_, ?_⟩, ?_⟩
  · norm_num [uniformComparisonProfile, CommonEnergyBasisAt, diagonalSegment]
  · norm_num [unequalSpeedProfile, uniformComparisonProfile, totalLength, diagonalSegment]
  · intro i
    fin_cases i <;> norm_num [unequalSpeedProfile, uniformComparisonProfile,
      spaceMeanEnergy, spaceEnergyNumerator, totalLength, diagonalSegment]
  · intro equalProfiles
    have equalLengths := congrArg List.length equalProfiles
    norm_num [unequalSpeedProfile, uniformComparisonProfile] at equalLengths

theorem different_longitudinal_profiles_preserve_the_entire_fringe
    (drive speed sineMixing cosineMixing pulsePhase : Real) (positiveSpeed : 0 < speed) :
    unequalSpeedProfile.coherentTransitionProbability
        drive speed sineMixing cosineMixing pulsePhase =
      uniformComparisonProfile.coherentTransitionProbability
        drive speed sineMixing cosineMixing pulsePhase :=
  same_space_means_preserve_full_coherent_response _ _
    genuinely_different_longitudinal_profiles_have_the_same_space_means.1
    _ _ _ _ _ positiveSpeed

def commonEnergyShiftProfile : SourceFreeRegionProfile where
  reducedPlanckConstant := 1
  segments := [diagonalSegment 1 2 5 7]

theorem common_energy_shift_preserves_splitting_but_not_both_means :
    uniformComparisonProfile.SameMeanSplittingAt commonEnergyShiftProfile ∧
      ¬uniformComparisonProfile.SameSpaceMeansAt commonEnergyShiftProfile := by
  refine ⟨⟨?_, ?_, rfl, ?_, ?_⟩, ?_⟩
  · norm_num [uniformComparisonProfile, CommonEnergyBasisAt, diagonalSegment]
  · norm_num [commonEnergyShiftProfile, CommonEnergyBasisAt, diagonalSegment]
  · norm_num [uniformComparisonProfile, commonEnergyShiftProfile, totalLength, diagonalSegment]
  · norm_num [uniformComparisonProfile, commonEnergyShiftProfile,
      meanTransitionAngularFrequency, spaceMeanEnergy, spaceEnergyNumerator,
      totalLength, diagonalSegment]
  · intro same
    have lower := same.2.2.2.2 0
    norm_num [uniformComparisonProfile, commonEnergyShiftProfile,
      spaceMeanEnergy, spaceEnergyNumerator, totalLength, diagonalSegment] at lower

theorem common_energy_shift_preserves_the_entire_fringe
    (drive speed sineMixing cosineMixing pulsePhase : Real) (positiveSpeed : 0 < speed) :
    uniformComparisonProfile.coherentTransitionProbability
        drive speed sineMixing cosineMixing pulsePhase =
      commonEnergyShiftProfile.coherentTransitionProbability
        drive speed sineMixing cosineMixing pulsePhase :=
  same_mean_splitting_preserves_full_coherent_response _ _
    common_energy_shift_preserves_splitting_but_not_both_means.1 _ _ _ _ _ positiveSpeed

def misalignedStaticSegment : FreeRegionSegment where
  spatialLength := Real.pi / 2
  energy := ![-1, 1]
  angularGenerator := CoherentTwoState.rotatingGenerator 1 0 2

def misalignedStaticProfile : SourceFreeRegionProfile where
  reducedPlanckConstant := 1
  segments := [misalignedStaticSegment]

theorem misaligned_static_segment_has_its_declared_energy_spectrum :
    misalignedStaticSegment.angularGenerator.mulVec ![1, -1] =
        (misalignedStaticSegment.energy 0 : Complex) •
          (![1, -1] : CoherentTwoState.StateVector) ∧
      misalignedStaticSegment.angularGenerator.mulVec ![1, 1] =
        (misalignedStaticSegment.energy 1 : Complex) •
          (![1, 1] : CoherentTwoState.StateVector) := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [misalignedStaticSegment, CoherentTwoState.rotatingGenerator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem a_static_hamiltonian_need_not_preserve_the_source_energy_basis :
    (CoherentTwoState.rotatingGenerator 1 0 2).IsHermitian /\
    CoherentTwoState.SolvesSchrodingerAt (CoherentTwoState.rotatingGenerator 1 0 2)
      (fun time => (CoherentTwoState.pulseMatrix 1 0 time).mulVec
        CoherentTwoState.lowerState) /\
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseMatrix 1 0 (Real.pi / 2)) CoherentTwoState.lowerState
      ((CoherentTwoState.pulseMatrix 1 0 (Real.pi / 2)).mulVec CoherentTwoState.lowerState) 1 /\
    ¬misalignedStaticProfile.CommonEnergyBasisAt := by
  refine ⟨CoherentTwoState.rotating_generator_is_hermitian _ _ _, ?_, ?_, ?_⟩
  · simpa using CoherentTwoState.pulse_solves_schrodinger
      1 0 2 (by norm_num) CoherentTwoState.lowerState
  · simpa using CoherentTwoState.single_pulse_realizes_coherent_transition
      1 0 (Real.pi / 2) (by norm_num)
  · intro source
    have generator := (source.2.2 misalignedStaticSegment
      (by simp [misalignedStaticProfile])).2
    have offDiagonal := congrArg (fun matrix : CoherentTwoState.Operator => matrix 0 1) generator
    norm_num [misalignedStaticSegment, CoherentTwoState.rotatingGenerator,
      diagonalAngularGenerator] at offDiagonal

def onePathProfile (splitting : Real) : SourceFreeRegionProfile where
  reducedPlanckConstant := 1
  segments := [diagonalSegment 1 1 0 splitting]

theorem one_path_has_common_energy_basis (splitting : Real) :
    (onePathProfile splitting).CommonEnergyBasisAt := by
  simp [onePathProfile, CommonEnergyBasisAt, diagonalSegment]

theorem one_path_reduced_phase (splitting drive : Real) :
    (onePathProfile splitting).reducedDetuningPhase drive 1 = (splitting - drive) / 2 := by
  simp [onePathProfile, reducedDetuningPhase, accumulatedPhase, timeEnergyNumerator,
    transitTime, segmentDuration, diagonalSegment]

theorem balanced_path_probability (splitting drive : Real) :
    (onePathProfile splitting).coherentTransitionProbability
      drive 1 1 0 (Real.pi / 4) = Real.cos ((splitting - drive) / 2) ^ 2 := by
  unfold coherentTransitionProbability
  rw [reduced_propagator_is_source_free_matrix, one_path_reduced_phase]
  change CoherentTwoState.transitionProbability
    ((CoherentTwoState.pulseFreePulseMatrix _ _ _ _).mulVec _) = _
  rw [CoherentTwoState.pulse_free_pulse_transition_probability]
  norm_num [div_pow, Real.sq_sqrt]
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

theorem transverse_phase_spread_changes_the_averaged_fringe :
    (onePathProfile (Real.pi / 2)).CommonEnergyBasisAt /\
    (onePathProfile (3 * Real.pi / 2)).CommonEnergyBasisAt /\
    ((onePathProfile (Real.pi / 2)).spaceMeanEnergy 1 +
      (onePathProfile (3 * Real.pi / 2)).spaceMeanEnergy 1) / 2 =
      (onePathProfile Real.pi).spaceMeanEnergy 1 /\
    ((onePathProfile (Real.pi / 2)).coherentTransitionProbability
        Real.pi 1 1 0 (Real.pi / 4) +
      (onePathProfile (3 * Real.pi / 2)).coherentTransitionProbability
        Real.pi 1 1 0 (Real.pi / 4)) / 2 = 1 / 2 /\
    (onePathProfile Real.pi).coherentTransitionProbability
      Real.pi 1 1 0 (Real.pi / 4) = 1 /\
    ¬(((onePathProfile (Real.pi / 2)).coherentTransitionProbability
        Real.pi 1 1 0 (Real.pi / 4) +
      (onePathProfile (3 * Real.pi / 2)).coherentTransitionProbability
        Real.pi 1 1 0 (Real.pi / 4)) / 2 =
      (onePathProfile Real.pi).coherentTransitionProbability
        Real.pi 1 1 0 (Real.pi / 4)) := by
  have firstAngle : (Real.pi / 2 - Real.pi) / 2 = -(Real.pi / 4) := by ring
  have secondAngle : (3 * Real.pi / 2 - Real.pi) / 2 = Real.pi / 4 := by ring
  have first : (onePathProfile (Real.pi / 2)).coherentTransitionProbability
      Real.pi 1 1 0 (Real.pi / 4) = 1 / 2 := by
    rw [balanced_path_probability, firstAngle]
    norm_num [div_pow, Real.sq_sqrt]
  have second : (onePathProfile (3 * Real.pi / 2)).coherentTransitionProbability
      Real.pi 1 1 0 (Real.pi / 4) = 1 / 2 := by
    rw [balanced_path_probability, secondAngle]
    norm_num [div_pow, Real.sq_sqrt]
  have center : (onePathProfile Real.pi).coherentTransitionProbability
      Real.pi 1 1 0 (Real.pi / 4) = 1 := by
    rw [balanced_path_probability]
    norm_num
  refine ⟨one_path_has_common_energy_basis _, one_path_has_common_energy_basis _,
    ?_, ?_, center, ?_⟩
  · simp [onePathProfile, spaceMeanEnergy, spaceEnergyNumerator, totalLength,
      diagonalSegment]
    ring
  · rw [first, second]
    norm_num
  · rw [first, second, center]
    norm_num

theorem transverse_mean_does_not_determine_coherent_response :
    ¬TransverseMeanDeterminesCoherentResponse := by
  intro universal
  have equality := universal (onePathProfile (Real.pi / 2))
    (onePathProfile (3 * Real.pi / 2)) (onePathProfile Real.pi)
    (one_path_has_common_energy_basis _) (one_path_has_common_energy_basis _)
    (one_path_has_common_energy_basis _) rfl rfl
    (by simp [onePathProfile, totalLength, diagonalSegment])
    (by simp [onePathProfile, totalLength, diagonalSegment])
    (by intro i; fin_cases i <;>
        simp [onePathProfile, spaceMeanEnergy, spaceEnergyNumerator,
          totalLength, diagonalSegment]; ring)
    Real.pi 1 1 0 (Real.pi / 4) (by norm_num) (by norm_num)
  exact transverse_phase_spread_changes_the_averaged_fringe.2.2.2.2.2 equality

end Countermodels

end
end SourceFreeRegionProfile

/-- Numerical source parameters for a frequency-resolved equation-(12)
beam. Pulse and free-region detunings remain independent physical quantities. -/
structure SourceBeamParameters where
  oscillatingCoupling : Real
  interactionDetuning : Real
  freeDetuning : Real
  pulseRegionLength : Real
  freeRegionLength : Real
  mostProbableSpeed : Real

namespace SourceBeamParameters

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter MolecularBeamVelocityAverageReadout
open scoped BigOperators

noncomputable section

def PhysicalParametersAt (parameters : SourceBeamParameters) : Prop :=
  parameters.oscillatingCoupling ≠ 0 ∧ 0 < parameters.pulseRegionLength ∧
    0 < parameters.freeRegionLength ∧ 0 < parameters.mostProbableSpeed

/-- The signed source parameter 2 b l / alpha. Selecting the positive
prescription fixes the corresponding coupling convention. -/
def pulseArea (parameters : SourceBeamParameters) : Real :=
  2 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
    parameters.mostProbableSpeed

/-- Equation (19) with the same normalized positive-speed beam measure. -/
def equationNineteenAverage (area : Real) : Real :=
  sourceAverage (fun y => Real.sin (area / y) ^ 2)

def withPulseArea (parameters : SourceBeamParameters) (area : Real) : SourceBeamParameters :=
  { parameters with oscillatingCoupling :=
      area * parameters.mostProbableSpeed / (2 * parameters.pulseRegionLength) }

theorem replacing_the_pulse_area_retains_its_physical_definition
    (parameters : SourceBeamParameters) (physical : parameters.PhysicalParametersAt)
    (area : Real) : (parameters.withPulseArea area).pulseArea = area := by
  have lengthNonzero := ne_of_gt physical.2.1
  have speedNonzero := ne_of_gt physical.2.2.2
  dsimp [withPulseArea, pulseArea]
  field_simp

theorem a_positive_area_replacement_has_physical_parameters
    (parameters : SourceBeamParameters) (physical : parameters.PhysicalParametersAt)
    (area : Real) (positive : 0 < area) :
    (parameters.withPulseArea area).PhysicalParametersAt := by
  refine ⟨ne_of_gt ?_, physical.2⟩
  change 0 < area * parameters.mostProbableSpeed / (2 * parameters.pulseRegionLength)
  exact div_pos (mul_pos positive physical.2.2.2) (mul_pos (by norm_num) physical.2.1)

theorem replacing_by_the_same_area_preserves_the_actual_parameters
    (parameters : SourceBeamParameters) (physical : parameters.PhysicalParametersAt) :
    parameters.withPulseArea parameters.pulseArea = parameters := by
  have lengthNonzero := ne_of_gt physical.2.1
  have speedNonzero := ne_of_gt physical.2.2.2
  have coupling : parameters.pulseArea * parameters.mostProbableSpeed /
      (2 * parameters.pulseRegionLength) = parameters.oscillatingCoupling := by
    dsimp [pulseArea]
    field_simp
  unfold withPulseArea
  rw [coupling]

def generalizedFrequency (parameters : SourceBeamParameters) : Real :=
  Real.sqrt (parameters.interactionDetuning ^ 2 + (2 * parameters.oscillatingCoupling) ^ 2)

def mixingSine (parameters : SourceBeamParameters) : Real :=
  2 * parameters.oscillatingCoupling / parameters.generalizedFrequency

def mixingCosine (parameters : SourceBeamParameters) : Real :=
  parameters.interactionDetuning / parameters.generalizedFrequency

def pulsePhaseAt (parameters : SourceBeamParameters) (y : Real) : Real :=
  parameters.generalizedFrequency * parameters.pulseRegionLength /
    (2 * parameters.mostProbableSpeed * y)

def freePhaseAt (parameters : SourceBeamParameters) (y : Real) : Real :=
  parameters.freeDetuning * parameters.freeRegionLength /
    (2 * parameters.mostProbableSpeed * y)

def exactProbabilityAt (parameters : SourceBeamParameters) (y : Real) : Real :=
  CoherentTwoState.transitionProbability
    ((CoherentTwoState.pulseFreePulseMatrix parameters.mixingSine parameters.mixingCosine
      (parameters.pulsePhaseAt y) (parameters.freePhaseAt y)).mulVec CoherentTwoState.lowerState)

def exactAverage (parameters : SourceBeamParameters) : Real :=
  sourceAverage parameters.exactProbabilityAt

/-- Equation (14)'s pulse-resonant replacement, before velocity averaging. -/
def nearProbabilityAt (parameters : SourceBeamParameters) (y : Real) : Real :=
  Real.sin (2 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
      (parameters.mostProbableSpeed * y)) ^ 2 * Real.cos (parameters.freePhaseAt y) ^ 2

def nearAverage (parameters : SourceBeamParameters) : Real :=
  sourceAverage parameters.nearProbabilityAt

/-- Equation (15)'s dephased replacement. It is not the exact coherent
probability at an arbitrary frequency. -/
def farProbabilityAt (parameters : SourceBeamParameters) (y : Real) : Real :=
  2 * parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2 *
    (1 - parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2)

def farAverage (parameters : SourceBeamParameters) : Real :=
  sourceAverage parameters.farProbabilityAt

theorem near_average_is_equation_fourteen_integral (parameters : SourceBeamParameters) :
    parameters.nearAverage = 2 * sourceIntegral (fun y =>
      Real.exp (-(y ^ 2)) * y ^ 3 *
        Real.sin (2 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
          (parameters.mostProbableSpeed * y)) ^ 2 * Real.cos (parameters.freePhaseAt y) ^ 2) := by
  unfold nearAverage sourceAverage sourceIntegral nearProbabilityAt
  have integrand : (fun y : Real => molecularBeamWeightAt y *
      (Real.sin (2 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
        (parameters.mostProbableSpeed * y)) ^ 2 * Real.cos (parameters.freePhaseAt y) ^ 2)) =
      fun y => 2 * (Real.exp (-(y ^ 2)) * y ^ 3 *
        Real.sin (2 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
          (parameters.mostProbableSpeed * y)) ^ 2 * Real.cos (parameters.freePhaseAt y) ^ 2) := by
    funext y
    unfold molecularBeamWeightAt
    ring
  rw [integrand, integral_const_mul]

theorem far_average_is_equation_fifteen_integral (parameters : SourceBeamParameters) :
    parameters.farAverage = 4 * parameters.mixingSine ^ 2 * sourceIntegral (fun y =>
      Real.exp (-(y ^ 2)) * y ^ 3 * Real.sin (parameters.pulsePhaseAt y) ^ 2 *
        (1 - parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2)) := by
  unfold farAverage sourceAverage sourceIntegral farProbabilityAt
  have integrand : (fun y : Real => molecularBeamWeightAt y *
      (2 * parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2 *
        (1 - parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2))) =
      fun y => (4 * parameters.mixingSine ^ 2) *
        (Real.exp (-(y ^ 2)) * y ^ 3 * Real.sin (parameters.pulsePhaseAt y) ^ 2 *
          (1 - parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2)) := by
    funext y
    unfold molecularBeamWeightAt
    ring
  rw [integrand, integral_const_mul]

def cosineEnvelopeAt (parameters : SourceBeamParameters) (y : Real) : Real :=
  2 * parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2 *
    (Real.cos (parameters.pulsePhaseAt y) ^ 2 -
      parameters.mixingCosine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2)

def sineEnvelopeAt (parameters : SourceBeamParameters) (y : Real) : Real :=
  -4 * parameters.mixingSine ^ 2 * parameters.mixingCosine *
    Real.sin (parameters.pulsePhaseAt y) ^ 3 * Real.cos (parameters.pulsePhaseAt y)

def cosineOscillatoryAt (parameters : SourceBeamParameters) (y : Real) : Real :=
  parameters.cosineEnvelopeAt y * Real.cos (2 * parameters.freePhaseAt y)

def sineOscillatoryAt (parameters : SourceBeamParameters) (y : Real) : Real :=
  parameters.sineEnvelopeAt y * Real.sin (2 * parameters.freePhaseAt y)

/-- These are envelope-weighted moments. Plain averages of a sine or cosine
do not justify discarding their correlations with the velocity-dependent pulse. -/
def cosineDephasingMoment (parameters : SourceBeamParameters) : Real :=
  sourceAverage parameters.cosineOscillatoryAt

def sineDephasingMoment (parameters : SourceBeamParameters) : Real :=
  sourceAverage parameters.sineOscillatoryAt

theorem generalized_frequency_positive (parameters : SourceBeamParameters)
    (coupling : parameters.oscillatingCoupling ≠ 0) : 0 < parameters.generalizedFrequency := by
  apply Real.sqrt_pos.2
  have nonzero : 2 * parameters.oscillatingCoupling ≠ 0 := mul_ne_zero (by norm_num) coupling
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero nonzero)

theorem mixing_is_normalized (parameters : SourceBeamParameters)
    (coupling : parameters.oscillatingCoupling ≠ 0) :
    parameters.mixingSine ^ 2 + parameters.mixingCosine ^ 2 = 1 := by
  have positive := parameters.generalized_frequency_positive coupling
  have square : parameters.generalizedFrequency ^ 2 =
      parameters.interactionDetuning ^ 2 + (2 * parameters.oscillatingCoupling) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold mixingSine mixingCosine
  rw [div_pow, div_pow, ← add_div, add_comm, ← square]
  exact div_self (pow_ne_zero 2 (ne_of_gt positive))

theorem exact_probability_is_equation_twelve (parameters : SourceBeamParameters) (y : Real) :
    parameters.exactProbabilityAt y =
      4 * parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2 *
        (Real.cos (parameters.freePhaseAt y) * Real.cos (parameters.pulsePhaseAt y) -
          parameters.mixingCosine * Real.sin (parameters.freePhaseAt y) *
            Real.sin (parameters.pulsePhaseAt y)) ^ 2 :=
  CoherentTwoState.pulse_free_pulse_transition_probability _ _ _ _

theorem exact_probability_is_admissible (parameters : SourceBeamParameters)
    (coupling : parameters.oscillatingCoupling ≠ 0) (y : Real) :
    0 ≤ parameters.exactProbabilityAt y ∧ parameters.exactProbabilityAt y ≤ 1 := by
  exact CoherentTwoState.nonvacuous_transition_probability_is_admissible _ _ _ _
    ⟨CoherentTwoState.pulse_free_pulse_is_unitary _ _ _ _ (parameters.mixing_is_normalized coupling),
      CoherentTwoState.lower_state_is_normalized, rfl, rfl⟩

theorem exact_probability_measurable (parameters : SourceBeamParameters) :
    Measurable parameters.exactProbabilityAt := by
  have formula : parameters.exactProbabilityAt = fun y =>
      4 * parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2 *
        (Real.cos (parameters.freePhaseAt y) * Real.cos (parameters.pulsePhaseAt y) -
          parameters.mixingCosine * Real.sin (parameters.freePhaseAt y) *
            Real.sin (parameters.pulsePhaseAt y)) ^ 2 :=
    funext (parameters.exact_probability_is_equation_twelve)
  rw [formula]
  unfold pulsePhaseAt freePhaseAt
  fun_prop

theorem exact_weighted_probability_integrable (parameters : SourceBeamParameters)
    (coupling : parameters.oscillatingCoupling ≠ 0) :
    Integrable (fun y => molecularBeamWeightAt y * parameters.exactProbabilityAt y) speedMeasure := by
  apply integrable_weighted_bounded_response _ parameters.exact_probability_measurable 1
  intro y _positive
  rw [abs_of_nonneg (parameters.exact_probability_is_admissible coupling y).1]
  exact (parameters.exact_probability_is_admissible coupling y).2

theorem exact_average_is_admissible (parameters : SourceBeamParameters)
    (coupling : parameters.oscillatingCoupling ≠ 0) :
    0 ≤ parameters.exactAverage ∧ parameters.exactAverage ≤ 1 :=
  source_average_admissible _ parameters.exact_probability_measurable
    (fun y _ => parameters.exact_probability_is_admissible coupling y)

theorem near_probability_measurable (parameters : SourceBeamParameters) :
    Measurable parameters.nearProbabilityAt := by
  unfold nearProbabilityAt freePhaseAt
  fun_prop

theorem near_probability_is_admissible (parameters : SourceBeamParameters) (y : Real) :
    0 ≤ parameters.nearProbabilityAt y ∧ parameters.nearProbabilityAt y ≤ 1 := by
  have sine := Real.sin_sq_le_one
    (2 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
      (parameters.mostProbableSpeed * y))
  have cosine := Real.cos_sq_le_one (parameters.freePhaseAt y)
  exact ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _),
    mul_le_one₀ sine (sq_nonneg _) cosine⟩

theorem near_weighted_probability_integrable (parameters : SourceBeamParameters) :
    Integrable (fun y => molecularBeamWeightAt y * parameters.nearProbabilityAt y) speedMeasure := by
  apply integrable_weighted_bounded_response _ parameters.near_probability_measurable 1
  intro y _positive
  rw [abs_of_nonneg (parameters.near_probability_is_admissible y).1]
  exact (parameters.near_probability_is_admissible y).2

theorem exact_pulse_resonance_gives_the_near_probability
    (parameters : SourceBeamParameters) (physical : parameters.PhysicalParametersAt)
    (resonant : parameters.interactionDetuning = 0) (y : Real) (positiveSpeed : 0 < y) :
    parameters.exactProbabilityAt y = parameters.nearProbabilityAt y := by
  have normalized := parameters.mixing_is_normalized physical.1
  have cosineZero : parameters.mixingCosine = 0 := by simp [mixingCosine, resonant]
  have sineSquare : parameters.mixingSine ^ 2 = 1 := by simpa [cosineZero] using normalized
  have frequency : parameters.generalizedFrequency = |2 * parameters.oscillatingCoupling| := by
    simp [generalizedFrequency, resonant, Real.sqrt_sq_eq_abs]
  have scaleNonzero := ne_of_gt physical.2.2.2
  have speedNonzero := ne_of_gt positiveSpeed
  have doublePhase : 2 * parameters.pulsePhaseAt y =
      |2 * parameters.oscillatingCoupling| * parameters.pulseRegionLength /
        (parameters.mostProbableSpeed * y) := by
    rw [pulsePhaseAt, frequency]
    field_simp
  have sinePhase : Real.sin (2 * parameters.pulsePhaseAt y) ^ 2 =
      Real.sin (2 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
        (parameters.mostProbableSpeed * y)) ^ 2 := by
    rw [doublePhase]
    by_cases positive : 0 ≤ 2 * parameters.oscillatingCoupling
    · rw [abs_of_nonneg positive]
    · rw [abs_of_neg (lt_of_not_ge positive), neg_mul, neg_div, Real.sin_neg, neg_sq]
  rw [exact_probability_is_equation_twelve, cosineZero, sineSquare]
  unfold nearProbabilityAt
  rw [← sinePhase, Real.sin_two_mul]
  ring

theorem double_resonance_uses_the_physical_pulse_area
    (parameters : SourceBeamParameters) (physical : parameters.PhysicalParametersAt)
    (pulseResonance : parameters.interactionDetuning = 0)
    (freeResonance : parameters.freeDetuning = 0) (y : Real) (positive : 0 < y) :
    parameters.exactProbabilityAt y = Real.sin (parameters.pulseArea / y) ^ 2 := by
  rw [parameters.exact_pulse_resonance_gives_the_near_probability physical pulseResonance y positive]
  simp [nearProbabilityAt, freePhaseAt, freeResonance, pulseArea, div_div]

theorem double_resonance_derives_equation_nineteen
    (parameters : SourceBeamParameters) (physical : parameters.PhysicalParametersAt)
    (pulseResonance : parameters.interactionDetuning = 0)
    (freeResonance : parameters.freeDetuning = 0) :
    parameters.exactAverage = equationNineteenAverage parameters.pulseArea :=
  source_average_congr_on_positive_support _ _
    (parameters.double_resonance_uses_the_physical_pulse_area physical pulseResonance freeResonance)

theorem free_resonance_specializes_the_near_average_to_equation_nineteen
    (parameters : SourceBeamParameters) (freeResonance : parameters.freeDetuning = 0) :
    parameters.nearAverage = equationNineteenAverage parameters.pulseArea := by
  apply source_average_congr_on_positive_support
  intro y _positive
  simp [nearProbabilityAt, freePhaseAt, freeResonance, pulseArea, div_div]

theorem far_probability_measurable (parameters : SourceBeamParameters) :
    Measurable parameters.farProbabilityAt := by
  unfold farProbabilityAt pulsePhaseAt
  fun_prop

theorem far_probability_is_admissible (parameters : SourceBeamParameters)
    (coupling : parameters.oscillatingCoupling ≠ 0) (y : Real) :
    0 ≤ parameters.farProbabilityAt y ∧ parameters.farProbabilityAt y ≤ 1 / 2 := by
  have single := CoherentTwoState.nonvacuous_transition_probability_is_admissible _ _ _ _
    (CoherentTwoState.single_pulse_realizes_coherent_transition parameters.mixingSine
      parameters.mixingCosine (parameters.pulsePhaseAt y) (parameters.mixing_is_normalized coupling))
  unfold farProbabilityAt
  constructor
  · nlinarith [sq_nonneg
      (parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2)]
  · nlinarith [sq_nonneg
      (parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2 - 1 / 2)]

theorem far_weighted_probability_integrable (parameters : SourceBeamParameters)
    (coupling : parameters.oscillatingCoupling ≠ 0) :
    Integrable (fun y => molecularBeamWeightAt y * parameters.farProbabilityAt y) speedMeasure := by
  apply integrable_weighted_bounded_response _ parameters.far_probability_measurable (1 / 2)
  intro y _positive
  rw [abs_of_nonneg (parameters.far_probability_is_admissible coupling y).1]
  exact (parameters.far_probability_is_admissible coupling y).2

theorem cosine_envelope_abs_bound (parameters : SourceBeamParameters) (y : Real) :
    |parameters.cosineEnvelopeAt y| ≤
      2 * parameters.mixingSine ^ 2 * (1 + parameters.mixingCosine ^ 2) := by
  have difference : |Real.cos (parameters.pulsePhaseAt y) ^ 2 -
      parameters.mixingCosine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2| ≤
      1 + parameters.mixingCosine ^ 2 := by
    calc
      _ ≤ |Real.cos (parameters.pulsePhaseAt y) ^ 2| +
          |parameters.mixingCosine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2| := abs_sub _ _
      _ = Real.cos (parameters.pulsePhaseAt y) ^ 2 +
          parameters.mixingCosine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      _ ≤ _ := add_le_add (Real.cos_sq_le_one _)
        (mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _))
  unfold cosineEnvelopeAt
  rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))]
  calc
    _ ≤ (2 * parameters.mixingSine ^ 2 * Real.sin (parameters.pulsePhaseAt y) ^ 2) *
        (1 + parameters.mixingCosine ^ 2) :=
      mul_le_mul_of_nonneg_left difference (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)) (by positivity)

theorem sine_envelope_abs_bound (parameters : SourceBeamParameters) (y : Real) :
    |parameters.sineEnvelopeAt y| ≤
      4 * parameters.mixingSine ^ 2 * |parameters.mixingCosine| := by
  calc
    _ = (4 * parameters.mixingSine ^ 2 * |parameters.mixingCosine|) *
        (|Real.sin (parameters.pulsePhaseAt y)| ^ 3 * |Real.cos (parameters.pulsePhaseAt y)|) := by
      simp only [sineEnvelopeAt, abs_mul, abs_pow, abs_neg, sq_abs]
      norm_num
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
        (abs_nonneg _) (Real.abs_cos_le_one _))

theorem cosine_oscillatory_integrable (parameters : SourceBeamParameters) :
    Integrable (fun y => molecularBeamWeightAt y * parameters.cosineOscillatoryAt y) speedMeasure := by
  apply integrable_weighted_bounded_response _
    (by unfold cosineOscillatoryAt cosineEnvelopeAt pulsePhaseAt freePhaseAt; fun_prop)
    (2 * parameters.mixingSine ^ 2 * (1 + parameters.mixingCosine ^ 2))
  intro y _positive
  rw [cosineOscillatoryAt, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (parameters.cosine_envelope_abs_bound y)

theorem sine_oscillatory_integrable (parameters : SourceBeamParameters) :
    Integrable (fun y => molecularBeamWeightAt y * parameters.sineOscillatoryAt y) speedMeasure := by
  apply integrable_weighted_bounded_response _
    (by unfold sineOscillatoryAt sineEnvelopeAt pulsePhaseAt freePhaseAt; fun_prop)
    (4 * parameters.mixingSine ^ 2 * |parameters.mixingCosine|)
  intro y _positive
  rw [sineOscillatoryAt, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (parameters.sine_envelope_abs_bound y)

theorem exact_probability_decomposes_into_dephased_and_oscillatory_parts
    (parameters : SourceBeamParameters) (coupling : parameters.oscillatingCoupling ≠ 0)
    (y : Real) :
    parameters.exactProbabilityAt y = parameters.farProbabilityAt y +
      parameters.cosineEnvelopeAt y * Real.cos (2 * parameters.freePhaseAt y) +
      parameters.sineEnvelopeAt y * Real.sin (2 * parameters.freePhaseAt y) := by
  rw [exact_probability_is_equation_twelve]
  have normalized := parameters.mixing_is_normalized coupling
  have pulse := Real.sin_sq_add_cos_sq (parameters.pulsePhaseAt y)
  have free := Real.sin_sq_add_cos_sq (parameters.freePhaseAt y)
  unfold farProbabilityAt cosineEnvelopeAt sineEnvelopeAt
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have cosineMixing : parameters.mixingCosine ^ 2 = 1 - parameters.mixingSine ^ 2 := by
    linarith
  have pulseCosine : Real.cos (parameters.pulsePhaseAt y) ^ 2 =
      1 - Real.sin (parameters.pulsePhaseAt y) ^ 2 := by linarith
  have freeCosine : Real.cos (parameters.freePhaseAt y) ^ 2 =
      1 - Real.sin (parameters.freePhaseAt y) ^ 2 := by linarith
  ring_nf
  simp only [cosineMixing, pulseCosine, freeCosine]
  ring

theorem exact_average_retains_both_weighted_dephasing_moments
    (parameters : SourceBeamParameters) (coupling : parameters.oscillatingCoupling ≠ 0) :
    parameters.exactAverage = parameters.farAverage +
      parameters.cosineDephasingMoment + parameters.sineDephasingMoment := by
  have decomposition : ∀ y : Real, 0 < y -> parameters.exactProbabilityAt y =
      (parameters.farProbabilityAt y + parameters.cosineOscillatoryAt y) +
        parameters.sineOscillatoryAt y := by
    intro y _
    exact parameters.exact_probability_decomposes_into_dephased_and_oscillatory_parts coupling y
  change sourceAverage parameters.exactProbabilityAt = _
  rw [source_average_congr_on_positive_support _ _ decomposition]
  rw [source_average_add _ _ (by simpa only [mul_add] using
      (parameters.far_weighted_probability_integrable coupling).add parameters.cosine_oscillatory_integrable)
      parameters.sine_oscillatory_integrable,
    source_average_add _ _ (parameters.far_weighted_probability_integrable coupling)
      parameters.cosine_oscillatory_integrable]
  rfl

def freePhaseScale (parameters : SourceBeamParameters) : Real :=
  parameters.freeDetuning * parameters.freeRegionLength / parameters.mostProbableSpeed

def generalizedPulseScale (parameters : SourceBeamParameters) : Real :=
  parameters.generalizedFrequency * parameters.pulseRegionLength / parameters.mostProbableSpeed

def nearCosineCoefficients : Fin 5 -> Real := ![1 / 4, -1 / 8, -1 / 8, 1 / 4, -1 / 4]

def nearCosineScales (parameters : SourceBeamParameters) : Fin 5 -> Real :=
  ![0, parameters.freePhaseScale + 2 * parameters.pulseArea,
    parameters.freePhaseScale - 2 * parameters.pulseArea,
    parameters.freePhaseScale, 2 * parameters.pulseArea]

def equationSeventeenValue (parameters : SourceBeamParameters) : Real :=
  1 / 4 - 1 / 4 * cosineIntegral
      ((parameters.freeDetuning * parameters.freeRegionLength +
        4 * parameters.oscillatingCoupling * parameters.pulseRegionLength) /
        parameters.mostProbableSpeed) -
    1 / 4 * cosineIntegral
      ((parameters.freeDetuning * parameters.freeRegionLength -
        4 * parameters.oscillatingCoupling * parameters.pulseRegionLength) /
        parameters.mostProbableSpeed) +
    1 / 2 * cosineIntegral parameters.freePhaseScale -
    1 / 2 * cosineIntegral
      (4 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
        parameters.mostProbableSpeed)

theorem near_trigonometric_harmonics (pulse free : Real) :
    Real.sin pulse ^ 2 * Real.cos free ^ 2 =
      1 / 4 - 1 / 8 * Real.cos (2 * free + 2 * pulse) -
        1 / 8 * Real.cos (2 * free - 2 * pulse) +
        1 / 4 * Real.cos (2 * free) - 1 / 4 * Real.cos (2 * pulse) := by
  rw [Real.sin_sq_eq_half_sub, Real.cos_sq]
  simp only [Real.cos_add, Real.cos_sub]
  ring

theorem near_probability_is_source_cosine_sum
    (parameters : SourceBeamParameters) (positiveScale : 0 < parameters.mostProbableSpeed)
    (y : Real) (positiveSpeed : 0 < y) :
    parameters.nearProbabilityAt y =
      ∑ i : Fin 5, nearCosineCoefficients i * Real.cos (parameters.nearCosineScales i / y) := by
  have scaleNonzero := ne_of_gt positiveScale
  have speedNonzero := ne_of_gt positiveSpeed
  have pulse : 2 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
      (parameters.mostProbableSpeed * y) = parameters.pulseArea / y := by
    simp [pulseArea, div_div]
  have free : parameters.freePhaseAt y = parameters.freePhaseScale / (2 * y) := by
    unfold freePhaseAt freePhaseScale
    field_simp
  rw [nearProbabilityAt, pulse, free, near_trigonometric_harmonics]
  have plus : 2 * (parameters.freePhaseScale / (2 * y)) +
      2 * (parameters.pulseArea / y) =
      (parameters.freePhaseScale + 2 * parameters.pulseArea) / y := by field_simp
  have minus : 2 * (parameters.freePhaseScale / (2 * y)) -
      2 * (parameters.pulseArea / y) =
      (parameters.freePhaseScale - 2 * parameters.pulseArea) / y := by field_simp
  have freeDouble : 2 * (parameters.freePhaseScale / (2 * y)) =
      parameters.freePhaseScale / y := by field_simp
  have pulseDouble : 2 * (parameters.pulseArea / y) =
      (2 * parameters.pulseArea) / y := by ring
  rw [plus, minus, freeDouble, pulseDouble]
  simp [nearCosineCoefficients, nearCosineScales, Fin.sum_univ_succ]
  ring

theorem near_average_is_printed_equation_seventeen
    (parameters : SourceBeamParameters) (positiveScale : 0 < parameters.mostProbableSpeed) :
    parameters.nearAverage = parameters.equationSeventeenValue := by
  have pointwise := parameters.near_probability_is_source_cosine_sum positiveScale
  change sourceAverage parameters.nearProbabilityAt = _
  rw [source_average_congr_on_positive_support _ _ pointwise, source_average_cosine_sum]
  have plus : parameters.freePhaseScale + 2 * parameters.pulseArea =
      (parameters.freeDetuning * parameters.freeRegionLength +
        4 * parameters.oscillatingCoupling * parameters.pulseRegionLength) /
        parameters.mostProbableSpeed := by unfold freePhaseScale pulseArea; ring
  have minus : parameters.freePhaseScale - 2 * parameters.pulseArea =
      (parameters.freeDetuning * parameters.freeRegionLength -
        4 * parameters.oscillatingCoupling * parameters.pulseRegionLength) /
        parameters.mostProbableSpeed := by unfold freePhaseScale pulseArea; ring
  have twice : 2 * parameters.pulseArea =
      4 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
        parameters.mostProbableSpeed := by unfold pulseArea; ring
  simp only [nearCosineCoefficients, nearCosineScales, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, cosine_integral_zero, add_zero]
  rw [plus, minus, twice]
  unfold equationSeventeenValue
  ring

def farCosineCoefficients (parameters : SourceBeamParameters) : Fin 3 -> Real :=
  ![parameters.mixingSine ^ 2 * (1 - 3 / 4 * parameters.mixingSine ^ 2),
    -parameters.mixingSine ^ 2 * parameters.mixingCosine ^ 2,
    -parameters.mixingSine ^ 4 / 4]

def farCosineScales (parameters : SourceBeamParameters) : Fin 3 -> Real :=
  ![0, parameters.generalizedPulseScale, 2 * parameters.generalizedPulseScale]

def derivedFarHarmonicValue (parameters : SourceBeamParameters) : Real :=
  parameters.mixingSine ^ 2 * (1 - 3 / 4 * parameters.mixingSine ^ 2) -
    1 / 2 * (2 * parameters.mixingSine * parameters.mixingCosine) ^ 2 *
      cosineIntegral parameters.generalizedPulseScale -
    1 / 2 * parameters.mixingSine ^ 4 *
      cosineIntegral (2 * parameters.generalizedFrequency * parameters.pulseRegionLength /
        parameters.mostProbableSpeed)

/-- The literal final argument printed in equation (18) is `al/(2 alpha)`.
The independently derived equation-(15) reduction instead uses `2al/alpha`. -/
def printedEquationEighteenValue (parameters : SourceBeamParameters) : Real :=
  parameters.mixingSine ^ 2 * (1 - 3 / 4 * parameters.mixingSine ^ 2) -
    1 / 2 * (2 * parameters.mixingSine * parameters.mixingCosine) ^ 2 *
      cosineIntegral parameters.generalizedPulseScale -
    1 / 2 * parameters.mixingSine ^ 4 *
      cosineIntegral (parameters.generalizedFrequency * parameters.pulseRegionLength /
        (2 * parameters.mostProbableSpeed))

theorem sine_fourth_harmonics (x : Real) :
    Real.sin x ^ 4 = 3 / 8 - Real.cos (2 * x) / 2 + Real.cos (4 * x) / 8 := by
  calc
    _ = (Real.sin x ^ 2) ^ 2 := by ring
    _ = (1 / 2 - Real.cos (2 * x) / 2) ^ 2 := by rw [Real.sin_sq_eq_half_sub]
    _ = 1 / 4 - Real.cos (2 * x) / 2 + Real.cos (2 * x) ^ 2 / 4 := by ring
    _ = _ := by
      rw [Real.cos_sq, show 2 * (2 * x) = 4 * x by ring]
      ring

theorem far_trigonometric_harmonics (s c x : Real) (normalized : s ^ 2 + c ^ 2 = 1) :
    2 * s ^ 2 * Real.sin x ^ 2 * (1 - s ^ 2 * Real.sin x ^ 2) =
      s ^ 2 * (1 - 3 / 4 * s ^ 2) - s ^ 2 * c ^ 2 * Real.cos (2 * x) -
        s ^ 4 / 4 * Real.cos (4 * x) := by
  have cosMixing : c ^ 2 = 1 - s ^ 2 := by linarith
  calc
    _ = 2 * s ^ 2 * Real.sin x ^ 2 - 2 * s ^ 4 * Real.sin x ^ 4 := by ring
    _ = _ := by rw [Real.sin_sq_eq_half_sub, sine_fourth_harmonics, cosMixing]; ring

theorem far_probability_is_source_cosine_sum
    (parameters : SourceBeamParameters) (physical : parameters.PhysicalParametersAt)
    (y : Real) (positiveSpeed : 0 < y) :
    parameters.farProbabilityAt y =
      ∑ i : Fin 3, parameters.farCosineCoefficients i * Real.cos (parameters.farCosineScales i / y) := by
  have scaleNonzero := ne_of_gt physical.2.2.2
  have speedNonzero := ne_of_gt positiveSpeed
  rw [farProbabilityAt, far_trigonometric_harmonics _ _ _ (parameters.mixing_is_normalized physical.1)]
  have twice : 2 * parameters.pulsePhaseAt y = parameters.generalizedPulseScale / y := by
    unfold pulsePhaseAt generalizedPulseScale
    field_simp
  have four : 4 * parameters.pulsePhaseAt y = (2 * parameters.generalizedPulseScale) / y := by
    unfold pulsePhaseAt generalizedPulseScale
    field_simp
    ring
  rw [twice, four]
  simp [farCosineCoefficients, farCosineScales, Fin.sum_univ_succ]
  ring

theorem far_average_has_the_derived_double_harmonic
    (parameters : SourceBeamParameters) (physical : parameters.PhysicalParametersAt) :
    parameters.farAverage = parameters.derivedFarHarmonicValue := by
  have pointwise := parameters.far_probability_is_source_cosine_sum physical
  change sourceAverage parameters.farProbabilityAt = _
  rw [source_average_congr_on_positive_support _ _ pointwise, source_average_cosine_sum]
  have twice : 2 * parameters.generalizedPulseScale =
      2 * parameters.generalizedFrequency * parameters.pulseRegionLength /
        parameters.mostProbableSpeed := by unfold generalizedPulseScale; ring
  simp only [farCosineCoefficients, farCosineScales, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, cosine_integral_zero, add_zero]
  rw [twice]
  unfold derivedFarHarmonicValue
  ring

theorem printed_equation_eighteen_differs_by_the_final_harmonic
    (parameters : SourceBeamParameters) :
    parameters.printedEquationEighteenValue - parameters.derivedFarHarmonicValue =
      parameters.mixingSine ^ 4 / 2 *
        (cosineIntegral (2 * parameters.generalizedFrequency * parameters.pulseRegionLength /
          parameters.mostProbableSpeed) -
        cosineIntegral (parameters.generalizedFrequency * parameters.pulseRegionLength /
          (2 * parameters.mostProbableSpeed))) := by
  unfold printedEquationEighteenValue derivedFarHarmonicValue
  ring

theorem printed_equation_eighteen_agrees_iff_final_harmonics_agree
    (parameters : SourceBeamParameters) (coupling : parameters.oscillatingCoupling ≠ 0) :
    parameters.printedEquationEighteenValue = parameters.derivedFarHarmonicValue ↔
      cosineIntegral (2 * parameters.generalizedFrequency * parameters.pulseRegionLength /
        parameters.mostProbableSpeed) =
      cosineIntegral (parameters.generalizedFrequency * parameters.pulseRegionLength /
        (2 * parameters.mostProbableSpeed)) := by
  have sineNonzero : parameters.mixingSine ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) coupling)
      (ne_of_gt (parameters.generalized_frequency_positive coupling))
  have coefficient : parameters.mixingSine ^ 4 / 2 ≠ 0 :=
    div_ne_zero (pow_ne_zero _ sineNonzero) (by norm_num)
  rw [← sub_eq_zero, printed_equation_eighteen_differs_by_the_final_harmonic,
    mul_eq_zero, or_iff_right coefficient, sub_eq_zero]

def NearPulseRegimeAt (parameters : SourceBeamParameters) (relativeTolerance : Real) : Prop :=
  0 ≤ relativeTolerance ∧ relativeTolerance < 1 ∧
    |parameters.interactionDetuning| ≤
      relativeTolerance * |2 * parameters.oscillatingCoupling|

theorem near_regime_at_nonzero_detuning_requires_larger_coupling
    (parameters : SourceBeamParameters) (relativeTolerance : Real)
    (near : parameters.NearPulseRegimeAt relativeTolerance) (detuned : parameters.interactionDetuning ≠ 0) :
    |parameters.interactionDetuning| < |2 * parameters.oscillatingCoupling| := by
  have detuningPositive := abs_pos.mpr detuned
  have couplingPositive : 0 < |2 * parameters.oscillatingCoupling| := by
    by_contra absent
    have product := mul_nonpos_of_nonneg_of_nonpos near.1 (le_of_not_gt absent)
    linarith [near.2.2]
  exact lt_of_le_of_lt near.2.2 (mul_lt_of_lt_one_left couplingPositive near.2.1)

/-- A quantitative validation of the source's near-resonance substitution.
The paper supplies no numerical error budget, so none is invented here. -/
def NearReductionInputAt (parameters : SourceBeamParameters)
    (relativeTolerance errorBudget : Real) (errorEnvelope : Real -> Real) : Prop :=
  parameters.PhysicalParametersAt ∧ parameters.NearPulseRegimeAt relativeTolerance ∧
    0 ≤ errorBudget ∧
    Integrable (fun y => molecularBeamWeightAt y * errorEnvelope y) speedMeasure ∧
    (∀ y : Real, 0 < y ->
      |parameters.exactProbabilityAt y - parameters.nearProbabilityAt y| ≤ errorEnvelope y) ∧
    sourceAverage errorEnvelope ≤ errorBudget

def ControlledNearAverageAt (parameters : SourceBeamParameters)
    (relativeTolerance errorBudget : Real) : Prop :=
  parameters.PhysicalParametersAt ∧ parameters.NearPulseRegimeAt relativeTolerance ∧
    0 ≤ errorBudget ∧
    |parameters.exactAverage - parameters.equationSeventeenValue| ≤ errorBudget

theorem controlled_near_response_retains_the_equation_nineteen_error
    (parameters : SourceBeamParameters) (relativeTolerance errorBudget : Real)
    (controlled : parameters.ControlledNearAverageAt relativeTolerance errorBudget)
    (freeResonance : parameters.freeDetuning = 0) :
    |parameters.exactAverage - equationNineteenAverage parameters.pulseArea| ≤ errorBudget := by
  have bound := controlled.2.2.2
  rw [← parameters.near_average_is_printed_equation_seventeen controlled.1.2.2.2,
    parameters.free_resonance_specializes_the_near_average_to_equation_nineteen freeResonance] at bound
  exact bound

theorem pointwise_near_reduction_derives_controlled_source_average
    (parameters : SourceBeamParameters) (relativeTolerance errorBudget : Real)
    (errorEnvelope : Real -> Real)
    (input : parameters.NearReductionInputAt relativeTolerance errorBudget errorEnvelope) :
    parameters.ControlledNearAverageAt relativeTolerance errorBudget := by
  refine ⟨input.1, input.2.1, input.2.2.1, ?_⟩
  rw [← parameters.near_average_is_printed_equation_seventeen input.1.2.2.2]
  exact source_average_difference_le_integrated_error _ _ _ errorBudget
    (parameters.exact_weighted_probability_integrable input.1.1)
    parameters.near_weighted_probability_integrable input.2.2.2.1
    input.2.2.2.2.1 input.2.2.2.2.2

theorem exact_pulse_resonance_has_zero_near_reduction_error
    (parameters : SourceBeamParameters) (physical : parameters.PhysicalParametersAt)
    (resonant : parameters.interactionDetuning = 0) :
    parameters.NearReductionInputAt 0 0 (fun _ => 0) := by
  refine ⟨physical, ?_, by norm_num, ?_, ?_, ?_⟩
  · simp [NearPulseRegimeAt, resonant]
  · simp
  · intro y positive
    rw [parameters.exact_pulse_resonance_gives_the_near_probability physical resonant y positive]
    simp
  · rw [source_average_of_constant]

/-- The source's rapid-phase argument requires small actual weighted
oscillatory moments, not merely a large nominal phase or an unweighted average. -/
def FarPhaseMixingInputAt (parameters : SourceBeamParameters)
    (phaseThreshold cosineError sineError : Real) : Prop :=
  parameters.PhysicalParametersAt ∧ 0 < phaseThreshold ∧
    phaseThreshold ≤ |parameters.freePhaseScale| ∧
    0 ≤ cosineError ∧ 0 ≤ sineError ∧
    |parameters.cosineDephasingMoment| ≤ cosineError ∧
    |parameters.sineDephasingMoment| ≤ sineError

def ControlledFarAverageAt (parameters : SourceBeamParameters)
    (phaseThreshold cosineError sineError : Real) : Prop :=
  parameters.PhysicalParametersAt ∧ 0 < phaseThreshold ∧
    phaseThreshold ≤ |parameters.freePhaseScale| ∧
    0 ≤ cosineError ∧ 0 ≤ sineError ∧
    |parameters.exactAverage - parameters.derivedFarHarmonicValue| ≤ cosineError + sineError

theorem weighted_phase_mixing_estimates_derive_controlled_far_average
    (parameters : SourceBeamParameters) (phaseThreshold cosineError sineError : Real)
    (input : parameters.FarPhaseMixingInputAt phaseThreshold cosineError sineError) :
    parameters.ControlledFarAverageAt phaseThreshold cosineError sineError := by
  refine ⟨input.1, input.2.1, input.2.2.1, input.2.2.2.1, input.2.2.2.2.1, ?_⟩
  rw [parameters.exact_average_retains_both_weighted_dephasing_moments input.1.1,
    parameters.far_average_has_the_derived_double_harmonic input.1]
  have difference : parameters.derivedFarHarmonicValue + parameters.cosineDephasingMoment +
      parameters.sineDephasingMoment - parameters.derivedFarHarmonicValue =
      parameters.cosineDephasingMoment + parameters.sineDephasingMoment := by ring
  rw [difference]
  exact (abs_add_le _ _).trans (add_le_add input.2.2.2.2.2.1 input.2.2.2.2.2.2)

namespace Countermodels

def resonantParameters (pulseLength freeDetuning : Real) : SourceBeamParameters where
  oscillatingCoupling := 1 / 2
  interactionDetuning := 0
  freeDetuning := freeDetuning
  pulseRegionLength := pulseLength
  freeRegionLength := 1
  mostProbableSpeed := 1

theorem resonant_parameters_are_physical (pulseLength freeDetuning : Real)
    (positive : 0 < pulseLength) :
    (resonantParameters pulseLength freeDetuning).PhysicalParametersAt := by
  norm_num [resonantParameters, PhysicalParametersAt, positive]

def harmonicDiscrepancyScale : Real :=
  Classical.choose actual_source_cosine_integral_has_distinct_half_and_double_harmonics

theorem harmonic_discrepancy_scale_is_positive_and_distinguishes_integrals :
    0 < harmonicDiscrepancyScale ∧
      cosineIntegral (2 * harmonicDiscrepancyScale) ≠ cosineIntegral (harmonicDiscrepancyScale / 2) :=
  Classical.choose_spec actual_source_cosine_integral_has_distinct_half_and_double_harmonics

def printedHarmonicCounterexample : SourceBeamParameters :=
  resonantParameters harmonicDiscrepancyScale 100

theorem source_equation_fifteen_does_not_imply_the_printed_equation_eighteen :
    printedHarmonicCounterexample.PhysicalParametersAt ∧
      printedHarmonicCounterexample.farAverage = printedHarmonicCounterexample.derivedFarHarmonicValue ∧
      ¬(printedHarmonicCounterexample.farAverage =
        printedHarmonicCounterexample.printedEquationEighteenValue) := by
  have physical := resonant_parameters_are_physical harmonicDiscrepancyScale 100
    harmonic_discrepancy_scale_is_positive_and_distinguishes_integrals.1
  have derived := printedHarmonicCounterexample.far_average_has_the_derived_double_harmonic physical
  refine ⟨physical, derived, ?_⟩
  intro printed
  have equality := (printedHarmonicCounterexample
    |>.printed_equation_eighteen_agrees_iff_final_harmonics_agree physical.1).1
      (printed.symm.trans derived)
  have discrepancy := harmonic_discrepancy_scale_is_positive_and_distinguishes_integrals.2
  apply discrepancy
  simpa [printedHarmonicCounterexample, resonantParameters, generalizedFrequency] using equality

theorem a_bounded_selected_probability_does_not_identify_the_all_speed_response :
    (resonantParameters (Real.pi / 2) 0).PhysicalParametersAt ∧
      (∀ y : Real, 0 < y -> (0 : Real) ≤ 1 ∧ (1 : Real) ≤ 1) ∧
      (resonantParameters (Real.pi / 2) 0).exactProbabilityAt 1 = 1 ∧
      ¬(∀ y : Real, 0 < y ->
        (resonantParameters (Real.pi / 2) 0).exactProbabilityAt y = 1) := by
  have physical := resonant_parameters_are_physical (Real.pi / 2) 0 (by positivity)
  have first : (resonantParameters (Real.pi / 2) 0).exactProbabilityAt 1 = 1 := by
    rw [exact_pulse_resonance_gives_the_near_probability _ physical rfl 1 (by norm_num)]
    norm_num [nearProbabilityAt, freePhaseAt, resonantParameters]
  have second : (resonantParameters (Real.pi / 2) 0).exactProbabilityAt 2 = 1 / 2 := by
    rw [exact_pulse_resonance_gives_the_near_probability _ physical rfl 2 (by norm_num)]
    norm_num [nearProbabilityAt, freePhaseAt, resonantParameters, div_div, div_pow, Real.sq_sqrt]
  refine ⟨physical, by intros; norm_num, first, ?_⟩
  intro uniform
  have impossible := uniform 2 (by norm_num)
  rw [second] at impossible
  norm_num at impossible

theorem resonant_beam_retains_coherent_and_dephased_averages
    (pulseLength : Real) (positive : 0 < pulseLength) :
    (resonantParameters pulseLength 0).exactAverage =
        1 / 2 - cosineIntegral (2 * pulseLength) ∧
      (resonantParameters pulseLength 0).farAverage =
        1 / 4 - 1 / 2 * cosineIntegral (2 * pulseLength) := by
  have physical := resonant_parameters_are_physical pulseLength 0 positive
  constructor
  · have exactNear : (resonantParameters pulseLength 0).exactAverage =
        (resonantParameters pulseLength 0).nearAverage :=
      source_average_congr_on_positive_support _ _
        (exact_pulse_resonance_gives_the_near_probability _ physical rfl)
    rw [exactNear, near_average_is_printed_equation_seventeen _ (by norm_num [resonantParameters])]
    norm_num [equationSeventeenValue, resonantParameters, freePhaseScale,
      cosine_integral_zero, cosine_integral_even]
    ring
  · rw [far_average_has_the_derived_double_harmonic _ physical]
    norm_num [derivedFarHarmonicValue, resonantParameters, generalizedFrequency,
      mixingSine, mixingCosine, generalizedPulseScale]

def resonantBeamWithoutDephasing : SourceBeamParameters :=
  resonantParameters (Real.pi / 2) 0

theorem coherent_resonance_is_not_the_far_dephased_beam :
    resonantBeamWithoutDephasing.PhysicalParametersAt ∧
      resonantBeamWithoutDephasing.exactAverage = 2 * resonantBeamWithoutDephasing.farAverage ∧
      0 < resonantBeamWithoutDephasing.farAverage ∧
      ¬(resonantBeamWithoutDephasing.exactAverage = resonantBeamWithoutDephasing.farAverage) := by
  have physical := resonant_parameters_are_physical (Real.pi / 2) 0 (by positivity)
  have values := resonant_beam_retains_coherent_and_dephased_averages (Real.pi / 2) (by positivity)
  have strict := cosine_integral_at_pi_is_strictly_less_than_at_zero
  rw [cosine_integral_zero] at strict
  have argument : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [argument] at values
  change resonantBeamWithoutDephasing.exactAverage = 1 / 2 - cosineIntegral Real.pi ∧
    resonantBeamWithoutDephasing.farAverage = 1 / 4 - 1 / 2 * cosineIntegral Real.pi at values
  refine ⟨physical, ?_, ?_, ?_⟩ <;> linarith [values.1, values.2]

/-- An equal population of two actual speeds isolates the invalid step of
averaging a phase before including its speed-dependent pulse envelope. -/
def twoSpeedPhaseMixedParameters : SourceBeamParameters :=
  resonantParameters (Real.pi / 2) (2 * Real.pi)

def twoSpeedMean (response : Real -> Real) : Real :=
  (response 1 + response 2) / 2

theorem resonant_cosine_envelope_is_squared_pulse_sine
    (pulseLength detuning y : Real) :
    (resonantParameters pulseLength detuning).cosineEnvelopeAt y =
      Real.sin (pulseLength / y) ^ 2 / 2 := by
  norm_num [cosineEnvelopeAt, pulsePhaseAt, mixingSine, mixingCosine,
    generalizedFrequency, resonantParameters]
  have twice : pulseLength / y = 2 * (pulseLength / (2 * y)) := by ring
  rw [twice, Real.sin_two_mul]
  ring

theorem unweighted_phase_cancellation_does_not_dephase_the_pulse_envelope :
    twoSpeedPhaseMixedParameters.PhysicalParametersAt ∧
      twoSpeedMean (fun y => Real.cos (2 * twoSpeedPhaseMixedParameters.freePhaseAt y)) = 0 ∧
      twoSpeedMean twoSpeedPhaseMixedParameters.cosineOscillatoryAt = 1 / 8 ∧
      twoSpeedMean twoSpeedPhaseMixedParameters.exactProbabilityAt -
          twoSpeedMean twoSpeedPhaseMixedParameters.farProbabilityAt = 1 / 8 ∧
      ¬(twoSpeedMean twoSpeedPhaseMixedParameters.exactProbabilityAt =
        twoSpeedMean twoSpeedPhaseMixedParameters.farProbabilityAt) := by
  have physical := resonant_parameters_are_physical (Real.pi / 2) (2 * Real.pi) (by positivity)
  have halfAngle : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  have bare : twoSpeedMean (fun y => Real.cos (2 * twoSpeedPhaseMixedParameters.freePhaseAt y)) = 0 := by
    norm_num [twoSpeedMean, twoSpeedPhaseMixedParameters, freePhaseAt, resonantParameters,
      Real.cos_two_mul, halfAngle]
  have weighted : twoSpeedMean twoSpeedPhaseMixedParameters.cosineOscillatoryAt = 1 / 8 := by
    unfold twoSpeedMean cosineOscillatoryAt twoSpeedPhaseMixedParameters
    rw [resonant_cosine_envelope_is_squared_pulse_sine,
      resonant_cosine_envelope_is_squared_pulse_sine]
    norm_num [freePhaseAt, resonantParameters, div_div, div_pow, Real.sq_sqrt,
      Real.cos_two_mul, halfAngle]
  have sineZero (y : Real) : twoSpeedPhaseMixedParameters.sineOscillatoryAt y = 0 := by
    norm_num [sineOscillatoryAt, sineEnvelopeAt, mixingCosine,
      twoSpeedPhaseMixedParameters, resonantParameters]
  have first := twoSpeedPhaseMixedParameters
    |>.exact_probability_decomposes_into_dephased_and_oscillatory_parts physical.1 1
  have second := twoSpeedPhaseMixedParameters
    |>.exact_probability_decomposes_into_dephased_and_oscillatory_parts physical.1 2
  change twoSpeedPhaseMixedParameters.exactProbabilityAt 1 =
    twoSpeedPhaseMixedParameters.farProbabilityAt 1 +
      twoSpeedPhaseMixedParameters.cosineOscillatoryAt 1 +
      twoSpeedPhaseMixedParameters.sineOscillatoryAt 1 at first
  change twoSpeedPhaseMixedParameters.exactProbabilityAt 2 =
    twoSpeedPhaseMixedParameters.farProbabilityAt 2 +
      twoSpeedPhaseMixedParameters.cosineOscillatoryAt 2 +
      twoSpeedPhaseMixedParameters.sineOscillatoryAt 2 at second
  rw [sineZero] at first second
  have difference : twoSpeedMean twoSpeedPhaseMixedParameters.exactProbabilityAt -
      twoSpeedMean twoSpeedPhaseMixedParameters.farProbabilityAt = 1 / 8 := by
    unfold twoSpeedMean at weighted ⊢
    linarith
  refine ⟨physical, bare, weighted, difference, ?_⟩
  intro equality
  rw [equality, sub_self] at difference
  norm_num at difference


end Countermodels

end
end SourceBeamParameters

/-! The paragraph after equation (20), p. 698: weaker excitation selects
slower molecules. This is a statement about the transition-weighted beam,
not a replacement for the separate numerical linewidth calculation. -/
namespace WeakPerturbationSelection

open MolecularBeamVelocityAverageReadout MeasureTheory Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section

def transitionProbability (area speed : Real) : Real := Real.sin (area / speed) ^ 2

/-- Limiting speed density among transitions, not the incident beam density. -/
def weakSelectedWeight (speed : Real) : Real := 2 * speed * Real.exp (-(speed ^ 2))

/-- Remove the common quadratic intensity factor with its continuous extension
at zero area. This extension is not conditioning on transitions at zero drive. -/
def scaledTransitionWeight (area speed : Real) : Real :=
  weakSelectedWeight speed * Real.sinc (area / speed) ^ 2

def scaledTransitionMass (area : Real) : Real := sourceIntegral (scaledTransitionWeight area)

def selectedSpeedDensity (area speed : Real) : Real :=
  molecularBeamWeightAt speed * transitionProbability area speed /
    SourceBeamParameters.equationNineteenAverage area

def ConditioningAdmissibleAt (area : Real) : Prop :=
  0 < SourceBeamParameters.equationNineteenAverage area

theorem weak_selected_weight_is_integrable : Integrable weakSelectedWeight speedMeasure := by
  have gaussian := integrableOn_rpow_mul_exp_neg_rpow
    (p := (2 : Real)) (s := (1 : Real)) (by norm_num) (by norm_num)
  change Integrable (fun y : Real => 2 * y * Real.exp (-(y ^ 2))) (volume.restrict (Ioi 0))
  simpa [weakSelectedWeight, Real.rpow_natCast, mul_assoc] using gaussian.const_mul 2

theorem weak_selected_weight_is_normalized : sourceIntegral weakSelectedWeight = 1 := by
  have gaussian := integral_rpow_mul_exp_neg_rpow
    (p := (2 : Real)) (q := (1 : Real)) (by norm_num) (by norm_num)
  have value : (∫ y in Ioi (0 : Real), y * Real.exp (-(y ^ 2))) = 1 / 2 := by
    simpa [Real.rpow_natCast] using gaussian
  simp [sourceIntegral, weakSelectedWeight, mul_assoc, integral_const_mul, value]

theorem scaled_weight_is_dominated (area speed : Real) (positive : 0 < speed) :
    0 ≤ scaledTransitionWeight area speed ∧
      scaledTransitionWeight area speed ≤ weakSelectedWeight speed := by
  have weight : 0 ≤ weakSelectedWeight speed := by unfold weakSelectedWeight; positivity
  have sincBound : Real.sinc (area / speed) ^ 2 ≤ 1 := by
    have bound := abs_le.mp (Real.abs_sinc_le_one (area / speed))
    nlinarith [bound.1, bound.2]
  exact ⟨mul_nonneg weight (sq_nonneg _), mul_le_of_le_one_right weight sincBound⟩

theorem scaled_weight_is_integrable (area : Real) :
    Integrable (scaledTransitionWeight area) speedMeasure := by
  apply weak_selected_weight_is_integrable.mono' (by
    unfold scaledTransitionWeight weakSelectedWeight
    fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
  rw [Real.norm_eq_abs, abs_of_nonneg (scaled_weight_is_dominated area y positive).1]
  exact (scaled_weight_is_dominated area y positive).2

theorem transition_weight_factors_into_intensity_and_selection (area speed : Real)
    (positive : 0 < speed) :
    molecularBeamWeightAt speed * transitionProbability area speed =
      area ^ 2 * scaledTransitionWeight area speed := by
  by_cases zero : area = 0
  · simp [zero, transitionProbability]
  · rw [scaledTransitionWeight, Real.sinc_of_ne_zero (div_ne_zero zero (ne_of_gt positive))]
    unfold molecularBeamWeightAt transitionProbability weakSelectedWeight
    field_simp

theorem beam_transition_probability_has_quadratic_factor (area : Real) :
    SourceBeamParameters.equationNineteenAverage area = area ^ 2 * scaledTransitionMass area := by
  unfold SourceBeamParameters.equationNineteenAverage sourceAverage scaledTransitionMass
  calc
    _ = sourceIntegral (fun y => area ^ 2 * scaledTransitionWeight area y) :=
      integral_eq_on_positive_support _ _ (transition_weight_factors_into_intensity_and_selection area)
    _ = _ := integral_const_mul _ _

theorem scaled_mass_is_continuous : Continuous scaledTransitionMass := by
  apply continuous_of_dominated (bound := weakSelectedWeight)
    (fun area => (scaled_weight_is_integrable area).aestronglyMeasurable)
  · intro area
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
    rw [Real.norm_eq_abs, abs_of_nonneg (scaled_weight_is_dominated area y positive).1]
    exact (scaled_weight_is_dominated area y positive).2
  · exact weak_selected_weight_is_integrable
  · exact Eventually.of_forall (fun y => by unfold scaledTransitionWeight; fun_prop)

theorem zero_area_scaled_mass_is_one : scaledTransitionMass 0 = 1 := by
  have same : scaledTransitionWeight 0 = weakSelectedWeight := by
    funext y
    simp [scaledTransitionWeight]
  rw [scaledTransitionMass, same, weak_selected_weight_is_normalized]

theorem nonzero_area_and_positive_scaled_mass_allow_conditioning (area : Real)
    (nonzero : area ≠ 0) (positive : 0 < scaledTransitionMass area) :
    ConditioningAdmissibleAt area := by
  unfold ConditioningAdmissibleAt
  rw [beam_transition_probability_has_quadratic_factor]
  exact mul_pos (sq_pos_of_ne_zero nonzero) positive

theorem admissible_selected_density_is_normalized (area : Real)
    (admissible : ConditioningAdmissibleAt area) :
    sourceIntegral (selectedSpeedDensity area) = 1 := by
  unfold selectedSpeedDensity sourceIntegral
  rw [integral_div]
  change SourceBeamParameters.equationNineteenAverage area /
    SourceBeamParameters.equationNineteenAverage area = 1
  exact div_self (ne_of_gt admissible)

theorem admissible_selected_density_is_integrable_and_nonnegative (area : Real)
    (admissible : ConditioningAdmissibleAt area) :
    Integrable (selectedSpeedDensity area) speedMeasure ∧
      ∀ speed : Real, 0 < speed -> 0 ≤ selectedSpeedDensity area speed := by
  constructor
  · apply Integrable.div_const
    apply integrable_weighted_bounded_response _ (by unfold transitionProbability; fun_prop) 1
    intro y _positive
    rw [transitionProbability, abs_of_nonneg (sq_nonneg (Real.sin (area / y)))]
    exact Real.sin_sq_le_one (area / y)
  · intro y positive
    exact div_nonneg (mul_nonneg
      (le_of_lt (positive_speed_has_positive_molecular_beam_weight y positive)) (sq_nonneg _))
      (le_of_lt admissible)

theorem physical_double_resonance_realizes_selected_speed_density
    (beam : SourceBeamParameters) (physical : beam.PhysicalParametersAt)
    (pulseResonance : beam.interactionDetuning = 0) (freeResonance : beam.freeDetuning = 0)
    (speed : Real) (positive : 0 < speed) :
    molecularBeamWeightAt speed * beam.exactProbabilityAt speed / beam.exactAverage =
      selectedSpeedDensity beam.pulseArea speed := by
  rw [beam.double_resonance_uses_the_physical_pulse_area physical pulseResonance freeResonance speed positive,
    beam.double_resonance_derives_equation_nineteen physical pulseResonance freeResonance]
  rfl

theorem admissible_selected_density_is_the_scaled_weight (area speed : Real)
    (positiveSpeed : 0 < speed) (nonzero : area ≠ 0) :
    selectedSpeedDensity area speed = scaledTransitionWeight area speed / scaledTransitionMass area := by
  unfold selectedSpeedDensity
  rw [transition_weight_factors_into_intensity_and_selection area speed positiveSpeed,
    beam_transition_probability_has_quadratic_factor]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 nonzero)

/-- The limit is over positive fields. No uniform small phase is asserted for
the entire positive-speed support; dominated integration supplies that step. -/
theorem weak_field_limit_retains_quadratic_signal_and_selected_density (speed : Real)
    (positive : 0 < speed) :
    Tendsto (fun area => SourceBeamParameters.equationNineteenAverage area / area ^ 2)
      (𝓝[>] (0 : Real)) (𝓝 1) ∧
    Tendsto (fun area => selectedSpeedDensity area speed)
      (𝓝[>] (0 : Real)) (𝓝 (weakSelectedWeight speed)) := by
  have massLimit : Tendsto scaledTransitionMass (𝓝[>] (0 : Real)) (𝓝 1) := by
    simpa [zero_area_scaled_mass_is_one] using
      (scaled_mass_is_continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have weightLimit : Tendsto (fun area => scaledTransitionWeight area speed)
      (𝓝[>] (0 : Real)) (𝓝 (weakSelectedWeight speed)) := by
    have continuousWeight : Continuous (fun area => scaledTransitionWeight area speed) := by
      unfold scaledTransitionWeight; fun_prop
    simpa [scaledTransitionWeight] using
      (continuousWeight.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  constructor
  · apply massLimit.congr'
    filter_upwards [self_mem_nhdsWithin] with area positiveArea
    have nonzero : area ≠ 0 := ne_of_gt positiveArea
    rw [beam_transition_probability_has_quadratic_factor]
    field_simp [nonzero]
  · have ratio := weightLimit.div massLimit (by norm_num : (1 : Real) ≠ 0)
    simp only [div_one] at ratio
    apply ratio.congr'
    filter_upwards [self_mem_nhdsWithin] with area positiveArea
    exact (admissible_selected_density_is_the_scaled_weight area speed positive
      (ne_of_gt positiveArea)).symm

theorem sufficiently_weak_positive_fields_admit_conditioning :
    ∀ᶠ area in 𝓝[>] (0 : Real), ConditioningAdmissibleAt area := by
  have positive : ∀ᶠ area in 𝓝 (0 : Real), 0 < scaledTransitionMass area :=
    (isOpen_lt continuous_const scaled_mass_is_continuous).mem_nhds
      (by change 0 < scaledTransitionMass 0; rw [zero_area_scaled_mass_is_one]; norm_num)
  filter_upwards [positive.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with area mass field
  exact nonzero_area_and_positive_scaled_mass_allow_conditioning area (ne_of_gt field) mass

theorem weak_selection_enhances_slow_speeds_relative_to_incident_beam
    (slow fast : Real) (slowPositive : 0 < slow) (ordered : slow < fast) :
    weakSelectedWeight slow / molecularBeamWeightAt slow = 1 / slow ^ 2 ∧
    weakSelectedWeight fast / molecularBeamWeightAt fast = 1 / fast ^ 2 ∧
    weakSelectedWeight fast / molecularBeamWeightAt fast <
      weakSelectedWeight slow / molecularBeamWeightAt slow := by
  have ratio (speed : Real) (positive : 0 < speed) :
      weakSelectedWeight speed / molecularBeamWeightAt speed = 1 / speed ^ 2 := by
    unfold weakSelectedWeight molecularBeamWeightAt
    field_simp
  have fastPositive := slowPositive.trans ordered
  refine ⟨ratio slow slowPositive, ratio fast fastPositive, ?_⟩
  rw [ratio slow slowPositive, ratio fast fastPositive]
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos slowPositive) (by nlinarith)

/-- With dimensionless speeds, the transit-time scale is physical length / alpha. -/
theorem in_the_first_lobe_slower_molecules_transit_longer_and_transition_more
    (area transitScale slow fast : Real) (areaPositive : 0 < area) (scalePositive : 0 < transitScale)
    (slowPositive : 0 < slow) (ordered : slow < fast) (firstLobe : area / slow ≤ Real.pi / 2) :
    transitScale / fast < transitScale / slow ∧
      transitionProbability area fast < transitionProbability area slow := by
  have fastPositive := slowPositive.trans ordered
  have angleOrder := div_lt_div_of_pos_left areaPositive slowPositive ordered
  have fastAnglePositive := div_pos areaPositive fastPositive
  have sineOrder := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ area / fast) firstLobe angleOrder
  have sinePositive := Real.sin_pos_of_pos_of_lt_pi fastAnglePositive
    (by linarith [Real.pi_pos])
  refine ⟨div_lt_div_of_pos_left scalePositive slowPositive ordered, ?_⟩
  unfold transitionProbability
  nlinarith

theorem halving_the_field_retains_a_larger_fraction_of_slow_transitions
    (area slow fast : Real) (areaPositive : 0 < area) (slowPositive : 0 < slow)
    (ordered : slow < fast) (firstLobe : area / slow ≤ Real.pi / 2) :
    transitionProbability (area / 2) fast / transitionProbability area fast <
      transitionProbability (area / 2) slow / transitionProbability area slow := by
  have fastPositive := slowPositive.trans ordered
  have angleOrder := div_lt_div_of_pos_left areaPositive slowPositive ordered
  have ratio (speed : Real) (positive : 0 < speed) (bound : area / speed ≤ Real.pi / 2) :
      transitionProbability (area / 2) speed / transitionProbability area speed =
        1 / (4 * Real.cos (area / (2 * speed)) ^ 2) := by
    have phasePositive : 0 < area / (2 * speed) := div_pos areaPositive (by positivity)
    have half : area / (2 * speed) = (area / speed) / 2 := by ring
    have sinePositive := Real.sin_pos_of_pos_of_lt_pi phasePositive (by rw [half]; linarith [Real.pi_pos])
    have double : area / speed = 2 * (area / (2 * speed)) := by ring
    have areaHalf : (area / 2) / speed = area / (2 * speed) := by ring
    unfold transitionProbability
    rw [areaHalf, double, Real.sin_two_mul]
    field_simp
    norm_num
  have slowPhase : 0 < area / (2 * slow) := div_pos areaPositive (by positivity)
  have fastPhase : 0 < area / (2 * fast) := div_pos areaPositive (by positivity)
  have slowHalf : area / (2 * slow) = (area / slow) / 2 := by ring
  have fastHalf : area / (2 * fast) = (area / fast) / 2 := by ring
  have phaseOrder : area / (2 * fast) < area / (2 * slow) := by rw [slowHalf, fastHalf]; linarith
  have phaseBound : area / (2 * slow) < Real.pi / 2 := by rw [slowHalf]; linarith [Real.pi_pos]
  have cosPositive := Real.cos_pos_of_mem_Ioo
    (show area / (2 * slow) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [Real.pi_pos], phaseBound⟩)
  have cosOrder := Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt fastPhase)
    (by linarith [Real.pi_pos] : area / (2 * slow) ≤ Real.pi) phaseOrder
  rw [ratio slow slowPositive firstLobe, ratio fast fastPositive (le_trans (le_of_lt angleOrder) firstLobe)]
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith

namespace Countermodels

theorem longer_transit_alone_does_not_order_coherent_transition_probabilities :
    (1 : Real) / 2 < 1 / 1 ∧ transitionProbability Real.pi 1 = 0 ∧
      transitionProbability Real.pi 2 = 1 ∧
      ¬transitionProbability Real.pi 2 < transitionProbability Real.pi 1 := by
  norm_num [transitionProbability]

theorem no_positive_area_makes_every_supported_speed_a_small_phase
    (area : Real) (positive : 0 < area) :
    ∃ speed : Real, 0 < speed ∧ 0 < molecularBeamWeightAt speed ∧
      ¬area / speed ≤ Real.pi / 2 := by
  let speed := area / Real.pi
  have speedPositive : 0 < speed := div_pos positive Real.pi_pos
  refine ⟨speed, speedPositive, positive_speed_has_positive_molecular_beam_weight speed speedPositive, ?_⟩
  have phase : area / speed = Real.pi := by dsimp [speed]; field_simp
  rw [phase]
  linarith [Real.pi_pos]

theorem zero_drive_is_not_the_normalized_weak_field_limit :
    SourceBeamParameters.equationNineteenAverage 0 = 0 ∧
      ¬ConditioningAdmissibleAt 0 ∧ sourceIntegral (selectedSpeedDensity 0) = 0 ∧
      sourceIntegral weakSelectedWeight = 1 := by
  have zero : SourceBeamParameters.equationNineteenAverage 0 = 0 := by
    simp [beam_transition_probability_has_quadratic_factor]
  exact ⟨zero, by simp [ConditioningAdmissibleAt, zero],
    by simp [selectedSpeedDensity, zero, sourceIntegral], weak_selected_weight_is_normalized⟩

end Countermodels
end
end WeakPerturbationSelection

namespace ResonanceLineShape

open MolecularBeamVelocityAverageReadout
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Equation (14), with x = (nu_mean - nu) L / alpha. -/
def nearResponse (area coordinate : Real) : Real :=
  sourceAverage (fun y => Real.sin (area / y) ^ 2 * Real.cos (Real.pi * coordinate / y) ^ 2)

theorem the_center_is_the_equation_nineteen_response (area : Real) :
    nearResponse area 0 = SourceBeamParameters.equationNineteenAverage area := by
  simp [nearResponse, SourceBeamParameters.equationNineteenAverage]

theorem the_near_profile_is_symmetric (area coordinate : Real) :
    nearResponse area (-coordinate) = nearResponse area coordinate := by
  simp [nearResponse, mul_neg, neg_div, Real.cos_neg]

theorem the_near_integrand_is_a_probability (area coordinate y : Real) :
    0 ≤ Real.sin (area / y) ^ 2 * Real.cos (Real.pi * coordinate / y) ^ 2 ∧
      Real.sin (area / y) ^ 2 * Real.cos (Real.pi * coordinate / y) ^ 2 ≤ 1 := by
  refine ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  exact (mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _)).trans (Real.sin_sq_le_one _)

theorem the_near_response_is_a_probability (area coordinate : Real) :
    0 ≤ nearResponse area coordinate ∧ nearResponse area coordinate ≤ 1 :=
  source_average_admissible _ (by fun_prop)
    (fun y _positive => the_near_integrand_is_a_probability area coordinate y)

theorem the_near_response_has_an_actual_central_maximum (area coordinate : Real) :
    nearResponse area coordinate ≤ nearResponse area 0 := by
  have integrable (x : Real) : Integrable (fun y => molecularBeamWeightAt y *
      (Real.sin (area / y) ^ 2 * Real.cos (Real.pi * x / y) ^ 2)) speedMeasure := by
    apply integrable_weighted_bounded_response _ (by fun_prop) 1
    intro y _positive
    rw [abs_of_nonneg (the_near_integrand_is_a_probability area x y).1]
    exact (the_near_integrand_is_a_probability area x y).2
  apply integral_mono_ae (integrable coordinate) (integrable 0)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
  simp only [mul_zero, zero_div, Real.cos_zero, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one _))
    (le_of_lt (positive_speed_has_positive_molecular_beam_weight y positive))

theorem the_source_near_average_is_the_dimensionless_profile
    (parameters : SourceBeamParameters) :
    parameters.nearAverage = nearResponse parameters.pulseArea
      (parameters.freePhaseScale / (2 * Real.pi)) := by
  apply source_average_congr_on_positive_support
  intro y _positive
  have pulse : 2 * parameters.oscillatingCoupling * parameters.pulseRegionLength /
      (parameters.mostProbableSpeed * y) = parameters.pulseArea / y := by
    simp [SourceBeamParameters.pulseArea, div_div]
  have phase : parameters.freePhaseAt y =
      Real.pi * (parameters.freePhaseScale / (2 * Real.pi)) / y := by
    dsimp [SourceBeamParameters.freePhaseAt, SourceBeamParameters.freePhaseScale]
    field_simp
  simp only [SourceBeamParameters.nearProbabilityAt, pulse, phase]

/-! Equation (14) divided by equation (19): selection weights the actual
interference phase. The p. 698 explanation does not replace the root calculation. -/
def fringeKernel (coordinate speed : Real) : Real := Real.cos (Real.pi * coordinate / speed) ^ 2

def normalizedNearResponse (area coordinate : Real) : Real := nearResponse area coordinate / nearResponse area 0

def scaledNearResponse (area coordinate : Real) : Real :=
  sourceIntegral (fun speed => WeakPerturbationSelection.scaledTransitionWeight area speed * fringeKernel coordinate speed)

def weakNormalizedProfile (coordinate : Real) : Real :=
  sourceIntegral (fun speed => WeakPerturbationSelection.weakSelectedWeight speed * fringeKernel coordinate speed)

theorem normalized_fringe_is_the_transition_selected_interference_average (area coordinate : Real) :
    normalizedNearResponse area coordinate =
      sourceIntegral (fun speed => WeakPerturbationSelection.selectedSpeedDensity area speed *
        fringeKernel coordinate speed) := by
  unfold normalizedNearResponse
  rw [the_center_is_the_equation_nineteen_response]
  unfold nearResponse sourceAverage sourceIntegral WeakPerturbationSelection.selectedSpeedDensity
    WeakPerturbationSelection.transitionProbability fringeKernel
  rw [← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ => by ring)

theorem positive_transition_mass_makes_a_unit_peak_probability_profile
    (area : Real) (admissible : WeakPerturbationSelection.ConditioningAdmissibleAt area) :
    normalizedNearResponse area 0 = 1 ∧
      ∀ coordinate : Real, 0 ≤ normalizedNearResponse area coordinate ∧ normalizedNearResponse area coordinate ≤ 1 := by
  have peak : 0 < nearResponse area 0 := by
    rw [the_center_is_the_equation_nineteen_response]
    exact admissible
  refine ⟨div_self (ne_of_gt peak), ?_⟩
  intro coordinate
  refine ⟨div_nonneg (the_near_response_is_a_probability area coordinate).1 (le_of_lt peak), ?_⟩
  exact (div_le_one peak).2 (the_near_response_has_an_actual_central_maximum area coordinate)

theorem near_response_factors_into_quadratic_signal_and_interference (area coordinate : Real) :
    nearResponse area coordinate = area ^ 2 * scaledNearResponse area coordinate := by
  unfold nearResponse sourceAverage scaledNearResponse
  calc
    _ = sourceIntegral (fun speed => area ^ 2 *
        (WeakPerturbationSelection.scaledTransitionWeight area speed * fringeKernel coordinate speed)) := by
      apply integral_eq_on_positive_support
      intro speed positive
      have factor := WeakPerturbationSelection.transition_weight_factors_into_intensity_and_selection area speed positive
      change molecularBeamWeightAt speed *
        (WeakPerturbationSelection.transitionProbability area speed * fringeKernel coordinate speed) = _
      rw [← mul_assoc, factor, mul_assoc]
    _ = _ := integral_const_mul _ _

theorem scaled_near_response_is_continuous_in_area (coordinate : Real) :
    Continuous (fun area => scaledNearResponse area coordinate) := by
  apply continuous_of_dominated (bound := WeakPerturbationSelection.weakSelectedWeight)
    (fun _ => by
      unfold WeakPerturbationSelection.scaledTransitionWeight WeakPerturbationSelection.weakSelectedWeight fringeKernel
      fun_prop)
  · intro area
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with speed positive
    have weight := WeakPerturbationSelection.scaled_weight_is_dominated area speed positive
    unfold fringeKernel
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg weight.1 (sq_nonneg _))]
    exact (mul_le_of_le_one_right weight.1 (Real.cos_sq_le_one _)).trans weight.2
  · exact WeakPerturbationSelection.weak_selected_weight_is_integrable
  · exact Filter.Eventually.of_forall (fun _ => by
      unfold WeakPerturbationSelection.scaledTransitionWeight fringeKernel
      fun_prop)

theorem zero_area_scaled_profile_is_the_weak_profile (coordinate : Real) :
    scaledNearResponse 0 coordinate = weakNormalizedProfile coordinate := by
  unfold scaledNearResponse weakNormalizedProfile
  apply integral_eq_on_positive_support
  intro speed _positive
  simp [WeakPerturbationSelection.scaledTransitionWeight]

theorem weak_profile_has_unit_peak : weakNormalizedProfile 0 = 1 := by
  unfold weakNormalizedProfile
  simpa [fringeKernel] using WeakPerturbationSelection.weak_selected_weight_is_normalized

open Filter in
open scoped Topology in
/-- Limit of the calculated near model. A fixed nonzero interaction detuning
need not stay in the near regime as the coupling tends to zero. -/
theorem the_positive_field_normalized_fringe_converges_to_the_selected_weak_profile (coordinate : Real) :
    Tendsto (fun area => normalizedNearResponse area coordinate)
      (𝓝[>] (0 : Real)) (𝓝 (weakNormalizedProfile coordinate)) := by
  have numerator : Tendsto (fun area => scaledNearResponse area coordinate)
      (𝓝[>] (0 : Real)) (𝓝 (weakNormalizedProfile coordinate)) := by
    simpa [zero_area_scaled_profile_is_the_weak_profile] using
      ((scaled_near_response_is_continuous_in_area coordinate).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have denominator : Tendsto WeakPerturbationSelection.scaledTransitionMass
      (𝓝[>] (0 : Real)) (𝓝 1) := by
    simpa [WeakPerturbationSelection.zero_area_scaled_mass_is_one] using
      (WeakPerturbationSelection.scaled_mass_is_continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have quotient := numerator.div denominator (by norm_num : (1 : Real) ≠ 0)
  simp only [div_one] at quotient
  apply quotient.congr'
  filter_upwards [self_mem_nhdsWithin] with area positive
  have nonzero : area ≠ 0 := ne_of_gt positive
  unfold normalizedNearResponse
  rw [the_center_is_the_equation_nineteen_response,
    near_response_factors_into_quadratic_signal_and_interference,
    WeakPerturbationSelection.beam_transition_probability_has_quadratic_factor,
    mul_div_mul_left _ _ (pow_ne_zero 2 nonzero)]
  rfl

/-- Both responses use the same specified reference peak, not independently
normalized peaks. A weak reference amplifies an absolute approximation error. -/
theorem common_reference_peak_normalization_transfers_error
    (first second peak error : Real) (positive : 0 < peak) (bound : |first - second| ≤ error) :
    |first / peak - second / peak| ≤ error / peak := by
  rw [← sub_div, abs_div, abs_of_pos positive]
  exact div_le_div_of_nonneg_right bound (le_of_lt positive)

theorem controlled_near_model_retains_peak_referenced_interference_error
    (beam : SourceBeamParameters) (relativeTolerance error : Real)
    (controlled : beam.ControlledNearAverageAt relativeTolerance error)
    (admissible : WeakPerturbationSelection.ConditioningAdmissibleAt beam.pulseArea) :
    |beam.exactAverage / SourceBeamParameters.equationNineteenAverage beam.pulseArea -
      sourceIntegral (fun speed => WeakPerturbationSelection.selectedSpeedDensity beam.pulseArea speed *
        fringeKernel (beam.freePhaseScale / (2 * Real.pi)) speed)| ≤
      error / SourceBeamParameters.equationNineteenAverage beam.pulseArea := by
  have difference := controlled.2.2.2
  rw [← beam.near_average_is_printed_equation_seventeen controlled.1.2.2.2,
    the_source_near_average_is_the_dimensionless_profile] at difference
  have bound := common_reference_peak_normalization_transfers_error _ _ _ error admissible difference
  have normalized := normalized_fringe_is_the_transition_selected_interference_average beam.pulseArea
    (beam.freePhaseScale / (2 * Real.pi))
  rw [normalizedNearResponse, the_center_is_the_equation_nineteen_response] at normalized
  rw [normalized] at bound
  exact bound

/-- Torrey's equation (7) at zero detuning, in his beta_0 convention. -/
def torreyPeak (beta : Real) : Real :=
  SourceBeamParameters.equationNineteenAverage (beta / 2)

/-- Torrey equations (4)-(7), with cyclic detuning x = (nu - nu_pq)/b_pq.
The two-level, near-resonant reduction to this response is a physical input. -/
def conventionalResponse (beta coordinate : Real) : Real :=
  sourceAverage (fun y =>
    Real.sin (beta * Real.sqrt (1 + coordinate ^ 2) / (2 * y)) ^ 2 /
      (1 + coordinate ^ 2))

theorem the_conventional_center_is_the_same_resonance_integral (beta : Real) :
    conventionalResponse beta 0 = torreyPeak beta := by
  unfold conventionalResponse torreyPeak SourceBeamParameters.equationNineteenAverage
  apply source_average_congr_on_positive_support
  intro y _positive
  simp [div_div, mul_comm]

theorem the_conventional_response_is_a_probability (beta coordinate : Real) :
    0 ≤ conventionalResponse beta coordinate ∧ conventionalResponse beta coordinate ≤ 1 := by
  apply source_average_admissible _ (by fun_prop)
  intro y _positive
  refine ⟨div_nonneg (sq_nonneg _) (by positivity), ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 1 + coordinate ^ 2)).2
  nlinarith [Real.sin_sq_le_one (beta * Real.sqrt (1 + coordinate ^ 2) / (2 * y)),
    sq_nonneg coordinate]

theorem the_conventional_integrand_is_an_effective_single_pulse (beta coordinate y : Real) :
    let scale := Real.sqrt (1 + coordinate ^ 2)
    let evolution := CoherentTwoState.pulseMatrix (1 / scale) (coordinate / scale)
      (beta * scale / (2 * y))
    CoherentTwoState.NonvacuousCoherentTransitionAt evolution CoherentTwoState.lowerState
      (evolution.mulVec CoherentTwoState.lowerState)
      (Real.sin (beta * scale / (2 * y)) ^ 2 / (1 + coordinate ^ 2)) := by
  have square := Real.sq_sqrt (by positivity : 0 ≤ 1 + coordinate ^ 2)
  have nonzero : Real.sqrt (1 + coordinate ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have normalized : (1 / Real.sqrt (1 + coordinate ^ 2)) ^ 2 +
      (coordinate / Real.sqrt (1 + coordinate ^ 2)) ^ 2 = 1 := by
    field_simp [nonzero]
    nlinarith [square]
  have coherent := CoherentTwoState.single_pulse_realizes_coherent_transition
    (1 / Real.sqrt (1 + coordinate ^ 2)) (coordinate / Real.sqrt (1 + coordinate ^ 2))
    (beta * Real.sqrt (1 + coordinate ^ 2) / (2 * y)) normalized
  simpa only [div_pow, one_pow, square, one_div_mul_eq_div] using coherent

def MaximizesNonnegativeAt (response : Real -> Real) (area : Real) : Prop :=
  0 ≤ area ∧ ∀ other : Real, 0 ≤ other -> response other ≤ response area

def NumericallyOptimalAt (response : Real -> Real) (area error : Real) : Prop :=
  0 ≤ area ∧ 0 ≤ error ∧
    ∀ other : Real, 0 ≤ other -> response other ≤ response area + error

theorem the_torrey_maximum_transfers_by_halving_its_parameter
    (beta : Real) (maximum : MaximizesNonnegativeAt torreyPeak beta) :
    MaximizesNonnegativeAt SourceBeamParameters.equationNineteenAverage (beta / 2) := by
  refine ⟨div_nonneg maximum.1 (by norm_num), ?_⟩
  intro other nonnegative
  have bound := maximum.2 (2 * other) (by positivity)
  simpa [torreyPeak] using bound

theorem a_controlled_numerical_value_retains_near_optimality
    (response : Real -> Real) (optimum selected error : Real)
    (maximum : MaximizesNonnegativeAt response optimum)
    (selectedNonnegative : 0 ≤ selected) (errorNonnegative : 0 ≤ error)
    (calculation : |response optimum - response selected| ≤ error) :
    NumericallyOptimalAt response selected error := by
  refine ⟨selectedNonnegative, errorNonnegative, ?_⟩
  intro other nonnegative
  have comparison := maximum.2 other nonnegative
  have upper := (abs_le.mp calculation).2
  linarith

/-- Central full width at half maximum, not half that width and not a
later half-height crossing beyond a subsidiary peak. -/
def CentralFWHMAt (response : Real -> Real) (width : Real) : Prop :=
  0 < width ∧ 0 < response 0 ∧ (∀ coordinate, response coordinate ≤ response 0) ∧
    response (width / 2) = response 0 / 2 ∧
    (∀ coordinate : Real, |coordinate| < width / 2 -> response 0 / 2 < response coordinate) ∧
    (∀ coordinate : Real, response (-coordinate) = response coordinate)

def SharperButWeakerAt (strong weak : Real -> Real) (strongWidth weakWidth : Real) : Prop :=
  CentralFWHMAt strong strongWidth ∧ CentralFWHMAt weak weakWidth ∧
    weakWidth < strongWidth ∧ weak 0 < strong 0

/-- A resolved peak, rather than a stationary point or a flat plateau. -/
def StrictLocalPeakAt (response : Real -> Real) (location : Real) : Prop :=
  ∃ radius : Real, 0 < radius ∧ ∀ coordinate : Real,
    0 < |coordinate - location| -> |coordinate - location| < radius ->
      response coordinate < response location

def FirstPositiveSidePeakAt (response : Real -> Real) (location : Real) : Prop :=
  0 < location ∧ 0 < response location ∧ response location < response 0 ∧
    StrictLocalPeakAt response location ∧
    (∀ other : Real, 0 < other -> StrictLocalPeakAt response other -> location ≤ other) ∧
    ∃ valley : Real, 0 < valley ∧ valley < location ∧ response valley < response location

theorem a_first_positive_side_peak_is_unique (response : Real -> Real) (first second : Real)
    (left : FirstPositiveSidePeakAt response first) (right : FirstPositiveSidePeakAt response second) :
    first = second :=
  le_antisymm (left.2.2.2.2.1 second right.1 right.2.2.2.1)
    (right.2.2.2.2.1 first left.1 left.2.2.2.1)

theorem a_positive_rescaling_transports_a_strict_local_peak
    (response : Real -> Real) (location scale : Real)
    (peak : StrictLocalPeakAt response location) (positive : 0 < scale) :
    StrictLocalPeakAt (fun coordinate => response (coordinate / scale)) (location * scale) := by
  obtain ⟨radius, radiusPositive, peaked⟩ := peak
  refine ⟨radius * scale, mul_pos radiusPositive positive, ?_⟩
  intro coordinate distinct close
  have difference : coordinate / scale - location = (coordinate - location * scale) / scale := by
    field_simp
  have value : location * scale / scale = location := by field_simp
  change response (coordinate / scale) < response (location * scale / scale)
  rw [value]
  apply peaked
  · rw [difference, abs_div, abs_of_pos positive]
    exact div_pos distinct positive
  · rw [difference, abs_div, abs_of_pos positive]
    exact (div_lt_iff₀ positive).2 close

theorem a_positive_rescaling_transports_the_first_side_peak
    (response : Real -> Real) (location scale : Real)
    (peak : FirstPositiveSidePeakAt response location) (positive : 0 < scale) :
    FirstPositiveSidePeakAt (fun coordinate => response (coordinate / scale)) (location * scale) := by
  have value : location * scale / scale = location := by field_simp
  refine ⟨mul_pos peak.1 positive, by simpa only [value] using peak.2.1,
    by simpa only [value, zero_div] using peak.2.2.1,
    a_positive_rescaling_transports_a_strict_local_peak _ _ _ peak.2.2.2.1 positive, ?_, ?_⟩
  · intro other otherPositive otherPeak
    have inverse := a_positive_rescaling_transports_a_strict_local_peak
      (fun coordinate => response (coordinate / scale)) other (1 / scale) otherPeak (by positivity)
    have cancel (coordinate : Real) : coordinate / (1 / scale) / scale = coordinate := by field_simp
    simp only [cancel, mul_one_div] at inverse
    have order := peak.2.2.2.2.1 (other / scale) (div_pos otherPositive positive) inverse
    exact (le_div_iff₀ positive).1 order
  · obtain ⟨valley, valleyPositive, before, lower⟩ := peak.2.2.2.2.2
    refine ⟨valley * scale, mul_pos valleyPositive positive,
      mul_lt_mul_of_pos_right before positive, ?_⟩
    simpa [ne_of_gt positive] using lower

theorem a_central_full_width_is_unique (response : Real -> Real) (first second : Real)
    (firstWidth : CentralFWHMAt response first) (secondWidth : CentralFWHMAt response second) :
    first = second := by
  rcases lt_trichotomy first second with smaller | same | larger
  · have inside := secondWidth.2.2.2.2.1 (first / 2)
      (by rw [abs_of_pos (by linarith [firstWidth.1] : 0 < first / 2)]; linarith)
    linarith [firstWidth.2.2.2.1]
  · exact same
  · have inside := firstWidth.2.2.2.2.1 (second / 2)
      (by rw [abs_of_pos (by linarith [secondWidth.1] : 0 < second / 2)]; linarith)
    linarith [secondWidth.2.2.2.1]

theorem positive_amplitude_scaling_preserves_the_full_width
    (response : Real -> Real) (width factor : Real)
    (fullWidth : CentralFWHMAt response width) (positive : 0 < factor) :
    CentralFWHMAt (fun coordinate => factor * response coordinate) width := by
  refine ⟨fullWidth.1, mul_pos positive fullWidth.2.1, ?_, ?_, ?_, ?_⟩
  · intro coordinate
    exact mul_le_mul_of_nonneg_left (fullWidth.2.2.1 coordinate) (le_of_lt positive)
  · dsimp only
    rw [fullWidth.2.2.2.1]
    ring
  · intro coordinate inside
    have above := mul_lt_mul_of_pos_left (fullWidth.2.2.2.2.1 coordinate inside) positive
    simpa only [mul_div_assoc] using above
  · intro coordinate
    dsimp only
    rw [fullWidth.2.2.2.2.2 coordinate]

theorem a_positive_peak_normalization_preserves_and_reflects_the_full_width
    (response : Real -> Real) (width : Real) (positive : 0 < response 0) :
    CentralFWHMAt (fun coordinate => response coordinate / response 0) width ↔ CentralFWHMAt response width := by
  constructor
  · intro normalized
    have scaled := positive_amplitude_scaling_preserves_the_full_width _ width (response 0) normalized positive
    have cancel : (fun coordinate => response 0 * (response coordinate / response 0)) = response := by
      funext coordinate
      field_simp
    rw [cancel] at scaled
    exact scaled
  · intro original
    have scaled := positive_amplitude_scaling_preserves_the_full_width response width (1 / response 0)
      original (by positivity)
    simpa only [one_div_mul_eq_div] using scaled

theorem a_positive_frequency_rescaling_transports_the_full_width
    (response : Real -> Real) (width scale : Real)
    (fullWidth : CentralFWHMAt response width) (positive : 0 < scale) :
    CentralFWHMAt (fun frequency => response (frequency / scale)) (width * scale) := by
  have edge : width * scale / 2 / scale = width / 2 := by field_simp
  refine ⟨mul_pos fullWidth.1 positive, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using fullWidth.2.1
  · intro frequency
    simpa using fullWidth.2.2.1 (frequency / scale)
  · simpa only [edge, zero_div] using fullWidth.2.2.2.1
  · intro frequency inside
    simp only [zero_div]
    apply fullWidth.2.2.2.2.1
    rw [abs_div, abs_of_pos positive]
    apply (div_lt_iff₀ positive).2
    nlinarith
  · intro frequency
    simpa only [neg_div] using fullWidth.2.2.2.2.2 (frequency / scale)

namespace Countermodels

open CoherentTwoState

def compactBackground (width coordinate : Real) : Real :=
  max 0 (1 - |coordinate| / width) / 2

theorem compact_background_is_a_continuous_probability (width : Real) (positive : 0 < width) :
    Continuous (compactBackground width) ∧
      ∀ coordinate : Real, 0 ≤ compactBackground width coordinate ∧ compactBackground width coordinate ≤ 1 / 2 := by
  refine ⟨by unfold compactBackground; fun_prop, ?_⟩
  intro coordinate
  have nonnegative : 0 ≤ |coordinate| / width := div_nonneg (abs_nonneg _) (le_of_lt positive)
  constructor
  · exact div_nonneg (le_max_left _ _) (by norm_num)
  · apply (div_le_iff₀ (by norm_num : (0 : Real) < 2)).2
    have maximum : max 0 (1 - |coordinate| / width) ≤ (1 : Real) :=
      max_le (by norm_num) (by linarith)
    nlinarith

theorem compact_background_has_its_actual_full_width (width : Real) (positive : 0 < width) :
    CentralFWHMAt (compactBackground width) width := by
  have center : compactBackground width 0 = 1 / 2 := by norm_num [compactBackground]
  refine ⟨positive, by rw [center]; norm_num, ?_, ?_, ?_, ?_⟩
  · intro coordinate
    rw [center]
    exact (compact_background_is_a_continuous_probability width positive).2 coordinate |>.2
  · rw [center]
    have half : |width / 2| / width = 1 / 2 := by
      rw [abs_of_pos (div_pos positive (by norm_num))]
      field_simp
    norm_num [compactBackground, half]
  · intro coordinate inside
    rw [center]
    have ratio : |coordinate| / width < 1 / 2 := (div_lt_iff₀ positive).2 (by linarith)
    have comparison := le_max_right (0 : Real) (1 - |coordinate| / width)
    unfold compactBackground
    linarith
  · intro coordinate
    simp [compactBackground]

theorem identical_far_tails_do_not_determine_the_completed_background_width :
    (Continuous (compactBackground 1) ∧ Continuous (compactBackground 2)) ∧
    (∀ coordinate : Real, (0 ≤ compactBackground 1 coordinate ∧ compactBackground 1 coordinate ≤ 1 / 2) ∧
      (0 ≤ compactBackground 2 coordinate ∧ compactBackground 2 coordinate ≤ 1 / 2)) ∧
    CentralFWHMAt (compactBackground 1) 1 ∧ CentralFWHMAt (compactBackground 2) 2 ∧
    (∀ coordinate : Real, 2 ≤ |coordinate| -> compactBackground 1 coordinate = compactBackground 2 coordinate) ∧
    ¬CentralFWHMAt (compactBackground 1) 2 := by
  have first := compact_background_is_a_continuous_probability 1 (by norm_num)
  have second := compact_background_is_a_continuous_probability 2 (by norm_num)
  have firstWidth := compact_background_has_its_actual_full_width 1 (by norm_num)
  refine ⟨⟨first.1, second.1⟩, fun coordinate => ⟨first.2 coordinate, second.2 coordinate⟩,
    firstWidth, compact_background_has_its_actual_full_width 2 (by norm_num), ?_, ?_⟩
  · intro coordinate far
    have lower : 1 - |coordinate| / 1 ≤ 0 := by linarith
    have upper : 1 - |coordinate| / 2 ≤ 0 := by linarith
    simp only [compactBackground, max_eq_left lower, max_eq_left upper]
  · intro otherWidth
    have equality := a_central_full_width_is_unique _ 1 2 firstWidth otherWidth
    norm_num at equality

theorem a_positive_flat_response_is_not_a_resolved_side_peak :
    (0 : Real) < (fun _ : Real => (1 : Real) / 2) 1 ∧
    (∀ coordinate : Real, (fun _ : Real => (1 : Real) / 2) coordinate ≤ (1 : Real) / 2) ∧
    ¬StrictLocalPeakAt (fun _ : Real => (1 : Real) / 2) 1 := by
  refine ⟨by norm_num, fun _ => le_rfl, ?_⟩
  rintro ⟨radius, positive, peaked⟩
  have distance : |1 + radius / 2 - 1| = radius / 2 := by
    rw [show 1 + radius / 2 - 1 = radius / 2 by ring, abs_of_pos (by positivity)]
  have impossible := peaked (1 + radius / 2) (by rw [distance]; positivity)
    (by rw [distance]; linarith)
  exact (lt_irrefl _ impossible)

def pulseResponse (area : Real) : Real :=
  transitionProbability ((pulseMatrix 1 0 area).mulVec lowerState)

theorem a_near_optimal_coherent_pulse_need_not_be_an_exact_maximum :
    NonvacuousCoherentTransitionAt (pulseMatrix 1 0 (Real.pi / 4)) lowerState
      ((pulseMatrix 1 0 (Real.pi / 4)).mulVec lowerState) (1 / 2) ∧
    NumericallyOptimalAt pulseResponse (Real.pi / 4) (1 / 2) ∧
    ¬MaximizesNonnegativeAt pulseResponse (Real.pi / 4) := by
  have value (area : Real) : pulseResponse area = Real.sin area ^ 2 := by
    simp [pulseResponse, single_pulse_transition_probability]
  have half : pulseResponse (Real.pi / 4) = 1 / 2 := by
    norm_num [value, div_pow, Real.sq_sqrt]
  have maximum : MaximizesNonnegativeAt pulseResponse (Real.pi / 2) := by
    refine ⟨by positivity, ?_⟩
    intro area _nonnegative
    simpa [value] using Real.sin_sq_le_one area
  have coherent := single_pulse_realizes_coherent_transition 1 0 (Real.pi / 4) (by norm_num)
  norm_num [div_pow, Real.sq_sqrt] at coherent
  refine ⟨coherent, ?_, ?_⟩
  · exact a_controlled_numerical_value_retains_near_optimality _ _ _ _ maximum
      (by positivity) (by norm_num) (by rw [half, value]; norm_num)
  · intro alleged
    have bound := alleged.2 (Real.pi / 2) (by positivity)
    rw [half, value] at bound
    norm_num at bound

/-- A diagnostic Lorentzian family. The member (1/2, 1) is Torrey's
large-field limiting profile, not Ramsey's Gaussian velocity-averaged curve. -/
def lorentzResponse (height scale coordinate : Real) : Real :=
  height / (1 + (coordinate / scale) ^ 2)

theorem the_lorentzian_full_width_is_twice_its_half_width (height scale : Real)
    (heightPositive : 0 < height) (scalePositive : 0 < scale) :
    CentralFWHMAt (lorentzResponse height scale) (2 * scale) := by
  have scaleNonzero := ne_of_gt scalePositive
  have center : lorentzResponse height scale 0 = height := by simp [lorentzResponse]
  refine ⟨by positivity, by simpa only [center] using heightPositive, ?_, ?_, ?_, ?_⟩
  · intro coordinate
    rw [center]
    apply (div_le_iff₀ (by positivity : 0 < 1 + (coordinate / scale) ^ 2)).2
    nlinarith [mul_nonneg (le_of_lt heightPositive) (sq_nonneg (coordinate / scale))]
  · norm_num [lorentzResponse, scaleNonzero]
  · intro coordinate inside
    rw [center]
    have interval := abs_lt.mp inside
    have upper : coordinate / scale < 1 := (div_lt_one scalePositive).2 (by linarith)
    have lower : -1 < coordinate / scale := (lt_div_iff₀ scalePositive).2 (by linarith)
    have square : (coordinate / scale) ^ 2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr upper) (by linarith : 0 < coordinate / scale + 1)]
    apply (lt_div_iff₀ (by positivity : 0 < 1 + (coordinate / scale) ^ 2)).2
    nlinarith [mul_pos heightPositive (sub_pos.mpr square)]
  · intro coordinate
    simp [lorentzResponse, neg_div]

theorem a_sharper_weaker_probability_curve_can_fall_below_a_fixed_signal_threshold :
    SharperButWeakerAt (lorentzResponse 1 1) (lorentzResponse (1 / 16) (1 / 2)) 2 1 ∧
    (∀ coordinate, 0 ≤ lorentzResponse (1 / 16) (1 / 2) coordinate ∧
      lorentzResponse (1 / 16) (1 / 2) coordinate ≤ 1) ∧
    ¬(1 / 8 ≤ lorentzResponse (1 / 16) (1 / 2) 0) := by
  have strong := the_lorentzian_full_width_is_twice_its_half_width 1 1 (by norm_num) (by norm_num)
  have weak := the_lorentzian_full_width_is_twice_its_half_width (1 / 16) (1 / 2)
    (by norm_num) (by norm_num)
  norm_num only [mul_one, mul_one_div_cancel] at strong weak
  refine ⟨⟨strong, weak, by norm_num, by norm_num [lorentzResponse]⟩, ?_, ?_⟩
  · intro coordinate
    constructor
    · unfold lorentzResponse; positivity
    · apply (div_le_iff₀ (by positivity : 0 < 1 + (coordinate / (1 / 2)) ^ 2)).2
      nlinarith [sq_nonneg (coordinate / (1 / 2))]
  · norm_num [lorentzResponse]

theorem small_absolute_error_can_keep_a_large_normalized_error_and_distinct_widths
    (signal : Real) (positive : 0 < signal) (atMostOne : signal ≤ 1) :
    CentralFWHMAt (lorentzResponse signal 1) 2 ∧
    CentralFWHMAt (lorentzResponse signal 2) 4 ∧
    (∀ coordinate : Real,
      (0 ≤ lorentzResponse signal 1 coordinate ∧ lorentzResponse signal 1 coordinate ≤ 1) ∧
      (0 ≤ lorentzResponse signal 2 coordinate ∧ lorentzResponse signal 2 coordinate ≤ 1) ∧
      |lorentzResponse signal 1 coordinate - lorentzResponse signal 2 coordinate| ≤ signal) ∧
    |lorentzResponse signal 1 1 / lorentzResponse signal 1 0 -
      lorentzResponse signal 2 1 / lorentzResponse signal 2 0| = 3 / 10 := by
  have bounded (scale coordinate : Real) :
      0 ≤ lorentzResponse signal scale coordinate ∧ lorentzResponse signal scale coordinate ≤ signal := by
    refine ⟨by unfold lorentzResponse; positivity, ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 1 + (coordinate / scale) ^ 2)).2
    nlinarith [mul_nonneg (le_of_lt positive) (sq_nonneg (coordinate / scale))]
  refine ⟨by simpa using the_lorentzian_full_width_is_twice_its_half_width signal 1 positive (by norm_num),
    by
      have width := the_lorentzian_full_width_is_twice_its_half_width signal 2 positive (by norm_num)
      norm_num at width
      exact width, ?_, ?_⟩
  · intro coordinate
    have first := bounded 1 coordinate
    have second := bounded 2 coordinate
    exact ⟨⟨first.1, first.2.trans atMostOne⟩, ⟨second.1, second.2.trans atMostOne⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have first : lorentzResponse signal 1 1 / lorentzResponse signal 1 0 = 1 / 2 := by
      norm_num [lorentzResponse]
      field_simp
    have second : lorentzResponse signal 2 1 / lorentzResponse signal 2 0 = 4 / 5 := by
      norm_num [lorentzResponse]
      field_simp
    rw [first, second]
    norm_num

def twoSpeedFringe (coordinate : Real) : Real := (fringeKernel coordinate 1 + fringeKernel coordinate 3) / 2

theorem the_mean_speed_does_not_determine_the_averaged_interference :
    ((1 : Real) + 3) / 2 = 2 ∧ twoSpeedFringe 0 = 1 ∧
    (∀ coordinate : Real, 0 ≤ twoSpeedFringe coordinate ∧ twoSpeedFringe coordinate ≤ 1) ∧
    twoSpeedFringe (3 / 2) = 0 ∧ fringeKernel (3 / 2) 2 = 1 / 2 ∧
    ¬twoSpeedFringe (3 / 2) = fringeKernel (3 / 2) 2 := by
  have phaseOne : Real.pi * (3 / 2) / 1 = Real.pi / 2 + Real.pi := by ring
  have phaseThree : Real.pi * (3 / 2) / 3 = Real.pi / 2 := by ring
  have phaseMean : Real.pi * (3 / 2) / 2 = Real.pi - Real.pi / 4 := by ring
  have averaged : twoSpeedFringe (3 / 2) = 0 := by
    norm_num [twoSpeedFringe, fringeKernel, phaseOne, phaseThree, Real.cos_add_pi]
  have atMean : fringeKernel (3 / 2) 2 = 1 / 2 := by
    norm_num [fringeKernel, phaseMean, Real.cos_pi_sub, div_pow, Real.sq_sqrt]
  refine ⟨by norm_num, by norm_num [twoSpeedFringe, fringeKernel], ?_, averaged, atMean, ?_⟩
  · intro coordinate
    have first := Real.cos_sq_le_one (Real.pi * coordinate / 1)
    have second := Real.cos_sq_le_one (Real.pi * coordinate / 3)
    unfold twoSpeedFringe fringeKernel
    constructor
    · positivity
    · linarith
  · rw [averaged, atMean]
    norm_num

theorem zero_drive_normalized_fringe_is_not_the_weak_profile :
    normalizedNearResponse 0 0 = 0 ∧ weakNormalizedProfile 0 = 1 ∧
      ¬normalizedNearResponse 0 0 = weakNormalizedProfile 0 := by
  have zero : nearResponse 0 0 = 0 := by simp [nearResponse, sourceAverage, sourceIntegral]
  simp [normalizedNearResponse, zero, weak_profile_has_unit_peak]

def detunedStrongBeam : SourceBeamParameters := ⟨1, 1, 1, 1, 1, 1⟩

def detunedWeakBeam : SourceBeamParameters := detunedStrongBeam.withPulseArea (1 / 2)

theorem weakening_the_same_detuned_beam_can_leave_the_near_regime :
    detunedStrongBeam.PhysicalParametersAt ∧ detunedWeakBeam.PhysicalParametersAt ∧
    detunedStrongBeam.NearPulseRegimeAt (3 / 4) ∧
    detunedWeakBeam.interactionDetuning = detunedStrongBeam.interactionDetuning ∧
    detunedWeakBeam.freePhaseScale = detunedStrongBeam.freePhaseScale ∧
    detunedWeakBeam.oscillatingCoupling < detunedStrongBeam.oscillatingCoupling ∧
    ¬detunedWeakBeam.NearPulseRegimeAt (3 / 4) := by
  refine ⟨by norm_num [detunedStrongBeam, SourceBeamParameters.PhysicalParametersAt],
    by norm_num [detunedWeakBeam, detunedStrongBeam, SourceBeamParameters.withPulseArea, SourceBeamParameters.PhysicalParametersAt],
    by norm_num [detunedStrongBeam, SourceBeamParameters.NearPulseRegimeAt], rfl, rfl,
    by norm_num [detunedWeakBeam, detunedStrongBeam, SourceBeamParameters.withPulseArea], ?_⟩
  intro near
  have bound := detunedWeakBeam.near_regime_at_nonzero_detuning_requires_larger_coupling (3 / 4) near (by norm_num [detunedWeakBeam, detunedStrongBeam, SourceBeamParameters.withPulseArea])
  norm_num [detunedWeakBeam, detunedStrongBeam, SourceBeamParameters.withPulseArea] at bound

end Countermodels

end
end ResonanceLineShape

/-- Conventional single driven region. Coupling and detuning use cyclic
frequency, unlike the angular coupling in the separated-field Hamiltonian. -/
structure ConventionalBeamParameters where
  cyclicCoupling : Real
  drivenLength : Real
  mostProbableSpeed : Real

namespace ConventionalBeamParameters

set_option backward.isDefEq.respectTransparency false
noncomputable section

def PhysicalAt (beam : ConventionalBeamParameters) : Prop :=
  0 < beam.cyclicCoupling ∧ 0 < beam.drivenLength ∧ 0 < beam.mostProbableSpeed

def beta (beam : ConventionalBeamParameters) : Real :=
  2 * Real.pi * beam.drivenLength * beam.cyclicCoupling / beam.mostProbableSpeed

def responseAt (beam : ConventionalBeamParameters) (cyclicDetuning : Real) : Real :=
  ResonanceLineShape.conventionalResponse beam.beta (cyclicDetuning / beam.cyclicCoupling)

/-- The separate rounded coefficient in Torrey equation (12), not an exact
product of the printed coefficients in equations (9) and (11). -/
def nominalWidth (beam : ConventionalBeamParameters) : Real :=
  (134 : Real) / 125 * beam.mostProbableSpeed / beam.drivenLength

theorem an_actual_conventional_full_width_has_its_cyclic_frequency_scale
    (beam : ConventionalBeamParameters) (physical : beam.PhysicalAt) (width : Real)
    (calculation : ResonanceLineShape.CentralFWHMAt
      (ResonanceLineShape.conventionalResponse beam.beta) width) :
    ResonanceLineShape.CentralFWHMAt beam.responseAt (width * beam.cyclicCoupling) :=
  ResonanceLineShape.a_positive_frequency_rescaling_transports_the_full_width
    _ _ _ calculation physical.1

set_option backward.isDefEq.respectTransparency false in
theorem nominal_width_ratio_retains_the_two_distinct_lengths
    (beam : ConventionalBeamParameters) (physical : beam.PhysicalAt)
    (separation : Real) (positive : 0 < separation) :
    ((16 : Real) / 25 * beam.mostProbableSpeed / separation) / beam.nominalWidth =
      (40 : Real) / 67 * (beam.drivenLength / separation) := by
  unfold nominalWidth
  field_simp [ne_of_gt physical.2.1, ne_of_gt physical.2.2, ne_of_gt positive]
  ring

namespace Countermodels

def unitLengthBeam : ConventionalBeamParameters := ⟨3 / 5, 1, 1⟩

def fullMagnetWithLongPulses : ConventionalBeamParameters := ⟨3 / 10, 2, 1⟩

/-- Positive, nominally tuned data outside the short-pulse approximation.
This rejects extrapolating the displayed width formulas, not the exact
response of a real long-pulse apparatus. -/
theorem common_total_length_does_not_control_nominal_width_ratio :
    fullMagnetWithLongPulses.PhysicalAt ∧
      fullMagnetWithLongPulses.beta = (6 : Real) / 5 * Real.pi ∧
      fullMagnetWithLongPulses.drivenLength = 1 + 2 * (1 / 2 : Real) ∧
      ((16 : Real) / 25) / fullMagnetWithLongPulses.nominalWidth = 80 / 67 ∧
      ¬(16 : Real) / 25 < fullMagnetWithLongPulses.nominalWidth := by
  refine ⟨by norm_num [fullMagnetWithLongPulses, PhysicalAt], ?_, ?_, ?_, ?_⟩
  · dsimp [fullMagnetWithLongPulses, beta]; ring
  all_goals norm_num [fullMagnetWithLongPulses, nominalWidth]

theorem the_printed_common_length_ratio_is_not_exactly_point_six :
    unitLengthBeam.PhysicalAt ∧
      ((16 : Real) / 25) / unitLengthBeam.nominalWidth = 40 / 67 ∧
      |((16 : Real) / 25) / unitLengthBeam.nominalWidth - 3 / 5| = 1 / 335 ∧
      ¬((16 : Real) / 25) / unitLengthBeam.nominalWidth = 3 / 5 := by
  norm_num [unitLengthBeam, PhysicalAt, nominalWidth]

theorem torreys_printed_width_coefficients_also_require_rounding :
    (1787 : Real) / 1000 * (3 / 5) = 5361 / 5000 ∧
      |(1787 : Real) / 1000 * (3 / 5) - 134 / 125| = 1 / 5000 ∧
      ¬(1787 : Real) / 1000 * (3 / 5) = 134 / 125 := by
  norm_num

end Countermodels

end
end ConventionalBeamParameters

/-- All widths and width errors use the same cyclic-frequency unit.
The actual widths belong to calculated profiles, not directly to observations. -/
structure WidthComparisonReadout where
  nominalNarrow : Real
  nominalReference : Real
  actualNarrow : Real
  actualReference : Real
  narrowError : Real
  referenceError : Real

namespace WidthComparisonReadout

set_option backward.isDefEq.respectTransparency false
noncomputable section

def ErrorsControlledAt (readout : WidthComparisonReadout) : Prop :=
  0 ≤ readout.narrowError ∧ 0 ≤ readout.referenceError ∧
    |readout.actualNarrow - readout.nominalNarrow| ≤ readout.narrowError ∧
    |readout.actualReference - readout.nominalReference| ≤ readout.referenceError

def NominalGapResolvedAt (readout : WidthComparisonReadout) : Prop :=
  readout.narrowError + readout.referenceError < readout.nominalReference - readout.nominalNarrow

def ReferenceResolvedAt (readout : WidthComparisonReadout) : Prop :=
  readout.referenceError < readout.nominalReference

def ratioErrorAllowance (readout : WidthComparisonReadout) : Real :=
  (readout.narrowError + |readout.nominalNarrow / readout.nominalReference| * readout.referenceError) /
    (readout.nominalReference - readout.referenceError)

theorem errors_and_resolved_gap_derive_actual_narrowing
    (readout : WidthComparisonReadout) (errors : readout.ErrorsControlledAt)
    (margin : readout.NominalGapResolvedAt) :
    readout.actualNarrow < readout.actualReference := by
  have narrow := (abs_le.mp errors.2.2.1).2
  have reference := (abs_le.mp errors.2.2.2).1
  dsimp [NominalGapResolvedAt] at margin
  linarith

theorem errors_and_resolved_reference_control_the_ratio
    (readout : WidthComparisonReadout) (errors : readout.ErrorsControlledAt)
    (resolved : readout.ReferenceResolvedAt) :
    0 < readout.actualReference ∧
      |readout.actualNarrow / readout.actualReference - readout.nominalNarrow / readout.nominalReference| ≤
        readout.ratioErrorAllowance := by
  have lowerPositive : 0 < readout.nominalReference - readout.referenceError := sub_pos.mpr resolved
  have nominalPositive : 0 < readout.nominalReference := lt_of_le_of_lt errors.2.1 resolved
  have lower : readout.nominalReference - readout.referenceError ≤ readout.actualReference := by
    linarith [(abs_le.mp errors.2.2.2).1]
  have actualPositive : 0 < readout.actualReference := lt_of_lt_of_le lowerPositive lower
  have identity : readout.actualNarrow / readout.actualReference - readout.nominalNarrow / readout.nominalReference =
      ((readout.actualNarrow - readout.nominalNarrow) -
        (readout.nominalNarrow / readout.nominalReference) * (readout.actualReference - readout.nominalReference)) /
          readout.actualReference := by
    field_simp [ne_of_gt nominalPositive, ne_of_gt actualPositive]
    ring
  have numerator : |(readout.actualNarrow - readout.nominalNarrow) -
      (readout.nominalNarrow / readout.nominalReference) * (readout.actualReference - readout.nominalReference)| ≤
      readout.narrowError + |readout.nominalNarrow / readout.nominalReference| * readout.referenceError := by
    calc
      _ ≤ |readout.actualNarrow - readout.nominalNarrow| +
          |(readout.nominalNarrow / readout.nominalReference) * (readout.actualReference - readout.nominalReference)| :=
        abs_sub _ _
      _ = |readout.actualNarrow - readout.nominalNarrow| +
          |readout.nominalNarrow / readout.nominalReference| * |readout.actualReference - readout.nominalReference| := by rw [abs_mul]
      _ ≤ _ := add_le_add errors.2.2.1 (mul_le_mul_of_nonneg_left errors.2.2.2 (abs_nonneg _))
  have numeratorNonnegative : 0 ≤ readout.narrowError +
      |readout.nominalNarrow / readout.nominalReference| * readout.referenceError :=
    add_nonneg errors.1 (mul_nonneg (abs_nonneg _) errors.2.1)
  refine ⟨actualPositive, ?_⟩
  rw [identity, abs_div, abs_of_pos actualPositive]
  exact (div_le_div_of_nonneg_right numerator (le_of_lt actualPositive)).trans
    (div_le_div_of_nonneg_left numeratorNonnegative lowerPositive lower)

theorem a_nominal_ratio_bound_transfers_with_both_width_errors
    (readout : WidthComparisonReadout) (errors : readout.ErrorsControlledAt)
    (resolved : readout.ReferenceResolvedAt) (target nominalRatioError : Real)
    (nominal : |readout.nominalNarrow / readout.nominalReference - target| ≤ nominalRatioError) :
    |readout.actualNarrow / readout.actualReference - target| ≤ nominalRatioError + readout.ratioErrorAllowance := by
  have controlled := (readout.errors_and_resolved_reference_control_the_ratio errors resolved).2
  calc
    _ = |(readout.actualNarrow / readout.actualReference - readout.nominalNarrow / readout.nominalReference) +
        (readout.nominalNarrow / readout.nominalReference - target)| := by congr 1; ring
    _ ≤ |readout.actualNarrow / readout.actualReference - readout.nominalNarrow / readout.nominalReference| +
        |readout.nominalNarrow / readout.nominalReference - target| := abs_add_le _ _
    _ ≤ _ := by linarith

namespace Countermodels

open ResonanceLineShape ResonanceLineShape.Countermodels

/-- Diagnostic transition-probability profiles, not fits to Ramsey's data. -/
def BoundedProfilesRealizeWidthsAt (readout : WidthComparisonReadout) : Prop :=
  (Continuous (compactBackground readout.actualNarrow) ∧ Continuous (compactBackground readout.actualReference)) ∧
    (∀ coordinate : Real,
      (0 ≤ compactBackground readout.actualNarrow coordinate ∧ compactBackground readout.actualNarrow coordinate ≤ 1 / 2) ∧
      (0 ≤ compactBackground readout.actualReference coordinate ∧ compactBackground readout.actualReference coordinate ≤ 1 / 2)) ∧
    CentralFWHMAt (compactBackground readout.actualNarrow) readout.actualNarrow ∧
    CentralFWHMAt (compactBackground readout.actualReference) readout.actualReference

theorem positive_widths_have_bounded_profile_realizations (readout : WidthComparisonReadout)
    (narrow : 0 < readout.actualNarrow) (reference : 0 < readout.actualReference) :
    BoundedProfilesRealizeWidthsAt readout := by
  have first := compact_background_is_a_continuous_probability readout.actualNarrow narrow
  have second := compact_background_is_a_continuous_probability readout.actualReference reference
  exact ⟨⟨first.1, second.1⟩, fun coordinate => ⟨first.2 coordinate, second.2 coordinate⟩,
    compact_background_has_its_actual_full_width _ narrow,
    compact_background_has_its_actual_full_width _ reference⟩

def unresolvedNarrowError : WidthComparisonReadout := ⟨3 / 5, 1, 11 / 10, 1, 1 / 2, 0⟩
def unresolvedReferenceError : WidthComparisonReadout := ⟨3 / 5, 1, 3 / 5, 1 / 2, 0, 1 / 2⟩
def touchingWidthIntervals : WidthComparisonReadout := ⟨3 / 5, 1, 4 / 5, 4 / 5, 1 / 5, 1 / 5⟩
def unresolvedRatioDenominator : WidthComparisonReadout := ⟨3 / 5, 1, 3 / 5, 1 / 10, 0, 1⟩

theorem ignoring_the_narrow_width_error_can_reverse_the_comparison :
    BoundedProfilesRealizeWidthsAt unresolvedNarrowError ∧ unresolvedNarrowError.ErrorsControlledAt ∧
      unresolvedNarrowError.referenceError < unresolvedNarrowError.nominalReference - unresolvedNarrowError.nominalNarrow ∧
      ¬unresolvedNarrowError.actualNarrow < unresolvedNarrowError.actualReference := by
  refine ⟨positive_widths_have_bounded_profile_realizations _
    (by norm_num [unresolvedNarrowError]) (by norm_num [unresolvedNarrowError]), ?_⟩
  norm_num [unresolvedNarrowError, ErrorsControlledAt]

theorem ignoring_the_reference_width_error_can_reverse_the_comparison :
    BoundedProfilesRealizeWidthsAt unresolvedReferenceError ∧ unresolvedReferenceError.ErrorsControlledAt ∧
      unresolvedReferenceError.narrowError < unresolvedReferenceError.nominalReference - unresolvedReferenceError.nominalNarrow ∧
      ¬unresolvedReferenceError.actualNarrow < unresolvedReferenceError.actualReference := by
  refine ⟨positive_widths_have_bounded_profile_realizations _
    (by norm_num [unresolvedReferenceError]) (by norm_num [unresolvedReferenceError]), ?_⟩
  norm_num [unresolvedReferenceError, ErrorsControlledAt]

theorem a_nonstrict_gap_budget_does_not_establish_strict_narrowing :
    BoundedProfilesRealizeWidthsAt touchingWidthIntervals ∧ touchingWidthIntervals.ErrorsControlledAt ∧
      touchingWidthIntervals.narrowError + touchingWidthIntervals.referenceError =
        touchingWidthIntervals.nominalReference - touchingWidthIntervals.nominalNarrow ∧
      ¬touchingWidthIntervals.actualNarrow < touchingWidthIntervals.actualReference := by
  refine ⟨positive_widths_have_bounded_profile_realizations _
    (by norm_num [touchingWidthIntervals]) (by norm_num [touchingWidthIntervals]), ?_⟩
  norm_num [touchingWidthIntervals, ErrorsControlledAt]

theorem a_positive_reference_width_does_not_resolve_the_error_denominator :
    BoundedProfilesRealizeWidthsAt unresolvedRatioDenominator ∧ unresolvedRatioDenominator.ErrorsControlledAt ∧
      0 < unresolvedRatioDenominator.actualReference ∧
      unresolvedRatioDenominator.referenceError = unresolvedRatioDenominator.nominalReference ∧
      unresolvedRatioDenominator.ratioErrorAllowance = 0 ∧
      ¬|unresolvedRatioDenominator.actualNarrow / unresolvedRatioDenominator.actualReference -
          unresolvedRatioDenominator.nominalNarrow / unresolvedRatioDenominator.nominalReference| ≤
        unresolvedRatioDenominator.ratioErrorAllowance := by
  refine ⟨positive_widths_have_bounded_profile_realizations _
    (by norm_num [unresolvedRatioDenominator]) (by norm_num [unresolvedRatioDenominator]), ?_⟩
  norm_num [unresolvedRatioDenominator, ErrorsControlledAt, ratioErrorAllowance]

end Countermodels

end
end WidthComparisonReadout

/-- Dimensionless source labels, not assertions that numerical roots are exact. -/
structure SourceWidthCoefficients where
  central : Real
  subsidiary : Real
  broad : Real

namespace SourceWidthCoefficients

set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Figure 2, p. 697. The first two labels use L; the broad label uses l. -/
def figureTwo : SourceWidthCoefficients := ⟨13 / 20, 61 / 50, 7 / 5⟩

/-- Equation (22), p. 698. These are retained separately from Figure 2. -/
def equationTwentyTwo : SourceWidthCoefficients := ⟨16 / 25, 123 / 100, 7 / 5⟩

def centralWidth (display : SourceWidthCoefficients) (beam : SourceBeamParameters) : Real :=
  display.central * beam.mostProbableSpeed / beam.freeRegionLength

def subsidiarySpacing (display : SourceWidthCoefficients) (beam : SourceBeamParameters) : Real :=
  display.subsidiary * beam.mostProbableSpeed / beam.freeRegionLength

def broadWidth (display : SourceWidthCoefficients) (beam : SourceBeamParameters) : Real :=
  display.broad * beam.mostProbableSpeed / beam.pulseRegionLength

theorem printed_near_labels_differ_with_the_same_positive_frequency_scale
    (beam : SourceBeamParameters) (physical : beam.PhysicalParametersAt) :
    figureTwo.centralWidth beam - equationTwentyTwo.centralWidth beam =
      beam.mostProbableSpeed / (100 * beam.freeRegionLength) ∧
    equationTwentyTwo.subsidiarySpacing beam - figureTwo.subsidiarySpacing beam =
      beam.mostProbableSpeed / (100 * beam.freeRegionLength) ∧
    figureTwo.broadWidth beam = equationTwentyTwo.broadWidth beam ∧
    0 < beam.mostProbableSpeed / (100 * beam.freeRegionLength) := by
  refine ⟨?_, ?_, rfl, div_pos physical.2.2.2 (mul_pos (by norm_num) physical.2.2.1)⟩
  · dsimp [figureTwo, equationTwentyTwo, centralWidth]; ring
  · dsimp [figureTwo, equationTwentyTwo, subsidiarySpacing]; ring

/-- Both labels are compared with one actual calculated central width, using
independently supplied errors. Neither display supplies that root or its error. -/
def centralComparison (beam : SourceBeamParameters) (actualWidth equationError figureError : Real) : WidthComparisonReadout where
  nominalNarrow := equationTwentyTwo.centralWidth beam
  nominalReference := figureTwo.centralWidth beam
  actualNarrow := actualWidth
  actualReference := actualWidth
  narrowError := equationError
  referenceError := figureError

theorem fitting_one_width_to_both_displays_requires_a_sufficient_error_budget
    (beam : SourceBeamParameters) (physical : beam.PhysicalParametersAt)
    (actualWidth equationError figureError : Real)
    (errors : (centralComparison beam actualWidth equationError figureError).ErrorsControlledAt) :
    beam.mostProbableSpeed / (100 * beam.freeRegionLength) ≤ equationError + figureError := by
  by_contra unresolved
  have difference := (printed_near_labels_differ_with_the_same_positive_frequency_scale beam physical).1
  have margin : (centralComparison beam actualWidth equationError figureError).NominalGapResolvedAt := by
    change equationError + figureError < figureTwo.centralWidth beam - equationTwentyTwo.centralWidth beam
    rw [difference]
    exact lt_of_not_ge unresolved
  have impossible := (centralComparison beam actualWidth equationError figureError)
    |>.errors_and_resolved_gap_derive_actual_narrowing errors margin
  exact lt_irrefl actualWidth impossible

namespace Countermodels

def distinctRegionBeam : SourceBeamParameters := ⟨(12 / 5) * Real.pi, 0, 0, 1, 4, 8⟩

theorem physical_display_values_do_not_identify_the_two_near_labels :
    distinctRegionBeam.PhysicalParametersAt ∧ distinctRegionBeam.pulseArea = (3 / 5) * Real.pi ∧
    figureTwo.centralWidth distinctRegionBeam = 13 / 10 ∧
    equationTwentyTwo.centralWidth distinctRegionBeam = 32 / 25 ∧
    figureTwo.subsidiarySpacing distinctRegionBeam = 61 / 25 ∧
    equationTwentyTwo.subsidiarySpacing distinctRegionBeam = 123 / 50 ∧
    ¬figureTwo.centralWidth distinctRegionBeam = equationTwentyTwo.centralWidth distinctRegionBeam := by
  norm_num [distinctRegionBeam, SourceBeamParameters.PhysicalParametersAt, SourceBeamParameters.pulseArea,
    figureTwo, equationTwentyTwo, centralWidth, subsidiarySpacing, Real.pi_ne_zero]
  ring

theorem the_broad_label_does_not_use_the_near_axis_scale :
    distinctRegionBeam.PhysicalParametersAt ∧
    figureTwo.broadWidth distinctRegionBeam = 56 / 5 ∧
    figureTwo.broad * distinctRegionBeam.mostProbableSpeed / distinctRegionBeam.freeRegionLength = 14 / 5 ∧
    ¬figureTwo.broadWidth distinctRegionBeam =
      figureTwo.broad * distinctRegionBeam.mostProbableSpeed / distinctRegionBeam.freeRegionLength := by
  norm_num [distinctRegionBeam, SourceBeamParameters.PhysicalParametersAt, figureTwo, broadWidth, Real.pi_ne_zero]

theorem a_bounded_profile_can_fit_both_nominal_displays_without_identifying_them :
    ResonanceLineShape.CentralFWHMAt (ResonanceLineShape.Countermodels.compactBackground (129 / 100)) (129 / 100) ∧
    (centralComparison distinctRegionBeam (129 / 100) (1 / 100) (1 / 100)).ErrorsControlledAt ∧
    ¬figureTwo.centralWidth distinctRegionBeam = equationTwentyTwo.centralWidth distinctRegionBeam := by
  refine ⟨ResonanceLineShape.Countermodels.compact_background_has_its_actual_full_width _ (by norm_num), ?_, ?_⟩
  · norm_num [centralComparison, distinctRegionBeam, figureTwo, equationTwentyTwo, centralWidth,
      WidthComparisonReadout.ErrorsControlledAt]
  · norm_num [distinctRegionBeam, figureTwo, equationTwentyTwo, centralWidth]

end Countermodels
end
end SourceWidthCoefficients

/-- A completed broad background in angular drive frequency. The source
does not calculate its entire central interpolation from the far formula. -/
structure SourceBackgroundReadout where
  probabilityAtAngularFrequency : Real -> Real
  peakAngularFrequency : Real
  fullWidthCycles : Real
  widthErrorTarget : Real
  peakFrequencyErrorTarget : Real

namespace SourceBackgroundReadout

noncomputable section

def centeredResponse (background : SourceBackgroundReadout) (cyclicOffset : Real) : Real :=
  background.probabilityAtAngularFrequency (background.peakAngularFrequency + 2 * Real.pi * cyclicOffset)

def AdmissibleCompletionAt (background : SourceBackgroundReadout) : Prop :=
  Continuous background.probabilityAtAngularFrequency ∧
    (∀ drive : Real, 0 ≤ background.probabilityAtAngularFrequency drive ∧
      background.probabilityAtAngularFrequency drive ≤ 1 / 2) ∧
    ResonanceLineShape.CentralFWHMAt background.centeredResponse background.fullWidthCycles

end
end SourceBackgroundReadout

namespace SourceBeamParameters.Countermodels

noncomputable section

def captionReferenceBeam : SourceBeamParameters := ⟨(3 / 10) * Real.pi, 0, 0, 1, 1, 1⟩
def captionThirdBeam : SourceBeamParameters :=
  { captionReferenceBeam with oscillatingCoupling := captionReferenceBeam.oscillatingCoupling / 3 }
def equationTwentyOneBeam : SourceBeamParameters := captionReferenceBeam.withPulseArea (1 / 5)

theorem literal_equation_and_caption_prescriptions_have_distinct_physical_areas :
    captionReferenceBeam.PhysicalParametersAt ∧ captionThirdBeam.PhysicalParametersAt ∧
      equationTwentyOneBeam.PhysicalParametersAt ∧ captionReferenceBeam.pulseArea = (3 : Real) / 5 * Real.pi ∧
      captionThirdBeam.pulseArea = Real.pi / 5 ∧ equationTwentyOneBeam.pulseArea = 1 / 5 ∧
      ¬captionThirdBeam.pulseArea = equationTwentyOneBeam.pulseArea := by
  have reference : captionReferenceBeam.PhysicalParametersAt := by
    norm_num [captionReferenceBeam, PhysicalParametersAt, Real.pi_ne_zero]
  have third : captionThirdBeam.PhysicalParametersAt := by
    norm_num [captionThirdBeam, captionReferenceBeam, PhysicalParametersAt, Real.pi_ne_zero]
  have literal := captionReferenceBeam.a_positive_area_replacement_has_physical_parameters reference
    (1 / 5) (by norm_num)
  have referenceArea : captionReferenceBeam.pulseArea = (3 : Real) / 5 * Real.pi := by
    dsimp [captionReferenceBeam, pulseArea]; ring
  have thirdArea : captionThirdBeam.pulseArea = Real.pi / 5 := by
    dsimp [captionThirdBeam, captionReferenceBeam, pulseArea]; ring
  have literalArea : equationTwentyOneBeam.pulseArea = 1 / 5 :=
    captionReferenceBeam.replacing_the_pulse_area_retains_its_physical_definition reference _
  refine ⟨reference, third, literal, referenceArea, thirdArea, literalArea, ?_⟩
  rw [thirdArea, literalArea]
  linarith [Real.pi_gt_three]

end
end SourceBeamParameters.Countermodels

/-- Numerical controls are validation inputs, not historical error estimates.
Root positions are dimensionless. Width and spacing errors use cyclic frequency;
ratio, geometry, and probability errors are dimensionless. -/
structure SourceLineShapeControls where
  unroundedTorreyOptimum : Real
  optimizationErrorTarget : Real
  selectedDimensionlessFWHM : Real
  weakerDimensionlessFWHM : Real
  widthErrorTarget : Real
  conventionalDimensionlessFWHM : Real
  conventionalWidthErrorTarget : Real
  finitePulseGeometryTolerance : Real
  comparisonRatioErrorTarget : Real
  subsidiaryPeakLocation : Real
  subsidiarySpacingErrorTarget : Real

/-- User-specified validation tolerances and source-moment estimates for the
near/far frequency ranges. These are data, not claimed proofs or numbers
reported in the 1950 paper. -/
structure SourceBeamApproximationControls where
  absoluteErrorTarget : Real
  nearRelativeTolerance : Real
  farPhaseThreshold : Real
  nearErrorEnvelopeAt : Real -> Real -> Real
  farCosineErrorAt : Real -> Real
  farSineErrorAt : Real -> Real


structure SeparatedFieldFramework (T : RamseyTypes) where
  molecularBeam : T.System
  lowerState : T.State
  upperState : T.State
  spinHalfMoment : T.Spin
  higherSpinMoment : T.Spin
  firstInteractionRegion : T.Region
  intermediateRegion : T.Region
  secondInteractionRegion : T.Region
  firstOscillatingField : T.Field
  secondOscillatingField : T.Field
  fixedField : T.Field
  pulseDuration : T.Duration
  freeEvolutionDuration : T.Duration
  oscillatorFrequency : T.Frequency
  offResonantComparisonFrequency : T.Frequency
  interactionTransitionFrequency : T.Frequency
  meanTransitionFrequency : T.Frequency
  selectedVelocity : T.Velocity
  offResonantComparisonVelocity : T.Velocity
  mostProbableVelocity : T.Velocity
  beamVelocityDistribution : T.Distribution
  interactionRegionLength : T.Length
  separationLength : T.Length
  singleVelocityProbability : T.Probability
  higherSpinTransitionProbability : T.Probability
  averagedTransitionProbability : T.Probability
  separatedFieldCurve : T.Curve
  weakerFieldCurve : T.Curve
  conventionalCurve : T.Curve
  selectedPulseStrength : T.Strength
  weakerPulseStrength : T.Strength
  centralHalfWidth : T.Width
  subsidiarySpacing : T.Width
  broadBackgroundWidth : T.Width
  conventionalWidth : T.Width
  observedCentralWidth : T.Width
  observedSubsidiarySpacing : T.Width
  observedBroadWidth : T.Width
  potassiumObservation : T.Observation
  intermediateMeanSplitting : T.Quantity
  separatedFieldProcedure : T.Procedure
  separatedFieldApparatus : T.Apparatus
  selectedAgent : T.Agent
  selectedRegime : T.Regime

  frequencyValue : T.Frequency -> ℝ
  durationValue : T.Duration -> ℝ
  oscillatingCouplingValue : ℝ
  velocityValue : T.Velocity -> ℝ
  lengthValue : T.Length -> ℝ
  pulseAreaValue : T.Strength -> ℝ
  widthValue : T.Width -> ℝ
  reportedWidthKilocyclesPerSecondValueAt : T.Width -> ℝ
  probabilityValue : T.Probability -> ℝ
  sourceHamiltonianReadout : SourceHamiltonianReadout
  sourceFreeRegionProfile : SourceFreeRegionProfile
  sourceBeamApproximationControls : SourceBeamApproximationControls
  sourceLineShapeControls : SourceLineShapeControls
  conventionalBeamParameters : ConventionalBeamParameters
  broadBackgroundReadout : SourceBackgroundReadout
  coherentPulseSequenceReadout : CoherentPulseSequenceReadout
  beamVelocityAverageReadout : MolecularBeamVelocityAverageReadout
  beamVelocityAverageReadoutRepresentsAt :
    MolecularBeamVelocityAverageReadout -> T.Distribution -> T.Probability ->
      T.Probability -> T.Apparatus -> T.System -> T.Regime -> Prop

  statesDistinct : T.State -> T.State -> Prop
  twoStateSectorClosedUnderAt :
    T.State -> T.State -> T.Field -> T.Field -> T.System -> T.Regime -> Prop
  regionsOccurInOrderAt :
    T.Region -> T.Region -> T.Region -> T.System -> T.Regime -> Prop
  oscillatingFieldAppliedInAt :
    T.Field -> T.Region -> T.System -> T.Regime -> Prop
  oscillatingDriveAbsentInAt : T.Region -> T.System -> T.Regime -> Prop
  fixedFieldPresentInAt :
    T.Field -> T.Region -> T.System -> T.Regime -> Prop
  oscillatingFieldsMatchedAt :
    T.Field -> T.Field -> T.Frequency -> T.System -> T.Regime -> Prop
  preparedInStateAt : T.System -> T.State -> T.Regime -> Prop
  apparatusDimensionsFixedAt :
    T.Apparatus -> T.System -> T.Regime -> Prop
  pulseAndFreeTransitTimesInverseToVelocityAt :
    T.Duration -> T.Duration -> T.Velocity -> T.Apparatus ->
      T.System -> T.Regime -> Prop
  beamVelocityDistributionChangesTransitTimesAt :
    T.Distribution -> T.Apparatus -> T.System -> T.Regime -> Prop

  timeDependentSchrodingerEquationAppliesAt :
    T.State -> T.State -> T.System -> T.Regime -> Prop
  pulseEvolutionCalculatedAt :
    T.Field -> T.Region -> T.Duration -> T.State -> T.State ->
      T.System -> T.Regime -> Prop
  probabilityRepresentsTransitionAt :
    T.Probability -> T.State -> T.State -> T.System -> T.Velocity ->
      T.Regime -> Prop
  isSpinHalfAt : T.Spin -> T.System -> T.Regime -> Prop
  isHigherThanSpinHalfAt : T.Spin -> T.System -> T.Regime -> Prop
  oscillatingFieldWeakPerpendicularAndRotatingAboutFixedAt :
    T.Field -> T.Field -> T.System -> T.Regime -> Prop
  spinHalfMagneticMomentSpecializationCalculatedAt :
    T.Probability -> T.Spin -> T.Field -> T.Field -> T.System -> T.Regime ->
      Prop
  majoranaFormulaAppliesToHigherSpinAt :
    T.Spin -> T.Spin -> T.System -> T.Regime -> Prop
  higherSpinTransitionExtensionObtainedAt :
    T.Probability -> T.Probability -> T.Spin -> T.System -> T.Regime -> Prop

  exactResonanceFieldsReinforceAt :
    T.Field -> T.Field -> T.System -> T.Regime -> Prop
  beamHasVelocityDistributionAt :
    T.System -> T.Distribution -> T.Regime -> Prop
  intermediateFrequencyIntervalInterpolatedAt :
    T.Curve -> T.System -> T.Regime -> Prop
  intermediateFrequencyIntervalCalculatedAt :
    T.Curve -> T.System -> T.Regime -> Prop
  averagedProbabilityRepresentsCurveAt :
    T.Probability -> T.Curve -> T.System -> T.Regime -> Prop

  observationPerformedAt : T.Observation -> T.System -> T.Regime -> Prop
  observationUsesSeparatedFieldMethodAt :
    T.Observation -> T.Apparatus -> T.Regime -> Prop
  qualitativeCurveAgreementAt :
    T.Observation -> T.Curve -> T.Regime -> Prop
  sharpAndBroadResonancesHaveFrequencyOffsetAt :
    T.Observation -> T.Regime -> Prop
  intermediateVersusWireMeanFieldDifferenceProbablyAccountsForOffsetAt :
    T.Field -> T.Region -> T.Region -> T.Region -> T.Observation ->
      T.Regime -> Prop
  intermediateVersusWireMeanFieldDifferenceEstablishedAsOffsetCauseAt :
    T.Field -> T.Region -> T.Region -> T.Region -> T.Observation ->
      T.Regime -> Prop
  localFieldVariationProbablyAccountsForDiscrepancyAt :
    T.Observation -> T.Regime -> Prop
  localFieldVariationEstablishedAsCauseAt :
    T.Observation -> T.Regime -> Prop

  highFrequencyUseIsAdvantageousAt :
    T.Apparatus -> T.System -> T.Regime -> Prop
  noDriveRegionSpectroscopyPossibleAt :
    T.Quantity -> T.Region -> T.System -> T.Regime -> Prop
  neutronInMagnetizedIronApplicationProposedAt : T.Regime -> Prop
  neutronInMagnetizedIronApplicationCompletedAt : T.Regime -> Prop
  universalTwentyfoldPrecisionGainEstablishedAt : T.Regime -> Prop

  procedureMeasuresAt :
    T.Procedure -> T.Quantity -> T.System -> T.Regime -> Prop
  apparatusImplementsAt :
    T.Apparatus -> T.Procedure -> T.Regime -> Prop
  apparatusAccessibleToAt : T.Agent -> T.Apparatus -> T.Regime -> Prop

namespace SeparatedFieldFramework

variable {T : RamseyTypes}

/-! ## Equation-(12) value data -/

/-- The interaction-region detuning `ω₀ - ω` in Ramsey's equation (5). -/
def interactionDetuningValue
    (framework : SeparatedFieldFramework T) : ℝ :=
  framework.frequencyValue framework.interactionTransitionFrequency -
    framework.frequencyValue framework.oscillatorFrequency

/-- The intermediate-region detuning `λ = [(W̄_q-W̄_p)/ℏ] - ω` from equation
(11), represented by the selected space-mean transition frequency. -/
def intermediateDetuningValue
    (framework : SeparatedFieldFramework T) : ℝ :=
  framework.frequencyValue framework.meanTransitionFrequency -
    framework.frequencyValue framework.oscillatorFrequency

/-- The physical relative phase accumulated through the drive-free region
at an arbitrary drive frequency and positive molecular speed. -/
noncomputable def freeEvolutionRelativePhaseAt
    (framework : SeparatedFieldFramework T)
    (driveFrequency : T.Frequency) (velocity : ℝ) : ℝ :=
  (framework.frequencyValue framework.meanTransitionFrequency -
    framework.frequencyValue driveFrequency) *
      framework.lengthValue framework.separationLength / velocity

/-- Exact resonance means equality with the actual mean transition frequency,
not an uninterpreted resonance predicate. -/
def exactResonanceAt
    (framework : SeparatedFieldFramework T)
    (oscillatorFrequency meanFrequency : T.Frequency)
    (regime : T.Regime) : Prop :=
  framework.frequencyValue oscillatorFrequency =
      framework.frequencyValue meanFrequency ∧
    regime = framework.selectedRegime

/-- At exact resonance the drive-free relative phase vanishes for every
positive molecular speed in the selected physical apparatus. -/
def exactResonancePhaseAlignedForEveryVelocityAt
    (framework : SeparatedFieldFramework T)
    (firstField secondField : T.Field)
    (distribution : T.Distribution) (system : T.System)
    (regime : T.Regime) : Prop :=
  firstField = framework.firstOscillatingField ∧
    secondField = framework.secondOscillatingField ∧
      distribution = framework.beamVelocityDistribution ∧
        system = framework.molecularBeam ∧
          regime = framework.selectedRegime ∧
            0 < framework.lengthValue framework.separationLength ∧
              ∀ velocity : ℝ, 0 < velocity ->
                framework.freeEvolutionRelativePhaseAt
                  framework.oscillatorFrequency velocity = 0

/-- An off-resonant full-cycle phase coincidence for one positive molecular
speed fails at a distinct positive speed; this is Ramsey's false resonance. -/
def offResonantReinforcementVelocityDependentAt
    (framework : SeparatedFieldFramework T)
    (firstField secondField : T.Field)
    (distribution : T.Distribution) (system : T.System)
    (regime : T.Regime) : Prop :=
  firstField = framework.firstOscillatingField ∧
    secondField = framework.secondOscillatingField ∧
      distribution = framework.beamVelocityDistribution ∧
        system = framework.molecularBeam ∧
          regime = framework.selectedRegime ∧
            framework.frequencyValue framework.offResonantComparisonFrequency ≠
              framework.frequencyValue framework.meanTransitionFrequency ∧
              0 < framework.lengthValue framework.separationLength ∧
                0 < framework.velocityValue framework.selectedVelocity ∧
                  0 < framework.velocityValue
                    framework.offResonantComparisonVelocity ∧
                    framework.velocityValue framework.selectedVelocity ≠
                      framework.velocityValue
                        framework.offResonantComparisonVelocity ∧
                      ∃ cycleCount : ℤ, cycleCount ≠ 0 ∧
                        framework.freeEvolutionRelativePhaseAt
                            framework.offResonantComparisonFrequency
                              (framework.velocityValue framework.selectedVelocity) =
                          (cycleCount : ℝ) * (2 * Real.pi) ∧
                          framework.freeEvolutionRelativePhaseAt
                              framework.offResonantComparisonFrequency
                                (framework.velocityValue
                                  framework.offResonantComparisonVelocity) ≠
                            (cycleCount : ℝ) * (2 * Real.pi)

/-- Ramsey's generalized pulse frequency
`a = sqrt((ω₀-ω)^2 + (2b)^2)` from equation (5). -/
noncomputable def generalizedPulseFrequencyValue
    (framework : SeparatedFieldFramework T) : ℝ :=
  Real.sqrt
    (framework.interactionDetuningValue ^ 2 +
      (2 * framework.oscillatingCouplingValue) ^ 2)

/-- The `cos θ = (ω₀-ω)/a` coefficient in equation (5). -/
noncomputable def mixingCosineValue
    (framework : SeparatedFieldFramework T) : ℝ :=
  framework.interactionDetuningValue /
    framework.generalizedPulseFrequencyValue

/-- The `sin θ = 2b/a` coefficient in equation (5). -/
noncomputable def mixingSineValue
    (framework : SeparatedFieldFramework T) : ℝ :=
  2 * framework.oscillatingCouplingValue /
    framework.generalizedPulseFrequencyValue

/-- The pulse phase `aτ/2` used in equation (12). -/
noncomputable def pulsePhaseValue
    (framework : SeparatedFieldFramework T) : ℝ :=
  framework.generalizedPulseFrequencyValue *
      framework.durationValue framework.pulseDuration / 2

/-- The drive-free intermediate phase `λT/2` used in equation (12). -/
noncomputable def freeDetuningPhaseValue
    (framework : SeparatedFieldFramework T) : ℝ :=
  framework.intermediateDetuningValue *
      framework.durationValue framework.freeEvolutionDuration / 2

/-- Frequency equality removes the drive-free relative phase for every
positive molecular speed, rather than only for a selected phase coincidence. -/
theorem exact_resonance_annuls_relative_phase_for_every_positive_velocity
    (framework : SeparatedFieldFramework T)
    (resonance : framework.exactResonanceAt
      framework.oscillatorFrequency framework.meanTransitionFrequency
        framework.selectedRegime) :
    ∀ velocity : ℝ, 0 < velocity ->
      framework.freeEvolutionRelativePhaseAt
        framework.oscillatorFrequency velocity = 0 := by
  intro velocity _positive
  simp [freeEvolutionRelativePhaseAt, resonance.1]

/-- The same exact-frequency equality makes the equation-(12) selected
intermediate detuning phase vanish. -/
theorem exact_resonance_annuls_selected_equation_twelve_free_phase
    (framework : SeparatedFieldFramework T)
    (resonance : framework.exactResonanceAt
      framework.oscillatorFrequency framework.meanTransitionFrequency
        framework.selectedRegime) :
    framework.freeDetuningPhaseValue = 0 := by
  simp [freeDetuningPhaseValue, intermediateDetuningValue, resonance.1]

/-- The right-hand side of Ramsey's equation (12), isolated so finite
countermodels can test it without fabricating a full apparatus. -/
noncomputable def equationTwelveProbabilityValue
    (sineMixing cosineMixing pulsePhase freePhase : ℝ) : ℝ :=
  4 * sineMixing ^ 2 * Real.sin pulsePhase ^ 2 *
    (Real.cos freePhase * Real.cos pulsePhase -
      cosineMixing * Real.sin freePhase * Real.sin pulsePhase) ^ 2

/-- Ramsey's journal p. 697 equation (12) for one selected molecular
velocity. Nonzero coupling keeps the equation-(5) mixing ratios away from
Lean's totalized zero division; the velocity-distribution average remains a
later, independent paper calculation. -/
def EquationTwelveProbabilityFormulaAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.oscillatingCouplingValue ≠ 0 /\
    framework.probabilityValue framework.singleVelocityProbability =
      equationTwelveProbabilityValue
        framework.mixingSineValue framework.mixingCosineValue
          framework.pulsePhaseValue framework.freeDetuningPhaseValue

/-- A nonzero oscillating coupling makes Ramsey's generalized pulse
frequency strictly positive, so equation (5)'s mixing ratios are meaningful. -/
theorem nonzero_coupling_makes_generalized_pulse_frequency_positive
    (framework : SeparatedFieldFramework T)
    (nonzeroCoupling : framework.oscillatingCouplingValue ≠ 0) :
    0 < framework.generalizedPulseFrequencyValue := by
  have doubledNonzero : 2 * framework.oscillatingCouplingValue ≠ 0 :=
    mul_ne_zero (by norm_num) nonzeroCoupling
  have couplingSquarePositive :
      0 < (2 * framework.oscillatingCouplingValue) ^ 2 :=
    sq_pos_of_ne_zero doubledNonzero
  exact Real.sqrt_pos.2
    (add_pos_of_nonneg_of_pos
      (sq_nonneg framework.interactionDetuningValue)
      couplingSquarePositive)

/-- The original equation-(5) mixing coefficients describe one normalized
two-state rotation; their names alone do not guarantee that normalization. -/
theorem nonzero_coupling_normalizes_mixing_coefficients
    (framework : SeparatedFieldFramework T)
    (nonzeroCoupling : framework.oscillatingCouplingValue ≠ 0) :
    framework.mixingSineValue ^ 2 + framework.mixingCosineValue ^ 2 = 1 := by
  have positiveFrequency :=
    framework.nonzero_coupling_makes_generalized_pulse_frequency_positive
      nonzeroCoupling
  have frequencySquare :
      framework.generalizedPulseFrequencyValue ^ 2 =
        framework.interactionDetuningValue ^ 2 +
          (2 * framework.oscillatingCouplingValue) ^ 2 := by
    exact
      Real.sq_sqrt
        (add_nonneg
          (sq_nonneg framework.interactionDetuningValue)
          (sq_nonneg (2 * framework.oscillatingCouplingValue)))
  unfold mixingSineValue mixingCosineValue
  rw [div_pow, div_pow, ← add_div]
  rw [add_comm, ← frequencySquare]
  exact div_self (pow_ne_zero 2 (ne_of_gt positiveFrequency))

/-- The two-state equation-(12) expression is a true probability whenever
the source mixing coefficients are normalized. -/
theorem equation_twelve_expression_is_an_admissible_probability
    (sineMixing cosineMixing pulsePhase freePhase : Real)
    (normalized : sineMixing ^ 2 + cosineMixing ^ 2 = 1) :
    0 ≤ equationTwelveProbabilityValue
        sineMixing cosineMixing pulsePhase freePhase ∧
      equationTwelveProbabilityValue
        sineMixing cosineMixing pulsePhase freePhase ≤ 1 := by
  have freeNormalization := Real.sin_sq_add_cos_sq freePhase
  have pulseNormalization := Real.sin_sq_add_cos_sq pulsePhase
  have freeFactor :
      Real.cos freePhase ^ 2 + Real.sin freePhase ^ 2 = 1 := by
    nlinarith [freeNormalization]
  have sourceCauchyIdentity :
      (Real.cos freePhase * Real.cos pulsePhase -
          cosineMixing * Real.sin freePhase * Real.sin pulsePhase) ^ 2 +
        (Real.sin freePhase * Real.cos pulsePhase +
          cosineMixing * Real.cos freePhase * Real.sin pulsePhase) ^ 2 =
        Real.cos pulsePhase ^ 2 +
          cosineMixing ^ 2 * Real.sin pulsePhase ^ 2 := by
    calc
      _ = (Real.cos freePhase ^ 2 + Real.sin freePhase ^ 2) *
          (Real.cos pulsePhase ^ 2 +
            cosineMixing ^ 2 * Real.sin pulsePhase ^ 2) := by ring
      _ = _ := by rw [freeFactor, one_mul]
  have amplitudeBound :
      (Real.cos freePhase * Real.cos pulsePhase -
          cosineMixing * Real.sin freePhase * Real.sin pulsePhase) ^ 2 ≤
        Real.cos pulsePhase ^ 2 +
          cosineMixing ^ 2 * Real.sin pulsePhase ^ 2 := by
    nlinarith
      [sq_nonneg
        (Real.sin freePhase * Real.cos pulsePhase +
          cosineMixing * Real.cos freePhase * Real.sin pulsePhase)]
  have normalizedMixingAtPulse :=
    congrArg (fun value : Real => value * Real.sin pulsePhase ^ 2)
      normalized
  have complementaryBound :
      Real.cos pulsePhase ^ 2 +
          cosineMixing ^ 2 * Real.sin pulsePhase ^ 2 =
        1 - sineMixing ^ 2 * Real.sin pulsePhase ^ 2 := by
    nlinarith
  have nonnegativeCoefficient :
      0 ≤ 4 * sineMixing ^ 2 * Real.sin pulsePhase ^ 2 :=
    mul_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg sineMixing))
      (sq_nonneg (Real.sin pulsePhase))
  constructor
  · unfold equationTwelveProbabilityValue
    exact
      mul_nonneg nonnegativeCoefficient
        (sq_nonneg
          (Real.cos freePhase * Real.cos pulsePhase -
            cosineMixing * Real.sin freePhase * Real.sin pulsePhase))
  · have weightedBound :=
      mul_le_mul_of_nonneg_left amplitudeBound nonnegativeCoefficient
    have maximumBound :
        4 * (sineMixing ^ 2 * Real.sin pulsePhase ^ 2) *
            (1 - sineMixing ^ 2 * Real.sin pulsePhase ^ 2) ≤ 1 := by
      nlinarith
        [sq_nonneg
          (2 * (sineMixing ^ 2 * Real.sin pulsePhase ^ 2) - 1)]
    unfold equationTwelveProbabilityValue
    calc
      _ ≤ (4 * sineMixing ^ 2 * Real.sin pulsePhase ^ 2) *
          (Real.cos pulsePhase ^ 2 +
            cosineMixing ^ 2 * Real.sin pulsePhase ^ 2) := weightedBound
      _ = 4 * (sineMixing ^ 2 * Real.sin pulsePhase ^ 2) *
          (1 - sineMixing ^ 2 * Real.sin pulsePhase ^ 2) := by
            rw [complementaryBound]
            ring
      _ ≤ 1 := maximumBound

theorem equation_twelve_transition_probability_is_admissible
    (framework : SeparatedFieldFramework T)
    (formula : framework.EquationTwelveProbabilityFormulaAt) :
    0 ≤ framework.probabilityValue framework.singleVelocityProbability ∧
      framework.probabilityValue framework.singleVelocityProbability ≤ 1 := by
  rw [formula.2]
  exact
    equation_twelve_expression_is_an_admissible_probability
      framework.mixingSineValue framework.mixingCosineValue
        framework.pulsePhaseValue framework.freeDetuningPhaseValue
          (framework.nonzero_coupling_normalizes_mixing_coefficients formula.1)

/-! ## Source-valued coherent evolution -/

/-- The selected numerical frequencies and coupling belong to the actual
energy-valued Hamiltonian in equations (1)-(5). -/
def SourceHamiltonianCalibrationAt
    (framework : SeparatedFieldFramework T) : Prop :=
  0 < framework.sourceHamiltonianReadout.reducedPlanckConstant ∧
    framework.sourceHamiltonianReadout.oscillatorAngularFrequency =
      framework.frequencyValue framework.oscillatorFrequency ∧
    framework.sourceHamiltonianReadout.oscillatingCoupling =
      framework.oscillatingCouplingValue ∧
    framework.sourceHamiltonianReadout.transitionAngularFrequency =
      framework.frequencyValue framework.interactionTransitionFrequency

/-- Physical identification of the selected spatial profile and apparatus
readouts. The time/space-mean identity and its propagator are derived below. -/
def SourceFreeRegionCalibrationAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.sourceFreeRegionProfile.CommonEnergyBasisAt ∧
    framework.sourceFreeRegionProfile.reducedPlanckConstant =
      framework.sourceHamiltonianReadout.reducedPlanckConstant ∧
    framework.sourceFreeRegionProfile.totalLength =
      framework.lengthValue framework.separationLength ∧
    0 < framework.velocityValue framework.selectedVelocity ∧
    framework.durationValue framework.freeEvolutionDuration =
      framework.sourceFreeRegionProfile.transitTime
        (framework.velocityValue framework.selectedVelocity) ∧
    framework.frequencyValue framework.meanTransitionFrequency =
      framework.sourceFreeRegionProfile.meanTransitionAngularFrequency

theorem selected_profile_phase_is_the_source_mean_detuning
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceFreeRegionCalibrationAt) :
    framework.sourceFreeRegionProfile.reducedDetuningPhase
        (framework.frequencyValue framework.oscillatorFrequency)
        (framework.velocityValue framework.selectedVelocity) =
      framework.freeDetuningPhaseValue := by
  rcases calibration with ⟨source, _hbar, _length, positiveSpeed, duration, frequency⟩
  rw [SourceFreeRegionProfile.reduced_phase_is_mean_detuning_times_half_transit
    _ _ _ source positiveSpeed, ← duration, ← frequency]
  rfl

/-- The original free-region calculation now retains actual Schrodinger
solutions in the common basis and the derived reduced propagator. -/
def freeRelativePhaseCalculatedAt
    (framework : SeparatedFieldFramework T)
    (field : T.Field) (region : T.Region) (duration : T.Duration)
    (lower upper : T.State) (system : T.System) (regime : T.Regime) : Prop :=
  field = framework.fixedField ∧ region = framework.intermediateRegion ∧
    duration = framework.freeEvolutionDuration ∧ lower = framework.lowerState ∧
    upper = framework.upperState ∧ system = framework.molecularBeam ∧
    regime = framework.selectedRegime ∧ framework.SourceFreeRegionCalibrationAt ∧
    (∀ segment ∈ framework.sourceFreeRegionProfile.segments,
      ∀ initial : CoherentTwoState.StateVector,
        CoherentTwoState.SolvesSchrodingerAt segment.angularGenerator
          (fun time => (SourceFreeRegionProfile.diagonalEvolution
            (fun i => segment.energy i /
              framework.sourceFreeRegionProfile.reducedPlanckConstant) time).mulVec initial)) ∧
    framework.sourceFreeRegionProfile.reducedPropagator
        (framework.frequencyValue framework.oscillatorFrequency)
        (framework.velocityValue framework.selectedVelocity) =
      CoherentTwoState.freeMatrix framework.freeDetuningPhaseValue

/-- Equation (9) includes both actual energy averages and the chronological
laboratory phases; the selected frequency is calibrated to their splitting. -/
def meanFrequencyFromSpaceMeanEnergiesCalculatedAt
    (framework : SeparatedFieldFramework T)
    (field : T.Field) (region : T.Region) (frequency : T.Frequency)
    (lower upper : T.State) (system : T.System) (regime : T.Regime) : Prop :=
  field = framework.fixedField ∧ region = framework.intermediateRegion ∧
    frequency = framework.meanTransitionFrequency ∧ lower = framework.lowerState ∧
    upper = framework.upperState ∧ system = framework.molecularBeam ∧
    regime = framework.selectedRegime ∧ framework.SourceFreeRegionCalibrationAt ∧
    framework.sourceFreeRegionProfile.LongitudinalSpaceMeanReductionAt

theorem source_profile_calibration_derives_free_evolution
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceFreeRegionCalibrationAt) :
    framework.freeRelativePhaseCalculatedAt framework.fixedField
      framework.intermediateRegion framework.freeEvolutionDuration
      framework.lowerState framework.upperState framework.molecularBeam
      framework.selectedRegime := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, calibration, ?_, ?_⟩
  · exact framework.sourceFreeRegionProfile
      |>.every_source_segment_solves_its_actual_schrodinger_equation calibration.1
  · rw [SourceFreeRegionProfile.reduced_propagator_is_source_free_matrix,
      framework.selected_profile_phase_is_the_source_mean_detuning calibration]

theorem source_profile_calibration_derives_space_mean_frequency
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceFreeRegionCalibrationAt) :
    framework.meanFrequencyFromSpaceMeanEnergiesCalculatedAt framework.fixedField
      framework.intermediateRegion framework.meanTransitionFrequency
      framework.lowerState framework.upperState framework.molecularBeam
      framework.selectedRegime :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, calibration,
    framework.sourceFreeRegionProfile
      |>.source_profile_has_longitudinal_space_mean_reduction calibration.1⟩

/-- The physical source supplies the three successive endpoint equations and
the Born readout. Equation (12) is not one of these inputs. -/
def SelectedCoherentSourceEvolutionAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.oscillatingCouplingValue ≠ 0 ∧
    framework.SourceHamiltonianCalibrationAt ∧
    framework.SourceFreeRegionCalibrationAt ∧
    framework.sourceFreeRegionProfile.SourcePulseFreePulseEquationsAt
      framework.coherentPulseSequenceReadout
      (framework.frequencyValue framework.oscillatorFrequency)
      (framework.velocityValue framework.selectedVelocity)
      framework.mixingSineValue framework.mixingCosineValue framework.pulsePhaseValue ∧
    framework.probabilityValue framework.singleVelocityProbability =
      CoherentTwoState.transitionProbability
        framework.coherentPulseSequenceReadout.afterSecondPulse

theorem selected_source_profile_derives_reduced_segment_equations
    (framework : SeparatedFieldFramework T)
    (source : framework.SelectedCoherentSourceEvolutionAt) :
    framework.coherentPulseSequenceReadout.SourceSegmentEquationsAt
      framework.mixingSineValue framework.mixingCosineValue
      framework.pulsePhaseValue framework.freeDetuningPhaseValue := by
  rw [← framework.selected_profile_phase_is_the_source_mean_detuning source.2.2.1]
  exact framework.sourceFreeRegionProfile.source_profile_gives_reduced_segment_equations
    framework.coherentPulseSequenceReadout _ _ _ _ _ source.2.2.2.1

/-- Equation (10)'s composed amplitude, in the same reduced frame as the
three endpoint vectors; the Hamiltonian calibration is retained. -/
def successiveEvolutionAmplitudeCalculatedAt
    (framework : SeparatedFieldFramework T)
    (firstRegion freeRegion secondRegion : T.Region)
    (lower upper : T.State) (system : T.System) (regime : T.Regime) : Prop :=
  firstRegion = framework.firstInteractionRegion ∧
    freeRegion = framework.intermediateRegion ∧
    secondRegion = framework.secondInteractionRegion ∧
    lower = framework.lowerState ∧ upper = framework.upperState ∧
    system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    framework.SourceHamiltonianCalibrationAt ∧
    framework.coherentPulseSequenceReadout.afterSecondPulse =
      (CoherentTwoState.pulseFreePulseMatrix framework.mixingSineValue
        framework.mixingCosineValue framework.pulsePhaseValue
        framework.freeDetuningPhaseValue).mulVec CoherentTwoState.lowerState

/-- The source probability is the squared modulus of the actual selected
final complex amplitude, not an independently assignable predicate. -/
def transitionProbabilityFromAmplitudeCalculatedAt
    (framework : SeparatedFieldFramework T)
    (probability : T.Probability) (lower upper : T.State)
    (system : T.System) (regime : T.Regime) : Prop :=
  probability = framework.singleVelocityProbability ∧
    lower = framework.lowerState ∧ upper = framework.upperState ∧
    system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    framework.probabilityValue probability =
      CoherentTwoState.transitionProbability
        framework.coherentPulseSequenceReadout.afterSecondPulse

theorem source_segment_evolution_derives_equation_twelve
    (framework : SeparatedFieldFramework T)
    (source : framework.SelectedCoherentSourceEvolutionAt) :
    framework.EquationTwelveProbabilityFormulaAt := by
  refine ⟨source.1, ?_⟩
  exact framework.coherentPulseSequenceReadout
    |>.source_segments_and_born_readout_derive_probability _ _ _ _ _
      (framework.selected_source_profile_derives_reduced_segment_equations source)
      source.2.2.2.2

theorem source_segment_evolution_realizes_actual_coherent_transition
    (framework : SeparatedFieldFramework T)
    (source : framework.SelectedCoherentSourceEvolutionAt) :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseFreePulseMatrix framework.mixingSineValue
        framework.mixingCosineValue framework.pulsePhaseValue
        framework.freeDetuningPhaseValue)
      CoherentTwoState.lowerState
      framework.coherentPulseSequenceReadout.afterSecondPulse
      (framework.probabilityValue framework.singleVelocityProbability) :=
  framework.coherentPulseSequenceReadout
    |>.source_segments_realize_nonvacuous_coherent_transition _ _ _ _ _
      (framework.nonzero_coupling_normalizes_mixing_coefficients source.1)
      (framework.selected_source_profile_derives_reduced_segment_equations source)
      source.2.2.2.2

set_option backward.isDefEq.respectTransparency false in
theorem source_hamiltonian_has_the_normalized_rotating_generator
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceHamiltonianCalibrationAt)
    (nonzeroCoupling : framework.oscillatingCouplingValue ≠ 0) :
    framework.sourceHamiltonianReadout.rotatingAngularGenerator =
      CoherentTwoState.rotatingGenerator framework.mixingSineValue
        framework.mixingCosineValue framework.generalizedPulseFrequencyValue := by
  have nonzeroFrequency := ne_of_gt
    (framework.nonzero_coupling_makes_generalized_pulse_frequency_positive nonzeroCoupling)
  have sineProduct : framework.generalizedPulseFrequencyValue *
      framework.mixingSineValue = 2 * framework.oscillatingCouplingValue := by
    unfold mixingSineValue
    field_simp
  have cosineProduct : framework.generalizedPulseFrequencyValue *
      framework.mixingCosineValue = framework.interactionDetuningValue := by
    unfold mixingCosineValue
    field_simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SourceHamiltonianReadout.rotatingAngularGenerator,
      CoherentTwoState.rotatingGenerator, calibration.2.1,
      calibration.2.2.1, calibration.2.2.2,
      neg_mul, sineProduct, cosineProduct, interactionDetuningValue]

theorem selected_pulse_solves_source_rotating_frame_schrodinger_equation
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceHamiltonianCalibrationAt)
    (nonzeroCoupling : framework.oscillatingCouplingValue ≠ 0)
    (initial : CoherentTwoState.StateVector) :
    CoherentTwoState.SolvesSchrodingerAt
      framework.sourceHamiltonianReadout.rotatingAngularGenerator
      (fun time =>
        (CoherentTwoState.pulseMatrix framework.mixingSineValue
          framework.mixingCosineValue
          (framework.generalizedPulseFrequencyValue * time / 2)).mulVec initial) := by
  rw [framework.source_hamiltonian_has_the_normalized_rotating_generator
    calibration nonzeroCoupling]
  exact CoherentTwoState.pulse_solves_schrodinger _ _ _
    (framework.nonzero_coupling_normalizes_mixing_coefficients nonzeroCoupling) initial

theorem source_pulse_from_entrance_solves_laboratory_schrodinger_equation
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceHamiltonianCalibrationAt)
    (nonzeroCoupling : framework.oscillatingCouplingValue ≠ 0)
    (start : Real) (initial : CoherentTwoState.StateVector) :
    framework.sourceHamiltonianReadout.LaboratorySchrodingerAt
      (framework.sourceHamiltonianReadout.linearPhaseFrame.pulseHistoryFrom
        framework.mixingSineValue framework.mixingCosineValue
        framework.generalizedPulseFrequencyValue start initial) := by
  apply framework.sourceHamiltonianReadout.transformed_source_history_solves_laboratory_equations
    calibration.1
  rw [framework.source_hamiltonian_has_the_normalized_rotating_generator calibration nonzeroCoupling]
  exact framework.sourceHamiltonianReadout.linearPhaseFrame.rotating_pulse_from_entrance_solves_schrodinger
    _ _ _ start (framework.nonzero_coupling_normalizes_mixing_coefficients nonzeroCoupling) initial

theorem calibrated_source_pulse_realizes_nonvacuous_frame_dynamics
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceHamiltonianCalibrationAt)
    (nonzeroCoupling : framework.oscillatingCouplingValue ≠ 0)
    (start : Real) (initial : CoherentTwoState.StateVector)
    (normalized : CoherentTwoState.NormalizedAt initial) :
    framework.sourceHamiltonianReadout.linearPhaseFrame.NonvacuousFrameDynamicsAt
      (fun _ => framework.sourceHamiltonianReadout.rotatingAngularGenerator)
      (framework.sourceHamiltonianReadout.linearPhaseFrame.rotatingPulseHistoryFrom
        framework.mixingSineValue framework.mixingCosineValue
        framework.generalizedPulseFrequencyValue start initial) := by
  rw [framework.source_hamiltonian_has_the_normalized_rotating_generator calibration nonzeroCoupling]
  exact framework.sourceHamiltonianReadout.linearPhaseFrame.physical_pulse_from_entrance_has_nonvacuous_frame_dynamics
    _ _ _ start (framework.nonzero_coupling_normalizes_mixing_coefficients nonzeroCoupling) initial normalized

/-- Equation (4) retains arbitrary entrance time and initial vector, not only
an endpoint probability or a zero-origin rotating-frame trajectory. This is
the constant-drive segment, not the full on/off apparatus history. -/
def SourceLaboratoryPulseSolutionAt (framework : SeparatedFieldFramework T) : Prop :=
  ∀ start initial,
    let history := framework.sourceHamiltonianReadout.linearPhaseFrame.pulseHistoryFrom
      framework.mixingSineValue framework.mixingCosineValue
      framework.generalizedPulseFrequencyValue start initial
    framework.sourceHamiltonianReadout.LaboratorySchrodingerAt history ∧
      history start = initial ∧
      (CoherentTwoState.NormalizedAt initial → ∀ time, CoherentTwoState.NormalizedAt (history time))

theorem source_calibration_derives_the_laboratory_initial_value_solution
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceHamiltonianCalibrationAt)
    (nonzeroCoupling : framework.oscillatingCouplingValue ≠ 0) :
    framework.SourceLaboratoryPulseSolutionAt := by
  intro start initial
  refine ⟨framework.source_pulse_from_entrance_solves_laboratory_schrodinger_equation
    calibration nonzeroCoupling start initial,
    framework.sourceHamiltonianReadout.linearPhaseFrame.physical_pulse_attains_the_actual_entrance_state
      _ _ _ start initial, ?_⟩
  intro normalized
  exact (framework.calibrated_source_pulse_realizes_nonvacuous_frame_dynamics
    calibration nonzeroCoupling start initial normalized).2.2.2.1

/-! ## Operational access to the intermediate-region splitting -/

def toOperationalAccessContext
    (framework : SeparatedFieldFramework T) :
    OperationalAccessContext
      T.System T.Quantity T.Procedure T.Apparatus T.Agent T.Regime where
  procedureMeasures := framework.procedureMeasuresAt
  apparatusImplements := framework.apparatusImplementsAt
  accessibleTo := framework.apparatusAccessibleToAt

/--
The selected agent's full operational-access relation projects to the weaker
system-scoped claim that a quantity is available on the molecular beam in the
selected regime.  The projection retains no performance or existence claim.
-/
def intermediateSplittingAvailabilityContext
    (framework : SeparatedFieldFramework T) :
    ObservableAvailabilityContext T.System T.Quantity T.Regime :=
  framework.toOperationalAccessContext.toObservableAvailabilityContext
    framework.selectedAgent

def IntermediateSplittingAccessSetup
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.procedureMeasuresAt
      framework.separatedFieldProcedure framework.intermediateMeanSplitting
        framework.molecularBeam framework.selectedRegime /\
    framework.apparatusImplementsAt
        framework.separatedFieldApparatus framework.separatedFieldProcedure
          framework.selectedRegime /\
      framework.apparatusAccessibleToAt
        framework.selectedAgent framework.separatedFieldApparatus
          framework.selectedRegime

def IntermediateSplittingOperationallyAccessible
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.toOperationalAccessContext.OperationallyAccessible
    framework.selectedAgent framework.intermediateMeanSplitting
      framework.molecularBeam framework.selectedRegime

theorem separated_field_apparatus_makes_intermediate_splitting_operationally_accessible
    (framework : SeparatedFieldFramework T)
    (setup : framework.IntermediateSplittingAccessSetup) :
    framework.IntermediateSplittingOperationallyAccessible :=
  ⟨framework.separatedFieldProcedure, framework.separatedFieldApparatus,
    setup.1, setup.2.1, setup.2.2⟩

theorem separated_field_access_realizes_nonvacuous_available_splitting_sector
    (framework : SeparatedFieldFramework T)
    (setup : framework.IntermediateSplittingAccessSetup) :
    framework.intermediateSplittingAvailabilityContext
      |>.NonvacuousAvailableSectorAt
        framework.molecularBeam framework.selectedRegime
          (fun quantity => quantity = framework.intermediateMeanSplitting) :=
  operational_access_establishes_nonvacuous_singleton_availability
    framework.toOperationalAccessContext framework.selectedAgent
      framework.intermediateMeanSplitting framework.molecularBeam
        framework.selectedRegime
        (framework
          |>.separated_field_apparatus_makes_intermediate_splitting_operationally_accessible
            setup)

/-! ## Pulse/free/pulse transition route -/

def SelectedVelocityTransitTimeSetup
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.apparatusDimensionsFixedAt
      framework.separatedFieldApparatus framework.molecularBeam
        framework.selectedRegime /\
    framework.pulseAndFreeTransitTimesInverseToVelocityAt
      framework.pulseDuration framework.freeEvolutionDuration
        framework.selectedVelocity framework.separatedFieldApparatus
          framework.molecularBeam framework.selectedRegime

def SeparatedFieldSetup
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.statesDistinct framework.lowerState framework.upperState /\
    framework.twoStateSectorClosedUnderAt
        framework.lowerState framework.upperState
          framework.firstOscillatingField framework.secondOscillatingField
            framework.molecularBeam framework.selectedRegime /\
      framework.regionsOccurInOrderAt
          framework.firstInteractionRegion framework.intermediateRegion
            framework.secondInteractionRegion framework.molecularBeam
              framework.selectedRegime /\
        framework.oscillatingFieldAppliedInAt
            framework.firstOscillatingField framework.firstInteractionRegion
              framework.molecularBeam framework.selectedRegime /\
          framework.oscillatingFieldAppliedInAt
              framework.secondOscillatingField
                framework.secondInteractionRegion framework.molecularBeam
                  framework.selectedRegime /\
            framework.oscillatingDriveAbsentInAt
                framework.intermediateRegion framework.molecularBeam
                  framework.selectedRegime /\
              framework.fixedFieldPresentInAt
                  framework.fixedField framework.intermediateRegion
                    framework.molecularBeam framework.selectedRegime /\
                framework.oscillatingFieldsMatchedAt
                    framework.firstOscillatingField
                      framework.secondOscillatingField
                        framework.oscillatorFrequency framework.molecularBeam
                          framework.selectedRegime /\
                  framework.preparedInStateAt
                    framework.molecularBeam framework.lowerState
                      framework.selectedRegime /\
                    framework.SelectedVelocityTransitTimeSetup

def SeparatedEvolutionOutput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.timeDependentSchrodingerEquationAppliesAt
        framework.lowerState framework.upperState framework.molecularBeam
          framework.selectedRegime /\
      framework.pulseEvolutionCalculatedAt
          framework.firstOscillatingField framework.firstInteractionRegion
            framework.pulseDuration framework.lowerState framework.upperState
              framework.molecularBeam framework.selectedRegime /\
        framework.freeRelativePhaseCalculatedAt
            framework.fixedField framework.intermediateRegion
              framework.freeEvolutionDuration framework.lowerState
                framework.upperState framework.molecularBeam
                  framework.selectedRegime /\
          framework.meanFrequencyFromSpaceMeanEnergiesCalculatedAt
              framework.fixedField framework.intermediateRegion
                framework.meanTransitionFrequency framework.lowerState
                  framework.upperState framework.molecularBeam
                    framework.selectedRegime /\
            framework.pulseEvolutionCalculatedAt
                framework.secondOscillatingField
                  framework.secondInteractionRegion framework.pulseDuration
                    framework.lowerState framework.upperState
                      framework.molecularBeam framework.selectedRegime /\
              framework.successiveEvolutionAmplitudeCalculatedAt
                  framework.firstInteractionRegion framework.intermediateRegion
                    framework.secondInteractionRegion framework.lowerState
                      framework.upperState framework.molecularBeam
                        framework.selectedRegime /\
                framework.EquationTwelveProbabilityFormulaAt /\
                  framework.transitionProbabilityFromAmplitudeCalculatedAt
                      framework.singleVelocityProbability framework.lowerState
                        framework.upperState framework.molecularBeam
                          framework.selectedRegime /\
                    framework.probabilityRepresentsTransitionAt
                      framework.singleVelocityProbability framework.lowerState
                        framework.upperState framework.molecularBeam
                          framework.selectedVelocity framework.selectedRegime

/-- Physical identification of the two-state model and each source stage.
The actual three-vector calculation replaces the formerly supplied final
probability formula. -/
def SeparatedEvolutionInput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.timeDependentSchrodingerEquationAppliesAt
      framework.lowerState framework.upperState framework.molecularBeam
        framework.selectedRegime ∧
    framework.pulseEvolutionCalculatedAt
      framework.firstOscillatingField framework.firstInteractionRegion
        framework.pulseDuration framework.lowerState framework.upperState
          framework.molecularBeam framework.selectedRegime ∧
    framework.pulseEvolutionCalculatedAt
      framework.secondOscillatingField framework.secondInteractionRegion
        framework.pulseDuration framework.lowerState framework.upperState
          framework.molecularBeam framework.selectedRegime ∧
    framework.SelectedCoherentSourceEvolutionAt ∧
    framework.probabilityRepresentsTransitionAt
      framework.singleVelocityProbability framework.lowerState framework.upperState
        framework.molecularBeam framework.selectedVelocity framework.selectedRegime

def SeparatedEvolutionCalculation
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.SeparatedFieldSetup -> framework.SeparatedEvolutionInput

theorem source_segment_calculation_derives_separated_output
    (framework : SeparatedFieldFramework T)
    (input : framework.SeparatedEvolutionInput) :
    framework.SeparatedEvolutionOutput := by
  rcases input with ⟨schrodinger, firstPulse, secondPulse, source, represents⟩
  have segments := framework.selected_source_profile_derives_reduced_segment_equations source
  refine ⟨schrodinger, firstPulse,
    framework.source_profile_calibration_derives_free_evolution source.2.2.1,
    framework.source_profile_calibration_derives_space_mean_frequency source.2.2.1, secondPulse,
    ?_, framework.source_segment_evolution_derives_equation_twelve source,
    ?_, represents⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, source.2.1,
      framework.coherentPulseSequenceReadout
        |>.source_segments_compose_in_physical_order _ _ _ _ segments⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, source.2.2.2.2⟩

def EstablishedSeparatedFieldTransition
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.SeparatedFieldSetup /\
    framework.SeparatedEvolutionOutput

theorem established_transition_retains_calibrated_free_region_profile
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    framework.SourceFreeRegionCalibrationAt := by
  rcases transition.2 with ⟨_schrodinger, _first, free, _rest⟩
  rcases free with ⟨_, _, _, _, _, _, _, calibration, _⟩
  exact calibration

theorem established_transition_retains_source_space_mean_reduction
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    framework.sourceFreeRegionProfile.LongitudinalSpaceMeanReductionAt :=
  framework.sourceFreeRegionProfile.source_profile_has_longitudinal_space_mean_reduction
    (framework.established_transition_retains_calibrated_free_region_profile transition).1

/--
Ramsey's dependence is the actual ordered pulse/free/pulse calculation, not
mere coexistence of an applied field and a subsequently reported probability.
-/
def OrderedSeparatedTransitionDependenceAt
    (framework : SeparatedFieldFramework T)
    (sourceRegion responseRegion : T.Region) : Prop :=
  sourceRegion = framework.firstInteractionRegion /\
    responseRegion = framework.secondInteractionRegion /\
      framework.regionsOccurInOrderAt
          sourceRegion framework.intermediateRegion responseRegion
            framework.molecularBeam framework.selectedRegime /\
        framework.pulseEvolutionCalculatedAt
            framework.firstOscillatingField sourceRegion
              framework.pulseDuration framework.lowerState
                framework.upperState framework.molecularBeam
                  framework.selectedRegime /\
          framework.freeRelativePhaseCalculatedAt
              framework.fixedField framework.intermediateRegion
                framework.freeEvolutionDuration framework.lowerState
                  framework.upperState framework.molecularBeam
                    framework.selectedRegime /\
            framework.pulseEvolutionCalculatedAt
                framework.secondOscillatingField responseRegion
                  framework.pulseDuration framework.lowerState
                    framework.upperState framework.molecularBeam
                      framework.selectedRegime /\
              framework.successiveEvolutionAmplitudeCalculatedAt
                  sourceRegion framework.intermediateRegion responseRegion
                    framework.lowerState framework.upperState
                      framework.molecularBeam framework.selectedRegime /\
                framework.transitionProbabilityFromAmplitudeCalculatedAt
                  framework.singleVelocityProbability framework.lowerState
                    framework.upperState framework.molecularBeam
                      framework.selectedRegime

/--
The source and response indices are Ramsey's actual ordered beam regions. No
integral response kernel, relativistic signal cone, or deterministic outcome
is supplied by the original separated-field calculation.
-/
def toSeparatedFieldResponseCausalityContext
    (framework : SeparatedFieldFramework T) :
    ResponseCausalityContext
      T.System T.Procedure T.Field T.Probability T.Region T.Regime where
  notLaterThan := fun sourceRegion responseRegion =>
    sourceRegion = framework.firstInteractionRegion /\
      responseRegion = framework.secondInteractionRegion /\
        framework.regionsOccurInOrderAt
          sourceRegion framework.intermediateRegion responseRegion
            framework.molecularBeam framework.selectedRegime
  stimulusPresentAt := fun procedure field system region regime =>
    procedure = framework.separatedFieldProcedure /\
      field = framework.firstOscillatingField /\
        system = framework.molecularBeam /\
          regime = framework.selectedRegime /\
            region = framework.firstInteractionRegion /\
              framework.oscillatingFieldAppliedInAt field region system regime
  responsePresentAt := fun probability system region regime =>
    probability = framework.singleVelocityProbability /\
      system = framework.molecularBeam /\
        regime = framework.selectedRegime /\
          region = framework.secondInteractionRegion /\
            framework.probabilityRepresentsTransitionAt
              probability framework.lowerState framework.upperState system
                framework.selectedVelocity regime
  responseDependsOnAt :=
    fun probability procedure field system sourceRegion responseRegion regime =>
      probability = framework.singleVelocityProbability /\
        procedure = framework.separatedFieldProcedure /\
          field = framework.firstOscillatingField /\
            system = framework.molecularBeam /\
              regime = framework.selectedRegime /\
                framework.OrderedSeparatedTransitionDependenceAt
                  sourceRegion responseRegion
  responseKernelSupportsAt := fun _ _ _ _ => False

/--
The first pulse affects the final transition through the explicitly calculated
intermediate free phase, second pulse, successive amplitude, and readout.
-/
theorem separated_field_evolution_realizes_retarded_transition_response
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    framework.toSeparatedFieldResponseCausalityContext
      |>.RetardedResponseAt
        framework.separatedFieldProcedure framework.firstOscillatingField
          framework.singleVelocityProbability framework.molecularBeam
            framework.selectedRegime := by
  rcases transition with
    ⟨⟨_distinct, _closed, ordered, firstApplied, _secondApplied,
        _driveAbsent, _fixedField, _matched, _prepared, _transit⟩,
      ⟨_schrodinger, firstPulse, freePhase, _meanFrequency, secondPulse,
        successiveAmplitude, _formula, probabilityCalculated,
        probabilityRepresents⟩⟩
  constructor
  · intro sourceRegion responseRegion dependence
    rcases dependence with
      ⟨_probability, _procedure, _field, _system, _regime,
        sourceIsFirst, responseIsSecond, sourcePrecedesResponse,
        _firstPulse, _freePhase, _secondPulse, _successiveAmplitude,
        _probabilityCalculated⟩
    exact ⟨sourceIsFirst, responseIsSecond, sourcePrecedesResponse⟩
  · refine
      ⟨framework.firstInteractionRegion,
        framework.secondInteractionRegion, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, firstApplied⟩
    · exact ⟨rfl, rfl, rfl, rfl, probabilityRepresents⟩
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ordered, firstPulse,
          freePhase, secondPulse, successiveAmplitude,
          probabilityCalculated⟩

/-- The completed separated-field calculation admits no future pulse dependence. -/
theorem separated_field_transition_excludes_future_pulse_dependence
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    Not (framework.toSeparatedFieldResponseCausalityContext
      |>.FutureDependenceAt
        framework.separatedFieldProcedure framework.firstOscillatingField
          framework.singleVelocityProbability framework.molecularBeam
            framework.selectedRegime) :=
  framework.toSeparatedFieldResponseCausalityContext
    |>.retarded_response_excludes_future_dependence
      framework.separatedFieldProcedure framework.firstOscillatingField
        framework.singleVelocityProbability framework.molecularBeam
          framework.selectedRegime
            (framework
              |>.separated_field_evolution_realizes_retarded_transition_response
                transition)

theorem pulse_free_phase_and_second_pulse_establish_transition_probability
    (framework : SeparatedFieldFramework T)
    (setup : framework.SeparatedFieldSetup)
    (calculation : framework.SeparatedEvolutionCalculation) :
    framework.EstablishedSeparatedFieldTransition :=
  ⟨setup, framework.source_segment_calculation_derives_separated_output
    (calculation setup)⟩

/-- The established pulse/free/pulse transition retains Ramsey's actual
single-velocity equation (12), not only a named probability readout. -/
theorem established_transition_retains_equation_twelve_probability_formula
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    framework.EquationTwelveProbabilityFormulaAt := by
  rcases transition with
    ⟨_setup, _schrodinger, _firstPulse, _freePhase, _meanFrequency,
      _secondPulse, _successiveAmplitude, formula, _calculated,
      _represents⟩
  exact formula

/-- The retained equation-(12) formula also certifies the positive-frequency
condition needed by its equation-(5) mixing ratios. -/
theorem established_transition_has_positive_generalized_pulse_frequency
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    0 < framework.generalizedPulseFrequencyValue :=
  framework.nonzero_coupling_makes_generalized_pulse_frequency_positive
    (framework.established_transition_retains_equation_twelve_probability_formula
      transition).1

/-- The established source route retains the actual final vector, its unitary
composition, and its Born probability. -/
theorem established_transition_retains_actual_coherent_dynamics
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    CoherentTwoState.NonvacuousCoherentTransitionAt
      (CoherentTwoState.pulseFreePulseMatrix framework.mixingSineValue
        framework.mixingCosineValue framework.pulsePhaseValue
        framework.freeDetuningPhaseValue)
      CoherentTwoState.lowerState
      framework.coherentPulseSequenceReadout.afterSecondPulse
      (framework.probabilityValue framework.singleVelocityProbability) := by
  rcases transition.2 with ⟨_schrodinger, _first, _free, _mean, _second,
    amplitude, formula, probability, _represents⟩
  rcases amplitude with ⟨_, _, _, _, _, _, _, _calibration, composed⟩
  rcases probability with ⟨_, _, _, _, _, born⟩
  exact ⟨CoherentTwoState.pulse_free_pulse_is_unitary _ _ _ _
      (framework.nonzero_coupling_normalizes_mixing_coefficients formula.1),
    CoherentTwoState.lower_state_is_normalized, composed, born⟩

/-- The laboratory Hamiltonian, the frame correction, and the solved
constant rotating-frame generator all belong to the same selected source. -/
theorem established_transition_retains_source_hamiltonian_and_schrodinger_solution
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    (∀ time,
      framework.sourceHamiltonianReadout.laboratoryAngularGeneratorAt time =
        CoherentTwoState.freeMatrix
            (framework.sourceHamiltonianReadout.oscillatorAngularFrequency * time / 2) *
          CoherentTwoState.rotatingGenerator framework.mixingSineValue
            framework.mixingCosineValue framework.generalizedPulseFrequencyValue *
          (CoherentTwoState.freeMatrix
            (framework.sourceHamiltonianReadout.oscillatorAngularFrequency * time / 2)).conjTranspose +
          framework.sourceHamiltonianReadout.rotatingFrameCorrection) ∧
    (∀ initial : CoherentTwoState.StateVector,
      CoherentTwoState.SolvesSchrodingerAt
        framework.sourceHamiltonianReadout.rotatingAngularGenerator
        (fun time =>
          (CoherentTwoState.pulseMatrix framework.mixingSineValue
            framework.mixingCosineValue
            (framework.generalizedPulseFrequencyValue * time / 2)).mulVec initial)) ∧
    framework.SourceLaboratoryPulseSolutionAt := by
  rcases transition.2 with ⟨_schrodinger, _first, _free, _mean, _second,
    amplitude, formula, _probability, _represents⟩
  rcases amplitude with ⟨_, _, _, _, _, _, _, calibration, _composed⟩
  refine ⟨?_, ?_, ?_⟩
  · intro time
    rw [framework.sourceHamiltonianReadout
      |>.laboratory_generator_is_reconstructed_from_rotating_frame time,
      framework.source_hamiltonian_has_the_normalized_rotating_generator
        calibration formula.1]
  · exact framework.selected_pulse_solves_source_rotating_frame_schrodinger_equation
      calibration formula.1
  · exact framework.source_calibration_derives_the_laboratory_initial_value_solution
      calibration formula.1

/-- Equation (12) concerns one selected molecular velocity, not the beam. -/
def selectedSingleVelocityOutcomeReadout
    (framework : SeparatedFieldFramework T) :
    TwoStateTransitionOutcomeReadout :=
  TwoStateTransitionOutcomeReadout.ofTransitionProbability
    (framework.probabilityValue framework.singleVelocityProbability)

theorem established_transition_realizes_normalized_single_velocity_outcomes
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    framework.selectedSingleVelocityOutcomeReadout
      |>.NormalizedOutcomeProbabilitiesAt :=
  (TwoStateTransitionOutcomeReadout.of_transition_probability_is_normalized_iff
    (framework.probabilityValue framework.singleVelocityProbability)).2
      (framework.equation_twelve_transition_probability_is_admissible
        (framework.established_transition_retains_equation_twelve_probability_formula
          transition))

/-! ## Spin-one-half specialization and higher-spin extension -/

def MagneticMomentSpecializationSetup
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.isSpinHalfAt
        framework.spinHalfMoment framework.molecularBeam
          framework.selectedRegime /\
    framework.isHigherThanSpinHalfAt
        framework.higherSpinMoment framework.molecularBeam
          framework.selectedRegime /\
      framework.oscillatingFieldWeakPerpendicularAndRotatingAboutFixedAt
        framework.firstOscillatingField framework.fixedField
          framework.molecularBeam framework.selectedRegime

def MagneticMomentSpecializationOutput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.spinHalfMagneticMomentSpecializationCalculatedAt
        framework.singleVelocityProbability framework.spinHalfMoment
          framework.fixedField framework.firstOscillatingField
            framework.molecularBeam framework.selectedRegime /\
    framework.majoranaFormulaAppliesToHigherSpinAt
        framework.spinHalfMoment framework.higherSpinMoment
          framework.molecularBeam framework.selectedRegime /\
      framework.higherSpinTransitionExtensionObtainedAt
        framework.singleVelocityProbability
          framework.higherSpinTransitionProbability framework.higherSpinMoment
            framework.molecularBeam framework.selectedRegime

def MagneticMomentSpecializationCalculation
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedSeparatedFieldTransition ->
    framework.MagneticMomentSpecializationSetup ->
      framework.MagneticMomentSpecializationOutput

def EstablishedMagneticMomentSpecialization
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedSeparatedFieldTransition /\
    framework.MagneticMomentSpecializationSetup /\
      framework.MagneticMomentSpecializationOutput

theorem spin_half_case_and_majorana_formula_establish_magnetic_specialization
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition)
    (setup : framework.MagneticMomentSpecializationSetup)
    (calculation : framework.MagneticMomentSpecializationCalculation) :
    framework.EstablishedMagneticMomentSpecialization :=
  ⟨transition, setup, calculation transition setup⟩

/-! ## Resonance mechanism and beam averaging -/

section SourceBeamAveraging

open MeasureTheory Set MolecularBeamVelocityAverageReadout

set_option backward.isDefEq.respectTransparency false

noncomputable section

def sourceBeamParametersAt (framework : SeparatedFieldFramework T) (drive : Real) :
    SourceBeamParameters where
  oscillatingCoupling := framework.oscillatingCouplingValue
  interactionDetuning := framework.frequencyValue framework.interactionTransitionFrequency - drive
  freeDetuning := framework.frequencyValue framework.meanTransitionFrequency - drive
  pulseRegionLength := framework.lengthValue framework.interactionRegionLength
  freeRegionLength := framework.lengthValue framework.separationLength
  mostProbableSpeed := framework.velocityValue framework.mostProbableVelocity

def selectedSourceBeamParameters (framework : SeparatedFieldFramework T) : SourceBeamParameters :=
  framework.sourceBeamParametersAt (framework.frequencyValue framework.oscillatorFrequency)

def SourceBeamPhysicalCalibrationAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.SourceHamiltonianCalibrationAt ∧ framework.SourceFreeRegionCalibrationAt ∧
    framework.oscillatingCouplingValue ≠ 0 ∧
    0 < framework.lengthValue framework.interactionRegionLength ∧
    0 < framework.velocityValue framework.mostProbableVelocity ∧
    framework.durationValue framework.pulseDuration =
      framework.lengthValue framework.interactionRegionLength /
        framework.velocityValue framework.selectedVelocity

def MolecularBeamReadoutValuesAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.beamVelocityAverageReadoutRepresentsAt framework.beamVelocityAverageReadout
      framework.beamVelocityDistribution framework.singleVelocityProbability
      framework.averagedTransitionProbability framework.separatedFieldApparatus
      framework.molecularBeam framework.selectedRegime ∧
    framework.beamVelocityAverageReadout.mostProbableSpeedValue =
      framework.velocityValue framework.mostProbableVelocity ∧
    framework.beamVelocityAverageReadout.selectedVelocityValue =
      framework.velocityValue framework.selectedVelocity ∧
    framework.beamVelocityAverageReadout.pulseRegionLengthValue =
      framework.lengthValue framework.interactionRegionLength ∧
    framework.beamVelocityAverageReadout.freeRegionLengthValue =
      framework.lengthValue framework.separationLength ∧
    framework.beamVelocityAverageReadout.selectedPulseDurationValue =
      framework.durationValue framework.pulseDuration ∧
    framework.beamVelocityAverageReadout.selectedFreeDurationValue =
      framework.durationValue framework.freeEvolutionDuration ∧
    framework.beamVelocityAverageReadout.selectedTransitionProbabilityValue =
      framework.probabilityValue framework.singleVelocityProbability ∧
    framework.beamVelocityAverageReadout.averagedTransitionProbabilityValue =
      framework.probabilityValue framework.averagedTransitionProbability

def MolecularBeamAverageCalibrationAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.MolecularBeamReadoutValuesAt ∧
    framework.beamVelocityAverageReadout.PhysicalVelocityDomainAt ∧
    framework.beamVelocityAverageReadout.NormalizedMolecularBeamWeightAt

def SourceCoherentBeamFunctionAt (framework : SeparatedFieldFramework T) : Prop :=
  ∀ y : Real, 0 < y ->
    framework.beamVelocityAverageReadout.velocityResolvedTransitionProbabilityAt y =
      framework.selectedSourceBeamParameters.exactProbabilityAt y

def SourceBeamIntegralInputAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.MolecularBeamAverageCalibrationAt ∧ framework.SourceCoherentBeamFunctionAt ∧
    framework.beamVelocityAverageReadout.averagedTransitionProbabilityValue =
      framework.beamVelocityAverageReadout.weightedIntegralValueAt (fun y =>
        molecularBeamWeightAt y *
          framework.beamVelocityAverageReadout.velocityResolvedTransitionProbabilityAt y)

def ExactSourceBeamAverageAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.SourceBeamPhysicalCalibrationAt ∧ framework.MolecularBeamAverageCalibrationAt ∧
    framework.SourceCoherentBeamFunctionAt ∧
    framework.beamVelocityAverageReadout.SourceVelocityAverageFormulaAt ∧
    framework.probabilityValue framework.averagedTransitionProbability =
      framework.selectedSourceBeamParameters.exactAverage

theorem established_transition_retains_pulse_hamiltonian_calibration
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition) :
    framework.SourceHamiltonianCalibrationAt := by
  rcases transition.2 with ⟨_schrodinger, _first, _free, _mean, _second,
    amplitude, _rest⟩
  rcases amplitude with ⟨_, _, _, _, _, _, _, calibration, _⟩
  exact calibration

theorem transition_and_beam_readout_derive_physical_calibration
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition)
    (calibration : framework.MolecularBeamAverageCalibrationAt) :
    framework.SourceBeamPhysicalCalibrationAt := by
  rcases calibration.1 with ⟨_represents, mostProbable, selected, length,
    _freeLength, duration, _freeDuration, _selectedProbability, _averagedProbability⟩
  rcases calibration.2.1 with ⟨positiveScale, _positiveSelected, positiveLength,
    _positiveFree, pulseTime, _freeTime⟩
  rw [mostProbable] at positiveScale
  rw [length] at positiveLength
  rw [duration, length, selected] at pulseTime
  exact ⟨framework.established_transition_retains_pulse_hamiltonian_calibration transition,
    framework.established_transition_retains_calibrated_free_region_profile transition,
    (framework.established_transition_retains_equation_twelve_probability_formula transition).1,
    positiveLength, positiveScale, pulseTime⟩

theorem source_beam_parameters_are_physical_at_every_drive
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceBeamPhysicalCalibrationAt) (drive : Real) :
    (framework.sourceBeamParametersAt drive).PhysicalParametersAt := by
  have positiveLength := framework.sourceFreeRegionProfile
    |>.common_basis_has_positive_total_length calibration.2.1.1
  rw [calibration.2.1.2.2.1] at positiveLength
  exact ⟨calibration.2.2.1, calibration.2.2.2.1, positiveLength, calibration.2.2.2.2.1⟩

theorem source_beam_parameters_retain_actual_pulse_generator
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceBeamPhysicalCalibrationAt) (drive : Real) :
    ({ framework.sourceHamiltonianReadout with oscillatorAngularFrequency := drive }
      : SourceHamiltonianReadout).rotatingAngularGenerator =
      CoherentTwoState.rotatingGenerator
        (framework.sourceBeamParametersAt drive).mixingSine
        (framework.sourceBeamParametersAt drive).mixingCosine
        (framework.sourceBeamParametersAt drive).generalizedFrequency := by
  let parameters := framework.sourceBeamParametersAt drive
  let readout : SourceHamiltonianReadout :=
    { framework.sourceHamiltonianReadout with oscillatorAngularFrequency := drive }
  have nonzero := ne_of_gt (parameters.generalized_frequency_positive calibration.2.2.1)
  have sineProduct : parameters.generalizedFrequency * parameters.mixingSine =
      2 * parameters.oscillatingCoupling := by unfold SourceBeamParameters.mixingSine; field_simp
  have cosineProduct : parameters.generalizedFrequency * parameters.mixingCosine =
      parameters.interactionDetuning := by unfold SourceBeamParameters.mixingCosine; field_simp
  have detuning : readout.transitionAngularFrequency - readout.oscillatorAngularFrequency =
      parameters.interactionDetuning := by
    change framework.sourceHamiltonianReadout.transitionAngularFrequency - drive = _
    rw [calibration.1.2.2.2]
    rfl
  have coupling : readout.oscillatingCoupling = parameters.oscillatingCoupling :=
    calibration.1.2.2.1
  change readout.rotatingAngularGenerator = CoherentTwoState.rotatingGenerator parameters.mixingSine
    parameters.mixingCosine parameters.generalizedFrequency
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SourceHamiltonianReadout.rotatingAngularGenerator,
      CoherentTwoState.rotatingGenerator, neg_mul, sineProduct, cosineProduct,
      detuning, coupling]

theorem source_beam_pulse_solves_actual_schrodinger_equation
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceBeamPhysicalCalibrationAt) (drive : Real)
    (initial : CoherentTwoState.StateVector) :
    CoherentTwoState.SolvesSchrodingerAt
      ({ framework.sourceHamiltonianReadout with oscillatorAngularFrequency := drive }
        : SourceHamiltonianReadout).rotatingAngularGenerator
      (fun time => (CoherentTwoState.pulseMatrix
        (framework.sourceBeamParametersAt drive).mixingSine
        (framework.sourceBeamParametersAt drive).mixingCosine
        ((framework.sourceBeamParametersAt drive).generalizedFrequency * time / 2)).mulVec initial) := by
  rw [framework.source_beam_parameters_retain_actual_pulse_generator calibration drive]
  exact CoherentTwoState.pulse_solves_schrodinger _ _ _
    ((framework.sourceBeamParametersAt drive).mixing_is_normalized calibration.2.2.1) initial

theorem source_beam_free_phase_is_actual_profile_phase
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceBeamPhysicalCalibrationAt) (drive y : Real)
    (positiveSpeed : 0 < y) :
    framework.sourceFreeRegionProfile.reducedDetuningPhase drive
        ((framework.sourceBeamParametersAt drive).mostProbableSpeed * y) =
      (framework.sourceBeamParametersAt drive).freePhaseAt y := by
  change framework.sourceFreeRegionProfile.reducedDetuningPhase drive
    (framework.velocityValue framework.mostProbableVelocity * y) = _
  have positive := mul_pos calibration.2.2.2.2.1 positiveSpeed
  rw [SourceFreeRegionProfile.reduced_phase_is_mean_detuning_times_half_transit
    _ _ _ calibration.2.1.1 positive,
    SourceFreeRegionProfile.transit_time_is_length_over_constant_speed,
    calibration.2.1.2.2.1, ← calibration.2.1.2.2.2.2.2]
  simp only [SourceBeamParameters.freePhaseAt, sourceBeamParametersAt]
  ring

theorem source_beam_response_is_actual_profile_coherent_transition
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceBeamPhysicalCalibrationAt) (drive y : Real)
    (positiveSpeed : 0 < y) :
    (framework.sourceBeamParametersAt drive).exactProbabilityAt y =
      framework.sourceFreeRegionProfile.coherentTransitionProbability drive
        ((framework.sourceBeamParametersAt drive).mostProbableSpeed * y)
        (framework.sourceBeamParametersAt drive).mixingSine
        (framework.sourceBeamParametersAt drive).mixingCosine
        ((framework.sourceBeamParametersAt drive).pulsePhaseAt y) := by
  unfold SourceFreeRegionProfile.coherentTransitionProbability
  rw [SourceFreeRegionProfile.reduced_propagator_is_source_free_matrix,
    framework.source_beam_free_phase_is_actual_profile_phase calibration drive y positiveSpeed]
  rfl

theorem selected_source_beam_matches_the_selected_transition
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition)
    (calibration : framework.SourceBeamPhysicalCalibrationAt) :
    framework.selectedSourceBeamParameters.exactProbabilityAt
        (framework.velocityValue framework.selectedVelocity /
          framework.velocityValue framework.mostProbableVelocity) =
      framework.probabilityValue framework.singleVelocityProbability := by
  have scaleNonzero := ne_of_gt calibration.2.2.2.2.1
  have selectedNonzero := ne_of_gt calibration.2.1.2.2.2.1
  have freeTime : framework.durationValue framework.freeEvolutionDuration =
      framework.lengthValue framework.separationLength /
        framework.velocityValue framework.selectedVelocity := by
    rw [calibration.2.1.2.2.2.2.1,
      SourceFreeRegionProfile.transit_time_is_length_over_constant_speed,
      calibration.2.1.2.2.1]
  have pulsePhase : framework.selectedSourceBeamParameters.pulsePhaseAt
      (framework.velocityValue framework.selectedVelocity /
        framework.velocityValue framework.mostProbableVelocity) = framework.pulsePhaseValue := by
    unfold selectedSourceBeamParameters SourceBeamParameters.pulsePhaseAt sourceBeamParametersAt
      pulsePhaseValue
    rw [calibration.2.2.2.2.2]
    change framework.generalizedPulseFrequencyValue * _ / _ = _
    field_simp
  have freePhase : framework.selectedSourceBeamParameters.freePhaseAt
      (framework.velocityValue framework.selectedVelocity /
        framework.velocityValue framework.mostProbableVelocity) = framework.freeDetuningPhaseValue := by
    unfold selectedSourceBeamParameters SourceBeamParameters.freePhaseAt sourceBeamParametersAt
      freeDetuningPhaseValue intermediateDetuningValue
    rw [freeTime]
    field_simp
  rw [SourceBeamParameters.exact_probability_is_equation_twelve, pulsePhase, freePhase]
  exact (framework.established_transition_retains_equation_twelve_probability_formula transition).2.symm

theorem source_beam_integral_input_derives_exact_average
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition)
    (input : framework.SourceBeamIntegralInputAt) :
    framework.ExactSourceBeamAverageAt := by
  have physical := framework.transition_and_beam_readout_derive_physical_calibration transition input.1
  have parametersPhysical := framework.source_beam_parameters_are_physical_at_every_drive physical
    (framework.frequencyValue framework.oscillatorFrequency)
  have onSupport := input.2.1
  have integrable : Integrable (fun y => molecularBeamWeightAt y *
      framework.beamVelocityAverageReadout.velocityResolvedTransitionProbabilityAt y) speedMeasure := by
    apply (framework.selectedSourceBeamParameters.exact_weighted_probability_integrable
      parametersPhysical.1).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y positive
    rw [onSupport y positive]
  have probabilities : framework.beamVelocityAverageReadout.VelocityResolvedProbabilitiesAt := by
    constructor
    · intro y positive
      rw [onSupport y positive]
      exact framework.selectedSourceBeamParameters.exact_probability_is_admissible parametersPhysical.1 y
    · rcases input.1.1 with ⟨_represents, scale, selected, _length, _freeLength,
        _duration, _freeDuration, probability, _average⟩
      rw [scale, selected, probability, onSupport _ (div_pos physical.2.1.2.2.2.1 physical.2.2.2.2.1)]
      exact framework.selected_source_beam_matches_the_selected_transition transition physical
  refine ⟨physical, input.1, onSupport,
    ⟨input.1.2.1, input.1.2.2, integrable, probabilities, input.2.2⟩, ?_⟩
  rcases input.1.1 with ⟨_represents, _scale, _selected, _length, _freeLength,
    _duration, _freeDuration, _probability, average⟩
  rw [← average, input.2.2, input.1.2.2.2.2]
  exact source_average_congr_on_positive_support _ _ onSupport

/-- A declared accuracy target, not a numerical error estimate attributed to Ramsey. -/
def SourceApproximationControlSetupAt (framework : SeparatedFieldFramework T) : Prop :=
  0 < framework.sourceBeamApproximationControls.absoluteErrorTarget ∧
    framework.sourceBeamApproximationControls.absoluteErrorTarget < 1 ∧
    0 ≤ framework.sourceBeamApproximationControls.nearRelativeTolerance ∧
    framework.sourceBeamApproximationControls.nearRelativeTolerance < 1 ∧
    0 < framework.sourceBeamApproximationControls.farPhaseThreshold

def SourceNearFrequencyDomainAt (framework : SeparatedFieldFramework T) (drive : Real) : Prop :=
  (framework.sourceBeamParametersAt drive).NearPulseRegimeAt
    framework.sourceBeamApproximationControls.nearRelativeTolerance

def SourceFarFrequencyDomainAt (framework : SeparatedFieldFramework T) (drive : Real) : Prop :=
  framework.sourceBeamApproximationControls.farPhaseThreshold ≤
    |(framework.sourceBeamParametersAt drive).freePhaseScale|

/-- The original near/far reasoning is certified only after these actual
pointwise and envelope-weighted moment estimates have been supplied. -/
def SourceBeamApproximationInputsAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.SourceApproximationControlSetupAt ∧
    (∀ drive : Real, framework.SourceNearFrequencyDomainAt drive ->
      (framework.sourceBeamParametersAt drive).NearReductionInputAt
        framework.sourceBeamApproximationControls.nearRelativeTolerance
        framework.sourceBeamApproximationControls.absoluteErrorTarget
        (framework.sourceBeamApproximationControls.nearErrorEnvelopeAt drive)) ∧
    (∀ drive : Real, framework.SourceFarFrequencyDomainAt drive ->
      (framework.sourceBeamParametersAt drive).FarPhaseMixingInputAt
          framework.sourceBeamApproximationControls.farPhaseThreshold
          (framework.sourceBeamApproximationControls.farCosineErrorAt drive)
          (framework.sourceBeamApproximationControls.farSineErrorAt drive) ∧
        framework.sourceBeamApproximationControls.farCosineErrorAt drive +
            framework.sourceBeamApproximationControls.farSineErrorAt drive ≤
          framework.sourceBeamApproximationControls.absoluteErrorTarget)

def SourceNearFrequencySweepAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.SourceBeamPhysicalCalibrationAt ∧ framework.SourceApproximationControlSetupAt ∧
    (∃ drive : Real, framework.SourceNearFrequencyDomainAt drive) ∧
    ∀ drive : Real, framework.SourceNearFrequencyDomainAt drive ->
      (framework.sourceBeamParametersAt drive).ControlledNearAverageAt
        framework.sourceBeamApproximationControls.nearRelativeTolerance
        framework.sourceBeamApproximationControls.absoluteErrorTarget

def SourceFarFrequencySweepAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.SourceBeamPhysicalCalibrationAt ∧ framework.SourceApproximationControlSetupAt ∧
    (∃ drive : Real, framework.SourceFarFrequencyDomainAt drive) ∧
    ∀ drive : Real, framework.SourceFarFrequencyDomainAt drive ->
      (framework.sourceBeamParametersAt drive).ControlledFarAverageAt
          framework.sourceBeamApproximationControls.farPhaseThreshold
          (framework.sourceBeamApproximationControls.farCosineErrorAt drive)
          (framework.sourceBeamApproximationControls.farSineErrorAt drive) ∧
        |(framework.sourceBeamParametersAt drive).exactAverage -
            (framework.sourceBeamParametersAt drive).derivedFarHarmonicValue| ≤
          framework.sourceBeamApproximationControls.absoluteErrorTarget

/-- Both integral reductions are checked. Agreement with the literal final
harmonic in printed equation (18) is a separate, generally false condition. -/
def SourceBeamHarmonicReductionAt (framework : SeparatedFieldFramework T) : Prop :=
  ∀ drive : Real,
    (framework.sourceBeamParametersAt drive).nearAverage =
        (framework.sourceBeamParametersAt drive).equationSeventeenValue ∧
      (framework.sourceBeamParametersAt drive).farAverage =
        (framework.sourceBeamParametersAt drive).derivedFarHarmonicValue ∧
      ((framework.sourceBeamParametersAt drive).printedEquationEighteenValue =
          (framework.sourceBeamParametersAt drive).derivedFarHarmonicValue ↔
        cosineIntegral (2 * (framework.sourceBeamParametersAt drive).generalizedFrequency *
            (framework.sourceBeamParametersAt drive).pulseRegionLength /
            (framework.sourceBeamParametersAt drive).mostProbableSpeed) =
          cosineIntegral ((framework.sourceBeamParametersAt drive).generalizedFrequency *
            (framework.sourceBeamParametersAt drive).pulseRegionLength /
            (2 * (framework.sourceBeamParametersAt drive).mostProbableSpeed)))

theorem source_near_frequency_domain_contains_pulse_resonance
    (framework : SeparatedFieldFramework T)
    (controls : framework.SourceApproximationControlSetupAt) :
    framework.SourceNearFrequencyDomainAt
      (framework.frequencyValue framework.interactionTransitionFrequency) := by
  refine ⟨controls.2.2.1, controls.2.2.2.1, ?_⟩
  change |framework.frequencyValue framework.interactionTransitionFrequency -
      framework.frequencyValue framework.interactionTransitionFrequency| ≤ _
  simpa using mul_nonneg controls.2.2.1
    (abs_nonneg (2 * framework.oscillatingCouplingValue))

theorem source_far_frequency_domain_is_inhabited
    (framework : SeparatedFieldFramework T)
    (physical : framework.SourceBeamPhysicalCalibrationAt) :
    ∃ drive : Real, framework.SourceFarFrequencyDomainAt drive := by
  have parameters := framework.source_beam_parameters_are_physical_at_every_drive physical 0
  have lengthNonzero : framework.lengthValue framework.separationLength ≠ 0 :=
    ne_of_gt parameters.2.2.1
  have speedNonzero : framework.velocityValue framework.mostProbableVelocity ≠ 0 :=
    ne_of_gt parameters.2.2.2
  let drive := framework.frequencyValue framework.meanTransitionFrequency -
    framework.sourceBeamApproximationControls.farPhaseThreshold *
      framework.velocityValue framework.mostProbableVelocity /
        framework.lengthValue framework.separationLength
  refine ⟨drive, ?_⟩
  have phase : (framework.sourceBeamParametersAt drive).freePhaseScale =
      framework.sourceBeamApproximationControls.farPhaseThreshold := by
    unfold SourceBeamParameters.freePhaseScale sourceBeamParametersAt drive
    field_simp
    ring
  change _ ≤ |(framework.sourceBeamParametersAt drive).freePhaseScale|
  rw [phase]
  exact le_abs_self _

theorem source_physical_calibration_derives_both_harmonic_reductions
    (framework : SeparatedFieldFramework T)
    (physical : framework.SourceBeamPhysicalCalibrationAt) :
    framework.SourceBeamHarmonicReductionAt := by
  intro drive
  have parameters := framework.source_beam_parameters_are_physical_at_every_drive physical drive
  exact ⟨(framework.sourceBeamParametersAt drive)
      |>.near_average_is_printed_equation_seventeen parameters.2.2.2,
    (framework.sourceBeamParametersAt drive).far_average_has_the_derived_double_harmonic parameters,
    (framework.sourceBeamParametersAt drive)
      |>.printed_equation_eighteen_agrees_iff_final_harmonics_agree parameters.1⟩

theorem source_approximation_inputs_derive_frequency_sweeps
    (framework : SeparatedFieldFramework T)
    (physical : framework.SourceBeamPhysicalCalibrationAt)
    (input : framework.SourceBeamApproximationInputsAt) :
    framework.SourceNearFrequencySweepAt ∧ framework.SourceFarFrequencySweepAt ∧
      framework.SourceBeamHarmonicReductionAt := by
  refine ⟨⟨physical, input.1,
    ⟨framework.frequencyValue framework.interactionTransitionFrequency,
      framework.source_near_frequency_domain_contains_pulse_resonance input.1⟩, ?_⟩,
    ⟨physical, input.1, framework.source_far_frequency_domain_is_inhabited physical, ?_⟩,
    framework.source_physical_calibration_derives_both_harmonic_reductions physical⟩
  · intro drive domain
    exact (framework.sourceBeamParametersAt drive)
      |>.pointwise_near_reduction_derives_controlled_source_average _ _ _ (input.2.1 drive domain)
  · intro drive domain
    have estimates := input.2.2 drive domain
    have controlled := (framework.sourceBeamParametersAt drive)
      |>.weighted_phase_mixing_estimates_derive_controlled_far_average _ _ _ estimates.1
    exact ⟨controlled, controlled.2.2.2.2.2.trans estimates.2⟩


end
end SourceBeamAveraging


/-- The frequency argument identifies the selected spectrum. The near
approximation ranges over its own actual drive-frequency domain. -/
def nearResonanceApproximationCalculatedAt
    (framework : SeparatedFieldFramework T) (probability : T.Probability)
    (frequency : T.Frequency) (system : T.System) (regime : T.Regime) : Prop :=
  probability = framework.averagedTransitionProbability ∧
    frequency = framework.oscillatorFrequency ∧ system = framework.molecularBeam ∧
    regime = framework.selectedRegime ∧ framework.SourceNearFrequencySweepAt

/-- Far-detuned dephasing is a distinct frequency sweep, not a second
approximation asserted at the selected resonant frequency. -/
def farFromResonanceApproximationCalculatedAt
    (framework : SeparatedFieldFramework T) (probability : T.Probability)
    (frequency : T.Frequency) (system : T.System) (regime : T.Regime) : Prop :=
  probability = framework.averagedTransitionProbability ∧
    frequency = framework.oscillatorFrequency ∧ system = framework.molecularBeam ∧
    regime = framework.selectedRegime ∧ framework.SourceFarFrequencySweepAt ∧
    framework.SourceBeamHarmonicReductionAt

def velocityAverageCalculatedAt
    (framework : SeparatedFieldFramework T) (single : T.Probability)
    (distribution : T.Distribution) (average : T.Probability)
    (system : T.System) (regime : T.Regime) : Prop :=
  single = framework.singleVelocityProbability ∧
    distribution = framework.beamVelocityDistribution ∧
    average = framework.averagedTransitionProbability ∧
    system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    framework.ExactSourceBeamAverageAt

/-- Bind the selected apparatus and both probabilities to the actual
coherent response at every positive speed and its continuous beam integral. -/
def SelectedMolecularBeamAverageFormulaAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.ExactSourceBeamAverageAt

def VelocityAveragingSetup
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.beamHasVelocityDistributionAt
    framework.molecularBeam framework.beamVelocityDistribution
      framework.selectedRegime /\
    framework.beamVelocityDistributionChangesTransitTimesAt
      framework.beamVelocityDistribution framework.separatedFieldApparatus
        framework.molecularBeam framework.selectedRegime

def VelocityDependentTransitTimeReason
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.SelectedVelocityTransitTimeSetup /\
    framework.beamVelocityDistributionChangesTransitTimesAt
      framework.beamVelocityDistribution framework.separatedFieldApparatus
        framework.molecularBeam framework.selectedRegime

def ResonanceMechanismOutput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.exactResonanceAt
          framework.oscillatorFrequency framework.meanTransitionFrequency
            framework.selectedRegime /\
      framework.exactResonancePhaseAlignedForEveryVelocityAt
          framework.firstOscillatingField framework.secondOscillatingField
            framework.beamVelocityDistribution framework.molecularBeam
              framework.selectedRegime /\
          framework.exactResonanceFieldsReinforceAt
            framework.firstOscillatingField framework.secondOscillatingField
              framework.molecularBeam framework.selectedRegime /\
          framework.offResonantReinforcementVelocityDependentAt
            framework.firstOscillatingField framework.secondOscillatingField
              framework.beamVelocityDistribution framework.molecularBeam
                framework.selectedRegime

def ResonanceMechanismCalculation
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedSeparatedFieldTransition ->
    framework.VelocityAveragingSetup ->
      framework.ResonanceMechanismOutput

def EstablishedResonanceMechanism
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedSeparatedFieldTransition /\
    framework.VelocityAveragingSetup /\
      framework.ResonanceMechanismOutput

/-- Exact frequency equality aligns every positive-speed molecule, while a
nonzero-cycle off-resonant alias aligns only the selected velocity. -/
def ExactAndOffResonantVelocityPhaseDiscriminationAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.exactResonanceAt
      framework.oscillatorFrequency framework.meanTransitionFrequency
        framework.selectedRegime ∧
    (∀ velocity : ℝ, 0 < velocity ->
      framework.freeEvolutionRelativePhaseAt
        framework.oscillatorFrequency velocity = 0) ∧
      0 < framework.velocityValue framework.selectedVelocity ∧
        0 < framework.velocityValue
          framework.offResonantComparisonVelocity ∧
          ∃ cycleCount : ℤ, cycleCount ≠ 0 ∧
            framework.freeEvolutionRelativePhaseAt
                framework.offResonantComparisonFrequency
                  (framework.velocityValue framework.selectedVelocity) =
              (cycleCount : ℝ) * (2 * Real.pi) ∧
              framework.freeEvolutionRelativePhaseAt
                  framework.offResonantComparisonFrequency
                    (framework.velocityValue
                      framework.offResonantComparisonVelocity) ≠
                (cycleCount : ℝ) * (2 * Real.pi)

theorem exact_and_off_resonant_mechanisms_establish_velocity_sensitive_resonance
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition)
    (setup : framework.VelocityAveragingSetup)
    (calculation : framework.ResonanceMechanismCalculation) :
    framework.EstablishedResonanceMechanism :=
  ⟨transition, setup, calculation transition setup⟩

/-- Recover the actual all-speed exact phase and the distinct-speed
off-resonant full-cycle failure from the established source mechanism. -/
theorem established_resonance_discriminates_exact_and_velocity_alias_phases
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedResonanceMechanism) :
    framework.ExactAndOffResonantVelocityPhaseDiscriminationAt := by
  rcases result with ⟨_transition, _setup, exact, _aligned,
    _reinforced, offResonant⟩
  rcases offResonant with
    ⟨_first, _second, _distribution, _system, _regime, _detuned,
      _positiveLength, positiveSelected, positiveComparison, _distinct,
      cycles, nonzero, selectedCycle, comparisonNotCycle⟩
  exact
    ⟨exact,
      framework.exact_resonance_annuls_relative_phase_for_every_positive_velocity
        exact,
      positiveSelected, positiveComparison,
      cycles, nonzero, selectedCycle, comparisonNotCycle⟩

theorem established_resonance_mechanism_retains_velocity_dependent_transit_time_reason
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedResonanceMechanism) :
    framework.VelocityDependentTransitTimeReason := by
  rcases result with ⟨transition, averagingSetup, _output⟩
  rcases transition with ⟨separatedSetup, _transitionOutput⟩
  rcases separatedSetup with
    ⟨_distinct, _closedSector, _ordered, _firstApplied, _secondApplied,
      _driveAbsent, _fixedField, _fieldsMatched, _prepared,
      transitTimeSetup⟩
  exact ⟨transitTimeSetup, averagingSetup.2⟩

def VelocityDistributionAverageInput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.SourceBeamIntegralInputAt ∧ framework.SourceBeamApproximationInputsAt ∧
    framework.averagedProbabilityRepresentsCurveAt
      framework.averagedTransitionProbability framework.separatedFieldCurve
        framework.molecularBeam framework.selectedRegime

def VelocityDistributionAverageOutput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.nearResonanceApproximationCalculatedAt
        framework.averagedTransitionProbability
          framework.oscillatorFrequency framework.molecularBeam
            framework.selectedRegime /\
    framework.farFromResonanceApproximationCalculatedAt
        framework.averagedTransitionProbability
          framework.oscillatorFrequency framework.molecularBeam
            framework.selectedRegime /\
      framework.velocityAverageCalculatedAt
          framework.singleVelocityProbability
            framework.beamVelocityDistribution
              framework.averagedTransitionProbability
                framework.molecularBeam framework.selectedRegime /\
        framework.averagedProbabilityRepresentsCurveAt
          framework.averagedTransitionProbability
            framework.separatedFieldCurve framework.molecularBeam
              framework.selectedRegime /\
          framework.SelectedMolecularBeamAverageFormulaAt

def VelocityDistributionAverageCalculation
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedResonanceMechanism ->
    framework.VelocityDistributionAverageInput

theorem source_beam_calculation_derives_average_output
    (framework : SeparatedFieldFramework T)
    (mechanism : framework.EstablishedResonanceMechanism)
    (input : framework.VelocityDistributionAverageInput) :
    framework.VelocityDistributionAverageOutput := by
  have sourceAverage := framework.source_beam_integral_input_derives_exact_average
    mechanism.1 input.1
  have sweeps := framework.source_approximation_inputs_derive_frequency_sweeps
    sourceAverage.1 input.2.1
  exact ⟨⟨rfl, rfl, rfl, rfl, sweeps.1⟩,
    ⟨rfl, rfl, rfl, rfl, sweeps.2.1, sweeps.2.2⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, sourceAverage⟩, input.2.2, sourceAverage⟩

def EstablishedVelocityAveragedResonance
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedResonanceMechanism /\
    framework.VelocityDistributionAverageOutput

theorem velocity_distribution_and_resonance_calculation_establish_beam_curve
    (framework : SeparatedFieldFramework T)
    (mechanism : framework.EstablishedResonanceMechanism)
    (calculation : framework.VelocityDistributionAverageCalculation) :
    framework.EstablishedVelocityAveragedResonance :=
  ⟨mechanism, framework.source_beam_calculation_derives_average_output
    mechanism (calculation mechanism)⟩

theorem established_velocity_average_retains_normalized_molecular_beam_formula
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedVelocityAveragedResonance) :
    framework.SelectedMolecularBeamAverageFormulaAt := by
  rcases result with
    ⟨_mechanism, _near, _far, _calculated, _curve, sourceFormula⟩
  exact sourceFormula

theorem established_velocity_average_is_an_admissible_probability
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedVelocityAveragedResonance) :
    0 ≤ framework.probabilityValue framework.averagedTransitionProbability ∧
      framework.probabilityValue framework.averagedTransitionProbability ≤ 1 := by
  obtain ⟨_physical, calibration, _allSpeeds, sourceFormula, _exactAverage⟩ :=
    framework.established_velocity_average_retains_normalized_molecular_beam_formula result
  obtain ⟨_represents, _mostProbable, _selectedVelocity, _pulseLength,
    _freeLength, _pulseDuration, _freeDuration, _selectedProbability,
    averagedProbability⟩ := calibration.1
  rw [← averagedProbability]
  exact
    framework.beamVelocityAverageReadout
      |>.source_velocity_average_is_an_admissible_probability sourceFormula

theorem established_velocity_average_retains_all_speed_coherent_response
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedVelocityAveragedResonance) :
    framework.SourceCoherentBeamFunctionAt :=
  (framework.established_velocity_average_retains_normalized_molecular_beam_formula result).2.2.1

theorem established_velocity_average_is_the_actual_source_integral
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedVelocityAveragedResonance) :
    framework.probabilityValue framework.averagedTransitionProbability =
      framework.selectedSourceBeamParameters.exactAverage :=
  (framework.established_velocity_average_retains_normalized_molecular_beam_formula result).2.2.2.2

theorem established_velocity_average_retains_source_frequency_sweeps
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedVelocityAveragedResonance) :
    framework.SourceNearFrequencySweepAt ∧ framework.SourceFarFrequencySweepAt ∧
      framework.SourceBeamHarmonicReductionAt := by
  rcases result.2 with ⟨near, far, _average, _curve, _source⟩
  exact ⟨near.2.2.2.2, far.2.2.2.2.1, far.2.2.2.2.2⟩

theorem established_near_sweep_retains_peak_referenced_interference_error
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedVelocityAveragedResonance)
    (drive : Real) (near : framework.SourceNearFrequencyDomainAt drive)
    (admissible : WeakPerturbationSelection.ConditioningAdmissibleAt
      (framework.sourceBeamParametersAt drive).pulseArea) :
    let beam := framework.sourceBeamParametersAt drive
    |beam.exactAverage / SourceBeamParameters.equationNineteenAverage beam.pulseArea -
      MolecularBeamVelocityAverageReadout.sourceIntegral (fun speed =>
        WeakPerturbationSelection.selectedSpeedDensity beam.pulseArea speed *
          ResonanceLineShape.fringeKernel (beam.freePhaseScale / (2 * Real.pi)) speed)| ≤
      framework.sourceBeamApproximationControls.absoluteErrorTarget /
        SourceBeamParameters.equationNineteenAverage beam.pulseArea := by
  have controlled := (framework.established_velocity_average_retains_source_frequency_sweeps result).1.2.2.2 drive near
  exact ResonanceLineShape.controlled_near_model_retains_peak_referenced_interference_error
    (framework.sourceBeamParametersAt drive) _ _ controlled admissible

theorem established_beam_at_double_resonance_has_normalized_selected_speed_law
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedVelocityAveragedResonance)
    (pulseResonance : framework.selectedSourceBeamParameters.interactionDetuning = 0)
    (freeResonance : framework.selectedSourceBeamParameters.freeDetuning = 0)
    (admissible : WeakPerturbationSelection.ConditioningAdmissibleAt
      framework.selectedSourceBeamParameters.pulseArea) :
    MolecularBeamVelocityAverageReadout.sourceIntegral (fun speed =>
      MolecularBeamVelocityAverageReadout.molecularBeamWeightAt speed *
      framework.beamVelocityAverageReadout.velocityResolvedTransitionProbabilityAt speed /
        framework.probabilityValue framework.averagedTransitionProbability) = 1 := by
  have source := framework.established_velocity_average_retains_normalized_molecular_beam_formula result
  have physical := framework.source_beam_parameters_are_physical_at_every_drive source.1
    (framework.frequencyValue framework.oscillatorFrequency)
  calc
    _ = MolecularBeamVelocityAverageReadout.sourceIntegral (WeakPerturbationSelection.selectedSpeedDensity
        framework.selectedSourceBeamParameters.pulseArea) := by
      apply MolecularBeamVelocityAverageReadout.integral_eq_on_positive_support
      intro speed positive
      rw [source.2.2.1 speed positive, source.2.2.2.2]
      exact WeakPerturbationSelection.physical_double_resonance_realizes_selected_speed_density
        framework.selectedSourceBeamParameters physical pulseResonance freeResonance speed positive
    _ = 1 := WeakPerturbationSelection.admissible_selected_density_is_normalized _ admissible

/-- The shared spectroscopy response is Ramsey's velocity-averaged
probability, not the equation-(12) probability for one chosen molecule. -/
def selectedBeamAveragedOutcomeReadout
    (framework : SeparatedFieldFramework T) :
    TwoStateTransitionOutcomeReadout :=
  TwoStateTransitionOutcomeReadout.ofTransitionProbability
    (framework.probabilityValue framework.averagedTransitionProbability)

theorem established_velocity_average_realizes_normalized_beam_outcomes
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedVelocityAveragedResonance) :
    framework.selectedBeamAveragedOutcomeReadout
      |>.NormalizedOutcomeProbabilitiesAt :=
  (TwoStateTransitionOutcomeReadout.of_transition_probability_is_normalized_iff
    (framework.probabilityValue framework.averagedTransitionProbability)).2
      (framework.established_velocity_average_is_an_admissible_probability
        result)

/-! ## Approximation and interpolation scope -/

def IntermediateIntervalAssessment
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedVelocityAveragedResonance ->
    framework.intermediateFrequencyIntervalInterpolatedAt
        framework.separatedFieldCurve framework.molecularBeam
          framework.selectedRegime /\
      ¬framework.intermediateFrequencyIntervalCalculatedAt
        framework.separatedFieldCurve framework.molecularBeam
          framework.selectedRegime

def ApproximationAndInterpolationScope
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.nearResonanceApproximationCalculatedAt
      framework.averagedTransitionProbability framework.oscillatorFrequency
        framework.molecularBeam framework.selectedRegime /\
    framework.farFromResonanceApproximationCalculatedAt
        framework.averagedTransitionProbability framework.oscillatorFrequency
          framework.molecularBeam framework.selectedRegime /\
      framework.intermediateFrequencyIntervalInterpolatedAt
          framework.separatedFieldCurve framework.molecularBeam
            framework.selectedRegime /\
        ¬framework.intermediateFrequencyIntervalCalculatedAt
          framework.separatedFieldCurve framework.molecularBeam
            framework.selectedRegime

def EstablishedApproximationAndInterpolationScope
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedVelocityAveragedResonance /\
    framework.ApproximationAndInterpolationScope

theorem near_far_calculations_and_interpolation_assessment_establish_scope
    (framework : SeparatedFieldFramework T)
    (resonance : framework.EstablishedVelocityAveragedResonance)
    (assessment : framework.IntermediateIntervalAssessment) :
    framework.EstablishedApproximationAndInterpolationScope := by
  have interval := assessment resonance
  exact
    ⟨resonance, resonance.2.1, resonance.2.2.1,
      interval.1, interval.2⟩

/-! ## Pulse-strength choice and line widths -/

/-! ### Equations (20)-(22) value data -/

/-- Ramsey's printed equation (20): the pulse area 2bl/alpha selected to
maximize the exact-resonance transition is 0.600 pi. -/
def EquationTwentySelectedPulseAreaFormulaAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.pulseAreaValue framework.selectedPulseStrength =
    (3 : ℝ) / 5 * Real.pi ∧
  framework.pulseAreaValue framework.selectedPulseStrength =
    framework.selectedSourceBeamParameters.pulseArea

/-- Ramsey's printed equation (21): a sharper but weaker comparison curve
uses pulse area 2bl/alpha = 0.200. -/
def EquationTwentyOneWeakerPulseAreaFormulaAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.pulseAreaValue framework.weakerPulseStrength =
    (1 : ℝ) / 5

/-- Same beam, regions and detunings, with the source's weaker coupling
chosen through its physical pulse area rather than an unrelated label. -/
noncomputable def weakerSourceBeamParametersAt
    (framework : SeparatedFieldFramework T) (drive : Real) : SourceBeamParameters :=
  (framework.sourceBeamParametersAt drive).withPulseArea
    (framework.pulseAreaValue framework.weakerPulseStrength)

/-- Literal Figure 1 caption, distinct from equation (21): the same beam
with one-third of the oscillating field and hence one-third coupling. -/
noncomputable def figureOneCaptionBeamAt (framework : SeparatedFieldFramework T) (drive : Real) :
    SourceBeamParameters :=
  { framework.sourceBeamParametersAt drive with
    oscillatingCoupling := framework.oscillatingCouplingValue / 3 }

theorem the_figure_one_caption_uses_one_third_of_the_physical_area
    (framework : SeparatedFieldFramework T) (drive : Real) :
    (framework.figureOneCaptionBeamAt drive).pulseArea =
      (framework.sourceBeamParametersAt drive).pulseArea / 3 := by
  dsimp [figureOneCaptionBeamAt, SourceBeamParameters.pulseArea, sourceBeamParametersAt]
  ring

theorem the_caption_and_equation_twenty_one_are_distinct_prescriptions
    (framework : SeparatedFieldFramework T)
    (selected : framework.EquationTwentySelectedPulseAreaFormulaAt)
    (weaker : framework.EquationTwentyOneWeakerPulseAreaFormulaAt) :
    (framework.figureOneCaptionBeamAt (framework.frequencyValue framework.oscillatorFrequency)).pulseArea =
      Real.pi / 5 ∧
    ¬(framework.figureOneCaptionBeamAt (framework.frequencyValue framework.oscillatorFrequency)).pulseArea =
      framework.pulseAreaValue framework.weakerPulseStrength := by
  have area : (framework.figureOneCaptionBeamAt
      (framework.frequencyValue framework.oscillatorFrequency)).pulseArea = Real.pi / 5 := by
    rw [framework.the_figure_one_caption_uses_one_third_of_the_physical_area]
    change framework.selectedSourceBeamParameters.pulseArea / 3 = Real.pi / 5
    rw [← selected.2, selected.1]
    ring
  refine ⟨area, ?_⟩
  rw [area, weaker]
  have piLarge := Real.pi_gt_three
  linarith

theorem the_selected_prescription_uses_the_actual_source_coupling
    (framework : SeparatedFieldFramework T)
    (formula : framework.EquationTwentySelectedPulseAreaFormulaAt) :
    2 * framework.oscillatingCouplingValue *
      framework.lengthValue framework.interactionRegionLength /
        framework.velocityValue framework.mostProbableVelocity = (3 : Real) / 5 * Real.pi :=
  formula.2.symm.trans formula.1

theorem the_weaker_prescription_has_its_actual_pulse_area
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceBeamPhysicalCalibrationAt)
    (formula : framework.EquationTwentyOneWeakerPulseAreaFormulaAt) (drive : Real) :
    (framework.weakerSourceBeamParametersAt drive).PhysicalParametersAt ∧
      (framework.weakerSourceBeamParametersAt drive).pulseArea = 1 / 5 := by
  have physical := framework.source_beam_parameters_are_physical_at_every_drive calibration drive
  have positive : 0 < framework.pulseAreaValue framework.weakerPulseStrength := by
    rw [formula]
    norm_num
  exact ⟨(framework.sourceBeamParametersAt drive)
      |>.a_positive_area_replacement_has_physical_parameters physical _ positive,
    ((framework.sourceBeamParametersAt drive)
      |>.replacing_the_pulse_area_retains_its_physical_definition physical _).trans formula⟩

theorem the_selected_physical_beam_realizes_the_quoted_on_resonance_response
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceBeamPhysicalCalibrationAt)
    (formula : framework.EquationTwentySelectedPulseAreaFormulaAt)
    (pulseResonance : framework.selectedSourceBeamParameters.interactionDetuning = 0)
    (freeResonance : framework.selectedSourceBeamParameters.freeDetuning = 0) :
    framework.selectedSourceBeamParameters.exactAverage =
      SourceBeamParameters.equationNineteenAverage ((3 : Real) / 5 * Real.pi) := by
  have physical := framework.source_beam_parameters_are_physical_at_every_drive calibration
    (framework.frequencyValue framework.oscillatorFrequency)
  rw [framework.selectedSourceBeamParameters.double_resonance_derives_equation_nineteen
    physical pulseResonance freeResonance, ← formula.2, formula.1]

/-- The central half-width value 0.64 alpha/L from equation (22), isolated
for finite countermodels of a merely named line-width calculation. -/
noncomputable def equationTwentyTwoCentralHalfWidthValue
    (mostProbableSpeed separationLength : ℝ) : ℝ :=
  (16 : ℝ) / 25 * mostProbableSpeed / separationLength

/-- Ramsey's printed equation (22). Here L is the separation of the two
oscillating regions, l is the length of either oscillating region, and
alpha is the most probable molecular speed. The three selected widths are
the central half-width, nearest-subsidiary spacing, and broad-background
width, respectively. -/
def EquationTwentyTwoWidthFormulaAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.widthValue framework.centralHalfWidth =
      equationTwentyTwoCentralHalfWidthValue
        (framework.velocityValue framework.mostProbableVelocity)
        (framework.lengthValue framework.separationLength) /\
    framework.widthValue framework.subsidiarySpacing =
        (123 : ℝ) / 100 *
          framework.velocityValue framework.mostProbableVelocity /
            framework.lengthValue framework.separationLength /\
      framework.widthValue framework.broadBackgroundWidth =
        (7 : ℝ) / 5 *
          framework.velocityValue framework.mostProbableVelocity /
            framework.lengthValue framework.interactionRegionLength

theorem equation_twenty_two_selects_its_own_dimensionful_display
    (framework : SeparatedFieldFramework T) (formula : framework.EquationTwentyTwoWidthFormulaAt) :
    framework.widthValue framework.centralHalfWidth =
      SourceWidthCoefficients.equationTwentyTwo.centralWidth framework.selectedSourceBeamParameters ∧
    framework.widthValue framework.subsidiarySpacing =
      SourceWidthCoefficients.equationTwentyTwo.subsidiarySpacing framework.selectedSourceBeamParameters ∧
    framework.widthValue framework.broadBackgroundWidth =
      SourceWidthCoefficients.equationTwentyTwo.broadWidth framework.selectedSourceBeamParameters := by
  exact formula

/-- The value-level line-shape bundle printed as equations (20)-(22). It
keeps the strength optimization, weaker comparison, and three width scales
together without pretending to prove Ramsey's imported velocity integrals. -/
def EquationsTwentyThroughTwentyTwoLineShapeFormulaAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EquationTwentySelectedPulseAreaFormulaAt /\
    framework.EquationTwentyOneWeakerPulseAreaFormulaAt /\
      framework.EquationTwentyTwoWidthFormulaAt

def TorreyPeakOptimizationInputAt (framework : SeparatedFieldFramework T) : Prop :=
  0 < framework.sourceLineShapeControls.unroundedTorreyOptimum ∧
    ResonanceLineShape.MaximizesNonnegativeAt ResonanceLineShape.torreyPeak
      framework.sourceLineShapeControls.unroundedTorreyOptimum

def SourcePulseOptimizationInputAt (framework : SeparatedFieldFramework T) : Prop :=
  0 ≤ framework.sourceLineShapeControls.optimizationErrorTarget ∧
    framework.sourceLineShapeControls.optimizationErrorTarget < 1 ∧
    |SourceBeamParameters.equationNineteenAverage
        (framework.sourceLineShapeControls.unroundedTorreyOptimum / 2) -
      SourceBeamParameters.equationNineteenAverage framework.selectedSourceBeamParameters.pulseArea| ≤
        framework.sourceLineShapeControls.optimizationErrorTarget

def SourceNearLineShapeInputAt (framework : SeparatedFieldFramework T) : Prop :=
  ResonanceLineShape.SharperButWeakerAt
      (ResonanceLineShape.nearResponse framework.selectedSourceBeamParameters.pulseArea)
      (ResonanceLineShape.nearResponse (framework.pulseAreaValue framework.weakerPulseStrength))
      framework.sourceLineShapeControls.selectedDimensionlessFWHM
      framework.sourceLineShapeControls.weakerDimensionlessFWHM ∧
    0 ≤ framework.sourceLineShapeControls.widthErrorTarget ∧
    |framework.widthValue framework.centralHalfWidth -
      framework.sourceLineShapeControls.selectedDimensionlessFWHM *
        framework.velocityValue framework.mostProbableVelocity /
          framework.lengthValue framework.separationLength| ≤
      framework.sourceLineShapeControls.widthErrorTarget

def ConventionalLineShapeInputAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.conventionalBeamParameters.PhysicalAt ∧
    framework.conventionalBeamParameters.beta = (6 : Real) / 5 * Real.pi ∧
    framework.conventionalBeamParameters.mostProbableSpeed =
      framework.velocityValue framework.mostProbableVelocity ∧
    ResonanceLineShape.CentralFWHMAt
      (ResonanceLineShape.conventionalResponse framework.conventionalBeamParameters.beta)
      framework.sourceLineShapeControls.conventionalDimensionlessFWHM ∧
    0 ≤ framework.sourceLineShapeControls.conventionalWidthErrorTarget ∧
    framework.widthValue framework.conventionalWidth = framework.conventionalBeamParameters.nominalWidth ∧
    |framework.widthValue framework.conventionalWidth -
      framework.sourceLineShapeControls.conventionalDimensionlessFWHM *
        framework.conventionalBeamParameters.cyclicCoupling| ≤
      framework.sourceLineShapeControls.conventionalWidthErrorTarget

def SourceSubsidiaryPeakInputAt (framework : SeparatedFieldFramework T) : Prop :=
  ResonanceLineShape.FirstPositiveSidePeakAt
      (ResonanceLineShape.nearResponse framework.selectedSourceBeamParameters.pulseArea)
      framework.sourceLineShapeControls.subsidiaryPeakLocation ∧
    0 ≤ framework.sourceLineShapeControls.subsidiarySpacingErrorTarget ∧
    |framework.widthValue framework.subsidiarySpacing -
      framework.sourceLineShapeControls.subsidiaryPeakLocation *
        framework.velocityValue framework.mostProbableVelocity /
          framework.lengthValue framework.separationLength| ≤
      framework.sourceLineShapeControls.subsidiarySpacingErrorTarget

/-- Completion of the derived equation-(15) background. Matching the
literal equation (18) is a separate harmonic condition, not an identity. -/
def SourceBroadBackgroundInputAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.broadBackgroundReadout.AdmissibleCompletionAt ∧
    0 ≤ framework.broadBackgroundReadout.widthErrorTarget ∧
    |framework.widthValue framework.broadBackgroundWidth - framework.broadBackgroundReadout.fullWidthCycles| ≤
      framework.broadBackgroundReadout.widthErrorTarget ∧
    0 ≤ framework.broadBackgroundReadout.peakFrequencyErrorTarget ∧
    |framework.broadBackgroundReadout.peakAngularFrequency -
      framework.frequencyValue framework.interactionTransitionFrequency| ≤
        framework.broadBackgroundReadout.peakFrequencyErrorTarget ∧
    ∀ drive : Real, framework.SourceFarFrequencyDomainAt drive ->
      framework.broadBackgroundReadout.probabilityAtAngularFrequency drive =
        (framework.sourceBeamParametersAt drive).farAverage

def SourceResolvedFringeStructureInputAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.SourceSubsidiaryPeakInputAt ∧ framework.SourceBroadBackgroundInputAt ∧
    framework.sourceLineShapeControls.selectedDimensionlessFWHM *
      (framework.velocityValue framework.mostProbableVelocity /
        framework.lengthValue framework.separationLength) < framework.broadBackgroundReadout.fullWidthCycles

def resonanceWidthsCalculatedAt (framework : SeparatedFieldFramework T)
    (curve : T.Curve) (central subsidiary broad : T.Width) (system : T.System) (regime : T.Regime) : Prop :=
  curve = framework.separatedFieldCurve ∧ central = framework.centralHalfWidth ∧
    subsidiary = framework.subsidiarySpacing ∧ broad = framework.broadBackgroundWidth ∧
    system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    framework.SourceNearLineShapeInputAt ∧ framework.SourceResolvedFringeStructureInputAt

def centralPeakHasSubsidiaryAndBroadStructureAt (framework : SeparatedFieldFramework T)
    (curve : T.Curve) (system : T.System) (regime : T.Regime) : Prop :=
  curve = framework.separatedFieldCurve ∧ system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    framework.SourceNearLineShapeInputAt ∧ framework.SourceResolvedFringeStructureInputAt

def conventionalWidthCalculatedAt (framework : SeparatedFieldFramework T)
    (curve : T.Curve) (width : T.Width) (system : T.System) (regime : T.Regime) : Prop :=
  curve = framework.conventionalCurve ∧ width = framework.conventionalWidth ∧
    system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    framework.ConventionalLineShapeInputAt

def selectedStrengthIsPointSixPiAt (framework : SeparatedFieldFramework T)
    (strength : T.Strength) (regime : T.Regime) : Prop :=
  strength = framework.selectedPulseStrength ∧ regime = framework.selectedRegime ∧
    framework.pulseAreaValue strength = 3 / 5 * Real.pi

def weakerStrengthIsPointTwoAt (framework : SeparatedFieldFramework T)
    (strength : T.Strength) (regime : T.Regime) : Prop :=
  strength = framework.weakerPulseStrength ∧ regime = framework.selectedRegime ∧
    framework.pulseAreaValue strength = 1 / 5

def selectedStrengthHasNumericallyOptimizedResponseAt (framework : SeparatedFieldFramework T)
    (strength : T.Strength) (curve : T.Curve) (system : T.System) (regime : T.Regime) : Prop :=
  strength = framework.selectedPulseStrength ∧ curve = framework.separatedFieldCurve ∧
    system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    0 < framework.sourceLineShapeControls.unroundedTorreyOptimum ∧
    framework.sourceLineShapeControls.optimizationErrorTarget < 1 ∧
    ResonanceLineShape.MaximizesNonnegativeAt SourceBeamParameters.equationNineteenAverage
      (framework.sourceLineShapeControls.unroundedTorreyOptimum / 2) ∧
    ResonanceLineShape.NumericallyOptimalAt SourceBeamParameters.equationNineteenAverage
      (framework.pulseAreaValue strength) framework.sourceLineShapeControls.optimizationErrorTarget

def weakerStrengthHasSharperButWeakerNearResponseAt (framework : SeparatedFieldFramework T)
    (strength : T.Strength) (weakCurve strongCurve : T.Curve)
    (system : T.System) (regime : T.Regime) : Prop :=
  strength = framework.weakerPulseStrength ∧ weakCurve = framework.weakerFieldCurve ∧
    strongCurve = framework.separatedFieldCurve ∧ system = framework.molecularBeam ∧
    regime = framework.selectedRegime ∧ framework.SourceNearLineShapeInputAt

def PulseStrengthAndWidthOutput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.selectedStrengthIsPointSixPiAt
        framework.selectedPulseStrength framework.selectedRegime /\
    framework.selectedStrengthHasNumericallyOptimizedResponseAt
        framework.selectedPulseStrength framework.separatedFieldCurve
          framework.molecularBeam framework.selectedRegime /\
      framework.weakerStrengthIsPointTwoAt
          framework.weakerPulseStrength framework.selectedRegime /\
        framework.weakerStrengthHasSharperButWeakerNearResponseAt
            framework.weakerPulseStrength framework.weakerFieldCurve
              framework.separatedFieldCurve framework.molecularBeam
                framework.selectedRegime /\
          framework.resonanceWidthsCalculatedAt
              framework.separatedFieldCurve framework.centralHalfWidth
                framework.subsidiarySpacing framework.broadBackgroundWidth
                  framework.molecularBeam framework.selectedRegime /\
            framework.EquationsTwentyThroughTwentyTwoLineShapeFormulaAt /\
              framework.conventionalWidthCalculatedAt
                  framework.conventionalCurve framework.conventionalWidth
                    framework.molecularBeam framework.selectedRegime /\
                framework.centralPeakHasSubsidiaryAndBroadStructureAt
                  framework.separatedFieldCurve framework.molecularBeam
                    framework.selectedRegime

def PulseStrengthAndWidthInput (framework : SeparatedFieldFramework T) : Prop :=
  framework.SourcePulseOptimizationInputAt ∧ framework.SourceNearLineShapeInputAt ∧
    framework.SourceResolvedFringeStructureInputAt ∧
    framework.EquationsTwentyThroughTwentyTwoLineShapeFormulaAt ∧
    framework.conventionalWidthCalculatedAt framework.conventionalCurve framework.conventionalWidth
      framework.molecularBeam framework.selectedRegime

theorem the_source_calculation_derives_numerically_optimized_line_shape
    (framework : SeparatedFieldFramework T)
    (torrey : framework.TorreyPeakOptimizationInputAt)
    (input : framework.PulseStrengthAndWidthInput) :
    framework.PulseStrengthAndWidthOutput := by
  obtain ⟨optimization, weak, resolved, formula, conventional⟩ := input
  have maximum := ResonanceLineShape.the_torrey_maximum_transfers_by_halving_its_parameter
    _ torrey.2
  have selectedNonnegative : 0 ≤ framework.pulseAreaValue framework.selectedPulseStrength := by
    rw [formula.1.1]
    positivity
  have calculation := optimization.2.2
  rw [← formula.1.2] at calculation
  have numerical := ResonanceLineShape.a_controlled_numerical_value_retains_near_optimality
    _ _ _ _ maximum selectedNonnegative optimization.1 calculation
  exact ⟨⟨rfl, rfl, formula.1.1⟩,
    ⟨rfl, rfl, rfl, rfl, torrey.1, optimization.2.1, maximum, numerical⟩,
    ⟨rfl, rfl, formula.2.1⟩, ⟨rfl, rfl, rfl, rfl, rfl, weak⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, weak, resolved⟩,
    formula, conventional, ⟨rfl, rfl, rfl, weak, resolved⟩⟩

def LineShapeNumericalCalculation
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedApproximationAndInterpolationScope ->
    framework.PulseStrengthAndWidthInput

def PulseStrengthAndWidthCalculation
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.TorreyPeakOptimizationInputAt ∧ framework.LineShapeNumericalCalculation

def EstablishedPulseStrengthAndWidths
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedApproximationAndInterpolationScope /\
    framework.PulseStrengthAndWidthOutput

theorem selected_strengths_and_width_calculation_establish_line_shape
    (framework : SeparatedFieldFramework T)
    (scope : framework.EstablishedApproximationAndInterpolationScope)
    (calculation : framework.PulseStrengthAndWidthCalculation)
    (formula : framework.EquationsTwentyThroughTwentyTwoLineShapeFormulaAt) :
    framework.EstablishedPulseStrengthAndWidths := by
  rcases calculation.2 scope with
    ⟨optimization, weak, resolved, _calculatedFormula, conventionalWidth⟩
  exact ⟨scope, framework.the_source_calculation_derives_numerically_optimized_line_shape
    calculation.1 ⟨optimization, weak, resolved, formula, conventionalWidth⟩⟩

/-- The imported line-shape calculation retains Ramsey's displayed
equations (20)-(22), rather than only its named optimization and width
predicates. -/
theorem line_shape_calculation_retains_equations_twenty_through_twenty_two
    (framework : SeparatedFieldFramework T)
    (scope : framework.EstablishedApproximationAndInterpolationScope)
    (calculation : framework.LineShapeNumericalCalculation) :
    framework.EquationsTwentyThroughTwentyTwoLineShapeFormulaAt := by
  rcases calculation scope with
    ⟨_optimization, _weak, _resolved, formula, _conventionalWidth⟩
  exact formula

/-- Peak normalization preserves the computed first half-height crossing;
its selected-speed representation does not supply that root calculation. -/
theorem established_line_shape_retains_peak_normalized_selected_interference
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths) :
    WeakPerturbationSelection.ConditioningAdmissibleAt framework.selectedSourceBeamParameters.pulseArea ∧
      (∀ coordinate : Real,
        ResonanceLineShape.normalizedNearResponse framework.selectedSourceBeamParameters.pulseArea coordinate =
          MolecularBeamVelocityAverageReadout.sourceIntegral (fun speed =>
            WeakPerturbationSelection.selectedSpeedDensity framework.selectedSourceBeamParameters.pulseArea speed *
              ResonanceLineShape.fringeKernel coordinate speed)) ∧
      ResonanceLineShape.CentralFWHMAt
        (ResonanceLineShape.normalizedNearResponse framework.selectedSourceBeamParameters.pulseArea)
        framework.sourceLineShapeControls.selectedDimensionlessFWHM := by
  obtain ⟨_selected, _optimized, _weakValue, weak, _remaining⟩ := lineShape.2
  have width := weak.2.2.2.2.2.1.1
  have peak := width.2.1
  refine ⟨?_, ResonanceLineShape.normalized_fringe_is_the_transition_selected_interference_average _, ?_⟩
  · rw [ResonanceLineShape.the_center_is_the_equation_nineteen_response] at peak
    exact peak
  · exact (ResonanceLineShape.a_positive_peak_normalization_preserves_and_reflects_the_full_width
      _ _ peak).2 width

/-- The established line shape retains the literal pulse-area and width
formulas after the calculation contract has been discharged. -/
theorem established_line_shape_retains_equations_twenty_through_twenty_two
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths) :
    framework.EquationsTwentyThroughTwentyTwoLineShapeFormulaAt := by
  rcases lineShape with
    ⟨_scope, _selectedStrength, _maximizes, _weakerStrength, _weakerCurve,
      _widths, formula, _conventionalWidth, _curveStructure⟩
  exact formula

theorem the_established_line_shape_retains_the_on_resonance_error_budget
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (near : framework.SourceNearFrequencyDomainAt
      (framework.frequencyValue framework.oscillatorFrequency))
    (freeResonance : framework.selectedSourceBeamParameters.freeDetuning = 0) :
    |framework.selectedSourceBeamParameters.exactAverage -
      SourceBeamParameters.equationNineteenAverage ((3 : Real) / 5 * Real.pi)| ≤
        framework.sourceBeamApproximationControls.absoluteErrorTarget := by
  have formula := (framework.established_line_shape_retains_equations_twenty_through_twenty_two lineShape).1
  have sweep := (framework.established_velocity_average_retains_source_frequency_sweeps lineShape.1.1).1
  have controlled := sweep.2.2.2 (framework.frequencyValue framework.oscillatorFrequency) near
  have bound := framework.selectedSourceBeamParameters
    |>.controlled_near_response_retains_the_equation_nineteen_error _ _ controlled freeResonance
  rw [← formula.2, formula.1] at bound
  exact bound

set_option backward.isDefEq.respectTransparency false in
theorem the_established_line_shape_has_physical_near_response_widths
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths) :
    let scale := framework.velocityValue framework.mostProbableVelocity /
      framework.lengthValue framework.separationLength
    ResonanceLineShape.SharperButWeakerAt
      (fun frequency => ResonanceLineShape.nearResponse
        framework.selectedSourceBeamParameters.pulseArea (frequency / scale))
      (fun frequency => ResonanceLineShape.nearResponse
        (framework.pulseAreaValue framework.weakerPulseStrength) (frequency / scale))
      (framework.sourceLineShapeControls.selectedDimensionlessFWHM * scale)
      (framework.sourceLineShapeControls.weakerDimensionlessFWHM * scale) := by
  have calibration := (framework.established_velocity_average_retains_source_frequency_sweeps
    lineShape.1.1).1.1
  have physical := framework.source_beam_parameters_are_physical_at_every_drive calibration
    (framework.frequencyValue framework.oscillatorFrequency)
  have positive : 0 < framework.velocityValue framework.mostProbableVelocity /
      framework.lengthValue framework.separationLength := div_pos physical.2.2.2 physical.2.2.1
  obtain ⟨_selected, _optimized, _weakValue, weak, _remaining⟩ := lineShape.2
  have shape := weak.2.2.2.2.2.1
  exact ⟨ResonanceLineShape.a_positive_frequency_rescaling_transports_the_full_width _ _ _ shape.1 positive,
    ResonanceLineShape.a_positive_frequency_rescaling_transports_the_full_width _ _ _ shape.2.1 positive,
    mul_lt_mul_of_pos_right shape.2.2.1 positive, by simpa only [zero_div] using shape.2.2.2⟩

/-! ## Reported potassium comparison -/

theorem established_line_shape_retains_the_resolved_fringe_structure
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths) :
    framework.SourceResolvedFringeStructureInputAt := by
  obtain ⟨_selected, _optimized, _weaker, _weakShape, _widths, _formula, _conventional, resolved⟩ := lineShape.2
  exact resolved.2.2.2.2

theorem established_line_shape_retains_the_first_side_peak_in_physical_frequency
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths) :
    let scale := framework.velocityValue framework.mostProbableVelocity /
      framework.lengthValue framework.separationLength
    ResonanceLineShape.FirstPositiveSidePeakAt
      (fun frequency => ResonanceLineShape.nearResponse framework.selectedSourceBeamParameters.pulseArea
        (frequency / scale)) (framework.sourceLineShapeControls.subsidiaryPeakLocation * scale) := by
  have calibration := (framework.established_velocity_average_retains_source_frequency_sweeps lineShape.1.1).1.1
  have physical := framework.source_beam_parameters_are_physical_at_every_drive calibration
    (framework.frequencyValue framework.oscillatorFrequency)
  have resolved := framework.established_line_shape_retains_the_resolved_fringe_structure lineShape
  exact ResonanceLineShape.a_positive_rescaling_transports_the_first_side_peak _ _ _ resolved.1.1
    (div_pos physical.2.2.2 physical.2.2.1)

theorem completed_background_inherits_error_control_only_in_the_far_domain
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (drive : Real) (far : framework.SourceFarFrequencyDomainAt drive) :
    |framework.broadBackgroundReadout.probabilityAtAngularFrequency drive -
      (framework.sourceBeamParametersAt drive).exactAverage| ≤
      framework.sourceBeamApproximationControls.absoluteErrorTarget := by
  have background := (framework.established_line_shape_retains_the_resolved_fringe_structure lineShape).2.1
  have sweep := (framework.established_velocity_average_retains_source_frequency_sweeps lineShape.1.1).2.1
  have physical := framework.source_beam_parameters_are_physical_at_every_drive sweep.1 drive
  rw [background.2.2.2.2.2 drive far,
    (framework.sourceBeamParametersAt drive).far_average_has_the_derived_double_harmonic physical,
    abs_sub_comm]
  exact (sweep.2.2.2 drive far).2

theorem completed_background_matches_literal_equation_eighteen_only_with_its_harmonic_condition
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (drive : Real) (far : framework.SourceFarFrequencyDomainAt drive) :
    framework.broadBackgroundReadout.probabilityAtAngularFrequency drive =
        (framework.sourceBeamParametersAt drive).printedEquationEighteenValue ↔
      MolecularBeamVelocityAverageReadout.cosineIntegral
        (2 * (framework.sourceBeamParametersAt drive).generalizedFrequency *
          (framework.sourceBeamParametersAt drive).pulseRegionLength /
            (framework.sourceBeamParametersAt drive).mostProbableSpeed) =
      MolecularBeamVelocityAverageReadout.cosineIntegral
        ((framework.sourceBeamParametersAt drive).generalizedFrequency *
          (framework.sourceBeamParametersAt drive).pulseRegionLength /
            (2 * (framework.sourceBeamParametersAt drive).mostProbableSpeed)) := by
  have background := (framework.established_line_shape_retains_the_resolved_fringe_structure lineShape).2.1
  have harmonic := (framework.established_velocity_average_retains_source_frequency_sweeps lineShape.1.1).2.2 drive
  rw [background.2.2.2.2.2 drive far, harmonic.2.1]
  constructor
  · intro same
    exact harmonic.2.2.mp same.symm
  · intro agreement
    exact (harmonic.2.2.mpr agreement).symm

theorem established_line_shape_retains_the_conventional_response_calculation
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths) :
    framework.ConventionalLineShapeInputAt := by
  obtain ⟨_selected, _optimized, _weaker, _weakShape, _widths, _formula, conventional, _structure⟩ :=
    lineShape.2
  exact conventional.2.2.2.2

theorem established_line_shape_retains_distinct_caption_and_equation_prescriptions
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths) :
    (framework.figureOneCaptionBeamAt (framework.frequencyValue framework.oscillatorFrequency)).pulseArea =
      Real.pi / 5 ∧
    ¬(framework.figureOneCaptionBeamAt (framework.frequencyValue framework.oscillatorFrequency)).pulseArea =
      framework.pulseAreaValue framework.weakerPulseStrength := by
  have formula := framework.established_line_shape_retains_equations_twenty_through_twenty_two lineShape
  exact framework.the_caption_and_equation_twenty_one_are_distinct_prescriptions formula.1 formula.2.1

theorem established_line_shape_retains_an_actual_conventional_width_and_its_nominal_error
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths) :
    ResonanceLineShape.CentralFWHMAt framework.conventionalBeamParameters.responseAt
      (framework.sourceLineShapeControls.conventionalDimensionlessFWHM *
        framework.conventionalBeamParameters.cyclicCoupling) ∧
    |framework.widthValue framework.conventionalWidth -
      framework.sourceLineShapeControls.conventionalDimensionlessFWHM *
        framework.conventionalBeamParameters.cyclicCoupling| ≤
      framework.sourceLineShapeControls.conventionalWidthErrorTarget := by
  have input := framework.established_line_shape_retains_the_conventional_response_calculation lineShape
  exact ⟨framework.conventionalBeamParameters.an_actual_conventional_full_width_has_its_cyclic_frequency_scale
    input.1 _ input.2.2.2.1, input.2.2.2.2.2.2⟩

noncomputable def calculatedNearResponseAt (framework : SeparatedFieldFramework T) (cyclicOffset : Real) : Real :=
  ResonanceLineShape.nearResponse framework.selectedSourceBeamParameters.pulseArea
    (cyclicOffset / (framework.velocityValue framework.mostProbableVelocity /
      framework.lengthValue framework.separationLength))

noncomputable def calculatedProfileWidthComparison (framework : SeparatedFieldFramework T) : WidthComparisonReadout where
  nominalNarrow := framework.widthValue framework.centralHalfWidth
  nominalReference := framework.widthValue framework.conventionalWidth
  actualNarrow := framework.sourceLineShapeControls.selectedDimensionlessFWHM *
    (framework.velocityValue framework.mostProbableVelocity / framework.lengthValue framework.separationLength)
  actualReference := framework.sourceLineShapeControls.conventionalDimensionlessFWHM *
    framework.conventionalBeamParameters.cyclicCoupling
  narrowError := framework.sourceLineShapeControls.widthErrorTarget
  referenceError := framework.sourceLineShapeControls.conventionalWidthErrorTarget

def CalculatedProfileWidthsAt (framework : SeparatedFieldFramework T) : Prop :=
  ResonanceLineShape.CentralFWHMAt framework.calculatedNearResponseAt
      framework.calculatedProfileWidthComparison.actualNarrow ∧
    ResonanceLineShape.CentralFWHMAt framework.conventionalBeamParameters.responseAt
      framework.calculatedProfileWidthComparison.actualReference ∧
    framework.calculatedProfileWidthComparison.ErrorsControlledAt

set_option backward.isDefEq.respectTransparency false in
theorem established_line_shape_retains_both_calculated_profile_width_errors
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths) :
    framework.CalculatedProfileWidthsAt := by
  have nearWidths := framework.the_established_line_shape_has_physical_near_response_widths lineShape
  have reference := framework.established_line_shape_retains_an_actual_conventional_width_and_its_nominal_error lineShape
  have referenceInput := framework.established_line_shape_retains_the_conventional_response_calculation lineShape
  obtain ⟨_selected, _optimized, _weaker, weak, _remaining⟩ := lineShape.2
  have nearInput : framework.SourceNearLineShapeInputAt := weak.2.2.2.2.2
  refine ⟨nearWidths.1, reference.1, nearInput.2.1, referenceInput.2.2.2.2.1, ?_, ?_⟩
  · change |framework.sourceLineShapeControls.selectedDimensionlessFWHM *
        (framework.velocityValue framework.mostProbableVelocity / framework.lengthValue framework.separationLength) -
        framework.widthValue framework.centralHalfWidth| ≤ framework.sourceLineShapeControls.widthErrorTarget
    rw [abs_sub_comm, ← mul_div_assoc]
    exact nearInput.2.2
  · change |framework.sourceLineShapeControls.conventionalDimensionlessFWHM *
        framework.conventionalBeamParameters.cyclicCoupling - framework.widthValue framework.conventionalWidth| ≤
      framework.sourceLineShapeControls.conventionalWidthErrorTarget
    rw [abs_sub_comm]
    exact reference.2

theorem a_resolved_nominal_gap_orders_the_calculated_profile_widths
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (margin : framework.calculatedProfileWidthComparison.NominalGapResolvedAt) :
    framework.CalculatedProfileWidthsAt ∧
      framework.calculatedProfileWidthComparison.actualNarrow < framework.calculatedProfileWidthComparison.actualReference := by
  have profiles := framework.established_line_shape_retains_both_calculated_profile_width_errors lineShape
  exact ⟨profiles, framework.calculatedProfileWidthComparison.errors_and_resolved_gap_derive_actual_narrowing
    profiles.2.2 margin⟩

/-- The potassium apparatus quoted immediately after Table I on p. 698. -/
def OriginalPotassiumApparatusValuesAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.lengthValue framework.separationLength = (24 : ℝ) ∧
    framework.lengthValue framework.interactionRegionLength = (5 : ℝ) / 2 ∧
      framework.velocityValue framework.mostProbableVelocity = (43000 : ℝ)

/-- Table I's theoretical column is reported in kilocycles per second. -/
def TableOneTheoreticalWidthValuesAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.reportedWidthKilocyclesPerSecondValueAt
        framework.centralHalfWidth = (116 : ℝ) / 100 ∧
    framework.reportedWidthKilocyclesPerSecondValueAt
        framework.subsidiarySpacing = (22 : ℝ) / 10 ∧
      framework.reportedWidthKilocyclesPerSecondValueAt
        framework.broadBackgroundWidth = (24 : ℝ)

/-- Table I's independent potassium observation is not the theory column. -/
def TableOneObservedWidthValuesAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.reportedWidthKilocyclesPerSecondValueAt
        framework.observedCentralWidth = (12 : ℝ) / 10 ∧
    framework.reportedWidthKilocyclesPerSecondValueAt
        framework.observedSubsidiarySpacing = (23 : ℝ) / 10 ∧
      framework.reportedWidthKilocyclesPerSecondValueAt
        framework.observedBroadWidth = (30 : ℝ)

/-- A coarse 0.1 kc/s consistency envelope, not a decimal-rounding
certificate or a source-reported uncertainty. -/
def TableOneTheoreticalWidthsHaveCoarseConsistencyAt
    (framework : SeparatedFieldFramework T) : Prop :=
  |framework.widthValue framework.centralHalfWidth / 1000 -
      framework.reportedWidthKilocyclesPerSecondValueAt
        framework.centralHalfWidth| ≤ (1 : ℝ) / 10 ∧
    |framework.widthValue framework.subsidiarySpacing / 1000 -
        framework.reportedWidthKilocyclesPerSecondValueAt
          framework.subsidiarySpacing| ≤ (1 : ℝ) / 10 ∧
      |framework.widthValue framework.broadBackgroundWidth / 1000 -
          framework.reportedWidthKilocyclesPerSecondValueAt
          framework.broadBackgroundWidth| ≤ (1 : ℝ) / 10

/-- Compatibility name only: this predicate never certified decimal rounding. -/
abbrev TableOneTheoreticalWidthsRespectDisplayedPrecisionAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.TableOneTheoreticalWidthsHaveCoarseConsistencyAt

def TableOneTheoreticalWidthResidualsAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.widthValue framework.centralHalfWidth / 1000 -
    framework.reportedWidthKilocyclesPerSecondValueAt framework.centralHalfWidth = -(1 : Real) / 75 ∧
  framework.widthValue framework.subsidiarySpacing / 1000 -
    framework.reportedWidthKilocyclesPerSecondValueAt framework.subsidiarySpacing = (3 : Real) / 800 ∧
  framework.widthValue framework.broadBackgroundWidth / 1000 -
    framework.reportedWidthKilocyclesPerSecondValueAt framework.broadBackgroundWidth = (2 : Real) / 25

/-- Necessary error bound for rounding a frequency to a hundredth of a kc/s.
The printed 1.16 lies on that grid; no rounding algorithm is assumed. -/
def TableOneCentralEntryHasHundredthRoundingBoundAt (framework : SeparatedFieldFramework T) : Prop :=
  |framework.widthValue framework.centralHalfWidth / 1000 -
    framework.reportedWidthKilocyclesPerSecondValueAt framework.centralHalfWidth| ≤ (1 : Real) / 200

/-- The three selected observed widths carry the table's kilocycle units. -/
def TableOneObservedWidthsHaveReportedUnitsAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.widthValue framework.observedCentralWidth =
        1000 * framework.reportedWidthKilocyclesPerSecondValueAt
          framework.observedCentralWidth ∧
    framework.widthValue framework.observedSubsidiarySpacing =
          1000 * framework.reportedWidthKilocyclesPerSecondValueAt
            framework.observedSubsidiarySpacing ∧
      framework.widthValue framework.observedBroadWidth =
        1000 * framework.reportedWidthKilocyclesPerSecondValueAt
          framework.observedBroadWidth

def TableOnePotassiumWidthEvidenceAt
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.OriginalPotassiumApparatusValuesAt ∧
    framework.TableOneTheoreticalWidthValuesAt ∧
      framework.TableOneObservedWidthValuesAt ∧
        framework.TableOneTheoreticalWidthsHaveCoarseConsistencyAt ∧
          framework.TableOneObservedWidthsHaveReportedUnitsAt

/-- Actual reported widths identify the selected experiment and its Table I. -/
def observedWidthsReportedAt
    (framework : SeparatedFieldFramework T)
    (observation : T.Observation)
    (central subsidiary broad : T.Width) (regime : T.Regime) : Prop :=
  observation = framework.potassiumObservation ∧
    central = framework.observedCentralWidth ∧
      subsidiary = framework.observedSubsidiarySpacing ∧
        broad = framework.observedBroadWidth ∧
          regime = framework.selectedRegime ∧
            framework.TableOnePotassiumWidthEvidenceAt

/-- The two narrow comparisons agree within five percent, but not exactly. -/
def centralAndSubsidiaryWidthsAgreeAt
    (framework : SeparatedFieldFramework T)
    (central observedCentral subsidiary observedSubsidiary : T.Width)
    (regime : T.Regime) : Prop :=
  regime = framework.selectedRegime ∧
    0 < framework.reportedWidthKilocyclesPerSecondValueAt observedCentral ∧
      0 < framework.reportedWidthKilocyclesPerSecondValueAt
        observedSubsidiary ∧
        0 < |framework.reportedWidthKilocyclesPerSecondValueAt observedCentral -
              framework.reportedWidthKilocyclesPerSecondValueAt central| ∧
          |framework.reportedWidthKilocyclesPerSecondValueAt observedCentral -
              framework.reportedWidthKilocyclesPerSecondValueAt central| /
                framework.reportedWidthKilocyclesPerSecondValueAt
                  observedCentral < (1 : ℝ) / 20 ∧
            0 < |framework.reportedWidthKilocyclesPerSecondValueAt
                    observedSubsidiary -
                  framework.reportedWidthKilocyclesPerSecondValueAt subsidiary| ∧
              |framework.reportedWidthKilocyclesPerSecondValueAt
                  observedSubsidiary -
                framework.reportedWidthKilocyclesPerSecondValueAt subsidiary| /
                  framework.reportedWidthKilocyclesPerSecondValueAt
                    observedSubsidiary < (1 : ℝ) / 20

/-- Ramsey's quoted 20 percent normalizes the six-kilocycle gap by 30. -/
def broadWidthHasReportedDiscrepancyAt
    (framework : SeparatedFieldFramework T)
    (theoretical observed : T.Width) (regime : T.Regime) : Prop :=
  regime = framework.selectedRegime ∧
    0 < framework.reportedWidthKilocyclesPerSecondValueAt observed ∧
      framework.reportedWidthKilocyclesPerSecondValueAt theoretical <
          framework.reportedWidthKilocyclesPerSecondValueAt observed ∧
        (framework.reportedWidthKilocyclesPerSecondValueAt observed -
            framework.reportedWidthKilocyclesPerSecondValueAt theoretical) /
          framework.reportedWidthKilocyclesPerSecondValueAt observed =
            (1 : ℝ) / 5

/-- The selected observation gives a roughly, not exactly, twentyfold gain. -/
def experimentSpecificTwentyfoldNarrowingAt
    (framework : SeparatedFieldFramework T)
    (sharp reference : T.Curve)
    (observation : T.Observation) (regime : T.Regime) : Prop :=
  sharp = framework.separatedFieldCurve ∧
    reference = framework.conventionalCurve ∧
      observation = framework.potassiumObservation ∧
        regime = framework.selectedRegime ∧
          0 < framework.reportedWidthKilocyclesPerSecondValueAt
              framework.observedCentralWidth ∧
            20 ≤
                framework.reportedWidthKilocyclesPerSecondValueAt
                    framework.observedBroadWidth /
                  framework.reportedWidthKilocyclesPerSecondValueAt
                    framework.observedCentralWidth ∧
              framework.reportedWidthKilocyclesPerSecondValueAt
                    framework.observedBroadWidth /
                  framework.reportedWidthKilocyclesPerSecondValueAt
                    framework.observedCentralWidth < 30

theorem equation_twenty_two_and_apparatus_derive_exact_table_residuals
    (framework : SeparatedFieldFramework T)
    (formula : framework.EquationTwentyTwoWidthFormulaAt)
    (apparatus : framework.OriginalPotassiumApparatusValuesAt)
    (reported : framework.TableOneTheoreticalWidthValuesAt) :
    framework.TableOneTheoreticalWidthResidualsAt := by
  obtain ⟨central, subsidiary, broad⟩ := formula
  obtain ⟨separation, interaction, speed⟩ := apparatus
  obtain ⟨centralReported, subsidiaryReported, broadReported⟩ := reported
  dsimp [TableOneTheoreticalWidthResidualsAt]
  rw [central, subsidiary, broad, centralReported, subsidiaryReported, broadReported, separation, interaction, speed]
  norm_num [equationTwentyTwoCentralHalfWidthValue]

theorem equation_twenty_two_residual_excludes_hundredth_rounding
    (framework : SeparatedFieldFramework T) (residuals : framework.TableOneTheoreticalWidthResidualsAt) :
    ¬framework.TableOneCentralEntryHasHundredthRoundingBoundAt := by
  unfold TableOneCentralEntryHasHundredthRoundingBoundAt
  rw [residuals.1]
  norm_num

theorem figure_two_and_apparatus_have_distinct_table_residuals
    (framework : SeparatedFieldFramework T)
    (apparatus : framework.OriginalPotassiumApparatusValuesAt)
    (reported : framework.TableOneTheoreticalWidthValuesAt) :
    SourceWidthCoefficients.figureTwo.centralWidth framework.selectedSourceBeamParameters / 1000 -
      framework.reportedWidthKilocyclesPerSecondValueAt framework.centralHalfWidth = (11 : Real) / 2400 ∧
    SourceWidthCoefficients.figureTwo.subsidiarySpacing framework.selectedSourceBeamParameters / 1000 -
      framework.reportedWidthKilocyclesPerSecondValueAt framework.subsidiarySpacing = -(17 : Real) / 1200 ∧
    SourceWidthCoefficients.figureTwo.broadWidth framework.selectedSourceBeamParameters / 1000 -
      framework.reportedWidthKilocyclesPerSecondValueAt framework.broadBackgroundWidth = (2 : Real) / 25 := by
  obtain ⟨separation, interaction, speed⟩ := apparatus
  obtain ⟨centralReported, subsidiaryReported, broadReported⟩ := reported
  change ((13 : Real) / 20 * framework.velocityValue framework.mostProbableVelocity /
      framework.lengthValue framework.separationLength) / 1000 - _ = _ ∧
    ((61 : Real) / 50 * framework.velocityValue framework.mostProbableVelocity /
      framework.lengthValue framework.separationLength) / 1000 - _ = _ ∧
    ((7 : Real) / 5 * framework.velocityValue framework.mostProbableVelocity /
      framework.lengthValue framework.interactionRegionLength) / 1000 - _ = _
  rw [separation, interaction, speed, centralReported, subsidiaryReported, broadReported]
  norm_num

/-- Legacy theorem name: the conclusion is only the coarse consistency envelope. -/
theorem equation_twenty_two_and_apparatus_imply_table_one_display_precision
    (framework : SeparatedFieldFramework T)
    (formula : framework.EquationTwentyTwoWidthFormulaAt)
    (apparatus : framework.OriginalPotassiumApparatusValuesAt)
    (reported : framework.TableOneTheoreticalWidthValuesAt) :
    framework.TableOneTheoreticalWidthsHaveCoarseConsistencyAt := by
  obtain ⟨central, subsidiary, broad⟩ := formula
  obtain ⟨separation, interaction, speed⟩ := apparatus
  obtain ⟨centralReported, subsidiaryReported, broadReported⟩ := reported
  dsimp [TableOneTheoreticalWidthsHaveCoarseConsistencyAt]
  rw [central, subsidiary, broad, centralReported, subsidiaryReported,
    broadReported, separation, interaction, speed]
  norm_num [equationTwentyTwoCentralHalfWidthValue, abs_of_nonneg]

theorem table_one_widths_establish_close_but_inexact_narrow_agreement
    (framework : SeparatedFieldFramework T)
    (theoretical : framework.TableOneTheoreticalWidthValuesAt)
    (observed : framework.TableOneObservedWidthValuesAt) :
    framework.centralAndSubsidiaryWidthsAgreeAt
      framework.centralHalfWidth framework.observedCentralWidth
        framework.subsidiarySpacing framework.observedSubsidiarySpacing
          framework.selectedRegime := by
  obtain ⟨centralTheoretical, subsidiaryTheoretical, _⟩ := theoretical
  obtain ⟨centralObserved, subsidiaryObserved, _⟩ := observed
  simp [centralAndSubsidiaryWidthsAgreeAt, centralTheoretical,
    subsidiaryTheoretical, centralObserved, subsidiaryObserved]
  norm_num

theorem table_one_widths_establish_observed_normalized_broad_discrepancy
    (framework : SeparatedFieldFramework T)
    (theoretical : framework.TableOneTheoreticalWidthValuesAt)
    (observed : framework.TableOneObservedWidthValuesAt) :
    framework.broadWidthHasReportedDiscrepancyAt
      framework.broadBackgroundWidth framework.observedBroadWidth
        framework.selectedRegime := by
  obtain ⟨_, _, broadTheoretical⟩ := theoretical
  obtain ⟨_, _, broadObserved⟩ := observed
  simp [broadWidthHasReportedDiscrepancyAt, broadTheoretical,
    broadObserved]
  norm_num

theorem table_one_broad_discrepancy_is_twenty_five_percent_of_theory
    (framework : SeparatedFieldFramework T)
    (theoretical : framework.TableOneTheoreticalWidthValuesAt)
    (observed : framework.TableOneObservedWidthValuesAt) :
    (framework.reportedWidthKilocyclesPerSecondValueAt
          framework.observedBroadWidth -
        framework.reportedWidthKilocyclesPerSecondValueAt
          framework.broadBackgroundWidth) /
      framework.reportedWidthKilocyclesPerSecondValueAt
        framework.broadBackgroundWidth = (1 : ℝ) / 4 := by
  rw [theoretical.2.2, observed.2.2]
  norm_num

theorem table_one_widths_establish_experiment_specific_approximate_narrowing
    (framework : SeparatedFieldFramework T)
    (observed : framework.TableOneObservedWidthValuesAt) :
    framework.experimentSpecificTwentyfoldNarrowingAt
      framework.separatedFieldCurve framework.conventionalCurve
        framework.potassiumObservation framework.selectedRegime := by
  obtain ⟨central, _, broad⟩ := observed
  simp [experimentSpecificTwentyfoldNarrowingAt, central, broad]
  norm_num

theorem table_one_observed_broad_to_central_width_ratio_is_twenty_five
    (framework : SeparatedFieldFramework T)
    (observed : framework.TableOneObservedWidthValuesAt) :
    framework.reportedWidthKilocyclesPerSecondValueAt
        framework.observedBroadWidth /
      framework.reportedWidthKilocyclesPerSecondValueAt
        framework.observedCentralWidth = (25 : ℝ) := by
  rw [observed.1, observed.2.2]
  norm_num

def EmpiricalComparisonSetup
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.observationPerformedAt
      framework.potassiumObservation framework.molecularBeam
        framework.selectedRegime /\
    framework.observationUsesSeparatedFieldMethodAt
      framework.potassiumObservation framework.separatedFieldApparatus
        framework.selectedRegime

def EmpiricalComparisonOutput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.observedWidthsReportedAt
        framework.potassiumObservation framework.observedCentralWidth
          framework.observedSubsidiarySpacing framework.observedBroadWidth
            framework.selectedRegime /\
    framework.qualitativeCurveAgreementAt
        framework.potassiumObservation framework.separatedFieldCurve
          framework.selectedRegime /\
      framework.centralAndSubsidiaryWidthsAgreeAt
          framework.centralHalfWidth framework.observedCentralWidth
            framework.subsidiarySpacing framework.observedSubsidiarySpacing
              framework.selectedRegime /\
        framework.broadWidthHasReportedDiscrepancyAt
            framework.broadBackgroundWidth framework.observedBroadWidth
              framework.selectedRegime /\
          framework.sharpAndBroadResonancesHaveFrequencyOffsetAt
            framework.potassiumObservation framework.selectedRegime

def EmpiricalComparisonCalculation
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedPulseStrengthAndWidths ->
    framework.EmpiricalComparisonSetup ->
      framework.EmpiricalComparisonOutput

def EstablishedEmpiricalComparison
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedPulseStrengthAndWidths /\
    framework.EmpiricalComparisonSetup /\
      framework.EmpiricalComparisonOutput

theorem reported_potassium_widths_establish_qualified_empirical_comparison
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (setup : framework.EmpiricalComparisonSetup)
    (calculation : framework.EmpiricalComparisonCalculation) :
    framework.EstablishedEmpiricalComparison :=
  ⟨lineShape, setup, calculation lineShape setup⟩

theorem established_empirical_comparison_retains_original_table_one_values
    (framework : SeparatedFieldFramework T)
    (empirical : framework.EstablishedEmpiricalComparison) :
    framework.TableOnePotassiumWidthEvidenceAt :=
  (empirical.2.2.1).2.2.2.2.2

theorem established_empirical_comparison_retains_the_nonrounding_residuals
    (framework : SeparatedFieldFramework T) (empirical : framework.EstablishedEmpiricalComparison) :
    framework.TableOneTheoreticalWidthResidualsAt ∧
      ¬framework.TableOneCentralEntryHasHundredthRoundingBoundAt := by
  have table := framework.established_empirical_comparison_retains_original_table_one_values empirical
  have formula := (framework.established_line_shape_retains_equations_twenty_through_twenty_two empirical.1).2.2
  have residuals := framework.equation_twenty_two_and_apparatus_derive_exact_table_residuals formula table.1 table.2.1
  exact ⟨residuals, framework.equation_twenty_two_residual_excludes_hundredth_rounding residuals⟩

theorem established_empirical_comparison_retains_twenty_percent_discrepancy
    (framework : SeparatedFieldFramework T)
    (empirical : framework.EstablishedEmpiricalComparison) :
    (framework.reportedWidthKilocyclesPerSecondValueAt
          framework.observedBroadWidth -
        framework.reportedWidthKilocyclesPerSecondValueAt
          framework.broadBackgroundWidth) /
      framework.reportedWidthKilocyclesPerSecondValueAt
        framework.observedBroadWidth = (1 : ℝ) / 5 :=
  empirical.2.2.2.2.2.1.2.2.2

def DiscrepancyInterpretationScope
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.broadWidthHasReportedDiscrepancyAt
        framework.broadBackgroundWidth framework.observedBroadWidth
          framework.selectedRegime /\
    framework.localFieldVariationProbablyAccountsForDiscrepancyAt
        framework.potassiumObservation framework.selectedRegime /\
      ¬framework.localFieldVariationEstablishedAsCauseAt
        framework.potassiumObservation framework.selectedRegime

def ResonanceOffsetInterpretationScope
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.sharpAndBroadResonancesHaveFrequencyOffsetAt
      framework.potassiumObservation framework.selectedRegime /\
    framework.intermediateVersusWireMeanFieldDifferenceProbablyAccountsForOffsetAt
        framework.fixedField framework.intermediateRegion
          framework.firstInteractionRegion framework.secondInteractionRegion
            framework.potassiumObservation framework.selectedRegime /\
      ¬framework.intermediateVersusWireMeanFieldDifferenceEstablishedAsOffsetCauseAt
        framework.fixedField framework.intermediateRegion
          framework.firstInteractionRegion framework.secondInteractionRegion
            framework.potassiumObservation framework.selectedRegime

def ResonanceOffsetInterpretationAssessment
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedEmpiricalComparison ->
    framework.intermediateVersusWireMeanFieldDifferenceProbablyAccountsForOffsetAt
          framework.fixedField framework.intermediateRegion
            framework.firstInteractionRegion framework.secondInteractionRegion
              framework.potassiumObservation framework.selectedRegime /\
      ¬framework.intermediateVersusWireMeanFieldDifferenceEstablishedAsOffsetCauseAt
        framework.fixedField framework.intermediateRegion
          framework.firstInteractionRegion framework.secondInteractionRegion
            framework.potassiumObservation framework.selectedRegime

def EstablishedResonanceOffsetInterpretation
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedEmpiricalComparison /\
    framework.ResonanceOffsetInterpretationScope

theorem empirical_comparison_and_offset_assessment_retain_interpretive_scope
    (framework : SeparatedFieldFramework T)
    (empirical : framework.EstablishedEmpiricalComparison)
    (assessment : framework.ResonanceOffsetInterpretationAssessment) :
    framework.EstablishedResonanceOffsetInterpretation := by
  have interpretation := assessment empirical
  exact
    ⟨empirical, empirical.2.2.2.2.2.2,
      interpretation.1, interpretation.2⟩

def DiscrepancyInterpretationAssessment
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedEmpiricalComparison ->
    framework.localFieldVariationProbablyAccountsForDiscrepancyAt
          framework.potassiumObservation framework.selectedRegime /\
      ¬framework.localFieldVariationEstablishedAsCauseAt
        framework.potassiumObservation framework.selectedRegime

def EstablishedDiscrepancyInterpretation
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedEmpiricalComparison /\
    framework.DiscrepancyInterpretationScope

theorem empirical_comparison_and_discrepancy_assessment_retain_interpretive_scope
    (framework : SeparatedFieldFramework T)
    (empirical : framework.EstablishedEmpiricalComparison)
    (assessment : framework.DiscrepancyInterpretationAssessment) :
    framework.EstablishedDiscrepancyInterpretation := by
  have interpretation := assessment empirical
  exact
    ⟨empirical, empirical.2.2.2.2.2.1,
      interpretation.1, interpretation.2⟩

/-! ## Field averaging, precision, applications, and operational access -/

def MethodAdvantagesSetup
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.IntermediateSplittingAccessSetup

/-- Longitudinal variations enter the source evolution through the computed
space means, under the common-basis and constant-speed conditions. -/
def longitudinalFixedFieldVariationChangesOnlySpaceMeanEnergiesAt
    (framework : SeparatedFieldFramework T) (field : T.Field) (region : T.Region)
    (system : T.System) (regime : T.Regime) : Prop :=
  field = framework.fixedField ∧ region = framework.intermediateRegion ∧
    system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    framework.SourceFreeRegionCalibrationAt ∧
    framework.sourceFreeRegionProfile.LongitudinalSpaceMeanReductionAt

/-- Equal mean splittings preserve the entire ideal frequency response, hence
its sharpness. This does not assert invariance under a changed splitting, changed
pulse regions, variable speed along a path, or a changed energy basis. -/
def longitudinalVariationPreservesSharpnessAt
    (framework : SeparatedFieldFramework T) (field : T.Field) (region : T.Region)
    (curve : T.Curve) (system : T.System) (regime : T.Regime) : Prop :=
  field = framework.fixedField ∧ region = framework.intermediateRegion ∧
    curve = framework.separatedFieldCurve ∧ system = framework.molecularBeam ∧
    regime = framework.selectedRegime ∧ framework.SourceFreeRegionCalibrationAt ∧
    framework.sourceFreeRegionProfile.LongitudinalResponseInvariantAt

/-- The practical transverse-uniformity qualification is the failure of an
unconditional transverse mean-field identity. It is not a claim that every
nonuniform transverse profile necessarily broadens every possible fringe. -/
def transverseFieldUniformityStillRequiredAt
    (framework : SeparatedFieldFramework T) (field : T.Field)
    (system : T.System) (regime : T.Regime) : Prop :=
  field = framework.fixedField ∧ system = framework.molecularBeam ∧
    regime = framework.selectedRegime ∧ framework.SourceFreeRegionCalibrationAt ∧
    ¬SourceFreeRegionProfile.TransverseMeanDeterminesCoherentResponse

theorem source_profile_derives_qualified_longitudinal_invariance
    (framework : SeparatedFieldFramework T)
    (calibration : framework.SourceFreeRegionCalibrationAt) :
    framework.longitudinalFixedFieldVariationChangesOnlySpaceMeanEnergiesAt
        framework.fixedField framework.intermediateRegion framework.molecularBeam
        framework.selectedRegime ∧
    framework.longitudinalVariationPreservesSharpnessAt framework.fixedField
        framework.intermediateRegion framework.separatedFieldCurve framework.molecularBeam
        framework.selectedRegime ∧
    framework.transverseFieldUniformityStillRequiredAt framework.fixedField
        framework.molecularBeam framework.selectedRegime := by
  refine ⟨⟨rfl, rfl, rfl, rfl, calibration, ?_⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, calibration, ?_⟩,
    ⟨rfl, rfl, rfl, calibration, ?_⟩⟩
  · exact framework.sourceFreeRegionProfile
      |>.source_profile_has_longitudinal_space_mean_reduction calibration.1
  · exact framework.sourceFreeRegionProfile
      |>.source_profile_has_longitudinal_response_invariance calibration.1
  · exact SourceFreeRegionProfile.Countermodels.transverse_mean_does_not_determine_coherent_response

def CommonPhysicalMagneticLengthAt (framework : SeparatedFieldFramework T) : Prop :=
  0 < framework.lengthValue framework.separationLength ∧
    0 < framework.lengthValue framework.interactionRegionLength ∧
    framework.conventionalBeamParameters.drivenLength =
      framework.lengthValue framework.separationLength +
        2 * framework.lengthValue framework.interactionRegionLength

def SourceMagneticLengthComparisonInputAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.CommonPhysicalMagneticLengthAt ∧
    0 ≤ framework.sourceLineShapeControls.finitePulseGeometryTolerance ∧
    2 * framework.lengthValue framework.interactionRegionLength /
      framework.lengthValue framework.separationLength ≤
        framework.sourceLineShapeControls.finitePulseGeometryTolerance

/-- Explicit validation budget for the nominal-width comparison, not a
historical error bar and not an exact-response linewidth bound. -/
def SourceWidthRatioBudgetAt (framework : SeparatedFieldFramework T) : Prop :=
  0 ≤ framework.sourceLineShapeControls.comparisonRatioErrorTarget ∧
    framework.sourceLineShapeControls.comparisonRatioErrorTarget < (2 : Real) / 5 ∧
    1 / 335 + (40 : Real) / 67 * framework.sourceLineShapeControls.finitePulseGeometryTolerance ≤
      framework.sourceLineShapeControls.comparisonRatioErrorTarget

def sameMagneticLengthComparisonAt (framework : SeparatedFieldFramework T)
    (separated conventional : T.Curve) (system : T.System) (regime : T.Regime) : Prop :=
  separated = framework.separatedFieldCurve ∧ conventional = framework.conventionalCurve ∧
    system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    framework.CommonPhysicalMagneticLengthAt

def separatedPeakIsPointSixConventionalWidthAt (framework : SeparatedFieldFramework T)
    (separated conventional : T.Width) (system : T.System) (regime : T.Regime) : Prop :=
  separated = framework.centralHalfWidth ∧ conventional = framework.conventionalWidth ∧
    system = framework.molecularBeam ∧ regime = framework.selectedRegime ∧
    0 < framework.widthValue separated ∧ 0 < framework.widthValue conventional ∧
    0 ≤ framework.sourceLineShapeControls.comparisonRatioErrorTarget ∧
    framework.sourceLineShapeControls.comparisonRatioErrorTarget < (2 : Real) / 5 ∧
    |framework.widthValue separated / framework.widthValue conventional - 3 / 5| ≤
      framework.sourceLineShapeControls.comparisonRatioErrorTarget

set_option backward.isDefEq.respectTransparency false in
theorem calibrated_lengths_and_width_inputs_derive_the_qualified_point_six_comparison
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (geometry : framework.SourceMagneticLengthComparisonInputAt)
    (budget : framework.SourceWidthRatioBudgetAt) :
    framework.sameMagneticLengthComparisonAt framework.separatedFieldCurve framework.conventionalCurve
      framework.molecularBeam framework.selectedRegime ∧
    framework.separatedPeakIsPointSixConventionalWidthAt framework.centralHalfWidth framework.conventionalWidth
      framework.molecularBeam framework.selectedRegime := by
  have conventional := framework.established_line_shape_retains_the_conventional_response_calculation lineShape
  have printed := (framework.established_line_shape_retains_equations_twenty_through_twenty_two lineShape).2.2.1
  dsimp [equationTwentyTwoCentralHalfWidthValue] at printed
  have nominal := conventional.2.2.2.2.2.1
  have speed := conventional.2.2.1
  have ratio := framework.conventionalBeamParameters.nominal_width_ratio_retains_the_two_distinct_lengths
    conventional.1 _ geometry.1.1
  rw [speed, ← nominal, ← printed] at ratio
  rw [geometry.1.2.2] at ratio
  have lengthIdentity : (framework.lengthValue framework.separationLength +
      2 * framework.lengthValue framework.interactionRegionLength) /
      framework.lengthValue framework.separationLength =
      1 + 2 * framework.lengthValue framework.interactionRegionLength /
        framework.lengthValue framework.separationLength := by
    field_simp [ne_of_gt geometry.1.1]
  rw [lengthIdentity] at ratio
  have positiveSpeed : 0 < framework.velocityValue framework.mostProbableVelocity :=
    speed ▸ conventional.1.2.2
  have positiveSeparation := geometry.1.1
  have positivePulseLength := geometry.1.2.1
  have separatedPositive : 0 < framework.widthValue framework.centralHalfWidth := by
    rw [printed]
    positivity
  have conventionalPositive : 0 < framework.widthValue framework.conventionalWidth := by
    rw [nominal]
    exact div_pos (mul_pos (by norm_num) conventional.1.2.2) conventional.1.2.1
  refine ⟨⟨rfl, rfl, rfl, rfl, geometry.1⟩,
    ⟨rfl, rfl, rfl, rfl, separatedPositive, conventionalPositive, budget.1, budget.2.1, ?_⟩⟩
  rw [ratio]
  apply abs_le.mpr
  have nonnegative : 0 ≤ 2 * framework.lengthValue framework.interactionRegionLength /
      framework.lengthValue framework.separationLength := by positivity
  constructor <;> nlinarith [geometry.2.2, budget.2.2]

theorem the_qualified_nominal_comparison_is_genuine_narrowing
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (geometry : framework.SourceMagneticLengthComparisonInputAt)
    (budget : framework.SourceWidthRatioBudgetAt) :
    framework.widthValue framework.centralHalfWidth < framework.widthValue framework.conventionalWidth := by
  have comparison := (framework.calibrated_lengths_and_width_inputs_derive_the_qualified_point_six_comparison
    lineShape geometry budget).2
  obtain ⟨_first, _second, _system, _regime, _positive, conventionalPositive, _nonnegative, small, bound⟩ := comparison
  have ratioLess : framework.widthValue framework.centralHalfWidth /
      framework.widthValue framework.conventionalWidth < 1 := by
    linarith [(abs_le.mp bound).2]
  exact (div_lt_one conventionalPositive).mp ratioLess

/-- A sufficient resolution margin for the two calculated profile widths.
It is additional to the printed nominal comparison. -/
def SourceActualWidthNarrowingBudgetAt (framework : SeparatedFieldFramework T) : Prop :=
  framework.sourceLineShapeControls.widthErrorTarget + framework.sourceLineShapeControls.conventionalWidthErrorTarget <
    (2 / 5 - framework.sourceLineShapeControls.comparisonRatioErrorTarget) * framework.widthValue framework.conventionalWidth

set_option backward.isDefEq.respectTransparency false in
theorem nominal_comparison_and_resolved_errors_order_the_calculated_profiles
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (geometry : framework.SourceMagneticLengthComparisonInputAt)
    (nominalBudget : framework.SourceWidthRatioBudgetAt)
    (widthBudget : framework.SourceActualWidthNarrowingBudgetAt) :
    framework.CalculatedProfileWidthsAt ∧
      framework.calculatedProfileWidthComparison.actualNarrow < framework.calculatedProfileWidthComparison.actualReference := by
  have comparison := (framework.calibrated_lengths_and_width_inputs_derive_the_qualified_point_six_comparison
    lineShape geometry nominalBudget).2
  obtain ⟨_first, _second, _system, _regime, _positive, referencePositive, _nonnegative, _small, bound⟩ := comparison
  have ratioUpper : framework.widthValue framework.centralHalfWidth / framework.widthValue framework.conventionalWidth ≤
      3 / 5 + framework.sourceLineShapeControls.comparisonRatioErrorTarget := by
    linarith [(abs_le.mp bound).2]
  have widthUpper := (div_le_iff₀ referencePositive).mp ratioUpper
  have margin : framework.calculatedProfileWidthComparison.NominalGapResolvedAt := by
    change framework.sourceLineShapeControls.widthErrorTarget + framework.sourceLineShapeControls.conventionalWidthErrorTarget <
      framework.widthValue framework.conventionalWidth - framework.widthValue framework.centralHalfWidth
    dsimp [SourceActualWidthNarrowingBudgetAt] at widthBudget
    nlinarith
  exact framework.a_resolved_nominal_gap_orders_the_calculated_profile_widths lineShape margin

theorem nominal_comparison_and_resolved_reference_control_the_calculated_ratio
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (geometry : framework.SourceMagneticLengthComparisonInputAt)
    (nominalBudget : framework.SourceWidthRatioBudgetAt)
    (resolved : framework.calculatedProfileWidthComparison.ReferenceResolvedAt) :
    framework.CalculatedProfileWidthsAt ∧
      |framework.calculatedProfileWidthComparison.actualNarrow / framework.calculatedProfileWidthComparison.actualReference - 3 / 5| ≤
        framework.sourceLineShapeControls.comparisonRatioErrorTarget + framework.calculatedProfileWidthComparison.ratioErrorAllowance := by
  have profiles := framework.established_line_shape_retains_both_calculated_profile_width_errors lineShape
  have comparison := (framework.calibrated_lengths_and_width_inputs_derive_the_qualified_point_six_comparison
    lineShape geometry nominalBudget).2
  obtain ⟨_first, _second, _system, _regime, _positive, _referencePositive, _nonnegative, _small, bound⟩ := comparison
  exact ⟨profiles, framework.calculatedProfileWidthComparison.a_nominal_ratio_bound_transfers_with_both_width_errors
    profiles.2.2 resolved (3 / 5) framework.sourceLineShapeControls.comparisonRatioErrorTarget bound⟩

def FieldAveragingAndPrecisionOutput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.sameMagneticLengthComparisonAt
      framework.separatedFieldCurve framework.conventionalCurve
        framework.molecularBeam framework.selectedRegime /\
    framework.separatedPeakIsPointSixConventionalWidthAt
        framework.centralHalfWidth framework.conventionalWidth
          framework.molecularBeam framework.selectedRegime /\
      framework.longitudinalFixedFieldVariationChangesOnlySpaceMeanEnergiesAt
          framework.fixedField framework.intermediateRegion
            framework.molecularBeam framework.selectedRegime /\
        framework.longitudinalVariationPreservesSharpnessAt
            framework.fixedField framework.intermediateRegion
              framework.separatedFieldCurve framework.molecularBeam
                framework.selectedRegime /\
          framework.transverseFieldUniformityStillRequiredAt
              framework.fixedField framework.molecularBeam
                framework.selectedRegime /\
            framework.experimentSpecificTwentyfoldNarrowingAt
                framework.separatedFieldCurve framework.conventionalCurve
                  framework.potassiumObservation framework.selectedRegime /\
              ¬framework.universalTwentyfoldPrecisionGainEstablishedAt
                framework.selectedRegime

/-- Finite-pulse geometry and numerical validation are inputs; the nominal
width comparison and longitudinal/transverse deductions are derived. -/
def FieldAveragingAndPrecisionInput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.SourceMagneticLengthComparisonInputAt ∧ framework.SourceWidthRatioBudgetAt ∧
    framework.experimentSpecificTwentyfoldNarrowingAt
      framework.separatedFieldCurve framework.conventionalCurve
      framework.potassiumObservation framework.selectedRegime ∧
    ¬framework.universalTwentyfoldPrecisionGainEstablishedAt framework.selectedRegime

def FieldAveragingAndPrecisionAssessment
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedPulseStrengthAndWidths ->
    framework.EstablishedEmpiricalComparison ->
      framework.FieldAveragingAndPrecisionInput

theorem source_profile_and_precision_inputs_derive_scoped_output
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (calibration : framework.SourceFreeRegionCalibrationAt)
    (input : framework.FieldAveragingAndPrecisionInput) :
    framework.FieldAveragingAndPrecisionOutput := by
  obtain ⟨means, invariant, transverse⟩ :=
    framework.source_profile_derives_qualified_longitudinal_invariance calibration
  have comparison := framework.calibrated_lengths_and_width_inputs_derive_the_qualified_point_six_comparison
    lineShape input.1 input.2.1
  exact ⟨comparison.1, comparison.2, means, invariant, transverse,
    input.2.2.1, input.2.2.2⟩

def EstablishedFieldAveragingAndPrecision
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedPulseStrengthAndWidths /\
    framework.EstablishedEmpiricalComparison /\
      framework.FieldAveragingAndPrecisionOutput

theorem established_precision_retains_longitudinal_response_invariance
    (framework : SeparatedFieldFramework T)
    (precision : framework.EstablishedFieldAveragingAndPrecision) :
    framework.sourceFreeRegionProfile.LongitudinalResponseInvariantAt := by
  rcases precision.2.2 with ⟨_length, _width, _means, invariant, _rest⟩
  rcases invariant with ⟨_, _, _, _, _, _calibration, result⟩
  exact result

theorem established_precision_retains_transverse_averaging_caution
    (framework : SeparatedFieldFramework T)
    (precision : framework.EstablishedFieldAveragingAndPrecision) :
    ¬SourceFreeRegionProfile.TransverseMeanDeterminesCoherentResponse := by
  rcases precision.2.2 with ⟨_length, _width, _means, _invariant, transverse, _rest⟩
  rcases transverse with ⟨_, _, _, _calibration, result⟩
  exact result

theorem line_shape_and_observation_establish_scoped_precision_assessment
    (framework : SeparatedFieldFramework T)
    (lineShape : framework.EstablishedPulseStrengthAndWidths)
    (empirical : framework.EstablishedEmpiricalComparison)
    (assessment : framework.FieldAveragingAndPrecisionAssessment) :
    framework.EstablishedFieldAveragingAndPrecision := by
  have calibration := framework.established_transition_retains_calibrated_free_region_profile
    lineShape.1.1.1.1
  exact ⟨lineShape, empirical,
    framework.source_profile_and_precision_inputs_derive_scoped_output lineShape calibration
      (assessment lineShape empirical)⟩

def SpectroscopyApplicationOutput
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.highFrequencyUseIsAdvantageousAt
        framework.separatedFieldApparatus framework.molecularBeam
          framework.selectedRegime /\
    framework.noDriveRegionSpectroscopyPossibleAt
        framework.intermediateMeanSplitting framework.intermediateRegion
          framework.molecularBeam framework.selectedRegime /\
      framework.neutronInMagnetizedIronApplicationProposedAt
          framework.selectedRegime /\
        ¬framework.neutronInMagnetizedIronApplicationCompletedAt
          framework.selectedRegime

def SpectroscopyApplicationAssessment
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedSeparatedFieldTransition ->
    framework.SpectroscopyApplicationOutput

def EstablishedSpectroscopyApplications
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedSeparatedFieldTransition /\
    framework.SpectroscopyApplicationOutput

theorem transition_and_application_assessment_establish_scoped_applications
    (framework : SeparatedFieldFramework T)
    (transition : framework.EstablishedSeparatedFieldTransition)
    (assessment : framework.SpectroscopyApplicationAssessment) :
    framework.EstablishedSpectroscopyApplications :=
  ⟨transition, assessment transition⟩

def EstablishedIntermediateSplittingAccess
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.MethodAdvantagesSetup /\
    framework.IntermediateSplittingOperationallyAccessible

theorem separated_field_method_establishes_intermediate_splitting_access
    (framework : SeparatedFieldFramework T)
    (setup : framework.MethodAdvantagesSetup) :
    framework.EstablishedIntermediateSplittingAccess :=
  ⟨setup,
    framework
      |>.separated_field_apparatus_makes_intermediate_splitting_operationally_accessible
        setup⟩

def EstablishedMethodAdvantages
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedFieldAveragingAndPrecision /\
    framework.EstablishedSpectroscopyApplications /\
      framework.EstablishedIntermediateSplittingAccess

theorem separated_fields_establish_scoped_method_advantages
    (framework : SeparatedFieldFramework T)
    (precision : framework.EstablishedFieldAveragingAndPrecision)
    (applications : framework.EstablishedSpectroscopyApplications)
    (access : framework.EstablishedIntermediateSplittingAccess) :
    framework.EstablishedMethodAdvantages :=
  ⟨precision, applications, access⟩

def ApplicationScope
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.neutronInMagnetizedIronApplicationProposedAt
      framework.selectedRegime /\
    ¬framework.neutronInMagnetizedIronApplicationCompletedAt
        framework.selectedRegime /\
      framework.experimentSpecificTwentyfoldNarrowingAt
          framework.separatedFieldCurve framework.conventionalCurve
            framework.potassiumObservation framework.selectedRegime /\
        ¬framework.universalTwentyfoldPrecisionGainEstablishedAt
          framework.selectedRegime

theorem method_advantages_retain_proposed_and_experiment_specific_scope
    (framework : SeparatedFieldFramework T)
    (result : framework.EstablishedMethodAdvantages) :
    framework.ApplicationScope := by
  rcases result with
    ⟨⟨_lineShape, _empirical, _sameLength, _pointSix,
        _longitudinalMean, _sharpness, _transverse, specific,
        notUniversal⟩,
      ⟨_transition, _highFrequency, _noDrive, proposed, notCompleted⟩,
      _access⟩
  exact ⟨proposed, notCompleted, specific, notUniversal⟩

def CompleteRamseyConclusion
    (framework : SeparatedFieldFramework T) : Prop :=
  framework.EstablishedMagneticMomentSpecialization /\
    framework.EstablishedResonanceOffsetInterpretation /\
      framework.EstablishedDiscrepancyInterpretation /\
        framework.EstablishedFieldAveragingAndPrecision /\
          framework.EstablishedSpectroscopyApplications /\
            framework.EstablishedIntermediateSplittingAccess

theorem all_routes_establish_complete_ramsey_conclusion
    (framework : SeparatedFieldFramework T)
    (specialization : framework.EstablishedMagneticMomentSpecialization)
    (offset : framework.EstablishedResonanceOffsetInterpretation)
    (discrepancy : framework.EstablishedDiscrepancyInterpretation)
    (precision : framework.EstablishedFieldAveragingAndPrecision)
    (applications : framework.EstablishedSpectroscopyApplications)
    (access : framework.EstablishedIntermediateSplittingAccess) :
    framework.CompleteRamseyConclusion :=
  ⟨specialization, offset, discrepancy, precision, applications, access⟩

theorem complete_ramsey_conclusion_retains_original_table_one_values
    (framework : SeparatedFieldFramework T)
    (complete : framework.CompleteRamseyConclusion) :
    framework.TableOnePotassiumWidthEvidenceAt :=
  framework.established_empirical_comparison_retains_original_table_one_values
    complete.2.1.1

/-! ## Shared resonant-transition spectroscopy adapter -/

def toResonantTransitionSpectroscopyContext
    (framework : SeparatedFieldFramework T) :
    ResonantTransitionSpectroscopyContext
      T.System T.State T.Field T.Frequency T.Probability T.Curve T.Quantity
        T.Regime where
  selectedSystem := framework.molecularBeam
  selectedInitialState := framework.lowerState
  selectedFinalState := framework.upperState
  selectedDrive := framework.firstOscillatingField
  selectedDriveFrequency := framework.oscillatorFrequency
  selectedCharacteristicFrequency := framework.meanTransitionFrequency
  selectedResponseProbability := framework.averagedTransitionProbability
  selectedResonanceReadout := framework.separatedFieldCurve
  selectedSpectroscopicQuantity := framework.intermediateMeanSplitting
  selectedRegime := framework.selectedRegime
  statesDistinctAt := fun initial final system _regime =>
    system = framework.molecularBeam ∧
      framework.statesDistinct initial final
  controlledDriveAppliedAt := fun drive system regime =>
    drive = framework.firstOscillatingField ∧
      framework.oscillatingFieldAppliedInAt
          drive framework.firstInteractionRegion system regime ∧
        framework.oscillatingFieldAppliedInAt
            framework.secondOscillatingField framework.secondInteractionRegion
              system regime ∧
          framework.oscillatingFieldsMatchedAt
            drive framework.secondOscillatingField
              framework.oscillatorFrequency system regime
  characteristicFrequencyCalculatedAt :=
    fun frequency initial final system regime =>
      initial = framework.lowerState ∧
        final = framework.upperState ∧
          system = framework.molecularBeam ∧
            framework.meanFrequencyFromSpaceMeanEnergiesCalculatedAt
              framework.fixedField framework.intermediateRegion frequency
                initial final system regime
  drivenResponseCalculatedAt :=
    fun probability initial final drive frequency system regime =>
      probability = framework.averagedTransitionProbability ∧
        drive = framework.firstOscillatingField ∧
          frequency = framework.oscillatorFrequency ∧
            framework.transitionProbabilityFromAmplitudeCalculatedAt
                framework.singleVelocityProbability initial final system
                  regime ∧
              framework.velocityAverageCalculatedAt
                framework.singleVelocityProbability
                  framework.beamVelocityDistribution probability system regime
  responseRepresentsTransitionAt :=
    fun probability initial final system regime =>
      probability = framework.averagedTransitionProbability ∧
        system = framework.molecularBeam ∧
          framework.probabilityRepresentsTransitionAt
              framework.singleVelocityProbability initial final system
                framework.selectedVelocity regime ∧
            framework.velocityAverageCalculatedAt
              framework.singleVelocityProbability
                framework.beamVelocityDistribution probability system regime
  driveResonantWithCharacteristicAt :=
    fun driveFrequency characteristicFrequency system regime =>
      system = framework.molecularBeam ∧
        framework.exactResonanceAt
          driveFrequency characteristicFrequency regime
  transitionReadoutEstablishedAt :=
    fun probability readout system regime =>
      probability = framework.averagedTransitionProbability ∧
        readout = framework.separatedFieldCurve ∧
          framework.averagedProbabilityRepresentsCurveAt
            probability readout system regime
  readoutLocatesResonanceAt :=
    fun readout driveFrequency characteristicFrequency system regime =>
      readout = framework.separatedFieldCurve ∧
        framework.exactResonanceAt
            driveFrequency characteristicFrequency regime ∧
          framework.selectedStrengthHasNumericallyOptimizedResponseAt
            framework.selectedPulseStrength readout system regime
  spectroscopicQuantityExtractedAt :=
    fun readout characteristicFrequency quantity system regime =>
      readout = framework.separatedFieldCurve ∧
        characteristicFrequency = framework.meanTransitionFrequency ∧
          system = framework.molecularBeam ∧
            framework.meanFrequencyFromSpaceMeanEnergiesCalculatedAt
                framework.fixedField framework.intermediateRegion
                  characteristicFrequency framework.lowerState
                    framework.upperState system regime ∧
              framework.noDriveRegionSpectroscopyPossibleAt
                  quantity framework.intermediateRegion system regime ∧
                framework.procedureMeasuresAt
                    framework.separatedFieldProcedure quantity system regime ∧
                  framework.apparatusImplementsAt
                      framework.separatedFieldApparatus
                        framework.separatedFieldProcedure regime ∧
                    framework.apparatusAccessibleToAt
                      framework.selectedAgent
                        framework.separatedFieldApparatus regime

def resonantTransitionSpectroscopyModel
    (framework : SeparatedFieldFramework T) :
    ResonantTransitionSpectroscopyModel
      T.System T.State T.Field T.Frequency T.Probability T.Curve T.Quantity
        T.Regime :=
  framework.toResonantTransitionSpectroscopyContext.selectedModel

theorem resonant_transition_spectroscopy_model_retains_paper_semantics
    (framework : SeparatedFieldFramework T) :
    framework.toResonantTransitionSpectroscopyContext
      |>.SelectedResonantTransitionSpectroscopySemanticsAt
        framework.resonantTransitionSpectroscopyModel := by
  rfl

/--
The separated-field apparatus realizes the exact shared controlled-transition
setup before any pulse evolution, velocity average, line-shape, or operational
quantity extraction is used.
-/
theorem separated_field_setup_realizes_shared_selected_transition_setup
    (framework : SeparatedFieldFramework T)
    (setup : framework.SeparatedFieldSetup) :
    framework.toResonantTransitionSpectroscopyContext
      |>.SelectedControlledTransitionSetupAt
        framework.resonantTransitionSpectroscopyModel := by
  rcases setup with
    ⟨distinct, _closedSector, _ordered, firstApplied, secondApplied,
      _driveAbsent, _fixedField, fieldsMatched, _prepared, _transitTime⟩
  exact
    ⟨framework
        |>.resonant_transition_spectroscopy_model_retains_paper_semantics,
      ⟨⟨rfl, distinct⟩, rfl, firstApplied, secondApplied, fieldsMatched⟩⟩

theorem ramsey_spectroscopy_stages_make_shared_route_applicable
    (framework : SeparatedFieldFramework T)
    (transitionSetup : framework.SeparatedFieldSetup)
    (averagingSetup : framework.VelocityAveragingSetup)
    (noDriveSpectroscopy :
      framework.noDriveRegionSpectroscopyPossibleAt
        framework.intermediateMeanSplitting framework.intermediateRegion
          framework.molecularBeam framework.selectedRegime)
    (accessSetup : framework.MethodAdvantagesSetup)
    (transitionCalculation : framework.SeparatedEvolutionCalculation)
    (mechanismCalculation : framework.ResonanceMechanismCalculation)
    (averagingCalculation : framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : framework.IntermediateIntervalAssessment)
    (lineShapeCalculation : framework.PulseStrengthAndWidthCalculation) :
    framework.toResonantTransitionSpectroscopyContext
      |>.ResonantTransitionSpectroscopyRouteApplicableAt
        framework.resonantTransitionSpectroscopyModel := by
  have sharedSelectedSetup :=
    framework
      |>.separated_field_setup_realizes_shared_selected_transition_setup
        transitionSetup
  rcases transitionSetup with
    ⟨cachedDistinct, closedSector, ordered, cachedFirstApplied,
      cachedSecondApplied, driveAbsent, fixedField, cachedFieldsMatched,
      prepared, transitTimeSetup⟩
  let shared := framework.toResonantTransitionSpectroscopyContext
  have sharedTransition :
      shared.TransitionCalculationAt
        framework.resonantTransitionSpectroscopyModel := by
    intro setupFromShared
    rcases setupFromShared with
      ⟨⟨_selectedSystem, distinct⟩, _selectedDrive, firstApplied,
        secondApplied, fieldsMatched⟩
    have localSetup : framework.SeparatedFieldSetup :=
      ⟨distinct, closedSector, ordered, firstApplied, secondApplied,
        driveAbsent, fixedField, fieldsMatched, prepared, transitTimeSetup⟩
    rcases framework.source_segment_calculation_derives_separated_output
      (transitionCalculation localSetup) with
      ⟨schrodinger, firstPulse, freePhase, meanFrequency, secondPulse,
        successiveAmplitude, equationTwelveFormula, probabilityCalculated,
        probabilityRepresents⟩
    have localOutput : framework.SeparatedEvolutionOutput :=
      ⟨schrodinger, firstPulse, freePhase, meanFrequency, secondPulse,
        successiveAmplitude, equationTwelveFormula, probabilityCalculated,
        probabilityRepresents⟩
    have localTransition : framework.EstablishedSeparatedFieldTransition :=
      ⟨localSetup, localOutput⟩
    have localMechanismOutput :=
      mechanismCalculation localTransition averagingSetup
    have localMechanism : framework.EstablishedResonanceMechanism :=
      ⟨localTransition, averagingSetup, localMechanismOutput⟩
    rcases framework.source_beam_calculation_derives_average_output
      localMechanism (averagingCalculation localMechanism) with
      ⟨_near, _far, velocityAverage, _averagedRepresents, _sourceAverage⟩
    change
      (framework.lowerState = framework.lowerState ∧
        framework.upperState = framework.upperState ∧
          framework.molecularBeam = framework.molecularBeam ∧
            framework.meanFrequencyFromSpaceMeanEnergiesCalculatedAt
              framework.fixedField framework.intermediateRegion
                framework.meanTransitionFrequency framework.lowerState
                  framework.upperState framework.molecularBeam
                    framework.selectedRegime) ∧
        (framework.averagedTransitionProbability =
            framework.averagedTransitionProbability ∧
          framework.firstOscillatingField =
              framework.firstOscillatingField ∧
            framework.oscillatorFrequency = framework.oscillatorFrequency ∧
              framework.transitionProbabilityFromAmplitudeCalculatedAt
                  framework.singleVelocityProbability framework.lowerState
                    framework.upperState framework.molecularBeam
                      framework.selectedRegime ∧
                framework.velocityAverageCalculatedAt
                  framework.singleVelocityProbability
                    framework.beamVelocityDistribution
                      framework.averagedTransitionProbability
                        framework.molecularBeam framework.selectedRegime) ∧
          framework.averagedTransitionProbability =
              framework.averagedTransitionProbability ∧
            framework.molecularBeam = framework.molecularBeam ∧
              framework.probabilityRepresentsTransitionAt
                  framework.singleVelocityProbability framework.lowerState
                    framework.upperState framework.molecularBeam
                      framework.selectedVelocity framework.selectedRegime ∧
                framework.velocityAverageCalculatedAt
                  framework.singleVelocityProbability
                    framework.beamVelocityDistribution
                      framework.averagedTransitionProbability
                        framework.molecularBeam framework.selectedRegime
    exact
      ⟨⟨rfl, rfl, rfl, meanFrequency⟩,
        ⟨rfl, rfl, rfl, probabilityCalculated, velocityAverage⟩,
          rfl, rfl, probabilityRepresents, velocityAverage⟩
  have sharedReadout :
      shared.ResonanceReadoutCalculationAt
        framework.resonantTransitionSpectroscopyModel := by
    intro transitionFromShared
    rcases transitionFromShared with
      ⟨setupFromShared, characteristicFromShared, responseFromShared,
        representationFromShared⟩
    rcases setupFromShared with
      ⟨⟨_selectedSystem, distinct⟩, _selectedDrive, firstApplied,
        secondApplied, fieldsMatched⟩
    rcases characteristicFromShared with
      ⟨_initialState, _finalState, _system, meanFrequency⟩
    rcases responseFromShared with
      ⟨_probability, _drive, _frequency, probabilityCalculated,
        _velocityAverage⟩
    rcases representationFromShared with
      ⟨_representedProbability, _representedSystem,
        probabilityRepresents, _representedAverage⟩
    have localSetup : framework.SeparatedFieldSetup :=
      ⟨distinct, closedSector, ordered, firstApplied, secondApplied,
        driveAbsent, fixedField, fieldsMatched, prepared, transitTimeSetup⟩
    rcases framework.source_segment_calculation_derives_separated_output
      (transitionCalculation localSetup) with
      ⟨schrodinger, firstPulse, freePhase, _replayedMeanFrequency,
        secondPulse, successiveAmplitude, equationTwelveFormula,
        _replayedProbability, _replayedRepresentation⟩
    have localOutput : framework.SeparatedEvolutionOutput :=
      ⟨schrodinger, firstPulse, freePhase, meanFrequency, secondPulse,
        successiveAmplitude, equationTwelveFormula, probabilityCalculated,
        probabilityRepresents⟩
    have localTransition : framework.EstablishedSeparatedFieldTransition :=
      ⟨localSetup, localOutput⟩
    have localMechanismOutput :=
      mechanismCalculation localTransition averagingSetup
    rcases localMechanismOutput with
      ⟨exactResonance, phaseAligned, reinforced, offResonant⟩
    have rebuiltMechanismOutput : framework.ResonanceMechanismOutput :=
      ⟨exactResonance, phaseAligned, reinforced, offResonant⟩
    have localMechanism : framework.EstablishedResonanceMechanism :=
      ⟨localTransition, averagingSetup, rebuiltMechanismOutput⟩
    rcases framework.source_beam_calculation_derives_average_output
      localMechanism (averagingCalculation localMechanism) with
      ⟨near, far, velocityAverage, averagedRepresents, sourceAverage⟩
    have localAverageOutput : framework.VelocityDistributionAverageOutput :=
      ⟨near, far, velocityAverage, averagedRepresents, sourceAverage⟩
    have localResonance : framework.EstablishedVelocityAveragedResonance :=
      ⟨localMechanism, localAverageOutput⟩
    rcases intervalAssessment localResonance with
      ⟨interpolated, notCalculated⟩
    have localScopeOutput : framework.ApproximationAndInterpolationScope :=
      ⟨near, far, interpolated, notCalculated⟩
    have localScope : framework.EstablishedApproximationAndInterpolationScope :=
      ⟨localResonance, localScopeOutput⟩
    rcases framework.the_source_calculation_derives_numerically_optimized_line_shape
      lineShapeCalculation.1 (lineShapeCalculation.2 localScope) with
      ⟨_selectedStrength, strengthMaximizes, _weakerStrength,
        _weakerCurve, _widths, _lineShapeFormula, _conventionalWidth,
        _curveStructure⟩
    change
      (framework.molecularBeam = framework.molecularBeam ∧
        framework.exactResonanceAt
          framework.oscillatorFrequency framework.meanTransitionFrequency
            framework.selectedRegime) ∧
        (framework.averagedTransitionProbability =
            framework.averagedTransitionProbability ∧
          framework.separatedFieldCurve = framework.separatedFieldCurve ∧
            framework.averagedProbabilityRepresentsCurveAt
              framework.averagedTransitionProbability
                framework.separatedFieldCurve framework.molecularBeam
                  framework.selectedRegime) ∧
          framework.separatedFieldCurve = framework.separatedFieldCurve ∧
            framework.exactResonanceAt
                framework.oscillatorFrequency
                  framework.meanTransitionFrequency
                    framework.selectedRegime ∧
              framework.selectedStrengthHasNumericallyOptimizedResponseAt
                framework.selectedPulseStrength framework.separatedFieldCurve
                  framework.molecularBeam framework.selectedRegime
    exact
      ⟨⟨rfl, exactResonance⟩, ⟨rfl, rfl, averagedRepresents⟩,
        rfl, exactResonance, strengthMaximizes⟩
  have sharedQuantity :
      shared.QuantityExtractionCalculationAt
        framework.resonantTransitionSpectroscopyModel := by
    intro readoutFromShared
    rcases readoutFromShared with
      ⟨drivenFromShared, _resonant, _transitionReadout,
        locatedFromShared⟩
    rcases drivenFromShared with
      ⟨_transitionSetup, characteristicFromShared, _response,
        _representation⟩
    rcases characteristicFromShared with
      ⟨_initialState, _finalState, _system, meanFrequency⟩
    rcases locatedFromShared with
      ⟨readoutSelection, _exactResonance, _strengthMaximum⟩
    change
      framework.separatedFieldCurve = framework.separatedFieldCurve ∧
        framework.meanTransitionFrequency = framework.meanTransitionFrequency ∧
          framework.molecularBeam = framework.molecularBeam ∧
            framework.meanFrequencyFromSpaceMeanEnergiesCalculatedAt
                framework.fixedField framework.intermediateRegion
                  framework.meanTransitionFrequency framework.lowerState
                    framework.upperState framework.molecularBeam
                      framework.selectedRegime ∧
              framework.noDriveRegionSpectroscopyPossibleAt
                  framework.intermediateMeanSplitting
                    framework.intermediateRegion framework.molecularBeam
                      framework.selectedRegime ∧
                framework.procedureMeasuresAt
                    framework.separatedFieldProcedure
                      framework.intermediateMeanSplitting
                        framework.molecularBeam framework.selectedRegime ∧
                  framework.apparatusImplementsAt
                      framework.separatedFieldApparatus
                        framework.separatedFieldProcedure
                          framework.selectedRegime ∧
                    framework.apparatusAccessibleToAt
                      framework.selectedAgent
                        framework.separatedFieldApparatus
                          framework.selectedRegime
    exact
      ⟨readoutSelection, rfl, rfl, meanFrequency, noDriveSpectroscopy,
        accessSetup.1, accessSetup.2.1, accessSetup.2.2⟩
  exact
    shared.setup_and_calculations_make_route_applicable
      sharedSelectedSetup sharedTransition sharedReadout sharedQuantity

/-- Preserve the complete-result API through the narrower stage adapter. -/
theorem complete_ramsey_result_makes_shared_spectroscopy_route_applicable
    (framework : SeparatedFieldFramework T)
    (complete : framework.CompleteRamseyConclusion)
    (transitionCalculation : framework.SeparatedEvolutionCalculation)
    (mechanismCalculation : framework.ResonanceMechanismCalculation)
    (averagingCalculation : framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : framework.IntermediateIntervalAssessment)
    (lineShapeCalculation : framework.PulseStrengthAndWidthCalculation) :
    framework.toResonantTransitionSpectroscopyContext
      |>.ResonantTransitionSpectroscopyRouteApplicableAt
        framework.resonantTransitionSpectroscopyModel := by
  rcases complete with
    ⟨_specialization, offsetInterpretation, _discrepancyInterpretation,
      _precision, applications, access⟩
  rcases offsetInterpretation with ⟨empirical, _offsetScope⟩
  rcases empirical with ⟨lineShape, _empiricalSetup, _empiricalOutput⟩
  rcases lineShape with ⟨interpolationScope, _lineShapeOutput⟩
  rcases interpolationScope with ⟨resonance, _interpolationOutput⟩
  rcases resonance with ⟨mechanism, _averagingOutput⟩
  rcases mechanism with ⟨transition, averagingSetup, _mechanismOutput⟩
  rcases transition with ⟨transitionSetup, _transitionOutput⟩
  rcases applications with
    ⟨_applicationTransition, _highFrequency, noDriveSpectroscopy,
      _proposed, _notCompleted⟩
  rcases access with ⟨accessSetup, _operationalAccess⟩
  exact
    framework.ramsey_spectroscopy_stages_make_shared_route_applicable
      transitionSetup averagingSetup noDriveSpectroscopy accessSetup
        transitionCalculation mechanismCalculation averagingCalculation
          intervalAssessment lineShapeCalculation

/-- The raw Ramsey route retained by the source-sensitive explanation. -/
def ramseyResonantSpectroscopyDerivationObtains
    (framework : SeparatedFieldFramework T) :
    RamseyResonantSpectroscopyDerivation -> Prop
  | .separatedPulseFreePulseInterferenceAndVelocityAveragedFringe =>
      framework.SeparatedFieldSetup ∧
        framework.SeparatedEvolutionCalculation ∧
          framework.VelocityAveragingSetup ∧
            framework.ResonanceMechanismCalculation ∧
              framework.VelocityDistributionAverageCalculation ∧
                framework.IntermediateIntervalAssessment ∧
                  framework.PulseStrengthAndWidthCalculation ∧
                    framework.SpectroscopyApplicationAssessment ∧
                      framework.MethodAdvantagesSetup

/-!
Ramsey's source route starts from the pulse/free/pulse apparatus and executes
the single-velocity evolution, interference mechanism, beam average,
near/far approximations, interpolated middle interval, and selected line shape.
The no-drive-region application and implemented access setup then supply the
physical splitting extraction.
-/
theorem
    separated_field_interference_realizes_source_structural_spectroscopy_explanation
    (framework : SeparatedFieldFramework T)
    (transitionSetup : framework.SeparatedFieldSetup)
    (transitionCalculation : framework.SeparatedEvolutionCalculation)
    (averagingSetup : framework.VelocityAveragingSetup)
    (mechanismCalculation : framework.ResonanceMechanismCalculation)
    (averagingCalculation : framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : framework.IntermediateIntervalAssessment)
    (lineShapeCalculation : framework.PulseStrengthAndWidthCalculation)
    (applicationAssessment : framework.SpectroscopyApplicationAssessment)
    (accessSetup : framework.MethodAdvantagesSetup) :
    framework.toResonantTransitionSpectroscopyContext
      |>.RouteSourceStructuralResonantTransitionSpectroscopyExplanationAt
        framework.resonantTransitionSpectroscopyModel
          .separatedPulseFreePulseInterferenceAndVelocityAveragedFringe
            framework.ramseyResonantSpectroscopyDerivationObtains := by
  have transition :=
    framework.pulse_free_phase_and_second_pulse_establish_transition_probability
      transitionSetup transitionCalculation
  have applicationOutput := applicationAssessment transition
  have noDriveSpectroscopy :=
    applicationOutput.2.1
  have applicable :=
    framework.ramsey_spectroscopy_stages_make_shared_route_applicable
      transitionSetup averagingSetup noDriveSpectroscopy accessSetup
        transitionCalculation mechanismCalculation averagingCalculation
          intervalAssessment lineShapeCalculation
  have sourceRealized :
      framework.ramseyResonantSpectroscopyDerivationObtains
        .separatedPulseFreePulseInterferenceAndVelocityAveragedFringe :=
    ⟨transitionSetup, transitionCalculation, averagingSetup,
      mechanismCalculation, averagingCalculation, intervalAssessment,
        lineShapeCalculation, applicationAssessment, accessSetup⟩
  exact
    framework.toResonantTransitionSpectroscopyContext
      |>.source_derivation_and_applicable_route_realize_source_structural_resonant_spectroscopy_explanation
        .separatedPulseFreePulseInterferenceAndVelocityAveragedFringe
          framework.ramseyResonantSpectroscopyDerivationObtains sourceRealized
            applicable

theorem complete_ramsey_result_realizes_shared_resonant_spectroscopy
    (framework : SeparatedFieldFramework T)
    (complete : framework.CompleteRamseyConclusion)
    (transitionCalculation : framework.SeparatedEvolutionCalculation)
    (mechanismCalculation : framework.ResonanceMechanismCalculation)
    (averagingCalculation : framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : framework.IntermediateIntervalAssessment)
    (lineShapeCalculation : framework.PulseStrengthAndWidthCalculation) :
    framework.toResonantTransitionSpectroscopyContext
      |>.EstablishedResonantTransitionSpectroscopyAt
        framework.resonantTransitionSpectroscopyModel :=
  framework.toResonantTransitionSpectroscopyContext
    |>.applicable_route_establishes_resonant_transition_spectroscopy
      (framework
        |>.complete_ramsey_result_makes_shared_spectroscopy_route_applicable
          complete transitionCalculation mechanismCalculation
            averagingCalculation intervalAssessment lineShapeCalculation)

/--
Physical Review 78 pp. 695-699 also exhibit the direct shared stopping point:
the selected separated-field transition, resonance curve, and accessible mean
splitting hold together on one spectroscopy model.
-/
theorem complete_ramsey_result_exhibits_nonvacuous_shared_resonant_spectroscopy
    (framework : SeparatedFieldFramework T)
    (complete : framework.CompleteRamseyConclusion)
    (transitionCalculation : framework.SeparatedEvolutionCalculation)
    (mechanismCalculation : framework.ResonanceMechanismCalculation)
    (averagingCalculation : framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : framework.IntermediateIntervalAssessment)
    (lineShapeCalculation : framework.PulseStrengthAndWidthCalculation) :
    framework.resonantTransitionSpectroscopyModel
      |>.NonvacuousResonantTransitionSpectroscopyAt :=
  framework.toResonantTransitionSpectroscopyContext
    |>.established_spectroscopy_exhibits_nonvacuous_resonant_transition_spectroscopy
      (framework
        |>.complete_ramsey_result_realizes_shared_resonant_spectroscopy
          complete transitionCalculation mechanismCalculation
            averagingCalculation intervalAssessment lineShapeCalculation)

/-- Ramsey supplies normalized beam outcomes only after the actual
positive-speed distribution average, together with the complete shared route. -/
theorem complete_ramsey_result_exhibits_normalized_shared_resonant_spectroscopy
    (framework : SeparatedFieldFramework T)
    (complete : framework.CompleteRamseyConclusion)
    (transitionCalculation : framework.SeparatedEvolutionCalculation)
    (mechanismCalculation : framework.ResonanceMechanismCalculation)
    (averagingCalculation : framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : framework.IntermediateIntervalAssessment)
    (lineShapeCalculation : framework.PulseStrengthAndWidthCalculation) :
    framework.resonantTransitionSpectroscopyModel
      |>.NonvacuousNormalizedResonantTransitionSpectroscopyAt
        framework.selectedBeamAveragedOutcomeReadout := by
  have averagedResonance : framework.EstablishedVelocityAveragedResonance :=
    complete.2.2.2.1.1.1.1
  exact
    ⟨framework
        |>.complete_ramsey_result_exhibits_nonvacuous_shared_resonant_spectroscopy
          complete transitionCalculation mechanismCalculation
            averagingCalculation intervalAssessment lineShapeCalculation,
      framework.established_velocity_average_realizes_normalized_beam_outcomes
        averagedResonance⟩

/--
The shared spectroscopy endpoint retains Ramsey's explicit separated-field
procedure, apparatus implementation, and apparatus access. These facts bridge
the extracted intermediate-region splitting to operational accessibility;
the technical extraction label alone is not used as access semantics.

Primary-source anchors: Physical Review 78 pp. 695-699, especially the
intermediate no-oscillating-field region and method discussion.
-/
theorem complete_ramsey_shared_spectroscopy_realizes_intermediate_splitting_access
    (framework : SeparatedFieldFramework T)
    (complete : framework.CompleteRamseyConclusion)
    (transitionCalculation : framework.SeparatedEvolutionCalculation)
    (mechanismCalculation : framework.ResonanceMechanismCalculation)
    (averagingCalculation : framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : framework.IntermediateIntervalAssessment)
    (lineShapeCalculation : framework.PulseStrengthAndWidthCalculation) :
    framework.IntermediateSplittingOperationallyAccessible := by
  apply
    framework.toResonantTransitionSpectroscopyContext
      |>.established_spectroscopy_with_operational_access_semantics_realizes_access
        framework.toOperationalAccessContext framework.selectedAgent
          framework.intermediateMeanSplitting
          (framework.complete_ramsey_result_realizes_shared_resonant_spectroscopy
            complete transitionCalculation mechanismCalculation
              averagingCalculation intervalAssessment lineShapeCalculation)
  intro extractedSplitting
  exact
    ⟨framework.separatedFieldProcedure, framework.separatedFieldApparatus,
      extractedSplitting.2.2.2.2.2.1,
      extractedSplitting.2.2.2.2.2.2.1,
      extractedSplitting.2.2.2.2.2.2.2⟩

def toResonantTransitionSpectroscopyInterpretation
    (framework : SeparatedFieldFramework T) :
    ResonantTransitionSpectroscopyInterpretation
      RamseySpectroscopyTheory RamseySpectroscopyWorld
        T.System T.State T.Field T.Frequency T.Probability T.Curve T.Quantity
          T.Regime where
  theoryUsesSpectroscopyModel := fun theory model =>
    theory = .separatedOscillatingFieldTheory ∧
      model = framework.resonantTransitionSpectroscopyModel
  spectroscopyModelRepresentsWorld := fun model world =>
    world = .potassiumSeparatedFieldApparatus ∧
      model = framework.resonantTransitionSpectroscopyModel
  theoryClaim := fun theory model claim =>
    theory = .separatedOscillatingFieldTheory ∧
      model = framework.resonantTransitionSpectroscopyModel ∧
        (framework.toResonantTransitionSpectroscopyContext
          |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .potassiumSeparatedFieldApparatus ∧
      model = framework.resonantTransitionSpectroscopyModel ∧
        (framework.toResonantTransitionSpectroscopyContext
          |>.ClaimHoldsAt model claim)

theorem ramsey_spectroscopy_model_inputs_establish_theory_model_grounding
    (framework : SeparatedFieldFramework T)
    (setup : framework.SeparatedFieldSetup) :
    framework.toResonantTransitionSpectroscopyContext
      |>.TheoryModelGroundingAt
        framework.toResonantTransitionSpectroscopyInterpretation
          .separatedOscillatingFieldTheory
          .potassiumSeparatedFieldApparatus
          framework.resonantTransitionSpectroscopyModel := by
  let shared := framework.toResonantTransitionSpectroscopyContext
  apply shared.theory_model_inputs_establish_grounding
    framework.toResonantTransitionSpectroscopyInterpretation
  · exact
      framework
        |>.separated_field_setup_realizes_shared_selected_transition_setup
          setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem complete_ramsey_result_establishes_grounded_shared_spectroscopy
    (framework : SeparatedFieldFramework T)
    (complete : framework.CompleteRamseyConclusion)
    (transitionCalculation : framework.SeparatedEvolutionCalculation)
    (mechanismCalculation : framework.ResonanceMechanismCalculation)
    (averagingCalculation : framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : framework.IntermediateIntervalAssessment)
    (lineShapeCalculation : framework.PulseStrengthAndWidthCalculation) :
    framework.toResonantTransitionSpectroscopyContext
      |>.TheoryModelGroundedResonantTransitionSpectroscopyAt
        framework.toResonantTransitionSpectroscopyInterpretation
          .separatedOscillatingFieldTheory
          .potassiumSeparatedFieldApparatus
          framework.resonantTransitionSpectroscopyModel :=
  framework.toResonantTransitionSpectroscopyContext
    |>.established_spectroscopy_and_grounding_establish_grounded_result
      framework.toResonantTransitionSpectroscopyInterpretation
        (framework
          |>.complete_ramsey_result_realizes_shared_resonant_spectroscopy
            complete transitionCalculation mechanismCalculation
              averagingCalculation intervalAssessment lineShapeCalculation)
        (framework.ramsey_spectroscopy_model_inputs_establish_theory_model_grounding
          complete.2.1.1.1.1.1.1.1.1)

theorem grounded_ramsey_spectroscopy_transfers_every_shared_claim
    (framework : SeparatedFieldFramework T)
    (grounded :
      framework.toResonantTransitionSpectroscopyContext
        |>.TheoryModelGroundedResonantTransitionSpectroscopyAt
          framework.toResonantTransitionSpectroscopyInterpretation
            .separatedOscillatingFieldTheory
            .potassiumSeparatedFieldApparatus
            framework.resonantTransitionSpectroscopyModel) :
    ∀ claim : ResonantTransitionSpectroscopyClaim,
      (framework.toResonantTransitionSpectroscopyContext.toTheoryModelContext
        framework.toResonantTransitionSpectroscopyInterpretation
        |>.theoryEntails
          (ResonantTransitionSpectroscopyContext.spectroscopyTheoryAt
            RamseySpectroscopyTheory.separatedOscillatingFieldTheory
              framework.resonantTransitionSpectroscopyModel)
          claim ()) ∧
        (framework.toResonantTransitionSpectroscopyContext.toTheoryModelContext
          framework.toResonantTransitionSpectroscopyInterpretation
          |>.trueIn
            (ResonantTransitionSpectroscopyContext.spectroscopyWorldAt
              RamseySpectroscopyWorld.potassiumSeparatedFieldApparatus
                framework.resonantTransitionSpectroscopyModel)
            claim ()) :=
  ResonantTransitionSpectroscopyContext.grounded_spectroscopy_transfers_all_claims_to_theory_and_world
      framework.toResonantTransitionSpectroscopyContext grounded

/-! ## Countermodels and protected distinctions -/

namespace Countermodels

structure PulseAreaReadout where
  beam : SourceBeamParameters
  reportedArea : Real

def PulseAreaReadout.CalibratedAt (readout : PulseAreaReadout) : Prop :=
  readout.reportedArea = readout.beam.pulseArea

noncomputable def uncalibratedSelectedPulse : PulseAreaReadout :=
  ⟨⟨Real.pi / 2, 0, 0, 1, 1, 1⟩, 3 / 5 * Real.pi⟩

theorem quoting_the_selected_area_does_not_calibrate_the_actual_pulse :
    uncalibratedSelectedPulse.beam.PhysicalParametersAt ∧
      uncalibratedSelectedPulse.reportedArea = 3 / 5 * Real.pi ∧
      uncalibratedSelectedPulse.beam.exactProbabilityAt 1 = 0 ∧
      ¬uncalibratedSelectedPulse.CalibratedAt := by
  have physical : uncalibratedSelectedPulse.beam.PhysicalParametersAt :=
    ⟨ne_of_gt (by dsimp [uncalibratedSelectedPulse]; positivity),
      by norm_num [uncalibratedSelectedPulse], by norm_num [uncalibratedSelectedPulse],
      by norm_num [uncalibratedSelectedPulse]⟩
  refine ⟨physical, rfl, ?_, ?_⟩
  · rw [uncalibratedSelectedPulse.beam.double_resonance_uses_the_physical_pulse_area
      physical rfl rfl 1 (by norm_num)]
    have actualArea : uncalibratedSelectedPulse.beam.pulseArea = Real.pi := by
      dsimp [SourceBeamParameters.pulseArea, uncalibratedSelectedPulse]
      ring
    rw [actualArea]
    norm_num
  · intro equal
    change (3 / 5 : Real) * Real.pi =
      2 * (Real.pi / 2) * 1 / 1 at equal
    linarith [Real.pi_pos]

noncomputable def calibratedSlowerPulse : SourceBeamParameters :=
  ⟨3 * Real.pi / 10, 0, 0, 1, 1, 1⟩

noncomputable def calibratedFasterPulse : SourceBeamParameters :=
  ⟨3 * Real.pi / 5, 0, 0, 1, 1, 2⟩

/-- The same selected area fixes the resonant beam response, not the
speed/separation scale needed by the reported width formula. -/
theorem equal_selected_areas_do_not_determine_the_source_width_scale :
    calibratedSlowerPulse.PhysicalParametersAt ∧ calibratedFasterPulse.PhysicalParametersAt ∧
      calibratedSlowerPulse.pulseArea = 3 / 5 * Real.pi ∧
      calibratedFasterPulse.pulseArea = 3 / 5 * Real.pi ∧
      calibratedSlowerPulse.exactAverage = calibratedFasterPulse.exactAverage ∧
      ¬equationTwentyTwoCentralHalfWidthValue calibratedSlowerPulse.mostProbableSpeed
          calibratedSlowerPulse.freeRegionLength =
        equationTwentyTwoCentralHalfWidthValue calibratedFasterPulse.mostProbableSpeed
          calibratedFasterPulse.freeRegionLength := by
  have slowerPhysical : calibratedSlowerPulse.PhysicalParametersAt :=
    ⟨ne_of_gt (by dsimp [calibratedSlowerPulse]; positivity),
      by norm_num [calibratedSlowerPulse], by norm_num [calibratedSlowerPulse],
      by norm_num [calibratedSlowerPulse]⟩
  have fasterPhysical : calibratedFasterPulse.PhysicalParametersAt :=
    ⟨ne_of_gt (by dsimp [calibratedFasterPulse]; positivity),
      by norm_num [calibratedFasterPulse], by norm_num [calibratedFasterPulse],
      by norm_num [calibratedFasterPulse]⟩
  have slowerArea : calibratedSlowerPulse.pulseArea = 3 / 5 * Real.pi := by
    dsimp [SourceBeamParameters.pulseArea, calibratedSlowerPulse]
    ring
  have fasterArea : calibratedFasterPulse.pulseArea = 3 / 5 * Real.pi := by
    dsimp [SourceBeamParameters.pulseArea, calibratedFasterPulse]
    ring
  refine ⟨slowerPhysical, fasterPhysical, slowerArea, fasterArea, ?_, ?_⟩
  · rw [calibratedSlowerPulse.double_resonance_derives_equation_nineteen slowerPhysical rfl rfl,
      calibratedFasterPulse.double_resonance_derives_equation_nineteen fasterPhysical rfl rfl,
      slowerArea, fasterArea]
  · norm_num [equationTwentyTwoCentralHalfWidthValue, calibratedSlowerPulse, calibratedFasterPulse]

/-- Actual apparatus and Table I numbers, without a collapsed Boolean model. -/
structure ReducedPotassiumTableReadout where
  separationCentimeters : Real
  interactionLengthCentimeters : Real
  mostProbableSpeedCentimetersPerSecond : Real
  theoreticalCentralKilocycles : Real
  theoreticalSubsidiaryKilocycles : Real
  theoreticalBroadKilocycles : Real
  observedCentralKilocycles : Real
  observedSubsidiaryKilocycles : Real
  observedBroadKilocycles : Real

def ReducedPotassiumTableReadout.HasOriginalApparatusAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  readout.separationCentimeters = 24 ∧
    readout.interactionLengthCentimeters = (5 : Real) / 2 ∧
      readout.mostProbableSpeedCentimetersPerSecond = 43000

def ReducedPotassiumTableReadout.HasTheoreticalTableColumnAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  readout.theoreticalCentralKilocycles = (116 : Real) / 100 ∧
    readout.theoreticalSubsidiaryKilocycles = (22 : Real) / 10 ∧
      readout.theoreticalBroadKilocycles = 24

def ReducedPotassiumTableReadout.HasObservedTableColumnAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  readout.observedCentralKilocycles = (12 : Real) / 10 ∧
    readout.observedSubsidiaryKilocycles = (23 : Real) / 10 ∧
      readout.observedBroadKilocycles = 30

def ReducedPotassiumTableReadout.HasPositiveWidthsAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  0 < readout.theoreticalCentralKilocycles ∧
    0 < readout.theoreticalSubsidiaryKilocycles ∧
      0 < readout.theoreticalBroadKilocycles ∧
        0 < readout.observedCentralKilocycles ∧
          0 < readout.observedSubsidiaryKilocycles ∧
            0 < readout.observedBroadKilocycles

def ReducedPotassiumTableReadout.HasCoarseKilocycleConsistencyAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  |((16 : Real) / 25 * readout.mostProbableSpeedCentimetersPerSecond /
        readout.separationCentimeters) / 1000 -
      readout.theoreticalCentralKilocycles| ≤ (1 : Real) / 10 ∧
    |((123 : Real) / 100 * readout.mostProbableSpeedCentimetersPerSecond /
          readout.separationCentimeters) / 1000 -
        readout.theoreticalSubsidiaryKilocycles| ≤ (1 : Real) / 10 ∧
      |((7 : Real) / 5 * readout.mostProbableSpeedCentimetersPerSecond /
            readout.interactionLengthCentimeters) / 1000 -
          readout.theoreticalBroadKilocycles| ≤ (1 : Real) / 10

/-- Compatibility name for a coarse bound, not the precision of printed digits. -/
abbrev ReducedPotassiumTableReadout.HasKilocycleDisplayPrecisionAt (readout : ReducedPotassiumTableReadout) : Prop :=
  readout.HasCoarseKilocycleConsistencyAt

def ReducedPotassiumTableReadout.CentralEntryHasHundredthRoundingBoundAt (readout : ReducedPotassiumTableReadout) : Prop :=
  |((16 : Real) / 25 * readout.mostProbableSpeedCentimetersPerSecond / readout.separationCentimeters) / 1000 -
    readout.theoreticalCentralKilocycles| ≤ (1 : Real) / 200

def ReducedPotassiumTableReadout.HasExactTheoreticalWidthEqualitiesAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  ((16 : Real) / 25 * readout.mostProbableSpeedCentimetersPerSecond /
      readout.separationCentimeters) / 1000 =
        readout.theoreticalCentralKilocycles ∧
    ((123 : Real) / 100 * readout.mostProbableSpeedCentimetersPerSecond /
        readout.separationCentimeters) / 1000 =
          readout.theoreticalSubsidiaryKilocycles ∧
      ((7 : Real) / 5 * readout.mostProbableSpeedCentimetersPerSecond /
          readout.interactionLengthCentimeters) / 1000 =
            readout.theoreticalBroadKilocycles

def ReducedPotassiumTableReadout.HasCloseNarrowWidthAgreementAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  0 < readout.observedCentralKilocycles ∧
    0 < readout.observedSubsidiaryKilocycles ∧
      |readout.observedCentralKilocycles -
          readout.theoreticalCentralKilocycles| /
        readout.observedCentralKilocycles < (1 : Real) / 20 ∧
      |readout.observedSubsidiaryKilocycles -
          readout.theoreticalSubsidiaryKilocycles| /
        readout.observedSubsidiaryKilocycles < (1 : Real) / 20

def ReducedPotassiumTableReadout.HasObservedNormalizedBroadDiscrepancyAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  0 < readout.observedBroadKilocycles ∧
    (readout.observedBroadKilocycles - readout.theoreticalBroadKilocycles) /
      readout.observedBroadKilocycles = (1 : Real) / 5

def ReducedPotassiumTableReadout.HasTheoryNormalizedTwentyPercentDiscrepancyAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  (readout.observedBroadKilocycles - readout.theoreticalBroadKilocycles) /
    readout.theoreticalBroadKilocycles = (1 : Real) / 5

def ReducedPotassiumTableReadout.HasTheoryNormalizedTwentyFivePercentDiscrepancyAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  (readout.observedBroadKilocycles - readout.theoreticalBroadKilocycles) /
    readout.theoreticalBroadKilocycles = (1 : Real) / 4

def ReducedPotassiumTableReadout.HasApproximateTwentyfoldNarrowingAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  0 < readout.observedCentralKilocycles ∧
    20 ≤ readout.observedBroadKilocycles / readout.observedCentralKilocycles ∧
      readout.observedBroadKilocycles /
        readout.observedCentralKilocycles < 30

def ReducedPotassiumTableReadout.HasExactlyTwentyfoldNarrowingAt
    (readout : ReducedPotassiumTableReadout) : Prop :=
  readout.observedBroadKilocycles / readout.observedCentralKilocycles = 20

noncomputable def originalPotassiumTableReadout :
    ReducedPotassiumTableReadout where
  separationCentimeters := 24
  interactionLengthCentimeters := (5 : Real) / 2
  mostProbableSpeedCentimetersPerSecond := 43000
  theoreticalCentralKilocycles := (116 : Real) / 100
  theoreticalSubsidiaryKilocycles := (22 : Real) / 10
  theoreticalBroadKilocycles := 24
  observedCentralKilocycles := (12 : Real) / 10
  observedSubsidiaryKilocycles := (23 : Real) / 10
  observedBroadKilocycles := 30

theorem original_potassium_apparatus_and_both_table_columns_are_realized :
    originalPotassiumTableReadout.HasOriginalApparatusAt ∧
      originalPotassiumTableReadout.HasTheoreticalTableColumnAt ∧
        originalPotassiumTableReadout.HasObservedTableColumnAt ∧
          originalPotassiumTableReadout.HasPositiveWidthsAt ∧
            originalPotassiumTableReadout.HasCoarseKilocycleConsistencyAt ∧
              originalPotassiumTableReadout.HasCloseNarrowWidthAgreementAt ∧
                originalPotassiumTableReadout.HasObservedNormalizedBroadDiscrepancyAt ∧
                  originalPotassiumTableReadout.HasApproximateTwentyfoldNarrowingAt := by
  simp [ReducedPotassiumTableReadout.HasOriginalApparatusAt,
    ReducedPotassiumTableReadout.HasTheoreticalTableColumnAt,
    ReducedPotassiumTableReadout.HasObservedTableColumnAt,
    ReducedPotassiumTableReadout.HasPositiveWidthsAt,
    ReducedPotassiumTableReadout.HasCoarseKilocycleConsistencyAt,
    ReducedPotassiumTableReadout.HasCloseNarrowWidthAgreementAt,
    ReducedPotassiumTableReadout.HasObservedNormalizedBroadDiscrepancyAt,
    ReducedPotassiumTableReadout.HasApproximateTwentyfoldNarrowingAt,
    originalPotassiumTableReadout]
  norm_num

theorem rounded_table_one_widths_do_not_supply_exact_theoretical_equalities :
    originalPotassiumTableReadout.HasOriginalApparatusAt ∧
      originalPotassiumTableReadout.HasTheoreticalTableColumnAt ∧
        originalPotassiumTableReadout.HasCoarseKilocycleConsistencyAt ∧
          ¬originalPotassiumTableReadout.HasExactTheoreticalWidthEqualitiesAt := by
  simp [ReducedPotassiumTableReadout.HasOriginalApparatusAt,
    ReducedPotassiumTableReadout.HasTheoreticalTableColumnAt,
    ReducedPotassiumTableReadout.HasCoarseKilocycleConsistencyAt,
    ReducedPotassiumTableReadout.HasExactTheoreticalWidthEqualitiesAt,
    originalPotassiumTableReadout]
  norm_num

set_option backward.isDefEq.respectTransparency false in
theorem the_original_table_coarse_bound_does_not_certify_decimal_rounding :
    originalPotassiumTableReadout.HasOriginalApparatusAt ∧
    originalPotassiumTableReadout.HasTheoreticalTableColumnAt ∧
    originalPotassiumTableReadout.HasCoarseKilocycleConsistencyAt ∧
    ¬originalPotassiumTableReadout.CentralEntryHasHundredthRoundingBoundAt := by
  norm_num [originalPotassiumTableReadout, ReducedPotassiumTableReadout.HasOriginalApparatusAt,
    ReducedPotassiumTableReadout.HasTheoreticalTableColumnAt, ReducedPotassiumTableReadout.HasCoarseKilocycleConsistencyAt,
    ReducedPotassiumTableReadout.CentralEntryHasHundredthRoundingBoundAt]

noncomputable def narrowAgreementWithoutReportedBroadWidth :
    ReducedPotassiumTableReadout where
  separationCentimeters := 24
  interactionLengthCentimeters := (5 : Real) / 2
  mostProbableSpeedCentimetersPerSecond := 43000
  theoreticalCentralKilocycles := (116 : Real) / 100
  theoreticalSubsidiaryKilocycles := (22 : Real) / 10
  theoreticalBroadKilocycles := 24
  observedCentralKilocycles := (12 : Real) / 10
  observedSubsidiaryKilocycles := (23 : Real) / 10
  observedBroadKilocycles := 24

theorem close_narrow_width_agreement_does_not_supply_reported_broad_width :
    narrowAgreementWithoutReportedBroadWidth.HasOriginalApparatusAt ∧
      narrowAgreementWithoutReportedBroadWidth.HasTheoreticalTableColumnAt ∧
        narrowAgreementWithoutReportedBroadWidth.HasCloseNarrowWidthAgreementAt ∧
          ¬narrowAgreementWithoutReportedBroadWidth.HasObservedTableColumnAt := by
  norm_num [ReducedPotassiumTableReadout.HasOriginalApparatusAt,
    ReducedPotassiumTableReadout.HasTheoreticalTableColumnAt,
    ReducedPotassiumTableReadout.HasCloseNarrowWidthAgreementAt,
    ReducedPotassiumTableReadout.HasObservedTableColumnAt,
    narrowAgreementWithoutReportedBroadWidth]

noncomputable def originalColumnsWithWrongApparatus :
    ReducedPotassiumTableReadout :=
  { originalPotassiumTableReadout with separationCentimeters := 12 }

theorem table_one_width_columns_do_not_supply_original_apparatus :
    originalColumnsWithWrongApparatus.HasTheoreticalTableColumnAt ∧
      originalColumnsWithWrongApparatus.HasObservedTableColumnAt ∧
        ¬originalColumnsWithWrongApparatus.HasOriginalApparatusAt ∧
          ¬originalColumnsWithWrongApparatus.HasCoarseKilocycleConsistencyAt := by
  simp [ReducedPotassiumTableReadout.HasTheoreticalTableColumnAt,
    ReducedPotassiumTableReadout.HasObservedTableColumnAt,
    ReducedPotassiumTableReadout.HasOriginalApparatusAt,
    ReducedPotassiumTableReadout.HasCoarseKilocycleConsistencyAt,
    originalColumnsWithWrongApparatus, originalPotassiumTableReadout]
  norm_num

noncomputable def cyclesMisidentifiedAsKilocycles :
    ReducedPotassiumTableReadout where
  separationCentimeters := 24
  interactionLengthCentimeters := (5 : Real) / 2
  mostProbableSpeedCentimetersPerSecond := 43000
  theoreticalCentralKilocycles := 1160
  theoreticalSubsidiaryKilocycles := 2200
  theoreticalBroadKilocycles := 24000
  observedCentralKilocycles := 1200
  observedSubsidiaryKilocycles := 2300
  observedBroadKilocycles := 30000

theorem positive_cycle_values_do_not_supply_kilocycle_table_or_conversion :
    cyclesMisidentifiedAsKilocycles.HasOriginalApparatusAt ∧
      cyclesMisidentifiedAsKilocycles.HasPositiveWidthsAt ∧
        cyclesMisidentifiedAsKilocycles.HasApproximateTwentyfoldNarrowingAt ∧
          ¬cyclesMisidentifiedAsKilocycles.HasTheoreticalTableColumnAt ∧
            ¬cyclesMisidentifiedAsKilocycles.HasObservedTableColumnAt ∧
              ¬cyclesMisidentifiedAsKilocycles.HasCoarseKilocycleConsistencyAt := by
  simp [ReducedPotassiumTableReadout.HasOriginalApparatusAt,
    ReducedPotassiumTableReadout.HasPositiveWidthsAt,
    ReducedPotassiumTableReadout.HasApproximateTwentyfoldNarrowingAt,
    ReducedPotassiumTableReadout.HasTheoreticalTableColumnAt,
    ReducedPotassiumTableReadout.HasObservedTableColumnAt,
    ReducedPotassiumTableReadout.HasCoarseKilocycleConsistencyAt,
    cyclesMisidentifiedAsKilocycles]
  norm_num

theorem observed_twenty_percent_is_not_theory_normalized_twenty_percent :
    originalPotassiumTableReadout.HasObservedNormalizedBroadDiscrepancyAt ∧
      originalPotassiumTableReadout.HasTheoryNormalizedTwentyFivePercentDiscrepancyAt ∧
        ¬originalPotassiumTableReadout.HasTheoryNormalizedTwentyPercentDiscrepancyAt := by
  simp [ReducedPotassiumTableReadout.HasObservedNormalizedBroadDiscrepancyAt,
    ReducedPotassiumTableReadout.HasTheoryNormalizedTwentyFivePercentDiscrepancyAt,
    ReducedPotassiumTableReadout.HasTheoryNormalizedTwentyPercentDiscrepancyAt,
    originalPotassiumTableReadout]
  norm_num

theorem approximately_twentyfold_table_gain_is_twenty_five_not_twenty :
    originalPotassiumTableReadout.HasObservedTableColumnAt ∧
      originalPotassiumTableReadout.HasApproximateTwentyfoldNarrowingAt ∧
        originalPotassiumTableReadout.observedBroadKilocycles /
            originalPotassiumTableReadout.observedCentralKilocycles =
              (25 : Real) ∧
          ¬originalPotassiumTableReadout.HasExactlyTwentyfoldNarrowingAt := by
  simp [ReducedPotassiumTableReadout.HasObservedTableColumnAt,
    ReducedPotassiumTableReadout.HasApproximateTwentyfoldNarrowingAt,
    ReducedPotassiumTableReadout.HasExactlyTwentyfoldNarrowingAt,
    originalPotassiumTableReadout]
  norm_num

/-- Numeric free-flight data separate one full-cycle false resonance from
genuine frequency equality and all-speed phase alignment. -/
structure FreeEvolutionPhaseAliasReadout where
  meanTransitionFrequencyValue : Real
  driveFrequencyValue : Real
  freeRegionLengthValue : Real
  selectedVelocityValue : Real
  comparisonVelocityValue : Real

noncomputable def FreeEvolutionPhaseAliasReadout.relativePhaseAt
    (readout : FreeEvolutionPhaseAliasReadout) (velocity : Real) : Real :=
  (readout.meanTransitionFrequencyValue - readout.driveFrequencyValue) *
    readout.freeRegionLengthValue / velocity

def FreeEvolutionPhaseAliasReadout.HasExactFrequencyResonanceAt
    (readout : FreeEvolutionPhaseAliasReadout) : Prop :=
  readout.driveFrequencyValue = readout.meanTransitionFrequencyValue

def FreeEvolutionPhaseAliasReadout.HasSelectedFullCycleAliasAt
    (readout : FreeEvolutionPhaseAliasReadout) : Prop :=
  0 < readout.freeRegionLengthValue ∧
    0 < readout.selectedVelocityValue ∧
      readout.driveFrequencyValue ≠ readout.meanTransitionFrequencyValue ∧
        readout.relativePhaseAt readout.selectedVelocityValue = 2 * Real.pi

def FreeEvolutionPhaseAliasReadout.HasVelocityIndependentFullCycleAliasAt
    (readout : FreeEvolutionPhaseAliasReadout) : Prop :=
  ∀ velocity : Real, 0 < velocity ->
    readout.relativePhaseAt velocity = 2 * Real.pi

noncomputable def offResonantSingleVelocityFullCycle :
    FreeEvolutionPhaseAliasReadout where
  meanTransitionFrequencyValue := 2 * Real.pi
  driveFrequencyValue := 0
  freeRegionLengthValue := 1
  selectedVelocityValue := 1
  comparisonVelocityValue := 2

theorem single_velocity_full_cycle_is_neither_exact_nor_velocity_independent :
    offResonantSingleVelocityFullCycle.HasSelectedFullCycleAliasAt ∧
      0 < offResonantSingleVelocityFullCycle.comparisonVelocityValue ∧
        offResonantSingleVelocityFullCycle.relativePhaseAt
            offResonantSingleVelocityFullCycle.comparisonVelocityValue =
          Real.pi ∧
          ¬offResonantSingleVelocityFullCycle.HasExactFrequencyResonanceAt ∧
            ¬(FreeEvolutionPhaseAliasReadout.HasVelocityIndependentFullCycleAliasAt
              offResonantSingleVelocityFullCycle) := by
  constructor
  · dsimp [FreeEvolutionPhaseAliasReadout.HasSelectedFullCycleAliasAt,
      FreeEvolutionPhaseAliasReadout.relativePhaseAt,
      offResonantSingleVelocityFullCycle]
    constructor
    · norm_num
    constructor
    · norm_num
    constructor
    · nlinarith [Real.pi_pos]
    · ring
  constructor
  · norm_num [offResonantSingleVelocityFullCycle]
  constructor
  · dsimp [FreeEvolutionPhaseAliasReadout.relativePhaseAt,
      offResonantSingleVelocityFullCycle]
    ring
  constructor
  · dsimp [FreeEvolutionPhaseAliasReadout.HasExactFrequencyResonanceAt,
      offResonantSingleVelocityFullCycle]
    nlinarith [Real.pi_pos]
  · intro everyVelocity
    have comparison := everyVelocity 2 (by norm_num)
    dsimp [FreeEvolutionPhaseAliasReadout.relativePhaseAt,
      offResonantSingleVelocityFullCycle] at comparison
    nlinarith [Real.pi_pos]

/-- The ordered beam positions do not themselves calculate pulse dependence. -/
inductive PulseRegion where
  | first
  | intermediate
  | second
deriving DecidableEq

def orderedPulseAndReadoutWithoutEvolution :
    ResponseCausalityContext Unit Unit Unit Unit PulseRegion Unit where
  notLaterThan := fun sourceRegion responseRegion =>
    sourceRegion = .first /\ responseRegion = .second
  stimulusPresentAt := fun _ _ _ sourceRegion _ => sourceRegion = .first
  responsePresentAt := fun _ _ responseRegion _ => responseRegion = .second
  responseDependsOnAt := fun _ _ _ _ _ _ _ => False
  responseKernelSupportsAt := fun _ _ _ _ => False

/--
An ordered first pulse and a final transition readout do not establish a
response relation without the source's successive-evolution calculation.
-/
theorem ordered_pulse_and_readout_without_evolution_do_not_establish_dependence :
    (exists sourceRegion responseRegion,
      orderedPulseAndReadoutWithoutEvolution.stimulusPresentAt
          () () () sourceRegion () /\
        orderedPulseAndReadoutWithoutEvolution.responsePresentAt
            () () responseRegion () /\
          orderedPulseAndReadoutWithoutEvolution.notLaterThan
            sourceRegion responseRegion) /\
      Not (orderedPulseAndReadoutWithoutEvolution
        |>.ResponseDependenceWitnessAt () () () () ()) /\
        Not (orderedPulseAndReadoutWithoutEvolution
          |>.RetardedResponseAt () () () () ()) := by
  constructor
  · exact ⟨.first, .second, rfl, rfl, ⟨rfl, rfl⟩⟩
  constructor
  · intro witness
    rcases witness with
      ⟨_sourceRegion, _responseRegion, _stimulus, _response, dependence⟩
    exact dependence
  · intro retarded
    rcases retarded.2 with
      ⟨_sourceRegion, _responseRegion, _stimulus, _response, dependence⟩
    exact dependence

structure ReducedRamseyTransitionReadout where
  oscillatingCouplingValue : Real
  sineMixingValue : Real
  cosineMixingValue : Real
  pulsePhaseValue : Real
  freePhaseValue : Real
  transitionProbabilityValue : Real

def namedTransitionProbabilityWithoutEquationTwelve
    (readout : ReducedRamseyTransitionReadout) : Prop :=
  readout.oscillatingCouplingValue ≠ 0 /\
    0 ≤ readout.transitionProbabilityValue /\
      readout.transitionProbabilityValue ≤ 1 /\
        readout.sineMixingValue ^ 2 + readout.cosineMixingValue ^ 2 = 1

def wrongNamedTransitionProbability : ReducedRamseyTransitionReadout where
  oscillatingCouplingValue := 1
  sineMixingValue := 0
  cosineMixingValue := 1
  pulsePhaseValue := 0
  freePhaseValue := 0
  transitionProbabilityValue := 1

/-- A named transition-probability output does not determine Ramsey's
equation-(12) value. The finite witness keeps the label while choosing data
whose explicit pulse/free/pulse expression is zero rather than one. -/
theorem named_transition_probability_does_not_supply_equation_twelve_formula :
    namedTransitionProbabilityWithoutEquationTwelve
        wrongNamedTransitionProbability /\
      Not (wrongNamedTransitionProbability.transitionProbabilityValue =
        equationTwelveProbabilityValue
          wrongNamedTransitionProbability.sineMixingValue
          wrongNamedTransitionProbability.cosineMixingValue
          wrongNamedTransitionProbability.pulsePhaseValue
          wrongNamedTransitionProbability.freePhaseValue) := by
  constructor
  · norm_num [namedTransitionProbabilityWithoutEquationTwelve,
      wrongNamedTransitionProbability]
  · norm_num [equationTwelveProbabilityValue,
      wrongNamedTransitionProbability]

noncomputable def unnormalizedMixingWithSuperunitTransition :
    ReducedRamseyTransitionReadout where
  oscillatingCouplingValue := 1
  sineMixingValue := 1
  cosineMixingValue := 2
  pulsePhaseValue := Real.pi / 2
  freePhaseValue := Real.pi / 2
  transitionProbabilityValue := 16

theorem equation_twelve_without_normalized_mixing_can_exceed_probability_one :
    unnormalizedMixingWithSuperunitTransition.transitionProbabilityValue =
        equationTwelveProbabilityValue
          unnormalizedMixingWithSuperunitTransition.sineMixingValue
          unnormalizedMixingWithSuperunitTransition.cosineMixingValue
          unnormalizedMixingWithSuperunitTransition.pulsePhaseValue
          unnormalizedMixingWithSuperunitTransition.freePhaseValue ∧
      1 < unnormalizedMixingWithSuperunitTransition.transitionProbabilityValue ∧
        ¬(unnormalizedMixingWithSuperunitTransition.sineMixingValue ^ 2 +
          unnormalizedMixingWithSuperunitTransition.cosineMixingValue ^ 2 = 1) := by
  norm_num [unnormalizedMixingWithSuperunitTransition,
    equationTwelveProbabilityValue, Real.sin_pi_div_two, Real.cos_pi_div_two]

structure ReducedRamseyLineWidthReadout where
  mostProbableSpeedValue : Real
  separationLengthValue : Real
  centralHalfWidthValue : Real

def namedLineWidthCalculationWithoutEquationTwentyTwo
    (readout : ReducedRamseyLineWidthReadout) : Prop :=
  0 < readout.mostProbableSpeedValue /\
    0 < readout.separationLengthValue /\
      0 < readout.centralHalfWidthValue

def wrongNamedLineWidth : ReducedRamseyLineWidthReadout where
  mostProbableSpeedValue := 1
  separationLengthValue := 1
  centralHalfWidthValue := 1

/--
A positive speed, separation length, and central width do not determine
Ramsey's printed equation-(22) coefficient. The finite witness assigns unit
width where the source formula gives `0.64`.
-/
theorem named_line_width_calculation_does_not_supply_equation_twenty_two_formula :
    namedLineWidthCalculationWithoutEquationTwentyTwo wrongNamedLineWidth /\
      Not (wrongNamedLineWidth.centralHalfWidthValue =
        equationTwentyTwoCentralHalfWidthValue
          wrongNamedLineWidth.mostProbableSpeedValue
          wrongNamedLineWidth.separationLengthValue) := by
  constructor
  · norm_num [namedLineWidthCalculationWithoutEquationTwentyTwo,
      wrongNamedLineWidth]
  · norm_num [equationTwentyTwoCentralHalfWidthValue, wrongNamedLineWidth]

structure ReducedRamseyTransitTimeReadout where
  pulseRegionLengthValue : Real
  freeRegionLengthValue : Real
  selectedVelocityValue : Real
  pulseTransitTimeValue : Real
  freeTransitTimeValue : Real
  minimumBeamVelocityValue : Real
  maximumBeamVelocityValue : Real

def selectedVelocityTransitTimeEstablished
    (readout : ReducedRamseyTransitTimeReadout) : Prop :=
  0 < readout.pulseRegionLengthValue /\
    0 < readout.freeRegionLengthValue /\
      0 < readout.selectedVelocityValue /\
        readout.pulseTransitTimeValue =
            readout.pulseRegionLengthValue / readout.selectedVelocityValue /\
          readout.freeTransitTimeValue =
            readout.freeRegionLengthValue / readout.selectedVelocityValue

def beamDistributionTransitVariationEstablished
    (readout : ReducedRamseyTransitTimeReadout) : Prop :=
  0 < readout.minimumBeamVelocityValue /\
    readout.minimumBeamVelocityValue < readout.maximumBeamVelocityValue

noncomputable def selectedTransitTimeWithoutBeamVariation :
    ReducedRamseyTransitTimeReadout where
  pulseRegionLengthValue := 1
  freeRegionLengthValue := 2
  selectedVelocityValue := 1
  pulseTransitTimeValue := 1
  freeTransitTimeValue := 2
  minimumBeamVelocityValue := 1
  maximumBeamVelocityValue := 1

theorem selected_velocity_transit_time_does_not_supply_beam_distribution_dependence :
    selectedVelocityTransitTimeEstablished
        selectedTransitTimeWithoutBeamVariation /\
      Not (beamDistributionTransitVariationEstablished
        selectedTransitTimeWithoutBeamVariation) := by
  norm_num [selectedVelocityTransitTimeEstablished,
    beamDistributionTransitVariationEstablished,
    selectedTransitTimeWithoutBeamVariation]

theorem matched_fields_do_not_supply_free_phase_calculation
    (framework : SeparatedFieldFramework T)
    (matched : framework.oscillatingFieldsMatchedAt
      framework.firstOscillatingField framework.secondOscillatingField
        framework.oscillatorFrequency framework.molecularBeam
          framework.selectedRegime)
    (missingPhase : ¬framework.freeRelativePhaseCalculatedAt
      framework.fixedField framework.intermediateRegion
        framework.freeEvolutionDuration framework.lowerState
          framework.upperState framework.molecularBeam
            framework.selectedRegime) :
    framework.oscillatingFieldsMatchedAt
        framework.firstOscillatingField framework.secondOscillatingField
          framework.oscillatorFrequency framework.molecularBeam
            framework.selectedRegime /\
      ¬framework.freeRelativePhaseCalculatedAt
        framework.fixedField framework.intermediateRegion
          framework.freeEvolutionDuration framework.lowerState
            framework.upperState framework.molecularBeam
              framework.selectedRegime :=
  ⟨matched, missingPhase⟩

theorem generic_transition_does_not_supply_spin_half_specialization
    (framework : SeparatedFieldFramework T)
    (transition : framework.probabilityRepresentsTransitionAt
      framework.singleVelocityProbability framework.lowerState
        framework.upperState framework.molecularBeam framework.selectedVelocity
          framework.selectedRegime)
    (missingSpecialization :
      ¬framework.spinHalfMagneticMomentSpecializationCalculatedAt
        framework.singleVelocityProbability framework.spinHalfMoment
          framework.fixedField framework.firstOscillatingField
            framework.molecularBeam framework.selectedRegime) :
    framework.probabilityRepresentsTransitionAt
        framework.singleVelocityProbability framework.lowerState
          framework.upperState framework.molecularBeam
            framework.selectedVelocity framework.selectedRegime /\
      ¬framework.spinHalfMagneticMomentSpecializationCalculatedAt
        framework.singleVelocityProbability framework.spinHalfMoment
          framework.fixedField framework.firstOscillatingField
            framework.molecularBeam framework.selectedRegime :=
  ⟨transition, missingSpecialization⟩

theorem spin_half_specialization_does_not_supply_majorana_extension
    (framework : SeparatedFieldFramework T)
    (spinHalf : framework.spinHalfMagneticMomentSpecializationCalculatedAt
      framework.singleVelocityProbability framework.spinHalfMoment
        framework.fixedField framework.firstOscillatingField
          framework.molecularBeam framework.selectedRegime)
    (missingMajorana : ¬framework.majoranaFormulaAppliesToHigherSpinAt
      framework.spinHalfMoment framework.higherSpinMoment
        framework.molecularBeam framework.selectedRegime) :
    framework.spinHalfMagneticMomentSpecializationCalculatedAt
        framework.singleVelocityProbability framework.spinHalfMoment
          framework.fixedField framework.firstOscillatingField
            framework.molecularBeam framework.selectedRegime /\
      ¬framework.majoranaFormulaAppliesToHigherSpinAt
        framework.spinHalfMoment framework.higherSpinMoment
          framework.molecularBeam framework.selectedRegime :=
  ⟨spinHalf, missingMajorana⟩

theorem single_velocity_probability_does_not_supply_beam_average
    (framework : SeparatedFieldFramework T)
    (single : framework.probabilityRepresentsTransitionAt
      framework.singleVelocityProbability framework.lowerState
        framework.upperState framework.molecularBeam framework.selectedVelocity
          framework.selectedRegime)
    (missingAverage : ¬framework.velocityAverageCalculatedAt
      framework.singleVelocityProbability framework.beamVelocityDistribution
        framework.averagedTransitionProbability framework.molecularBeam
          framework.selectedRegime) :
    framework.probabilityRepresentsTransitionAt
        framework.singleVelocityProbability framework.lowerState
          framework.upperState framework.molecularBeam
            framework.selectedVelocity framework.selectedRegime /\
      ¬framework.velocityAverageCalculatedAt
        framework.singleVelocityProbability framework.beamVelocityDistribution
          framework.averagedTransitionProbability framework.molecularBeam
            framework.selectedRegime :=
  ⟨single, missingAverage⟩

theorem exact_resonance_reinforcement_does_not_supply_velocity_average
    (framework : SeparatedFieldFramework T)
    (exact : framework.exactResonanceAt
      framework.oscillatorFrequency framework.meanTransitionFrequency
        framework.selectedRegime)
    (reinforcement : framework.exactResonanceFieldsReinforceAt
      framework.firstOscillatingField framework.secondOscillatingField
        framework.molecularBeam framework.selectedRegime)
    (missingAverage : ¬framework.velocityAverageCalculatedAt
      framework.singleVelocityProbability framework.beamVelocityDistribution
        framework.averagedTransitionProbability framework.molecularBeam
          framework.selectedRegime) :
    framework.exactResonanceAt
        framework.oscillatorFrequency framework.meanTransitionFrequency
          framework.selectedRegime /\
      framework.exactResonanceFieldsReinforceAt
          framework.firstOscillatingField framework.secondOscillatingField
            framework.molecularBeam framework.selectedRegime /\
        ¬framework.velocityAverageCalculatedAt
          framework.singleVelocityProbability
            framework.beamVelocityDistribution
              framework.averagedTransitionProbability
                framework.molecularBeam framework.selectedRegime :=
  ⟨exact, reinforcement, missingAverage⟩

theorem near_and_far_approximations_do_not_calculate_intermediate_interval
    (framework : SeparatedFieldFramework T)
    (near : framework.nearResonanceApproximationCalculatedAt
      framework.averagedTransitionProbability framework.oscillatorFrequency
        framework.molecularBeam framework.selectedRegime)
    (far : framework.farFromResonanceApproximationCalculatedAt
      framework.averagedTransitionProbability framework.oscillatorFrequency
        framework.molecularBeam framework.selectedRegime)
    (notCalculated :
      ¬framework.intermediateFrequencyIntervalCalculatedAt
        framework.separatedFieldCurve framework.molecularBeam
          framework.selectedRegime) :
    framework.nearResonanceApproximationCalculatedAt
        framework.averagedTransitionProbability framework.oscillatorFrequency
          framework.molecularBeam framework.selectedRegime /\
      framework.farFromResonanceApproximationCalculatedAt
          framework.averagedTransitionProbability framework.oscillatorFrequency
            framework.molecularBeam framework.selectedRegime /\
        ¬framework.intermediateFrequencyIntervalCalculatedAt
          framework.separatedFieldCurve framework.molecularBeam
            framework.selectedRegime :=
  ⟨near, far, notCalculated⟩

theorem beam_average_does_not_supply_pulse_strength_optimization
    (framework : SeparatedFieldFramework T)
    (average : framework.velocityAverageCalculatedAt
      framework.singleVelocityProbability framework.beamVelocityDistribution
        framework.averagedTransitionProbability framework.molecularBeam
          framework.selectedRegime)
    (missingOptimization :
      ¬framework.selectedStrengthHasNumericallyOptimizedResponseAt
        framework.selectedPulseStrength framework.separatedFieldCurve
          framework.molecularBeam framework.selectedRegime) :
    framework.velocityAverageCalculatedAt
        framework.singleVelocityProbability framework.beamVelocityDistribution
          framework.averagedTransitionProbability framework.molecularBeam
            framework.selectedRegime /\
      ¬framework.selectedStrengthHasNumericallyOptimizedResponseAt
        framework.selectedPulseStrength framework.separatedFieldCurve
          framework.molecularBeam framework.selectedRegime :=
  ⟨average, missingOptimization⟩

theorem calculated_line_widths_do_not_supply_observed_widths
    (framework : SeparatedFieldFramework T)
    (calculated : framework.resonanceWidthsCalculatedAt
      framework.separatedFieldCurve framework.centralHalfWidth
        framework.subsidiarySpacing framework.broadBackgroundWidth
          framework.molecularBeam framework.selectedRegime)
    (missingObservation : ¬framework.observedWidthsReportedAt
      framework.potassiumObservation framework.observedCentralWidth
        framework.observedSubsidiarySpacing framework.observedBroadWidth
          framework.selectedRegime) :
    framework.resonanceWidthsCalculatedAt
        framework.separatedFieldCurve framework.centralHalfWidth
          framework.subsidiarySpacing framework.broadBackgroundWidth
            framework.molecularBeam framework.selectedRegime /\
      ¬framework.observedWidthsReportedAt
        framework.potassiumObservation framework.observedCentralWidth
          framework.observedSubsidiarySpacing framework.observedBroadWidth
            framework.selectedRegime :=
  ⟨calculated, missingObservation⟩

theorem absent_oscillating_drive_is_compatible_with_fixed_field_evolution
    (framework : SeparatedFieldFramework T)
    (noDrive : framework.oscillatingDriveAbsentInAt
      framework.intermediateRegion framework.molecularBeam
        framework.selectedRegime)
    (fixedPresent : framework.fixedFieldPresentInAt
      framework.fixedField framework.intermediateRegion
        framework.molecularBeam framework.selectedRegime) :
    framework.oscillatingDriveAbsentInAt
        framework.intermediateRegion framework.molecularBeam
          framework.selectedRegime /\
      framework.fixedFieldPresentInAt
        framework.fixedField framework.intermediateRegion
          framework.molecularBeam framework.selectedRegime :=
  ⟨noDrive, fixedPresent⟩

theorem longitudinal_averaging_does_not_remove_transverse_requirement
    (framework : SeparatedFieldFramework T)
    (longitudinal :
      framework.longitudinalVariationPreservesSharpnessAt
        framework.fixedField framework.intermediateRegion
          framework.separatedFieldCurve framework.molecularBeam
            framework.selectedRegime)
    (transverseRequired : framework.transverseFieldUniformityStillRequiredAt
      framework.fixedField framework.molecularBeam framework.selectedRegime) :
    framework.longitudinalVariationPreservesSharpnessAt
        framework.fixedField framework.intermediateRegion
          framework.separatedFieldCurve framework.molecularBeam
            framework.selectedRegime /\
      framework.transverseFieldUniformityStillRequiredAt
        framework.fixedField framework.molecularBeam framework.selectedRegime :=
  ⟨longitudinal, transverseRequired⟩

theorem qualitative_agreement_does_not_establish_discrepancy_cause
    (framework : SeparatedFieldFramework T)
    (agreement : framework.qualitativeCurveAgreementAt
      framework.potassiumObservation framework.separatedFieldCurve
        framework.selectedRegime)
    (notCause : ¬framework.localFieldVariationEstablishedAsCauseAt
      framework.potassiumObservation framework.selectedRegime) :
    framework.qualitativeCurveAgreementAt
        framework.potassiumObservation framework.separatedFieldCurve
          framework.selectedRegime /\
      ¬framework.localFieldVariationEstablishedAsCauseAt
        framework.potassiumObservation framework.selectedRegime :=
  ⟨agreement, notCause⟩

theorem broad_width_discrepancy_does_not_supply_resonance_offset_explanation
    (framework : SeparatedFieldFramework T)
    (discrepancy : framework.broadWidthHasReportedDiscrepancyAt
      framework.broadBackgroundWidth framework.observedBroadWidth
        framework.selectedRegime)
    (notOffsetExplanation :
      ¬framework.intermediateVersusWireMeanFieldDifferenceProbablyAccountsForOffsetAt
        framework.fixedField framework.intermediateRegion
          framework.firstInteractionRegion framework.secondInteractionRegion
            framework.potassiumObservation framework.selectedRegime) :
    framework.broadWidthHasReportedDiscrepancyAt
        framework.broadBackgroundWidth framework.observedBroadWidth
          framework.selectedRegime /\
      ¬framework.intermediateVersusWireMeanFieldDifferenceProbablyAccountsForOffsetAt
        framework.fixedField framework.intermediateRegion
          framework.firstInteractionRegion framework.secondInteractionRegion
            framework.potassiumObservation framework.selectedRegime :=
  ⟨discrepancy, notOffsetExplanation⟩

theorem experiment_specific_narrowing_does_not_establish_universal_gain
    (framework : SeparatedFieldFramework T)
    (specific : framework.experimentSpecificTwentyfoldNarrowingAt
      framework.separatedFieldCurve framework.conventionalCurve
        framework.potassiumObservation framework.selectedRegime)
    (notUniversal :
      ¬framework.universalTwentyfoldPrecisionGainEstablishedAt
        framework.selectedRegime) :
    framework.experimentSpecificTwentyfoldNarrowingAt
        framework.separatedFieldCurve framework.conventionalCurve
          framework.potassiumObservation framework.selectedRegime /\
      ¬framework.universalTwentyfoldPrecisionGainEstablishedAt
        framework.selectedRegime :=
  ⟨specific, notUniversal⟩

theorem no_drive_spectroscopy_does_not_complete_neutron_application
    (framework : SeparatedFieldFramework T)
    (noDriveSpectroscopy : framework.noDriveRegionSpectroscopyPossibleAt
      framework.intermediateMeanSplitting framework.intermediateRegion
        framework.molecularBeam framework.selectedRegime)
    (notCompleted :
      ¬framework.neutronInMagnetizedIronApplicationCompletedAt
        framework.selectedRegime) :
    framework.noDriveRegionSpectroscopyPossibleAt
        framework.intermediateMeanSplitting framework.intermediateRegion
          framework.molecularBeam framework.selectedRegime /\
      ¬framework.neutronInMagnetizedIronApplicationCompletedAt
        framework.selectedRegime :=
  ⟨noDriveSpectroscopy, notCompleted⟩

end Countermodels

end SeparatedFieldFramework

end PhysicsLogic.Papers.Ramsey1950
