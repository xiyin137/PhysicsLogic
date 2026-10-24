import PhysicsLogic.Framework.ReciprocalTransport
import PhysicsLogic.Papers.Casimir1945.HeatCurrent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic

/-!
# Formal Logic of Casimir 1945

Casimir sharpens Onsager's argument by separating equilibrium fluctuation
statistics, microscopic time-reversal parity, a genuinely additional
macroscopic regression hypothesis, and the coefficient calculation that
produces reciprocal transport.  He then tests the logic on thermomolecular
pressure, anisotropic heat conduction, electrical four-poles, and magnetic
Hall response.

The entropy expansion, covariance calculation, transport calculations,
Fourier analysis, and continuum tensor arguments remain explicit paper-local
hypotheses.  Lean checks the deductions from their exact logical outputs.
A source-sensitive shared adapter retains Casimir's parity, field-reversal,
and independent-regression derivation rather than only its reciprocal output.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.Casimir1945

open PhysicsLogic.Framework.ReciprocalTransport

universe u

structure CasimirTypes where
  Sample : Type u
  sampleMeasurable : MeasurableSpace Sample
  Description : Type u
  State : Type u
  Process : Type u
  Variable : Type u
  Field : Type u
  Time : Type u
  Distribution : Type u
  Correlation : Type u
  Coefficient : Type u
  FourPole : Type u
  Tensor : Type u
  Current : Type u
  Convention : Type u

attribute [instance] CasimirTypes.sampleMeasurable

inductive CasimirTransportTheory where
  | microscopicReversibilityTransportTheory

inductive CasimirTransportWorld where
  | selectedInsulatedEquilibriumSystem

/-- The paper-local route producing Casimir's selected reciprocal relation. -/
inductive CasimirReciprocalTransportDerivation where
  | parityFieldReversalIndependentRegressionAndCoefficientIdentification
deriving DecidableEq, Repr

/-- Source-valued equilibrium fluctuations and independently scoped regression. -/
structure EquilibriumGaussianRegressionReadout where
  boltzmannConstantValue : Real
  firstEntropyCurvatureValue : Real
  secondEntropyCurvatureValue : Real
  firstFluctuationValue : Real
  secondFluctuationValue : Real
  entropyDeviationValue : Real
  relativeEquilibriumProbabilityValue : Real
  firstConjugateValue : Real
  secondConjugateValue : Real
  firstFluctuationCovarianceValue : Real
  secondFluctuationCovarianceValue : Real
  crossFluctuationCovarianceValue : Real
  firstConjugateCovarianceValue : Real
  secondConjugateCovarianceValue : Real
  microscopicLagValue : Real
  observationIntervalValue : Real
  macroscopicRelaxationTimeValue : Real
  instantaneousAverageDerivativeValue : Real
  finiteTimeAverageDisplacementValue : Real
  coarseRegressionDerivativeValue : Real

namespace EquilibriumGaussianRegressionReadout

def RetainsPrintedQuadraticEntropyGaussianAndConjugateCovariance
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  0 < readout.boltzmannConstantValue /\
    0 < readout.firstEntropyCurvatureValue /\
      0 < readout.secondEntropyCurvatureValue /\
        readout.entropyDeviationValue =
            -(1 / 2 : Real) *
              (readout.firstEntropyCurvatureValue *
                  readout.firstFluctuationValue ^ 2 +
                readout.secondEntropyCurvatureValue *
                  readout.secondFluctuationValue ^ 2) /\
          readout.relativeEquilibriumProbabilityValue =
              Real.exp
                (readout.entropyDeviationValue /
                  readout.boltzmannConstantValue) /\
            readout.firstConjugateValue =
                readout.firstEntropyCurvatureValue *
                  readout.firstFluctuationValue /\
              readout.secondConjugateValue =
                  readout.secondEntropyCurvatureValue *
                    readout.secondFluctuationValue /\
                readout.firstFluctuationCovarianceValue =
                    readout.boltzmannConstantValue /
                      readout.firstEntropyCurvatureValue /\
                  readout.secondFluctuationCovarianceValue =
                      readout.boltzmannConstantValue /
                        readout.secondEntropyCurvatureValue /\
                    readout.crossFluctuationCovarianceValue = 0 /\
                      readout.firstConjugateCovarianceValue =
                          readout.firstEntropyCurvatureValue *
                            readout.firstFluctuationCovarianceValue /\
                        readout.secondConjugateCovarianceValue =
                            readout.secondEntropyCurvatureValue *
                              readout.secondFluctuationCovarianceValue /\
                          readout.firstConjugateCovarianceValue =
                              readout.boltzmannConstantValue /\
                            readout.secondConjugateCovarianceValue =
                              readout.boltzmannConstantValue

def RetainsPrintedIntermediateLagAndIndependentFiniteTimeRegression
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  0 < readout.microscopicLagValue /\
    readout.microscopicLagValue < readout.observationIntervalValue /\
      readout.observationIntervalValue <
          readout.macroscopicRelaxationTimeValue /\
        readout.instantaneousAverageDerivativeValue = 0 /\
          0 < readout.finiteTimeAverageDisplacementValue /\
            readout.coarseRegressionDerivativeValue =
              readout.finiteTimeAverageDisplacementValue /
                readout.observationIntervalValue

noncomputable def physicalDiagonalGaussianAndIntermediateRegression :
    EquilibriumGaussianRegressionReadout where
  boltzmannConstantValue := 1
  firstEntropyCurvatureValue := 2
  secondEntropyCurvatureValue := 4
  firstFluctuationValue := 1
  secondFluctuationValue := 1
  entropyDeviationValue := -3
  relativeEquilibriumProbabilityValue := Real.exp (-3)
  firstConjugateValue := 2
  secondConjugateValue := 4
  firstFluctuationCovarianceValue := 1 / 2
  secondFluctuationCovarianceValue := 1 / 4
  crossFluctuationCovarianceValue := 0
  firstConjugateCovarianceValue := 1
  secondConjugateCovarianceValue := 1
  microscopicLagValue := 1
  observationIntervalValue := 2
  macroscopicRelaxationTimeValue := 10
  instantaneousAverageDerivativeValue := 0
  finiteTimeAverageDisplacementValue := 2
  coarseRegressionDerivativeValue := 1

theorem original_gaussian_fluctuations_and_independent_lagged_regression_are_inhabited :
    (physicalDiagonalGaussianAndIntermediateRegression
      |>.RetainsPrintedQuadraticEntropyGaussianAndConjugateCovariance) /\
      (physicalDiagonalGaussianAndIntermediateRegression
        |>.RetainsPrintedIntermediateLagAndIndependentFiniteTimeRegression) := by
  norm_num [RetainsPrintedQuadraticEntropyGaussianAndConjugateCovariance,
    RetainsPrintedIntermediateLagAndIndependentFiniteTimeRegression,
    physicalDiagonalGaussianAndIntermediateRegression]
  rfl

end EquilibriumGaussianRegressionReadout

/-- Source-valued molecular energies and Knudsen's pressure comparison. -/
structure ThermomolecularOrificeReadout where
  molecularHeatCapacityValue : Real
  gasConstantValue : Real
  selectedTemperatureValue : Real
  molecularMeanFreePathValue : Real
  smallOrificeDiameterValue : Real
  largeOrificeDiameterValue : Real
  smallOrificeTransportedEnergyValue : Real
  largeOrificeTransportedEnergyValue : Real
  colderTemperatureValue : Real
  hotterTemperatureValue : Real
  colderPressureValue : Real
  hotterPressureValue : Real
  virtualEntropyVariationValue : Real
  irreversibleEntropyProductionValue : Real

namespace ThermomolecularOrificeReadout

def RetainsPrintedSmallHoleLargeHoleAndKnudsenPressureLaws
    (readout : ThermomolecularOrificeReadout) : Prop :=
  0 < readout.molecularHeatCapacityValue /\
    0 < readout.gasConstantValue /\
      0 < readout.selectedTemperatureValue /\
        0 < readout.smallOrificeDiameterValue /\
          readout.smallOrificeDiameterValue <
              readout.molecularMeanFreePathValue /\
            readout.molecularMeanFreePathValue <
                readout.largeOrificeDiameterValue /\
              readout.smallOrificeTransportedEnergyValue =
                  (readout.molecularHeatCapacityValue +
                    readout.gasConstantValue / 2) *
                      readout.selectedTemperatureValue /\
                readout.largeOrificeTransportedEnergyValue =
                    (readout.molecularHeatCapacityValue +
                      readout.gasConstantValue) *
                        readout.selectedTemperatureValue /\
                  readout.smallOrificeTransportedEnergyValue <
                      readout.largeOrificeTransportedEnergyValue /\
                    0 < readout.colderTemperatureValue /\
                      readout.colderTemperatureValue <
                          readout.hotterTemperatureValue /\
                        0 < readout.colderPressureValue /\
                          readout.colderPressureValue <
                              readout.hotterPressureValue /\
                            readout.colderPressureValue ^ 2 *
                                readout.hotterTemperatureValue =
                              readout.hotterPressureValue ^ 2 *
                                readout.colderTemperatureValue /\
                              readout.virtualEntropyVariationValue = 0 /\
                                0 < readout.irreversibleEntropyProductionValue

def physicalSmallAndLargeOrificeKnudsenTransport :
    ThermomolecularOrificeReadout where
  molecularHeatCapacityValue := 3 / 2
  gasConstantValue := 1
  selectedTemperatureValue := 4
  molecularMeanFreePathValue := 2
  smallOrificeDiameterValue := 1
  largeOrificeDiameterValue := 4
  smallOrificeTransportedEnergyValue := 8
  largeOrificeTransportedEnergyValue := 10
  colderTemperatureValue := 1
  hotterTemperatureValue := 4
  colderPressureValue := 3
  hotterPressureValue := 6
  virtualEntropyVariationValue := 0
  irreversibleEntropyProductionValue := 1

theorem original_small_and_large_orifices_have_distinct_knudsen_transport_energies :
    physicalSmallAndLargeOrificeKnudsenTransport
      |>.RetainsPrintedSmallHoleLargeHoleAndKnudsenPressureLaws := by
  norm_num [RetainsPrintedSmallHoleLargeHoleAndKnudsenPressureLaws,
    physicalSmallAndLargeOrificeKnudsenTransport]
  constructor
  · change (8 : Real) = 2 * 4
    norm_num
  · rfl

end ThermomolecularOrificeReadout

/-- The selected four-pole tensor retains field-even and Hall-odd parts. -/
structure FieldReversedResistanceHallReadout where
  zeroFieldValue : Real
  positiveFieldValue : Real
  negativeFieldValue : Real
  zeroForwardResistanceValue : Real
  zeroReverseResistanceValue : Real
  positiveForwardResistanceValue : Real
  positiveReverseResistanceValue : Real
  negativeForwardResistanceValue : Real
  negativeReverseResistanceValue : Real
  positiveSymmetricResistanceValue : Real
  negativeSymmetricResistanceValue : Real
  positiveHallResistanceValue : Real
  negativeHallResistanceValue : Real
  selectedReciprocalFourPoleCountValue : Nat
  certifiedFourPoleCountValue : Nat
  requiredFourPoleCountValue : Nat

namespace FieldReversedResistanceHallReadout

def RetainsPrintedFieldReversedResistanceAndOddHallTensor
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.zeroFieldValue = 0 /\
    0 < readout.positiveFieldValue /\
      readout.negativeFieldValue = -readout.positiveFieldValue /\
        readout.zeroForwardResistanceValue =
            readout.zeroReverseResistanceValue /\
          readout.positiveForwardResistanceValue =
              readout.negativeReverseResistanceValue /\
            readout.positiveReverseResistanceValue =
                readout.negativeForwardResistanceValue /\
              readout.positiveSymmetricResistanceValue =
                  (readout.positiveForwardResistanceValue +
                    readout.positiveReverseResistanceValue) / 2 /\
                readout.negativeSymmetricResistanceValue =
                    (readout.negativeForwardResistanceValue +
                      readout.negativeReverseResistanceValue) / 2 /\
                  readout.positiveHallResistanceValue =
                      (readout.positiveForwardResistanceValue -
                        readout.positiveReverseResistanceValue) / 2 /\
                    readout.negativeHallResistanceValue =
                        (readout.negativeForwardResistanceValue -
                          readout.negativeReverseResistanceValue) / 2 /\
                      readout.positiveSymmetricResistanceValue =
                          readout.negativeSymmetricResistanceValue /\
                        readout.positiveHallResistanceValue =
                            -readout.negativeHallResistanceValue /\
                          readout.positiveHallResistanceValue ≠ 0 /\
                            readout.selectedReciprocalFourPoleCountValue <
                                readout.requiredFourPoleCountValue /\
                              readout.certifiedFourPoleCountValue =
                                readout.requiredFourPoleCountValue

def physicalFieldReversedOddHallTensor :
    FieldReversedResistanceHallReadout where
  zeroFieldValue := 0
  positiveFieldValue := 1
  negativeFieldValue := -1
  zeroForwardResistanceValue := 1
  zeroReverseResistanceValue := 1
  positiveForwardResistanceValue := 2
  positiveReverseResistanceValue := 0
  negativeForwardResistanceValue := 0
  negativeReverseResistanceValue := 2
  positiveSymmetricResistanceValue := 1
  negativeSymmetricResistanceValue := 1
  positiveHallResistanceValue := 1
  negativeHallResistanceValue := -1
  selectedReciprocalFourPoleCountValue := 1
  certifiedFourPoleCountValue := 2
  requiredFourPoleCountValue := 2

theorem original_field_reversal_preserves_even_resistance_and_reverses_nonzero_hall_response :
    physicalFieldReversedOddHallTensor
      |>.RetainsPrintedFieldReversedResistanceAndOddHallTensor := by
  norm_num [RetainsPrintedFieldReversedResistanceAndOddHallTensor,
    physicalFieldReversedOddHallTensor]

end FieldReversedResistanceHallReadout

/-!
A dimensionless harmonic oscillator with its normalized Gaussian equilibrium
law tests the distinction between microscopic reversal and macroscopic decay.
It is a mechanical control, not a kinetic derivation of irreversible transport.
-/
namespace GaussianOscillator

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

set_option backward.isDefEq.respectTransparency false

abbrev Phase := Fin 2 → ℝ

def law : Measure Phase := Measure.pi (fun _ => gaussianReal 0 1)

instance law_probability : IsProbabilityMeasure law := by
  unfold law
  infer_instance

theorem coordinates_have_the_standard_normal_law (coordinate : Fin 2) :
    HasLaw (fun sample : Phase => sample coordinate) (gaussianReal 0 1) law :=
  ⟨(measurable_pi_apply coordinate).aemeasurable,
    (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) coordinate).map_eq⟩

instance law_gaussian : IsGaussian law := by
  have joint : HasGaussianLaw (id : Phase → Phase) law :=
    iIndepFun.hasGaussianLaw
      (fun i => (coordinates_have_the_standard_normal_law i).hasGaussianLaw)
      (iIndepFun_pi (fun _ : Fin 2 => aemeasurable_id))
  simpa only [Measure.map_id] using joint.isGaussian_map

theorem coordinate_square_integrable (coordinate : Fin 2) :
    MemLp (fun sample : Phase => sample coordinate) 2 law :=
  (coordinates_have_the_standard_normal_law coordinate).hasGaussianLaw.memLp_two

theorem coordinate_mean (coordinate : Fin 2) :
    (∫ sample : Phase, sample coordinate ∂law) = 0 := by
  rw [(coordinates_have_the_standard_normal_law coordinate).integral_eq,
    integral_id_gaussianReal]

theorem coordinate_covariance (first second : Fin 2) :
    cov[fun sample : Phase => sample first, fun sample : Phase => sample second; law] =
      if first = second then 1 else 0 := by
  by_cases same : first = second
  · subst second
    rw [covariance_self (coordinates_have_the_standard_normal_law first).aemeasurable,
      (coordinates_have_the_standard_normal_law first).variance_eq]
    norm_num [variance_id_gaussianReal]
  · rw [if_neg same]
    exact ((iIndepFun_pi (fun _ : Fin 2 => aemeasurable_id)).indepFun same).covariance_eq_zero
      (coordinate_square_integrable first) (coordinate_square_integrable second)

def probe (first second : ℝ) (sample : Phase) : ℝ :=
  first * sample 0 + second * sample 1

theorem probe_square_integrable (first second : ℝ) : MemLp (probe first second) 2 law :=
  ((coordinate_square_integrable 0).const_mul first).add
    ((coordinate_square_integrable 1).const_mul second)

theorem probe_mean (first second : ℝ) : (∫ sample, probe first second sample ∂law) = 0 := by
  unfold probe
  rw [integral_add
    (((coordinate_square_integrable 0).const_mul first).integrable (by norm_num))
    (((coordinate_square_integrable 1).const_mul second).integrable (by norm_num))]
  simp only [integral_const_mul, coordinate_mean, mul_zero, add_zero]

theorem probe_covariance (a b c d : ℝ) : cov[probe a b, probe c d; law] = a * c + b * d := by
  change cov[(fun sample : Phase => a * sample 0) + (fun sample => b * sample 1),
    (fun sample : Phase => c * sample 0) + (fun sample => d * sample 1); law] = _
  rw [covariance_add_left
    ((coordinate_square_integrable 0).const_mul a)
    ((coordinate_square_integrable 1).const_mul b)
    (((coordinate_square_integrable 0).const_mul c).add
      ((coordinate_square_integrable 1).const_mul d))]
  rw [covariance_add_right ((coordinate_square_integrable 0).const_mul a)
    ((coordinate_square_integrable 0).const_mul c) ((coordinate_square_integrable 1).const_mul d)]
  rw [covariance_add_right ((coordinate_square_integrable 1).const_mul b)
    ((coordinate_square_integrable 0).const_mul c) ((coordinate_square_integrable 1).const_mul d)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, coordinate_covariance]
  norm_num
  ring

theorem probe_product_integral (a b c d : ℝ) :
    (∫ sample, probe a b sample * probe c d sample ∂law) = a * c + b * d := by
  have centered := covariance_eq_sub (probe_square_integrable a b) (probe_square_integrable c d)
  rw [probe_covariance, probe_mean, probe_mean, mul_zero, sub_zero] at centered
  exact centered.symm

def operator (a b c d : ℝ) : Phase →L[ℝ] Phase :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![a, b; c, d])

theorem operator_apply (a b c d : ℝ) (sample : Phase) :
    operator a b c d sample = ![probe a b sample, probe c d sample] := by
  ext coordinate
  fin_cases coordinate <;>
    simp [operator, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, probe]

theorem a_dual_probe_uses_its_two_actual_coordinate_weights
    (linear : Phase →L[ℝ] ℝ) (sample : Phase) :
    linear sample = probe (linear ![1, 0]) (linear ![0, 1]) sample := by
  have expansion : sample = sample 0 • ![1, 0] + sample 1 • ![0, 1] := by
    ext coordinate
    fin_cases coordinate <;> simp
  rw [expansion, map_add, map_smul, map_smul]
  simp [probe]
  ring

theorem orthogonal_operators_preserve_the_actual_gaussian_ensemble
    (a b c d : ℝ) (firstNorm : a ^ 2 + b ^ 2 = 1)
    (secondNorm : c ^ 2 + d ^ 2 = 1) (orthogonal : a * c + b * d = 0) :
    (law.map (operator a b c d)) = law := by
  apply IsGaussian.ext_covarianceBilinDual
  · ext coordinate
    rw [eval_integral (fun i => IsGaussian.integrable_id.eval i),
      eval_integral (fun i => IsGaussian.integrable_id.eval i)]
    simp only [id_eq]
    rw [integral_map (operator a b c d).measurable.aemeasurable
      (measurable_pi_apply coordinate).aestronglyMeasurable]
    simp_rw [operator_apply]
    fin_cases coordinate
    · change (∫ sample, probe a b sample ∂law) = ∫ sample : Phase, sample 0 ∂law
      rw [probe_mean, coordinate_mean]
    · change (∫ sample, probe c d sample ∂law) = ∫ sample : Phase, sample 1 ∂law
      rw [probe_mean, coordinate_mean]
  · ext left right
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      covariance_map_fun left.measurable.aestronglyMeasurable
        right.measurable.aestronglyMeasurable (operator a b c d).measurable.aemeasurable]
    have compose (linear : Phase →L[ℝ] ℝ) :
        (fun sample => linear (operator a b c d sample)) =
          probe (linear ![1, 0] * a + linear ![0, 1] * c)
            (linear ![1, 0] * b + linear ![0, 1] * d) := by
      funext sample
      rw [a_dual_probe_uses_its_two_actual_coordinate_weights, operator_apply]
      simp [probe]
      ring
    have leftProbe : (left : Phase → ℝ) = probe (left ![1, 0]) (left ![0, 1]) :=
      funext (a_dual_probe_uses_its_two_actual_coordinate_weights left)
    have rightProbe : (right : Phase → ℝ) = probe (right ![1, 0]) (right ![0, 1]) :=
      funext (a_dual_probe_uses_its_two_actual_coordinate_weights right)
    rw [compose left, compose right, leftProbe, rightProbe, probe_covariance, probe_covariance]
    simp only [probe, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, zero_add, add_zero]
    linear_combination
      (left ![1, 0] * right ![1, 0]) * firstNorm +
      (left ![0, 1] * right ![0, 1]) * secondNorm +
      (left ![1, 0] * right ![0, 1] + left ![0, 1] * right ![1, 0]) * orthogonal

def evolution (time : ℝ) : Phase →L[ℝ] Phase :=
  operator (Real.cos time) (Real.sin time) (-Real.sin time) (Real.cos time)

theorem evolution_zero (sample : Phase) : evolution 0 sample = sample := by
  ext coordinate
  fin_cases coordinate <;> simp [evolution, operator_apply, probe]

theorem evolution_add (first second : ℝ) (sample : Phase) :
    evolution (first + second) sample = evolution first (evolution second sample) := by
  ext coordinate
  fin_cases coordinate <;>
    simp [evolution, operator_apply, probe, Real.cos_add, Real.sin_add] <;> ring

def evolutionEquiv (time : ℝ) : Phase ≃ᵐ Phase where
  toFun := evolution time
  invFun := evolution (-time)
  left_inv sample := by rw [← evolution_add, neg_add_cancel, evolution_zero]
  right_inv sample := by rw [← evolution_add, add_neg_cancel, evolution_zero]
  measurable_toFun := (evolution time).measurable
  measurable_invFun := (evolution (-time)).measurable

theorem evolution_equiv_applies_the_actual_rotation (time : ℝ) (sample : Phase) :
    evolutionEquiv time sample =
      ![probe (Real.cos time) (Real.sin time) sample,
        probe (-Real.sin time) (Real.cos time) sample] :=
  operator_apply _ _ _ _ sample

def reversalOperator : Phase →L[ℝ] Phase := operator 1 0 0 (-1)

theorem reversal_involutive : Function.Involutive reversalOperator := by
  intro sample
  ext coordinate
  fin_cases coordinate <;> simp [reversalOperator, operator_apply, probe]

def reversalEquiv : Phase ≃ᵐ Phase where
  toFun := reversalOperator
  invFun := reversalOperator
  left_inv := reversal_involutive
  right_inv := reversal_involutive
  measurable_toFun := reversalOperator.measurable
  measurable_invFun := reversalOperator.measurable

theorem reversal_of_evolution (time : ℝ) (sample : Phase) :
    reversalOperator (evolution time sample) = evolution (-time) (reversalOperator sample) := by
  ext coordinate
  fin_cases coordinate <;> simp [evolution, reversalOperator, operator_apply, probe, add_comm]

theorem evolution_preserves_the_gaussian_equilibrium (time : ℝ) :
    MeasurePreserving (evolutionEquiv time) law law := by
  refine ⟨(evolution time).measurable, ?_⟩
  change law.map (operator (Real.cos time) (Real.sin time)
    (-Real.sin time) (Real.cos time)) = law
  apply orthogonal_operators_preserve_the_actual_gaussian_ensemble
  · nlinarith [Real.sin_sq_add_cos_sq time]
  · nlinarith [Real.sin_sq_add_cos_sq time]
  · ring

theorem velocity_reversal_preserves_the_gaussian_equilibrium :
    MeasurePreserving reversalEquiv law law := by
  refine ⟨reversalOperator.measurable, ?_⟩
  exact orthogonal_operators_preserve_the_actual_gaussian_ensemble 1 0 0 (-1)
    (by norm_num) (by norm_num) (by norm_num)

def dynamics : EquilibriumCorrelation.Dynamics (Fin 2) Unit Phase where
  law := fun _ => law
  evolve := fun _ => evolutionEquiv
  reverse := reversalEquiv
  reverseField := id
  parity := fun coordinate => if coordinate = 0 then .even else .odd
  observable := fun _ coordinate sample => sample coordinate

theorem the_actual_oscillator_evolution_obeys_time_composition : dynamics.EvolutionAt () :=
  ⟨evolution_zero, evolution_add⟩

theorem the_actual_oscillator_ensemble_is_stationary_and_square_integrable :
    dynamics.EquilibriumAt () :=
  ⟨show IsProbabilityMeasure law from inferInstance,
    evolution_preserves_the_gaussian_equilibrium, coordinate_square_integrable⟩

theorem the_actual_oscillator_fluctuations_are_centered : dynamics.CenteredAt () :=
  coordinate_mean

theorem the_actual_oscillator_has_even_displacement_and_odd_velocity_reversal :
    dynamics.ReversibleAt () := by
  refine ⟨reversal_involutive, rfl, velocity_reversal_preserves_the_gaussian_equilibrium,
    reversal_of_evolution, ?_⟩
  intro coordinate sample
  fin_cases coordinate <;>
    simp [dynamics, reversalEquiv, reversalOperator, operator_apply, probe, TimeReversalParity.sign]

theorem the_actual_gaussian_oscillator_correlation_matrix (time : ℝ) :
    dynamics.correlation () time 0 0 = Real.cos time ∧
      dynamics.correlation () time 0 1 = -Real.sin time ∧
      dynamics.correlation () time 1 0 = Real.sin time ∧
      dynamics.correlation () time 1 1 = Real.cos time := by
  have first : (fun sample : Phase => sample 0) = probe 1 0 := by
    funext sample
    simp [probe]
  have second : (fun sample : Phase => sample 1) = probe 0 1 := by
    funext sample
    simp [probe]
  simp only [EquilibriumCorrelation.Dynamics.correlation, dynamics,
    evolution_equiv_applies_the_actual_rotation, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∫ sample, sample 0 * probe (Real.cos time) (Real.sin time) sample ∂law) = _ ∧
    (∫ sample, sample 0 * probe (-Real.sin time) (Real.cos time) sample ∂law) = _ ∧
    (∫ sample, sample 1 * probe (Real.cos time) (Real.sin time) sample ∂law) = _ ∧
    (∫ sample, sample 1 * probe (-Real.sin time) (Real.cos time) sample ∂law) = _
  simp_rw [show ∀ sample : Phase, sample 0 = probe 1 0 sample from congrFun first,
    show ∀ sample : Phase, sample 1 = probe 0 1 sample from congrFun second]
  simp [probe_product_integral]

theorem the_reversible_gaussian_oscillator_has_two_nonvacuous_fluctuating_observables :
    dynamics.NonvacuousCorrelationAt () 0 1 := by
  refine ⟨the_actual_oscillator_evolution_obeys_time_composition,
    the_actual_oscillator_ensemble_is_stationary_and_square_integrable,
    the_actual_oscillator_fluctuations_are_centered, by decide, ?_, ?_⟩
  · rw [(the_actual_gaussian_oscillator_correlation_matrix 0).1, Real.cos_zero]
    norm_num
  · rw [(the_actual_gaussian_oscillator_correlation_matrix 0).2.2.2, Real.cos_zero]
    norm_num

theorem actual_mixed_parity_correlations_are_nonzero_and_antisymmetric :
    dynamics.CorrelationReversalAt () ∧
      dynamics.correlation () (Real.pi / 2) 0 1 = -1 ∧
      dynamics.correlation () (Real.pi / 2) 1 0 = 1 := by
  refine ⟨dynamics.the_actual_correlation_has_parity_sensitive_field_reversal ()
    the_actual_oscillator_evolution_obeys_time_composition
    the_actual_oscillator_ensemble_is_stationary_and_square_integrable
    the_actual_oscillator_has_even_displacement_and_odd_velocity_reversal, ?_, ?_⟩
  · rw [(the_actual_gaussian_oscillator_correlation_matrix _).2.1, Real.sin_pi_div_two]
  · rw [(the_actual_gaussian_oscillator_correlation_matrix _).2.2.1, Real.sin_pi_div_two]

def energy (sample : Phase) : ℝ := (sample 0 ^ 2 + sample 1 ^ 2) / 2

theorem the_actual_oscillator_preserves_its_quadratic_energy (time : ℝ) (sample : Phase) :
    energy (evolution time sample) = energy sample := by
  simp only [energy, evolution, operator_apply, probe, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (sample 0 ^ 2 / 2 + sample 1 ^ 2 / 2) * Real.sin_sq_add_cos_sq time

theorem the_actual_oscillator_obeys_hamiltons_equations (time : ℝ) (sample : Phase) :
    HasDerivAt (fun later => evolution later sample 0) (evolution time sample 1) time ∧
      HasDerivAt (fun later => evolution later sample 1) (-evolution time sample 0) time := by
  constructor
  · convert ((Real.hasDerivAt_cos time).mul_const (sample 0)).add
      ((Real.hasDerivAt_sin time).mul_const (sample 1)) using 1 <;>
      simp [evolution, operator_apply, probe, Pi.add_def, mul_comm]
  · convert (((Real.hasDerivAt_sin time).neg).mul_const (sample 0)).add
      ((Real.hasDerivAt_cos time).mul_const (sample 1)) using 1 <;>
      simp [evolution, operator_apply, probe, Pi.add_def, mul_comm, add_comm]

theorem the_actual_displacement_correlation_has_zero_initial_derivative :
    HasDerivAt (fun time => dynamics.correlation () time 0 0) 0 0 := by
  have actual : (fun time => dynamics.correlation () time 0 0) = Real.cos :=
    funext (fun time => (the_actual_gaussian_oscillator_correlation_matrix time).1)
  rw [actual]
  simpa using Real.hasDerivAt_cos 0

theorem the_actual_mixed_parity_correlation_has_nonzero_initial_derivative :
    HasDerivAt (fun time => dynamics.correlation () time 0 1) (-1) 0 := by
  have actual : (fun time => dynamics.correlation () time 0 1) = (fun time => -Real.sin time) :=
    funext (fun time => (the_actual_gaussian_oscillator_correlation_matrix time).2.1)
  rw [actual]
  simpa using (Real.hasDerivAt_sin 0).neg

def finiteRate (lag : ℝ) : ℝ :=
  (dynamics.correlation () lag 0 0 - dynamics.correlation () 0 0 0) / lag

theorem the_actual_finite_rate_comes_from_the_cosine_correlation (lag : ℝ) :
    finiteRate lag = (Real.cos lag - 1) / lag := by
  rw [finiteRate, (the_actual_gaussian_oscillator_correlation_matrix lag).1,
    (the_actual_gaussian_oscillator_correlation_matrix 0).1, Real.cos_zero]

theorem zero_initial_slope_is_compatible_with_a_nonzero_finite_lag_change :
    dynamics.NonvacuousCorrelationAt () 0 1 ∧ dynamics.ReversibleAt () ∧
      HasDerivAt (fun time => dynamics.correlation () time 0 0) 0 0 ∧
        finiteRate Real.pi = -2 / Real.pi ∧ finiteRate Real.pi < 0 := by
  refine ⟨the_reversible_gaussian_oscillator_has_two_nonvacuous_fluctuating_observables,
    the_actual_oscillator_has_even_displacement_and_odd_velocity_reversal,
    the_actual_displacement_correlation_has_zero_initial_derivative, ?_, ?_⟩
  · rw [the_actual_finite_rate_comes_from_the_cosine_correlation, Real.cos_pi]
    norm_num
  · rw [the_actual_finite_rate_comes_from_the_cosine_correlation, Real.cos_pi]
    exact div_neg_of_neg_of_pos (by norm_num) Real.pi_pos

theorem the_same_zero_initial_slope_can_have_zero_finite_lag_change :
    HasDerivAt (fun time => dynamics.correlation () time 0 0) 0 0 ∧
      0 < 2 * Real.pi ∧ finiteRate (2 * Real.pi) = 0 := by
  refine ⟨the_actual_displacement_correlation_has_zero_initial_derivative,
    mul_pos (by norm_num) Real.pi_pos, ?_⟩
  rw [the_actual_finite_rate_comes_from_the_cosine_correlation, Real.cos_two_pi]
  norm_num

theorem equilibrium_reversal_does_not_supply_global_exponential_relaxation :
    dynamics.NonvacuousCorrelationAt () 0 1 ∧ dynamics.ReversibleAt () ∧
      ∀ rate : ℝ, ¬(∀ time : ℝ, 0 ≤ time → dynamics.correlation () time 0 0 =
        dynamics.correlation () 0 0 0 * Real.exp (-rate * time)) := by
  refine ⟨the_reversible_gaussian_oscillator_has_two_nonvacuous_fluctuating_observables,
    the_actual_oscillator_has_even_displacement_and_odd_velocity_reversal, ?_⟩
  intro rate relaxation
  have atHalfPeriod := relaxation Real.pi Real.pi_pos.le
  rw [(the_actual_gaussian_oscillator_correlation_matrix Real.pi).1,
    (the_actual_gaussian_oscillator_correlation_matrix 0).1, Real.cos_pi, Real.cos_zero,
    one_mul] at atHalfPeriod
  have positive := Real.exp_pos (-rate * Real.pi)
  linarith

def coefficientAtLag (lag : ℝ) (first second : Fin 2) (_field : Unit) : ℝ :=
  (dynamics.correlation () lag second first - dynamics.correlation () 0 second first) / lag

theorem the_computed_finite_lag_coefficients_realize_actual_regression_moments
    (lag : ℝ) (active : lag ≠ 0) :
    dynamics.ExactRegressionMomentsAt (coefficientAtLag lag) () lag 1 := by
  intro first second
  unfold EquilibriumCorrelation.Dynamics.regressionResidual coefficientAtLag
  field_simp
  ring

theorem the_computed_finite_lag_coefficients_have_casimirs_parity
    (lag : ℝ) (active : lag ≠ 0) (first second : Fin 2) :
    coefficientAtLag lag first second () =
      (dynamics.parity first).sign * (dynamics.parity second).sign *
        coefficientAtLag lag second first () :=
  dynamics.finite_lag_regression_at_both_fields_yields_actual_coefficient_reciprocity ()
    the_actual_oscillator_evolution_obeys_time_composition
    the_actual_oscillator_ensemble_is_stationary_and_square_integrable
    the_actual_oscillator_has_even_displacement_and_odd_velocity_reversal
    (coefficientAtLag lag) lag 1 active (by norm_num)
    (the_computed_finite_lag_coefficients_realize_actual_regression_moments lag active)
    (the_computed_finite_lag_coefficients_realize_actual_regression_moments lag active) first second

def perturbedEstimate (perturbation : ℝ) (first second : Fin 2) (_field : Unit) : ℝ :=
  coefficientAtLag 1 first second () + if first = 0 ∧ second = 1 then perturbation else 0

theorem the_estimated_parity_defect_is_the_actual_coefficient_perturbation (perturbation : ℝ) :
    perturbedEstimate perturbation 0 1 () + perturbedEstimate perturbation 1 0 () = perturbation := by
  have reciprocal := the_computed_finite_lag_coefficients_have_casimirs_parity 1 (by norm_num) 0 1
  simp [dynamics, TimeReversalParity.sign] at reciprocal
  simp [perturbedEstimate, reciprocal]

theorem the_estimated_regression_errors_are_computed_from_the_same_correlations (perturbation : ℝ) :
    dynamics.regressionResidual (perturbedEstimate perturbation) () 1 1 0 1 = -perturbation ∧
      dynamics.regressionResidual (perturbedEstimate perturbation) () 1 1 1 0 = 0 := by
  constructor <;>
    simp [EquilibriumCorrelation.Dynamics.regressionResidual, perturbedEstimate, coefficientAtLag]

theorem arbitrarily_small_regression_error_does_not_establish_exact_reciprocity
    (error : ℝ) (positive : 0 < error) :
    dynamics.NonvacuousCorrelationAt () 0 1 ∧ dynamics.ReversibleAt () ∧
      |dynamics.regressionResidual (perturbedEstimate error) () 1 1 0 1| ≤ error ∧
      |dynamics.regressionResidual (perturbedEstimate error) () 1 1 1 0| ≤ error ∧
      perturbedEstimate error 0 1 () ≠ -perturbedEstimate error 1 0 () := by
  refine ⟨the_reversible_gaussian_oscillator_has_two_nonvacuous_fluctuating_observables,
    the_actual_oscillator_has_even_displacement_and_odd_velocity_reversal, ?_, ?_, ?_⟩
  · rw [(the_estimated_regression_errors_are_computed_from_the_same_correlations error).1,
      abs_neg, abs_of_pos positive]
  · rw [(the_estimated_regression_errors_are_computed_from_the_same_correlations error).2, abs_zero]
    exact positive.le
  · intro reciprocal
    have defect := the_estimated_parity_defect_is_the_actual_coefficient_perturbation error
    rw [reciprocal, neg_add_cancel] at defect
    exact (ne_of_gt positive) defect.symm

/-- A reversal-odd rotation parameter and two even observables; not a fitted Hall conductor. -/
def signedParameterDynamics : EquilibriumCorrelation.Dynamics (Fin 2) ℝ Phase where
  law := fun _ => law
  evolve := fun parameter time => evolutionEquiv (parameter * time)
  reverse := MeasurableEquiv.refl Phase
  reverseField := Neg.neg
  parity := fun _ => .even
  observable := fun _ coordinate sample => sample coordinate

theorem the_signed_parameter_correlations_use_the_same_gaussian_ensemble
    (parameter time : ℝ) (first second : Fin 2) :
    signedParameterDynamics.correlation parameter time first second =
      dynamics.correlation () (parameter * time) first second := rfl

theorem the_signed_parameter_evolution_obeys_time_composition (parameter : ℝ) :
    signedParameterDynamics.EvolutionAt parameter := by
  constructor
  · intro sample
    change evolution (parameter * 0) sample = sample
    rw [mul_zero, evolution_zero]
  · intro first second sample
    change evolution (parameter * (first + second)) sample =
      evolution (parameter * first) (evolution (parameter * second) sample)
    rw [mul_add, evolution_add]

theorem the_signed_parameter_ensemble_is_stationary (parameter : ℝ) :
    signedParameterDynamics.EquilibriumAt parameter :=
  ⟨show IsProbabilityMeasure law from inferInstance,
    fun time => evolution_preserves_the_gaussian_equilibrium (parameter * time),
    coordinate_square_integrable⟩

theorem reversing_the_actual_rotation_parameter_reverses_the_trajectory (parameter : ℝ) :
    signedParameterDynamics.ReversibleAt parameter := by
  refine ⟨fun _ => rfl, neg_neg parameter, MeasurePreserving.id law, ?_, ?_⟩
  · intro time sample
    change evolution (parameter * time) sample = evolution ((-parameter) * (-time)) sample
    rw [neg_mul_neg]
  · intro coordinate sample
    change sample coordinate = 1 * sample coordinate
    rw [one_mul]

theorem the_signed_parameter_has_two_nonvacuous_even_fluctuations (parameter : ℝ) :
    signedParameterDynamics.NonvacuousCorrelationAt parameter 0 1 := by
  refine ⟨the_signed_parameter_evolution_obeys_time_composition parameter,
    the_signed_parameter_ensemble_is_stationary parameter,
    coordinate_mean, by decide, ?_, ?_⟩
  · rw [the_signed_parameter_correlations_use_the_same_gaussian_ensemble, mul_zero,
      (the_actual_gaussian_oscillator_correlation_matrix 0).1, Real.cos_zero]
    norm_num
  · rw [the_signed_parameter_correlations_use_the_same_gaussian_ensemble, mul_zero,
      (the_actual_gaussian_oscillator_correlation_matrix 0).2.2.2, Real.cos_zero]
    norm_num

theorem actual_field_paired_reversal_does_not_give_same_field_correlation_symmetry :
    signedParameterDynamics.NonvacuousCorrelationAt 1 0 1 ∧
      signedParameterDynamics.ReversibleAt 1 ∧ signedParameterDynamics.CorrelationReversalAt 1 ∧
      signedParameterDynamics.correlation 1 (Real.pi / 2) 0 1 ≠
        signedParameterDynamics.correlation 1 (Real.pi / 2) 1 0 := by
  refine ⟨the_signed_parameter_has_two_nonvacuous_even_fluctuations 1,
    reversing_the_actual_rotation_parameter_reverses_the_trajectory 1,
    signedParameterDynamics.the_actual_correlation_has_parity_sensitive_field_reversal 1
      (the_signed_parameter_evolution_obeys_time_composition 1)
      (the_signed_parameter_ensemble_is_stationary 1)
      (reversing_the_actual_rotation_parameter_reverses_the_trajectory 1), ?_⟩
  rw [the_signed_parameter_correlations_use_the_same_gaussian_ensemble,
    the_signed_parameter_correlations_use_the_same_gaussian_ensemble, one_mul,
    (the_actual_gaussian_oscillator_correlation_matrix _).2.1,
    (the_actual_gaussian_oscillator_correlation_matrix _).2.2.1, Real.sin_pi_div_two]
  norm_num

end GaussianOscillator

structure MicroscopicReversibilityAnalysis (T : CasimirTypes) where
  equilibriumSystem : T.Description
  selectedEquilibriumState : T.State
  selectedProcess : T.Process
  thermomolecularProcess : T.Process
  heatConduction : T.Process
  electricConduction : T.Process
  zeroField : T.Field
  magneticField : T.Field
  observationInterval : T.Time
  microscopicLag : T.Time
  macroscopicRelaxationTime : T.Time
  selectedDistribution : T.Distribution
  selectedCorrelation : T.Correlation
  selectedEvenVariable₁ : T.Variable
  selectedEvenVariable₂ : T.Variable
  selectedOddVariable : T.Variable
  selectedOddVariable₂ : T.Variable
  selectedFourPole : T.FourPole
  heatTransportTensor : T.Tensor
  symmetricHeatRepresentative : T.Tensor
  electricResistanceTensor : T.Tensor
  hallTensor : T.Tensor
  selectedHeatCurrent : T.Current
  alternativeHeatCurrent : T.Current
  vacuumAndShapeConvention : T.Convention
  heatTensorField : T.Tensor -> HeatCurrent.Tensor 3
  heatCurrentField : T.Current -> PhysicsLogic.Framework.CoordinateCurrent.Current 3
  heatTemperature : PhysicsLogic.Framework.CoordinateCurrent.Point 3 -> Real
  heatCurrentCorrection : HeatCurrent.Tensor 3
  heatDomain : Set (PhysicsLogic.Framework.CoordinateCurrent.Point 3)
  gaussianRegressionReadout : EquilibriumGaussianRegressionReadout
  thermomolecularOrificeReadout : ThermomolecularOrificeReadout
  fieldReversedResistanceHallReadout : FieldReversedResistanceHallReadout
  gaussianRegressionReadoutRepresentsAt :
    EquilibriumGaussianRegressionReadout -> T.Description -> T.State ->
      T.Process -> Prop
  thermomolecularOrificeReadoutRepresentsAt :
    ThermomolecularOrificeReadout -> T.Process -> Prop
  fieldReversedResistanceHallReadoutRepresentsAt :
    FieldReversedResistanceHallReadout -> T.Tensor -> T.Tensor ->
      T.Process -> Prop

  reverseField : T.Field → T.Field
  parity : T.Variable → TimeReversalParity
  kineticCoefficient : T.Variable → T.Variable → T.Field → ℝ
  resistanceCoefficient : T.Variable → T.Variable → T.Field → ℝ
  equilibriumLaw : T.Field → MeasureTheory.Measure T.Sample
  microscopicEvolution : T.Field → ℝ → T.Sample ≃ᵐ T.Sample
  microscopicSampleReversal : T.Sample ≃ᵐ T.Sample
  fluctuationObservable : T.Field → T.Variable → T.Sample → ℝ
  lagValue : T.Time → ℝ
  relativeLagTolerance : ℝ

  adiabaticallyInsulated : T.Description → Prop
  equilibriumStateOf : T.State → T.Description → Prop
  entropyQuadraticNearEquilibrium : T.Description → Prop
  entropyQuadraticFormPositive : T.Description → Prop
  gaussianEquilibriumDistribution :
    T.Description → T.Distribution → Prop
  conjugateVariablesDefined : T.Description → Prop
  conjugateCovarianceNormalized : T.Description → Prop

  nearEquilibrium : T.Process → Prop
  equilibriumFluctuations : T.Process → Prop
  microscopicReversalRelatesFields :
    T.Process → T.Field → T.Field → Prop
  fieldReversalAdmissible : T.Process → T.Field → T.Field → Prop
  averageRegressionObeysMacroscopicLaw : T.Process → Prop
  macroscopicLinearLaw : T.Process → Prop
  instantaneousDerivativeAverageZero : T.Process → Prop
  steadyFlowEstablishedAfterLag : T.Process → Prop
  regressionFollowsFromMicroscopicReversibility : T.Process → Prop

  thermomolecularLinearTransport : T.Process → Prop
  thermomolecularCrossCoefficientRelation : T.Process → Prop
  stationaryConcentrationDifference : T.Process → Prop
  molecularEnergyTransportCalculation : T.Process → Prop
  knudsenPressureLaw : T.Process → Prop
  pseudoThermostaticDisplacementRule : T.Process → Prop
  pseudoThermostaticEntropyStationary : T.Process → Prop
  pseudoThermostaticDerivationIsThermodynamic : T.Process → Prop

  divergenceHasDirectMacroscopicMeaning : T.Current → Prop
  currentsPhysicallyEquivalent : T.Current → T.Current → Prop
  conventionVanishesInVacuumAndIgnoresShape : T.Convention → Prop
  conventionSelectsSymmetricRepresentative :
    T.Convention → T.Tensor → Prop

  fourPoleLinearResponse : T.FourPole → Prop
  capacitorsMakeTerminalCurrentsChargeRates : T.FourPole → Prop
  fourPoleReciprocal : T.FourPole → Prop
  everyFourPoleReciprocal : T.Process → Prop
  oneFourPoleSufficesForTensorSymmetry : T.FourPole → Prop
  localResistanceTensorSymmetric : T.Tensor → Prop
  symmetricResistanceEvenInField : T.Tensor → Prop
  antisymmetricHallResponseOddInField : T.Tensor → Prop

namespace MicroscopicReversibilityAnalysis

variable {T : CasimirTypes}

def intervalLongerThanMicroscopicLag (analysis : MicroscopicReversibilityAnalysis T)
    (observation microscopic : T.Time) : Prop :=
  EquilibriumCorrelation.LagSeparatedAt (analysis.lagValue microscopic)
    (analysis.lagValue observation) analysis.relativeLagTolerance

def intervalShorterThanRelaxation (analysis : MicroscopicReversibilityAnalysis T)
    (observation relaxation : T.Time) : Prop :=
  EquilibriumCorrelation.LagSeparatedAt (analysis.lagValue observation)
    (analysis.lagValue relaxation) analysis.relativeLagTolerance

def LagReadoutMatchesClock (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.gaussianRegressionReadout.microscopicLagValue = analysis.lagValue analysis.microscopicLag ∧
    analysis.gaussianRegressionReadout.observationIntervalValue = analysis.lagValue analysis.observationInterval ∧
    analysis.gaussianRegressionReadout.macroscopicRelaxationTimeValue =
      analysis.lagValue analysis.macroscopicRelaxationTime

def equilibriumDynamics (analysis : MicroscopicReversibilityAnalysis T) :
    EquilibriumCorrelation.Dynamics T.Variable T.Field T.Sample where
  law := analysis.equilibriumLaw
  evolve := analysis.microscopicEvolution
  reverse := analysis.microscopicSampleReversal
  reverseField := analysis.reverseField
  parity := analysis.parity
  observable := analysis.fluctuationObservable

def correlationHasParityFieldReversal (analysis : MicroscopicReversibilityAnalysis T)
    (process : T.Process) (field : T.Field) : Prop :=
  process = analysis.selectedProcess ∧ ∀ time first second,
    analysis.equilibriumDynamics.correlation field time first second =
      (analysis.parity first).sign * (analysis.parity second).sign *
        analysis.equilibriumDynamics.correlation (analysis.reverseField field) time second first

def ActualEquilibriumCorrelationInputsAt (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field) : Prop :=
  analysis.equilibriumDynamics.NonvacuousCorrelationAt field
      analysis.selectedEvenVariable₁ analysis.selectedOddVariable ∧
    analysis.equilibriumDynamics.ReversibleAt field

theorem the_actual_fluctuation_ensemble_realizes_nonvacuous_correlation_reversal
    (analysis : MicroscopicReversibilityAnalysis T) (field : T.Field)
    (inputs : analysis.ActualEquilibriumCorrelationInputsAt field) :
    analysis.equilibriumDynamics.NonvacuousReversalCorrelationAt field
      analysis.selectedEvenVariable₁ analysis.selectedOddVariable :=
  analysis.equilibriumDynamics
    |>.a_reversible_fluctuating_equilibrium_has_nonvacuous_correlation_reversal
      field analysis.selectedEvenVariable₁ analysis.selectedOddVariable inputs.1 inputs.2

theorem the_actual_equilibrium_ensemble_derives_parity_sensitive_correlation_reversal
    (analysis : MicroscopicReversibilityAnalysis T) (field : T.Field)
    (inputs : analysis.ActualEquilibriumCorrelationInputsAt field) :
    analysis.correlationHasParityFieldReversal analysis.selectedProcess field := by
  have actual := analysis.the_actual_fluctuation_ensemble_realizes_nonvacuous_correlation_reversal field inputs
  exact ⟨rfl, actual.2.2⟩

def SelectedPrintedGaussianFluctuationAt
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.gaussianRegressionReadoutRepresentsAt
      analysis.gaussianRegressionReadout analysis.equilibriumSystem
        analysis.selectedEquilibriumState analysis.selectedProcess /\
    (analysis.gaussianRegressionReadout
      |>.RetainsPrintedQuadraticEntropyGaussianAndConjugateCovariance)

def SelectedPrintedIndependentRegressionWindowAt
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.gaussianRegressionReadoutRepresentsAt
      analysis.gaussianRegressionReadout analysis.equilibriumSystem
        analysis.selectedEquilibriumState analysis.selectedProcess /\
    (analysis.gaussianRegressionReadout
      |>.RetainsPrintedIntermediateLagAndIndependentFiniteTimeRegression)

def SelectedPrintedThermomolecularOrificeAt
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.thermomolecularOrificeReadoutRepresentsAt
      analysis.thermomolecularOrificeReadout analysis.thermomolecularProcess /\
    (analysis.thermomolecularOrificeReadout
      |>.RetainsPrintedSmallHoleLargeHoleAndKnudsenPressureLaws)

def SelectedPrintedFieldReversedResistanceHallAt
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.fieldReversedResistanceHallReadoutRepresentsAt
      analysis.fieldReversedResistanceHallReadout
        analysis.electricResistanceTensor analysis.hallTensor
          analysis.electricConduction /\
    (analysis.fieldReversedResistanceHallReadout
      |>.RetainsPrintedFieldReversedResistanceAndOddHallTensor)

def toReciprocalTransportContext
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field) :
    ReciprocalTransportContext T.Variable T.Process T.Field where
  selectedProcess := analysis.selectedProcess
  selectedFieldValue := field
  selectedLeftVariable := analysis.selectedEvenVariable₁
  selectedRightVariable := analysis.selectedOddVariable
  selectedField := fun field =>
    field = analysis.zeroField ∨ field = analysis.magneticField
  reverseField := analysis.reverseField
  parity := analysis.parity
  kineticCoefficient := analysis.kineticCoefficient
  nearEquilibrium := analysis.nearEquilibrium
  equilibriumFluctuations := analysis.equilibriumFluctuations
  microscopicReversalRelatesFields :=
    analysis.microscopicReversalRelatesFields
  fieldReversalAdmissible := analysis.fieldReversalAdmissible
  intermediateRegressionWindow := fun process =>
    process = analysis.selectedProcess ∧
      analysis.intervalLongerThanMicroscopicLag
          analysis.observationInterval analysis.microscopicLag ∧
        analysis.intervalShorterThanRelaxation
          analysis.observationInterval analysis.macroscopicRelaxationTime
  averageRegressionObeysMacroscopicLaw :=
    analysis.averageRegressionObeysMacroscopicLaw
  correlationHasParityFieldReversal :=
    analysis.correlationHasParityFieldReversal

def reciprocalTransportModelAt
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field) :
    ReciprocalTransportCalculationModel T.Variable T.Process T.Field :=
  (analysis.toReciprocalTransportContext field).selectedModel

theorem reciprocal_transport_model_retains_paper_semantics_at
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (selectedField :
      field = analysis.zeroField ∨ field = analysis.magneticField) :
    analysis.toReciprocalTransportContext field
      |>.SelectedReciprocalTransportSemanticsAt
        (analysis.reciprocalTransportModelAt field) :=
  ⟨selectedField, rfl⟩

/--
Casimir's paper-local interpretation distinguishes each exact selected
fluctuation-regression calculation from the transport theory using it and
from the insulated equilibrium system represented by it.

Primary-source anchors: sections 2-4 for equilibrium fluctuations,
microscopic parity, and the independent regression hypothesis; sections 5-7
for zero-field and magnetic-field reciprocal relations.
-/
def toReciprocalTransportInterpretation
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field) :
    ReciprocalTransportInterpretation
      CasimirTransportTheory CasimirTransportWorld
        T.Variable T.Process T.Field where
  theoryUsesTransportModel := fun theory model =>
    theory = .microscopicReversibilityTransportTheory ∧
      analysis.macroscopicLinearLaw analysis.selectedProcess ∧
        analysis.intervalLongerThanMicroscopicLag
            analysis.observationInterval analysis.microscopicLag ∧
          analysis.intervalShorterThanRelaxation
              analysis.observationInterval
                analysis.macroscopicRelaxationTime ∧
            (analysis.toReciprocalTransportContext field
              |>.SelectedReciprocalTransportSemanticsAt model) ∧
              (model.field = analysis.zeroField ∨
                model.field = analysis.magneticField)
  transportModelRepresentsWorld := fun model world =>
    world = .selectedInsulatedEquilibriumSystem ∧
      analysis.adiabaticallyInsulated analysis.equilibriumSystem ∧
        analysis.equilibriumStateOf analysis.selectedEquilibriumState
            analysis.equilibriumSystem ∧
          (analysis.toReciprocalTransportContext field
            |>.SelectedReciprocalTransportSemanticsAt model) ∧
            (model.field = analysis.zeroField ∨
              model.field = analysis.magneticField)
  theoryClaim := fun _ model claim =>
    analysis.toReciprocalTransportContext field
      |>.ReciprocalTransportClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    analysis.toReciprocalTransportContext field
      |>.ReciprocalTransportClaimHoldsAt model claim

def FluctuationStatisticsSetup
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.adiabaticallyInsulated analysis.equilibriumSystem ∧
    analysis.equilibriumStateOf analysis.selectedEquilibriumState
        analysis.equilibriumSystem ∧
      analysis.entropyQuadraticNearEquilibrium analysis.equilibriumSystem ∧
        analysis.entropyQuadraticFormPositive analysis.equilibriumSystem

def FluctuationStatisticsCalculation
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.FluctuationStatisticsSetup →
    analysis.gaussianEquilibriumDistribution
        analysis.equilibriumSystem analysis.selectedDistribution ∧
      analysis.conjugateVariablesDefined analysis.equilibriumSystem ∧
        analysis.conjugateCovarianceNormalized analysis.equilibriumSystem ∧
          analysis.SelectedPrintedGaussianFluctuationAt

def FluctuationStatisticsResult
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.adiabaticallyInsulated analysis.equilibriumSystem ∧
    analysis.gaussianEquilibriumDistribution
        analysis.equilibriumSystem analysis.selectedDistribution ∧
      analysis.conjugateVariablesDefined analysis.equilibriumSystem ∧
        analysis.conjugateCovarianceNormalized analysis.equilibriumSystem ∧
          analysis.SelectedPrintedGaussianFluctuationAt

theorem quadratic_entropy_gives_gaussian_conjugate_fluctuation_statistics
    (analysis : MicroscopicReversibilityAnalysis T)
    (setup : analysis.FluctuationStatisticsSetup)
    (calculation : analysis.FluctuationStatisticsCalculation) :
    analysis.FluctuationStatisticsResult := by
  have result := calculation setup
  exact ⟨setup.1, result.1, result.2.1, result.2.2.1,
    result.2.2.2⟩

theorem fluctuation_statistics_route_retains_original_gaussian_entropy_and_covariance
    (analysis : MicroscopicReversibilityAnalysis T)
    (statistics : analysis.FluctuationStatisticsResult) :
    analysis.gaussianRegressionReadout
      |>.RetainsPrintedQuadraticEntropyGaussianAndConjugateCovariance := by
  rcases statistics with ⟨_, _, _, _, formulas⟩
  exact formulas.2

def SelectedParityCalculation
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.parity analysis.selectedEvenVariable₁ = .even ∧
    analysis.parity analysis.selectedEvenVariable₂ = .even ∧
      analysis.parity analysis.selectedOddVariable = .odd ∧
        analysis.parity analysis.selectedOddVariable₂ = .odd

def SelectedOppositeParityPair
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.selectedEvenVariable₁ ≠ analysis.selectedOddVariable

theorem selected_parity_calculation_establishes_distinct_opposite_pair
    (analysis : MicroscopicReversibilityAnalysis T)
    (parity : analysis.SelectedParityCalculation) :
    analysis.SelectedOppositeParityPair := by
  intro sameVariable
  have sameParity := congrArg analysis.parity sameVariable
  rw [parity.1, parity.2.2.1] at sameParity
  cases sameParity

def ZeroFieldReversalInvariant
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.reverseField analysis.zeroField = analysis.zeroField

def CorrelationReversalSetup
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.FluctuationStatisticsResult ∧
    analysis.SelectedParityCalculation ∧
      analysis.ZeroFieldReversalInvariant ∧
        analysis.microscopicReversalRelatesFields analysis.selectedProcess
            analysis.zeroField (analysis.reverseField analysis.zeroField) ∧
          analysis.fieldReversalAdmissible analysis.selectedProcess
              analysis.zeroField (analysis.reverseField analysis.zeroField) ∧
            analysis.microscopicReversalRelatesFields analysis.selectedProcess
                analysis.magneticField
                  (analysis.reverseField analysis.magneticField) ∧
              analysis.fieldReversalAdmissible analysis.selectedProcess
                analysis.magneticField
                  (analysis.reverseField analysis.magneticField)

def CorrelationReversalConditions
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.ZeroFieldReversalInvariant ∧
    analysis.microscopicReversalRelatesFields analysis.selectedProcess
        analysis.zeroField (analysis.reverseField analysis.zeroField) ∧
      analysis.fieldReversalAdmissible analysis.selectedProcess
        analysis.zeroField (analysis.reverseField analysis.zeroField) ∧
        analysis.microscopicReversalRelatesFields analysis.selectedProcess
          analysis.magneticField
            (analysis.reverseField analysis.magneticField) ∧
          analysis.fieldReversalAdmissible analysis.selectedProcess
            analysis.magneticField
              (analysis.reverseField analysis.magneticField)

theorem statistics_parity_and_reversal_conditions_make_correlation_setup
    (analysis : MicroscopicReversibilityAnalysis T)
    (statistics : analysis.FluctuationStatisticsResult)
    (parity : analysis.SelectedParityCalculation)
    (conditions : analysis.CorrelationReversalConditions) :
    analysis.CorrelationReversalSetup :=
  ⟨statistics, parity, conditions.1, conditions.2.1,
    conditions.2.2.1, conditions.2.2.2.1, conditions.2.2.2.2⟩

def CorrelationParityCalculation
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.CorrelationReversalSetup →
    analysis.ActualEquilibriumCorrelationInputsAt analysis.zeroField ∧
      analysis.ActualEquilibriumCorrelationInputsAt analysis.magneticField

def CorrelationReversalResult
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.SelectedParityCalculation ∧
    analysis.correlationHasParityFieldReversal
        analysis.selectedProcess analysis.zeroField ∧
      analysis.correlationHasParityFieldReversal
        analysis.selectedProcess analysis.magneticField ∧
        analysis.ZeroFieldReversalInvariant

theorem microscopic_reversal_distinguishes_equal_and_opposite_parity_correlations
    (analysis : MicroscopicReversibilityAnalysis T)
    (setup : analysis.CorrelationReversalSetup)
    (calculation : analysis.CorrelationParityCalculation) :
    analysis.CorrelationReversalResult := by
  have inputs := calculation setup
  exact ⟨setup.2.1,
    analysis.the_actual_equilibrium_ensemble_derives_parity_sensitive_correlation_reversal
      analysis.zeroField inputs.1,
    analysis.the_actual_equilibrium_ensemble_derives_parity_sensitive_correlation_reversal
      analysis.magneticField inputs.2, setup.2.2.1⟩

def RegressionScopeSetup
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.macroscopicLinearLaw analysis.selectedProcess ∧
    analysis.intervalLongerThanMicroscopicLag
        analysis.observationInterval analysis.microscopicLag ∧
      analysis.intervalShorterThanRelaxation
          analysis.observationInterval analysis.macroscopicRelaxationTime ∧
        analysis.instantaneousDerivativeAverageZero analysis.selectedProcess ∧
          analysis.steadyFlowEstablishedAfterLag analysis.selectedProcess ∧
            analysis.SelectedPrintedIndependentRegressionWindowAt

def RegressionHypothesis
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.averageRegressionObeysMacroscopicLaw analysis.selectedProcess

def RegressionIndependenceAssessment
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.RegressionScopeSetup →
    ¬analysis.regressionFollowsFromMicroscopicReversibility
      analysis.selectedProcess

def RegressionScopeResult
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.intervalLongerThanMicroscopicLag
      analysis.observationInterval analysis.microscopicLag ∧
    analysis.intervalShorterThanRelaxation
        analysis.observationInterval analysis.macroscopicRelaxationTime ∧
      analysis.instantaneousDerivativeAverageZero analysis.selectedProcess ∧
        analysis.RegressionHypothesis ∧
          ¬analysis.regressionFollowsFromMicroscopicReversibility
            analysis.selectedProcess ∧
            analysis.SelectedPrintedIndependentRegressionWindowAt

theorem fluctuation_regression_is_a_separate_intermediate_time_hypothesis
    (analysis : MicroscopicReversibilityAnalysis T)
    (setup : analysis.RegressionScopeSetup)
    (regression : analysis.RegressionHypothesis)
    (assessment : analysis.RegressionIndependenceAssessment) :
    analysis.RegressionScopeResult :=
  ⟨setup.2.1, setup.2.2.1, setup.2.2.2.1, regression, assessment setup,
    setup.2.2.2.2.2⟩

theorem regression_route_retains_original_intermediate_lag_and_zero_instantaneous_derivative
    (analysis : MicroscopicReversibilityAnalysis T)
    (regression : analysis.RegressionScopeResult) :
    analysis.gaussianRegressionReadout
      |>.RetainsPrintedIntermediateLagAndIndependentFiniteTimeRegression := by
  rcases regression with ⟨_, _, _, _, _, window⟩
  exact window.2

theorem regression_scope_result_realizes_shared_assumption
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (result : analysis.RegressionScopeResult) :
    (analysis.toReciprocalTransportContext field).RegressionAssumption
      (analysis.reciprocalTransportModelAt field) :=
  ⟨⟨rfl, result.1, result.2.1⟩, result.2.2.2.1⟩

def SharedSetupAt
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field) : Prop :=
  (analysis.toReciprocalTransportContext field).SetupAt
    (analysis.reciprocalTransportModelAt field)

def SharedCorrelationCalculationAt
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field) : Prop :=
  analysis.toReciprocalTransportContext field
    |>.CorrelationReversalCalculationAt
      (analysis.reciprocalTransportModelAt field)

def SharedCoefficientCalculationAt
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field) : Prop :=
  (analysis.toReciprocalTransportContext field).RegressionAssumption
      (analysis.reciprocalTransportModelAt field) →
    analysis.LagReadoutMatchesClock ∧
      0 < analysis.gaussianRegressionReadout.boltzmannConstantValue ∧
      analysis.equilibriumDynamics.ExactRegressionMomentsAt analysis.kineticCoefficient field
        analysis.gaussianRegressionReadout.observationIntervalValue
        analysis.gaussianRegressionReadout.boltzmannConstantValue ∧
      analysis.equilibriumDynamics.ExactRegressionMomentsAt analysis.kineticCoefficient
        (analysis.reverseField field) analysis.gaussianRegressionReadout.observationIntervalValue
          analysis.gaussianRegressionReadout.boltzmannConstantValue

theorem the_regression_assumption_retains_an_actual_intermediate_window
    (analysis : MicroscopicReversibilityAnalysis T) (field : T.Field)
    (regression : (analysis.toReciprocalTransportContext field).RegressionAssumption
      (analysis.reciprocalTransportModelAt field)) (clock : analysis.LagReadoutMatchesClock) :
    EquilibriumCorrelation.IntermediateLagWindow
      analysis.gaussianRegressionReadout.microscopicLagValue
      analysis.gaussianRegressionReadout.observationIntervalValue
      analysis.gaussianRegressionReadout.macroscopicRelaxationTimeValue analysis.relativeLagTolerance := by
  rw [clock.1, clock.2.1, clock.2.2]
  exact EquilibriumCorrelation.two_compatible_lag_separations_define_an_actual_intermediate_window
    _ _ _ _ regression.1.2.1 regression.1.2.2

theorem finite_lag_correlation_moments_derive_the_shared_coefficient_calculation
    (analysis : MicroscopicReversibilityAnalysis T) (field : T.Field)
    (calculation : analysis.SharedCoefficientCalculationAt field) :
    (analysis.toReciprocalTransportContext field).RegressionCoefficientCalculationAt
      (analysis.reciprocalTransportModelAt field) := by
  intro regression correlations first second
  obtain ⟨clock, scale, forward, backward⟩ := calculation regression
  have window := analysis.the_regression_assumption_retains_an_actual_intermediate_window
    field regression clock
  have lag := (EquilibriumCorrelation.a_controlled_intermediate_window_excludes_zero_and_microscopic_lags
    _ _ _ _ window).1
  exact analysis.equilibriumDynamics
    |>.correlation_reversal_and_finite_lag_moments_identify_reciprocal_coefficients field
      correlations.2 analysis.kineticCoefficient
      analysis.gaussianRegressionReadout.observationIntervalValue
      analysis.gaussianRegressionReadout.boltzmannConstantValue
      (ne_of_gt lag) (ne_of_gt scale) forward backward first second

def EquationEighteenASelectedEvenZeroField
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.kineticCoefficient analysis.selectedEvenVariable₁
      analysis.selectedEvenVariable₂ analysis.zeroField =
    analysis.kineticCoefficient analysis.selectedEvenVariable₂
      analysis.selectedEvenVariable₁ analysis.zeroField

def EquationEighteenBSelectedOddZeroField
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.kineticCoefficient analysis.selectedOddVariable
      analysis.selectedOddVariable₂ analysis.zeroField =
    analysis.kineticCoefficient analysis.selectedOddVariable₂
      analysis.selectedOddVariable analysis.zeroField

def EquationEighteenCSelectedMixedZeroField
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.kineticCoefficient analysis.selectedEvenVariable₁
      analysis.selectedOddVariable analysis.zeroField =
    -analysis.kineticCoefficient analysis.selectedOddVariable
      analysis.selectedEvenVariable₁ analysis.zeroField

def EquationEighteenPrimeSelectedEvenMagneticField
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.kineticCoefficient analysis.selectedEvenVariable₁
      analysis.selectedEvenVariable₂ analysis.magneticField =
    analysis.kineticCoefficient analysis.selectedEvenVariable₂
      analysis.selectedEvenVariable₁
        (analysis.reverseField analysis.magneticField)

def EquationEighteenPrimeSelectedOddMagneticField
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.kineticCoefficient analysis.selectedOddVariable
      analysis.selectedOddVariable₂ analysis.magneticField =
    analysis.kineticCoefficient analysis.selectedOddVariable₂
      analysis.selectedOddVariable
        (analysis.reverseField analysis.magneticField)

def EquationEighteenPrimeSelectedMixedMagneticField
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.kineticCoefficient analysis.selectedEvenVariable₁
      analysis.selectedOddVariable analysis.magneticField =
    -analysis.kineticCoefficient analysis.selectedOddVariable
      analysis.selectedEvenVariable₁
        (analysis.reverseField analysis.magneticField)

/--
Casimir's equations (18a)-(18c), together with their `(18 prime)`
magnetic-field continuation, are retained as equalities of the selected
kinetic coefficients.  The package is intentionally value-level: a route
named "reciprocity" does not count unless it exposes these signs and field
arguments.
-/
def SelectedEquationEighteenFormulaPackage
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.EquationEighteenASelectedEvenZeroField ∧
    analysis.EquationEighteenBSelectedOddZeroField ∧
      analysis.EquationEighteenCSelectedMixedZeroField ∧
        analysis.EquationEighteenPrimeSelectedEvenMagneticField ∧
          analysis.EquationEighteenPrimeSelectedOddMagneticField ∧
            analysis.EquationEighteenPrimeSelectedMixedMagneticField

theorem selected_equation_eighteen_formulas_from_reciprocity
    (analysis : MicroscopicReversibilityAnalysis T)
    (zeroReciprocity :
      analysis.toReciprocalTransportContext analysis.zeroField
        |>.FieldReversedParityReciprocityAt
          (analysis.reciprocalTransportModelAt analysis.zeroField))
    (magneticReciprocity :
      analysis.toReciprocalTransportContext analysis.magneticField
        |>.FieldReversedParityReciprocityAt
          (analysis.reciprocalTransportModelAt analysis.magneticField))
    (parity : analysis.SelectedParityCalculation)
    (zeroFieldInvariant : analysis.ZeroFieldReversalInvariant) :
    analysis.SelectedEquationEighteenFormulaPackage := by
  change
    analysis.reverseField analysis.zeroField = analysis.zeroField
      at zeroFieldInvariant
  have evenParity :
      analysis.parity analysis.selectedEvenVariable₁ =
        analysis.parity analysis.selectedEvenVariable₂ :=
    parity.1.trans parity.2.1.symm
  have oddParity :
      analysis.parity analysis.selectedOddVariable =
        analysis.parity analysis.selectedOddVariable₂ :=
    parity.2.2.1.trans parity.2.2.2.symm
  have mixedParity :
      analysis.parity analysis.selectedEvenVariable₁ ≠
        analysis.parity analysis.selectedOddVariable := by
    rw [parity.1, parity.2.2.1]
    decide
  have zeroEven :=
    analysis.toReciprocalTransportContext analysis.zeroField
      |>.same_parity_pair_has_ordinary_field_reversed_reciprocity
        (analysis.reciprocalTransportModelAt analysis.zeroField)
        zeroReciprocity analysis.selectedEvenVariable₁
          analysis.selectedEvenVariable₂ evenParity
  have zeroOdd :=
    analysis.toReciprocalTransportContext analysis.zeroField
      |>.same_parity_pair_has_ordinary_field_reversed_reciprocity
        (analysis.reciprocalTransportModelAt analysis.zeroField)
        zeroReciprocity analysis.selectedOddVariable
          analysis.selectedOddVariable₂ oddParity
  have zeroMixed :=
    analysis.toReciprocalTransportContext analysis.zeroField
      |>.opposite_parity_pair_has_field_reversed_antisymmetry
        (analysis.reciprocalTransportModelAt analysis.zeroField)
        zeroReciprocity analysis.selectedEvenVariable₁
          analysis.selectedOddVariable mixedParity
  have magneticEven :=
    analysis.toReciprocalTransportContext analysis.magneticField
      |>.same_parity_pair_has_ordinary_field_reversed_reciprocity
        (analysis.reciprocalTransportModelAt analysis.magneticField)
        magneticReciprocity analysis.selectedEvenVariable₁
          analysis.selectedEvenVariable₂ evenParity
  have magneticOdd :=
    analysis.toReciprocalTransportContext analysis.magneticField
      |>.same_parity_pair_has_ordinary_field_reversed_reciprocity
        (analysis.reciprocalTransportModelAt analysis.magneticField)
        magneticReciprocity analysis.selectedOddVariable
          analysis.selectedOddVariable₂ oddParity
  have magneticMixed :=
    analysis.toReciprocalTransportContext analysis.magneticField
      |>.opposite_parity_pair_has_field_reversed_antisymmetry
        (analysis.reciprocalTransportModelAt analysis.magneticField)
        magneticReciprocity analysis.selectedEvenVariable₁
          analysis.selectedOddVariable mixedParity
  exact
    ⟨by
        simpa [EquationEighteenASelectedEvenZeroField,
          reciprocalTransportModelAt, toReciprocalTransportContext,
          ReciprocalTransportContext.selectedModel,
          ReciprocalTransportContext.calculationModelAt,
          ZeroFieldReversalInvariant, zeroFieldInvariant] using zeroEven,
      by
        simpa [EquationEighteenBSelectedOddZeroField,
          reciprocalTransportModelAt, toReciprocalTransportContext,
          ReciprocalTransportContext.selectedModel,
          ReciprocalTransportContext.calculationModelAt,
          ZeroFieldReversalInvariant, zeroFieldInvariant] using zeroOdd,
      by
        simpa [EquationEighteenCSelectedMixedZeroField,
          reciprocalTransportModelAt, toReciprocalTransportContext,
          ReciprocalTransportContext.selectedModel,
          ReciprocalTransportContext.calculationModelAt,
          ZeroFieldReversalInvariant, zeroFieldInvariant] using zeroMixed,
      magneticEven, magneticOdd, magneticMixed⟩

def GeneralReciprocityResult
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  (analysis.toReciprocalTransportContext analysis.zeroField
    |>.FieldReversedParityReciprocityAt
      (analysis.reciprocalTransportModelAt analysis.zeroField)) ∧
    (analysis.toReciprocalTransportContext analysis.magneticField
      |>.FieldReversedParityReciprocityAt
        (analysis.reciprocalTransportModelAt analysis.magneticField)) ∧
      analysis.SelectedEquationEighteenFormulaPackage

def TheoryModelGroundedGeneralReciprocityResult
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  (analysis.toReciprocalTransportContext analysis.zeroField
    |>.TheoryModelGroundedReciprocalTransportAt
      (analysis.toReciprocalTransportInterpretation analysis.zeroField)
      .microscopicReversibilityTransportTheory
      .selectedInsulatedEquilibriumSystem
      (analysis.reciprocalTransportModelAt analysis.zeroField)) ∧
    (analysis.toReciprocalTransportContext analysis.magneticField
      |>.TheoryModelGroundedReciprocalTransportAt
        (analysis.toReciprocalTransportInterpretation analysis.magneticField)
        .microscopicReversibilityTransportTheory
        .selectedInsulatedEquilibriumSystem
        (analysis.reciprocalTransportModelAt analysis.magneticField))

theorem paper_setup_realizes_shared_reciprocal_transport
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (selectedField :
      field = analysis.zeroField ∨ field = analysis.magneticField)
    (parity : analysis.SelectedParityCalculation)
    (near : analysis.nearEquilibrium analysis.selectedProcess)
    (fluctuations :
      analysis.equilibriumFluctuations analysis.selectedProcess)
    (microscopicReversal :
      analysis.microscopicReversalRelatesFields analysis.selectedProcess
        field (analysis.reverseField field))
    (fieldReversal :
      analysis.fieldReversalAdmissible analysis.selectedProcess field
        (analysis.reverseField field)) :
    analysis.SharedSetupAt field :=
  ⟨analysis.reciprocal_transport_model_retains_paper_semantics_at
      field selectedField,
    analysis.selected_parity_calculation_establishes_distinct_opposite_pair
      parity,
    near, fluctuations, microscopicReversal, fieldReversal⟩

theorem casimir_inputs_make_shared_reciprocal_route_applicable
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (setup : analysis.SharedSetupAt field)
    (regression : analysis.RegressionScopeResult)
    (correlation : analysis.SharedCorrelationCalculationAt field)
    (coefficient : analysis.SharedCoefficientCalculationAt field) :
    (analysis.toReciprocalTransportContext field).RouteApplicableAt
      (analysis.reciprocalTransportModelAt field) :=
  analysis.toReciprocalTransportContext field
    |>.setup_and_calculations_make_reciprocal_route_applicable
      setup
        (analysis.regression_scope_result_realizes_shared_assumption
          field regression)
        correlation
        (analysis.finite_lag_correlation_moments_derive_the_shared_coefficient_calculation field coefficient)

/-- The exact raw Casimir route retained by the source-sensitive explanation. -/
def casimirReciprocalTransportDerivationObtains
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field) :
    CasimirReciprocalTransportDerivation -> Prop
  | .parityFieldReversalIndependentRegressionAndCoefficientIdentification =>
      (field = analysis.zeroField ∨ field = analysis.magneticField) ∧
        analysis.SelectedParityCalculation ∧
          analysis.nearEquilibrium analysis.selectedProcess ∧
            analysis.equilibriumFluctuations analysis.selectedProcess ∧
              analysis.microscopicReversalRelatesFields
                  analysis.selectedProcess field (analysis.reverseField field) ∧
                analysis.fieldReversalAdmissible
                    analysis.selectedProcess field (analysis.reverseField field) ∧
                  analysis.RegressionScopeSetup ∧
                    analysis.RegressionHypothesis ∧
                      analysis.RegressionIndependenceAssessment ∧
                        analysis.correlationHasParityFieldReversal
                            analysis.selectedProcess field ∧
                          analysis.SharedCoefficientCalculationAt field

/--
Casimir's parity, field-paired reversal, independently scoped regression,
correlation reversal, and coefficient calculation realize the structural
explanation directly. The adapter begins before the packaged shared setup and
regression result and does not consume an established reciprocity endpoint.
-/
theorem
    casimir_field_calculations_realize_structural_reciprocity_explanation
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (selectedField :
      field = analysis.zeroField ∨ field = analysis.magneticField)
    (parity : analysis.SelectedParityCalculation)
    (near : analysis.nearEquilibrium analysis.selectedProcess)
    (fluctuations :
      analysis.equilibriumFluctuations analysis.selectedProcess)
    (microscopicReversal :
      analysis.microscopicReversalRelatesFields analysis.selectedProcess
        field (analysis.reverseField field))
    (fieldReversal :
      analysis.fieldReversalAdmissible analysis.selectedProcess field
        (analysis.reverseField field))
    (regressionSetup : analysis.RegressionScopeSetup)
    (regression : analysis.RegressionHypothesis)
    (assessment : analysis.RegressionIndependenceAssessment)
    (correlation :
      analysis.correlationHasParityFieldReversal
        analysis.selectedProcess field)
    (coefficient : analysis.SharedCoefficientCalculationAt field) :
    analysis.toReciprocalTransportContext field
      |>.RouteStructuralFieldReversedReciprocityExplanationAt
        (analysis.reciprocalTransportModelAt field) := by
  have setup :=
    analysis.paper_setup_realizes_shared_reciprocal_transport
      field selectedField parity near fluctuations microscopicReversal
        fieldReversal
  have regressionResult :=
    analysis
      |>.fluctuation_regression_is_a_separate_intermediate_time_hypothesis
        regressionSetup regression assessment
  apply analysis.toReciprocalTransportContext field
    |>.applicable_route_realizes_structural_field_reversed_reciprocity_explanation
  exact
    analysis.casimir_inputs_make_shared_reciprocal_route_applicable
      field setup regressionResult (fun _setup => correlation) coefficient

/--
Casimir's parity-sensitive field-reversal route realizes the source-sensitive
explanation while retaining the independently postulated regression stage.
-/
theorem
    casimir_field_calculations_realize_source_structural_reciprocity_explanation
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (selectedField :
      field = analysis.zeroField ∨ field = analysis.magneticField)
    (parity : analysis.SelectedParityCalculation)
    (near : analysis.nearEquilibrium analysis.selectedProcess)
    (fluctuations :
      analysis.equilibriumFluctuations analysis.selectedProcess)
    (microscopicReversal :
      analysis.microscopicReversalRelatesFields analysis.selectedProcess
        field (analysis.reverseField field))
    (fieldReversal :
      analysis.fieldReversalAdmissible analysis.selectedProcess field
        (analysis.reverseField field))
    (regressionSetup : analysis.RegressionScopeSetup)
    (regression : analysis.RegressionHypothesis)
    (assessment : analysis.RegressionIndependenceAssessment)
    (correlation :
      analysis.correlationHasParityFieldReversal
        analysis.selectedProcess field)
    (coefficient : analysis.SharedCoefficientCalculationAt field) :
    analysis.toReciprocalTransportContext field
      |>.RouteSourceStructuralFieldReversedReciprocityExplanationAt
        (analysis.reciprocalTransportModelAt field)
          .parityFieldReversalIndependentRegressionAndCoefficientIdentification
            (analysis.casimirReciprocalTransportDerivationObtains field) := by
  have sourceRealized :
      analysis.casimirReciprocalTransportDerivationObtains field
        .parityFieldReversalIndependentRegressionAndCoefficientIdentification :=
    ⟨selectedField, parity, near, fluctuations, microscopicReversal,
      fieldReversal, regressionSetup, regression, assessment, correlation,
      coefficient⟩
  have setup :=
    analysis.paper_setup_realizes_shared_reciprocal_transport
      field selectedField parity near fluctuations microscopicReversal
        fieldReversal
  have regressionResult :=
    analysis
      |>.fluctuation_regression_is_a_separate_intermediate_time_hypothesis
        regressionSetup regression assessment
  apply analysis.toReciprocalTransportContext field
    |>.source_derivation_and_applicable_route_realize_source_structural_field_reversed_reciprocity_explanation
      .parityFieldReversalIndependentRegressionAndCoefficientIdentification
        (analysis.casimirReciprocalTransportDerivationObtains field)
          sourceRealized
  exact
    analysis.casimir_inputs_make_shared_reciprocal_route_applicable
      field setup regressionResult (fun _setup => correlation) coefficient

theorem casimir_field_route_establishes_shared_reciprocal_transport
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (setup : analysis.SharedSetupAt field)
    (regression : analysis.RegressionScopeResult)
    (correlation : analysis.SharedCorrelationCalculationAt field)
    (coefficient : analysis.SharedCoefficientCalculationAt field) :
    analysis.toReciprocalTransportContext field
      |>.EstablishedReciprocalTransportAt
        (analysis.reciprocalTransportModelAt field) :=
  analysis.toReciprocalTransportContext field
    |>.applicable_route_establishes_field_reversed_reciprocity
      (analysis.casimir_inputs_make_shared_reciprocal_route_applicable
        field setup regression correlation coefficient)

/--
Reviews of Modern Physics pp. 344-345, equations (8)-(18'), realize the direct
shared route: parity-sensitive correlation reversal, intermediate-time
regression as a separate hypothesis, and coefficient identification produce
the selected field-reversed relation.
-/
theorem casimir_field_route_realizes_nonvacuous_reciprocal_transport
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (setup : analysis.SharedSetupAt field)
    (regression : analysis.RegressionScopeResult)
    (correlation : analysis.SharedCorrelationCalculationAt field)
    (coefficient : analysis.SharedCoefficientCalculationAt field) :
    (analysis.reciprocalTransportModelAt field
      |>.NonvacuousReciprocalTransportAt) :=
  analysis.toReciprocalTransportContext field
    |>.established_transport_exhibits_nonvacuous_reciprocal_transport
      (analysis.casimir_field_route_establishes_shared_reciprocal_transport
        field setup regression correlation coefficient)

/--
Casimir's simultaneous microscopic and magnetic-field reversal realizes the
same physical-symmetry projection as Onsager's zero-field reversal. The
regression hypothesis and transport reciprocity remain separate outputs.
-/
theorem casimir_field_setup_realizes_microscopic_field_reversal_physical_symmetry
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (setup : analysis.SharedSetupAt field) :
    (analysis.reciprocalTransportModelAt field
      |>.DirectMicroscopicFieldReversalPhysicalSymmetryAt) :=
  analysis.reciprocalTransportModelAt field
    |>.direct_setup_realizes_microscopic_field_reversal_physical_symmetry setup.2

theorem casimir_field_route_realizes_selected_cross_variable_reciprocity
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (setup : analysis.SharedSetupAt field)
    (regression : analysis.RegressionScopeResult)
    (correlation : analysis.SharedCorrelationCalculationAt field)
    (coefficient : analysis.SharedCoefficientCalculationAt field) :
    analysis.toReciprocalTransportContext field
      |>.SelectedFieldReversedParityReciprocityAt
        (analysis.reciprocalTransportModelAt field) :=
  analysis.toReciprocalTransportContext field
    |>.established_transport_exposes_selected_reciprocity
      (analysis.casimir_field_route_establishes_shared_reciprocal_transport
        field setup regression correlation coefficient)

theorem casimir_field_route_realizes_every_shared_reciprocal_transport_claim
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (setup : analysis.SharedSetupAt field)
    (regression : analysis.RegressionScopeResult)
    (correlation : analysis.SharedCorrelationCalculationAt field)
    (coefficient : analysis.SharedCoefficientCalculationAt field) :
    ∀ claim,
      analysis.toReciprocalTransportContext field
        |>.ReciprocalTransportClaimHoldsAt
          (analysis.reciprocalTransportModelAt field) claim :=
  analysis.toReciprocalTransportContext field
    |>.established_transport_realizes_every_shared_claim
      (analysis.casimir_field_route_establishes_shared_reciprocal_transport
        field setup regression correlation coefficient)

theorem casimir_route_realizes_shared_field_reversed_reciprocity
    (analysis : MicroscopicReversibilityAnalysis T)
    (parity : analysis.SelectedParityCalculation)
    (zeroFieldInvariant : analysis.ZeroFieldReversalInvariant)
    (zeroSetup : analysis.SharedSetupAt analysis.zeroField)
    (magneticSetup : analysis.SharedSetupAt analysis.magneticField)
    (regression : analysis.RegressionScopeResult)
    (zeroCorrelation :
      analysis.SharedCorrelationCalculationAt analysis.zeroField)
    (magneticCorrelation :
      analysis.SharedCorrelationCalculationAt analysis.magneticField)
    (zeroCoefficient :
      analysis.SharedCoefficientCalculationAt analysis.zeroField)
    (magneticCoefficient :
      analysis.SharedCoefficientCalculationAt analysis.magneticField) :
    analysis.GeneralReciprocityResult := by
  have zeroReciprocity :=
    analysis.toReciprocalTransportContext analysis.zeroField
      |>.established_transport_exposes_reciprocity
        (analysis.casimir_field_route_establishes_shared_reciprocal_transport
          analysis.zeroField zeroSetup regression zeroCorrelation
            zeroCoefficient)
  have magneticReciprocity :=
    analysis.toReciprocalTransportContext analysis.magneticField
      |>.established_transport_exposes_reciprocity
        (analysis.casimir_field_route_establishes_shared_reciprocal_transport
          analysis.magneticField magneticSetup regression
            magneticCorrelation magneticCoefficient)
  exact
    ⟨zeroReciprocity, magneticReciprocity,
      analysis.selected_equation_eighteen_formulas_from_reciprocity
        zeroReciprocity magneticReciprocity parity zeroFieldInvariant⟩

/--
Casimir's insulated equilibrium setup and intermediate-time regression scope
supply explicit theory/model and model/world grounding at either selected
field. Grounding also consumes the selected reversible setup at that field,
but no regression result, correlation calculation, or coefficient output.
-/
theorem casimir_transport_model_inputs_establish_theory_model_grounding
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (selectedField :
      field = analysis.zeroField ∨ field = analysis.magneticField)
    (fluctuationSetup : analysis.FluctuationStatisticsSetup)
    (regressionSetup : analysis.RegressionScopeSetup)
    (setup : analysis.SharedSetupAt field) :
    analysis.toReciprocalTransportContext field
      |>.TheoryModelGroundingAt
        (analysis.toReciprocalTransportInterpretation field)
        .microscopicReversibilityTransportTheory
        .selectedInsulatedEquilibriumSystem
        (analysis.reciprocalTransportModelAt field) := by
  have theoryUse :
      analysis.toReciprocalTransportInterpretation field
        |>.theoryUsesTransportModel
          .microscopicReversibilityTransportTheory
          (analysis.reciprocalTransportModelAt field) :=
    ⟨rfl, regressionSetup.1, regressionSetup.2.1,
      regressionSetup.2.2.1,
      analysis.reciprocal_transport_model_retains_paper_semantics_at
        field selectedField,
      selectedField⟩
  have represents :
      analysis.toReciprocalTransportInterpretation field
        |>.transportModelRepresentsWorld
          (analysis.reciprocalTransportModelAt field)
          .selectedInsulatedEquilibriumSystem :=
    ⟨rfl, fluctuationSetup.1, fluctuationSetup.2.1,
      analysis.reciprocal_transport_model_retains_paper_semantics_at
        field selectedField,
      selectedField⟩
  apply analysis.toReciprocalTransportContext field
    |>.theory_model_inputs_establish_grounding
      (analysis.toReciprocalTransportInterpretation field)
      .microscopicReversibilityTransportTheory
      .selectedInsulatedEquilibriumSystem
      (analysis.reciprocalTransportModelAt field)
      (analysis.reciprocal_transport_model_retains_paper_semantics_at
        field selectedField)
      setup theoryUse represents
  · intro _claim claimHolds
    exact claimHolds
  · intro _claim claimHolds
    exact claimHolds

theorem casimir_field_route_establishes_theory_model_grounded_reciprocity
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (selectedField :
      field = analysis.zeroField ∨ field = analysis.magneticField)
    (fluctuationSetup : analysis.FluctuationStatisticsSetup)
    (regressionSetup : analysis.RegressionScopeSetup)
    (setup : analysis.SharedSetupAt field)
    (regression : analysis.RegressionScopeResult)
    (correlation : analysis.SharedCorrelationCalculationAt field)
    (coefficient : analysis.SharedCoefficientCalculationAt field) :
    analysis.toReciprocalTransportContext field
      |>.TheoryModelGroundedReciprocalTransportAt
        (analysis.toReciprocalTransportInterpretation field)
        .microscopicReversibilityTransportTheory
        .selectedInsulatedEquilibriumSystem
        (analysis.reciprocalTransportModelAt field) := by
  have established :=
    analysis.casimir_field_route_establishes_shared_reciprocal_transport
      field setup regression correlation coefficient
  exact
    analysis.toReciprocalTransportContext field
      |>.established_transport_and_grounding_establish_theory_model_grounded_transport
        established
        (analysis
          |>.casimir_transport_model_inputs_establish_theory_model_grounding
            field selectedField fluctuationSetup regressionSetup setup)

theorem casimir_field_route_transfers_every_shared_reciprocal_transport_claim
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field)
    (selectedField :
      field = analysis.zeroField ∨ field = analysis.magneticField)
    (fluctuationSetup : analysis.FluctuationStatisticsSetup)
    (regressionSetup : analysis.RegressionScopeSetup)
    (setup : analysis.SharedSetupAt field)
    (regression : analysis.RegressionScopeResult)
    (correlation : analysis.SharedCorrelationCalculationAt field)
    (coefficient : analysis.SharedCoefficientCalculationAt field) :
    ∀ claim,
      (analysis.toReciprocalTransportContext field
        |>.toTheoryModelContext
          (analysis.toReciprocalTransportInterpretation field)
        |>.theoryEntails
          (reciprocalTransportTheoryAt
            CasimirTransportTheory.microscopicReversibilityTransportTheory
            (analysis.reciprocalTransportModelAt field))
          claim ()) ∧
        (analysis.toReciprocalTransportContext field
          |>.toTheoryModelContext
            (analysis.toReciprocalTransportInterpretation field)
          |>.trueIn
            (reciprocalTransportWorldAt
              CasimirTransportWorld.selectedInsulatedEquilibriumSystem
              (analysis.reciprocalTransportModelAt field))
            claim ()) := by
  exact
    analysis.toReciprocalTransportContext field
      |>.grounded_transport_transfers_complete_route_to_theory_and_world
        (analysis
          |>.casimir_field_route_establishes_theory_model_grounded_reciprocity
            field selectedField fluctuationSetup regressionSetup setup
              regression correlation coefficient)

theorem casimir_zero_and_magnetic_routes_establish_theory_model_grounded_reciprocity
    (analysis : MicroscopicReversibilityAnalysis T)
    (fluctuationSetup : analysis.FluctuationStatisticsSetup)
    (regressionSetup : analysis.RegressionScopeSetup)
    (zeroSetup : analysis.SharedSetupAt analysis.zeroField)
    (magneticSetup : analysis.SharedSetupAt analysis.magneticField)
    (regression : analysis.RegressionScopeResult)
    (zeroCorrelation :
      analysis.SharedCorrelationCalculationAt analysis.zeroField)
    (magneticCorrelation :
      analysis.SharedCorrelationCalculationAt analysis.magneticField)
    (zeroCoefficient :
      analysis.SharedCoefficientCalculationAt analysis.zeroField)
    (magneticCoefficient :
      analysis.SharedCoefficientCalculationAt analysis.magneticField) :
    analysis.TheoryModelGroundedGeneralReciprocityResult :=
  ⟨analysis.casimir_field_route_establishes_theory_model_grounded_reciprocity
      analysis.zeroField (Or.inl rfl) fluctuationSetup regressionSetup
      zeroSetup regression zeroCorrelation zeroCoefficient,
    analysis.casimir_field_route_establishes_theory_model_grounded_reciprocity
      analysis.magneticField (Or.inr rfl) fluctuationSetup regressionSetup
      magneticSetup regression magneticCorrelation magneticCoefficient⟩

theorem casimir_general_reciprocity_from_paper_routes
    (analysis : MicroscopicReversibilityAnalysis T)
    (correlationResult : analysis.CorrelationReversalResult)
    (regressionResult : analysis.RegressionScopeResult)
    (zeroSetup : analysis.SharedSetupAt analysis.zeroField)
    (magneticSetup : analysis.SharedSetupAt analysis.magneticField)
    (zeroCoefficient :
      analysis.SharedCoefficientCalculationAt analysis.zeroField)
    (magneticCoefficient :
      analysis.SharedCoefficientCalculationAt analysis.magneticField) :
    analysis.GeneralReciprocityResult := by
  exact
    analysis.casimir_route_realizes_shared_field_reversed_reciprocity
      correlationResult.1 correlationResult.2.2.2
      zeroSetup magneticSetup regressionResult
      (fun _ => correlationResult.2.1)
      (fun _ => correlationResult.2.2.1)
      zeroCoefficient magneticCoefficient

theorem selected_equation_eighteen_formulas_are_retained
    (analysis : MicroscopicReversibilityAnalysis T)
    (result : analysis.GeneralReciprocityResult) :
    analysis.SelectedEquationEighteenFormulaPackage :=
  result.2.2

theorem selected_equal_parity_pair_is_reciprocal_at_zero_field
    (analysis : MicroscopicReversibilityAnalysis T)
    (result : analysis.GeneralReciprocityResult) :
    analysis.EquationEighteenASelectedEvenZeroField :=
  result.2.2.1

theorem selected_odd_parity_pair_is_reciprocal_at_zero_field
    (analysis : MicroscopicReversibilityAnalysis T)
    (result : analysis.GeneralReciprocityResult) :
    analysis.EquationEighteenBSelectedOddZeroField :=
  result.2.2.2.1

theorem selected_opposite_parity_pair_is_antisymmetric_at_zero_field
    (analysis : MicroscopicReversibilityAnalysis T)
    (result : analysis.GeneralReciprocityResult) :
    analysis.EquationEighteenCSelectedMixedZeroField :=
  result.2.2.2.2.1

theorem selected_equal_parity_pair_is_reciprocal_under_field_reversal
    (analysis : MicroscopicReversibilityAnalysis T)
    (result : analysis.GeneralReciprocityResult)
    (parity : analysis.SelectedParityCalculation) :
    analysis.kineticCoefficient analysis.selectedEvenVariable₁
        analysis.selectedEvenVariable₂ analysis.magneticField =
      analysis.kineticCoefficient analysis.selectedEvenVariable₂
        analysis.selectedEvenVariable₁
          (analysis.reverseField analysis.magneticField) := by
  exact
    analysis.toReciprocalTransportContext analysis.magneticField
      |>.same_parity_pair_has_ordinary_field_reversed_reciprocity
        (analysis.reciprocalTransportModelAt analysis.magneticField)
        result.2.1
          analysis.selectedEvenVariable₁ analysis.selectedEvenVariable₂
            (parity.1.trans parity.2.1.symm)

theorem selected_odd_parity_pair_is_reciprocal_under_field_reversal
    (analysis : MicroscopicReversibilityAnalysis T)
    (result : analysis.GeneralReciprocityResult) :
    analysis.EquationEighteenPrimeSelectedOddMagneticField :=
  result.2.2.2.2.2.2.1

theorem selected_opposite_parity_pair_is_antisymmetric_under_field_reversal
    (analysis : MicroscopicReversibilityAnalysis T)
    (result : analysis.GeneralReciprocityResult)
    (parity : analysis.SelectedParityCalculation) :
    analysis.kineticCoefficient analysis.selectedEvenVariable₁
        analysis.selectedOddVariable analysis.magneticField =
      -analysis.kineticCoefficient analysis.selectedOddVariable
        analysis.selectedEvenVariable₁
          (analysis.reverseField analysis.magneticField) := by
  apply
    analysis.toReciprocalTransportContext analysis.magneticField
      |>.opposite_parity_pair_has_field_reversed_antisymmetry
        (analysis.reciprocalTransportModelAt analysis.magneticField)
        result.2.1
          analysis.selectedEvenVariable₁ analysis.selectedOddVariable
  change
    analysis.parity analysis.selectedEvenVariable₁ ≠
      analysis.parity analysis.selectedOddVariable
  rw [parity.1, parity.2.2.1]
  decide

def ThermomolecularSetup
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.thermomolecularLinearTransport analysis.thermomolecularProcess ∧
    analysis.pseudoThermostaticDisplacementRule
      analysis.thermomolecularProcess ∧
      analysis.pseudoThermostaticEntropyStationary
        analysis.thermomolecularProcess

def ThermomolecularCalculation
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.ThermomolecularSetup →
    analysis.thermomolecularCrossCoefficientRelation
        analysis.thermomolecularProcess ∧
      analysis.stationaryConcentrationDifference
          analysis.thermomolecularProcess ∧
        analysis.molecularEnergyTransportCalculation
          analysis.thermomolecularProcess ∧
          analysis.knudsenPressureLaw analysis.thermomolecularProcess ∧
            analysis.SelectedPrintedThermomolecularOrificeAt

def PseudoThermostaticAssessment
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.ThermomolecularSetup →
    ¬analysis.pseudoThermostaticDerivationIsThermodynamic
      analysis.thermomolecularProcess

def ThermomolecularResult
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.thermomolecularCrossCoefficientRelation
      analysis.thermomolecularProcess ∧
    analysis.stationaryConcentrationDifference
        analysis.thermomolecularProcess ∧
      analysis.molecularEnergyTransportCalculation
          analysis.thermomolecularProcess ∧
        analysis.knudsenPressureLaw analysis.thermomolecularProcess ∧
          ¬analysis.pseudoThermostaticDerivationIsThermodynamic
            analysis.thermomolecularProcess ∧
            analysis.SelectedPrintedThermomolecularOrificeAt

theorem reciprocal_transport_explains_but_does_not_thermodynamically_justify_pseudostatic_reasoning
    (analysis : MicroscopicReversibilityAnalysis T)
    (setup : analysis.ThermomolecularSetup)
    (calculation : analysis.ThermomolecularCalculation)
    (assessment : analysis.PseudoThermostaticAssessment) :
    analysis.ThermomolecularResult := by
  have result := calculation setup
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
      assessment setup, result.2.2.2.2⟩

theorem thermomolecular_route_retains_original_small_and_large_orifice_energies
    (analysis : MicroscopicReversibilityAnalysis T)
    (thermomolecular : analysis.ThermomolecularResult) :
    analysis.thermomolecularOrificeReadout
      |>.RetainsPrintedSmallHoleLargeHoleAndKnudsenPressureLaws := by
  rcases thermomolecular with ⟨_, _, _, _, _, formulas⟩
  exact formulas.2

def sameDivergence (analysis : MicroscopicReversibilityAnalysis T)
    (current alternative : T.Current) : Prop :=
  Set.EqOn (PhysicsLogic.Framework.CoordinateCurrent.divergence (analysis.heatCurrentField current))
    (PhysicsLogic.Framework.CoordinateCurrent.divergence (analysis.heatCurrentField alternative))
    analysis.heatDomain

def LocalHeatCurrentUniquelyDetermined (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  ∀ alternative, analysis.currentsPhysicallyEquivalent analysis.selectedHeatCurrent alternative ->
    Set.EqOn (analysis.heatCurrentField analysis.selectedHeatCurrent)
      (analysis.heatCurrentField alternative) analysis.heatDomain

def antisymmetricTensorDivergenceFree (analysis : MicroscopicReversibilityAnalysis T)
    (tensor : T.Tensor) : Prop :=
  ∀ point ∈ analysis.heatDomain,
    HeatCurrent.ColumnDivergenceZeroAt (HeatCurrent.antisymmetricPart (analysis.heatTensorField tensor)) point

def coefficientTensorSymmetric (analysis : MicroscopicReversibilityAnalysis T)
    (tensor : T.Tensor) : Prop :=
  ∀ point ∈ analysis.heatDomain, HeatCurrent.SymmetricAt (analysis.heatTensorField tensor) point

/-- A nontrivial pair of actual representatives on the same physical body.
The equality of their bulk divergences is derived, not a setup field. -/
def HeatCurrentRepresentationSetup
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.divergenceHasDirectMacroscopicMeaning
      analysis.selectedHeatCurrent ∧
    analysis.heatCurrentField analysis.selectedHeatCurrent =
      HeatCurrent.current (analysis.heatTensorField analysis.heatTransportTensor) analysis.heatTemperature ∧
    analysis.heatCurrentField analysis.alternativeHeatCurrent =
      HeatCurrent.current (fun point row column =>
        analysis.heatTensorField analysis.heatTransportTensor point row column +
          analysis.heatCurrentCorrection point row column)
        analysis.heatTemperature ∧
    (∀ point ∈ analysis.heatDomain, 0 < analysis.heatTemperature point ∧
      HeatCurrent.GradientRegularAt analysis.heatTemperature point ∧
      HeatCurrent.MixedPartialsAgreeAt analysis.heatTemperature point) ∧
    ∃ point ∈ analysis.heatDomain,
      analysis.heatCurrentField analysis.selectedHeatCurrent point ≠
        analysis.heatCurrentField analysis.alternativeHeatCurrent point

def DivergenceEquivalenceBridge
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  ∀ current alternative,
    analysis.divergenceHasDirectMacroscopicMeaning current →
      analysis.sameDivergence current alternative →
        analysis.currentsPhysicallyEquivalent current alternative

def HeatCurrentAmbiguityCalculation
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  ∀ point ∈ analysis.heatDomain,
    HeatCurrent.TensorRegularAt (analysis.heatTensorField analysis.heatTransportTensor) point ∧
    HeatCurrent.TensorRegularAt (HeatCurrent.transpose (analysis.heatTensorField analysis.heatTransportTensor)) point ∧
    HeatCurrent.ReciprocalOperatorAt (analysis.heatTensorField analysis.heatTransportTensor) point ∧
    HeatCurrent.TensorRegularAt analysis.heatCurrentCorrection point ∧
    HeatCurrent.AntisymmetricAt analysis.heatCurrentCorrection point ∧
    HeatCurrent.ColumnDivergenceZeroAt analysis.heatCurrentCorrection point

theorem heat_kernel_reciprocity_derives_actual_column_divergences
    (analysis : MicroscopicReversibilityAnalysis T)
    (calculation : analysis.HeatCurrentAmbiguityCalculation) :
    analysis.antisymmetricTensorDivergenceFree analysis.heatTransportTensor := by
  intro point inside
  have inputs := calculation point inside
  exact HeatCurrent.reciprocal_operator_forces_zero_antisymmetric_column_divergences
    _ point inputs.1 inputs.2.1 inputs.2.2.1

theorem heat_current_source_conditions_derive_actual_bulk_equivalence
    (analysis : MicroscopicReversibilityAnalysis T)
    (setup : analysis.HeatCurrentRepresentationSetup)
    (calculation : analysis.HeatCurrentAmbiguityCalculation) :
    analysis.sameDivergence analysis.selectedHeatCurrent analysis.alternativeHeatCurrent := by
  intro point inside
  have inputs := calculation point inside
  have thermal := setup.2.2.2.1 point inside
  change PhysicsLogic.Framework.CoordinateCurrent.divergence
    (analysis.heatCurrentField analysis.selectedHeatCurrent) point =
      PhysicsLogic.Framework.CoordinateCurrent.divergence
        (analysis.heatCurrentField analysis.alternativeHeatCurrent) point
  rw [setup.2.1, setup.2.2.1]
  exact (HeatCurrent.equation_eighteen_preserves_the_bulk_current_divergence
    _ _ _ point inputs.1 inputs.2.2.2.1 thermal.2.1 thermal.2.2
    inputs.2.2.2.2.1 inputs.2.2.2.2.2).symm

def HeatCurrentConventionCalculation
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.conventionVanishesInVacuumAndIgnoresShape
      analysis.vacuumAndShapeConvention →
    analysis.antisymmetricTensorDivergenceFree
        analysis.heatTransportTensor →
      analysis.conventionSelectsSymmetricRepresentative
          analysis.vacuumAndShapeConvention analysis.symmetricHeatRepresentative ∧
        Set.EqOn (analysis.heatTensorField analysis.symmetricHeatRepresentative)
          (HeatCurrent.symmetricPart (analysis.heatTensorField analysis.heatTransportTensor)) analysis.heatDomain

def HeatCurrentRepresentationResult
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  ¬analysis.LocalHeatCurrentUniquelyDetermined ∧
    analysis.antisymmetricTensorDivergenceFree
        analysis.heatTransportTensor ∧
      analysis.conventionSelectsSymmetricRepresentative
        analysis.vacuumAndShapeConvention analysis.symmetricHeatRepresentative ∧
      Set.EqOn (analysis.heatTensorField analysis.symmetricHeatRepresentative)
        (HeatCurrent.symmetricPart (analysis.heatTensorField analysis.heatTransportTensor)) analysis.heatDomain ∧
      analysis.coefficientTensorSymmetric analysis.symmetricHeatRepresentative

theorem heat_current_symmetry_requires_a_representative_convention
    (analysis : MicroscopicReversibilityAnalysis T)
    (setup : analysis.HeatCurrentRepresentationSetup)
    (equivalence : analysis.DivergenceEquivalenceBridge)
    (ambiguity : analysis.HeatCurrentAmbiguityCalculation)
    (convention :
      analysis.conventionVanishesInVacuumAndIgnoresShape
        analysis.vacuumAndShapeConvention)
    (selection : analysis.HeatCurrentConventionCalculation) :
    analysis.HeatCurrentRepresentationResult := by
  have physicalEquivalence :=
    equivalence analysis.selectedHeatCurrent analysis.alternativeHeatCurrent
      setup.1 (analysis.heat_current_source_conditions_derive_actual_bulk_equivalence setup ambiguity)
  have columns := analysis.heat_kernel_reciprocity_derives_actual_column_divergences ambiguity
  have selected := selection convention columns
  refine ⟨?_, columns, selected.1, selected.2, ?_⟩
  · intro unique
    obtain ⟨point, inside, distinct⟩ := setup.2.2.2.2
    exact distinct (unique analysis.alternativeHeatCurrent physicalEquivalence inside)
  · intro point inside row column
    have representative := congrFun (congrFun (selected.2 inside) row) column
    have reversed := congrFun (congrFun (selected.2 inside) column) row
    rw [representative, reversed]
    exact HeatCurrent.symmetric_part_is_symmetric _ point row column

def ElectricalFourPoleSetup
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.fourPoleLinearResponse analysis.selectedFourPole ∧
    analysis.capacitorsMakeTerminalCurrentsChargeRates
      analysis.selectedFourPole

def SelectedFourPoleCalculation
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.ElectricalFourPoleSetup →
    analysis.fourPoleReciprocal analysis.selectedFourPole

def FieldReversedResistanceRelationAt
    (analysis : MicroscopicReversibilityAnalysis T)
    (field : T.Field) : Prop :=
  ∀ left right,
    analysis.resistanceCoefficient left right field =
      analysis.resistanceCoefficient right left
        (analysis.reverseField field)

def ZeroFieldResistanceSymmetry
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  ∀ left right,
    analysis.resistanceCoefficient left right analysis.zeroField =
      analysis.resistanceCoefficient right left analysis.zeroField

def AllFourPoleTensorCalculation
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.everyFourPoleReciprocal analysis.electricConduction →
    ¬analysis.oneFourPoleSufficesForTensorSymmetry
        analysis.selectedFourPole →
      analysis.localResistanceTensorSymmetric
          analysis.electricResistanceTensor ∧
        analysis.FieldReversedResistanceRelationAt analysis.zeroField

theorem reversal_invariant_zero_field_gives_resistance_symmetry
    (analysis : MicroscopicReversibilityAnalysis T)
    (invariant :
      analysis.reverseField analysis.zeroField = analysis.zeroField)
    (relation :
      analysis.FieldReversedResistanceRelationAt analysis.zeroField) :
    analysis.ZeroFieldResistanceSymmetry := by
  intro left right
  simpa [invariant] using relation left right

def MagneticResistanceCalculation
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.FieldReversedResistanceRelationAt analysis.magneticField →
      analysis.symmetricResistanceEvenInField
          analysis.electricResistanceTensor ∧
        analysis.antisymmetricHallResponseOddInField analysis.hallTensor ∧
          analysis.SelectedPrintedFieldReversedResistanceHallAt

def ElectricalFourPoleResult
    (analysis : MicroscopicReversibilityAnalysis T) : Prop :=
  analysis.fourPoleReciprocal analysis.selectedFourPole ∧
    ¬analysis.oneFourPoleSufficesForTensorSymmetry
        analysis.selectedFourPole ∧
      analysis.localResistanceTensorSymmetric
          analysis.electricResistanceTensor ∧
        analysis.ZeroFieldResistanceSymmetry ∧
          analysis.FieldReversedResistanceRelationAt
              analysis.magneticField ∧
            analysis.symmetricResistanceEvenInField
                analysis.electricResistanceTensor ∧
              analysis.antisymmetricHallResponseOddInField
                analysis.hallTensor ∧
                analysis.SelectedPrintedFieldReversedResistanceHallAt

theorem all_four_poles_and_field_reversal_give_resistance_and_hall_parities
    (analysis : MicroscopicReversibilityAnalysis T)
    (setup : analysis.ElectricalFourPoleSetup)
    (selected : analysis.SelectedFourPoleCalculation)
    (allFourPoles :
      analysis.everyFourPoleReciprocal analysis.electricConduction)
    (oneInsufficient :
      ¬analysis.oneFourPoleSufficesForTensorSymmetry
        analysis.selectedFourPole)
    (tensor : analysis.AllFourPoleTensorCalculation)
    (zeroFieldInvariant :
      analysis.reverseField analysis.zeroField = analysis.zeroField)
    (fieldReversal :
      analysis.FieldReversedResistanceRelationAt analysis.magneticField)
    (magnetic : analysis.MagneticResistanceCalculation) :
    analysis.ElectricalFourPoleResult := by
  have tensorResult := tensor allFourPoles oneInsufficient
  have zeroSymmetry :=
    analysis.reversal_invariant_zero_field_gives_resistance_symmetry
      zeroFieldInvariant tensorResult.2
  have parityResult := magnetic fieldReversal
  exact
    ⟨selected setup, oneInsufficient, tensorResult.1,
      zeroSymmetry, fieldReversal, parityResult.1, parityResult.2.1,
      parityResult.2.2⟩

theorem electrical_route_retains_original_field_reversed_odd_hall_tensor
    (analysis : MicroscopicReversibilityAnalysis T)
    (electrical : analysis.ElectricalFourPoleResult) :
    analysis.fieldReversedResistanceHallReadout
      |>.RetainsPrintedFieldReversedResistanceAndOddHallTensor := by
  rcases electrical with ⟨_, _, _, _, _, _, _, formulas⟩
  exact formulas.2

end MicroscopicReversibilityAnalysis

namespace Countermodels

/--
A reduced readout keeps only the scalar values appearing in Casimir's
equations (18a)-(18c) and `(18 prime)`.  It is small enough to expose why a
named reciprocity output is weaker than the actual coefficient equations.
-/
structure ReducedEquationEighteenReadout where
  zeroEvenForward : ℝ
  zeroEvenReverse : ℝ
  zeroOddForward : ℝ
  zeroOddReverse : ℝ
  zeroMixedForward : ℝ
  zeroMixedReverse : ℝ
  magneticEvenForward : ℝ
  magneticEvenReverse : ℝ
  magneticOddForward : ℝ
  magneticOddReverse : ℝ
  magneticMixedForward : ℝ
  magneticMixedReverse : ℝ

def FiveSelectedReciprocityRelations
    (readout : ReducedEquationEighteenReadout) : Prop :=
  readout.zeroOddForward = readout.zeroOddReverse ∧
    readout.zeroMixedForward = -readout.zeroMixedReverse ∧
      readout.magneticEvenForward = readout.magneticEvenReverse ∧
        readout.magneticOddForward = readout.magneticOddReverse ∧
          readout.magneticMixedForward = -readout.magneticMixedReverse

def RetainsSelectedEquationEighteenFormulas
    (readout : ReducedEquationEighteenReadout) : Prop :=
  readout.zeroEvenForward = readout.zeroEvenReverse ∧
    readout.zeroOddForward = readout.zeroOddReverse ∧
      readout.zeroMixedForward = -readout.zeroMixedReverse ∧
        readout.magneticEvenForward = readout.magneticEvenReverse ∧
          readout.magneticOddForward = readout.magneticOddReverse ∧
            readout.magneticMixedForward = -readout.magneticMixedReverse

def wrongNamedReciprocityReadout : ReducedEquationEighteenReadout where
  zeroEvenForward := 1
  zeroEvenReverse := 0
  zeroOddForward := 0
  zeroOddReverse := 0
  zeroMixedForward := 0
  zeroMixedReverse := 0
  magneticEvenForward := 0
  magneticEvenReverse := 0
  magneticOddForward := 0
  magneticOddReverse := 0
  magneticMixedForward := 0
  magneticMixedReverse := 0

theorem named_reciprocity_output_does_not_supply_selected_equations_eighteen :
    FiveSelectedReciprocityRelations wrongNamedReciprocityReadout ∧
      ¬RetainsSelectedEquationEighteenFormulas wrongNamedReciprocityReadout := by
  constructor
  · norm_num [FiveSelectedReciprocityRelations,
      wrongNamedReciprocityReadout]
  · intro retained
    norm_num [RetainsSelectedEquationEighteenFormulas,
      wrongNamedReciprocityReadout] at retained

structure ReducedCurrentReadout where
  longitudinalDerivative : ℝ
  transverseDerivative : ℝ

def Divergence (readout : ReducedCurrentReadout) : ℝ :=
  readout.longitudinalDerivative + readout.transverseDerivative

def baseCurrent : ReducedCurrentReadout where
  longitudinalDerivative := 1
  transverseDerivative := -1

def shiftedCurrent : ReducedCurrentReadout where
  longitudinalDerivative := 2
  transverseDerivative := -2

theorem physically_fixed_divergence_does_not_select_a_unique_current :
    Divergence baseCurrent = Divergence shiftedCurrent ∧
      baseCurrent.longitudinalDerivative ≠
        shiftedCurrent.longitudinalDerivative := by
  norm_num [Divergence, baseCurrent, shiftedCurrent]

structure ReducedFourPoleReadout where
  transferTwelve : ℝ
  transferTwentyOne : ℝ

def Reciprocal (readout : ReducedFourPoleReadout) : Prop :=
  readout.transferTwelve = readout.transferTwentyOne

def symmetricFourPole : ReducedFourPoleReadout where
  transferTwelve := 1
  transferTwentyOne := 1

def asymmetricFourPole : ReducedFourPoleReadout where
  transferTwelve := 1
  transferTwentyOne := 0

theorem one_reciprocal_four_pole_does_not_make_every_four_pole_reciprocal :
    Reciprocal symmetricFourPole ∧
      ¬∀ fourPole : ReducedFourPoleReadout, Reciprocal fourPole := by
  constructor
  · norm_num [Reciprocal, symmetricFourPole]
  · intro allReciprocal
    have asymmetric := allReciprocal asymmetricFourPole
    norm_num [Reciprocal, asymmetricFourPole] at asymmetric

structure ReducedPseudoThermostaticReadout where
  forceOne : ℝ
  forceTwo : ℝ
  virtualChangeOne : ℝ
  virtualChangeTwo : ℝ
  crossForward : ℝ
  crossReverse : ℝ

def PseudoThermostaticEntropyStationary
    (readout : ReducedPseudoThermostaticReadout) : Prop :=
  readout.forceOne * readout.virtualChangeOne +
    readout.forceTwo * readout.virtualChangeTwo = 0

def ThermodynamicProofOfReciprocity
    (readout : ReducedPseudoThermostaticReadout) : Prop :=
  readout.crossForward = readout.crossReverse

def stationaryVirtualEntropyWithoutReciprocity :
    ReducedPseudoThermostaticReadout where
  forceOne := 1
  forceTwo := -1
  virtualChangeOne := 1
  virtualChangeTwo := 1
  crossForward := 1
  crossReverse := 0

theorem stationary_virtual_entropy_does_not_supply_thermodynamic_proof :
    PseudoThermostaticEntropyStationary
        stationaryVirtualEntropyWithoutReciprocity ∧
      ¬ThermodynamicProofOfReciprocity
        stationaryVirtualEntropyWithoutReciprocity := by
  norm_num [PseudoThermostaticEntropyStationary,
    ThermodynamicProofOfReciprocity,
    stationaryVirtualEntropyWithoutReciprocity]

inductive CasimirReversalTestVariable where
  | even
  | odd
deriving DecidableEq

inductive CasimirReversalTestField where
  | positive
  | negative
deriving DecidableEq

def casimirMagneticReversalModel :
    ReciprocalTransportCalculationModel
      CasimirReversalTestVariable Unit CasimirReversalTestField where
  process := ()
  field := .positive
  leftVariable := .even
  rightVariable := .odd
  reverseField
    | .positive => .negative
    | .negative => .positive
  parity
    | .even => .even
    | .odd => .odd
  kineticCoefficient
    | .even, .odd, .positive => 1
    | .odd, .even, .positive => 0
    | .even, .odd, .negative => 0
    | .odd, .even, .negative => -1
    | _, _, _ => 0
  nearEquilibrium := fun _ => True
  equilibriumFluctuations := fun _ => True
  microscopicReversalRelatesFields := fun _ _ target => target = .negative
  fieldReversalAdmissible := fun _ _ _ => True
  intermediateRegressionWindow := fun _ => True
  averageRegressionObeysMacroscopicLaw := fun _ => True
  correlationHasParityFieldReversal := fun _ _ => True

def casimirMagneticReversalReadout :
    ReciprocalFieldReversalBoundaryReadout
      CasimirReversalTestVariable Unit CasimirReversalTestField where
  process := ()
  sourceField := .positive
  sameField := .positive
  targetField := .negative
  leftVariable := .even
  rightVariable := .odd
  sourceFieldValue := 1
  sameFieldValue := 1
  targetFieldValue := -1
  forwardTrajectoryWeightValue := 1
  sameFieldReverseTrajectoryWeightValue := 2
  pairedReverseTrajectoryWeightValue := 1
  leftParity := .even
  rightParity := .odd
  crossForwardAtSourceValue := 1
  crossReverseAtSameFieldValue := 0
  crossReverseAtTargetValue := -1

/--
Casimir pp. 344-345, equations (8')-(18'): simultaneous field reversal gives
the mixed-parity minus sign. The selected coefficient relation holds at
`-H`, while both microscopic balance and the parity relation at fixed `H`
fail.
-/
theorem casimir_realizes_shared_field_reversal_boundary :
    casimirMagneticReversalModel.MatchesFieldReversalBoundaryAt
        casimirMagneticReversalReadout ∧
      casimirMagneticReversalReadout.HasFieldReversedParityReciprocityAt ∧
        ¬casimirMagneticReversalReadout.HasSameFieldMicroscopicBalanceAt ∧
          ¬casimirMagneticReversalReadout.HasSameFieldParityReciprocityAt := by
  norm_num [
    ReciprocalTransportCalculationModel.MatchesFieldReversalBoundaryAt,
    ReciprocalFieldReversalBoundaryReadout.HasNonzeroFieldGeometryAt,
    ReciprocalFieldReversalBoundaryReadout.HasSameFieldMicroscopicBalanceAt,
    ReciprocalFieldReversalBoundaryReadout.HasFieldPairedMicroscopicBalanceAt,
    ReciprocalFieldReversalBoundaryReadout.HasFieldReversedParityReciprocityAt,
    ReciprocalFieldReversalBoundaryReadout.HasSameFieldParityReciprocityAt,
    casimirMagneticReversalModel, casimirMagneticReversalReadout,
    TimeReversalParity.sign]
  rfl

open EquilibriumGaussianRegressionReadout
open ThermomolecularOrificeReadout
open FieldReversedResistanceHallReadout

def HasPositiveEntropyCurvaturesAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  0 < readout.firstEntropyCurvatureValue ∧
    0 < readout.secondEntropyCurvatureValue

def HasPrintedQuadraticEntropyDeviationAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  readout.entropyDeviationValue =
    -(1 / 2 : Real) *
      (readout.firstEntropyCurvatureValue *
          readout.firstFluctuationValue ^ 2 +
        readout.secondEntropyCurvatureValue *
          readout.secondFluctuationValue ^ 2)

def HasPrintedGaussianProbabilityAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  readout.relativeEquilibriumProbabilityValue =
    Real.exp
      (readout.entropyDeviationValue / readout.boltzmannConstantValue)

def HasPrintedFirstConjugateAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  readout.firstConjugateValue =
    readout.firstEntropyCurvatureValue * readout.firstFluctuationValue

def HasPrintedFirstFluctuationCovarianceAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  readout.firstFluctuationCovarianceValue =
    readout.boltzmannConstantValue / readout.firstEntropyCurvatureValue

def HasPrintedFirstConjugateCovarianceAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  readout.firstConjugateCovarianceValue = readout.boltzmannConstantValue

def HasPositiveMicroscopicLagAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  0 < readout.microscopicLagValue

def HasRegressionIntervalAfterMicroscopicLagAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  readout.microscopicLagValue < readout.observationIntervalValue

def HasRegressionIntervalBeforeRelaxationAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  readout.observationIntervalValue < readout.macroscopicRelaxationTimeValue

def HasZeroInstantaneousAverageDerivativeAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  readout.instantaneousAverageDerivativeValue = 0

def HasNonzeroFiniteTimeAverageDisplacementAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  0 < readout.finiteTimeAverageDisplacementValue

def HasPrintedCoarseRegressionDerivativeAt
    (readout : EquilibriumGaussianRegressionReadout) : Prop :=
  readout.coarseRegressionDerivativeValue =
    readout.finiteTimeAverageDisplacementValue /
      readout.observationIntervalValue

noncomputable def positiveCurvatureWithoutQuadraticEntropy :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      entropyDeviationValue := -2 }

theorem positive_entropy_curvature_does_not_fix_the_quadratic_entropy_deviation :
    HasPositiveEntropyCurvaturesAt positiveCurvatureWithoutQuadraticEntropy ∧
      ¬HasPrintedQuadraticEntropyDeviationAt
        positiveCurvatureWithoutQuadraticEntropy := by
  norm_num [HasPositiveEntropyCurvaturesAt,
    HasPrintedQuadraticEntropyDeviationAt,
    positiveCurvatureWithoutQuadraticEntropy,
    physicalDiagonalGaussianAndIntermediateRegression]

noncomputable def quadraticEntropyWithoutGaussianProbability :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      relativeEquilibriumProbabilityValue := 0 }

theorem quadratic_entropy_does_not_supply_the_gaussian_equilibrium_probability :
    HasPrintedQuadraticEntropyDeviationAt
        quadraticEntropyWithoutGaussianProbability ∧
      ¬HasPrintedGaussianProbabilityAt
        quadraticEntropyWithoutGaussianProbability := by
  constructor
  · norm_num [HasPrintedQuadraticEntropyDeviationAt,
      quadraticEntropyWithoutGaussianProbability,
      physicalDiagonalGaussianAndIntermediateRegression]
  intro probability
  have positive : 0 < Real.exp (-3 : Real) := Real.exp_pos _
  norm_num [HasPrintedGaussianProbabilityAt,
    quadraticEntropyWithoutGaussianProbability,
    physicalDiagonalGaussianAndIntermediateRegression] at probability
  linarith

noncomputable def gaussianProbabilityWithoutConjugateVariable :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      firstConjugateValue := 3 }

theorem gaussian_equilibrium_probability_does_not_fix_the_conjugate_variable :
    HasPrintedGaussianProbabilityAt
        gaussianProbabilityWithoutConjugateVariable ∧
      ¬HasPrintedFirstConjugateAt
        gaussianProbabilityWithoutConjugateVariable := by
  norm_num [HasPrintedGaussianProbabilityAt, HasPrintedFirstConjugateAt,
    gaussianProbabilityWithoutConjugateVariable,
    physicalDiagonalGaussianAndIntermediateRegression]

noncomputable def conjugateVariableWithoutFluctuationCovariance :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      firstFluctuationCovarianceValue := 1 }

theorem the_conjugate_variable_does_not_fix_the_fluctuation_covariance :
    HasPrintedFirstConjugateAt
        conjugateVariableWithoutFluctuationCovariance ∧
      ¬HasPrintedFirstFluctuationCovarianceAt
        conjugateVariableWithoutFluctuationCovariance := by
  norm_num [HasPrintedFirstConjugateAt,
    HasPrintedFirstFluctuationCovarianceAt,
    conjugateVariableWithoutFluctuationCovariance,
    physicalDiagonalGaussianAndIntermediateRegression]

noncomputable def fluctuationCovarianceWithoutConjugateNormalization :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      firstConjugateCovarianceValue := 2 }

theorem fluctuation_covariance_does_not_fix_conjugate_covariance_normalization :
    HasPrintedFirstFluctuationCovarianceAt
        fluctuationCovarianceWithoutConjugateNormalization ∧
      ¬HasPrintedFirstConjugateCovarianceAt
        fluctuationCovarianceWithoutConjugateNormalization := by
  norm_num [HasPrintedFirstFluctuationCovarianceAt,
    HasPrintedFirstConjugateCovarianceAt,
    fluctuationCovarianceWithoutConjugateNormalization,
    physicalDiagonalGaussianAndIntermediateRegression]

noncomputable def positiveLagWithoutLaterObservationInterval :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      observationIntervalValue := 1 / 2 }

theorem a_positive_microscopic_lag_does_not_supply_a_later_regression_interval :
    HasPositiveMicroscopicLagAt positiveLagWithoutLaterObservationInterval ∧
      ¬HasRegressionIntervalAfterMicroscopicLagAt
        positiveLagWithoutLaterObservationInterval := by
  norm_num [HasPositiveMicroscopicLagAt,
    HasRegressionIntervalAfterMicroscopicLagAt,
    positiveLagWithoutLaterObservationInterval,
    physicalDiagonalGaussianAndIntermediateRegression]

noncomputable def postLagObservationBeyondMacroscopicRelaxation :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      observationIntervalValue := 11 }

theorem a_post_lag_interval_need_not_precede_macroscopic_relaxation :
    HasRegressionIntervalAfterMicroscopicLagAt
        postLagObservationBeyondMacroscopicRelaxation ∧
      ¬HasRegressionIntervalBeforeRelaxationAt
        postLagObservationBeyondMacroscopicRelaxation := by
  norm_num [HasRegressionIntervalAfterMicroscopicLagAt,
    HasRegressionIntervalBeforeRelaxationAt,
    postLagObservationBeyondMacroscopicRelaxation,
    physicalDiagonalGaussianAndIntermediateRegression]

noncomputable def instantaneousReversalWithoutFiniteRegression :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      finiteTimeAverageDisplacementValue := 0 }

/-- Scalar readout-integrity test; the fidelity boundary uses the actual Gaussian oscillator. -/
theorem zero_instantaneous_derivative_does_not_supply_nonzero_lagged_regression :
    HasZeroInstantaneousAverageDerivativeAt
        instantaneousReversalWithoutFiniteRegression ∧
      ¬HasNonzeroFiniteTimeAverageDisplacementAt
        instantaneousReversalWithoutFiniteRegression := by
  norm_num [HasZeroInstantaneousAverageDerivativeAt,
    HasNonzeroFiniteTimeAverageDisplacementAt,
    instantaneousReversalWithoutFiniteRegression,
    physicalDiagonalGaussianAndIntermediateRegression]

noncomputable def finiteTimeDisplacementWithoutCoarseDerivative :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      coarseRegressionDerivativeValue := 2 }

theorem finite_time_displacement_does_not_fix_the_coarse_regression_derivative :
    HasNonzeroFiniteTimeAverageDisplacementAt
        finiteTimeDisplacementWithoutCoarseDerivative ∧
      ¬HasPrintedCoarseRegressionDerivativeAt
        finiteTimeDisplacementWithoutCoarseDerivative := by
  norm_num [HasNonzeroFiniteTimeAverageDisplacementAt,
    HasPrintedCoarseRegressionDerivativeAt,
    finiteTimeDisplacementWithoutCoarseDerivative,
    physicalDiagonalGaussianAndIntermediateRegression]

theorem complete_gaussian_fluctuation_data_do_not_supply_the_regression_window :
    (postLagObservationBeyondMacroscopicRelaxation
      |>.RetainsPrintedQuadraticEntropyGaussianAndConjugateCovariance) ∧
      ¬HasRegressionIntervalBeforeRelaxationAt
        postLagObservationBeyondMacroscopicRelaxation := by
  norm_num [RetainsPrintedQuadraticEntropyGaussianAndConjugateCovariance,
    HasRegressionIntervalBeforeRelaxationAt,
    postLagObservationBeyondMacroscopicRelaxation,
    physicalDiagonalGaussianAndIntermediateRegression]
  rfl

noncomputable def regressionWindowWithoutPositiveEntropyCurvature :
    EquilibriumGaussianRegressionReadout :=
  { physicalDiagonalGaussianAndIntermediateRegression with
      firstEntropyCurvatureValue := -2 }

theorem an_intermediate_regression_window_does_not_supply_positive_entropy_curvature :
    (regressionWindowWithoutPositiveEntropyCurvature
      |>.RetainsPrintedIntermediateLagAndIndependentFiniteTimeRegression) ∧
      ¬HasPositiveEntropyCurvaturesAt
        regressionWindowWithoutPositiveEntropyCurvature := by
  norm_num [RetainsPrintedIntermediateLagAndIndependentFiniteTimeRegression,
    HasPositiveEntropyCurvaturesAt,
    regressionWindowWithoutPositiveEntropyCurvature,
    physicalDiagonalGaussianAndIntermediateRegression]

def HasSmallOrificeRelativeToMeanFreePathAt
    (readout : ThermomolecularOrificeReadout) : Prop :=
  readout.smallOrificeDiameterValue < readout.molecularMeanFreePathValue

def HasLargeOrificeRelativeToMeanFreePathAt
    (readout : ThermomolecularOrificeReadout) : Prop :=
  readout.molecularMeanFreePathValue < readout.largeOrificeDiameterValue

def HasPrintedSmallOrificeTransportEnergyAt
    (readout : ThermomolecularOrificeReadout) : Prop :=
  readout.smallOrificeTransportedEnergyValue =
    (readout.molecularHeatCapacityValue + readout.gasConstantValue / 2) *
      readout.selectedTemperatureValue

def HasPrintedLargeOrificeTransportEnergyAt
    (readout : ThermomolecularOrificeReadout) : Prop :=
  readout.largeOrificeTransportedEnergyValue =
    (readout.molecularHeatCapacityValue + readout.gasConstantValue) *
      readout.selectedTemperatureValue

def HasPositiveTemperatureGradientAt
    (readout : ThermomolecularOrificeReadout) : Prop :=
  readout.colderTemperatureValue < readout.hotterTemperatureValue

def HasPrintedKnudsenPressureLawAt
    (readout : ThermomolecularOrificeReadout) : Prop :=
  readout.colderPressureValue ^ 2 * readout.hotterTemperatureValue =
    readout.hotterPressureValue ^ 2 * readout.colderTemperatureValue

def HasStationaryVirtualEntropyAt
    (readout : ThermomolecularOrificeReadout) : Prop :=
  readout.virtualEntropyVariationValue = 0

def HasZeroIrreversibleEntropyProductionAt
    (readout : ThermomolecularOrificeReadout) : Prop :=
  readout.irreversibleEntropyProductionValue = 0

def smallOrificeWithoutPrintedTransportEnergy :
    ThermomolecularOrificeReadout :=
  { physicalSmallAndLargeOrificeKnudsenTransport with
      smallOrificeTransportedEnergyValue := 9 }

theorem a_small_orifice_does_not_fix_its_molecular_transport_energy :
    HasSmallOrificeRelativeToMeanFreePathAt
        smallOrificeWithoutPrintedTransportEnergy ∧
      ¬HasPrintedSmallOrificeTransportEnergyAt
        smallOrificeWithoutPrintedTransportEnergy := by
  norm_num [HasSmallOrificeRelativeToMeanFreePathAt,
    HasPrintedSmallOrificeTransportEnergyAt,
    smallOrificeWithoutPrintedTransportEnergy,
    physicalSmallAndLargeOrificeKnudsenTransport]
  change (9 : Real) ≠ 2 * 4
  norm_num

def smallOrificeEnergyWithoutLargeOrificeEnergy :
    ThermomolecularOrificeReadout :=
  { physicalSmallAndLargeOrificeKnudsenTransport with
      largeOrificeTransportedEnergyValue := 9 }

theorem small_orifice_energy_does_not_fix_large_orifice_energy :
    HasPrintedSmallOrificeTransportEnergyAt
        smallOrificeEnergyWithoutLargeOrificeEnergy ∧
      ¬HasPrintedLargeOrificeTransportEnergyAt
        smallOrificeEnergyWithoutLargeOrificeEnergy := by
  norm_num [HasPrintedSmallOrificeTransportEnergyAt,
    HasPrintedLargeOrificeTransportEnergyAt,
    smallOrificeEnergyWithoutLargeOrificeEnergy,
    physicalSmallAndLargeOrificeKnudsenTransport]
  constructor
  · change (8 : Real) = 2 * 4
    norm_num
  · change (9 : Real) ≠ 10
    norm_num

def smallOrificeWithoutDistinctLargeOrifice :
    ThermomolecularOrificeReadout :=
  { physicalSmallAndLargeOrificeKnudsenTransport with
      largeOrificeDiameterValue := 1 }

theorem the_small_orifice_regime_does_not_supply_the_large_orifice_regime :
    HasSmallOrificeRelativeToMeanFreePathAt
        smallOrificeWithoutDistinctLargeOrifice ∧
      ¬HasLargeOrificeRelativeToMeanFreePathAt
        smallOrificeWithoutDistinctLargeOrifice := by
  norm_num [HasSmallOrificeRelativeToMeanFreePathAt,
    HasLargeOrificeRelativeToMeanFreePathAt,
    smallOrificeWithoutDistinctLargeOrifice,
    physicalSmallAndLargeOrificeKnudsenTransport]

def temperatureGradientWithoutKnudsenPressure :
    ThermomolecularOrificeReadout :=
  { physicalSmallAndLargeOrificeKnudsenTransport with
      hotterPressureValue := 5 }

theorem a_temperature_gradient_does_not_fix_the_knudsen_pressure_ratio :
    HasPositiveTemperatureGradientAt temperatureGradientWithoutKnudsenPressure ∧
      ¬HasPrintedKnudsenPressureLawAt
        temperatureGradientWithoutKnudsenPressure := by
  norm_num [HasPositiveTemperatureGradientAt, HasPrintedKnudsenPressureLawAt,
    temperatureGradientWithoutKnudsenPressure,
    physicalSmallAndLargeOrificeKnudsenTransport]

theorem the_knudsen_pressure_law_does_not_fix_small_orifice_transport_energy :
    HasPrintedKnudsenPressureLawAt
        smallOrificeWithoutPrintedTransportEnergy ∧
      ¬HasPrintedSmallOrificeTransportEnergyAt
        smallOrificeWithoutPrintedTransportEnergy := by
  norm_num [HasPrintedKnudsenPressureLawAt,
    HasPrintedSmallOrificeTransportEnergyAt,
    smallOrificeWithoutPrintedTransportEnergy,
    physicalSmallAndLargeOrificeKnudsenTransport]
  change (9 : Real) ≠ 2 * 4
  norm_num

theorem stationary_virtual_entropy_does_not_eliminate_irreversible_entropy_production :
    HasStationaryVirtualEntropyAt physicalSmallAndLargeOrificeKnudsenTransport ∧
      ¬HasZeroIrreversibleEntropyProductionAt
        physicalSmallAndLargeOrificeKnudsenTransport := by
  norm_num [HasStationaryVirtualEntropyAt,
    HasZeroIrreversibleEntropyProductionAt,
    physicalSmallAndLargeOrificeKnudsenTransport]

def smallOrificeEnergyWithoutStationaryVirtualEntropy :
    ThermomolecularOrificeReadout :=
  { physicalSmallAndLargeOrificeKnudsenTransport with
      virtualEntropyVariationValue := 1 }

theorem small_orifice_transport_energy_does_not_force_virtual_entropy_cancellation :
    HasPrintedSmallOrificeTransportEnergyAt
        smallOrificeEnergyWithoutStationaryVirtualEntropy ∧
      ¬HasStationaryVirtualEntropyAt
        smallOrificeEnergyWithoutStationaryVirtualEntropy := by
  norm_num [HasPrintedSmallOrificeTransportEnergyAt,
    HasStationaryVirtualEntropyAt,
    smallOrificeEnergyWithoutStationaryVirtualEntropy,
    physicalSmallAndLargeOrificeKnudsenTransport]
  change (8 : Real) = 2 * 4
  norm_num

def HasPositiveMagneticFieldAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  0 < readout.positiveFieldValue

def HasReversedMagneticFieldAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.negativeFieldValue = -readout.positiveFieldValue

def HasFieldReversedCrossResistanceAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.positiveForwardResistanceValue =
    readout.negativeReverseResistanceValue

def HasSameFieldCrossResistanceSymmetryAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.positiveForwardResistanceValue =
    readout.positiveReverseResistanceValue

def HasZeroFieldCrossResistanceSymmetryAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.zeroForwardResistanceValue = readout.zeroReverseResistanceValue

def HasEvenSymmetricResistanceAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.positiveSymmetricResistanceValue =
    readout.negativeSymmetricResistanceValue

def HasOddHallResistanceAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.positiveHallResistanceValue = -readout.negativeHallResistanceValue

def HasNonzeroHallResistanceAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.positiveHallResistanceValue ≠ 0

def SelectedFourPolesCoverRequiredFamilyAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.requiredFourPoleCountValue ≤
    readout.selectedReciprocalFourPoleCountValue

def CertifiedFourPolesCoverRequiredFamilyAt
    (readout : FieldReversedResistanceHallReadout) : Prop :=
  readout.requiredFourPoleCountValue ≤ readout.certifiedFourPoleCountValue

def positiveFieldWithoutFieldReversal :
    FieldReversedResistanceHallReadout :=
  { physicalFieldReversedOddHallTensor with negativeFieldValue := 1 }

theorem a_positive_magnetic_field_does_not_supply_its_reversed_field :
    HasPositiveMagneticFieldAt positiveFieldWithoutFieldReversal ∧
      ¬HasReversedMagneticFieldAt positiveFieldWithoutFieldReversal := by
  norm_num [HasPositiveMagneticFieldAt, HasReversedMagneticFieldAt,
    positiveFieldWithoutFieldReversal, physicalFieldReversedOddHallTensor]

def reversedFieldWithoutCrossResistanceRelation :
    FieldReversedResistanceHallReadout :=
  { physicalFieldReversedOddHallTensor with
      negativeReverseResistanceValue := 1 }

theorem field_reversal_does_not_fix_the_cross_resistance_coefficient :
    HasReversedMagneticFieldAt reversedFieldWithoutCrossResistanceRelation ∧
      ¬HasFieldReversedCrossResistanceAt
        reversedFieldWithoutCrossResistanceRelation := by
  norm_num [HasReversedMagneticFieldAt, HasFieldReversedCrossResistanceAt,
    reversedFieldWithoutCrossResistanceRelation,
    physicalFieldReversedOddHallTensor]

theorem field_reversed_cross_resistance_does_not_imply_same_field_symmetry :
    HasFieldReversedCrossResistanceAt physicalFieldReversedOddHallTensor ∧
      ¬HasSameFieldCrossResistanceSymmetryAt
        physicalFieldReversedOddHallTensor := by
  norm_num [HasFieldReversedCrossResistanceAt,
    HasSameFieldCrossResistanceSymmetryAt,
    physicalFieldReversedOddHallTensor]

def evenSymmetricResistanceWithoutOddHallResponse :
    FieldReversedResistanceHallReadout :=
  { physicalFieldReversedOddHallTensor with
      negativeHallResistanceValue := 0 }

theorem even_symmetric_resistance_does_not_force_an_odd_hall_response :
    HasEvenSymmetricResistanceAt
        evenSymmetricResistanceWithoutOddHallResponse ∧
      ¬HasOddHallResistanceAt
        evenSymmetricResistanceWithoutOddHallResponse := by
  norm_num [HasEvenSymmetricResistanceAt, HasOddHallResistanceAt,
    evenSymmetricResistanceWithoutOddHallResponse,
    physicalFieldReversedOddHallTensor]

def oddButZeroHallResponse : FieldReversedResistanceHallReadout :=
  { physicalFieldReversedOddHallTensor with
      positiveHallResistanceValue := 0
      negativeHallResistanceValue := 0 }

theorem an_odd_hall_parity_does_not_supply_a_nonzero_hall_response :
    HasOddHallResistanceAt oddButZeroHallResponse ∧
      ¬HasNonzeroHallResistanceAt oddButZeroHallResponse := by
  norm_num [HasOddHallResistanceAt, HasNonzeroHallResistanceAt,
    oddButZeroHallResponse, physicalFieldReversedOddHallTensor]

def oddHallResponseWithoutEvenSymmetricResistance :
    FieldReversedResistanceHallReadout :=
  { physicalFieldReversedOddHallTensor with
      negativeSymmetricResistanceValue := 2 }

theorem an_odd_hall_response_does_not_force_even_symmetric_resistance :
    HasOddHallResistanceAt oddHallResponseWithoutEvenSymmetricResistance ∧
      ¬HasEvenSymmetricResistanceAt
        oddHallResponseWithoutEvenSymmetricResistance := by
  norm_num [HasOddHallResistanceAt, HasEvenSymmetricResistanceAt,
    oddHallResponseWithoutEvenSymmetricResistance,
    physicalFieldReversedOddHallTensor]

theorem one_selected_four_pole_does_not_cover_the_required_four_pole_family :
    CertifiedFourPolesCoverRequiredFamilyAt
        physicalFieldReversedOddHallTensor ∧
      ¬SelectedFourPolesCoverRequiredFamilyAt
        physicalFieldReversedOddHallTensor := by
  norm_num [CertifiedFourPolesCoverRequiredFamilyAt,
    SelectedFourPolesCoverRequiredFamilyAt,
    physicalFieldReversedOddHallTensor]

theorem certified_four_pole_coverage_does_not_fix_odd_hall_response :
    CertifiedFourPolesCoverRequiredFamilyAt
        evenSymmetricResistanceWithoutOddHallResponse ∧
      ¬HasOddHallResistanceAt
        evenSymmetricResistanceWithoutOddHallResponse := by
  norm_num [CertifiedFourPolesCoverRequiredFamilyAt, HasOddHallResistanceAt,
    evenSymmetricResistanceWithoutOddHallResponse,
    physicalFieldReversedOddHallTensor]

theorem zero_field_resistance_symmetry_does_not_extend_to_fixed_nonzero_field :
    HasZeroFieldCrossResistanceSymmetryAt physicalFieldReversedOddHallTensor ∧
      ¬HasSameFieldCrossResistanceSymmetryAt
        physicalFieldReversedOddHallTensor := by
  norm_num [HasZeroFieldCrossResistanceSymmetryAt,
    HasSameFieldCrossResistanceSymmetryAt, physicalFieldReversedOddHallTensor]

end Countermodels

end PhysicsLogic.Papers.Casimir1945
